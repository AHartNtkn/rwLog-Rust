//! Output-state summaries of finite ranked inputs under separated macro rules.

use crate::tree_automata::Machine;

const MAX_CELLS: usize = isize::MAX as usize / (16 * (usize::BITS as usize / 8));

pub enum Instruction {
    Symbol(u32),
    Application(usize, usize),
    Parameter(usize),
    Child {
        state: usize,
        position: usize,
        arguments: Vec<usize>,
    },
}

/// The final instruction is the result. References point to earlier instructions.
pub struct Rule {
    pub code: Vec<Instruction>,
}

/// The rules are in state order. The list length is fixed by the machine.
pub struct Constructor {
    pub arity: usize,
    pub rules: Vec<Rule>,
}

/// Child indices point to earlier input records in their original positions.
pub struct Input {
    pub constructor: usize,
    pub children: Vec<usize>,
}

pub struct Program<'a> {
    pub constructors: &'a [Constructor],
    pub states: usize,
    pub parameters: usize,
    pub start: usize,
}

pub struct Limits {
    /// Bounds all summary cells, each rule tape and the checked input dimensions.
    pub cells: usize,
    /// Credits for dimension, input, rule, and summary operations.
    pub fuel: usize,
}

pub struct Decision {
    pub output_state: usize,
    pub accepted: bool,
    pub work: usize,
}

pub enum Outcome {
    Complete(Decision),
    InvalidRules,
    InvalidInput,
    CapacityLimit,
}

struct Layout {
    powers: Vec<usize>,
    width: usize,
    valuations: usize,
    summary: usize,
}

enum Failure {
    InvalidInput,
    InvalidRules,
    CapacityLimit,
}

impl Failure {
    fn outcome(self) -> Outcome {
        match self {
            Self::InvalidInput => Outcome::InvalidInput,
            Self::InvalidRules => Outcome::InvalidRules,
            Self::CapacityLimit => Outcome::CapacityLimit,
        }
    }
}

fn spend(fuel: &mut usize, cost: usize) -> bool {
    if *fuel < cost {
        false
    } else {
        *fuel -= cost;
        true
    }
}

fn layout(
    parameters: usize,
    states: usize,
    width: usize,
    cap: usize,
    fuel: &mut usize,
) -> Option<Layout> {
    if parameters > cap || states == 0 || states > cap || width == 0 {
        return None;
    }
    let mut powers = Vec::new();
    let mut valuations = 1;
    while powers.len() < parameters {
        if valuations > cap / width || !spend(fuel, 1) {
            break;
        }
        powers.push(valuations);
        valuations *= width;
    }
    if powers.len() != parameters || valuations > cap / states {
        return None;
    }
    Some(Layout {
        powers,
        width,
        valuations,
        summary: states * valuations,
    })
}

fn parameter_arguments(arguments: &[usize], parameters_only: &[bool]) -> bool {
    let mut index = 0;
    while index < arguments.len() {
        let value = arguments[index];
        if value >= parameters_only.len() || !parameters_only[value] {
            break;
        }
        index += 1;
    }
    index == arguments.len()
}

fn check_instruction(
    instruction: &Instruction,
    states: usize,
    parameters: usize,
    arity: usize,
    parameters_only: &[bool],
    fuel: &mut usize,
) -> Result<bool, Failure> {
    if !spend(fuel, 1) {
        return Err(Failure::CapacityLimit);
    }
    match instruction {
        Instruction::Symbol(_) => Ok(true),
        Instruction::Application(left, right) => {
            if *left >= parameters_only.len() || *right >= parameters_only.len() {
                return Err(Failure::InvalidRules);
            }
            Ok(parameters_only[*left] && parameters_only[*right])
        }
        Instruction::Parameter(parameter) => {
            if *parameter >= parameters {
                return Err(Failure::InvalidRules);
            }
            Ok(true)
        }
        Instruction::Child {
            state,
            position,
            arguments,
        } => {
            if *state >= states || *position >= arity || arguments.len() != parameters {
                return Err(Failure::InvalidRules);
            }
            if !spend(fuel, arguments.len()) {
                return Err(Failure::CapacityLimit);
            }
            if !parameter_arguments(arguments, parameters_only) {
                return Err(Failure::InvalidRules);
            }
            Ok(false)
        }
    }
}

fn check_rule(
    rule: &Rule,
    states: usize,
    parameters: usize,
    arity: usize,
    cap: usize,
    fuel: &mut usize,
) -> Option<Failure> {
    if rule.code.len() > cap {
        return Some(Failure::CapacityLimit);
    }
    if rule.code.is_empty() {
        return Some(Failure::InvalidRules);
    }
    let mut parameters_only = Vec::new();
    let mut failure = None;
    while parameters_only.len() < rule.code.len() {
        let instruction = &rule.code[parameters_only.len()];
        match check_instruction(
            instruction,
            states,
            parameters,
            arity,
            &parameters_only,
            fuel,
        ) {
            Ok(restricted) => parameters_only.push(restricted),
            Err(reason) => {
                failure = Some(reason);
                break;
            }
        }
    }
    failure
}

fn check_constructor(
    row: &Constructor,
    states: usize,
    parameters: usize,
    cap: usize,
    fuel: &mut usize,
) -> Option<Failure> {
    if !spend(fuel, 1) || row.arity > cap {
        return Some(Failure::CapacityLimit);
    }
    if row.rules.len() != states {
        return Some(Failure::InvalidRules);
    }
    let mut state = 0;
    let mut failure = None;
    while state < row.rules.len() {
        failure = check_rule(&row.rules[state], states, parameters, row.arity, cap, fuel);
        if failure.is_some() {
            break;
        }
        state += 1;
    }
    failure
}

fn check_program(
    constructors: &[Constructor],
    states: usize,
    parameters: usize,
    start: usize,
    cap: usize,
    fuel: &mut usize,
) -> Option<Failure> {
    if constructors.len() > cap {
        return Some(Failure::CapacityLimit);
    }
    if start >= states {
        return Some(Failure::InvalidRules);
    }
    let mut constructor = 0;
    let mut failure = None;
    while constructor < constructors.len() {
        failure = check_constructor(&constructors[constructor], states, parameters, cap, fuel);
        if failure.is_some() {
            break;
        }
        constructor += 1;
    }
    failure
}

fn arguments_rank(arguments: &[usize], values: &[usize], layout: &Layout) -> usize {
    let mut rank = 0;
    let mut index = 0;
    while index < arguments.len() {
        rank += values[arguments[index]] * layout.powers[index];
        index += 1;
    }
    rank
}

fn evaluate_instruction(
    layout: &Layout,
    machine: Machine<'_>,
    earlier: &[Vec<usize>],
    children: &[usize],
    instruction: &Instruction,
    valuation: usize,
    values: &[usize],
    fuel: &mut usize,
) -> Option<usize> {
    if !spend(fuel, 1) {
        return None;
    }
    match instruction {
        Instruction::Symbol(symbol) => {
            if !spend(fuel, machine.symbols.len()) {
                return None;
            }
            Some(machine.transition_symbol(*symbol))
        }
        Instruction::Application(left, right) => {
            Some(machine.transition_application(values[*left], values[*right]))
        }
        Instruction::Parameter(index) => Some((valuation / layout.powers[*index]) % layout.width),
        Instruction::Child {
            state,
            position,
            arguments,
        } => {
            if !spend(fuel, arguments.len()) {
                return None;
            }
            let rank = arguments_rank(arguments, values, layout);
            Some(earlier[children[*position]][*state * layout.valuations + rank])
        }
    }
}

fn evaluate_rule(
    layout: &Layout,
    machine: Machine<'_>,
    earlier: &[Vec<usize>],
    children: &[usize],
    code: &[Instruction],
    valuation: usize,
    fuel: &mut usize,
) -> Option<usize> {
    let mut values = Vec::new();
    while values.len() < code.len() {
        let instruction = &code[values.len()];
        let Some(value) = evaluate_instruction(
            layout,
            machine,
            earlier,
            children,
            instruction,
            valuation,
            &values,
            fuel,
        ) else {
            break;
        };
        values.push(value);
    }
    if values.len() != code.len() || values.is_empty() {
        None
    } else {
        Some(values[values.len() - 1])
    }
}

fn summarize_row(
    layout: &Layout,
    machine: Machine<'_>,
    earlier: &[Vec<usize>],
    children: &[usize],
    rules: &[Rule],
    fuel: &mut usize,
) -> Option<Vec<usize>> {
    let mut summary = Vec::new();
    while summary.len() < layout.summary {
        if !spend(fuel, 1) {
            break;
        }
        let state = summary.len() / layout.valuations;
        let valuation = summary.len() % layout.valuations;
        let Some(value) = evaluate_rule(
            layout,
            machine,
            earlier,
            children,
            &rules[state].code,
            valuation,
            fuel,
        ) else {
            break;
        };
        summary.push(value);
    }
    if summary.len() == layout.summary {
        Some(summary)
    } else {
        None
    }
}

fn initial_rank(layout: &Layout, initial: &[usize], fuel: &mut usize) -> Result<usize, Failure> {
    if initial.len() != layout.powers.len() {
        return Err(Failure::InvalidInput);
    }
    if !spend(fuel, initial.len()) {
        return Err(Failure::CapacityLimit);
    }
    let mut rank = 0;
    let mut index = 0;
    while index < initial.len() {
        if initial[index] >= layout.width {
            break;
        }
        rank += initial[index] * layout.powers[index];
        index += 1;
    }
    if index == initial.len() {
        Ok(rank)
    } else {
        Err(Failure::InvalidInput)
    }
}

fn proper_children(children: &[usize], earlier: usize) -> bool {
    let mut index = 0;
    while index < children.len() {
        if children[index] >= earlier {
            break;
        }
        index += 1;
    }
    index == children.len()
}

fn compute_row(
    layout: &Layout,
    machine: Machine<'_>,
    earlier: &[Vec<usize>],
    row: &Input,
    constructors: &[Constructor],
    fuel: &mut usize,
) -> Result<Vec<usize>, Failure> {
    if !spend(fuel, 1) {
        return Err(Failure::CapacityLimit);
    }
    if row.constructor >= constructors.len() {
        return Err(Failure::InvalidInput);
    }
    let constructor = &constructors[row.constructor];
    if row.children.len() != constructor.arity {
        return Err(Failure::InvalidInput);
    }
    if !spend(fuel, row.children.len()) {
        return Err(Failure::CapacityLimit);
    }
    if !proper_children(&row.children, earlier.len()) {
        return Err(Failure::InvalidInput);
    }
    match summarize_row(
        layout,
        machine,
        earlier,
        &row.children,
        &constructor.rules,
        fuel,
    ) {
        Some(summary) => Ok(summary),
        None => Err(Failure::CapacityLimit),
    }
}

fn compute(
    layout: &Layout,
    constructors: &[Constructor],
    input: &[Input],
    machine: Machine<'_>,
    fuel: &mut usize,
) -> Result<Vec<Vec<usize>>, Failure> {
    let mut previous = Vec::new();
    let mut failure = None;
    while previous.len() < input.len() {
        let row = &input[previous.len()];
        match compute_row(layout, machine, &previous, row, constructors, fuel) {
            Ok(summary) => previous.push(summary),
            Err(reason) => {
                failure = Some(reason);
                break;
            }
        }
    }
    match failure {
        Some(reason) => Err(reason),
        None => Ok(previous),
    }
}

/// Check ranked postorder input and evaluate the output restriction directly.
/// Initial parameters are states of the checked output automaton. Each input
/// row retains one table with a scalar per state and parameter valuation.
pub fn decide(
    program: Program<'_>,
    input: &[Input],
    machine: Machine<'_>,
    initial: &[usize],
    limits: Limits,
) -> Outcome {
    if input.is_empty() {
        return Outcome::InvalidInput;
    }
    let mut fuel = limits.fuel;
    let cap = limits.cells;
    if cap > MAX_CELLS {
        return Outcome::CapacityLimit;
    }
    let Some(layout) = layout(
        program.parameters,
        program.states,
        machine.accepting.len(),
        cap,
        &mut fuel,
    ) else {
        return Outcome::CapacityLimit;
    };
    if input.len() > cap / layout.summary {
        return Outcome::CapacityLimit;
    }
    if let Some(failure) = check_program(
        program.constructors,
        program.states,
        program.parameters,
        program.start,
        cap,
        &mut fuel,
    ) {
        return failure.outcome();
    }
    let rank = match initial_rank(&layout, initial, &mut fuel) {
        Ok(rank) => rank,
        Err(failure) => return failure.outcome(),
    };
    let previous = match compute(&layout, program.constructors, input, machine, &mut fuel) {
        Ok(previous) => previous,
        Err(failure) => return failure.outcome(),
    };
    let output_state = previous[previous.len() - 1][program.start * layout.valuations + rank];
    Outcome::Complete(Decision {
        output_state,
        accepted: machine.accepting[output_state],
        work: limits.fuel - fuel,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree_automata::validate;

    fn constructors() -> Vec<Constructor> {
        vec![
            Constructor {
                arity: 0,
                rules: vec![Rule {
                    code: vec![Instruction::Parameter(0)],
                }],
            },
            Constructor {
                arity: 1,
                rules: vec![Rule {
                    code: vec![
                        Instruction::Symbol(7),
                        Instruction::Parameter(0),
                        Instruction::Application(0, 1),
                        Instruction::Child {
                            state: 0,
                            position: 0,
                            arguments: vec![2],
                        },
                    ],
                }],
            },
        ]
    }

    fn input_chain() -> Vec<Input> {
        vec![
            Input {
                constructor: 0,
                children: vec![],
            },
            Input {
                constructor: 1,
                children: vec![0],
            },
            Input {
                constructor: 1,
                children: vec![1],
            },
        ]
    }

    fn parity() -> Machine<'static> {
        validate(&[], 0, &[1, 0, 1, 0], &[true, false], 0, 2).unwrap()
    }

    fn configure(constructors: &[Constructor]) -> Program<'_> {
        Program {
            constructors,
            states: 1,
            parameters: 1,
            start: 0,
        }
    }

    #[test]
    fn the_separated_parameter_follows_the_two_recursive_calls() {
        let constructors = constructors();
        let input = input_chain();
        let limits = Limits {
            cells: 16,
            fuel: 64,
        };
        let Outcome::Complete(accepted) =
            decide(configure(&constructors), &input, parity(), &[0], limits)
        else {
            panic!("expected two applications to preserve even parity");
        };
        assert!(accepted.accepted);
        assert_eq!(accepted.output_state, 0);
        assert!(matches!(
            decide(
                configure(&constructors),
                &input[..2],
                parity(),
                &[0],
                Limits {
                    cells: 16,
                    fuel: 64
                }
            ),
            Outcome::Complete(Decision {
                output_state: 1,
                accepted: false,
                ..
            })
        ));
        assert!(matches!(
            decide(
                configure(&constructors),
                &input,
                parity(),
                &[0],
                Limits { cells: 5, fuel: 64 }
            ),
            Outcome::CapacityLimit
        ));
        assert!(matches!(
            decide(
                configure(&constructors),
                &input,
                parity(),
                &[0],
                Limits {
                    cells: 16,
                    fuel: accepted.work - 1
                }
            ),
            Outcome::CapacityLimit
        ));
    }

    #[test]
    fn checks_proper_children_and_rejects_a_recursive_parameter_argument() {
        let mut constructors = constructors();
        let mut input = input_chain();
        input[1].children[0] = 1;
        assert!(matches!(
            decide(
                configure(&constructors),
                &input,
                parity(),
                &[0],
                Limits {
                    cells: 16,
                    fuel: 64
                }
            ),
            Outcome::InvalidInput
        ));
        constructors[1].rules[0].code.push(Instruction::Child {
            state: 0,
            position: 0,
            arguments: vec![3],
        });
        assert!(matches!(
            decide(
                configure(&constructors),
                &input_chain(),
                parity(),
                &[0],
                Limits {
                    cells: 16,
                    fuel: 64
                }
            ),
            Outcome::InvalidRules
        ));
    }
}
