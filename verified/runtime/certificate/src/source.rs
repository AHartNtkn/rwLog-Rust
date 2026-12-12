//! Check claimed source positions against typed rwLog input.
use rwlog_graph::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
};

/// Indexed source term tag and fields. Slots keep their raw input values.
pub type TermRecord = (u8, usize, usize);

pub const VARIABLE: u8 = 0;
pub const SYMBOL: u8 = 1;
pub const APPLICATION: u8 = 2;

#[derive(Clone, Copy)]
pub enum Instruction {
    Zero,
    Span {
        left: usize,
        right: usize,
        guards: Window,
    },
    Or {
        left: usize,
        right: usize,
    },
    And {
        left: usize,
        right: usize,
    },
    Seq {
        left: usize,
        right: usize,
    },
    Conv {
        body: usize,
    },
    Call {
        definition: usize,
    },
}

#[derive(Clone, Copy)]
pub struct Window {
    pub first: usize,
    pub end: usize,
}

fn covers(window: Window, count: usize, limit: usize) -> bool {
    window.first <= window.end && window.end <= limit && window.end - window.first == count
}

#[derive(Clone, Copy)]
pub struct SortCase {
    pub head: usize,
    pub arguments: Window,
}

#[derive(Clone, Copy)]
pub struct SortDefault {
    pub excluded: Window,
    pub argument: Option<usize>,
}

#[derive(Clone, Copy)]
pub struct Sort {
    pub cases: Window,
    pub rest: Option<SortDefault>,
}

/// Preserve declaration positions while validating unique names.
#[derive(Clone, Copy)]
pub struct Bindings<'a> {
    pub names: &'a [usize],
    pub sorted: &'a [usize],
}

#[derive(Clone, Copy)]
pub struct SourceTape<'a> {
    pub symbols: &'a [String],
    pub sorted_symbols: &'a [usize],
    pub terms: &'a [TermRecord],
    pub expressions: &'a [Instruction],
    pub guards: &'a [usize],
    pub definitions: Bindings<'a>,
    pub bodies: &'a [usize],
    pub sort_names: Bindings<'a>,
    pub sorts: &'a [Sort],
    pub cases: &'a [SortCase],
    pub arguments: &'a [Option<usize>],
    pub exclusions: &'a [(usize, usize)],
    pub root: usize,
}

fn bytes_lt(left: &[u8], right: &[u8]) -> bool {
    let mut i = 0;
    while i < left.len() && i < right.len() && left[i] == right[i] {
        i += 1;
    }
    if i < left.len() && i < right.len() {
        left[i] < right[i]
    } else {
        left.len() < right.len()
    }
}

fn spelled(symbols: &[String], id: usize, spelling: &String) -> bool {
    match symbols.get(id) {
        Some(symbol) => spelling.as_bytes() == symbol.as_bytes(),
        None => false,
    }
}

fn symbol_order_at(symbols: &[String], sorted: &[usize], position: usize) -> bool {
    let current = sorted[position];
    if current >= symbols.len() {
        return false;
    }
    if position == 0 {
        return true;
    }
    let previous = sorted[position - 1];
    bytes_lt(symbols[previous].as_bytes(), symbols[current].as_bytes())
}

fn sorted_symbols(symbols: &[String], sorted: &[usize]) -> bool {
    if sorted.len() != symbols.len() {
        return false;
    }
    let mut i = 0;
    while i < sorted.len() {
        if !symbol_order_at(symbols, sorted, i) {
            return false;
        }
        i += 1;
    }
    true
}

fn binding_order_at(bindings: Bindings<'_>, symbols: usize, position: usize) -> bool {
    let Some(&current) = bindings.names.get(bindings.sorted[position]) else {
        return false;
    };
    if current >= symbols {
        return false;
    }
    if position == 0 {
        return true;
    }
    bindings.names[bindings.sorted[position - 1]] < current
}

fn sorted_bindings(bindings: Bindings<'_>, symbols: usize) -> bool {
    if bindings.sorted.len() != bindings.names.len() {
        return false;
    }
    let mut i = 0;
    while i < bindings.sorted.len() {
        if !binding_order_at(bindings, symbols, i) {
            return false;
        }
        i += 1;
    }
    true
}

struct Pending<'a, T> {
    input: &'a T,
    position: usize,
    next: Option<Box<Pending<'a, T>>>,
}

fn visit<'a, T>(
    input: &'a T,
    position: usize,
    next: Option<Box<Pending<'a, T>>>,
) -> Box<Pending<'a, T>> {
    Box::new(Pending {
        input,
        position,
        next,
    })
}

fn shape_term(tape: SourceTape<'_>, input: &SourceTerm, at: usize) -> bool {
    let mut pending = Some(visit(input, at, None));
    let mut valid = true;
    // Drain pending frames after a rejection as well, so their boxes are
    // released with the same bounded native stack.
    while let Some(frame) = pending {
        let Pending {
            input,
            position,
            next,
        } = *frame;
        pending = next;
        if valid {
            valid = match tape.terms.get(position) {
                None => false,
                Some(&(tag, first, second)) => match input {
                    SourceTerm::Var(raw) => tag == VARIABLE && first == *raw && second == 0,
                    SourceTerm::Sym(raw) => {
                        tag == SYMBOL && second == 0 && spelled(tape.symbols, first, raw)
                    }
                    SourceTerm::App(f, x) => {
                        if tag == APPLICATION && first < position && second < position {
                            let right = visit(&**x, second, pending);
                            pending = Some(visit(&**f, first, Some(right)));
                            true
                        } else {
                            false
                        }
                    }
                },
            };
        }
    }
    valid
}

fn shape_span(
    tape: SourceTape<'_>,
    input: &Span,
    left: usize,
    right: usize,
    guards: Window,
) -> bool {
    if !covers(guards, input.c.len(), tape.guards.len())
        || !shape_term(tape, &input.l, left)
        || !shape_term(tape, &input.r, right)
    {
        return false;
    }
    let mut i = 0;
    let mut valid = true;
    while valid && i < input.c.len() {
        valid = shape_term(tape, &input.c[i], tape.guards[guards.first + i]);
        i += 1;
    }
    valid
}

fn shape_expr(tape: SourceTape<'_>, input: &Expr, at: usize) -> bool {
    let mut pending = Some(visit(input, at, None));
    let mut valid = true;
    while let Some(frame) = pending {
        let Pending {
            input,
            position,
            next,
        } = *frame;
        pending = next;
        if valid {
            valid = match tape.expressions.get(position) {
                None => false,
                Some(&record) => match (input, record) {
                    (Expr::Zero, Instruction::Zero) => true,
                    (
                        Expr::Span(span),
                        Instruction::Span {
                            left,
                            right,
                            guards,
                        },
                    ) => shape_span(tape, span, left, right, guards),
                    (Expr::Or(lhs, rhs), Instruction::Or { left, right })
                    | (Expr::And(lhs, rhs), Instruction::And { left, right })
                    | (Expr::Seq(lhs, rhs), Instruction::Seq { left, right }) => {
                        if left < position && right < position {
                            let right = visit(&**rhs, right, pending);
                            pending = Some(visit(&**lhs, left, Some(right)));
                            true
                        } else {
                            false
                        }
                    }
                    (Expr::Conv(raw), Instruction::Conv { body }) => {
                        if body < position {
                            pending = Some(visit(&**raw, body, pending));
                            true
                        } else {
                            false
                        }
                    }
                    (Expr::Call(raw), Instruction::Call { definition }) => {
                        match tape.definitions.names.get(definition) {
                            Some(&id) => spelled(tape.symbols, id, raw),
                            None => false,
                        }
                    }
                    _ => false,
                },
            };
        }
    }
    valid
}

fn shape_optional_name(symbols: &[String], input: &Option<String>, stored: Option<usize>) -> bool {
    match (input, stored) {
        (None, None) => true,
        (Some(raw), Some(id)) => spelled(symbols, id, raw),
        _ => false,
    }
}

fn shape_case(tape: SourceTape<'_>, input: &SourceSortCase, stored: SortCase) -> bool {
    let (head, arguments) = input;
    if !spelled(tape.symbols, stored.head, head)
        || !covers(stored.arguments, arguments.len(), tape.arguments.len())
    {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while valid && index < arguments.len() {
        valid = shape_optional_name(
            tape.symbols,
            &arguments[index],
            tape.arguments[stored.arguments.first + index],
        );
        index += 1;
    }
    valid
}

fn shape_default(tape: SourceTape<'_>, input: &SourceSortDefault, stored: SortDefault) -> bool {
    let (excludes, argument) = input;
    if !covers(stored.excluded, excludes.len(), tape.exclusions.len())
        || !shape_optional_name(tape.symbols, argument, stored.argument)
    {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while valid && index < excludes.len() {
        let (head, arity) = &excludes[index];
        let (id, count) = tape.exclusions[stored.excluded.first + index];
        valid = *arity == count && spelled(tape.symbols, id, head);
        index += 1;
    }
    valid
}

fn shape_cases(tape: SourceTape<'_>, input: &SourceSortDef, stored: Sort) -> bool {
    if !covers(stored.cases, input.cases.len(), tape.cases.len()) {
        return false;
    }
    let mut i = 0;
    let mut valid = true;
    while valid && i < input.cases.len() {
        valid = shape_case(tape, &input.cases[i], tape.cases[stored.cases.first + i]);
        i += 1;
    }
    valid
}

fn shape_sort(tape: SourceTape<'_>, input: &SourceSortDef, stored: Sort) -> bool {
    if !shape_cases(tape, input, stored) {
        return false;
    }
    match (&input.rest, stored.rest) {
        (None, None) => true,
        (Some(raw), Some(rest)) => shape_default(tape, raw, rest),
        _ => false,
    }
}

fn shape_defs(program: &SourceProgram, tape: SourceTape<'_>) -> bool {
    let mut i = 0;
    let mut valid = true;
    while valid && i < program.defs.len() {
        let (spelling, body) = &program.defs[i];
        valid = spelled(tape.symbols, tape.definitions.names[i], spelling)
            && shape_expr(tape, body, tape.bodies[i]);
        i += 1;
    }
    valid
}

fn shape_sorts(program: &SourceProgram, tape: SourceTape<'_>) -> bool {
    let mut i = 0;
    let mut valid = true;
    while valid && i < program.sorts.len() {
        let (spelling, sort) = &program.sorts[i];
        valid = spelled(tape.symbols, tape.sort_names.names[i], spelling)
            && shape_sort(tape, sort, tape.sorts[i]);
        i += 1;
    }
    valid
}

/// Check exact source structure, string spellings, and positions.
pub fn check_source(program: &SourceProgram, query: &Expr, tape: SourceTape<'_>) -> bool {
    program.defs.len() == tape.definitions.names.len()
        && program.defs.len() == tape.bodies.len()
        && program.sorts.len() == tape.sort_names.names.len()
        && program.sorts.len() == tape.sorts.len()
        && sorted_symbols(tape.symbols, tape.sorted_symbols)
        && sorted_bindings(tape.definitions, tape.symbols.len())
        && sorted_bindings(tape.sort_names, tape.symbols.len())
        && shape_defs(program, tape)
        && shape_sorts(program, tape)
        && shape_expr(tape, query, tape.root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_exact_spelling_positions_and_sort_case_order() {
        let symbols = ["é\0∀".into(), "a".into(), "is".into(), "name".into()];
        let input = SourceProgram {
            defs: vec![(
                "name".into(),
                Expr::Span(Span {
                    l: SourceTerm::Var(usize::MAX),
                    r: SourceTerm::Sym("é\0∀".into()),
                    c: vec![SourceTerm::App(
                        Box::new(SourceTerm::Sym("is".into())),
                        Box::new(SourceTerm::Var(usize::MAX)),
                    )],
                }),
            )],
            sorts: vec![(
                "is".into(),
                SourceSortDef {
                    cases: vec![("a".into(), vec![None]), ("é\0∀".into(), vec![])],
                    rest: Some((vec![("name".into(), 2)], Some("is".into()))),
                },
            )],
        };
        let query = Expr::Conv(Box::new(Expr::Call("name".into())));
        let terms = [
            (VARIABLE, usize::MAX, 0),
            (SYMBOL, 0, 0),
            (SYMBOL, 2, 0),
            (APPLICATION, 2, 0),
        ];
        let expressions = [
            Instruction::Span {
                left: 0,
                right: 1,
                guards: Window { first: 0, end: 1 },
            },
            Instruction::Call { definition: 0 },
            Instruction::Conv { body: 1 },
        ];
        let cases = [
            SortCase {
                head: 1,
                arguments: Window { first: 0, end: 1 },
            },
            SortCase {
                head: 0,
                arguments: Window { first: 1, end: 1 },
            },
        ];
        let mut tape = SourceTape {
            symbols: &symbols,
            sorted_symbols: &[1, 2, 3, 0],
            terms: &terms,
            expressions: &expressions,
            guards: &[3],
            definitions: Bindings {
                names: &[3],
                sorted: &[0],
            },
            bodies: &[0],
            sort_names: Bindings {
                names: &[2],
                sorted: &[0],
            },
            sorts: &[Sort {
                cases: Window { first: 0, end: 2 },
                rest: Some(SortDefault {
                    excluded: Window { first: 0, end: 1 },
                    argument: Some(2),
                }),
            }],
            cases: &cases,
            arguments: &[None],
            exclusions: &[(3, 2)],
            root: 2,
        };

        assert!(check_source(&input, &query, tape));
        assert!(!check_source(
            &input,
            &Expr::Conv(Box::new(Expr::Call("Name".into()))),
            tape
        ));

        tape.sorted_symbols = &[1, 2, 2, 0];
        assert!(!check_source(&input, &query, tape));
        tape.sorted_symbols = &[1, 2, 3, 0];

        let wrong_terms = [
            (VARIABLE, 0, 0),
            (SYMBOL, 0, 0),
            (SYMBOL, 2, 0),
            (APPLICATION, 2, 0),
        ];
        tape.terms = &wrong_terms;
        assert!(!check_source(&input, &query, tape));
        tape.terms = &terms;

        let wrong_call = [
            expressions[0],
            Instruction::Call { definition: 1 },
            expressions[2],
        ];
        tape.expressions = &wrong_call;
        assert!(!check_source(&input, &query, tape));
        tape.expressions = &expressions;

        let wrong_sort = [cases[1], cases[0]];
        tape.cases = &wrong_sort;
        assert!(!check_source(&input, &query, tape));
    }
}
