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
    /// Preserve declaration order, including shadowed names.
    pub sort_names: &'a [usize],
    pub sorts: &'a [Sort],
    pub cases: &'a [SortCase],
    pub arguments: &'a [Option<usize>],
    pub exclusions: &'a [(usize, usize)],
    pub root: usize,
}

/// Read the original name's UTF-8 bytes at the typed source boundary.
pub(crate) trait NameBytes {
    fn bytes<'a>(&self, spelling: &'a String) -> &'a [u8];
}

pub(crate) struct Utf8Bytes;

impl NameBytes for Utf8Bytes {
    fn bytes<'a>(&self, spelling: &'a String) -> &'a [u8] {
        spelling.as_bytes()
    }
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

fn spelled<Names: NameBytes>(
    names: &Names,
    symbols: &[String],
    id: usize,
    spelling: &String,
) -> bool {
    match symbols.get(id) {
        Some(symbol) => names.bytes(spelling) == names.bytes(symbol),
        None => false,
    }
}

fn symbol_order_at<Names: NameBytes>(
    names: &Names,
    symbols: &[String],
    sorted: &[usize],
    position: usize,
) -> bool {
    let current = sorted[position];
    if current >= symbols.len() {
        return false;
    }
    if position == 0 {
        return true;
    }
    let previous = sorted[position - 1];
    bytes_lt(
        names.bytes(&symbols[previous]),
        names.bytes(&symbols[current]),
    )
}

fn sorted_symbols<Names: NameBytes>(names: &Names, symbols: &[String], sorted: &[usize]) -> bool {
    if sorted.len() != symbols.len() {
        return false;
    }
    let mut i = 0;
    while i < sorted.len() {
        if !symbol_order_at(names, symbols, sorted, i) {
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

fn shape_term<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &SourceTerm,
    at: usize,
) -> bool {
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
                        tag == SYMBOL && second == 0 && spelled(names, tape.symbols, first, raw)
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

fn shape_span<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &Span,
    left: usize,
    right: usize,
    guards: Window,
) -> bool {
    if !covers(guards, input.c.len(), tape.guards.len())
        || !shape_term(names, tape, &input.l, left)
        || !shape_term(names, tape, &input.r, right)
    {
        return false;
    }
    let mut i = 0;
    let mut valid = true;
    while valid && i < input.c.len() {
        valid = shape_term(names, tape, &input.c[i], tape.guards[guards.first + i]);
        i += 1;
    }
    valid
}

fn shape_expr<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &Expr,
    at: usize,
) -> bool {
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
                    ) => shape_span(names, tape, span, left, right, guards),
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
                            Some(&id) => spelled(names, tape.symbols, id, raw),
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

fn shape_optional_name<Names: NameBytes>(
    names: &Names,
    symbols: &[String],
    input: &Option<String>,
    stored: Option<usize>,
) -> bool {
    match (input, stored) {
        (None, None) => true,
        (Some(raw), Some(id)) => spelled(names, symbols, id, raw),
        _ => false,
    }
}

fn shape_case<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &SourceSortCase,
    stored: SortCase,
) -> bool {
    let (head, arguments) = input;
    if !spelled(names, tape.symbols, stored.head, head)
        || !covers(stored.arguments, arguments.len(), tape.arguments.len())
    {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while valid && index < arguments.len() {
        valid = shape_optional_name(
            names,
            tape.symbols,
            &arguments[index],
            tape.arguments[stored.arguments.first + index],
        );
        index += 1;
    }
    valid
}

fn shape_default<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &SourceSortDefault,
    stored: SortDefault,
) -> bool {
    let (excludes, argument) = input;
    if !covers(stored.excluded, excludes.len(), tape.exclusions.len())
        || !shape_optional_name(names, tape.symbols, argument, stored.argument)
    {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while valid && index < excludes.len() {
        let (head, arity) = &excludes[index];
        let (id, count) = tape.exclusions[stored.excluded.first + index];
        valid = *arity == count && spelled(names, tape.symbols, id, head);
        index += 1;
    }
    valid
}

fn shape_cases<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &SourceSortDef,
    stored: Sort,
) -> bool {
    if !covers(stored.cases, input.cases.len(), tape.cases.len()) {
        return false;
    }
    let mut i = 0;
    let mut valid = true;
    while valid && i < input.cases.len() {
        valid = shape_case(
            names,
            tape,
            &input.cases[i],
            tape.cases[stored.cases.first + i],
        );
        i += 1;
    }
    valid
}

fn shape_sort<Names: NameBytes>(
    names: &Names,
    tape: SourceTape<'_>,
    input: &SourceSortDef,
    stored: Sort,
) -> bool {
    if !shape_cases(names, tape, input, stored) {
        return false;
    }
    match (&input.rest, stored.rest) {
        (None, None) => true,
        (Some(raw), Some(rest)) => shape_default(names, tape, raw, rest),
        _ => false,
    }
}

fn shape_defs<Names: NameBytes>(
    names: &Names,
    program: &SourceProgram,
    tape: SourceTape<'_>,
) -> bool {
    let mut i = 0;
    let mut valid = true;
    while valid && i < program.defs.len() {
        let (spelling, body) = &program.defs[i];
        valid = spelled(names, tape.symbols, tape.definitions.names[i], spelling)
            && shape_expr(names, tape, body, tape.bodies[i]);
        i += 1;
    }
    valid
}

fn shape_sorts<Names: NameBytes>(
    names: &Names,
    program: &SourceProgram,
    tape: SourceTape<'_>,
) -> bool {
    let mut i = 0;
    let mut valid = true;
    while valid && i < program.sorts.len() {
        let (spelling, sort) = &program.sorts[i];
        valid = spelled(names, tape.symbols, tape.sort_names[i], spelling)
            && shape_sort(names, tape, sort, tape.sorts[i]);
        i += 1;
    }
    valid
}

pub(crate) fn check_source_with_names<Names: NameBytes>(
    names: &Names,
    program: &SourceProgram,
    query: &Expr,
    tape: SourceTape<'_>,
) -> bool {
    program.defs.len() == tape.definitions.names.len()
        && program.defs.len() == tape.bodies.len()
        && program.sorts.len() == tape.sort_names.len()
        && program.sorts.len() == tape.sorts.len()
        && sorted_symbols(names, tape.symbols, tape.sorted_symbols)
        && sorted_bindings(tape.definitions, tape.symbols.len())
        && shape_defs(names, program, tape)
        && shape_sorts(names, program, tape)
        && shape_expr(names, tape, query, tape.root)
}

/// Check exact source structure, string spellings, and positions.
pub fn check_source(program: &SourceProgram, query: &Expr, tape: SourceTape<'_>) -> bool {
    check_source_with_names(&Utf8Bytes, program, query, tape)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_source_distinguishes_utf8_spellings() {
        let symbols = ["e\u{301}".to_owned(), "é".to_owned()];
        let program = SourceProgram {
            defs: vec![(symbols[1].clone(), Expr::Zero)],
            sorts: vec![],
        };
        let query = Expr::Call(symbols[1].clone());
        let tape = SourceTape {
            symbols: &symbols,
            sorted_symbols: &[0, 1],
            terms: &[],
            expressions: &[Instruction::Zero, Instruction::Call { definition: 0 }],
            guards: &[],
            definitions: Bindings {
                names: &[1],
                sorted: &[0],
            },
            bodies: &[0],
            sort_names: &[],
            sorts: &[],
            cases: &[],
            arguments: &[],
            exclusions: &[],
            root: 1,
        };
        assert!(check_source(&program, &query, tape));
        assert!(!check_source(
            &program,
            &Expr::Call(symbols[0].clone()),
            tape
        ));
        assert!(!check_source(
            &program,
            &query,
            SourceTape {
                sorted_symbols: &[1, 0],
                ..tape
            }
        ));
    }
}
