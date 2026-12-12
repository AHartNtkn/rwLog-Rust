use rwlog_certificate::machine::{Input, Reference, Row, Step};
use rwlog_certificate::source::{Instruction, Window, APPLICATION, SYMBOL, VARIABLE};
use rwlog_term::Node;

fn span(left: usize, right: usize) -> Instruction {
    Instruction::Span {
        left,
        right,
        guards: Window { first: 0, end: 0 },
    }
}

fn run(input: Input) -> (Reference, Vec<Row>) {
    let mut machine = Reference::new(input);
    let mut rows = Vec::new();
    for _ in 0..8_000 {
        match machine.step() {
            Step::Pending => {}
            Step::Emit(id) => rows.push(machine.row(id).unwrap()),
            Step::Complete => {
                assert_eq!(machine.step(), Step::Complete);
                return (machine, rows);
            }
            Step::Malformed => panic!("valid source cannot fail"),
        }
    }
    panic!("finite test should finish");
}

fn symbol(arena: &[Node], term: usize) -> usize {
    let Node::Sym(name) = arena[term] else {
        panic!("expected symbol")
    };
    name
}

#[test]
fn ordered_cross_keeps_all_surviving_pairs() {
    let (machine, rows) = run(Input {
        terms: (0..6).map(|name| (SYMBOL, name, 0)).collect(),
        instructions: vec![
            span(0, 4),
            span(1, 4),
            span(4, 2),
            span(5, 2),
            span(4, 3),
            Instruction::Or { left: 0, right: 1 },
            Instruction::Or { left: 3, right: 4 },
            Instruction::Or { left: 2, right: 6 },
            Instruction::Seq { left: 5, right: 7 },
        ],
        guards: vec![],
        bodies: vec![],
        root: 8,
    });
    let found: Vec<_> = rows
        .iter()
        .map(|row| {
            (
                symbol(machine.nodes(), row.left),
                symbol(machine.nodes(), row.right),
            )
        })
        .collect();
    assert_eq!(found, [(0, 2), (0, 3), (1, 2), (1, 3)]);
}

#[test]
fn clash_after_unfolding_eliminates_all_call_products() {
    let (_, rows) = run(Input {
        terms: (0..3).map(|name| (SYMBOL, name, 0)).collect(),
        instructions: vec![
            span(0, 1),
            span(1, 1),
            span(2, 0),
            Instruction::Call { definition: 0 },
            Instruction::Seq { left: 3, right: 1 },
            Instruction::Or { left: 0, right: 4 },
            Instruction::Seq { left: 3, right: 2 },
        ],
        guards: vec![],
        bodies: vec![5],
        root: 6,
    });
    assert!(rows.is_empty());
}

#[test]
fn meet_reifies_both_premise_guards_after_scoped_solution() {
    let (machine, rows) = run(Input {
        terms: vec![
            (VARIABLE, usize::MAX, 0),
            (SYMBOL, 0, 0),
            (SYMBOL, 1, 0),
            (SYMBOL, 2, 0),
            (APPLICATION, 2, 0),
            (APPLICATION, 3, 1),
        ],
        instructions: vec![
            Instruction::Span {
                left: 0,
                right: 0,
                guards: Window { first: 0, end: 1 },
            },
            Instruction::Span {
                left: 1,
                right: 1,
                guards: Window { first: 1, end: 2 },
            },
            Instruction::And { left: 0, right: 1 },
            Instruction::Conv { body: 2 },
        ],
        guards: vec![4, 5],
        bodies: vec![],
        root: 3,
    });
    let [row] = rows.as_slice() else {
        panic!("expected one row")
    };
    assert_eq!(row.width, 0);
    assert_eq!(row.visible_width, 0);
    let a = row.left;
    assert_eq!(row.right, a);
    assert_eq!(symbol(machine.nodes(), a), 0);
    let actual: Vec<_> = machine.guards()[row.first_guard..row.end_guard]
        .iter()
        .map(|&id| {
            let Node::App(head, arg) = machine.nodes()[id] else {
                panic!("expected guard application")
            };
            assert_eq!(symbol(machine.nodes(), arg), symbol(machine.nodes(), a));
            symbol(machine.nodes(), head)
        })
        .collect();
    assert_eq!(actual, [1, 2]);
}

#[test]
fn early_emissions_precede_the_next_unfolding_depth() {
    let (machine, rows) = run(Input {
        terms: vec![(SYMBOL, 0, 0), (SYMBOL, 1, 0)],
        instructions: vec![
            span(0, 0),
            span(1, 1),
            Instruction::Call { definition: 0 },
            Instruction::Or { left: 2, right: 0 },
        ],
        guards: vec![],
        bodies: vec![1],
        root: 3,
    });
    let found: Vec<_> = rows
        .iter()
        .map(|row| symbol(machine.nodes(), row.left))
        .collect();
    assert_eq!(found, [0, 1, 0]);
}
