use rwlog::{start, EngineStatus, Expr, Node, Query, SourceProgram, SourceTerm, Span, TermId};

fn span(l: SourceTerm, r: SourceTerm) -> Expr {
    Expr::Span(Span { l, r, c: vec![] })
}

fn numeral(query: &Query, node: impl Fn(TermId) -> Option<Node>, mut term: TermId) -> usize {
    let mut count = 0;
    loop {
        match node(term) {
            Some(Node::Sym(id)) if query.symbol(id) == Some("z") => return count,
            Some(Node::App(_, argument)) => {
                count += 1;
                term = argument;
            }
            node => panic!("expected a numeral, found {node:?}"),
        }
    }
}

fn main() {
    let limit = std::env::args()
        .nth(1)
        .map(|argument| {
            argument
                .parse()
                .expect("answer count must be a natural number")
        })
        .unwrap_or(4usize);
    let zero = SourceTerm::Sym("z".into());
    let x = SourceTerm::Var(0);
    let next = SourceTerm::App(Box::new(SourceTerm::Sym("s".into())), Box::new(x.clone()));
    let reach = Expr::Call("count".into());
    let body = Expr::Or(
        Box::new(span(zero.clone(), zero)),
        Box::new(Expr::Seq(Box::new(reach.clone()), Box::new(span(x, next)))),
    );
    let program = SourceProgram {
        defs: vec![("count".into(), body)],
        ..SourceProgram::default()
    };
    let mut query = start(program, reach, Default::default()).expect("valid counting program");
    let mut remaining = limit;
    while remaining > 0 {
        let advance = query.advance(1);
        let answers = query.answers();
        for row in advance.emitted {
            if remaining == 0 {
                break;
            }
            let rwlog::Answer::Span(row) = answers.get(row).expect("published answer") else {
                panic!("expected a recursive span");
            };
            let [(0, left), (1, right)] = row.columns.as_slice() else {
                panic!("expected a pair of numerals");
            };
            let read = |term| query.node(term);
            println!(
                "{} -> {}",
                numeral(&query, read, *left),
                numeral(&query, read, *right)
            );
            remaining -= 1;
        }
        match advance.status {
            EngineStatus::Pending => (),
            EngineStatus::Complete => break,
            EngineStatus::Failed(error) => panic!("evaluation failed: {error:?}"),
        }
    }
}
