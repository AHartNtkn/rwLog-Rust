use rwlog::{
    start, EngineStatus, Expr, Node, SourceProgram, SourceSortDef, SourceTerm, Span,
    ValidationBudget,
};

#[test]
fn public_query_reduces_constraints_before_publication() {
    let sort = "型\0 / 🏷";
    let excluded = "除外 🚫";
    let program = SourceProgram {
        defs: Vec::new(),
        sorts: vec![(
            sort.into(),
            SourceSortDef {
                cases: Vec::new(),
                rest: Some((vec![(excluded.into(), 0)], None)),
            },
        )],
    };
    let symbol = |name: &str| SourceTerm::Sym(name.into());
    let guarded = |left, right, arguments: Vec<_>| {
        Expr::Span(Span {
            l: left,
            r: symbol(right),
            c: arguments
                .into_iter()
                .map(|argument| SourceTerm::App(Box::new(symbol(sort)), Box::new(argument)))
                .collect(),
        })
    };
    let query = Expr::Or(
        Box::new(guarded(
            symbol("a"),
            "yes",
            vec![
                SourceTerm::App(
                    Box::new(symbol("term-only 🧩")),
                    Box::new(symbol("argument")),
                ),
                symbol("accepted"),
            ],
        )),
        Box::new(Expr::Or(
            Box::new(guarded(
                SourceTerm::Var(19),
                "no",
                vec![SourceTerm::Var(19), symbol("accepted"), symbol(excluded)],
            )),
            Box::new(guarded(
                SourceTerm::Var(19),
                "open",
                vec![
                    symbol("accepted"),
                    SourceTerm::Var(19),
                    symbol("accepted"),
                    SourceTerm::App(Box::new(symbol("box")), Box::new(SourceTerm::Var(19))),
                ],
            )),
        )),
    );
    let mut cursor = start(program, query, ValidationBudget::default()).unwrap();
    for _ in 0..4096 {
        if cursor.advance(1).status != EngineStatus::Pending {
            break;
        }
    }
    assert_eq!(cursor.status(), EngineStatus::Complete);
    let mut results: Vec<_> = cursor
        .answers()
        .iter()
        .map(|answer| {
            let (_, right) = answer
                .columns
                .iter()
                .find(|(column, _)| *column == 1)
                .unwrap();
            let Some(Node::Sym(symbol)) = cursor.node(*right) else {
                panic!("expected ground output");
            };
            (cursor.symbol(symbol).unwrap(), answer.constraints.len())
        })
        .collect();
    results.sort_unstable();
    assert_eq!(results, [("open", 2), ("yes", 0)]);
}

#[test]
fn empty_declared_sort_blocks_recursive_open_guard() {
    let sym = |name: &str| SourceTerm::Sym(name.into());
    let app = |name: &str, term| SourceTerm::App(Box::new(sym(name)), Box::new(term));
    let seed = Expr::Span(Span {
        l: SourceTerm::Var(0),
        r: sym("seed"),
        c: Vec::new(),
    });
    let growth = Expr::Span(Span {
        l: SourceTerm::Var(0),
        r: app("grow", SourceTerm::Var(1)),
        c: vec![app("Never", app("box", SourceTerm::Var(1)))],
    });
    let program = SourceProgram {
        defs: vec![(
            "loop".into(),
            Expr::Or(
                Box::new(seed),
                Box::new(Expr::Seq(
                    Box::new(Expr::Call("loop".into())),
                    Box::new(growth),
                )),
            ),
        )],
        sorts: vec![(
            "Never".into(),
            SourceSortDef {
                cases: vec![("box".into(), vec![Some("undeclared".into())])],
                rest: None,
            },
        )],
    };
    let expression = Expr::Conv(Box::new(Expr::Conv(Box::new(Expr::Call("loop".into())))));
    let mut query = start(program, expression, ValidationBudget::default()).unwrap();
    for _ in 0..4096 {
        if query.advance(1).status != EngineStatus::Pending {
            break;
        }
    }
    assert_eq!(query.status(), EngineStatus::Complete);
    let [seed] = query.answers() else {
        panic!("only the seed may be published");
    };
    assert!(seed.constraints.is_empty());
    let (_, right) = seed
        .columns
        .iter()
        .find(|(column, _)| *column == 1)
        .unwrap();
    let Some(Node::Sym(symbol)) = query.node(*right) else {
        panic!("expected the seed atom");
    };
    assert_eq!(query.symbol(symbol), Some("seed"));
}

#[test]
fn deep_source_uses_bounded_native_stack_during_startup() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            use rwlog::{Expr, SourceProgram, SourceTerm, Span};
            let mut term = SourceTerm::Var(usize::MAX);
            for _ in 0..8_000 {
                term = SourceTerm::App(Box::new(SourceTerm::Sym("f".into())), Box::new(term));
            }
            let mut query = Expr::Span(Span {
                l: term,
                r: SourceTerm::Var(usize::MAX),
                c: vec![],
            });
            for _ in 0..16_000 {
                query = Expr::Conv(Box::new(query));
            }
            assert!(rwlog::start(SourceProgram::default(), query, Default::default()).is_ok());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn startup_accepts_shadowed_sort_declarations() {
    let program = SourceProgram {
        defs: Vec::new(),
        sorts: vec![
            (
                "Repeated".into(),
                SourceSortDef {
                    cases: vec![],
                    rest: None,
                },
            ),
            (
                "Repeated".into(),
                SourceSortDef {
                    cases: vec![],
                    rest: None,
                },
            ),
        ],
    };
    let opened = start(program, Expr::Zero, ValidationBudget::default());
    assert!(opened.is_ok(), "{:?}", opened.err());
}
