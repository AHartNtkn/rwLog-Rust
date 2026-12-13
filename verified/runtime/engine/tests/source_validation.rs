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
fn singleton_sort_tower_uses_the_default_startup_budget() {
    use rwlog::{
        start, Answer, EngineStatus, Expr, FamilyView, SourceProgram, SourceSortDef, SourceTerm,
        Span, ValidationBudget,
    };

    let depth = 12;
    let name = |level| format!("S{level}");
    let top = name(depth);
    let symbol = |name: &str| SourceTerm::Sym(name.into());
    let apply = |f, a| SourceTerm::App(Box::new(f), Box::new(a));
    let guard = |name, term| apply(symbol(name), term);
    let binary = |name, x, y| apply(guard(name, x), y);
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let atom = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    let mut sorts = vec![(name(0), atom("a")), ("B".into(), atom("b"))];
    for level in 1..=depth {
        let child = name(level - 1);
        sorts.push((
            name(level),
            SourceSortDef {
                cases: vec![("fork".into(), vec![Some(child.clone()), Some(child)])],
                rest: None,
            },
        ));
    }
    for compatible in [false, true] {
        let x = SourceTerm::Var(0);
        let y = SourceTerm::Var(1);
        let middle = binary("pair", x.clone(), y.clone());
        let left = span(symbol("a"), middle.clone(), vec![guard(&top, x.clone())]);
        let right = span(
            middle,
            symbol("b"),
            vec![
                guard(if compatible { "B" } else { &top }, y.clone()),
                binary("!=", x, y),
            ],
        );
        let product = Expr::Seq(Box::new(left), Box::new(right));
        let root = Expr::Call("p".into());
        let program = SourceProgram {
            defs: vec![(
                "p".into(),
                Expr::Or(Box::new(product), Box::new(root.clone())),
            )],
            sorts: sorts.clone(),
        };
        let mut query = start(program, root, ValidationBudget::default())
            .expect("the singleton tower should fit the default startup budget");
        let finished = (0..12_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the singleton guards");
        assert_eq!(finished.status, EngineStatus::Complete);
        let answers = query.answers();
        let exact_rows = finished
            .emitted
            .filter_map(|position| {
                let Answer::Family(id) = answers.get(position)? else {
                    return None;
                };
                let FamilyView::Table(rows) = answers.materialize(id, 1)? else {
                    return None;
                };
                Some(rows.len())
            })
            .collect::<Vec<_>>();
        assert_eq!(exact_rows, if compatible { vec![1] } else { vec![] });
    }
}
