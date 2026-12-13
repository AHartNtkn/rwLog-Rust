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
    use rwlog::{start, Expr, SourceProgram, SourceSortDef, ValidationBudget};

    let depth = 28;
    let name = |level| format!("S{level}");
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
    let program = SourceProgram {
        sorts,
        ..SourceProgram::default()
    };
    assert!(start(program, Expr::Zero, ValidationBudget::default()).is_ok());
}
