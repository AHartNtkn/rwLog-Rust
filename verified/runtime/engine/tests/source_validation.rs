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
