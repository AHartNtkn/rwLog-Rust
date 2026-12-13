use rwlog::{start, EngineStatus, Expr, SourceProgram, SourceTerm, Span};

fn edge() -> Expr {
    Expr::Span(Span {
        l: SourceTerm::Sym("q".into()),
        r: SourceTerm::Sym("q".into()),
        c: Vec::new(),
    })
}

fn graph_credits(factors: usize, unused: usize) -> usize {
    let mut chain = edge();
    for _ in 1..factors {
        chain = Expr::Seq(Box::new(chain), Box::new(edge()));
    }
    let mut defs = vec![("chain".into(), chain)];
    for index in 0..unused {
        defs.push((format!("unused{index}"), Expr::Zero));
    }
    let mut query = start(
        SourceProgram {
            defs,
            ..Default::default()
        },
        Expr::Call("chain".into()),
        Default::default(),
    )
    .unwrap();
    let mut credits = 0;
    for _ in 0..(5 * factors + 1) {
        let advance = query.advance(1);
        credits += advance.graph_work;
        if advance.status != EngineStatus::Pending {
            break;
        }
    }
    credits
}

#[test]
fn graph_credits_scale_with_the_reached_chain() {
    for factors in [8, 32] {
        let reached = graph_credits(factors, 0);
        assert!(reached > 0 && reached <= 2 * factors);
        assert_eq!(graph_credits(factors, 1_024), reached);
    }
}
