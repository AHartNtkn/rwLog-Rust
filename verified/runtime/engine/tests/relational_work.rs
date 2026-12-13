//! Production work measurements. These count optimizer events separately
//! from the protected reference's enumeration of the same input.
use rwlog::{start, EngineStatus, Expr, SourceProgram, SourceTerm, Span};

fn edge(x: usize, y: usize) -> Expr {
    Expr::Span(Span {
        l: SourceTerm::Sym(format!("v{x}")),
        r: SourceTerm::Sym(format!("v{y}")),
        c: Vec::new(),
    })
}

fn relation(n: usize, row: impl Fn(usize) -> Expr) -> Expr {
    (1..n).fold(row(0), |rest, i| Expr::Or(Box::new(rest), Box::new(row(i))))
}

fn measure(program: SourceProgram, root: Expr, ceiling: usize) -> (usize, usize, usize) {
    let mut query = start(program, root, Default::default()).unwrap();
    let (mut slots, mut probes, mut reuses) = (0, 0, 0);
    let mut idle = false;
    for _ in 0..2 * ceiling + 2 {
        let step = query.advance(1);
        slots += step.graph_work;
        probes += step.join_probes;
        reuses += step.separator_reuses;
        if let EngineStatus::Failed(error) = step.status {
            panic!("work measurement failed: {error:?}");
        }
        if step.status == EngineStatus::Complete || (idle && step.graph_work == 0) {
            return (slots, probes, reuses);
        }
        idle = step.graph_work == 0;
    }
    panic!("graph exceeded {ceiling} slots");
}

fn chain_work(factors: usize, unused: usize) -> (usize, usize, usize) {
    let mut chain = edge(0, 0);
    for _ in 1..factors {
        chain = Expr::Seq(Box::new(chain), Box::new(edge(0, 0)));
    }
    let mut defs = vec![("chain".into(), chain)];
    for index in 0..unused {
        defs.push((format!("unused{index}"), Expr::Zero));
    }
    measure(
        SourceProgram {
            defs,
            ..Default::default()
        },
        Expr::Call("chain".into()),
        8 * factors + 24,
    )
}

#[test]
fn graph_credits_scale_with_the_reached_chain() {
    for factors in [8, 32] {
        let reached = chain_work(factors, 0);
        assert!(reached.1 >= factors);
        assert_eq!(chain_work(factors, 1_024), reached);
    }
}

#[test]
fn triangle_restricts_before_cross_product() {
    for n in [8, 32] {
        let first = relation(n, |x| edge(x, n));
        let second = relation(n, |y| edge(n, y));
        let diagonal = relation(n, |x| edge(x, x));
        let path = Expr::Seq(Box::new(first), Box::new(second));
        let triangle = Expr::And(Box::new(path), Box::new(diagonal));
        for query in [triangle.clone(), Expr::Conv(Box::new(triangle))] {
            let (_, probes, _) = measure(Default::default(), query, 32 * n);
            assert!(probes >= n && probes <= 3 * n, "{probes} for {n}");
        }
    }
}

#[test]
fn path_reuses_restrictions_outside_the_separator() {
    for n in [8, 32] {
        let first = relation(n, |x| edge(x, n + x % 2));
        let middle = relation(2, |z| edge(n + z, n + z));
        let last = relation(2, |z| edge(n + z, z));
        let suffix = Expr::Seq(Box::new(middle), Box::new(last));
        let path = Expr::Seq(Box::new(first), Box::new(suffix));
        for query in [path.clone(), Expr::Conv(Box::new(path))] {
            let (_, probes, reuses) = measure(Default::default(), query, 48 * n);
            assert!(probes >= n && probes <= 4 * n, "{probes} for {n}");
            assert!(reuses >= n - 1, "{reuses} for {n}");
        }
    }
}
