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

fn apply(f: SourceTerm, x: SourceTerm) -> SourceTerm {
    SourceTerm::App(Box::new(f), Box::new(x))
}

fn symbol(s: &str) -> SourceTerm {
    SourceTerm::Sym(s.into())
}

fn span(l: SourceTerm, r: SourceTerm, c: Vec<SourceTerm>) -> Expr {
    Expr::Span(Span { l, r, c })
}

// Exercise the actual graph grant. The independent reference can finish
// before the graph drains, so these checks concern work and dispatch only.
#[test]
fn symbolic_work_is_independent_of_variable_spelling() {
    for reverse in [false, true] {
        let run = |slot| {
            let x = SourceTerm::Var(slot);
            let pair = |a, b| apply(apply(symbol("pair"), a), b);
            let y = SourceTerm::Var(0);
            let first = span(symbol("start"), pair(x.clone(), x), vec![]);
            let second = span(
                pair(y.clone(), apply(symbol("f"), y)),
                symbol("end"),
                vec![],
            );
            let query = Expr::Seq(Box::new(first), Box::new(second));
            measure(
                Default::default(),
                if reverse {
                    Expr::Conv(Box::new(query))
                } else {
                    query
                },
                512,
            )
        };
        let dense = run(0);
        assert!(dense.1 >= 2);
        assert_eq!(run(usize::MAX), dense);
    }
}

#[test]
fn scoped_calls_and_guards_use_indexed_candidates() {
    let x = SourceTerm::Var(17);
    let y = SourceTerm::Var(23);
    let not_equal = apply(apply(symbol("!="), x.clone()), y.clone());
    let filter = span(x, y, vec![not_equal]);
    let program = SourceProgram {
        defs: vec![("filter".into(), filter)],
        ..Default::default()
    };
    for n in [8, 32] {
        let rows = relation(n, |i| edge(i / 2, i / 2 + i % 2));
        let query = Expr::And(Box::new(rows), Box::new(Expr::Call("filter".into())));
        for root in [query.clone(), Expr::Conv(Box::new(query))] {
            let (_, probes, _) = measure(program.clone(), root, 256 * n + 128);
            assert!((n..=4 * n).contains(&probes), "{probes} probes for {n}");
        }
    }
}

#[test]
fn sorted_identity_and_empty_query_fit_small_grants() {
    let program = SourceProgram {
        sorts: vec![(
            "Any".into(),
            rwlog::SourceSortDef {
                cases: vec![],
                rest: Some((vec![], None)),
            },
        )],
        ..Default::default()
    };
    let x = SourceTerm::Var(0);
    let identity = span(x.clone(), x.clone(), vec![apply(symbol("Any"), x)]);
    for root in [identity.clone(), Expr::Conv(Box::new(identity)), Expr::Zero] {
        let mut query = start(program.clone(), root, Default::default()).unwrap();
        let mut probes = 0;
        for _ in 0..256 {
            let step = query.advance(1);
            probes += step.join_probes;
            if step.status == EngineStatus::Complete {
                break;
            }
        }
        assert_eq!(query.status(), EngineStatus::Complete);
        assert!(probes <= 1);
    }
}

#[test]
fn shared_middle_and_correlated_products_bound_candidate_probes() {
    let x = SourceTerm::Var(0);
    let choose = Expr::Or(
        Box::new(span(x.clone(), symbol("0"), vec![])),
        Box::new(span(x.clone(), symbol("1"), vec![])),
    );
    let fact = |left: &str, right: &str| Box::new(span(symbol(left), symbol(right), vec![]));
    let fixed = Expr::And(fact("0", "end"), fact("1", "end"));
    let shared = Expr::Seq(Box::new(choose), Box::new(fixed));
    let y = SourceTerm::Var(1);
    let neq = span(x.clone(), y.clone(), vec![apply(apply(symbol("!="), x), y)]);
    let diagonal = Expr::Or(fact("0", "0"), fact("1", "1"));
    let off_diagonal = Expr::Or(fact("0", "1"), fact("1", "0"));
    let square = Expr::Or(Box::new(diagonal.clone()), Box::new(off_diagonal));
    for region in [
        shared,
        Expr::And(Box::new(diagonal), Box::new(neq.clone())),
        Expr::And(Box::new(square), Box::new(neq)),
    ] {
        for root in [region.clone(), Expr::Conv(Box::new(region))] {
            let (_, probes, _) = measure(Default::default(), root, 640);
            assert!((1..=12).contains(&probes));
        }
    }
}

// The result of a shared call must be imported into separate branch scopes.
// Vary the term depth to check that a projected DAG can feed another region.
#[test]
fn shared_templates_have_linear_graph_work() {
    for depth in [2, 8, 32] {
        let x = SourceTerm::Var(3);
        let wrapped = (0..depth).fold(x.clone(), |v, _| apply(symbol("f"), v));
        let program = SourceProgram {
            defs: vec![("wrap".into(), span(x, wrapped, vec![]))],
            ..Default::default()
        };
        let call = || Box::new(Expr::Call("wrap".into()));
        let query = Expr::Seq(call(), call());
        for root in [query.clone(), Expr::Conv(Box::new(query))] {
            let (work, probes, _) = measure(program.clone(), root, 128 * depth + 256);
            assert!(probes >= 3 && work <= 128 * depth + 256);
        }
    }
}
