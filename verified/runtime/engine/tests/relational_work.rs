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

#[derive(Debug, Eq, PartialEq)]
enum Stop {
    GraphIdle,
    Complete,
    CreditLimit,
}

fn measure_to_stop(
    program: SourceProgram,
    root: Expr,
    ceiling: usize,
) -> ((usize, usize, usize), Stop) {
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
        if step.status == EngineStatus::Complete {
            return ((slots, probes, reuses), Stop::Complete);
        }
        if idle && step.graph_work == 0 {
            return ((slots, probes, reuses), Stop::GraphIdle);
        }
        idle = step.graph_work == 0;
    }
    ((slots, probes, reuses), Stop::CreditLimit)
}

fn measure(program: SourceProgram, root: Expr, ceiling: usize) -> (usize, usize, usize) {
    let (counts, stop) = measure_to_stop(program, root, ceiling);
    assert_ne!(stop, Stop::CreditLimit, "graph exceeded {ceiling} slots");
    counts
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

fn boolean_product(coordinates: usize, fixed: bool) -> Expr {
    let x = SourceTerm::Var(0);
    let coordinate = Expr::Or(
        Box::new(span(x.clone(), apply(symbol("0"), x.clone()), vec![])),
        Box::new(span(x.clone(), apply(symbol("1"), x), vec![])),
    );
    let mut choices = if coordinates == 0 {
        span(SourceTerm::Var(0), SourceTerm::Var(0), vec![])
    } else {
        coordinate.clone()
    };
    let mut word = symbol("nil");
    for position in 0..coordinates {
        if position != 0 {
            choices = Expr::Seq(Box::new(choices), Box::new(coordinate.clone()));
        }
        word = apply(symbol(if position % 2 == 0 { "0" } else { "1" }), word);
    }
    if !fixed {
        return choices;
    }
    Expr::And(
        Box::new(choices),
        Box::new(span(symbol("nil"), word, vec![])),
    )
}

// Charge actual public readout operations. Visit both symbols per product
// layer once, or walk both point endpoints through the borrowed term DAG.
fn measure_readout(query: &rwlog::Query, family: &rwlog::Factors<'_>, limit: usize) {
    let mut budget = limit;
    let mut current = family.root;
    loop {
        budget = budget
            .checked_sub(1)
            .expect("family readout exceeded budget");
        match current {
            rwlog::Cell::Identity => break,
            rwlog::Cell::Product(a, b, tail, _) => {
                std::hint::black_box((query.symbol(a).unwrap(), query.symbol(b).unwrap()));
                let Some(id) = tail else { break };
                current = family.cell(id);
            }
            rwlog::Cell::Point(x, y) => {
                let mut pending = vec![x, y];
                while let Some(id) = pending.pop() {
                    budget = budget.checked_sub(1).expect("DAG readout exceeded budget");
                    match family.term(id).unwrap() {
                        (2, f, arg) => pending.extend([f, arg]),
                        (1, name, _) => {
                            std::hint::black_box(query.symbol(name).unwrap());
                        }
                        _ => panic!("workload expected a ground point"),
                    }
                }
                break;
            }
            _ => panic!("no readable family"),
        }
    }
}

#[test]
fn boolean_products_publish_in_linear_total_work() {
    for n in [0, 1, 8, 16, 32, 128] {
        for fixed in [false, true] {
            for named in [false, true] {
                for reverse in [false, true] {
                    for grant in [1, 4096] {
                        let product = boolean_product(n, fixed);
                        let mut program = SourceProgram::default();
                        let root = if named {
                            program.defs.push(("bits".into(), product));
                            Expr::Call("bits".into())
                        } else {
                            product
                        };
                        let root = if reverse {
                            Expr::Conv(Box::new(root))
                        } else {
                            root
                        };
                        let mut query = start(program, root, Default::default()).unwrap();
                        let mut spent = 0;
                        let mut records = None;
                        // Include every slot, even those reserved for the reference.
                        loop {
                            let step = query.advance(grant);
                            spent += step.spent;
                            assert!(
                                step.spent > 0 && spent <= 5 * n + 12,
                                "{n} bits consumed {spent}"
                            );
                            for index in step.emitted {
                                if let Some(rwlog::Answer::Factored(family)) =
                                    query.answers().get(index)
                                {
                                    measure_readout(&query, &family, 2 * n + 3);
                                    records = Some(family.records());
                                }
                            }
                            if step.status == EngineStatus::Complete {
                                break;
                            }
                        }
                        assert!(
                            records.is_some_and(|size| size <= 4 * n + 5),
                            "no compact publication within budget for {n} bits"
                        );
                    }
                }
            }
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

// A mixed union also exercises the general region join. Its sibling is
// outside the compact product representation, so the join must specialize
// the named demand even when it cannot close the enclosing expression.
#[test]
fn mixed_union_restricts_the_named_product_before_enumeration() {
    for n in [8, 16, 32, 64] {
        for reverse in [false, true] {
            let program = SourceProgram {
                defs: vec![("bits".into(), boolean_product(n, true))],
                ..Default::default()
            };
            let call = Expr::Call("bits".into());
            let mixed = Expr::Or(Box::new(call), Box::new(edge(0, 1)));
            let root = if reverse {
                Expr::Conv(Box::new(mixed))
            } else {
                mixed
            };
            let (work, probes, _) = measure(program, root, 192 * n + 256);
            assert!(
                (n..=n + 8).contains(&probes),
                "{n} bits, {probes} probes, {work} slots"
            );
        }
    }
}

// Measure public completion and bounded table access with the protected
// cursor active. These recursive definitions never run out of unfoldings.
fn closure_work(program: SourceProgram, term_count: usize, instructions: usize, budget: usize) {
    demand_work(
        program,
        Expr::Call("p".into()),
        term_count,
        instructions,
        budget,
    );
}

fn demand_work(
    program: SourceProgram,
    expr: Expr,
    term_count: usize,
    instructions: usize,
    budget: usize,
) {
    let mut query = start(program, expr, Default::default()).unwrap();
    let width = term_count + 1;
    let limit = instructions * width * width * budget;
    let mut spent = 0;
    let mut sealed = false;
    loop {
        let step = query.advance(if spent % 2 == 0 { 1 } else { 4096 });
        spent += step.spent;
        assert!(step.spent > 0 && spent <= limit, "used {spent} of {limit}");
        for index in step.emitted {
            if let Some(rwlog::Answer::Finite(table)) = query.answers().get(index) {
                for x in 0..table.terms().len() {
                    for y in 0..table.terms().len() {
                        std::hint::black_box(table.contains(x, y));
                    }
                }
                sealed = true;
            }
        }
        if step.status == EngineStatus::Complete {
            break;
        }
    }
    assert!(sealed, "no indexed family in {spent} slots");
    eprintln!("{instructions} instructions, {term_count} terms, {spent} slots (ceiling {limit})");
}

#[test]
fn recursive_producer_and_replay_work() {
    let call = |s: &str| Expr::Call(s.into());
    let program = |defs| SourceProgram {
        defs,
        ..Default::default()
    };
    closure_work(
        program(vec![("p".into(), call("q")), ("q".into(), call("p"))]),
        0,
        3,
        5,
    );
    let seed = span(symbol("a"), symbol("b"), vec![]);
    let looped = Expr::Or(Box::new(seed), Box::new(call("p")));
    closure_work(program(vec![("p".into(), looped)]), 2, 4, 5);
    // A consumer above a forward call revisits a compound endpoint through
    // a converse and intersection. Measure subscription and wake-up costs.
    let term = apply(symbol("f"), symbol("a"));
    let seed = span(term.clone(), symbol("b"), vec![]);
    let reverse = span(symbol("b"), term, vec![]);
    let from = |name| Box::new(Expr::Conv(Box::new(call(name))));
    let p = Expr::Or(Box::new(seed), from("q"));
    let q = Expr::And(from("p"), Box::new(reverse));
    closure_work(program(vec![("p".into(), p), ("q".into(), q)]), 4, 9, 4);
    // Nonlinear recursion reads a single shared producer as both operands.
    for n in [2, 4, 8] {
        let edges = relation(n, |i| edge(i, (i + 1) % n));
        let twice = Expr::Seq(Box::new(call("p")), Box::new(call("p")));
        let body = Expr::Or(Box::new(edges), Box::new(twice));
        closure_work(program(vec![("p".into(), body)]), n, 2 * n + 4, 7);
    }
}

fn producer() -> Expr {
    Expr::Call("p".into())
}

fn constructor_chain() -> SourceProgram {
    let x = SourceTerm::Var(0);
    let push = span(x.clone(), apply(symbol("s"), x), vec![]);
    let seed = span(symbol("z"), symbol("z"), vec![]);
    let step = Expr::Seq(Box::new(producer()), Box::new(push));
    SourceProgram {
        defs: vec![("p".into(), Expr::Or(Box::new(seed), Box::new(step)))],
        ..Default::default()
    }
}

fn restriction(depth: usize, name: &str) -> Box<Expr> {
    let mut output = apply(symbol(name), symbol("z"));
    for _ in 1..depth {
        output = apply(symbol("s"), output);
    }
    Box::new(span(symbol("z"), output, vec![]))
}

// Count the service needed to reach increasing constructor depths without
// a finite restriction. Count repeated prefix emissions against the budget.
#[test]
fn open_producer_latency() {
    let mut query = start(constructor_chain(), producer(), Default::default()).unwrap();
    let mut spent = 0;
    let mut deepest = 0;
    for depth in [1, 2, 4, 8] {
        while deepest < depth {
            let step = query.advance(32);
            spent += step.spent;
            assert!(
                step.spent != 0 && spent <= 512 + 32 * depth * depth * depth,
                "depth {depth}, {spent} slots"
            );
            for index in step.emitted {
                if let Some(rwlog::Answer::Span(row)) = query.answers().get(index) {
                    for (_, mut id) in row.columns {
                        let mut length = 0;
                        while let Some(rwlog::Node::App(_, child)) = query.node(id) {
                            id = child;
                            length += 1;
                        }
                        deepest = deepest.max(length);
                    }
                }
            }
        }
        eprintln!("depth {depth} after {spent} slots");
    }
}

// Compare a requested singleton with a constructor conflict at increasing depths.
#[test]
fn restricted_recursive_work() {
    for depth in [1, 4, 8, 16] {
        for name in ["s", "t"] {
            demand_work(
                constructor_chain(),
                Expr::And(Box::new(producer()), restriction(depth, name)),
                4 + depth + usize::from(name == "t"),
                8,
                3,
            );
        }
    }
}

// The two consumers share a producer, but have different syntax, opposite
// operand orders and overlapping demands. Count service through both reads.
#[test]
fn shared_restricted_work() {
    for depth in [1, 4, 8, 16] {
        let left = Expr::And(Box::new(producer()), restriction(depth, "s"));
        let right = Expr::Conv(Box::new(Expr::And(
            restriction(depth, "s"),
            Box::new(producer()),
        )));
        demand_work(
            constructor_chain(),
            Expr::Or(Box::new(left), Box::new(right)),
            4 + depth,
            13,
            3,
        );
    }
}
