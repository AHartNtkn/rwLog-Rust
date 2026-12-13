use std::collections::BTreeSet;

use rwlog::{
    start, Answer, AnswerFamily, EngineStatus, Expr, FamilyNode, FamilyView, Node, Query,
    SourceProgram, SourceSortDef, SourceTerm, Span, TermId,
};

fn symbol(name: &str) -> SourceTerm {
    SourceTerm::Sym(name.into())
}

fn unary_term(argument: &str) -> SourceTerm {
    SourceTerm::App(Box::new(symbol("f")), Box::new(symbol(argument)))
}

fn guarded_edge(left: &str, right: &str, guard_argument: &str) -> Expr {
    Expr::Span(Span {
        l: unary_term(left),
        r: unary_term(right),
        c: vec![SourceTerm::App(
            Box::new(symbol("Good")),
            Box::new(unary_term(guard_argument)),
        )],
    })
}

fn call(name: &str) -> Expr {
    Expr::Call(name.into())
}

fn guarded_reachability(unused_definitions: usize) -> Query {
    let edges = Expr::Or(
        Box::new(guarded_edge("p", "q", "yes")),
        Box::new(Expr::Or(
            Box::new(guarded_edge("q", "r", "yes")),
            Box::new(guarded_edge("r", "s", "no")),
        )),
    );
    let closure = Expr::Or(
        Box::new(call("edge")),
        Box::new(Expr::Seq(Box::new(call("reach")), Box::new(call("edge")))),
    );
    let mut defs: Vec<_> = (0..unused_definitions)
        .map(|index| (format!("unused_{index}"), Expr::Zero))
        .collect();
    defs.extend([("edge".into(), edges), ("reach".into(), closure)]);
    let source = SourceProgram {
        defs,
        sorts: vec![
            (
                "Good".into(),
                SourceSortDef {
                    cases: vec![("f".into(), vec![Some("Allowed".into())])],
                    rest: None,
                },
            ),
            (
                "Allowed".into(),
                SourceSortDef {
                    cases: vec![("yes".into(), vec![])],
                    rest: None,
                },
            ),
        ],
    };
    start(source, call("reach"), Default::default()).expect("guarded reachability is well formed")
}

fn unary_argument<'query>(
    query: &'query Query,
    answers: &AnswerFamily<'_>,
    term: TermId,
) -> &'query str {
    let Some(Node::App(function, argument)) = answers.source_node(term) else {
        panic!("expected a compound term in the accepted closure");
    };
    let (Some(Node::Sym(function)), Some(Node::Sym(argument))) =
        (answers.source_node(function), answers.source_node(argument))
    else {
        panic!("expected two symbol children in the accepted closure");
    };
    assert_eq!(query.symbol(function), Some("f"));
    query.symbol(argument).expect("a checked source symbol")
}

fn assert_optimizer_completes_with_budget_chunks(
    mut query: Query,
    chunks: impl Iterator<Item = usize>,
) -> usize {
    let mut spent = 0;
    let mut graph_work = 0;
    for budget in chunks.take(4_000) {
        let report = query.advance(budget);
        assert!(report.graph_work <= report.spent);
        assert!(report.spent <= budget);
        spent += report.spent;
        graph_work += report.graph_work;
        match report.status {
            EngineStatus::Pending => {
                assert_eq!(report.spent, budget);
                assert!(spent - graph_work >= spent / 2);
            }
            EngineStatus::Complete => break,
            EngineStatus::Failed(error) => panic!("guarded reachability failed: {error:?}"),
        }
    }
    assert!(graph_work > 1, "the native optimizer never resumed");
    assert_eq!(query.status(), EngineStatus::Complete);

    let answers = query.answers();
    let mut family = (0..answers.len())
        .find_map(|index| match answers.get(index) {
            Some(Answer::Family(id)) => Some(id),
            _ => None,
        })
        .expect("the native optimizer submitted a certified closure");
    while let Some(FamilyNode::Alias(body)) = answers.node(family) {
        family = body;
    }
    assert!(matches!(answers.node(family), Some(FamilyNode::Table(_))));
    let pairs: BTreeSet<_> = (0..)
        .map_while(|index| answers.ground_pair(family, index))
        .map(|(left, right)| {
            (
                unary_argument(&query, &answers, left),
                unary_argument(&query, &answers, right),
            )
        })
        .collect();
    assert_eq!(pairs, BTreeSet::from([("p", "q"), ("p", "r"), ("q", "r")]));
    graph_work
}

#[test]
fn single_credit_advances_resume_guarded_recursive_optimization() {
    assert_optimizer_completes_with_budget_chunks(guarded_reachability(0), std::iter::repeat(1));
}

#[test]
fn uneven_advance_budgets_share_work_with_the_protected_lane() {
    // A zero-credit advance follows every chance to prepare a late offer.
    assert_optimizer_completes_with_budget_chunks(
        guarded_reachability(0),
        [0, 1, 0, 3, 0, 1, 0, 2].into_iter().cycle(),
    );
}

#[test]
fn unrelated_definitions_do_not_cost_native_table_work() {
    let unpadded = assert_optimizer_completes_with_budget_chunks(
        guarded_reachability(0),
        std::iter::repeat(1),
    );
    let padded = assert_optimizer_completes_with_budget_chunks(
        guarded_reachability(1_024),
        std::iter::repeat(1),
    );
    assert_eq!(padded, unpadded);
}

#[test]
fn restricted_sequence_skips_an_infinite_unrelated_branch() {
    let pair = |name| {
        Expr::Span(Span {
            l: symbol(name),
            r: symbol(name),
            c: vec![],
        })
    };
    let grow = Expr::Span(Span {
        l: SourceTerm::Var(0),
        r: SourceTerm::App(Box::new(symbol("s")), Box::new(SourceTerm::Var(0))),
        c: vec![],
    });
    let chain = Expr::Or(
        Box::new(pair("b")),
        Box::new(Expr::Seq(Box::new(call("chain")), Box::new(grow))),
    );
    let p = Expr::Or(Box::new(pair("a")), Box::new(call("chain")));
    let source = SourceProgram {
        defs: vec![("chain".into(), chain), ("p".into(), p)],
        sorts: vec![],
    };
    let roots = [
        Expr::Seq(Box::new(pair("a")), Box::new(call("p"))),
        Expr::Seq(
            Box::new(Expr::Conv(Box::new(call("p")))),
            Box::new(pair("a")),
        ),
    ];
    for root in roots {
        let mut query =
            start(source.clone(), root, Default::default()).expect("well-formed source");
        let finished = (0..2_000)
            .map(|_| query.advance(1))
            .find(|report| report.status != EngineStatus::Pending)
            .expect("the native producer should finish the restricted sequence");
        assert_eq!(finished.status, EngineStatus::Complete);
        let answers = query.answers();
        assert!(finished.emitted.into_iter().any(|index| {
            let Some(Answer::Family(id)) = answers.get(index) else {
                return false;
            };
            matches!(answers.node(id), Some(FamilyNode::Table(_)))
        }));
    }
}

#[test]
fn projected_symbolic_demands_offer_exact_tables_in_both_directions() {
    let span = |l, r| Expr::Span(Span { l, r, c: vec![] });
    let app = |name, arg| SourceTerm::App(Box::new(symbol(name)), Box::new(arg));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let union = |left, right| Expr::Or(Box::new(left), Box::new(right));
    let conv = |expr| Expr::Conv(Box::new(expr));
    let x = SourceTerm::Var(0);

    let grow = union(
        span(symbol("b"), symbol("b")),
        seq(call("grow"), span(x.clone(), app("h", x.clone()))),
    );
    let fixed = app("f", symbol("a"));
    let p = union(
        call("p"),
        union(
            span(fixed.clone(), fixed),
            seq(span(app("g", x.clone()), symbol("b")), call("grow")),
        ),
    );
    let source = SourceProgram {
        defs: vec![("grow".into(), grow), ("p".into(), p)],
        ..SourceProgram::default()
    };
    let pattern = app("f", x);
    let roots = [
        seq(conv(span(pattern.clone(), symbol("a"))), call("p")),
        seq(
            seq(conv(call("p")), conv(span(symbol("a"), pattern))),
            span(symbol("a"), symbol("a")),
        ),
    ];
    for root in roots {
        let mut query =
            start(source.clone(), root, Default::default()).expect("well-formed source");
        let finished = (0..3_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native producer should close the projected demand");
        assert_eq!(finished.status, EngineStatus::Complete);
        let answers = query.answers();
        assert!(finished.emitted.into_iter().any(|index| {
            let Some(Answer::Family(id)) = answers.get(index) else {
                return false;
            };
            matches!(answers.node(id), Some(FamilyNode::Table(_)))
        }));
    }
}

#[test]
fn unbound_projection_preserves_the_finite_seed_join_direction() {
    let span = |l, r| Expr::Span(Span { l, r, c: vec![] });
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let x = SourceTerm::Var(0);
    let step = span(
        x.clone(),
        SourceTerm::App(Box::new(symbol("h")), Box::new(x.clone())),
    );
    let grow = Expr::Or(
        Box::new(span(symbol("b"), symbol("b"))),
        Box::new(seq(call("grow"), step)),
    );
    let source = SourceProgram {
        defs: vec![("grow".into(), grow)],
        ..SourceProgram::default()
    };
    let finite_first = seq(span(symbol("a"), symbol("a")), call("grow"));
    let root = seq(span(symbol("a"), x), Expr::Conv(Box::new(finite_first)));
    let mut query = start(source, root, Default::default()).expect("well-formed source");
    let finished = (0..3_000)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect("the native producer should select the finite seed and close the empty demand");
    assert_eq!(finished.status, EngineStatus::Complete);
}

#[test]
fn projected_demand_certifies_a_nested_constructor_clash() {
    let span = |l, r| Expr::Span(Span { l, r, c: vec![] });
    let app = |name, arg| SourceTerm::App(Box::new(symbol(name)), Box::new(arg));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let union = |left, right| Expr::Or(Box::new(left), Box::new(right));
    let x = SourceTerm::Var(0);
    let grow = union(
        span(symbol("b"), symbol("b")),
        seq(call("grow"), span(x.clone(), app("s", x.clone()))),
    );
    let fixed = app("f", app("g", symbol("a")));
    let p = union(
        call("p"),
        union(
            span(fixed.clone(), fixed),
            seq(
                span(app("f", app("h", x.clone())), symbol("b")),
                call("grow"),
            ),
        ),
    );
    let source = SourceProgram {
        defs: vec![("grow".into(), grow), ("p".into(), p)],
        ..SourceProgram::default()
    };
    let root = seq(span(symbol("a"), app("f", app("g", x))), call("p"));
    let mut query = start(source, root, Default::default()).expect("well-formed source");
    let finished = (0..3_000)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect("the nested mismatch must close the projected demand");
    assert_eq!(finished.status, EngineStatus::Complete);
    let answers = query.answers();
    assert!(finished.emitted.into_iter().any(|index| {
        let Some(Answer::Family(id)) = answers.get(index) else {
            return false;
        };
        matches!(answers.node(id), Some(FamilyNode::Table(_)))
    }));
}

#[test]
fn projected_demand_certifies_disjoint_endpoint_sorts() {
    assert_projected_demand_certifies_disjoint_sorts(false);
}

#[test]
fn projected_demand_certifies_disjoint_nested_sorts() {
    assert_projected_demand_certifies_disjoint_sorts(true);
}

#[test]
fn shared_subterm_refutation_produces_an_empty_exact_table() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, arg| SourceTerm::App(Box::new(symbol(name)), Box::new(arg));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let conv = |expr| Expr::Conv(Box::new(expr));
    let sort = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    for compatible in [false, true] {
        let x = SourceTerm::Var(0);
        let right_term = SourceTerm::App(Box::new(app("g", x.clone())), Box::new(symbol("c")));
        let left = span(symbol("a"), app("f", x.clone()), vec![app("A", x.clone())]);
        let right = span(
            right_term.clone(),
            symbol("b"),
            vec![app(if compatible { "A" } else { "B" }, x.clone())],
        );
        let body = span(app("f", x), right_term, vec![]);
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(call("p")), Box::new(body)))],
            sorts: vec![("A".into(), sort("a")), ("B".into(), sort("b"))],
        };
        let root = seq(left, conv(seq(conv(right), conv(call("p")))));
        let mut query = start(source, root, Default::default()).expect("well-formed source");
        let finished = (0..8_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the two-sided demand");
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

#[test]
fn fused_disequality_refutation_produces_an_empty_exact_table() {
    let app = |f, x| SourceTerm::App(Box::new(f), Box::new(x));
    let binary = |name, x, y| app(app(symbol(name), x), y);
    let ternary = |name, x, y, z| app(binary(name, x, y), z);
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    for (compound, shared) in [(false, false), (false, true), (true, false), (true, true)] {
        let x = SourceTerm::Var(0);
        let y = SourceTerm::Var(1);
        let z = SourceTerm::Var(2);
        let left_middle = if shared {
            ternary("middle", x.clone(), x.clone(), x.clone())
        } else {
            ternary("middle", x.clone(), y.clone(), z.clone())
        };
        let right_middle = ternary("middle", x.clone(), y.clone(), z.clone());
        let (first, second) = if compound {
            // The two operands share different variable handles before unification.
            (
                ternary("h", x.clone(), x, y.clone()),
                ternary("h", y, z.clone(), z),
            )
        } else {
            (x, y)
        };
        let left = span(symbol("a"), left_middle, vec![]);
        let right = span(right_middle, symbol("b"), vec![binary("!=", first, second)]);
        let product = Expr::Seq(Box::new(left), Box::new(right));
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(call("p")), Box::new(product)))],
            ..SourceProgram::default()
        };
        let mut query = start(source, call("p"), Default::default()).expect("well-formed source");
        let finished = (0..8_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the product");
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
        assert_eq!(
            exact_rows,
            if shared { vec![] } else { vec![1] },
            "compound={compound}, shared={shared}"
        );
    }
}

#[test]
fn singleton_sort_guards_refute_fused_disequality() {
    let app = |f, x| SourceTerm::App(Box::new(f), Box::new(x));
    let unary = |name, x| app(symbol(name), x);
    let binary = |name, x, y| app(unary(name, x), y);
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let atom_sort = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    let compound_sort = |argument: &str| SourceSortDef {
        cases: vec![("h".into(), vec![Some(argument.into())])],
        rest: None,
    };
    for (compound, compatible) in [(false, false), (false, true), (true, false), (true, true)] {
        let x = SourceTerm::Var(0);
        let y = SourceTerm::Var(1);
        let middle = binary("pair", x.clone(), y.clone());
        let left = span(symbol("a"), middle.clone(), vec![unary("A", x.clone())]);
        let requirement = unary(if compatible { "B" } else { "A" }, y.clone());
        let (first, second) = if compound {
            (unary("h", x), unary("h", y))
        } else {
            (x, y)
        };
        let right = span(
            middle,
            symbol("b"),
            vec![requirement, binary("!=", first, second)],
        );
        let product = Expr::Seq(Box::new(left), Box::new(right));
        let mut sorts = vec![("A".into(), atom_sort("a")), ("B".into(), atom_sort("b"))];
        if compound {
            sorts.extend([
                ("HA".into(), compound_sort("A")),
                ("HB".into(), compound_sort("B")),
            ]);
        }
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(product), Box::new(call("p"))))],
            sorts,
        };
        let mut query = start(source, call("p"), Default::default()).expect("well-formed source");
        let finished = (0..10_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the mixed sort and disequality guards");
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
        assert_eq!(
            exact_rows,
            if compatible { vec![1] } else { vec![] },
            "compound={compound}, compatible={compatible}"
        );
    }
}

#[test]
fn singleton_sort_guards_refute_a_source_leaf() {
    let apply = |f, x| SourceTerm::App(Box::new(f), Box::new(x));
    let guard = |name, x| apply(symbol(name), x);
    let atom_sort = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    for (wrapped, compatible) in [(false, false), (false, true), (true, false), (true, true)] {
        let x = SourceTerm::Var(0);
        let y = SourceTerm::Var(1);
        let leaf = Expr::Span(Span {
            l: symbol("a"),
            r: symbol("b"),
            c: vec![
                guard("A", x.clone()),
                guard(if compatible { "B" } else { "A" }, y.clone()),
                apply(guard("!=", x), y),
            ],
        });
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(leaf), Box::new(call("p"))))],
            sorts: vec![("A".into(), atom_sort("a")), ("B".into(), atom_sort("b"))],
        };
        let root = if wrapped {
            Expr::Conv(Box::new(call("p")))
        } else {
            call("p")
        };
        let mut query = start(source, root, Default::default()).expect("well-formed source");
        let finished = (0..8_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the source leaf");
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
        assert_eq!(
            exact_rows,
            if compatible { vec![1] } else { vec![] },
            "wrapped={wrapped}, compatible={compatible}"
        );
    }
}

#[test]
fn fused_ground_sort_guard_skips_an_infinite_continuation() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, x| SourceTerm::App(Box::new(symbol(name)), Box::new(x));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let union = |left, right| Expr::Or(Box::new(left), Box::new(right));
    let x = SourceTerm::Var(0);
    let y = SourceTerm::Var(1);
    // The left span is symbolic, so its right endpoint arrives as a projection.
    let prefix = seq(
        span(x.clone(), symbol("b"), vec![]),
        span(y.clone(), symbol("c"), vec![app("A", y)]),
    );
    let grow = union(
        seq(call("grow"), span(x.clone(), app("s", x), vec![])),
        span(symbol("c"), symbol("c"), vec![]),
    );
    let source = SourceProgram {
        defs: vec![("grow".into(), grow)],
        sorts: vec![(
            "A".into(),
            SourceSortDef {
                cases: vec![("a".into(), vec![])],
                rest: None,
            },
        )],
    };
    let root = seq(prefix, call("grow"));
    let mut query = start(source, root, Default::default()).expect("well-formed source");
    let finished = (0..4_000)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect(
            "the false ground guard should close the native table before opening the continuation",
        );
    assert_eq!(finished.status, EngineStatus::Complete);
    assert_eq!(finished.graph_work, 1);
    assert!(finished.emitted.is_empty());
}

#[test]
fn projected_joint_sort_guards_skip_an_infinite_continuation() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, x| SourceTerm::App(Box::new(symbol(name)), Box::new(x));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let union = |left, right| Expr::Or(Box::new(left), Box::new(right));
    let sort = |roots: [&str; 2], includes_atom| {
        let mut cases = roots
            .into_iter()
            .map(|root| (root.into(), vec![None]))
            .collect::<Vec<_>>();
        if includes_atom {
            cases.push(("a".into(), vec![]));
        }
        SourceSortDef { cases, rest: None }
    };
    let x = SourceTerm::Var(0);
    let left = span(
        symbol("origin"),
        app("wrap", x.clone()),
        vec![app("A", x.clone()), app("B", x.clone())],
    );
    let restricted = span(
        app("wrap", x.clone()),
        symbol("k"),
        vec![app("C", x.clone())],
    );
    let p = union(call("p"), seq(restricted, call("grow")));
    let grow = union(
        seq(call("grow"), span(x.clone(), app("s", x), vec![])),
        span(symbol("k"), symbol("k"), vec![]),
    );
    let source = SourceProgram {
        defs: vec![("p".into(), p), ("grow".into(), grow)],
        // Every pair of sorts overlaps. The projected guards refute all three together.
        sorts: vec![
            ("A".into(), sort(["f", "g"], true)),
            ("B".into(), sort(["g", "h"], true)),
            ("C".into(), sort(["f", "h"], false)),
        ],
    };
    let mut query =
        start(source, seq(left, call("p")), Default::default()).expect("well-formed source");
    let finished = (0..4_000)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect("the native table should refute the projected demand before following grow");
    assert_eq!(finished.status, EngineStatus::Complete);
    assert_eq!(finished.graph_work, 1);
    assert!(finished.emitted.is_empty());
}

#[test]
fn two_projected_sort_bounds_refute_a_middle_seed_early() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, x| SourceTerm::App(Box::new(symbol(name)), Box::new(x));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let sort = |first: &str, second: &str, includes_atom| {
        let mut cases = vec![(first.into(), vec![None]), (second.into(), vec![None])];
        if includes_atom {
            cases.push(("a".into(), vec![]));
        }
        SourceSortDef { cases, rest: None }
    };
    let x = SourceTerm::Var(0);
    let left = span(
        symbol("start"),
        app("left", x.clone()),
        vec![app("A", x.clone())],
    );
    let middle = span(
        app("left", x.clone()),
        app("right", x.clone()),
        vec![app("B", x.clone())],
    );
    let right = span(app("right", x.clone()), symbol("finish"), vec![app("C", x)]);
    let source = SourceProgram {
        defs: vec![("p".into(), Expr::Or(Box::new(call("p")), Box::new(middle)))],
        // Each pair overlaps, but no term belongs to all three sorts.
        sorts: vec![
            ("A".into(), sort("f", "g", true)),
            ("B".into(), sort("g", "h", true)),
            ("C".into(), sort("f", "h", false)),
        ],
    };
    // The ground anchor opens the right span before p, after projecting the left span.
    let anchor = span(symbol("finish"), symbol("end"), vec![]);
    let root = seq(left, seq(seq(call("p"), right), anchor));
    let mut query = start(source, root, Default::default()).expect("well-formed source");
    let finished = (0..3_300)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect("both projections should let the native table refute the middle seed early");
    assert_eq!(finished.status, EngineStatus::Complete);
    assert_eq!(finished.graph_work, 1);
    assert!(finished.emitted.is_empty());
}

#[test]
fn ground_and_projected_sort_bounds_refute_a_middle_seed_early() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, x| SourceTerm::App(Box::new(symbol(name)), Box::new(x));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let x = SourceTerm::Var(0);
    let left = span(
        symbol("origin"),
        app("f", x.clone()),
        vec![app("A", app("g", x.clone()))],
    );
    let middle = span(x.clone(), app("f", x), vec![]);
    let anchor = span(symbol("a"), symbol("end"), vec![]);
    let source = SourceProgram {
        defs: vec![("p".into(), Expr::Or(Box::new(call("p")), Box::new(middle)))],
        sorts: vec![
            (
                "A".into(),
                SourceSortDef {
                    cases: vec![("g".into(), vec![Some("B".into())])],
                    rest: None,
                },
            ),
            (
                "B".into(),
                SourceSortDef {
                    cases: vec![("b".into(), vec![])],
                    rest: None,
                },
            ),
        ],
    };
    // The converse sends the ground anchor to p's left and the projected guard to its right.
    let root = seq(left, seq(Expr::Conv(Box::new(call("p"))), anchor));
    let mut query = start(source, root, Default::default()).expect("well-formed source");
    let finished = (0..1_550)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect("the ground anchor and projected guard should refute the middle seed early");
    assert_eq!(finished.status, EngineStatus::Complete);
    assert_eq!(finished.graph_work, 1);
    assert!(finished.emitted.is_empty());
}

#[test]
fn fused_sort_context_refutation_produces_an_empty_exact_table() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, arg| SourceTerm::App(Box::new(symbol(name)), Box::new(arg));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let conv = |expr| Expr::Conv(Box::new(expr));
    let sort = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    for compatible in [false, true] {
        let x = SourceTerm::Var(0);
        let left = span(
            symbol("a"),
            app("f", x.clone()),
            vec![app("F", app("f", x.clone()))],
        );
        let right = span(
            app("g", x.clone()),
            symbol("b"),
            vec![app(if compatible { "A" } else { "B" }, x.clone())],
        );
        let body = span(app("f", x.clone()), app("g", x), vec![]);
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(call("p")), Box::new(body)))],
            sorts: vec![
                ("A".into(), sort("a")),
                ("B".into(), sort("b")),
                (
                    "F".into(),
                    SourceSortDef {
                        cases: vec![("f".into(), vec![Some("A".into())])],
                        rest: None,
                    },
                ),
            ],
        };
        let root = seq(left, conv(seq(conv(right), conv(call("p")))));
        let mut query = start(source, root, Default::default()).expect("well-formed source");
        let finished = (0..8_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the fused sort guards");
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

#[test]
fn fused_joint_sort_refutation_produces_an_empty_exact_table() {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |f, arg| SourceTerm::App(Box::new(f), Box::new(arg));
    let guard = |name, arg| app(symbol(name), arg);
    let sort = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    for compatible in [false, true] {
        let x = SourceTerm::Var(0);
        let y = SourceTerm::Var(1);
        // Composition aligns both slots while leaving them independent.
        let middle = app(app(symbol("pair"), x.clone()), y.clone());
        let left = span(
            symbol("a"),
            middle.clone(),
            vec![guard("A", x), guard("F", middle.clone())],
        );
        let right = span(
            middle,
            symbol("b"),
            vec![guard(if compatible { "A" } else { "B" }, y)],
        );
        let product = Expr::Seq(Box::new(left), Box::new(right));
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(call("p")), Box::new(product)))],
            sorts: vec![
                ("A".into(), sort("a")),
                ("B".into(), sort("b")),
                (
                    "F".into(),
                    SourceSortDef {
                        cases: vec![("pair".into(), vec![Some("A".into()), Some("A".into())])],
                        rest: None,
                    },
                ),
            ],
        };
        let mut query = start(source, call("p"), Default::default()).expect("well-formed source");
        let finished = (0..8_000)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .expect("the native exact table should settle the joint sort guards");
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

#[test]
fn projected_sort_guards_avoid_revisiting_joint_assignments() {
    assert_projected_sort_guard_tables(true, 40_000);
}

#[test]
fn discovered_sort_anchors_refute_compound_guards() {
    assert_projected_sort_guard_tables(false, 36_000);
}

fn assert_projected_sort_guard_tables(explicit_anchors: bool, max_credits: usize) {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |f, arg| SourceTerm::App(Box::new(f), Box::new(arg));
    let guard = |name, arg| app(symbol(name), arg);
    let pair = |name, x, y| app(guard(name, x), y);
    let atom_sort = |root: &str| SourceSortDef {
        cases: vec![(root.into(), vec![])],
        rest: None,
    };
    let pair_sort = |constructor: &str, argument: &str| SourceSortDef {
        cases: vec![(
            constructor.into(),
            vec![Some(argument.into()), Some(argument.into())],
        )],
        rest: None,
    };
    for compatible in [false, true] {
        let x = SourceTerm::Var(0);
        let y = SourceTerm::Var(1);
        let middle = pair("pair", x.clone(), y.clone());
        let mut left_guards = Vec::new();
        let mut right_guards = Vec::new();
        if explicit_anchors {
            left_guards.push(guard("Top", x.clone()));
            right_guards.push(guard("Top", y.clone()));
        }
        left_guards.push(guard("F", pair("u", x.clone(), y.clone())));
        // The swapped arguments let the selected state constrain opposite children.
        right_guards.push(guard(if compatible { "H" } else { "G" }, pair("v", y, x)));
        let left = span(symbol("root"), middle.clone(), left_guards);
        let right = span(middle, symbol("r"), right_guards);
        let product = Expr::Seq(Box::new(left), Box::new(right));
        let source = SourceProgram {
            defs: vec![("p".into(), Expr::Or(Box::new(product), Box::new(call("p"))))],
            sorts: vec![
                ("A".into(), atom_sort("a")),
                ("B".into(), atom_sort("b")),
                (
                    "Top".into(),
                    SourceSortDef {
                        cases: vec![],
                        rest: Some((vec![], None)),
                    },
                ),
                ("F".into(), pair_sort("u", "A")),
                ("H".into(), pair_sort("v", "A")),
                ("G".into(), pair_sort("v", "B")),
            ],
        };
        let mut query = start(source, call("p"), Default::default()).expect("well-formed source");
        let finished = (0..max_credits)
            .map(|_| query.advance(1))
            .find(|advance| advance.status != EngineStatus::Pending)
            .unwrap_or_else(|| {
                panic!(
                    "expected completion within {max_credits} credits, compatible={compatible}, explicit_anchors={explicit_anchors}"
                )
            });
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
        assert_eq!(
            exact_rows,
            if compatible { vec![1] } else { vec![] },
            "compatible={compatible}, explicit_anchors={explicit_anchors}"
        );
    }
}

fn assert_projected_demand_certifies_disjoint_sorts(nested: bool) {
    let span = |l, r, c| Expr::Span(Span { l, r, c });
    let app = |name, arg| SourceTerm::App(Box::new(symbol(name)), Box::new(arg));
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let union = |left, right| Expr::Or(Box::new(left), Box::new(right));
    let x = SourceTerm::Var(0);
    let term = app("f", x.clone());
    let fixed = app("f", symbol("a"));
    let grow = union(
        span(symbol("b"), symbol("b"), vec![]),
        seq(call("grow"), span(x.clone(), app("s", x.clone()), vec![])),
    );
    let bad_requirement = if nested {
        app("BadAtom", x.clone())
    } else {
        app("Bad", term.clone())
    };
    let bad = span(
        term.clone(),
        symbol("b"),
        vec![app("BadAtom", symbol("b")), bad_requirement],
    );
    let p = union(
        call("p"),
        union(span(fixed.clone(), fixed, vec![]), seq(bad, call("grow"))),
    );
    let sort = |root: &str, args| SourceSortDef {
        cases: vec![(root.into(), args)],
        rest: None,
    };
    let source = SourceProgram {
        defs: vec![("grow".into(), grow), ("p".into(), p)],
        sorts: vec![
            ("GoodAtom".into(), sort("a", vec![])),
            ("BadAtom".into(), sort("b", vec![])),
            ("Good".into(), sort("f", vec![Some("GoodAtom".into())])),
            ("Bad".into(), sort("f", vec![Some("BadAtom".into())])),
        ],
    };
    let good_requirement = if nested {
        app("GoodAtom", x)
    } else {
        app("Good", term.clone())
    };
    let root = seq(
        span(
            symbol("a"),
            term,
            vec![app("GoodAtom", symbol("a")), good_requirement],
        ),
        call("p"),
    );
    let mut query = start(source, root, Default::default()).expect("well-formed source");
    let finished = (0..4_000)
        .map(|_| query.advance(1))
        .find(|advance| advance.status != EngineStatus::Pending)
        .expect("the disjoint guards must close the projected demand");
    assert_eq!(finished.status, EngineStatus::Complete);
    let answers = query.answers();
    assert!(finished.emitted.into_iter().any(|index| {
        let Some(Answer::Family(id)) = answers.get(index) else {
            return false;
        };
        matches!(answers.node(id), Some(FamilyNode::Table(_)))
    }));
}

#[test]
fn blocked_table_offers_its_rows_before_exact_symbolic_fallback() {
    let zero = symbol("z");
    let seed = Expr::Span(Span {
        l: zero.clone(),
        r: zero,
        c: vec![],
    });
    let step = Expr::Span(Span {
        l: SourceTerm::Var(0),
        r: SourceTerm::App(Box::new(symbol("s")), Box::new(SourceTerm::Var(0))),
        c: vec![],
    });
    let body = Expr::Or(
        Box::new(seed),
        Box::new(Expr::Seq(Box::new(call("count")), Box::new(step))),
    );
    let source = SourceProgram {
        defs: vec![("count".into(), body)],
        ..SourceProgram::default()
    };
    let mut query =
        start(source, call("count"), Default::default()).expect("valid counting program");
    let mut partial = None;
    let mut exact = false;
    for _ in 0..2_000 {
        let advance = query.advance(1);
        let answers = query.answers();
        for index in advance.emitted {
            let Some(Answer::Family(id)) = answers.get(index) else {
                continue;
            };
            match answers.node(id) {
                Some(FamilyNode::Table(_)) => {
                    assert_eq!(advance.status, EngineStatus::Pending);
                    assert!(partial.replace((index, id)).is_none());
                    let (left, right) = answers.ground_pair(id, 0).expect("seed pair");
                    for term in [left, right] {
                        let Some(Node::Sym(symbol)) = answers.source_node(term) else {
                            panic!("expected the seed constant");
                        };
                        assert_eq!(query.symbol(symbol), Some("z"));
                    }
                    assert!(answers.ground_pair(id, 1).is_none());
                }
                Some(FamilyNode::Recurrence(summary, _)) => {
                    let (earlier, id) = partial.expect("lower table arrived first");
                    assert_eq!(answers.get(earlier), Some(Answer::Family(id)));
                    assert_eq!(query.symbol(summary.zero), Some("z"));
                    assert_eq!(query.symbol(summary.successor), Some("s"));
                    assert_eq!(advance.status, EngineStatus::Complete);
                    exact = true;
                }
                other => panic!("unexpected counting family: {other:?}"),
            }
        }
        match advance.status {
            EngineStatus::Pending => (),
            EngineStatus::Complete => break,
            EngineStatus::Failed(error) => panic!("counting failed: {error:?}"),
        }
    }
    assert!(
        exact,
        "the blocked producer did not resume symbolic optimization"
    );
}

#[test]
fn finite_recursive_table_streams_disjoint_previews_before_closure() {
    const EDGES: usize = 20;
    let names: Vec<_> = (0..=EDGES).map(|i| format!("v{i}")).collect();
    let edges = names.windows(2).map(|edge| {
        Expr::Span(Span {
            l: symbol(&edge[0]),
            r: symbol(&edge[1]),
            c: vec![],
        })
    });
    let edges = edges
        .reduce(|left, right| Expr::Or(Box::new(left), Box::new(right)))
        .expect("nonempty edge set");
    let reach = Expr::Or(
        Box::new(call("edge")),
        Box::new(Expr::Seq(Box::new(call("reach")), Box::new(call("edge")))),
    );
    let source = SourceProgram {
        defs: vec![("edge".into(), edges), ("reach".into(), reach)],
        sorts: vec![],
    };
    let mut query = start(source, call("reach"), Default::default()).expect("valid finite closure");
    let mut earlier = Vec::new();
    let mut previews = BTreeSet::new();
    let mut exact = None;
    for _ in 0..100_000 {
        let advance = query.advance(1);
        let answers = query.answers();
        for index in advance.emitted {
            let Some(Answer::Family(id)) = answers.get(index) else {
                continue;
            };
            assert!(matches!(answers.node(id), Some(FamilyNode::Table(_))));
            let vertex = |term| {
                let Some(Node::Sym(id)) = answers.source_node(term) else {
                    panic!("expected a chain vertex");
                };
                let name = query.symbol(id).expect("a checked source symbol");
                name.strip_prefix('v').unwrap().parse::<usize>().unwrap()
            };
            let pairs: BTreeSet<_> = (0..)
                .map_while(|offset| answers.ground_pair(id, offset))
                .map(|(left, right)| (vertex(left), vertex(right)))
                .collect();
            if advance.status == EngineStatus::Complete {
                assert!(previews.is_subset(&pairs));
                for &(index, id) in &earlier {
                    assert_eq!(answers.get(index), Some(Answer::Family(id)));
                }
                assert!(exact.replace(pairs).is_none());
            } else {
                assert_eq!(advance.status, EngineStatus::Pending);
                assert!(!pairs.is_empty());
                assert!(previews.is_disjoint(&pairs));
                previews.extend(pairs);
                earlier.push((index, id));
            }
        }
        match advance.status {
            EngineStatus::Pending => (),
            EngineStatus::Complete => break,
            EngineStatus::Failed(error) => panic!("finite closure failed: {error:?}"),
        }
    }
    assert!(earlier.len() >= 2, "expected several partial table offers");
    let expected = (0..EDGES)
        .flat_map(|i| ((i + 1)..=EDGES).map(move |j| (i, j)))
        .collect();
    assert_eq!(exact, Some(expected));
}
