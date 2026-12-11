use rwlog::{
    start, EngineStatus, Expr, Node, Query, SourceProgram, SourceSortDef, SourceTerm, Span,
    ValidationError,
};
use std::collections::BTreeSet;

fn sym(name: &str) -> SourceTerm {
    SourceTerm::Sym(name.into())
}

fn app(name: &str, argument: SourceTerm) -> SourceTerm {
    SourceTerm::App(Box::new(sym(name)), Box::new(argument))
}

fn span(l: SourceTerm, r: SourceTerm) -> Expr {
    Expr::Span(Span { l, r, c: vec![] })
}

fn pair(l: &str, r: &str) -> Expr {
    span(sym(l), sym(r))
}

fn call(name: &str) -> Expr {
    Expr::Call(name.into())
}

fn union(l: Expr, r: Expr) -> Expr {
    Expr::Or(Box::new(l), Box::new(r))
}

fn seq(l: Expr, r: Expr) -> Expr {
    Expr::Seq(Box::new(l), Box::new(r))
}

fn finish(query: &mut Query, work: usize) {
    for _ in 0..10_000 {
        let before = query.answers().len();
        let step = query.advance(work);
        assert_eq!(step.emitted, before..query.answers().len());
        assert!(step.spent <= work);
        match step.status {
            EngineStatus::Pending => assert_ne!(step.spent, 0),
            EngineStatus::Failed(error) => panic!("query failed: {error:?}"),
            EngineStatus::Complete => {
                let after = query.advance(work);
                assert_eq!(after.status, EngineStatus::Complete);
                assert_eq!(after.spent, 0);
                assert_eq!(after.emitted, query.answers().len()..query.answers().len());
                return;
            }
        }
    }
    panic!("expected finite evaluation to complete");
}

fn view(query: &Query, term: usize) -> String {
    match query
        .node(term)
        .expect("answer term belongs to its snapshot")
    {
        Node::Var(slot) => format!("${slot}"),
        Node::Sym(id) => query.symbol(id).unwrap().to_owned(),
        Node::App(left, right) => format!("{}({})", view(query, left), view(query, right)),
    }
}

fn pairs(query: &Query) -> BTreeSet<(String, String)> {
    query
        .answers()
        .iter()
        .map(|answer| match answer.columns.as_slice() {
            [(0, left), (1, right)] => (view(query, *left), view(query, *right)),
            columns => panic!("missing endpoint columns in {columns:?}"),
        })
        .collect()
}

#[test]
fn incrementally_closes_nested_mutual_recursion() {
    let p = "reachable 🪶";
    let q = "seed + step";
    let program = SourceProgram {
        defs: vec![
            (
                p.into(),
                union(
                    pair("a", "a"),
                    seq(call(q), union(pair("a", "b"), pair("b", "c"))),
                ),
            ),
            (q.into(), call(p)),
        ],
        ..SourceProgram::default()
    };
    let flipped = Expr::Conv(Box::new(Expr::Conv(Box::new(call(q)))));
    let goal = Expr::And(
        Box::new(flipped),
        Box::new(union(
            Expr::Zero,
            span(sym("a"), SourceTerm::Var(usize::MAX)),
        )),
    );

    let mut query = start(program.clone(), goal.clone(), Default::default()).unwrap();
    let no_work = query.advance(0);
    assert_eq!(no_work.status, EngineStatus::Pending);
    assert!(no_work.emitted.is_empty());
    assert_eq!(no_work.spent, 0);
    finish(&mut query, 1);

    let mut batched = start(program, goal, Default::default()).unwrap();
    finish(&mut batched, 1000);
    let expected = BTreeSet::from([
        ("a".into(), "a".into()),
        ("a".into(), "b".into()),
        ("a".into(), "c".into()),
    ]);
    assert_eq!(pairs(&query), expected);
    assert_eq!(pairs(&batched), expected);
    assert_eq!(query.answers().len(), expected.len());
}

#[test]
fn joins_fresh_scopes_and_preserves_symbolic_sharing() {
    let x = SourceTerm::Var(7);
    let y = SourceTerm::Var(7);
    let goal = seq(
        span(x.clone(), app("f", x)),
        span(app("f", app("g", y.clone())), app("h", y)),
    );
    let mut query = start(SourceProgram::default(), goal, Default::default()).unwrap();
    finish(&mut query, 1);
    assert_eq!(
        pairs(&query),
        BTreeSet::from([("g($0)".into(), "h($0)".into())])
    );
}

#[test]
fn closes_unseeded_cycles_and_refutes_cyclic_bindings() {
    let x = SourceTerm::Var(0);
    let y = SourceTerm::Var(9);
    let program = SourceProgram {
        defs: vec![("cycle".into(), call("cycle"))],
        ..SourceProgram::default()
    };
    let impossible = Expr::And(
        Box::new(span(x.clone(), x)),
        Box::new(span(y.clone(), app("f", y))),
    );
    let mut query = start(
        program,
        union(call("cycle"), impossible),
        Default::default(),
    )
    .unwrap();
    finish(&mut query, 1);
    assert!(query.answers().is_empty());
}

#[test]
fn a_finite_clash_in_a_composition_completes_with_an_unbounded_neighbor() {
    let value = SourceTerm::Var(0);
    let loop_body = union(
        pair("z", "z"),
        seq(call("count"), span(value.clone(), app("s", value.clone()))),
    );
    let program = SourceProgram {
        defs: vec![("count".into(), loop_body)],
        ..SourceProgram::default()
    };
    let record = |tag| SourceTerm::App(Box::new(app("k", sym(tag))), Box::new(value.clone()));
    let first = span(value.clone(), record("a"));
    let second = span(record("b"), value.clone());
    let surrounded = Expr::Conv(Box::new(Expr::Conv(Box::new(first.clone()))));
    let alternate = span(value.clone(), record("c"));
    for goal in [
        seq(seq(call("count"), surrounded), second.clone()),
        seq(first.clone(), seq(second.clone(), call("count"))),
        seq(
            union(seq(call("count"), first), seq(call("count"), alternate)),
            second,
        ),
    ] {
        let mut query = start(program.clone(), goal, Default::default()).unwrap();
        finish(&mut query, 4);
        assert!(query.answers().is_empty());
    }
}

#[test]
fn completion_probes_cross_named_scopes_and_retain_a_finite_branch() {
    let value = SourceTerm::Var(0);
    let tagged = |tag, term| SourceTerm::App(Box::new(app("k", sym(tag))), Box::new(term));
    let count = union(
        pair("z", "z"),
        seq(call("count"), span(value.clone(), app("s", value.clone()))),
    );
    let branches = union(
        seq(
            call("count"),
            span(value.clone(), tagged("a", value.clone())),
        ),
        seq(
            call("count"),
            span(value.clone(), tagged("c", value.clone())),
        ),
    );
    for (body, expected) in [
        (branches.clone(), BTreeSet::new()),
        (
            union(branches, span(sym("fixed"), tagged("b", sym("kept")))),
            BTreeSet::from([("fixed".into(), "kept".into())]),
        ),
    ] {
        let program = SourceProgram {
            defs: vec![
                ("count".into(), count.clone()),
                ("backwards".into(), Expr::Conv(Box::new(call("choices")))),
                ("choices".into(), body),
            ],
            ..SourceProgram::default()
        };
        let restrict = span(tagged("b", value.clone()), value.clone());
        for source in [call("choices"), Expr::Conv(Box::new(call("backwards")))] {
            let mut query = start(
                program.clone(),
                seq(source, restrict.clone()),
                Default::default(),
            )
            .unwrap();
            let result = query.advance(8_000);
            assert_eq!(result.status, EngineStatus::Complete);
            assert_eq!(pairs(&query), expected);
        }
    }
}

#[test]
fn completion_probes_continue_after_an_inconclusive_cut() {
    let value = SourceTerm::Var(0);
    let tagged = |tag, term| SourceTerm::App(Box::new(app("k", sym(tag))), Box::new(term));
    let seed = span(sym("z"), tagged("a", sym("z")));
    let edge = span(
        tagged("a", value.clone()),
        tagged("a", app("s", value.clone())),
    );
    let program = SourceProgram {
        defs: vec![("count".into(), union(seed, seq(call("count"), edge)))],
        ..SourceProgram::default()
    };
    let restrict = span(tagged("b", value.clone()), value);
    for source in [call("count"), union(call("count"), call("count"))] {
        let mut query = start(
            program.clone(),
            seq(source, restrict.clone()),
            Default::default(),
        )
        .unwrap();
        assert_eq!(query.advance(8_000).status, EngineStatus::Complete);
        assert!(query.answers().is_empty());
    }
}

#[test]
fn resumable_completion_cuts_preserve_the_finite_answer_prefix() {
    let value = SourceTerm::Var(0);
    let count = union(
        pair("z", "z"),
        seq(call("count"), span(value.clone(), app("s", value.clone()))),
    );
    let program = SourceProgram {
        defs: vec![("count".into(), count)],
        ..SourceProgram::default()
    };
    for depth in [1, 3] {
        let incompatible = (0..depth).fold(app("f", value.clone()), |pattern, _| app("s", pattern));
        let closure = seq(call("count"), span(incompatible, value.clone()));
        let goal = union(closure, pair("fixed", "kept"));
        let mut query = start(program.clone(), goal.clone(), Default::default()).unwrap();
        let mut batched = start(program.clone(), goal, Default::default()).unwrap();
        finish(&mut query, 1);
        finish(&mut batched, 997);
        let expected = BTreeSet::from([("fixed".into(), "kept".into())]);
        assert_eq!(pairs(&query), expected);
        assert_eq!(pairs(&batched), expected);
        assert_eq!(query.answers().len(), 1);
        assert_eq!(batched.answers().len(), 1);
    }
}

#[test]
fn completion_probes_preserve_exact_answers_on_both_outcomes() {
    let value = SourceTerm::Var(0);
    let tagged = |tag| SourceTerm::App(Box::new(app("k", sym(tag))), Box::new(value.clone()));
    let program = SourceProgram {
        defs: vec![("p".into(), pair("z", "z"))],
        ..SourceProgram::default()
    };
    let recursive = seq(call("p"), span(value.clone(), tagged("a")));
    let literal = span(
        sym("fixed"),
        SourceTerm::App(Box::new(app("k", sym("b"))), Box::new(sym("fixed"))),
    );
    for (choice, tag, expected) in [
        (union(recursive.clone(), literal), "b", "fixed"),
        (union(recursive, Expr::Zero), "a", "z"),
    ] {
        let query = seq(choice, span(tagged(tag), sym("result")));
        let mut query = start(program.clone(), query, Default::default()).unwrap();
        finish(&mut query, 8);
        assert_eq!(
            pairs(&query),
            BTreeSet::from([(expected.into(), "result".into())])
        );
    }
}

#[test]
fn nonlinear_recursion_closes_under_connectivity() {
    let reach = call("path");
    let body = union(
        union(pair("a", "b"), union(pair("b", "c"), pair("c", "a"))),
        seq(reach.clone(), reach.clone()),
    );
    let program = SourceProgram {
        defs: vec![("path".into(), body)],
        ..SourceProgram::default()
    };
    let mut query = start(program, reach, Default::default()).unwrap();
    finish(&mut query, 1);
    let expected = ["a", "b", "c"]
        .into_iter()
        .flat_map(|a| ["a", "b", "c"].map(|b| (a.to_owned(), b.to_owned())))
        .collect::<BTreeSet<_>>();
    assert_eq!(pairs(&query), expected);
    assert_eq!(query.answers().len(), expected.len());
}

#[test]
fn a_bound_endpoint_closes_without_searching_the_unrelated_infinite_branch() {
    let reach = call("reach");
    let x = SourceTerm::Var(0);
    let unrelated = Expr::And(
        Box::new(reach.clone()),
        Box::new(span(sym("other"), x.clone())),
    );
    let body = union(
        pair("wanted", "done"),
        union(
            pair("other", "z"),
            seq(unrelated, span(x.clone(), app("s", x.clone()))),
        ),
    );
    let program = SourceProgram {
        defs: vec![("reach".into(), body)],
        ..SourceProgram::default()
    };
    let goal = Expr::And(
        Box::new(span(x, sym("wanted"))),
        Box::new(Expr::Conv(Box::new(reach))),
    );

    let mut query = start(program, goal, Default::default()).unwrap();
    finish(&mut query, 1);
    assert_eq!(
        pairs(&query),
        BTreeSet::from([("done".into(), "wanted".into())])
    );
}

#[test]
fn a_nested_join_closes_when_one_operand_finishes_empty() {
    let x = SourceTerm::Var(0);
    let empty_after_matching = Expr::And(
        Box::new(span(x.clone(), x.clone())),
        Box::new(span(x.clone(), app("f", x.clone()))),
    );
    let body = union(
        pair("seed", "zero"),
        seq(call("grow"), span(x.clone(), app("s", x))),
    );
    let program = SourceProgram {
        defs: vec![("grow".into(), body)],
        ..SourceProgram::default()
    };
    let conjunction = Expr::And(Box::new(call("grow")), Box::new(empty_after_matching));
    let goal = union(
        Expr::Conv(Box::new(conjunction)),
        pair("surviving", "answer"),
    );

    let mut query = start(program, goal, Default::default()).unwrap();
    finish(&mut query, 1);
    assert_eq!(
        pairs(&query),
        BTreeSet::from([("surviving".into(), "answer".into())])
    );
}

#[test]
fn an_unseeded_recursive_operand_closes_while_its_sibling_keeps_growing() {
    let x = SourceTerm::Var(0);
    let grow = union(
        pair("seed", "zero"),
        seq(call("grow"), span(x.clone(), app("s", x))),
    );
    let program = SourceProgram {
        defs: vec![
            ("grow".into(), grow),
            ("cycle_a".into(), call("cycle_b")),
            ("cycle_b".into(), call("cycle_a")),
        ],
        ..SourceProgram::default()
    };
    let goal = Expr::And(
        Box::new(Expr::Conv(Box::new(call("cycle_a")))),
        Box::new(call("grow")),
    );

    let mut query = start(program, goal, Default::default()).unwrap();
    finish(&mut query, 1);
    assert!(query.answers().is_empty());
}

#[test]
fn incompatible_constructor_heads_close_before_opening_an_infinite_tail() {
    let x = SourceTerm::Var(0);
    let grow = "grow";
    let program = SourceProgram {
        defs: vec![(
            grow.into(),
            union(
                pair("seed", "z"),
                seq(call(grow), span(x.clone(), app("step", x.clone()))),
            ),
        )],
        ..SourceProgram::default()
    };
    let other_arity = SourceTerm::App(Box::new(app("f", x.clone())), Box::new(x.clone()));
    for incompatible in [app("g", x.clone()), other_arity] {
        let goal = seq(
            span(x.clone(), app("f", x.clone())),
            seq(span(incompatible, x.clone()), call(grow)),
        );
        let mut query = start(program.clone(), goal, Default::default()).unwrap();
        let step = query.advance(1);
        assert_eq!(step.status, EngineStatus::Complete);
        assert!(step.emitted.is_empty());
        assert!(query.answers().is_empty());
    }
}

#[test]
fn inhabited_hidden_sort_guard_does_not_keep_a_recursive_table_open() {
    let reach = call("reach");
    let identity = Expr::Span(Span {
        l: sym("a"),
        r: sym("a"),
        c: vec![app("Any", SourceTerm::Var(0))],
    });
    let program = SourceProgram {
        defs: vec![(
            "reach".into(),
            union(pair("a", "a"), seq(reach.clone(), identity)),
        )],
        sorts: vec![(
            "Any".into(),
            SourceSortDef {
                cases: vec![],
                rest: Some((vec![], None)),
            },
        )],
    };

    let mut query = start(program, reach, Default::default()).unwrap();
    finish(&mut query, 1);
    assert_eq!(pairs(&query), BTreeSet::from([("a".into(), "a".into())]));
    assert_eq!(query.answers().len(), 1);
    assert!(query.answers()[0].constraints.is_empty());
}

#[test]
fn projection_checks_hidden_intersections_and_keeps_visible_guards() {
    let singleton = |name: &str, symbol: &str| {
        (
            name.to_owned(),
            SourceSortDef {
                cases: vec![(symbol.to_owned(), vec![])],
                rest: None,
            },
        )
    };
    let program = SourceProgram {
        sorts: vec![singleton("A", "a"), singleton("B", "b")],
        ..SourceProgram::default()
    };
    let visible = SourceTerm::Var(0);
    let hidden = SourceTerm::Var(1);
    let valid = Expr::Span(Span {
        l: visible.clone(),
        r: sym("kept"),
        c: vec![app("A", visible), app("B", hidden.clone())],
    });
    let invalid = Expr::Span(Span {
        l: sym("a"),
        r: sym("rejected"),
        c: vec![app("A", hidden.clone()), app("B", hidden)],
    });
    let first_hidden = SourceTerm::Var(3);
    let second_hidden = SourceTerm::Var(9);
    let independent = Expr::Span(Span {
        l: sym("a"),
        r: sym("independent"),
        c: vec![
            app("A", first_hidden.clone()),
            app("B", second_hidden),
            app("A", first_hidden),
        ],
    });

    let mut query = start(
        program,
        union(union(valid, invalid), independent),
        Default::default(),
    )
    .unwrap();
    finish(&mut query, 1);
    assert_eq!(
        pairs(&query),
        BTreeSet::from([
            ("$0".into(), "kept".into()),
            ("a".into(), "independent".into()),
        ])
    );
    let row = query.answers().iter().find(|row| row.width == 1).unwrap();
    assert_eq!(row.constraints.len(), 1);
    assert_eq!(view(&query, row.constraints[0]), "A($0)");
    assert!(query
        .answers()
        .iter()
        .any(|row| row.width == 0 && row.constraints.is_empty()));
}

#[test]
fn a_nested_hidden_sort_conflict_refutes_a_row_with_a_residual_disequality() {
    let program = SourceProgram {
        sorts: [("A", "a"), ("B", "b")]
            .into_iter()
            .map(|(sort, member)| {
                (
                    sort.into(),
                    SourceSortDef {
                        cases: vec![(member.into(), vec![])],
                        rest: None,
                    },
                )
            })
            .collect(),
        ..SourceProgram::default()
    };
    let input = SourceTerm::Var(0);
    let hidden = SourceTerm::Var(1);
    let different = SourceTerm::App(Box::new(app("!=", input.clone())), Box::new(sym("a")));
    let rejected = Expr::Span(Span {
        l: input.clone(),
        r: sym("rejected"),
        c: vec![
            different.clone(),
            app("A", hidden.clone()),
            app("B", hidden.clone()),
        ],
    });
    let retained = Expr::Span(Span {
        l: input,
        r: sym("retained"),
        c: vec![different, app("A", hidden)],
    });
    let mut query = start(
        program,
        Expr::Conv(Box::new(union(rejected, retained))),
        Default::default(),
    )
    .unwrap();
    finish(&mut query, 1);
    assert_eq!(
        pairs(&query),
        BTreeSet::from([("retained".into(), "$0".into())])
    );
    let [answer] = query.answers() else {
        panic!("expected one exact retained row");
    };
    assert_eq!(answer.width, answer.visible_width);
    assert_eq!(answer.constraints.len(), 1);
}

#[test]
fn rejects_undefined_calls_before_opening_the_query() {
    let result = start(
        SourceProgram::default(),
        call("missing"),
        Default::default(),
    );
    assert!(matches!(result, Err(ValidationError::UndefinedCall(name)) if name == "missing"));
}

#[test]
fn checks_the_fixed_sort_after_another_subdemand_binds_the_argument() {
    let program = SourceProgram {
        sorts: vec![(
            "singleton".into(),
            SourceSortDef {
                cases: vec![("a".into(), vec![])],
                rest: None,
            },
        )],
        ..SourceProgram::default()
    };
    let x = SourceTerm::Var(50);
    let guarded = Expr::Span(Span {
        l: x.clone(),
        r: x.clone(),
        c: vec![app("singleton", x)],
    });
    let goal = Expr::And(
        Box::new(union(pair("a", "a"), pair("b", "b"))),
        Box::new(Expr::Conv(Box::new(guarded))),
    );
    let mut query = start(program, goal, Default::default()).unwrap();
    finish(&mut query, 1);
    assert_eq!(pairs(&query), BTreeSet::from([("a".into(), "a".into())]));
    assert!(query.answers().iter().all(|row| row.constraints.is_empty()));
}

#[test]
fn source_demand_closes_a_false_converse_branch_and_keeps_a_symbolic_answer() {
    let program = SourceProgram {
        defs: vec![(
            "p".into(),
            union(call("p"), span(sym("a"), app("f", SourceTerm::Var(0)))),
        )],
        ..SourceProgram::default()
    };
    let reversed = Expr::Conv(Box::new(call("p")));
    let impossible = Expr::And(Box::new(pair("b", "wrong")), Box::new(reversed));
    let symbolic = seq(pair("origin", "a"), call("p"));
    let mut query = start(program, union(impossible, symbolic), Default::default()).unwrap();
    finish(&mut query, 1);
    assert_eq!(
        pairs(&query),
        BTreeSet::from([("origin".into(), "f($0)".into())])
    );
    assert_eq!(query.answers().len(), 1);
}

#[test]
fn scoped_runtime_agrees_with_finite_relational_fixed_points() {
    type Relation = BTreeSet<(usize, usize)>;
    const NAMES: [&str; 4] = ["a", "b", "c", "d"];

    fn rows(mask: u16) -> Relation {
        (0..16)
            .filter(|&index| mask & (1 << index) != 0)
            .map(|index| (index / 4, index % 4))
            .collect()
    }

    fn source(relation: &Relation) -> Expr {
        relation.iter().fold(Expr::Zero, |body, &(left, right)| {
            union(body, pair(NAMES[left], NAMES[right]))
        })
    }

    fn converse(relation: &Relation) -> Relation {
        relation
            .iter()
            .map(|&(left, right)| (right, left))
            .collect()
    }

    fn compose(left: &Relation, right: &Relation) -> Relation {
        left.iter()
            .flat_map(|&(x, y)| {
                right
                    .iter()
                    .filter_map(move |&(z, w)| (y == z).then_some((x, w)))
            })
            .collect()
    }

    fn meet(left: Expr, right: Expr) -> Expr {
        Expr::And(Box::new(left), Box::new(right))
    }

    fn flip(body: Expr) -> Expr {
        Expr::Conv(Box::new(body))
    }

    for (mask_left, mask_right) in [
        (0x0212, 0x1188),
        (0x1248, 0x8421),
        (0x0000, 0x2284),
        (0x5a3c, 0x4012),
    ] {
        let seed_left = rows(mask_left);
        let seed_right = rows(mask_right);
        let mut left = Relation::new();
        let mut right = Relation::new();
        loop {
            let mut next_left = seed_left.clone();
            next_left.extend(
                compose(&left, &right)
                    .intersection(&converse(&right))
                    .copied(),
            );
            let mut next_right = seed_right.clone();
            next_right.extend(compose(&right, &right));
            next_right.extend(converse(&left));
            if next_left == left && next_right == right {
                break;
            }
            left = next_left;
            right = next_right;
        }

        let program = SourceProgram {
            defs: vec![
                (
                    "left".into(),
                    union(
                        source(&seed_left),
                        meet(seq(call("left"), call("right")), flip(call("right"))),
                    ),
                ),
                (
                    "right".into(),
                    union(
                        source(&seed_right),
                        union(seq(call("right"), call("right")), flip(call("left"))),
                    ),
                ),
            ],
            ..SourceProgram::default()
        };
        let body = union(seq(call("left"), flip(call("right"))), flip(call("left")));
        let expected = compose(&left, &converse(&right))
            .union(&converse(&left))
            .filter(|&&(x, _)| x == 1)
            .map(|&(x, y)| (NAMES[x].to_owned(), NAMES[y].to_owned()))
            .collect::<BTreeSet<_>>();
        let mut query = start(
            program,
            meet(body, span(sym("b"), SourceTerm::Var(16))),
            Default::default(),
        )
        .unwrap();
        finish(&mut query, 7);
        assert_eq!(
            pairs(&query),
            expected,
            "source seeds {mask_left:#06x}, {mask_right:#06x}"
        );
    }
}
