use rwlog_core::{
    eval::{memoized_round, round, Answers, Expr},
    span::Span,
    store::{Node, Store},
};

fn repeated_subproblem(arena: &mut Store) -> [Expr; 1] {
    let z = arena.alloc(Node::Sym(1));
    let nil = arena.alloc(Node::Nil);
    let identity = Span { l: z, r: z, c: nil };
    [Expr::Or(
        Box::new(Expr::Span(identity)),
        Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)))),
    )]
}

fn count(mut spans: Answers) -> usize {
    let mut size = 0;
    while let Answers::Cons(_, tail) = spans {
        spans = *tail;
        size += 1;
    }
    size
}

#[test]
fn pinned_policy_closes_a_failed_boundary_with_a_pending_productive_call() {
    use rwlog_core::{eval::Unfolding, search::{Search, SearchStep}};

    let mut arena = Store::new();
    let nil = arena.alloc(Node::Nil);
    let symbols: Vec<_> = (0..8).map(|i| arena.alloc(Node::Sym(i))).collect();
    let ground = |left: usize, right: usize| Expr::Span(Span {
        l: symbols[left], r: symbols[right], c: nil,
    });
    let seq = |left, right| Expr::Seq(Box::new(left), Box::new(right));
    let or = |left, right| Expr::Or(Box::new(left), Box::new(right));
    let body = or(ground(1, 2), Expr::Call(0));
    let pending = seq(ground(0, 1), Expr::Call(0));
    let rejected = seq(seq(pending, ground(2, 3)), ground(4, 5));
    let query = or(rejected, ground(6, 7));
    let SearchStep::Complete { depth: 0, answers, mut unfolding } =
        Search::new(Unfolding::new(arena, vec![body]), query).advance_pinned()
    else {
        panic!("the pinned round has eliminated the pending product");
    };
    let Answers::Cons(answer, tail) = answers else { panic!("the other branch remains") };
    assert!(matches!(*tail, Answers::Nil));
    assert!(matches!(unfolding.inspect(answer.l), Some(Node::Sym(6))));
    assert!(matches!(unfolding.inspect(answer.r), Some(Node::Sym(7))));
}

#[test]
fn published_terms_can_be_read_and_search_can_resume() {
    use rwlog_core::{eval::Unfolding, search::{Search, SearchStep}};

    let mut arena = Store::new();
    let atom = arena.alloc(Node::Sym(42));
    let nil = arena.alloc(Node::Nil);
    let seed = Span { l: atom, r: atom, c: nil };
    let query = Expr::Or(Box::new(Expr::Span(seed)), Box::new(Expr::Call(0)));
    let state = Search::new(Unfolding::new(arena, vec![Expr::Span(seed)]), query);
    let SearchStep::Emitted { depth: 0, answers, mut next } = state.advance() else {
        panic!("the first round has a pending call");
    };
    let Answers::Cons(answer, _) = answers else { panic!("the seed is available") };
    assert!(matches!(next.inspect(answer.l), Some(Node::Sym(42))));
    assert!(matches!(next.advance(), SearchStep::Complete { depth: 1, .. }));
}

#[test]
fn nonlinear_unfolding_reuses_identical_calls_without_changing_round_coverage() {
    let depth = 4;
    let query = Expr::Call(0);
    let mut naive_arena = Store::new();
    let naive_defs = repeated_subproblem(&mut naive_arena);
    let (naive, naive_closed) = round(&mut naive_arena, &naive_defs, depth, &query);

    let mut memo_arena = Store::new();
    let memo_defs = repeated_subproblem(&mut memo_arena);
    let (memo, memo_closed) = memoized_round(&mut memo_arena, &memo_defs, depth, &query);

    assert_eq!(count(memo), count(naive));
    assert!(!memo_closed);
    assert!(!naive_closed);
    assert!(memo_arena.ticks() < naive_arena.ticks());
}

#[test]
fn a_cached_call_keeps_its_depth_specific_completion_flag() {
    let mut arena = Store::new();
    let defs = [Expr::Call(1), Expr::Zero];
    let query = Expr::Or(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)));
    let (shallow, shallow_closed) = memoized_round(&mut arena, &defs, 1, &query);
    let (deep, deep_closed) = memoized_round(&mut arena, &defs, 2, &query);
    assert!(matches!(shallow, Answers::Nil));
    assert!(!shallow_closed);
    assert!(matches!(deep, Answers::Nil));
    assert!(deep_closed);
}

#[test]
fn later_depths_reuse_the_same_program_snapshot_and_keep_exact_lower_levels() {
    use rwlog_core::eval::Unfolding;

    let mut arena = Store::new();
    let definitions = Vec::from(repeated_subproblem(&mut arena));
    let engine = Unfolding::new(arena, definitions);
    let query = Expr::Call(0);

    let ((third, third_closed), engine) = engine.evaluate(3, &query);
    let ticks_at_three = engine.ticks();
    let ((fourth, fourth_closed), engine) = engine.evaluate(4, &query);
    let ticks_at_four = engine.ticks();
    let ((third_again, third_again_closed), engine) = engine.evaluate(3, &query);

    let mut baseline_arena = Store::new();
    let baseline_defs = repeated_subproblem(&mut baseline_arena);
    let baseline_start = baseline_arena.ticks();
    let (fresh_fourth, fresh_closed) =
        memoized_round(&mut baseline_arena, &baseline_defs, 4, &query);
    assert_eq!(count(fourth), count(fresh_fourth));
    assert_eq!(fourth_closed, fresh_closed);
    assert_eq!(count(third), count(third_again));
    assert_eq!(third_closed, third_again_closed);
    assert!(!third_closed);
    assert_eq!(engine.ticks(), ticks_at_four);
    assert!(ticks_at_four - ticks_at_three < baseline_arena.ticks() - baseline_start);
}

#[test]
fn a_meet_under_composition_uses_one_shared_witness() {
    let mut arena = Store::new();
    let nil = arena.alloc(Node::Nil);
    let start = arena.alloc(Node::Sym(0));
    let left = arena.alloc(Node::Sym(1));
    let right = arena.alloc(Node::Sym(2));
    let end = arena.alloc(Node::Sym(3));
    let branches = Expr::Or(
        Box::new(Expr::Span(Span {
            l: start,
            r: left,
            c: nil,
        })),
        Box::new(Expr::Span(Span {
            l: start,
            r: right,
            c: nil,
        })),
    );
    let meet = Expr::And(
        Box::new(Expr::Span(Span {
            l: left,
            r: end,
            c: nil,
        })),
        Box::new(Expr::Span(Span {
            l: right,
            r: end,
            c: nil,
        })),
    );
    let query = Expr::Seq(Box::new(branches), Box::new(meet));
    let (answers, closed) = memoized_round(&mut arena, &[], 0, &query);
    assert!(closed);
    assert!(matches!(answers, Answers::Nil));
}

#[test]
fn repeated_variable_matching_rejects_a_finite_term_cycle() {
    let mut arena = Store::new();
    let nil = arena.alloc(Node::Nil);
    let x = arena.root();
    let pair = arena.alloc(Node::Sym(1));
    let f = arena.alloc(Node::Sym(2));
    let pair_x = arena.alloc(Node::App(pair, x));
    let pair_x_x = arena.alloc(Node::App(pair_x, x));
    let f_x = arena.alloc(Node::App(f, x));
    let pair_x_f_x = arena.alloc(Node::App(pair_x, f_x));
    let query = Expr::Seq(
        Box::new(Expr::Span(Span {
            l: x,
            r: pair_x_x,
            c: nil,
        })),
        Box::new(Expr::Span(Span {
            l: pair_x_f_x,
            r: x,
            c: nil,
        })),
    );
    let (answers, closed) = memoized_round(&mut arena, &[], 0, &query);
    assert!(closed);
    assert!(matches!(answers, Answers::Nil));
}

#[test]
fn checked_empty_cycle_completes_without_unfolding_and_rejects_a_bad_certificate() {
    use rwlog_core::eval::Unfolding;

    let mut arena = Store::new();
    let z = arena.alloc(Node::Sym(1));
    let nil = arena.alloc(Node::Nil);
    let seed = Expr::Span(Span { l: z, r: z, c: nil });
    let defs = vec![Expr::Call(1), Expr::Call(0), seed];
    let engine = Unfolding::new(arena, defs);
    let query = Expr::Call(0);
    let initial_ticks = engine.ticks();

    let ((open, closed), engine) = engine.evaluate_certified(3, &query, &[false, false, false]);
    assert!(matches!(open, Answers::Nil));
    assert!(!closed);

    let ((empty, closed), engine) = engine.evaluate_certified(3, &query, &[false, false, true]);
    assert!(matches!(empty, Answers::Nil));
    assert!(closed);
    assert_eq!(engine.ticks(), initial_ticks);
}

#[test]
fn source_budget_requests_preserve_the_unfolding_snapshot() {
    use rwlog_core::{eval::Unfolding, graded::GradedAnswers};

    let mut arena = Store::new();
    let z = arena.alloc(Node::Sym(1));
    let nil = arena.alloc(Node::Nil);
    let session = Unfolding::new(arena, vec![Expr::Span(Span { l: z, r: z, c: nil })]);
    let query = Expr::Call(0);

    let ((_, complete), session) = session.evaluate(1, &query);
    assert!(complete);
    let (shallow, session) = session.evaluate_graded(1, &query);
    assert!(matches!(shallow, GradedAnswers::Nil));
    let (deep, session) = session.evaluate_graded(2, &query);
    let GradedAnswers::Cons(weight, _, rest) = deep else {
        panic!("the call should have one answer at budget two");
    };
    assert_eq!(weight, 2);
    assert!(matches!(*rest, GradedAnswers::Nil));

    let ticks = session.ticks();
    let ((_, complete), session) = session.evaluate(1, &query);
    assert!(complete);
    assert_eq!(session.ticks(), ticks);
}
