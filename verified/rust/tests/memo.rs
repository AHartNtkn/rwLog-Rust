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
