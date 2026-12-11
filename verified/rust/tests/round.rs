use rwlog_core::{
    eval::{round, Answers, Expr},
    span::Span,
    store::{Node, Store},
};

#[test]
fn finite_converse_preserves_constraints_and_closes_after_unfolding() {
    let mut store = Store::new();
    let z = store.alloc(Node::Sym(1));
    let one = store.alloc(Node::Sym(2));
    let sort = store.alloc(Node::Sym(3));
    let constraint = store.alloc(Node::App(sort, z));
    let nil = store.alloc(Node::Nil);
    let constraints = store.alloc(Node::App(constraint, nil));
    let definitions = [Expr::Span(Span {
        l: z,
        r: one,
        c: constraints,
    })];
    let query = Expr::Conv(Box::new(Expr::Call(0)));

    let (answers, closed) = round(&mut store, &definitions, 0, &query);
    assert!(matches!(answers, Answers::Nil));
    assert!(!closed);

    let (answers, closed) = round(&mut store, &definitions, 1, &query);
    assert!(closed);
    let Answers::Cons(answer, rest) = answers else {
        panic!("expected a converse answer");
    };
    assert!(matches!(*rest, Answers::Nil));
    assert!(store.same(answer.l, one));
    assert!(store.same(answer.r, z));
    assert!(store.same(answer.c, constraints));
}

#[test]
fn recursive_composition_adds_answers_and_remains_open() {
    let mut store = Store::new();
    let zero = store.alloc(Node::Sym(1));
    let succ = store.alloc(Node::Sym(2));
    let variable = store.root();
    let successor = store.alloc(Node::App(succ, variable));
    let nil = store.alloc(Node::Nil);
    let start = Expr::Span(Span {
        l: zero,
        r: zero,
        c: nil,
    });
    let advance = Expr::Span(Span {
        l: variable,
        r: successor,
        c: nil,
    });
    let definitions = [Expr::Or(
        Box::new(start),
        Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(advance))),
    )];

    let (answers, closed) = round(&mut store, &definitions, 3, &Expr::Call(0));
    assert!(!closed);
    let one = store.alloc(Node::App(succ, zero));
    let two = store.alloc(Node::App(succ, one));
    let mut remaining = answers;
    for expected in [zero, one, two] {
        let Answers::Cons(answer, rest) = remaining else {
            panic!("expected another answer");
        };
        assert!(store.same(answer.l, zero));
        assert!(store.same(answer.r, expected));
        assert!(store.same(answer.c, nil));
        remaining = *rest;
    }
    assert!(matches!(remaining, Answers::Nil));
}

#[test]
fn conjunction_drops_mismatches_and_keeps_matching_answers() {
    let mut store = Store::new();
    let left = store.alloc(Node::Sym(1));
    let right = store.alloc(Node::Sym(2));
    let nil = store.alloc(Node::Nil);
    let a = Span {
        l: left,
        r: right,
        c: nil,
    };
    let b = Span {
        l: right,
        r: left,
        c: nil,
    };
    let query = Expr::And(
        Box::new(Expr::Or(Box::new(Expr::Span(b)), Box::new(Expr::Span(a)))),
        Box::new(Expr::Span(a)),
    );
    let (answers, closed) = round(&mut store, &[], 0, &query);
    assert!(closed);
    let Answers::Cons(answer, rest) = answers else {
        panic!("expected the matching answer");
    };
    assert!(matches!(*rest, Answers::Nil));
    assert!(store.same(answer.l, a.l));
    assert!(store.same(answer.r, a.r));
}
