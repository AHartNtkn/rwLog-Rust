use rwlog_core::{
    eval::{Answers, Expr, Unfolding},
    span::Span,
    store::{Node, Store, TermId},
};

fn show(store: &mut Store, term: TermId) -> String {
    match store.read(term) {
        Node::Sym(0) => "z".into(),
        Node::Sym(1) => "s".into(),
        Node::App(f, arg) => format!("{}({})", show(store, f), show(store, arg)),
        _ => unreachable!("the count example has only ground answers"),
    }
}

fn main() {
    let depth = match std::env::args().nth(1) {
        Some(depth) => depth.parse().expect("depth must be a nonnegative integer"),
        None => 4,
    };

    let mut store = Store::new();
    let zero = store.alloc(Node::Sym(0));
    let successor = store.alloc(Node::Sym(1));
    let var = store.root();
    let next = store.alloc(Node::App(successor, var));
    let nil = store.alloc(Node::Nil);
    let seed = Expr::Span(Span {
        l: zero,
        r: zero,
        c: nil,
    });
    let advance = Expr::Span(Span {
        l: var,
        r: next,
        c: nil,
    });
    let defs = [Expr::Or(
        Box::new(seed),
        Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(advance))),
    )];

    let unfolding = Unfolding::new(store, Vec::from(defs));
    let ((mut answers, closed), unfolding) = unfolding.evaluate(depth, &Expr::Call(0));
    let mut store = unfolding.into_arena();
    while let Answers::Cons(span, rest) = answers {
        println!(
            "{} -> {}",
            show(&mut store, span.l),
            show(&mut store, span.r)
        );
        answers = *rest;
    }
    println!("closed = {closed}");
}
