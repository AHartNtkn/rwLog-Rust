//! Immutable term templates read under an explicit variable scope.
//!
//! Template references point to earlier entries in the same immutable slice.
//! Exposing a unary context creates two small views and leaves the slice intact.

use crate::unary_context::{child, Context};

#[derive(Clone, Copy)]
pub enum Template {
    Slot(u32),
    Symbol(u32),
    App(usize, usize),
    Uniform(Context, usize),
}

#[derive(Clone, Copy)]
pub struct ScopedVar {
    pub scope: usize,
    pub slot: u32,
}

#[derive(Clone, Copy)]
pub enum Location {
    Template(usize),
    Symbol(u32),
    Uniform(Context, usize),
}

#[derive(Clone, Copy)]
pub struct View {
    pub location: Location,
    pub scope: usize,
}

pub enum Head {
    Var(ScopedVar),
    Symbol(u32),
    App(View, View),
}

fn uniform_head(residual: Context, tail: usize, scope: usize) -> Head {
    Head::App(
        View {
            location: Location::Symbol(residual.constructor),
            scope,
        },
        View {
            location: Location::Uniform(residual, tail),
            scope,
        },
    )
}

fn read_template(templates: &[Template], mut index: usize, scope: usize) -> Option<Head> {
    // An empty wrapper can redirect this read only to an earlier template.
    loop {
        if index >= templates.len() {
            return None;
        }

        match &templates[index] {
            Template::Slot(slot) => return Some(Head::Var(ScopedVar { scope, slot: *slot })),
            Template::Symbol(symbol) => return Some(Head::Symbol(*symbol)),
            Template::App(left, right) => {
                if *left >= index || *right >= index {
                    return None;
                }

                return Some(Head::App(
                    View {
                        location: Location::Template(*left),
                        scope,
                    },
                    View {
                        location: Location::Template(*right),
                        scope,
                    },
                ));
            }
            Template::Uniform(context, tail) => {
                if *tail >= index {
                    return None;
                }

                match child(*context) {
                    Some(residual) => return Some(uniform_head(residual, *tail, scope)),
                    None => index = *tail,
                }
            }
        }
    }
}

/// Reads one head, keeping application children as views. Invalid references
/// encountered during the head read return no result.
pub fn read(templates: &[Template], view: View) -> Option<Head> {
    match view.location {
        Location::Template(index) => read_template(templates, index, view.scope),
        Location::Symbol(symbol) => Some(Head::Symbol(symbol)),
        Location::Uniform(context, tail) => {
            if tail >= templates.len() {
                return None;
            }

            match child(context) {
                Some(residual) => Some(uniform_head(residual, tail, view.scope)),
                None => read_template(templates, tail, view.scope),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn slot(templates: &[Template], view: View) -> (usize, u32) {
        let Some(Head::Var(variable)) = read(templates, view) else {
            panic!("expected a variable");
        };
        (variable.scope, variable.slot)
    }

    #[test]
    fn repeated_slot_shares_one_key_in_a_scope() {
        let templates = [Template::Slot(4), Template::App(0, 0)];
        let first = View {
            location: Location::Template(1),
            scope: 20,
        };
        let Some(Head::App(left, right)) = read(&templates, first) else {
            panic!("expected an application");
        };
        assert_eq!(slot(&templates, left), (20, 4));
        assert_eq!(slot(&templates, right), (20, 4));

        let second = View { scope: 21, ..first };
        let Some(Head::App(left, right)) = read(&templates, second) else {
            panic!("expected an application");
        };
        assert_eq!(slot(&templates, left), (21, 4));
        assert_eq!(slot(&templates, right), (21, 4));
    }

    #[test]
    fn large_context_read_keeps_compressed_child() {
        let context = Context {
            constructor: 7,
            depth: 1 << 60,
        };
        let templates = [Template::Slot(42), Template::Uniform(context, 0)];
        let view = View {
            location: Location::Template(1),
            scope: 5,
        };
        let Some(Head::App(wrapper, rest)) = read(&templates, view) else {
            panic!("expected a unary constructor");
        };
        assert!(matches!(read(&templates, wrapper), Some(Head::Symbol(7))));
        let Location::Uniform(residual, tail) = rest.location else {
            panic!("expected a compressed child");
        };
        assert_eq!(residual.depth, (1 << 60) - 1);
        assert_eq!(residual.constructor, 7);
        assert_eq!(tail, 0);
        assert_eq!(rest.scope, view.scope);

        let leaf_view = View {
            location: Location::Uniform(
                Context {
                    depth: 0,
                    ..context
                },
                tail,
            ),
            scope: rest.scope,
        };
        assert_eq!(slot(&templates, leaf_view), (5, 42));
    }

    #[test]
    fn empty_contexts_defer_to_the_tail() {
        let identity = Context {
            constructor: 7,
            depth: 0,
        };
        let templates = [
            Template::Symbol(3),
            Template::Uniform(identity, 0),
            Template::Uniform(identity, 1),
        ];
        let view = View {
            location: Location::Template(2),
            scope: 5,
        };
        assert!(matches!(read(&templates, view), Some(Head::Symbol(3))));
    }

    #[test]
    fn malformed_references_are_rejected() {
        let identity = Context {
            constructor: 0,
            depth: 0,
        };
        let templates = [
            Template::Uniform(identity, 0),
            Template::App(0, 2),
            Template::Symbol(9),
        ];
        for index in [0, 1, 3] {
            let view = View {
                location: Location::Template(index),
                scope: 5,
            };
            assert!(read(&templates, view).is_none());
        }
        let missing_tail = View {
            location: Location::Uniform(
                Context {
                    depth: 1,
                    ..identity
                },
                3,
            ),
            scope: 5,
        };
        assert!(read(&templates, missing_tail).is_none());
    }
}
