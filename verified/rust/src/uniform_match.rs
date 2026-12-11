//! Specialized matching for a uniform context with one hole and a ground target.
//!
//! The returned binding describes a solution for the hole before any caller
//! substitutions. Both operands and any returned view use the same template
//! slice. No context is expanded when recognizing or matching a shape.

use crate::term_view::{read, Head, Location, ScopedVar, Template, View};
use crate::unary_context::{prefix_residual, Context};

pub struct Binding {
    pub variable: ScopedVar,
    pub value: View,
}

pub enum Outcome {
    Unsupported,
    NoMatch,
    Bound(Binding),
}

struct UniformView {
    context: Context,
    tail: View,
}

fn wrapped(context: Context, index: usize, scope: usize) -> UniformView {
    UniformView {
        context,
        tail: View {
            location: Location::Template(index),
            scope,
        },
    }
}

fn inspect(templates: &[Template], view: View) -> Option<UniformView> {
    let empty = Context {
        constructor: 0,
        depth: 0,
    };

    match view.location {
        Location::Template(index) => {
            if index >= templates.len() {
                return None;
            }
            match &templates[index] {
                Template::Uniform(context, tail) => {
                    if *tail < index {
                        Some(wrapped(*context, *tail, view.scope))
                    } else {
                        None
                    }
                }
                Template::Slot(_) | Template::Symbol(_) => Some(UniformView {
                    context: empty,
                    tail: view,
                }),
                Template::App(_, _) => None,
            }
        }
        Location::Symbol(_) => Some(UniformView {
            context: empty,
            tail: view,
        }),
        Location::Uniform(context, tail) => {
            if tail < templates.len() {
                Some(wrapped(context, tail, view.scope))
            } else {
                None
            }
        }
    }
}

fn residual_view(context: Context, atom: View) -> Option<View> {
    if context.depth == 0 {
        return Some(atom);
    }
    match atom.location {
        Location::Template(index) => Some(View {
            location: Location::Uniform(context, index),
            scope: atom.scope,
        }),
        Location::Symbol(_) | Location::Uniform(_, _) => None,
    }
}

/// Computes the exact binding for a uniform prefix around one unbound slot
/// against a uniform ground term with an atomic tail. Other shapes and invalid
/// references return `Unsupported`, leaving them to the general matcher.
pub fn match_uniform(templates: &[Template], pattern: View, target: View) -> Outcome {
    let Some(pattern_view) = inspect(templates, pattern) else {
        return Outcome::Unsupported;
    };
    let Some(target_view) = inspect(templates, target) else {
        return Outcome::Unsupported;
    };

    let Some(Head::Var(variable)) = read(templates, pattern_view.tail) else {
        return Outcome::Unsupported;
    };
    let Some(Head::Symbol(_)) = read(templates, target_view.tail) else {
        return Outcome::Unsupported;
    };

    let Some(residual) = prefix_residual(pattern_view.context, target_view.context) else {
        return Outcome::NoMatch;
    };
    let Some(value) = residual_view(residual, target_view.tail) else {
        return Outcome::Unsupported;
    };
    Outcome::Bound(Binding { variable, value })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn template(index: usize, scope: usize) -> View {
        View {
            location: Location::Template(index),
            scope,
        }
    }

    fn unary(constructor: u32, depth: u64) -> Context {
        Context { constructor, depth }
    }

    fn virtual_context(context: Context, tail: usize, scope: usize) -> View {
        View {
            location: Location::Uniform(context, tail),
            scope,
        }
    }

    #[test]
    fn binds_scoped_hole_to_compressed_residual() {
        let templates = [
            Template::Slot(42),
            Template::Symbol(17),
            Template::Uniform(unary(9, 1 << 30), 0),
        ];
        let target = virtual_context(unary(9, 1 << 60), 1, 23);
        let Outcome::Bound(binding) = match_uniform(&templates, template(2, 13), target) else {
            panic!("expected a matching compressed binding");
        };
        assert_eq!(binding.variable.slot, 42);
        assert_eq!(binding.variable.scope, 13);
        assert_eq!(binding.value.scope, 23);
        let Location::Uniform(residual, tail) = binding.value.location else {
            panic!("expected the returned value to keep its compressed descriptor");
        };
        assert_eq!(residual.depth, (1 << 60) - (1 << 30));
        assert_eq!(residual.constructor, 9);
        assert_eq!(tail, 1);
    }

    #[test]
    fn exact_failures_have_no_residual() {
        let templates = [Template::Slot(42), Template::Symbol(17)];
        let pattern = virtual_context(unary(9, 2), 0, 13);
        for target in [
            virtual_context(unary(10, 2), 1, 23),
            virtual_context(unary(9, 1), 1, 23),
            template(1, 23),
        ] {
            assert!(matches!(
                match_uniform(&templates, pattern, target),
                Outcome::NoMatch
            ));
        }
    }

    #[test]
    fn unsupported_shapes_and_handles_preserve_fallback() {
        let templates = [
            Template::Slot(42),
            Template::Symbol(17),
            Template::App(0, 0),
            Template::App(1, 1),
            Template::Uniform(unary(1, 1), 4),
        ];
        for (pattern, target) in [
            (template(2, 13), template(1, 23)),
            (template(0, 13), virtual_context(unary(9, 2), 3, 23)),
            (template(4, 13), template(1, 23)),
            (template(8, 13), template(1, 23)),
        ] {
            assert!(matches!(
                match_uniform(&templates, pattern, target),
                Outcome::Unsupported
            ));
        }
    }

    #[test]
    fn zero_residual_keeps_original_tail_view() {
        let templates = [
            Template::Slot(42),
            Template::Symbol(17),
            Template::Uniform(unary(10, 0), 1),
        ];
        let pattern = virtual_context(unary(9, 41), 0, 13);
        let target = virtual_context(unary(9, 41), 2, 23);
        let Outcome::Bound(binding) = match_uniform(&templates, pattern, target) else {
            panic!("expected the whole prefix to match");
        };
        assert!(matches!(binding.value.location, Location::Template(2)));
        assert_eq!(binding.value.scope, 23);
        assert!(matches!(
            read(&templates, binding.value),
            Some(Head::Symbol(17))
        ));
    }

    #[test]
    fn bare_hole_matches_a_synthetic_atom() {
        let templates = [Template::Slot(42)];
        let atom = View {
            location: Location::Symbol(17),
            scope: 23,
        };
        let Outcome::Bound(binding) = match_uniform(&templates, template(0, 13), atom) else {
            panic!("expected the atom to fill the hole");
        };
        assert!(matches!(binding.value.location, Location::Symbol(17)));
        assert_eq!(binding.value.scope, 23);
    }
}
