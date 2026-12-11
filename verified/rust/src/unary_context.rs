//! Compact contexts with repetitions of one unary constructor.
//!
//! The caller owns the term in the hole. A zero depth denotes the hole
//! regardless of the constructor stored in the descriptor.

#[derive(Clone, Copy)]
pub struct Context {
    pub constructor: u32,
    pub depth: u64,
}

pub fn same(left: Context, right: Context) -> bool {
    left.depth == right.depth && (left.depth == 0 || left.constructor == right.constructor)
}

/// The outer wrapper's constructor, if one exists.
pub fn root(context: Context) -> Option<u32> {
    if context.depth == 0 {
        None
    } else {
        Some(context.constructor)
    }
}

/// The context underneath the outer wrapper.
pub fn child(context: Context) -> Option<Context> {
    if context.depth == 0 {
        None
    } else {
        Some(Context {
            depth: context.depth - 1,
            ..context
        })
    }
}

/// Returns the composed context when it is uniform and its depth fits in a word.
pub fn compose(outer: Context, inner: Context) -> Option<Context> {
    if outer.depth == 0 {
        Some(inner)
    } else if inner.depth == 0 {
        Some(outer)
    } else if outer.constructor != inner.constructor || outer.depth > u64::MAX - inner.depth {
        None
    } else {
        Some(Context {
            depth: outer.depth + inner.depth,
            ..outer
        })
    }
}

/// Matches `prefix[hole]` against `target[atom]`, with an arbitrary atomic tail.
/// If they match, the hole is the returned context applied to that same atom.
pub fn prefix_residual(prefix: Context, target: Context) -> Option<Context> {
    if (prefix.depth == 0 || prefix.constructor == target.constructor)
        && prefix.depth <= target.depth
    {
        Some(Context {
            depth: target.depth - prefix.depth,
            ..target
        })
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compressed_context_doubling_and_navigation() {
        let mut context = Context {
            constructor: 5,
            depth: 1,
        };
        for _ in 0..60 {
            context = compose(context, context).unwrap();
        }
        assert_eq!(context.depth, 1 << 60);
        assert!(same(
            context,
            Context {
                constructor: 5,
                depth: 1 << 60
            }
        ));
        assert_eq!(root(context), Some(5));
        assert_eq!(child(context).unwrap().depth, (1 << 60) - 1);

        let prefix = Context {
            constructor: 5,
            depth: 1 << 40,
        };
        let residual = prefix_residual(prefix, context).unwrap();
        assert!(same(compose(prefix, residual).unwrap(), context));
    }

    #[test]
    fn empty_context_is_identity_and_bounds_are_checked() {
        let zero = Context {
            constructor: 7,
            depth: 0,
        };
        let base = Context {
            constructor: 9,
            depth: u64::MAX,
        };
        let unit = Context {
            constructor: 9,
            depth: 1,
        };
        let different = Context {
            constructor: 8,
            depth: 1,
        };
        assert!(same(
            zero,
            Context {
                constructor: 0,
                depth: 0
            }
        ));
        assert!(root(zero).is_none());
        assert!(child(zero).is_none());
        assert!(same(compose(zero, base).unwrap(), base));
        assert!(same(compose(base, zero).unwrap(), base));
        assert!(compose(base, unit).is_none());
        assert!(compose(unit, different).is_none());
        assert!(prefix_residual(base, unit).is_none());
        assert!(prefix_residual(different, base).is_none());
        assert!(same(prefix_residual(zero, base).unwrap(), base));
        assert!(same(prefix_residual(base, base).unwrap(), zero));
    }
}
