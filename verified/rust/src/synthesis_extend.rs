//! Extend a certified synthesis signature by checking only appended observations.

use crate::{
    eval::Unfolding,
    synthesis_buckets::Bucket,
    synthesis_index::Node,
    synthesis_observation::Verified,
    synthesis_resume::{self, Candidate, Charges, Completed, Limits, Observation, Pending},
};

pub struct Certified {
    candidate: Candidate,
    completed: Completed,
}

pub struct State {
    candidate: Candidate,
    prefix: Vec<u128>,
    suffix: synthesis_resume::State,
}

pub struct Capacity {
    pub previous: Certified,
    pub additional: Vec<Observation>,
}

pub enum Step {
    Pending(State, Pending),
    Absent(Certified, usize),
    Complete(Certified),
}

const MAX_OBSERVATIONS: usize = isize::MAX as usize / 128;

/// Start checking a fresh observation vector for one candidate.
pub fn start(
    session: Unfolding,
    provenance: Vec<Node>,
    candidate: Candidate,
    observations: Vec<Observation>,
) -> State {
    let suffix = synthesis_resume::start(session, provenance, candidate, observations);
    State {
        candidate,
        prefix: Vec::new(),
        suffix,
    }
}

/// The completed signature and packed syntax can be read by the normal bucket grouper.
pub fn result(certified: &Certified) -> &Completed {
    &certified.completed
}

/// Start at the first appended observation. The total width must fit the supplied
/// capacity. A refusal returns both inputs and leaves the evaluator untouched.
pub fn extend(
    previous: Certified,
    additional: Vec<Observation>,
    capacity: usize,
) -> Result<State, Capacity> {
    let earlier = previous.completed.verified.values.len();
    if capacity > MAX_OBSERVATIONS || earlier > capacity || additional.len() > capacity - earlier {
        return Err(Capacity {
            previous,
            additional,
        });
    }
    let candidate = previous.candidate;
    let suffix = synthesis_resume::start(
        previous.completed.session,
        previous.completed.provenance,
        candidate,
        additional,
    );
    Ok(State {
        candidate,
        prefix: previous.completed.verified.values,
        suffix,
    })
}

fn append_values(mut prefix: Vec<u128>, suffix: &[u128]) -> Vec<u128> {
    let mut position = 0;
    while position < suffix.len() {
        prefix.push(suffix[position]);
        position += 1;
    }
    prefix
}

/// Check up to one appended coordinate. A refused suffix returns the earlier
/// signature and the absolute coordinate that was refuted.
pub fn advance(state: State, limits: Limits) -> (Step, Charges) {
    let candidate = state.candidate;
    let prefix = state.prefix;
    let (step, charges) = synthesis_resume::advance(state.suffix, limits);
    let step = match step {
        synthesis_resume::Step::Pending(suffix, reason) => Step::Pending(
            State {
                candidate,
                prefix,
                suffix,
            },
            reason,
        ),
        synthesis_resume::Step::Absent(suffix, position) => {
            let absolute = prefix.len() + position;
            let (session, provenance) = synthesis_resume::release(suffix);
            Step::Absent(
                Certified {
                    candidate,
                    completed: Completed {
                        verified: Verified {
                            bucket: Bucket {
                                start: 0,
                                root: candidate.root,
                            },
                            values: prefix,
                        },
                        provenance,
                        session,
                    },
                },
                absolute,
            )
        }
        synthesis_resume::Step::Complete(mut completed) => {
            completed.verified.values = append_values(prefix, &completed.verified.values);
            Step::Complete(Certified {
                candidate,
                completed,
            })
        }
    };
    (step, charges)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        span::Span,
        store::{Node as ArenaNode, Store, TermId},
        synthesis_buckets,
        synthesis_index::{compile, Atom, Read, ReadLimits, Token},
        synthesis_point::Symbols,
    };

    const SYMBOLS: Symbols = Symbols {
        zero: 0,
        successor: 1,
        run: 2,
        example: 3,
        environment: 4,
    };
    const LIMITS: Limits = Limits {
        construction: 32,
        depth: 1,
        scans: 8,
    };
    const GROUP_LIMITS: synthesis_buckets::Limits = synthesis_buckets::Limits {
        buckets: 4,
        nodes: 4,
        work: 32,
    };
    const BASE: [Node; 2] = [Node::Atom(Atom::Zero), Node::Atom(Atom::Argument)];

    fn source_input(arena: &mut Store, program: TermId, argument: TermId) -> TermId {
        let environment = arena.alloc(ArenaNode::Sym(SYMBOLS.environment));
        let example = arena.alloc(ArenaNode::Sym(SYMBOLS.example));
        let applied = arena.alloc(ArenaNode::App(example, argument));
        let example = arena.alloc(ArenaNode::App(applied, environment));
        let run = arena.alloc(ArenaNode::Sym(SYMBOLS.run));
        let applied = arena.alloc(ArenaNode::App(run, program));
        arena.alloc(ArenaNode::App(applied, example))
    }

    fn observation(argument: u128, result: u128) -> Observation {
        Observation {
            argument,
            result,
            environment: vec![],
        }
    }

    fn begin(root: usize) -> State {
        let mut arena = Store::new();
        let zero = arena.alloc(ArenaNode::Sym(5));
        let identity = arena.alloc(ArenaNode::Sym(6));
        let numeral_zero = arena.alloc(ArenaNode::Sym(SYMBOLS.zero));
        let argument = arena.root();
        let constraints = arena.alloc(ArenaNode::Nil);
        let zero_source = Expr::Span(Span {
            l: source_input(&mut arena, zero, argument),
            r: numeral_zero,
            c: constraints,
        });
        let identity_source = Expr::Span(Span {
            l: source_input(&mut arena, identity, argument),
            r: argument,
            c: constraints,
        });
        let evaluator = Expr::Or(Box::new(zero_source), Box::new(identity_source));
        start(
            Unfolding::new(arena, vec![evaluator]),
            BASE.to_vec(),
            Candidate {
                evaluator: 0,
                program: if root == 0 { zero } else { identity },
                root,
                symbols: SYMBOLS,
            },
            vec![observation(0, 0)],
        )
    }

    fn certify(root: usize) -> Certified {
        let (step, charges) = advance(begin(root), LIMITS);
        let Step::Complete(certified) = step else {
            panic!("earlier observation was not certified");
        };
        assert_eq!(charges.construction, 11);
        assert_eq!(result(&certified).verified.values, [0]);
        certified
    }

    #[test]
    fn appended_source_observation_splits_an_existing_behavior_bucket() {
        let zero = certify(0);
        let identity = certify(1);
        let base = &result(&zero).provenance;
        let zero_prefix = &result(&zero).verified;
        let identity_prefix = &result(&identity).verified;
        let earlier_input = [
            zero_prefix.bucket,
            Bucket {
                start: zero_prefix.values.len(),
                root: identity_prefix.bucket.root,
            },
        ];
        let earlier_values = [
            zero_prefix.values.as_slice(),
            identity_prefix.values.as_slice(),
        ]
        .concat();
        let earlier = synthesis_buckets::group(
            base,
            &earlier_input,
            &earlier_values,
            zero_prefix.values.len(),
            GROUP_LIMITS,
        )
        .unwrap();
        assert_eq!(earlier.buckets.len(), 1);
        let mut earlier_provenance = base.clone();
        earlier_provenance.extend(earlier.appended);
        let index = compile(&earlier_provenance, 0, 8, 8).unwrap();
        let merged = earlier.buckets[0].root;
        let reads = ReadLimits {
            depth: 8,
            visits: 8,
            tokens: 8,
        };
        assert_eq!(index.count(merged), Ok(2));
        for (ordinal, atom) in [Atom::Zero, Atom::Argument].into_iter().enumerate() {
            assert!(matches!(
                index.read(merged, ordinal as u128, reads),
                Ok(Read::Witness { prefix, .. }) if prefix == vec![Token::Atom(atom)]
            ));
        }

        let zero_ticks = result(&zero).session.ticks();
        let identity_ticks = result(&identity).session.ticks();
        let Ok(zero_state) = extend(zero, vec![observation(7, 0)], 2) else {
            panic!("zero extension did not fit");
        };
        let Ok(identity_state) = extend(identity, vec![observation(7, 7)], 2) else {
            panic!("identity extension did not fit");
        };
        let (zero, zwork) = advance(zero_state, LIMITS);
        let (identity, iwork) = advance(identity_state, LIMITS);
        let (Step::Complete(zero), Step::Complete(identity)) = (zero, identity) else {
            panic!("appended point was not certified");
        };
        let zero = result(&zero);
        let identity = result(&identity);
        assert_eq!(zwork.construction, 18);
        assert_eq!(iwork.construction, 25);
        assert_eq!(
            zero.session.ticks() - zero_ticks,
            zwork.construction + zwork.evaluation
        );
        assert_eq!(
            identity.session.ticks() - identity_ticks,
            iwork.construction + iwork.evaluation
        );
        assert_eq!(zero.verified.values, [0, 0]);
        assert_eq!(identity.verified.values, [0, 7]);
        assert_eq!(zero.verified.bucket.root, 0);
        assert_eq!(identity.verified.bucket.root, 1);
        let input = [
            zero.verified.bucket,
            Bucket {
                start: zero.verified.values.len(),
                root: identity.verified.bucket.root,
            },
        ];
        let values = [
            zero.verified.values.as_slice(),
            identity.verified.values.as_slice(),
        ]
        .concat();
        let refined =
            synthesis_buckets::group(&zero.provenance, &input, &values, 2, GROUP_LIMITS).unwrap();
        assert_eq!(refined.buckets, [input[1], input[0]]);
        assert!(refined.appended.is_empty());
    }

    #[test]
    fn capacity_or_absence_preserves_the_earlier_certificate() {
        let prior = certify(1);
        let ticks = result(&prior).session.ticks();
        let Err(capacity) = extend(prior, vec![observation(2, 0)], 1) else {
            panic!("expected capacity refusal");
        };
        assert_eq!(result(&capacity.previous).session.ticks(), ticks);
        assert_eq!(result(&capacity.previous).verified.values, [0]);
        let Ok(state) = extend(capacity.previous, capacity.additional, 2) else {
            panic!("increased capacity should allow the point");
        };
        let (step, _) = advance(state, LIMITS);
        let Step::Absent(earlier, 1) = step else {
            panic!("refusal did not report the absolute position");
        };
        assert_eq!(result(&earlier).verified.values, [0]);
        assert_eq!(result(&earlier).verified.bucket.root, 1);
    }
}
