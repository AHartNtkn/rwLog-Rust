//! Bounded completion for a demanded alias chain in an immutable source.

use crate::eval::Expr;

enum Body {
    Zero,
    Alias(usize),
    Other,
}

fn inspect_body(expr: &Expr) -> Body {
    match expr {
        Expr::Zero => Body::Zero,
        Expr::Call(target) => Body::Alias(*target),
        Expr::Or(left, right) => match (&**left, &**right) {
            (Expr::Zero, Expr::Zero) => Body::Zero,
            (Expr::Zero, Expr::Call(target)) | (Expr::Call(target), Expr::Zero) => {
                Body::Alias(*target)
            }
            _ => Body::Other,
        },
        _ => Body::Other,
    }
}

/// An ordered chain from the queried name. A cycle starts at the given
/// position in the chain. The terminal row is zero when no cycle is present.
pub struct Closed {
    pub chain: Vec<usize>,
    pub cycle_start: Option<usize>,
}

pub enum Outcome {
    Empty(Closed),
    Unsupported,
    InvalidName,
    CapacityLimit,
    WorkLimit,
}

pub struct Observation {
    pub outcome: Outcome,
    pub inspected: usize,
}

fn empty(chain: Vec<usize>, cycle_start: Option<usize>) -> Observation {
    let inspected = chain.len();
    Observation {
        outcome: Outcome::Empty(Closed { chain, cycle_start }),
        inspected,
    }
}

/// Definitions are dense and immutable for this attempt. Capacity is
/// charged for the dense index. Fuel charges one inspection per new body.
pub fn try_close(definitions: &[Expr], query: &Expr, capacity: usize, fuel: usize) -> Observation {
    let Expr::Call(mut key) = *query else {
        return Observation {
            outcome: Outcome::Unsupported,
            inspected: 0,
        };
    };
    if definitions.len() > capacity {
        return Observation {
            outcome: Outcome::CapacityLimit,
            inspected: 0,
        };
    }

    let mut seen = Vec::new();
    while seen.len() < definitions.len() {
        seen.push(None);
    }

    let mut chain = Vec::new();
    loop {
        if key >= definitions.len() {
            return Observation {
                outcome: Outcome::InvalidName,
                inspected: chain.len(),
            };
        }
        if let Some(cycle_start) = seen[key] {
            return empty(chain, Some(cycle_start));
        }
        if chain.len() == fuel {
            return Observation {
                outcome: Outcome::WorkLimit,
                inspected: chain.len(),
            };
        }

        seen[key] = Some(chain.len());
        chain.push(key);
        match inspect_body(&definitions[key]) {
            Body::Zero => return empty(chain, None),
            Body::Alias(target) => key = target,
            Body::Other => {
                return Observation {
                    outcome: Outcome::Unsupported,
                    inspected: chain.len(),
                };
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn locates_the_demanded_component_and_keeps_its_entry_path() {
        let definitions = [
            Expr::Call(2),
            Expr::Or(Box::new(Expr::Zero), Box::new(Expr::Call(2))),
            Expr::Call(1),
            Expr::Zero,
        ];
        let report = try_close(&definitions, &Expr::Call(0), 4, 3);
        let Outcome::Empty(closed) = report.outcome else {
            panic!("the demand enters the seedless component");
        };
        assert_eq!(report.inspected, 3);
        assert_eq!(closed.chain, [0, 2, 1]);
        assert_eq!(closed.cycle_start, Some(1));
        assert!(matches!(
            try_close(&definitions, &Expr::Call(0), 3, 3).outcome,
            Outcome::CapacityLimit
        ));
        let short = try_close(&definitions, &Expr::Call(0), 4, 2);
        assert_eq!(short.inspected, 2);
        assert!(matches!(short.outcome, Outcome::WorkLimit));
    }

    #[test]
    fn separates_a_zero_exit_from_an_open_body_and_an_invalid_name() {
        let zero = [Expr::Call(1), Expr::Zero];
        let result = try_close(&zero, &Expr::Call(0), 2, 2);
        let Outcome::Empty(closed) = result.outcome else {
            panic!("the chain reaches zero");
        };
        assert_eq!(closed.cycle_start, None);
        assert_eq!(closed.chain, [0, 1]);

        let other = [Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)))];
        assert!(matches!(
            try_close(&other, &Expr::Call(0), 1, 1).outcome,
            Outcome::Unsupported
        ));
        let initial_missing = try_close(&zero, &Expr::Call(2), 2, 2);
        assert_eq!(initial_missing.inspected, 0);
        assert!(matches!(initial_missing.outcome, Outcome::InvalidName));

        let invalid_edge = [Expr::Call(1)];
        let broken = try_close(&invalid_edge, &Expr::Call(0), 1, 1);
        assert_eq!(broken.inspected, 1);
        assert!(matches!(broken.outcome, Outcome::InvalidName));

        let unsupported_query = try_close(&zero, &Expr::Zero, 2, 2);
        assert_eq!(unsupported_query.inspected, 0);
        assert!(matches!(unsupported_query.outcome, Outcome::Unsupported));
    }
}
