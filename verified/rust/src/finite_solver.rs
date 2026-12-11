//! Checked Boolean circuit tables and finite assignment search.

#[derive(Clone, Copy)]
pub enum Gate {
    Const(bool),
    Input(usize),
    Neg(usize),
    Conj(usize, usize),
    Xor(usize, usize),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum CircuitError {
    InvalidOutput,
    InvalidGate(usize),
    WidthLimit,
}

/// A Boolean circuit with a valid output and only backward gate references.
#[derive(Clone, Copy)]
pub struct Circuit<'a> {
    inputs: usize,
    gates: &'a [Gate],
    output: usize,
}

// A binary search tree with 63 levels of decisions has at most u64::MAX nodes.
pub(crate) const MAX_INPUTS: usize = 63;

fn valid_gate(inputs: usize, index: usize, gate: Gate) -> bool {
    match gate {
        Gate::Const(_) => true,
        Gate::Input(input) => input < inputs,
        Gate::Neg(child) => child < index,
        Gate::Conj(left, right) | Gate::Xor(left, right) => left < index && right < index,
    }
}

/// Validate all rows and the selected output. The input arity is a resource
/// bound on the search stack and its exact visit counter.
pub fn validate(inputs: usize, gates: &[Gate], output: usize) -> Result<Circuit<'_>, CircuitError> {
    if output >= gates.len() {
        return Err(CircuitError::InvalidOutput);
    }
    let mut index = 0;
    while index < gates.len() {
        if !valid_gate(inputs, index, gates[index]) {
            break;
        }
        index += 1;
    }
    if index < gates.len() {
        return Err(CircuitError::InvalidGate(index));
    }
    if inputs > MAX_INPUTS {
        return Err(CircuitError::WidthLimit);
    }
    Ok(Circuit {
        inputs,
        gates,
        output,
    })
}

fn partial_and(left: Option<bool>, right: Option<bool>) -> Option<bool> {
    match (left, right) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

fn partial_xor(left: Option<bool>, right: Option<bool>) -> Option<bool> {
    match (left, right) {
        (Some(a), Some(b)) => Some(a != b),
        _ => None,
    }
}

fn partial_neg(value: Option<bool>) -> Option<bool> {
    match value {
        Some(bit) => Some(!bit),
        None => None,
    }
}

fn gate_value(gate: Gate, fixed: &[bool], previous: &[Option<bool>]) -> Option<bool> {
    match gate {
        Gate::Const(bit) => Some(bit),
        Gate::Input(input) => {
            if input < fixed.len() {
                Some(fixed[input])
            } else {
                None
            }
        }
        Gate::Neg(child) => partial_neg(previous[child]),
        Gate::Conj(left, right) => partial_and(previous[left], previous[right]),
        Gate::Xor(left, right) => partial_xor(previous[left], previous[right]),
    }
}

fn propagate(circuit: Circuit<'_>, fixed: &[bool]) -> Option<bool> {
    let mut values = Vec::new();
    while values.len() <= circuit.output {
        let gate = circuit.gates[values.len()];
        let value = gate_value(gate, fixed, &values);
        values.push(value);
    }
    values[circuit.output]
}

fn extend_false(fixed: &[bool]) -> Vec<bool> {
    let mut next = Vec::new();
    while next.len() < fixed.len() {
        next.push(fixed[next.len()]);
    }
    next.push(false);
    next
}

fn fill_false(mut fixed: Vec<bool>, inputs: usize) -> Vec<bool> {
    while fixed.len() < inputs {
        fixed.push(false);
    }
    fixed
}

fn search(circuit: Circuit<'_>, mut fixed: Vec<bool>) -> (Option<Vec<bool>>, u64) {
    match propagate(circuit, &fixed) {
        Some(true) => (Some(fill_false(fixed, circuit.inputs)), 1),
        Some(false) => (None, 1),
        None => {
            if fixed.len() >= circuit.inputs {
                return (None, 1);
            }
            let (witness, left_visits) = search(circuit, extend_false(&fixed));
            match witness {
                Some(bits) => (Some(bits), left_visits + 1),
                None => {
                    fixed.push(true);
                    let (witness, right_visits) = search(circuit, fixed);
                    (witness, left_visits + right_visits + 1)
                }
            }
        }
    }
}

/// Solve a validated circuit, returning a full witness if one exists and
/// counting the partial circuit evaluations performed by branching.
pub fn solve(circuit: Circuit<'_>) -> (Option<Vec<bool>>, u64) {
    search(circuit, Vec::new())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parity_search_keeps_false_first_order_and_shares_gates() {
        let gates = [
            Gate::Input(0),
            Gate::Input(1),
            Gate::Xor(0, 1),
            Gate::Neg(2),
            Gate::Conj(2, 3),
        ];
        assert_eq!(
            solve(validate(2, &gates, 2).unwrap()),
            (Some(vec![false, true]), 4)
        );
        assert_eq!(solve(validate(2, &gates, 4).unwrap()), (None, 7));
    }

    #[test]
    fn absorbing_false_prunes_unassigned_inputs() {
        let gates = [Gate::Input(1), Gate::Const(false), Gate::Conj(0, 1)];
        assert_eq!(solve(validate(2, &gates, 2).unwrap()), (None, 1));
    }

    #[test]
    fn malformed_references_and_width_are_separate_errors() {
        assert_eq!(validate(0, &[], 0).err(), Some(CircuitError::InvalidOutput));
        assert_eq!(
            validate(1, &[Gate::Input(1)], 0).err(),
            Some(CircuitError::InvalidGate(0))
        );
        assert_eq!(
            validate(0, &[Gate::Neg(0)], 0).err(),
            Some(CircuitError::InvalidGate(0))
        );
        let forward = [Gate::Neg(1), Gate::Const(true)];
        assert_eq!(
            validate(0, &forward, 1).err(),
            Some(CircuitError::InvalidGate(0))
        );
        let constant = [Gate::Const(true)];
        assert_eq!(
            validate(64, &constant, 0).err(),
            Some(CircuitError::WidthLimit)
        );
    }

    #[test]
    fn checked_width_includes_zero_and_the_largest_arity() {
        let gates = [Gate::Const(true)];
        assert_eq!(solve(validate(0, &gates, 0).unwrap()), (Some(vec![]), 1));
        assert_eq!(
            solve(validate(63, &gates, 0).unwrap()),
            (Some(vec![false; 63]), 1)
        );
    }
}
