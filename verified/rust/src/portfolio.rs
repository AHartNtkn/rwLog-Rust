//! Protected dyadic service. Slot numbering starts at zero.

/// Return the selected policy and the number of parity checks.
/// Policy `i` is selected at slot `2^i * (2*k + 1) - 1` for every `k`.
pub fn select(slot: usize) -> (usize, usize) {
    if slot % 2 == 0 {
        (0, 1)
    } else {
        let (policy, checks) = select(slot / 2);
        (policy + 1, checks + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::select;

    #[test]
    fn each_policy_receives_its_reserved_slots() {
        for policy in 0..=10 {
            for visit in 0..20 {
                let deadline = (1 << policy) * (2 * visit + 1);
                assert_eq!(select(deadline - 1), (policy, policy + 1));
            }
        }
    }

    #[test]
    fn the_last_slot_does_not_increment_the_slot_counter() {
        let bits = usize::BITS as usize;
        assert_eq!(select(usize::MAX), (bits, bits + 1));
    }
}
