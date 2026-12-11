//! Bounded validation of the indexed alpha-renaming choice.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Alpha {
    Retained(usize),
    Fresh(usize),
    Invalid,
}

pub(crate) fn alpha(previous: Option<usize>, assigned: usize) -> Alpha {
    match previous {
        Some(slot) if slot < assigned => Alpha::Retained(slot),
        Some(_) => Alpha::Invalid,
        None => Alpha::Fresh(assigned),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_checks_existing_codes_before_reuse() {
        assert_eq!(alpha(Some(1), 2), Alpha::Retained(1));
        assert_eq!(alpha(Some(2), 2), Alpha::Invalid);
        assert_eq!(alpha(None, 2), Alpha::Fresh(2));
    }
}
