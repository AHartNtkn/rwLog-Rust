//! Independent Boolean factors in coordinate order. Each coordinate occupies
//! one byte. Restrictions and singleton extraction scan the factors directly.

/// The allowed values of one Boolean coordinate.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum BoolDomain {
    Empty,
    OnlyFalse,
    OnlyTrue,
    Both,
}

pub fn contains(domain: BoolDomain, value: bool) -> bool {
    match domain {
        BoolDomain::Empty => false,
        BoolDomain::OnlyFalse => !value,
        BoolDomain::OnlyTrue => value,
        BoolDomain::Both => true,
    }
}

/// Check an ordered tuple against every factor, including the tuple width.
pub fn accepts(factors: &[BoolDomain], values: &[bool]) -> bool {
    if factors.len() != values.len() {
        return false;
    }
    let mut index = 0;
    while index < factors.len() {
        if !contains(factors[index], values[index]) {
            return false;
        }
        index += 1;
    }
    true
}

pub fn unrestricted(count: usize) -> Vec<BoolDomain> {
    let mut factors = Vec::new();
    let mut index = 0;
    while index < count {
        factors.push(BoolDomain::Both);
        index += 1;
    }
    factors
}

pub(crate) fn restrict_factor(domain: BoolDomain, filter: Option<bool>) -> BoolDomain {
    match filter {
        None => domain,
        Some(value) => {
            if !contains(domain, value) {
                BoolDomain::Empty
            } else if value {
                BoolDomain::OnlyTrue
            } else {
                BoolDomain::OnlyFalse
            }
        }
    }
}

/// Apply one optional restriction per coordinate. A mask with a different
/// arity is rejected. A contradiction produces an empty factor in the result.
pub fn restrict(factors: &[BoolDomain], filters: &[Option<bool>]) -> Option<Vec<BoolDomain>> {
    if factors.len() != filters.len() {
        return None;
    }
    let mut narrowed = Vec::new();
    let mut index = 0;
    while index < factors.len() {
        narrowed.push(restrict_factor(factors[index], filters[index]));
        index += 1;
    }
    Some(narrowed)
}

/// An independent product is empty if one of its coordinates is empty.
/// The zero-coordinate product contains the empty tuple.
pub fn is_empty(factors: &[BoolDomain]) -> bool {
    let mut index = 0;
    while index < factors.len() {
        match factors[index] {
            BoolDomain::Empty => return true,
            _ => index += 1,
        }
    }
    false
}

/// Return the unique tuple when each coordinate admits exactly one value.
/// Empty and nonsingleton products have no unique tuple.
pub fn singleton(factors: &[BoolDomain]) -> Option<Vec<bool>> {
    let mut values = Vec::new();
    let mut index = 0;
    while index < factors.len() {
        match factors[index] {
            BoolDomain::Empty | BoolDomain::Both => return None,
            BoolDomain::OnlyFalse => values.push(false),
            BoolDomain::OnlyTrue => values.push(true),
        }
        index += 1;
    }
    Some(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixes_forty_coordinates_without_enumerating_the_product() {
        let product = unrestricted(40);
        assert_eq!(std::mem::size_of::<BoolDomain>(), 1);
        assert_eq!(product.len(), 40);
        assert!(!is_empty(&product));
        assert_eq!(singleton(&product), None);

        let expected: Vec<bool> = (0..40).map(|index| index % 2 == 0).collect();
        let filters: Vec<Option<bool>> = expected.iter().copied().map(Some).collect();
        let narrowed = restrict(&product, &filters).unwrap();
        assert_eq!(narrowed.len(), 40);
        assert_eq!(singleton(&narrowed), Some(expected));
    }

    #[test]
    fn distinguishes_zero_arity_unit_contradiction_and_invalid_arity() {
        let unit = unrestricted(0);
        assert!(!is_empty(&unit));
        assert_eq!(singleton(&unit), Some(vec![]));
        assert!(restrict(&unit, &[Some(true)]).is_none());

        let fixed = restrict(&unrestricted(1), &[Some(false)]).unwrap();
        let contradiction = restrict(&fixed, &[Some(true)]).unwrap();
        assert!(is_empty(&contradiction));
        assert_eq!(singleton(&contradiction), None);

        let partial = restrict(&unrestricted(2), &[Some(true), None]).unwrap();
        assert!(contains(partial[0], true));
        assert!(contains(partial[1], false));
        assert_eq!(singleton(&partial), None);
    }
}
