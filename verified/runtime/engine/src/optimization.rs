//! Native production of candidate families. The extracted gate checks each
//! offer against the exact tape before granting any publication authority.

use rwlog_certificate::machine::Input;
use rwlog_certificate::query::FamilyClaim;
use rwlog_certificate::recurrence::RecurrenceClaim;
use rwlog_certificate::source::{Instruction, APPLICATION, SYMBOL};

pub(crate) fn propose(input: &Input) -> Option<FamilyClaim> {
    let Instruction::Call { definition } = *input.instructions.get(input.root)? else {
        return None;
    };
    let Instruction::Or {
        left: seed,
        right: step,
    } = *input.instructions.get(*input.bodies.get(definition)?)?
    else {
        return None;
    };
    let Instruction::Span { left: seed, .. } = *input.instructions.get(seed)? else {
        return None;
    };
    let Instruction::Seq { right: edge, .. } = *input.instructions.get(step)? else {
        return None;
    };
    let Instruction::Span { right: edge, .. } = *input.instructions.get(edge)? else {
        return None;
    };
    let (SYMBOL, zero, _) = *input.terms.get(seed)? else {
        return None;
    };
    let (APPLICATION, constructor, _) = *input.terms.get(edge)? else {
        return None;
    };
    let (SYMBOL, successor, _) = *input.terms.get(constructor)? else {
        return None;
    };
    Some(FamilyClaim::Recurrence(RecurrenceClaim { zero, successor }))
}
