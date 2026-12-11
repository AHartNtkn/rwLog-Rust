//! Bounded disjunctions of checked binary-word pair clauses.

use crate::{
    store::{Store, TermId},
    word_automata::CapacityError,
    word_pair_source::Report as Clause,
};

/// Each clause retains its own endpoint automata and equality requirement.
pub struct Report {
    clauses: Vec<Clause>,
    clause_capacity: usize,
}

pub enum Build {
    Exact(Report),
    ClauseLimit(Vec<Clause>),
}

pub enum Append {
    Exact(Report),
    ClauseLimit(Report, Clause),
}

/// Take ownership of checked clauses within the supplied clause limit.
pub fn from_reports(clauses: Vec<Clause>, clause_capacity: usize) -> Build {
    if clauses.len() > clause_capacity {
        return Build::ClauseLimit(clauses);
    }
    Build::Exact(Report {
        clauses,
        clause_capacity,
    })
}

impl Report {
    /// Add one disjunct or return both operands when the clause limit is full.
    pub fn append(mut self, clause: Clause) -> Append {
        if self.clauses.len() >= self.clause_capacity {
            return Append::ClauseLimit(self, clause);
        }
        self.clauses.push(clause);
        Append::Exact(self)
    }

    /// Test membership directly against each clause's original equality rule.
    pub fn contains(&self, arena: &mut Store, left: TermId, right: TermId) -> bool {
        let mut index = 0;
        while index < self.clauses.len() {
            if self.clauses[index].contains(arena, left, right) {
                return true;
            }
            index += 1;
        }
        false
    }

    /// Each clause uses the supplied reached-state queue capacity. A later
    /// nonempty clause can decide the union even after an earlier refusal.
    pub fn check_empty(&self, pair_capacity: usize) -> Result<bool, CapacityError> {
        let mut limited = None;
        let mut index = 0;
        while index < self.clauses.len() {
            match self.clauses[index].check(pair_capacity) {
                Ok(check) => {
                    if !check.empty {
                        return Ok(false);
                    }
                }
                Err(error) => limited = Some(error),
            }
            index += 1;
        }
        match limited {
            Some(error) => Err(error),
            None => Ok(true),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        span::Span,
        store::Node,
        word_pair_source::{try_report, Compilation},
        word_plan::WordSymbols,
    };

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 11,
        zero: 12,
        one: 13,
    };

    fn span(arena: &mut Store, left: TermId, right: TermId) -> Expr {
        let c = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: left,
            r: right,
            c,
        })
    }

    fn extend(arena: &mut Store, word: TermId, bit: u32) -> TermId {
        let head = arena.alloc(Node::Sym(bit));
        arena.alloc(Node::App(head, word))
    }

    fn body(arena: &mut Store, accepting: bool, zero: usize, one: usize) -> Expr {
        let seed = if accepting {
            let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
            span(arena, nil, nil)
        } else {
            Expr::Zero
        };
        let variable = arena.root();
        let zero_word = extend(arena, variable, SYMBOLS.zero);
        let one_word = extend(arena, variable, SYMBOLS.one);
        let zero = Expr::Seq(
            Box::new(Expr::Call(zero)),
            Box::new(span(arena, variable, zero_word)),
        );
        let one = Expr::Seq(
            Box::new(Expr::Call(one)),
            Box::new(span(arena, variable, one_word)),
        );
        Expr::Or(
            Box::new(seed),
            Box::new(Expr::Or(Box::new(zero), Box::new(one))),
        )
    }

    fn definitions(arena: &mut Store) -> [Expr; 3] {
        [
            body(arena, true, 0, 0),
            body(arena, true, 1, 2),
            body(arena, false, 2, 1),
        ]
    }

    fn clause(
        arena: &mut Store,
        definitions: &[Expr],
        left: usize,
        right: usize,
        linked: bool,
    ) -> Clause {
        let generator = |state| Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(state)));
        let pair = Expr::Seq(
            Box::new(Expr::Conv(Box::new(generator(left)))),
            Box::new(generator(right)),
        );
        let query = if linked {
            let root = arena.root();
            Expr::And(Box::new(pair), Box::new(span(arena, root, root)))
        } else {
            pair
        };
        match try_report(arena, definitions, &query, &[2, 1, 0], SYMBOLS, 3, 2) {
            Compilation::Exact(clause) => clause,
            _ => panic!("the checked source clause should compile"),
        }
    }

    #[test]
    fn union_keeps_equality_local_to_its_linked_clause() {
        let mut arena = Store::new();
        let definitions = definitions(&mut arena);
        let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let zero = extend(&mut arena, nil, SYMBOLS.zero);
        let one = extend(&mut arena, nil, SYMBOLS.one);
        let linked = clause(&mut arena, &definitions, 1, 1, true);
        let independent = clause(&mut arena, &definitions, 2, 1, false);
        let Build::Exact(initial) = from_reports(vec![linked], 2) else {
            panic!("one linked clause fits")
        };
        let Append::Exact(union) = initial.append(independent) else {
            panic!("the independent clause fits the union")
        };
        assert!(union.contains(&mut arena, nil, nil));
        assert!(union.contains(&mut arena, one, zero));
        assert!(!union.contains(&mut arena, nil, zero));
        assert_eq!(union.check_empty(2), Ok(false));

        let extra = clause(&mut arena, &definitions, 0, 0, false);
        let Append::ClauseLimit(union, extra) = union.append(extra) else {
            panic!("the clause limit returns both operands")
        };
        assert!(!union.contains(&mut arena, nil, zero));
        assert!(extra.contains(&mut arena, nil, zero));
        let Build::ClauseLimit(returned) = from_reports(vec![extra], 0) else {
            panic!("formation preserves excess clauses")
        };
        let Build::Exact(reused) = from_reports(returned, 1) else {
            panic!("the refused clause remains usable")
        };
        assert!(reused.contains(&mut arena, nil, zero));
    }

    #[test]
    fn limited_clause_cannot_hide_a_later_witness_or_prove_empty() {
        let mut arena = Store::new();
        let definitions = definitions(&mut arena);
        let hard = clause(&mut arena, &definitions, 1, 2, true);
        let easy = clause(&mut arena, &definitions, 0, 0, true);
        let Build::Exact(union) = from_reports(vec![hard, easy], 2) else {
            panic!("both clauses fit")
        };
        assert_eq!(union.check_empty(1), Ok(false));

        let first = clause(&mut arena, &definitions, 1, 2, true);
        let second = clause(&mut arena, &definitions, 2, 1, true);
        let Build::Exact(disjoint) = from_reports(vec![first, second], 2) else {
            panic!("both empty clauses fit")
        };
        assert_eq!(disjoint.check_empty(1), Err(CapacityError::PairLimit));
        assert_eq!(disjoint.check_empty(2), Ok(true));
        let Build::Exact(empty) = from_reports(Vec::new(), 0) else {
            panic!("the empty disjunction fits a zero clause limit")
        };
        assert_eq!(empty.check_empty(0), Ok(true));
    }
}
