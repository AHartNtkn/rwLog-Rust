//! Check the source structure before lowering a public query.

use crate::{
    lowering::{stack_pop, stack_push, Stack},
    Expr, SourceTerm, Span,
};

/// A name index for one source validation. Insert reports a fresh definition.
pub trait DefinitionNames<'source> {
    fn insert(&mut self, name: &'source String) -> bool;
    fn contains(&self, name: &String) -> bool;
}

pub enum StructureError<'source> {
    DuplicateDefinition(&'source String),
    UndefinedCall(&'source String),
    NonFirstOrderSpan,
}

fn first_order(term: &SourceTerm) -> bool {
    let mut pending = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut pending, term);
    while let Some(term) = stack_pop(&mut pending) {
        if let SourceTerm::App(left, right) = term {
            if matches!(&**left, SourceTerm::Var(_)) {
                return false;
            }
            stack_push(&mut pending, &**right);
            stack_push(&mut pending, &**left);
        }
    }
    true
}

fn check_span(span: &Span) -> bool {
    if !first_order(&span.l) || !first_order(&span.r) {
        return false;
    }
    let mut index = 0;
    while index < span.c.len() {
        let constraint = &span.c[index];
        if matches!(constraint, SourceTerm::Var(_)) || !first_order(constraint) {
            return false;
        }
        index += 1;
    }
    true
}

fn check_expr<'source, I: DefinitionNames<'source>>(
    expr: &'source Expr,
    names: &I,
) -> Result<(), StructureError<'source>> {
    let mut pending = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut pending, expr);
    while let Some(expr) = stack_pop(&mut pending) {
        match expr {
            Expr::Zero => {}
            Expr::Call(name) => {
                if !names.contains(name) {
                    return Err(StructureError::UndefinedCall(name));
                }
            }
            Expr::Span(span) => {
                if !check_span(span) {
                    return Err(StructureError::NonFirstOrderSpan);
                }
            }
            Expr::Conv(body) => stack_push(&mut pending, &**body),
            Expr::Or(left, right) | Expr::And(left, right) | Expr::Seq(left, right) => {
                stack_push(&mut pending, &**right);
                stack_push(&mut pending, &**left);
            }
        }
    }
    Ok(())
}

fn check_names<'source, I: DefinitionNames<'source>>(
    defs: &'source [(String, Expr)],
    names: &mut I,
) -> Result<(), StructureError<'source>> {
    let mut index = 0;
    loop {
        if index == defs.len() {
            break Ok(());
        }
        let (name, _) = &defs[index];
        if !names.insert(name) {
            break Err(StructureError::DuplicateDefinition(name));
        }
        index += 1;
    }
}

fn check_bodies<'source, I: DefinitionNames<'source>>(
    defs: &'source [(String, Expr)],
    names: &I,
) -> Result<(), StructureError<'source>> {
    let mut index = 0;
    loop {
        if index == defs.len() {
            break Ok(());
        }
        let (_, body) = &defs[index];
        if let Err(error) = check_expr(body, names) {
            break Err(error);
        }
        index += 1;
    }
}

pub fn check<'source, I: DefinitionNames<'source>>(
    defs: &'source [(String, Expr)],
    query: &'source Expr,
    names: &mut I,
) -> Result<(), StructureError<'source>> {
    check_names(defs, names)?;
    check_expr(query, names)?;
    check_bodies(defs, names)
}
