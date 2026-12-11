//! Checked transfer of the plan's ordered declarations into the native checker.

use crate::sort_decision::{Case, Declaration, DefaultCase};

pub type SortCase = (usize, Vec<Option<usize>>);
pub type SortDefault = (Vec<(usize, usize)>, Option<usize>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SortDef {
    pub cases: Vec<SortCase>,
    pub rest: Option<SortDefault>,
}

/// Observe checked names and constructors in the order in which they are read.
pub trait InputObserver {
    fn declaration(&mut self, name: u32, position: usize);
    fn constructor(&mut self, name: u32);
}

#[derive(Debug, PartialEq, Eq)]
pub enum InputError {
    Capacity,
    UnknownSymbol,
}

pub struct Input {
    pub declarations: Vec<Declaration>,
    pub case_count: usize,
    pub exclusion_count: usize,
    pub overflow_arity: usize,
}

fn spend(work: &mut usize, units: usize) -> Result<(), InputError> {
    if units > *work {
        return Err(InputError::Capacity);
    }
    *work -= units;
    Ok(())
}

/// Check the checker word before checking whether the arena issued the ID.
fn code(symbol: usize, symbol_count: usize) -> Result<u32, InputError> {
    if symbol > u32::MAX as usize {
        Err(InputError::Capacity)
    } else if symbol >= symbol_count {
        Err(InputError::UnknownSymbol)
    } else {
        Ok(symbol as u32)
    }
}

fn child(symbol: Option<usize>, symbol_count: usize) -> Result<Option<u32>, InputError> {
    match symbol {
        None => Ok(None),
        Some(symbol) => match code(symbol, symbol_count) {
            Ok(word) => Ok(Some(word)),
            Err(error) => Err(error),
        },
    }
}

fn children(names: &[Option<usize>], symbol_count: usize) -> Result<Vec<Option<u32>>, InputError> {
    let mut words = Vec::new();
    let mut cursor = 0;
    loop {
        if cursor == names.len() {
            break Ok(words);
        }
        match child(names[cursor], symbol_count) {
            Ok(word) => words.push(word),
            Err(error) => break Err(error),
        }
        cursor += 1;
    }
}

fn cases<O: InputObserver>(
    observer: &mut O,
    rows: &[SortCase],
    symbol_count: usize,
    work: &mut usize,
    largest_arity: &mut usize,
) -> Result<Vec<Case>, InputError> {
    let mut checked = Vec::new();
    let mut cursor = 0;
    loop {
        if cursor == rows.len() {
            break Ok(checked);
        }
        let (name, arguments) = &rows[cursor];
        if let Err(error) = spend(work, arguments.len()) {
            break Err(error);
        }
        let constructor = match code(*name, symbol_count) {
            Ok(word) => word,
            Err(error) => break Err(error),
        };
        observer.constructor(constructor);
        *largest_arity = (*largest_arity).max(arguments.len());
        let children = match children(arguments, symbol_count) {
            Ok(words) => words,
            Err(error) => break Err(error),
        };
        checked.push(Case {
            constructor,
            children,
        });
        cursor += 1;
    }
}

fn exclusions<O: InputObserver>(
    observer: &mut O,
    rows: &[(usize, usize)],
    symbol_count: usize,
    largest_arity: &mut usize,
) -> Result<Vec<(u32, usize)>, InputError> {
    let mut checked = Vec::new();
    let mut cursor = 0;
    loop {
        if cursor == rows.len() {
            break Ok(checked);
        }
        let (name, arity) = rows[cursor];
        let constructor = match code(name, symbol_count) {
            Ok(word) => word,
            Err(error) => break Err(error),
        };
        observer.constructor(constructor);
        *largest_arity = (*largest_arity).max(arity);
        checked.push((constructor, arity));
        cursor += 1;
    }
}

fn declaration<O: InputObserver>(
    observer: &mut O,
    name: usize,
    body: &SortDef,
    position: usize,
    symbol_count: usize,
    work: &mut usize,
    largest_arity: &mut usize,
) -> Result<Declaration, InputError> {
    spend(work, 1)?;
    spend(work, body.cases.len())?;
    let name = code(name, symbol_count)?;
    observer.declaration(name, position);
    let cases = cases(observer, &body.cases, symbol_count, work, largest_arity)?;
    let default = match &body.rest {
        None => None,
        Some((keys, sort)) => {
            spend(work, keys.len())?;
            let excluded = exclusions(observer, keys, symbol_count, largest_arity)?;
            let child_sort = child(*sort, symbol_count)?;
            Some(DefaultCase {
                excluded,
                child_sort,
            })
        }
    };
    Ok(Declaration {
        name,
        cases,
        default,
    })
}

fn exclusion_count(row: &Declaration) -> usize {
    match &row.default {
        None => 0,
        Some(default) => default.excluded.len(),
    }
}

fn declarations<O: InputObserver>(
    observer: &mut O,
    source: &[(usize, SortDef)],
    symbol_count: usize,
    work: &mut usize,
    largest_arity: &mut usize,
) -> Result<(Vec<Declaration>, usize, usize), InputError> {
    let mut rows = Vec::new();
    let mut case_count = 0;
    let mut exclusion_count = 0;
    let mut cursor = 0;
    loop {
        if cursor == source.len() {
            break Ok((rows, case_count, exclusion_count));
        }
        let (name, body) = &source[cursor];
        let row = match declaration(
            observer,
            *name,
            body,
            cursor,
            symbol_count,
            work,
            largest_arity,
        ) {
            Ok(row) => row,
            Err(error) => break Err(error),
        };
        exclusion_count += self::exclusion_count(&row);
        case_count += row.cases.len();
        rows.push(row);
        cursor += 1;
    }
}

pub fn encode<O: InputObserver>(
    observer: &mut O,
    source: &[(usize, SortDef)],
    symbol_count: usize,
    work: &mut usize,
) -> Result<Input, InputError> {
    let mut largest_arity = 0;
    let (declarations, case_count, exclusion_count) =
        declarations(observer, source, symbol_count, work, &mut largest_arity)?;
    let Some(overflow_arity) = largest_arity.checked_add(1) else {
        return Err(InputError::Capacity);
    };
    Ok(Input {
        declarations,
        case_count,
        exclusion_count,
        overflow_arity,
    })
}
