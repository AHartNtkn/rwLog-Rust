//! Lower ordered sort declarations through the plan's existing symbol interner.

use crate::{SortCase, SortDef, SortDefault, SourceSortCase, SourceSortDef, SourceSortDefault};

pub(crate) trait SymbolSink {
    fn intern(&mut self, name: &String) -> usize;
}

fn optional<S: SymbolSink>(symbols: &mut S, name: &Option<String>) -> Option<usize> {
    match name {
        None => None,
        Some(name) => Some(symbols.intern(name)),
    }
}

fn children<S: SymbolSink>(symbols: &mut S, names: &[Option<String>]) -> Vec<Option<usize>> {
    let mut ids = Vec::new();
    let mut cursor = 0;
    while cursor < names.len() {
        ids.push(optional(symbols, &names[cursor]));
        cursor += 1;
    }
    ids
}

fn cases<S: SymbolSink>(symbols: &mut S, source: &[SourceSortCase]) -> Vec<SortCase> {
    let mut rows = Vec::new();
    let mut cursor = 0;
    while cursor < source.len() {
        let (name, arguments) = &source[cursor];
        let head = symbols.intern(name);
        rows.push((head, children(symbols, arguments)));
        cursor += 1;
    }
    rows
}

fn exclusions<S: SymbolSink>(symbols: &mut S, keys: &[(String, usize)]) -> Vec<(usize, usize)> {
    let mut ids = Vec::new();
    let mut cursor = 0;
    while cursor < keys.len() {
        let (name, arity) = &keys[cursor];
        ids.push((symbols.intern(name), *arity));
        cursor += 1;
    }
    ids
}

fn default<S: SymbolSink>(
    symbols: &mut S,
    rest: &Option<SourceSortDefault>,
) -> Option<SortDefault> {
    match rest {
        None => None,
        Some((keys, child)) => {
            let keys = exclusions(symbols, keys);
            Some((keys, optional(symbols, child)))
        }
    }
}

fn declaration<S: SymbolSink>(symbols: &mut S, body: &SourceSortDef) -> SortDef {
    let cases = cases(symbols, &body.cases);
    let rest = default(symbols, &body.rest);
    SortDef { cases, rest }
}

pub(crate) fn lower_sorts<S: SymbolSink>(
    symbols: &mut S,
    source: &[(String, SourceSortDef)],
) -> Vec<(usize, SortDef)> {
    let mut rows = Vec::new();
    let mut cursor = 0;
    while cursor < source.len() {
        let (name, body) = &source[cursor];
        let id = symbols.intern(name);
        rows.push((id, declaration(symbols, body)));
        cursor += 1;
    }
    rows
}
