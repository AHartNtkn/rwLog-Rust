use rwlog_term::{Node, TermId};

use crate::interning::{intern_name, intern_scoped, NodeIndex, SymbolIndex};
use crate::native_storage::{text_view, Index, SharedName};
use crate::sort_lowering::{lower_sorts, SymbolSink};
use crate::{SortDef, SourceSortDef};

pub type SymbolId = usize;

/// An append-only term arena shared by the plan and all of its rows through
/// stable handles. Application children are allocated before their parents.
#[derive(Debug)]
pub struct Arena {
    nodes: Vec<Node>,
    widths: Vec<Option<usize>>,
    ids: Index<Node, TermId>,
    symbols: Vec<SharedName>,
    symbol_ids: Index<SharedName, SymbolId>,
}

impl NodeIndex for Index<Node, TermId> {
    fn find_node(&self, node: Node) -> Option<usize> {
        self.get(&node)
    }

    fn record_node(&mut self, node: Node, index: usize) {
        self.insert(node, index);
    }
}

impl SymbolIndex<SharedName> for Index<SharedName, SymbolId> {
    fn find_symbol(&self, name: &str) -> Option<usize> {
        self.get_spelling(name)
    }

    fn allocate_symbol(name: &str) -> SharedName {
        SharedName::new(name)
    }

    fn share_symbol(key: &SharedName) -> SharedName {
        key.share()
    }

    fn record_symbol(&mut self, key: SharedName, handle: usize) {
        self.insert(key, handle);
    }
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

impl Arena {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            widths: Vec::new(),
            ids: Index::new(),
            symbols: Vec::new(),
            symbol_ids: Index::new(),
        }
    }

    /// Intern the names in ordered sort declarations without lowering a query.
    pub fn lower_sort_declarations(
        &mut self,
        source: &[(String, SourceSortDef)],
    ) -> Vec<(SymbolId, SortDef)> {
        lower_sorts(self, source)
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// Intern a syntactic term. An application uses already allocated child handles.
    pub fn intern(&mut self, node: Node) -> TermId {
        intern_scoped(&mut self.nodes, &mut self.ids, &mut self.widths, node)
    }

    /// The least dense binding width that can address every slot in this term.
    pub fn scope_width(&self, term: TermId) -> Option<usize> {
        match self.widths.get(term) {
            Some(width) => *width,
            None => None,
        }
    }

    pub fn intern_symbol(&mut self, name: &str) -> SymbolId {
        intern_name(&mut self.symbols, &mut self.symbol_ids, name)
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        match self.symbols.get(id) {
            Some(name) => Some(name.spelling()),
            None => None,
        }
    }

    pub fn contains_symbol(&self, id: SymbolId) -> bool {
        id < self.symbol_count()
    }

    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    pub fn symbol_id(&self, name: &str) -> Option<SymbolId> {
        self.symbol_ids.get_spelling(name)
    }
}

impl SymbolSink for Arena {
    fn intern(&mut self, name: &String) -> SymbolId {
        self.intern_symbol(text_view(name))
    }
}

#[cfg(test)]
mod tests {
    use rwlog_term::{read, Head, View};

    use super::*;

    #[test]
    fn interning_keeps_issued_handles_and_deduplicates_records() {
        let mut arena = Arena::new();
        let symbol = arena.intern_symbol("f");
        let function = arena.intern(Node::Sym(symbol));
        let argument = arena.intern(Node::Var(0));
        let application = Node::App(function, argument);
        let app = arena.intern(application);
        let original_len = arena.nodes().len();
        assert_eq!(arena.intern_symbol("f"), symbol);
        assert_eq!(arena.intern(application), app);
        assert_eq!(arena.nodes().len(), original_len);

        let other = arena.intern_symbol("g");
        assert_eq!(arena.intern(Node::Sym(other)), original_len);
        for index in 1..512 {
            arena.intern(Node::Var(index));
        }
        assert_eq!(arena.intern(application), app);
        assert_eq!(arena.symbol(symbol), Some("f"));
        assert_eq!(arena.symbol(other), Some("g"));
        assert_eq!(
            read(
                arena.nodes(),
                View {
                    term: app,
                    offset: 2
                },
                3
            ),
            Ok(Head::App(
                View {
                    term: function,
                    offset: 2
                },
                View {
                    term: argument,
                    offset: 2
                },
            ))
        );
    }
}
