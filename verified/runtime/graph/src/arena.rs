use std::collections::HashMap;
use std::sync::Arc;

use rwlog_term::{Node, TermId};

use crate::lowering::emit;
use crate::sort_lowering::SymbolSink;

pub type SymbolId = usize;

/// An append-only term arena shared by the plan and all of its rows through
/// stable handles. Application children are allocated before their parents.
#[derive(Debug, Default)]
pub struct Arena {
    nodes: Vec<Node>,
    ids: HashMap<Node, TermId>,
    symbols: Vec<Arc<str>>,
    symbol_ids: HashMap<Arc<str>, SymbolId>,
}

impl Arena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// Intern a syntactic term. An application uses already allocated child handles.
    pub fn intern(&mut self, node: Node) -> TermId {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        if let Node::App(function, argument) = node {
            assert!(
                function < self.nodes.len() && argument < self.nodes.len(),
                "application children must already belong to this arena"
            );
        }
        let id = emit(&mut self.nodes, node);
        self.ids.insert(node, id);
        id
    }

    pub fn intern_symbol(&mut self, name: &str) -> SymbolId {
        if let Some(id) = self.symbol_id(name) {
            return id;
        }
        let name: Arc<str> = name.into();
        let id = emit(&mut self.symbols, Arc::clone(&name));
        self.symbol_ids.insert(name, id);
        id
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.symbols.get(id).map(AsRef::as_ref)
    }

    pub fn contains_symbol(&self, id: SymbolId) -> bool {
        id < self.symbol_count()
    }

    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    pub fn symbol_id(&self, name: &str) -> Option<SymbolId> {
        self.symbol_ids.get(name).copied()
    }
}

impl SymbolSink for Arena {
    fn intern(&mut self, name: &String) -> SymbolId {
        self.intern_symbol(name.as_str())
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
