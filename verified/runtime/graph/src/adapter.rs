use rwlog_term::{Node, TermId};

use crate::driver::{compile_program, PlanAdapter};
use crate::lowering::{DefinitionLookup, TermSink};
use crate::{Expr, Instruction};

pub(crate) trait Storage {
    fn local_size(&self) -> usize;
    fn local_entry(&mut self, key: usize, next: usize) -> usize;
    fn new_locals(&mut self);
    fn named_root(&self, relation: &String) -> Option<usize>;
    fn record_first(&mut self, relation: String, root: usize);
    fn intern_node(&mut self, node: Node) -> TermId;
    fn intern_name(&mut self, spelling: String) -> usize;
    fn note_ports(&mut self, root: usize, left: usize, right: usize);
    fn note_boundary(&mut self, node: usize, slot: usize);
}

pub(crate) struct Adapter<S> {
    pub store: S,
}

impl<S: Storage> DefinitionLookup for Adapter<S> {
    fn definition(&self, relation: &String) -> Option<usize> {
        self.store.named_root(relation)
    }
}

impl<S: Storage> TermSink for Adapter<S> {
    fn variable(&mut self, key: usize) -> TermId {
        let next = self.store.local_size();
        let slot = self.store.local_entry(key, next);
        self.store.intern_node(Node::Var(slot))
    }

    fn symbol(&mut self, spelling: String) -> TermId {
        let code = self.store.intern_name(spelling);
        self.store.intern_node(Node::Sym(code))
    }

    fn application(&mut self, left: TermId, right: TermId) -> TermId {
        self.store.intern_node(Node::App(left, right))
    }
}

impl<S: Storage> PlanAdapter for Adapter<S> {
    fn begin_span(&mut self) {
        self.store.new_locals();
    }

    fn local_count(&self) -> usize {
        self.store.local_size()
    }

    fn endpoint(&mut self, slot: usize) -> TermId {
        self.store.intern_node(Node::Var(slot))
    }

    fn insert_definition(&mut self, relation: String, root: usize) {
        self.store.record_first(relation, root);
    }

    fn note_span(&mut self, root: usize, left: usize, right: usize) {
        self.store.note_ports(root, left, right);
    }

    fn note_join(&mut self, node: usize, slot: usize) {
        self.store.note_boundary(node, slot);
    }
}

pub(crate) fn compile_with_storage<S: Storage>(
    context: &mut Adapter<S>,
    definitions: &mut [Option<(String, Expr)>],
    query: Expr,
) -> (Vec<Instruction>, usize) {
    compile_program(context, definitions, query)
}
