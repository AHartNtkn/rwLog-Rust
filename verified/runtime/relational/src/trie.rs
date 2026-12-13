//! Prefix identifiers for finite factors, projected rows and separator keys.
//! Roots and children live in one arena. Once allocated, ids never change.

use crate::index::{Index, Radix};

pub struct Branch {
    pub edges: Radix,
    pub labels: Vec<usize>,
}

pub struct Trie {
    pub nodes: Vec<Branch>,
}

impl Trie {
    pub fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    pub fn root(&mut self) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Branch {
            edges: Radix::new(),
            labels: Vec::new(),
        });
        id
    }

    pub fn lookup(&self, prefix: usize, label: usize) -> Option<usize> {
        self.nodes[prefix].edges.get(label)
    }

    pub fn extend(&mut self, prefix: usize, label: usize) -> usize {
        if let Some(child) = self.lookup(prefix, label) {
            return child;
        }
        let child = self.root();
        self.nodes[prefix].edges.insert(label, child);
        self.nodes[prefix].labels.push(label);
        child
    }

    /// Intern a whole ordered suffix relative to a caller-owned root.
    pub fn path(&mut self, mut at: usize, labels: &[usize]) -> usize {
        let mut i = 0;
        while i < labels.len() {
            at = self.extend(at, labels[i]);
            i += 1;
        }
        at
    }
}
