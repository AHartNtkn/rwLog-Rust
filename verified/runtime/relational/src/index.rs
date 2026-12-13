//! An arena radix index for machine-word keys.

/// Integer-keyed storage for internal planning and demand identifiers.
pub trait Index {
    fn get(&self, key: usize) -> Option<usize>;
    fn insert(&mut self, key: usize, value: usize) -> Option<usize>;
    fn len(&self) -> usize;
}

struct Node {
    zero: Option<usize>,
    one: Option<usize>,
    value: Option<usize>,
}

impl Node {
    fn vacant() -> Self {
        Self {
            zero: None,
            one: None,
            value: None,
        }
    }
    fn branch(&self, digit: usize) -> Option<usize> {
        if digit == 0 {
            self.zero
        } else {
            self.one
        }
    }

    fn set_branch(&mut self, digit: usize, child: usize) {
        if digit == 0 {
            self.zero = Some(child);
        } else {
            self.one = Some(child);
        }
    }
}

pub struct Radix {
    nodes: Vec<Node>,
    keys: usize,
}

impl Radix {
    pub fn new() -> Self {
        let mut nodes = Vec::new();
        nodes.push(Node::vacant());
        Self { nodes, keys: 0 }
    }

    pub fn get_value(&self, mut key: usize) -> Option<usize> {
        let mut at = 0;
        while key != 0 {
            let Some(child) = self.nodes[at].branch(key % 2) else {
                return None;
            };
            at = child;
            key /= 2;
        }
        self.nodes[at].value
    }

    pub fn insert_value(&mut self, mut key: usize, value: usize) -> Option<usize> {
        let mut at = 0;
        while key != 0 {
            let digit = key % 2;
            let child = match self.nodes[at].branch(digit) {
                Some(child) => child,
                None => {
                    let child = self.nodes.len();
                    self.nodes.push(Node::vacant());
                    self.nodes[at].set_branch(digit, child);
                    child
                }
            };
            at = child;
            key /= 2;
        }
        let previous = self.nodes[at].value;
        self.nodes[at].value = Some(value);
        if previous.is_none() {
            self.keys += 1;
        }
        previous
    }
}

impl Index for Radix {
    fn get(&self, key: usize) -> Option<usize> {
        self.get_value(key)
    }

    fn insert(&mut self, key: usize, value: usize) -> Option<usize> {
        self.insert_value(key, value)
    }

    fn len(&self) -> usize {
        self.keys
    }
}

impl Default for Radix {
    fn default() -> Self {
        Self::new()
    }
}
