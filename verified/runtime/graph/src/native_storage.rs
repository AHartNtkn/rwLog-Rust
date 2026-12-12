//! Thin standard-library operations used by the graph compiler's indexes.

use std::borrow::Borrow;
use std::collections::HashMap;
use std::sync::Arc;

use rwlog_term::Node;

use crate::constructors::Constructor;

#[derive(Debug)]
pub(crate) struct Index<K, V>(HashMap<K, V>);

impl<K, V> Index<K, V> {
    pub(crate) fn new() -> Self {
        Self(HashMap::new())
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self(HashMap::with_capacity(capacity))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }
}

macro_rules! index_access {
    ($key:ty, $value:ty) => {
        impl Index<$key, $value> {
            pub(crate) fn get(&self, key: &$key) -> Option<$value> {
                self.0.get(key).copied()
            }

            pub(crate) fn insert(&mut self, key: $key, value: $value) {
                self.0.insert(key, value);
            }
        }
    };
}

index_access!(Node, usize);
index_access!(Constructor, usize);
index_access!(usize, usize);
index_access!(usize, (usize, usize));

impl Index<usize, usize> {
    pub(crate) fn get_or_insert(&mut self, key: usize, value: usize) -> usize {
        *self.0.entry(key).or_insert(value)
    }
}

impl Index<String, usize> {
    pub(crate) fn get(&self, key: &String) -> Option<usize> {
        self.0.get(key).copied()
    }

    pub(crate) fn record_first(&mut self, key: String, value: usize) {
        self.0.entry(key).or_insert(value);
    }
}

impl Index<SharedName, usize> {
    pub(crate) fn insert(&mut self, key: SharedName, value: usize) {
        self.0.insert(key, value);
    }

    pub(crate) fn get_spelling(&self, key: &str) -> Option<usize> {
        self.0.get(key).copied()
    }
}

#[derive(Debug, Eq, Hash, PartialEq)]
pub(crate) struct SharedName(Arc<str>);

impl SharedName {
    pub(crate) fn new(spelling: &str) -> Self {
        Self(Arc::from(spelling))
    }

    pub(crate) fn share(&self) -> Self {
        Self(Arc::clone(&self.0))
    }

    pub(crate) fn spelling(&self) -> &str {
        self.0.as_ref()
    }
}

impl Borrow<str> for SharedName {
    fn borrow(&self) -> &str {
        self.spelling()
    }
}

pub(crate) fn empty_text() -> String {
    String::new()
}

pub(crate) fn text_view(text: &String) -> &str {
    text.as_str()
}

/// Moves a value out of its standard owning allocation.
#[inline(never)]
pub(crate) fn unbox<T>(contents: Box<T>) -> T {
    *contents
}
