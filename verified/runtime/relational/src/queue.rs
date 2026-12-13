//! An arena FIFO with a free list for consumed slots.

pub trait Fifo<T> {
    fn front(&self) -> Option<T>;
    fn take(&mut self) -> Option<T>;
    fn push(&mut self, value: T);
}

struct Slot<T> {
    next: Option<usize>,
    value: Option<T>,
}

pub struct Queue<T> {
    slots: Vec<Slot<T>>,
    first: Option<usize>,
    last: Option<usize>,
    free: Option<usize>,
}

impl<T: Copy> Queue<T> {
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            first: None,
            last: None,
            free: None,
        }
    }

    pub fn first_value(&self) -> Option<T> {
        let Some(first) = self.first else { return None };
        self.slots[first].value
    }

    pub fn take_first(&mut self) -> Option<T> {
        let Some(first) = self.first else { return None };
        let value = self.slots[first].value;
        self.first = self.slots[first].next;
        if self.first.is_none() {
            self.last = None;
        }
        self.slots[first] = Slot {
            next: self.free,
            value: None,
        };
        self.free = Some(first);
        value
    }

    pub fn push_last(&mut self, value: T) {
        let at = match self.free {
            Some(free) => {
                self.free = self.slots[free].next;
                self.slots[free] = Slot {
                    next: None,
                    value: Some(value),
                };
                free
            }
            None => {
                let at = self.slots.len();
                self.slots.push(Slot {
                    next: None,
                    value: Some(value),
                });
                at
            }
        };
        match self.last {
            Some(last) => self.slots[last].next = Some(at),
            None => self.first = Some(at),
        }
        self.last = Some(at);
    }
}

impl<T: Copy> Fifo<T> for Queue<T> {
    fn front(&self) -> Option<T> {
        self.first_value()
    }

    fn take(&mut self) -> Option<T> {
        self.take_first()
    }

    fn push(&mut self, value: T) {
        self.push_last(value);
    }
}

impl<T: Copy> Default for Queue<T> {
    fn default() -> Self {
        Self::new()
    }
}
