/// Occupied cells form a prefix. Reusing a vacated cell keeps storage bounded by peak depth.
pub(crate) struct Stack<T> {
    pub slots: Vec<Option<T>>,
    pub used: usize,
}

pub(crate) fn stack_push<T>(stack: &mut Stack<T>, value: T) {
    if stack.used == stack.slots.len() {
        stack.slots.push(Some(value));
    } else {
        stack.slots[stack.used] = Some(value);
    }
    stack.used += 1;
}

pub(crate) fn stack_pop<T>(stack: &mut Stack<T>) -> Option<T> {
    if stack.used == 0 {
        return None;
    }
    stack.used -= 1;
    std::mem::replace(&mut stack.slots[stack.used], None)
}
