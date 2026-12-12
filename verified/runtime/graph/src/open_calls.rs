//! Finite graph cuts used to refute branches dependent on unresolved calls.

use crate::{activation::Demand, cut_scope::Ports, Instruction};

const EMPTY: usize = crate::lowering::EMPTY;

#[derive(Clone, Copy, Debug)]
pub struct CompletionProbe {
    pub without_calls: usize,
    pub with_call: usize,
}

#[derive(Clone, Copy)]
struct Shape {
    calls: bool,
    choice_with_calls: bool,
    constrains: bool,
}

fn shape(instruction: Instruction, seen: &[Shape]) -> Shape {
    match instruction {
        Instruction::Call { .. } => Shape {
            calls: true,
            choice_with_calls: false,
            constrains: false,
        },
        Instruction::Choice { left, right } => Shape {
            calls: seen[left].calls || seen[right].calls,
            choice_with_calls: seen[left].calls || seen[right].calls,
            constrains: seen[left].constrains && seen[right].constrains,
        },
        Instruction::Both { left, right } => Shape {
            calls: seen[left].calls || seen[right].calls,
            choice_with_calls: seen[left].choice_with_calls || seen[right].choice_with_calls,
            constrains: seen[left].constrains || seen[right].constrains,
        },
        Instruction::Hide { body, .. } => seen[body],
        Instruction::Unit => Shape {
            calls: false,
            choice_with_calls: false,
            constrains: false,
        },
        Instruction::Empty | Instruction::Equation(_, _) | Instruction::Domain(_) => Shape {
            calls: false,
            choice_with_calls: false,
            constrains: true,
        },
    }
}

fn candidate(instruction: Instruction, shapes: &[Shape]) -> bool {
    let Instruction::Both { left, right } = instruction else {
        return false;
    };
    let (left, right) = (shapes[left], shapes[right]);
    (left.choice_with_calls && !right.calls && right.constrains)
        || (right.choice_with_calls && !left.calls && left.constrains)
}

#[derive(Clone, Copy)]
struct Split {
    all: usize,
    without_calls: usize,
    with_call: usize,
}

pub(crate) struct Cut {
    pub instructions: Vec<Instruction>,
    pub join_origins: Vec<(usize, usize)>,
    pub probes: Vec<Option<CompletionProbe>>,
}

struct Builder {
    base: usize,
    cut: Cut,
}

impl Builder {
    fn emit(&mut self, instruction: Instruction) -> usize {
        let index = self.base + self.cut.instructions.len();
        self.cut.instructions.push(instruction);
        index
    }

    fn choice(&mut self, left: usize, right: usize) -> usize {
        if left == EMPTY || left == right {
            right
        } else if right == EMPTY {
            left
        } else {
            self.emit(Instruction::Choice { left, right })
        }
    }

    fn both(&mut self, original: usize, left: usize, right: usize) -> usize {
        if left == EMPTY || right == EMPTY {
            EMPTY
        } else {
            let address = self.emit(Instruction::Both { left, right });
            self.cut.join_origins.push((address, original));
            address
        }
    }

    fn hide(&mut self, count: usize, body: usize) -> usize {
        if body == EMPTY {
            EMPTY
        } else {
            self.emit(Instruction::Hide { count, body })
        }
    }

    fn split(
        &mut self,
        original: usize,
        instruction: Instruction,
        known: &[Split],
        hole: usize,
    ) -> Split {
        match instruction {
            Instruction::Call { .. } => Split {
                all: hole,
                without_calls: EMPTY,
                with_call: hole,
            },
            Instruction::Choice { left, right } => {
                let (l, r) = (known[left], known[right]);
                Split {
                    all: self.choice(l.all, r.all),
                    without_calls: self.choice(l.without_calls, r.without_calls),
                    with_call: self.choice(l.with_call, r.with_call),
                }
            }
            Instruction::Both { left, right } => {
                let (l, r) = (known[left], known[right]);
                let left_uses_call = self.both(original, l.with_call, r.all);
                let right_uses_call = self.both(original, l.all, r.with_call);
                Split {
                    all: self.both(original, l.all, r.all),
                    without_calls: self.both(original, l.without_calls, r.without_calls),
                    with_call: self.choice(left_uses_call, right_uses_call),
                }
            }
            Instruction::Hide { count, body } => {
                let body = known[body];
                Split {
                    all: self.hide(count, body.all),
                    without_calls: self.hide(count, body.without_calls),
                    with_call: self.hide(count, body.with_call),
                }
            }
            _ => Split {
                all: original,
                without_calls: original,
                with_call: EMPTY,
            },
        }
    }
}

/// Calls are holes in this cut. All other operands keep their scope and
/// share the same graph nodes where they contain no calls.
pub(crate) fn build(nodes: &[Instruction]) -> Option<Cut> {
    let mut shapes = Vec::with_capacity(nodes.len());
    let mut wanted = false;
    let mut index = 0;
    while index < nodes.len() {
        let instruction = nodes[index];
        wanted |= candidate(instruction, &shapes);
        shapes.push(shape(instruction, &shapes));
        index += 1;
    }
    if !wanted {
        return None;
    }
    let mut builder = Builder {
        base: nodes.len(),
        cut: Cut {
            instructions: Vec::new(),
            join_origins: Vec::new(),
            probes: Vec::with_capacity(nodes.len()),
        },
    };
    let hole = builder.emit(Instruction::Unit);
    let mut known = Vec::with_capacity(nodes.len());
    index = 0;
    while index < nodes.len() {
        let instruction = nodes[index];
        let split = if shapes[index].calls {
            builder.split(index, instruction, &known, hole)
        } else {
            Split {
                all: index,
                without_calls: index,
                with_call: EMPTY,
            }
        };
        let probe = if candidate(instruction, &shapes) {
            Some(CompletionProbe {
                without_calls: split.without_calls,
                with_call: split.with_call,
            })
        } else {
            None
        };
        builder.cut.probes.push(probe);
        known.push(split);
        index += 1;
    }
    Some(builder.cut)
}

/// The two most recent finite unfold layers of the original graph. The cut
/// instructions share the plan tape and all stable call-free addresses.
#[derive(Default)]
pub struct CompletionLayers {
    previous: Vec<Split>,
    current: Vec<Split>,
    source_has_call: Vec<bool>,
    hole: Option<usize>,
}

impl CompletionLayers {
    /// Read the retained instruction from the most recent complete layer.
    fn retained_instruction(&self, original: usize) -> Option<usize> {
        if original < self.previous.len() {
            Some(self.previous[original].without_calls)
        } else {
            None
        }
    }

    /// A copy uses the retained instruction under the original ground key.
    pub fn accepts_copy(&self, root: Demand, source: Demand) -> bool {
        match self.retained_instruction(root.instruction) {
            Some(retained) => retained == source.instruction && source.key == root.key,
            None => false,
        }
    }
}

pub enum LayerProgress {
    Working,
    Ready(CompletionProbe),
}

pub(crate) struct LayerStep {
    pub progress: LayerProgress,
    pub joins: Vec<(usize, usize)>,
}

fn finish_layer(
    current: &mut Vec<Split>,
    previous: &mut Vec<Split>,
    root: usize,
) -> CompletionProbe {
    let query = current[root];
    std::mem::swap(current, previous);
    *current = Vec::with_capacity(previous.len());
    CompletionProbe {
        without_calls: query.without_calls,
        with_call: query.with_call,
    }
}

fn source_has_call(instruction: Instruction, earlier: &[bool]) -> bool {
    match instruction {
        Instruction::Call { .. } => true,
        Instruction::Choice { left, right } | Instruction::Both { left, right } => {
            earlier[left] || earlier[right]
        }
        Instruction::Hide { body, .. } => earlier[body],
        _ => false,
    }
}

fn lift_variant(nodes: &mut Vec<Instruction>, ports: Ports, body: usize) -> usize {
    if body == EMPTY {
        return EMPTY;
    }
    ports.link(nodes, body)
}

fn lift_split(nodes: &mut Vec<Instruction>, ports: Ports, previous: Split) -> Split {
    let all = lift_variant(nodes, ports, previous.all);
    let without_calls = if previous.without_calls == previous.all {
        all
    } else {
        lift_variant(nodes, ports, previous.without_calls)
    };
    let with_call = if previous.with_call == previous.all {
        all
    } else {
        lift_variant(nodes, ports, previous.with_call)
    };
    Split {
        all,
        without_calls,
        with_call,
    }
}

fn read_ports(source_ports: &[Option<Ports>], index: usize) -> Option<Ports> {
    source_ports[index]
}

fn unfold_target(instruction: Instruction, initial: bool) -> Option<usize> {
    if initial {
        return None;
    }
    match instruction {
        Instruction::Call { target, .. } => Some(target),
        _ => None,
    }
}

fn cut_structural(
    nodes: &mut Vec<Instruction>,
    current: &[Split],
    index: usize,
    instruction: Instruction,
    hole: usize,
) -> (Split, Vec<(usize, usize)>) {
    let mut builder = Builder {
        base: nodes.len(),
        cut: Cut {
            instructions: Vec::new(),
            join_origins: Vec::new(),
            probes: Vec::new(),
        },
    };
    let split = builder.split(index, instruction, current, hole);
    nodes.extend_from_slice(&builder.cut.instructions);
    (split, builder.cut.join_origins)
}

impl CompletionLayers {
    fn cut_instruction(
        &self,
        nodes: &mut Vec<Instruction>,
        source_ports: &[Option<Ports>],
        index: usize,
        instruction: Instruction,
        hole: usize,
    ) -> Option<(Split, Vec<(usize, usize)>)> {
        if !self.source_has_call[index] {
            return Some((
                Split {
                    all: index,
                    without_calls: index,
                    with_call: EMPTY,
                },
                Vec::new(),
            ));
        }
        if let Some(target) = unfold_target(instruction, self.previous.is_empty()) {
            let Some(ports) = read_ports(source_ports, index) else {
                return None;
            };
            return Some((lift_split(nodes, ports, self.previous[target]), Vec::new()));
        }
        Some(cut_structural(
            nodes,
            &self.current,
            index,
            instruction,
            hole,
        ))
    }

    /// Append at most one source instruction's cut and return the new root
    /// pair once its operands are ready. A completed layer remains available
    /// for the next layer, including after a pause during table evaluation.
    pub(crate) fn step(
        &mut self,
        nodes: &mut Vec<Instruction>,
        source_ports: &[Option<Ports>],
        root: usize,
    ) -> Option<LayerStep> {
        let hole = match self.hole {
            Some(hole) => hole,
            None => {
                let hole = crate::lowering::emit(nodes, Instruction::Unit);
                self.hole = Some(hole);
                hole
            }
        };
        let index = self.current.len();
        let instruction = nodes[index];
        if index == self.source_has_call.len() {
            self.source_has_call
                .push(source_has_call(instruction, &self.source_has_call));
        }
        match self.cut_instruction(nodes, source_ports, index, instruction, hole) {
            Some(cut) => Some(self.append_cut(cut, source_ports.len(), root)),
            None => None,
        }
    }

    fn append_cut(
        &mut self,
        (split, joins): (Split, Vec<(usize, usize)>),
        source_count: usize,
        root: usize,
    ) -> LayerStep {
        self.current.push(split);
        let progress = if self.current.len() < source_count {
            LayerProgress::Working
        } else {
            LayerProgress::Ready(finish_layer(&mut self.current, &mut self.previous, root))
        };
        LayerStep { progress, joins }
    }
}
