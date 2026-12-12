//! Route one requested graph instruction to its producers.

use crate::constructors;
use crate::demand::{into_call, into_hidden_body, Slots};
use crate::plan::{activation_from, pair_from};
use crate::{GroundKey, Instruction};
use rwlog_term::TermId;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Demand {
    pub instruction: usize,
    pub key: GroundKey,
}

pub enum Route {
    Forward,
    Transport(usize, usize),
    Hide(usize),
}

pub struct Subscription {
    pub demand: Demand,
    pub route: Route,
}

pub enum Activation {
    Empty,
    Unit,
    Equation(TermId, TermId),
    Domain(TermId),
    Subscribe(Subscription, Option<Subscription>),
    Join(Demand, Demand),
}

pub enum ActivationError {
    InvalidPlan,
    Capacity,
}

fn read_instruction(nodes: &[Instruction], pc: usize) -> Instruction {
    nodes[pc]
}

fn read_slots(slots: &[Slots], pc: usize) -> Option<Slots> {
    if pc < slots.len() {
        Some(slots[pc])
    } else {
        None
    }
}

pub(crate) fn activation_at(
    nodes: &[Instruction],
    constructor_empty: &[bool],
    mandatory: &[Option<GroundKey>],
    slots: &[Slots],
    pc: usize,
    key: GroundKey,
) -> Result<Activation, ActivationError> {
    let count = nodes.len();
    if pc >= count {
        return Err(ActivationError::InvalidPlan);
    }
    if constructors::refutes(constructor_empty, count, pc) {
        return Ok(Activation::Empty);
    }
    if !activation_from(count, mandatory, pc, key) {
        return Ok(Activation::Empty);
    }
    Ok(match read_instruction(nodes, pc) {
        Instruction::Empty => Activation::Empty,
        Instruction::Unit => Activation::Unit,
        Instruction::Equation(left, right) => Activation::Equation(left, right),
        Instruction::Domain(term) => Activation::Domain(term),
        Instruction::Call {
            target,
            left,
            right,
        } => Activation::Subscribe(
            Subscription {
                demand: Demand {
                    instruction: target,
                    key: into_call(key, left, right),
                },
                route: Route::Transport(left, right),
            },
            None,
        ),
        Instruction::Choice { left, right } => {
            if left >= pc || right >= pc {
                return Err(ActivationError::InvalidPlan);
            }
            Activation::Subscribe(
                Subscription {
                    demand: Demand {
                        instruction: left,
                        key,
                    },
                    route: Route::Forward,
                },
                Some(Subscription {
                    demand: Demand {
                        instruction: right,
                        key,
                    },
                    route: Route::Forward,
                }),
            )
        }
        Instruction::Both { left, right } => {
            if left >= pc || right >= pc {
                return Err(ActivationError::InvalidPlan);
            }
            match pair_from(
                count,
                mandatory,
                key,
                left,
                right,
                read_slots(slots, left),
                read_slots(slots, right),
            ) {
                Some((left_key, right_key)) => Activation::Join(
                    Demand {
                        instruction: left,
                        key: left_key,
                    },
                    Demand {
                        instruction: right,
                        key: right_key,
                    },
                ),
                None => Activation::Empty,
            }
        }
        Instruction::Hide { count, body } => {
            if body >= pc {
                return Err(ActivationError::InvalidPlan);
            }
            let Some(body_key) = into_hidden_body(key, count) else {
                return Err(ActivationError::Capacity);
            };
            Activation::Subscribe(
                Subscription {
                    demand: Demand {
                        instruction: body,
                        key: body_key,
                    },
                    route: Route::Hide(count),
                },
                None,
            )
        }
    })
}

pub trait ActivationSink<Reader, Error> {
    fn unit(&mut self, target: usize, key: GroundKey) -> Result<(), Error>;
    fn equation(&mut self, target: usize, left: TermId, right: TermId) -> Result<(), Error>;
    fn domain(&mut self, target: usize, term: TermId) -> Result<(), Error>;
    fn subscribe(&mut self, target: usize, edge: Subscription) -> Result<Reader, Error>;
    fn join_input(&mut self, target: usize, demand: Demand, left: bool) -> Result<Reader, Error>;
}

pub enum Installed<Reader> {
    Independent,
    Forward(Reader, Option<Reader>),
    Join(Reader, Reader),
}

/// Issue the work of one compiled activation. Registrations preserve the
/// layout of the activation's input routes.
pub fn install<S: ActivationSink<Reader, Error>, Reader, Error>(
    sink: &mut S,
    target: usize,
    key: GroundKey,
    selected: Activation,
) -> Result<Installed<Reader>, Error> {
    match selected {
        Activation::Empty => {}
        Activation::Unit => sink.unit(target, key)?,
        Activation::Equation(left, right) => sink.equation(target, left, right)?,
        Activation::Domain(term) => sink.domain(target, term)?,
        Activation::Subscribe(first, second) => {
            let first = sink.subscribe(target, first)?;
            let second = match second {
                Some(edge) => Some(sink.subscribe(target, edge)?),
                None => None,
            };
            return Ok(Installed::Forward(first, second));
        }
        Activation::Join(left, right) => {
            let left = sink.join_input(target, left, true)?;
            let right = sink.join_input(target, right, false)?;
            return Ok(Installed::Join(left, right));
        }
    }
    Ok(Installed::Independent)
}

pub trait ActivationHost<Reader, Error>: ActivationSink<Reader, Error> {
    fn prepare_activation(&self, target: usize) -> Result<(Demand, Activation), Error>;
    fn record_inputs(&mut self, target: usize, installed: &Installed<Reader>);
    fn retire_activation(&mut self) -> Result<(), Error>;
}

/// Install an activation's inputs and retire its scheduled work.
pub fn service_activation<Host: ActivationHost<Reader, Error>, Reader, Error>(
    host: &mut Host,
    target: usize,
) -> Result<(Option<Reader>, Option<Reader>), Error> {
    let (demand, event) = host.prepare_activation(target)?;
    let installed = install(host, target, demand.key, event)?;
    host.record_inputs(target, &installed);
    host.retire_activation()?;
    Ok(match installed {
        Installed::Independent => (None, None),
        Installed::Forward(first, second) => (Some(first), second),
        Installed::Join(left, right) => (Some(left), Some(right)),
    })
}
