//! Route one requested graph instruction to its producers.

use crate::constructors;
use crate::demand::{into_call, into_hidden_body, Slots};
use crate::plan::{activation_from, pair_from};
use crate::{CompletionProbe, GroundKey, Instruction};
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

pub enum Prepared {
    Install(Activation),
    Probe(CompletionProbe),
}

fn read_probe(probes: &[Option<CompletionProbe>], pc: usize) -> Option<CompletionProbe> {
    if pc < probes.len() {
        probes[pc]
    } else {
        None
    }
}

/// Resolve the effective instruction and select the registration path.
/// A resumed demand runs the selected instruction without opening another probe.
pub(crate) fn prepare(
    nodes: &[Instruction],
    constructor_empty: &[bool],
    mandatory: &[Option<GroundKey>],
    slots: &[Slots],
    probes: &[Option<CompletionProbe>],
    demand: Demand,
    resolved: Option<usize>,
) -> Result<Prepared, ActivationError> {
    let instruction = match resolved {
        Some(instruction) => instruction,
        None => demand.instruction,
    };
    let event = activation_at(
        nodes,
        constructor_empty,
        mandatory,
        slots,
        instruction,
        demand.key,
    )?;
    if resolved.is_none() && matches!(event, Activation::Join(..)) {
        if let Some(probe) = read_probe(probes, demand.instruction) {
            return Ok(Prepared::Probe(probe));
        }
    }
    Ok(Prepared::Install(event))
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
    fn prepare_activation(
        &self,
        target: usize,
        resolved: Option<usize>,
    ) -> Result<(Demand, Prepared), Error>;
    fn install_probe(
        &mut self,
        target: usize,
        key: GroundKey,
        probe: CompletionProbe,
    ) -> Result<Reader, Error>;
    fn record_inputs(&mut self, target: usize, installed: &Installed<Reader>);
    fn retire_activation(&mut self) -> Result<(), Error>;
}

/// Serve either a fresh activation or its selected continuation. A probe
/// leaves the original activation outstanding until the continuation runs.
pub fn service_activation<Host: ActivationHost<Reader, Error>, Reader, Error>(
    host: &mut Host,
    target: usize,
    resolved: Option<usize>,
) -> Result<(Option<Reader>, Option<Reader>), Error> {
    let (demand, prepared) = host.prepare_activation(target, resolved)?;
    let event = match prepared {
        Prepared::Install(event) => event,
        Prepared::Probe(probe) => {
            let reader = host.install_probe(target, demand.key, probe)?;
            return Ok((Some(reader), None));
        }
    };
    let installed = install(host, target, demand.key, event)?;
    host.record_inputs(target, &installed);
    host.retire_activation()?;
    Ok(match installed {
        Installed::Independent => (None, None),
        Installed::Forward(first, second) => (Some(first), second),
        Installed::Join(left, right) => (Some(left), Some(right)),
    })
}
