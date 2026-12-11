import RwLogVerified.GraphLowering
import RwLogVerified.GraphTermLowering
import RwLogVerified.ArenaCanonical
import RwLogVerified.RuntimeAgenda
import RwLogVerified.RuntimeDemand
import RwLogVerified.Runtime.Term.Control
import RwLogVerified.Runtime.Term.Model
import RwLogVerified.Runtime.Term.Unification
import RwLogAnswers.Model
import RwLogAnswers.MergeTrace
import RwLogAnswers.JobJoin

/-- info: 'RwLogVerified.Runtime.Term.resolve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resolve_spec

/-- info: 'RwLogVerified.Runtime.Term.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resume_spec

/-- info: 'RwLogVerified.Runtime.Term.Model.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.Model.insert

/-- info: 'RwLogVerified.Runtime.Term.unify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.unify_correct

/-- info: 'RwLogAnswers.MergeTrace.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.MergeTrace.exact

/-- info: 'RwLogAnswers.join_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.join_exact

/-- info: 'RwLogAnswers.job_readback_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.job_readback_exact

/-- info: 'RwLogAnswers.join_job_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.join_job_exact

/-- info: 'RwLogVerified.GraphLowering.SpanAt.source_encoded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.SpanAt.source_encoded

/-- info: 'RwLogVerified.GraphLowering.emit_span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.emit_span_spec

/-- info: 'RwLogVerified.GraphTermLowering.compile_term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphTermLowering.compile_term_spec

/-- info: 'RwLogVerified.Runtime.Term.CanonicalArena.same_term_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.CanonicalArena.same_term_id

/-- info: 'RwLogVerified.RuntimeAgenda.dispatch_ticket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.dispatch_ticket_spec

/-- info: 'RwLogVerified.RuntimeAgenda.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.classify_spec

/-- info: 'RwLogVerified.RuntimeDemand.narrow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDemand.narrow_spec
