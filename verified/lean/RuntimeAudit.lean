import RwLogVerified.GraphLowering
import RwLogVerified.RuntimeAgenda
import RwLogVerified.Runtime.Term.Control
import RwLogVerified.Runtime.Term.Model
import RwLogAnswers.Model
import RwLogAnswers.MergeTrace

/-- info: 'RwLogVerified.Runtime.Term.resolve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resolve_spec

/-- info: 'RwLogVerified.Runtime.Term.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resume_spec

/-- info: 'RwLogVerified.Runtime.Term.Model.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.Model.insert

/-- info: 'RwLogAnswers.MergeTrace.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.MergeTrace.exact

/-- info: 'RwLogAnswers.join_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.join_exact

/-- info: 'RwLogVerified.GraphLowering.SpanAt.source_encoded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.SpanAt.source_encoded

/-- info: 'RwLogVerified.GraphLowering.emit_span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.emit_span_spec

/-- info: 'RwLogVerified.RuntimeAgenda.dispatch_ticket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.dispatch_ticket_spec

/-- info: 'RwLogVerified.RuntimeAgenda.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.classify_spec
