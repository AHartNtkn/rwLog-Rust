module
public import RwlogNativeGraph.Funs
@[expose] public section

/-! Shared Rust graph data has a single extracted representation. The older
    scheduler proof names continue to refer to those native types. -/

namespace rwlog_graph

abbrev plan.Instruction := rwlog_native_graph.plan.Instruction
abbrev rwlog_term.view.Node := rwlog_native_graph.rwlog_term.view.Node
abbrev lowering.Stack := rwlog_native_graph.lowering.Stack

abbrev activation.Demand := rwlog_native_graph.activation.Demand
abbrev demand.GroundKey := rwlog_native_graph.demand.GroundKey
abbrev open_calls.CompletionLayers := rwlog_native_graph.open_calls.CompletionLayers
abbrev open_calls.CompletionProbe := rwlog_native_graph.open_calls.CompletionProbe
abbrev open_calls.LayerStep := rwlog_native_graph.open_calls.LayerStep
abbrev open_calls.Split := rwlog_native_graph.open_calls.Split
abbrev open_calls.Shape := rwlog_native_graph.open_calls.Shape
abbrev open_calls.Cut := rwlog_native_graph.open_calls.Cut
abbrev open_calls.Builder := rwlog_native_graph.open_calls.Builder
abbrev cut_scope.Ports := rwlog_native_graph.cut_scope.Ports
abbrev open_calls.LayerProgress := rwlog_native_graph.open_calls.LayerProgress
abbrev open_calls.build := rwlog_native_graph.open_calls.build
abbrev open_calls.CompletionLayers.step := rwlog_native_graph.open_calls.CompletionLayers.step

abbrev activation.Demand.instruction (demand : activation.Demand) :=
  rwlog_native_graph.activation.Demand.instruction demand
abbrev activation.Demand.mk := rwlog_native_graph.activation.Demand.mk
abbrev open_calls.CompletionProbe.without_calls (probe : open_calls.CompletionProbe) :=
  rwlog_native_graph.open_calls.CompletionProbe.without_calls probe

end rwlog_graph
