module

public import Examples.Studies.RecursiveMemo.UrnCollapse
public import RePPL.Inference.Marginal.Mass
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Exact.Enumerate.Call
meta import RePPL.Inference.Derive.Command

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL RePPL.Ch RePPL.Inference.Marginal.Frame
open RePPL.Inference.Exact.Requests
open Inference.Exact.Enumerate Inference.Exact.Enumerate.Walk

local instance seatingEmission : Emitted ListOps.listCarrier seating := by
  infer_emitted

open scoped RePPL.Inference.Exact.Enumerate.Call

noncomputable local instance residualEmission :
    Emitted ListOps.listCarrier collapsed.exhibit.residual := by
  infer_emitted

request evidence : Mass model := derive using collapsed.mass

end Examples.Studies.RecursiveMemo.UrnCollapse
