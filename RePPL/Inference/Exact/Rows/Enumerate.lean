module

public import RePPL.Inference.Exact.Rows.Threshold
public import RePPL.Inference.Exact.Enumerate.Threshold

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Rows.Enumerate

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain

variable (ops : Enumerate.ListOps.Carrier) {context : Ctx}

instance (priority := high) (threshold : RatIn .unitInterval) :
    Enumerate.Walk.Emitted ops (Threshold.thresholdSource (context := context) (.literal threshold)) :=
  ⟨.ok ⟨_, Enumerate.Threshold.emits_threshold ops threshold⟩⟩

instance (priority := high) (bound : Var context (.real .unitInterval)) :
    Enumerate.Walk.Emitted ops (Threshold.thresholdSource (.parameter bound)) :=
  ⟨.ok ⟨_, Enumerate.Threshold.emits_value ops (.var bound) rfl⟩⟩

end RePPL.Inference.Exact.Rows.Enumerate
