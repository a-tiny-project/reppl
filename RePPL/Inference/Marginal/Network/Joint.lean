module

public import RePPL.Inference.Marginal.Marginalize.Interpret
public meta import RePPL.Inference.Marginal.Marginalize.Interpret

@[expose] public section

set_option autoImplicit false

/-!
# Scalar draws collapsed into one network

`joint_collapse` delegates to `Marginalize.Interpret.Network.jointCollapse`,
unifying joint Gaussian network planning (`Plan`/`Facts`) and derivation (`Interpret`).
-/

namespace RePPL.Inference.Marginal.Network.Joint

open Lean Elab Tactic

/-- `joint_collapse` derives the goal's `Collapsed` program with its scalar
Normal draws held as the nodes of one network. -/
syntax (name := jointCollapse) "joint_collapse" : tactic

@[tactic jointCollapse] meta def evalJointCollapse : Tactic := fun _ =>
  RePPL.Inference.Marginal.Marginalize.Interpret.Network.jointCollapse

end RePPL.Inference.Marginal.Network.Joint
