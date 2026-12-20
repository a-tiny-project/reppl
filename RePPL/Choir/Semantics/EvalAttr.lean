module
public meta import Lean.Meta.Tactic.Simp.Simproc
meta import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.Tactic.Simp.RegisterCommand


@[expose] public section

namespace RePPL.Choir.Semantics.EvalAttr

/-- The value-evaluation equations used by the Choir proofs. -/
register_simp_attr choir_eval

end RePPL.Choir.Semantics.EvalAttr
