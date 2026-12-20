module
public meta import Lean.Meta.Tactic.Simp.Simproc
public import Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Meta.Tactic.Simp.RegisterCommand

public import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The simp set of the law side's kernel readings. -/

namespace RePPL.Inference.Density.LawAttr

/-- The canonical first-order readings and scalar normal forms used by
`churchSimp` and the residual equation step of `derive`. -/
register_simp_attr church_law

-- `register_simp_attr` registers the attribute at the meta phase, so its
-- registrations are recorded there too.
meta initialize RePPL.Ch.Registry.Provenance.recordAttribute `church_law

end RePPL.Inference.Density.LawAttr
