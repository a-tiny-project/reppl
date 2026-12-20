module

@[expose] public section

/-! What a registered fact is for. The registry's extension and its attribute
build summaries at compile time in the modules that import it, so the kinds sit
in a module the registry imports as `public meta`. -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Kind

/-- What a registered fact is for. -/
inductive SummaryKind where
  | law
  | rewrite
  | answer
  | bound
  | integrandBound
  | normalizable
  | termination
  | adev
  | interpretation
  | certificate
  | integral
  | realizer
  | ceiling
  | admission
  | inversion
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

end RePPL.Inference.Density.Kind
