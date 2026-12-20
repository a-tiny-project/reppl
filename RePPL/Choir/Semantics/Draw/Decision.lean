module

public import RePPL.Choir.Semantics.Draw.Affine
public import RePPL.Choir.Semantics.Draw.Step.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Draw

open RePPL.Ch
open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction

inductive Decision (α : Type) where
  | leaf (value : α)
  | branch (cut : Affine.Cut) (yes no : Decision α)

namespace Decision

def map {α β : Type} (transform : α → β) : Decision α → Decision β
  | .leaf value => .leaf (transform value)
  | .branch cut yes no => .branch cut (map transform yes) (map transform no)

def bind {α β : Type} : Decision α → (α → Decision β) → Decision β
  | .leaf value, continuation => continuation value
  | .branch cut yes no, continuation => .branch cut (bind yes continuation) (bind no continuation)

def mapM {α β : Type} (transform : α → Option β) : Decision α → Option (Decision β)
  | .leaf value => (transform value).map .leaf
  | .branch cut yes no =>
      do
        let first ← mapM transform yes
        let second ← mapM transform no
        pure (.branch cut first second)

def bindM {α β : Type} (tree : Decision α) (continuation : α → Option (Decision β)) :
    Option (Decision β) :=
  (tree.mapM continuation).map fun nested => nested.bind id

noncomputable def «at» {α : Type} : Decision α → Carrier → α
  | .leaf value, _ => value
  | .branch cut yes no, sample => if cut.holds sample then yes.at sample else no.at sample

def toStep {α : Type} : Decision α → Step.Core.Step α
  | .leaf value => .leaf value
  | .branch (.below threshold) yes no => .branch threshold yes.toStep no.toStep
  | .branch (.above threshold) yes no => .branch threshold no.toStep yes.toStep
  | .branch (.constant true) yes _ => yes.toStep
  | .branch (.constant false) _ no => no.toStep

@[runtime_only] def integrate {α : Type} (lower upper : Exact.Term) (tree : Decision α) :
    Option (Exact.Table α) :=
  RePPL.Choir.Semantics.Draw.Step.Core.integrate lower upper tree.toStep

end Decision

end RePPL.Choir.Semantics.Draw
