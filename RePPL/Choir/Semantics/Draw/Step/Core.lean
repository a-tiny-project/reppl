module

public import RePPL.Ch.Exact.Term.Interval
public import RePPL.Ch.Exact.Table
public import RePPL.Meta.RuntimeOnly
public meta import RePPL.Meta.RuntimeOnly

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Draw.Step.Core

open RePPL.Ch

inductive Step (α : Type) where
  | leaf (value : α)
  | branch (threshold : Exact.Term) (below above : Step α)

namespace Step

def map {α β : Type} (transform : α → β) : Step α → Step β
  | .leaf value => .leaf (transform value)
  | .branch threshold below above => .branch threshold (map transform below) (map transform above)

def bind {α β : Type} : Step α → (α → Step β) → Step β
  | .leaf value, continuation => continuation value
  | .branch threshold below above, continuation =>
      .branch threshold (bind below continuation) (bind above continuation)

def mapM {α β : Type} (transform : α → Option β) : Step α → Option (Step β)
  | .leaf value => (transform value).map .leaf
  | .branch threshold below above =>
      (mapM transform below).bind fun first =>
        (mapM transform above).map fun second => .branch threshold first second

end Step

@[runtime_only] def integrate {α : Type} (lower upper : Exact.Term) :
    Step α → Option (Exact.Table α)
  | .leaf value =>
      match empty : Exact.Term.le? upper lower with
      | some true => some 0
      | some false => some ⟨[(value, Exact.Term.Interval.bandWidth lower upper empty)]⟩
      | none => none
  | .branch threshold below above =>
      do
        if ← Exact.Term.le? upper lower then return 0
        let first ← integrate lower (← Exact.Term.min? upper threshold) below
        let second ← integrate (← Exact.Term.max? lower threshold) upper above
        return first + second

def Step.bindM {α β : Type} (tree : Step α) (continuation : α → Option (Step β)) :
    Option (Step β) :=
  (tree.mapM continuation).map fun nested => nested.bind fun inner => inner

end RePPL.Choir.Semantics.Draw.Step.Core
