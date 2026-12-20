module

public import RePPL.Execution.Observation
public import Probability.Tree

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Accy.Host

open RePPL.Execution.Observation

def sequenceChildren {m : Type → Type} [Monad m] :
    {count : Nat} →
      {Value : Fin count → Type} →
      ((index : Fin count) → m (Value index)) →
      m ((index : Fin count) → Value index)
  | 0, _, _ => pure fun index => index.elim0
  | _ + 1, _, children =>
      do
        let first ← children 0
        let rest ← sequenceChildren fun index => children index.succ
        return Probability.Fin.cons first rest

def mapFields {Sorts : Type} {signature : Probability.Signature Sorts}
    {Field Image : (sort : Sorts) → signature.Ctor sort → Type}
    (update : ∀ sort ctor, Field sort ctor → IO (Outcome (Image sort ctor))) {sort : Sorts}
    (tree : Probability.Tree signature Field sort) :
    IO (Outcome (Probability.Tree signature Image sort)) := do
  let action := Probability.Tree.fold
    (Result := fun sort => ExceptT Status IO (Probability.Tree signature Image sort))
    (fun sort layer => do
      let field ← ExceptT.mk do
        match ← update sort layer.1 layer.2.1 with
        | .held field => return .ok field
        | .lost status => return .error status
      let children ← sequenceChildren layer.2.2
      return .node layer.1 field children) tree
  match ← action.run with
  | .ok result => return .held result
  | .error status => return .lost status

end RePPL.Execution.Accy.Host
