module

public import RePPL.Choir.Semantics.Symbolic.Value
public import RePPL.Choir.Semantics.Data

@[expose] public section

/-! Recursive data on the symbolic carrier. The layer, roll, unroll and fold
operations are `Semantics.Data`'s at `Symbolic.Value.carrier`; this file reads
them from the symbolic store. -/

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Data

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Semantics.Data

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Entry.tree? (entry : Value.Entry) :
    Option (StoredTree Value.carrier) :=
  TyFold.Lazy.walk (storedTreeAlgebra Value.carrier) entry.ty entry.value

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Entry.tree?_data (children : Children)
    (fields : Fields children) (sort : Nat) (value : Value (.data children fields sort)) :
    Value.Entry.tree? ⟨.data children fields sort, value⟩ = some ⟨children, fields, sort, value⟩ :=
  rfl

def rollAt (store : Value.Store) (layer : Nat) : Ty → Option Value.Entry
  | .data children fields sort =>
      (store.read layer (Ty.layer children fields sort)).map fun value =>
        ⟨.data children fields sort, rollData fields sort value⟩
  | _ => none

def evalData (store : Value.Store) : Dialect.Op → Option (Draw.Decision Value.Entry)
  | .mk .dataRoll [layer] result _ [] => (rollAt store layer result).map Draw.Decision.leaf
  | .mk .dataUnroll [tree] result _ [] =>
      ((store tree).bind Value.Entry.tree?).bind fun tree =>
        if same : Ty.layer tree.children tree.fields tree.sort = result then
          some (.leaf ⟨result, same ▸ unrollData tree.fields tree.sort tree.value⟩)
        else none
  | .mk .dataFold [algebra, tree] result _ [] =>
      ((store tree).bind Value.Entry.tree?).bind fun tree =>
        (store algebra).bind fun operand =>
          (algebraResults tree.children.length operand.ty).bind fun results =>
            if same : results.getD tree.sort .unit = result then
              (operand.read (Ty.algebra tree.fields results)).bind fun tuple =>
                (foldData (algebraStep tree.fields results tuple) tree.value).map fun answers =>
                  answers.map fun answer => ⟨result, same ▸ answer⟩
            else none
  | _ => none

end RePPL.Choir.Semantics.Symbolic.Data
