module

public import RePPL.Distributions.Beta.Unit
public import RePPL.Distributions.Stick.Code
public import RePPL.Ch.Surface.Notation

/-! # Relational models

This file assigns clusters with shared memoized sticks, draws Beta relation rates, and scores
observations under a missing-value mask, over the tuples and observations of `Data.lean`.
`Examples/Papers/IRM2006/Model.lean` supplies the paper model and inputs. -/

@[expose] public section

set_option autoImplicit false

namespace Examples.Domains.Cognition.Relational.Source

open RePPL.Ch
open RePPL.Distributions

ch def labels {sorts items : Nat} (concentration : ℝ>0^[sorts])
    (sortOf : (Fin [sorts])^[items]) ⊢ Prob (ℕ^[items]) := do
  let sticks ← mem (key : Fin [sorts] × ℕ) ↦
    Beta.Code.gammaRatio 1 concentration[key.1]
  let assignment ← mem (entity : Fin [items]) ↦
    promote (Stick.Code.search (fun (index : ℕ) => sticks (sortOf[entity], index)))
  return ⟨(entity : Fin [items]) ↦ assignment entity⟩

ch def blockKey {items arity : Nat} (partition : ℕ^[items])
    (tuple : (Fin [items])^[arity]) ⊢ ℕ^[arity] :=
  ⟨(axis : Fin [arity]) ↦ partition[tuple[axis]]⟩

ch def observe (rate : 𝕀) (observed : 𝔹) ⊢ Measure Unit := do
  score (if observed then (rate : ℝ≥0) else (complement rate : ℝ≥0))
  return ()

ch def generateRelation {items arity count : Nat} (shape : ℝ>0)
    (partition : ℕ^[items]) (tuples : ((Fin [items])^[arity])^[count]) ⊢ Prob (𝔹^[count]) := do
  let rates ← mem (key : ℕ^[arity]) ↦ Beta.Code.beta shape shape
  vmap tuples fun (tuple : (Fin [items])^[arity]) => do
    let draw ← uniform
    return toReal draw < toReal (rates (blockKey partition tuple))

ch def relation {items arity count : Nat} (shape : ℝ>0)
    (partition : ℕ^[items]) (tuples : ((Fin [items])^[arity])^[count])
    (values : 𝔹^[count]) (mask : 𝔹^[count]) ⊢ Measure Unit := do
  let rates ← mem (key : ℕ^[arity]) ↦ Beta.Code.beta shape shape
  let outcomes ← vmap ⟨(row : Fin [count]) ↦ row⟩ fun (row : Fin [count]) => do
    if mask[row] then
      observe (rates (blockKey partition tuples[row])) values[row]
  return ()

end Examples.Domains.Cognition.Relational.Source
