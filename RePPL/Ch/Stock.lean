import RePPL.Ch.Stock.Compound
import Trust.Claim

/-! A result type determines its stock measure. The selection covers first-order
data, including finite tensors and lists. Function and suspended-computation
types have no stock, even when their values have a measurable carrier. -/

set_option autoImplicit false

namespace RePPL.Ch.Stock

open Problib.Measure
open Semantics

/-- The selected carrier and its reference, including the s-finiteness witness. -/
structure Reference (ty : Ty) where
  result : FirstOrder ty
  stock : MeasureData result.space

/-- Select solely by the result's data constructors. Arrows and thunks refuse
selection rather than choosing an arbitrary law on their carrier. -/
@[trust_claim] noncomputable def infer : (ty : Ty) → Option (Reference ty)
  | .unit => some ⟨.unit, ⟨Measure.dirac _ (),
      Measure.SFinite.ofFinite (Measure.IsFinite.dirac _ ())⟩⟩
  | .bool => some ⟨.bool, discrete Enumeration.bool⟩
  | .atom => some ⟨.atom, discrete Enumeration.string⟩
  | .nat => some ⟨.nat, discrete Enumeration.nat⟩
  | .real => some ⟨.real, real⟩
  | .nnreal => some ⟨.nnreal, nnreal⟩
  | .positive => some ⟨.positive, positive⟩
  | .unitInterval => some ⟨.unitInterval, unitInterval⟩
  | .index shape => some ⟨.index shape, discrete (Enumeration.shapeIndex shape)⟩
  | .product left right => do
      let first ← infer left
      let second ← infer right
      return ⟨.product first.result second.result, first.stock.product second.stock⟩
  | .sum left right => do
      let first ← infer left
      let second ← infer right
      return ⟨.sum first.result second.result, first.stock.sum second.stock⟩
  | .tensor shape element => do
      let entry ← infer element
      return ⟨.tensor shape entry.result, entry.stock.tensor shape⟩
  | .list element => do
      let entry ← infer element
      return ⟨.list entry.result, entry.stock.list⟩
  | .arrow _ _ | .thunk _ _ => none

/-- The chosen measure is constant at the request's actual parameter source. -/
noncomputable def stockReference {α : Type} {ty : Ty} (source : Space α)
    (result : FirstOrder ty) (supported : (infer ty).isSome = true) :
    Kernel source result.space :=
  Kernel.const source ((infer ty).get supported).stock.measure

@[trust_claim] noncomputable def stockReferenceSFinite {α : Type} {ty : Ty}
    (source : Space α) (result : FirstOrder ty) (supported : (infer ty).isSome = true) :
    Kernel.IsSFinite (stockReference source result supported) :=
  Kernel.IsSFinite.const source ((infer ty).get supported).stock.finite

end RePPL.Ch.Stock
