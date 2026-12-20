module

public import Probability.Measure.Kernel.Pi.Recursive
public import Probability.Measure.Kernel.Precomp

set_option autoImplicit false

namespace Probability.Measure.Kernel
public section
open Probability.Real

universe u v w x y

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β}

/-- A randomizer can read its input through any measurable parameter map. -/
@[expose] noncomputable def Randomizer.precomp {γ : Type y} {parameter : Space γ}
    {body : Kernel source target} (selection : Randomizer body)
    (function : γ → α) (measurable : MeasurableMap parameter source function) :
    Randomizer (body.precomp function measurable) where
  function := fun pair => selection.function (function pair.1, pair.2)
  measurable := MeasurableMap.comp selection.measurable
    (Space.pair_measurable (MeasurableMap.comp measurable (Space.first_measurable _ _))
      (Space.second_measurable _ _))
  law := fun input => selection.law (function input)

/-- Layeredness reads only the body's laws at the selected input. -/
theorem IsLayered.congr_at {γ : Type y} {other : Space γ}
    {order : WellOrder ι} {rank : κ → ι}
    {left : Kernel (RecSource keySpace source target) target}
    {right : Kernel (RecSource keySpace other target) target}
    {leftInput : α} {rightInput : γ}
    {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank left leftInput measure)
    (equal : ∀ key lower, left (key, lower, leftInput) = right (key, lower, rightInput)) :
    IsLayered order rank right rightInput measure := by
  intro bound keys distinct level functions measurable test testMeasurable
  rw [layered bound keys distinct level functions measurable test testMeasurable]
  apply lintegral_congr
  intro table
  apply congrArg (ENNReal.mul (test (lowerTable order rank bound table)))
  exact Pi.massProduct_congr fun key _ => congrArg (fun law => lintegral law (functions key))
    (equal key _)

/-- Equal body laws at two inputs give the same recursive table law. -/
theorem piRec_apply_congr {γ : Type y} {other : Space γ}
    {left : Kernel (RecSource keySpace source target) target}
    {right : Kernel (RecSource keySpace other target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode)
    (leftSelection : Randomizer left) (rightSelection : Randomizer right)
    {leftInput : α} {rightInput : γ}
    (equal : ∀ key lower, left (key, lower, leftInput) = right (key, lower, rightInput)) :
    piRec order rank encode leftSelection leftInput =
      piRec order rank encode rightSelection rightInput :=
  IsLayered.ext
    ((piRec_isLayered order rank encode injective leftSelection leftInput).congr_at equal)
    (piRec_isLayered order rank encode injective rightSelection rightInput)
    (piRec_probability order rank encode leftSelection leftInput)
    (piRec_probability order rank encode rightSelection rightInput)

/-- Forget the masked handle while retaining the key and outer input. -/
theorem forgetLower_measurable :
    MeasurableMap (RecSource keySpace source target) (Space.product keySpace source)
      (fun input => (input.1, input.2.2)) :=
  Space.pair_measurable (Space.first_measurable _ _)
    (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))

/-- A recursive table whose draw ignores its handle is the ordinary product,
at every rank assignment. -/
theorem piRec_forgetLower {body : Kernel (Space.product keySpace source) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (selection : Randomizer body) (input : α) :
    piRec order rank encode (selection.precomp (fun input => (input.1, input.2.2))
      forgetLower_measurable) input = pi encode selection input := by
  rw [piRec_apply, pi_apply]
  have equal : (fun seeds => recTable order rank encode
        (selection.precomp (fun input => (input.1, input.2.2)) forgetLower_measurable)
        (input, seeds)) =
      fun seeds key => selection.function ((key, input), seeds (encode key)) := by
    funext seeds key
    rw [recTable_unfold]
    rfl
  exact Measure.map_congr_function Memo.uniformSequence _ _ equal

/-- A body independent of its lower table has the product law, even when its
rank assignment permits dependencies. -/
theorem IsLayered.isProduct_of_ignoresLower {γ : Type y} {other : Space γ}
    {order : WellOrder ι} {rank : κ → ι}
    {body : Kernel (RecSource keySpace source target) target}
    {plain : Kernel (Space.product keySpace other) target}
    {plainInput : γ} {input : α} {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure) (probability : measure.IsProbability)
    (encode : κ → Nat) (injective : Function.Injective encode)
    (selection : Randomizer plain)
    (ignores : ∀ key lower, body (key, lower, input) = plain (key, plainInput)) :
    Pi.IsProduct measure fun key => plain (key, plainInput) := by
  let extended : Randomizer
      (plain.precomp (fun input : κ × Masked κ β × γ => (input.1, input.2.2))
        (forgetLower_measurable (target := target))) :=
    selection.precomp _ forgetLower_measurable
  have transported : IsLayered order rank
      (plain.precomp (fun input : κ × Masked κ β × γ => (input.1, input.2.2))
        (forgetLower_measurable (target := target))) plainInput measure :=
    layered.congr_at ignores
  have recursive : measure = piRec order rank encode extended plainInput :=
    piRec_unique order rank encode injective extended plainInput probability transported
  have product : piRec order rank encode extended plainInput = pi encode selection plainInput :=
    piRec_forgetLower order rank encode selection plainInput
  rw [recursive.trans product]
  exact pi_isProduct encode injective selection plainInput

end
end Probability.Measure.Kernel
