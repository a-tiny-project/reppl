module

public import RePPL.Ch.Meaning.Simulate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Simulate

open Probability Probability.QuasiBorel

variable {State Material Loop Loop' Value Value' : Space.{0, 0} SFinite.realSource}

def FamilySquare (realize : Hom State (SFinite.object Material)) (world : World State)
    (states : Hom Material Loop → Loop'.Carrier → State.Carrier → Prop)
    (values : Hom Material Value → Value'.Carrier → State.Carrier → Prop)
    (source : SFinite.FamilyHom (Space.product Loop Material) Value)
    (target : SFinite.FamilyHom (Space.product Loop' State) (Space.product Value' State)) : Prop :=
  ∀ initial initial' start, states initial initial' start →
    Square Observation.equal realize world values
      (Hom.comp source (Space.pair initial (Hom.identity Material)))
      (Hom.comp target (Space.pairLeft Loop' State initial')) start

theorem FamilySquare.sum {realize : Hom State (SFinite.object Material)} {world : World State}
    {states : Hom Material Loop → Loop'.Carrier → State.Carrier → Prop}
    {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    (source : Nat → SFinite.FamilyHom (Space.product Loop Material) Value)
    (target : Nat → SFinite.FamilyHom (Space.product Loop' State) (Space.product Value' State))
    (prefixes : ∀ n, FamilySquare realize world states values
      (SFinite.prefixSum source n) (SFinite.prefixSum target n)) :
    FamilySquare realize world states values (SFinite.sum source) (SFinite.sum target) := by
  intro initial initial' start relates Observed continuation continuation' related
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region measurable
  rw [show (sourceRun realize
      (Hom.comp (SFinite.sum source) (Space.pair initial (Hom.identity Material)))
      continuation start).val region = Probability.Real.ENNReal.iSup fun n =>
        (sourceRun realize
          (Hom.comp (SFinite.prefixSum source n) (Space.pair initial (Hom.identity Material)))
          continuation start).val region from
    SFinite.mixture_continuous _ _ _ source measurable]
  rw [show (targetRun
      (Hom.comp (SFinite.sum target) (Space.pairLeft Loop' State initial'))
      continuation' start).val region = Probability.Real.ENNReal.iSup fun n =>
        (targetRun
          (Hom.comp (SFinite.prefixSum target n) (Space.pairLeft Loop' State initial'))
          continuation' start).val region from
    SFinite.extend_continuous target _ _ measurable]
  exact congrArg Probability.Real.ENNReal.iSup (funext fun n =>
    congrArg (fun law : SFinite.Law Observed => law.val region)
      (prefixes n initial initial' start relates continuation continuation' related))

theorem FamilySquare.least {realize : Hom State (SFinite.object Material)} {world : World State}
    {states : Hom Material Loop → Loop'.Carrier → State.Carrier → Prop}
    {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    (source : SFinite.PositiveMap (Space.product Loop Material) Value
      (Space.product Loop Material) Value)
    (target : SFinite.PositiveMap (Space.product Loop' State) (Space.product Value' State)
      (Space.product Loop' State) (Space.product Value' State))
    (step : ∀ n,
      FamilySquare realize world states values (SFinite.unroll source n) (SFinite.unroll target n) →
      FamilySquare realize world states values
        (source.operator (SFinite.unroll source n)) (target.operator (SFinite.unroll target n))) :
    FamilySquare realize world states values (SFinite.least source) (SFinite.least target) := by
  refine SFinite.least_transfer source target (FamilySquare realize world states values) ?_ step ?_
  · intro initial initial' start _ Observed continuation continuation' _
    unfold sourceRun targetRun
    change SFinite.bind (realize start) _ = SFinite.bind (SFinite.zero _) _
    rw [SFinite.zero_bind]
    refine (SFinite.bind_congr (right := Hom.constant _ _ (SFinite.zero Observed)) rfl
      fun material => ?_).trans (SFinite.bind_zero _)
    rw [SFinite.bindContext_apply]
    exact SFinite.zero_bind _
  · exact fun first second prefixes => FamilySquare.sum first second prefixes

end RePPL.Ch.Meaning.Simulate
