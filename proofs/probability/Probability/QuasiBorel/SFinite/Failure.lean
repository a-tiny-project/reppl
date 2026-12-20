module

public import Probability.QuasiBorel.SFinite.Monad
public import Probability.QuasiBorel.SFinite.Mass.Monad
public import Probability.Measure.Integral.Lebesgue.Algebra
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

@[expose] public section

universe u v w

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}
  {failure : Space.{0, w} realSource}

noncomputable def rejectFailure (failure : Space.{0, w} realSource) (kernel : Hom X (object Y)) :
    Hom (Space.sum failure X) (object Y) :=
  Space.copair (Hom.constant failure (object Y) (zero Y)) kernel

noncomputable def propagateFailure (kernel : Hom X (object (Space.sum failure Y))) :
    Hom (Space.sum failure X) (object (Space.sum failure Y)) :=
  Space.copair (Hom.comp (unit (Space.sum failure Y)) (Space.inl failure Y)) kernel

noncomputable def keepFailure (failure : Space.{0, w} realSource) (success : Space.{0, u} realSource) :
    Hom (Space.sum failure success) (object failure) :=
  Space.copair (unit failure) (Hom.constant success (object failure) (zero failure))

@[trust_claim] theorem failure_balance (source : Law (Space.sum failure X)) :
    ENNReal.add (mass failure (bind source (keepFailure failure X)))
        (mass X (bind source (rejectFailure failure (unit X)))) = mass (Space.sum failure X) source := by
  rw [mass_bind, mass_bind]
  have firstMeasurable := weight_measurable (Hom.comp (mass failure) (keepFailure failure X))
  have secondMeasurable := weight_measurable (Hom.comp (mass X) (rejectFailure failure (unit X)))
  have addition := lintegral_add source.val firstMeasurable secondMeasurable
  change ENNReal.add
    (lintegral source.val (fun value => mass failure (keepFailure failure X value)))
    (lintegral source.val (fun value => mass X (rejectFailure failure (unit X) value))) = _
  have addition' : lintegral source.val (fun value =>
      ENNReal.add (mass failure (keepFailure failure X value))
        (mass X (rejectFailure failure (unit X) value))) =
      ENNReal.add
        (lintegral source.val (fun value => mass failure (keepFailure failure X value)))
        (lintegral source.val (fun value => mass X (rejectFailure failure (unit X) value))) := addition
  rw [← addition']
  have pointwise : (fun value => ENNReal.add (mass failure (keepFailure failure X value))
      (mass X (rejectFailure failure (unit X) value))) = fun _ => ENNReal.one := by
    funext value
    cases value with
    | inl rejected =>
        change ENNReal.add (mass _ (pure _ rejected)) (mass _ (zero _)) = _
        rw [mass_pure, mass_zero, ENNReal.add_zero]
    | inr value =>
        change ENNReal.add (mass _ (zero _)) (mass _ (pure _ value)) = _
        rw [mass_zero, mass_pure, ENNReal.zero_add]
  rw [pointwise, lintegral_const, ENNReal.one_mul]
  rfl

@[trust_claim] theorem discardFailure_bind (source : Law (Space.sum failure X))
    (kernel : Hom X (object (Space.sum failure Y))) :
    bind (bind source (propagateFailure kernel)) (rejectFailure failure (unit Y)) =
      bind (bind source (rejectFailure failure (unit X)))
        (Hom.comp (extend (rejectFailure failure (unit Y))) kernel) := by
  rw [bind_assoc, bind_assoc]
  apply bind_congr rfl
  intro value
  cases value with
  | inl rejected =>
      change bind (pure (Space.sum failure Y) (.inl rejected)) (rejectFailure failure (unit Y)) =
        bind (zero X) _
      have left := pure_bind (domain := Space.sum failure Y) (.inl rejected) (rejectFailure failure (unit Y))
      have right := zero_bind (Hom.comp (extend (rejectFailure failure (unit Y))) kernel)
      exact left.trans right.symm
  | inr value =>
      change bind (kernel value) (rejectFailure failure (unit Y)) = bind (pure X value) _
      exact (pure_bind value (Hom.comp (extend (rejectFailure failure (unit Y))) kernel)).symm

end

end Probability.QuasiBorel.SFinite
