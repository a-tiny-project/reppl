module

public import Probability.QuasiBorel.SFinite.Iteration
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}

@[trust_claim] theorem unroll_le (F : PositiveMap X Y X Y) {first second : Nat}
    (ordered : first ≤ second) : Below (unroll F first) (unroll F second) := by
  induction ordered with
  | refl => exact below_refl _
  | @step second _ induction => exact below_trans induction (unroll_mono F second)

@[trust_claim] theorem unroll_below_least (F : PositiveMap X Y X Y) (fuel : Nat) :
    Below (unroll F fuel) (least F) := by
  intro point set measurable
  rw [least_apply F point @measurable]
  exact ENNReal.le_iSup (fun count => (unroll F count point).val set) fuel

@[expose, reducible] def MassBound (family : FamilyHom X Y) : Prop :=
  ∀ point, ENNReal.le ((family point).val Set.univ) ENNReal.one

@[trust_claim] theorem unroll_mass_le_one (F : PositiveMap X Y X Y)
    (preserves : ∀ family, MassBound family → MassBound (F.operator family))
    (fuel : Nat) : MassBound (unroll F fuel) := by
  induction fuel with
  | zero =>
      intro point
      change ENNReal.le ((zero Y).val Set.univ) ENNReal.one
      rw [zero_val, Measure.zero_apply]
      exact ENNReal.zero_le _
  | succ fuel induction => exact preserves _ induction

@[trust_claim] theorem least_mass_le_one (F : PositiveMap X Y X Y)
    (preserves : ∀ family, MassBound family → MassBound (F.operator family)) :
    MassBound (least F) := by
  intro point
  rw [least_apply F point (by exact Y.toMeasurable.univ)]
  exact ENNReal.iSup_le fun fuel => unroll_mass_le_one F preserves fuel point

@[expose, reducible] def AgreeWithin (depth : Y.Carrier → Nat) (fuel : Nat)
    (first second : FamilyHom X Y) : Prop :=
  ∀ point set, Y.toMeasurable.Measurable set →
    (∀ value, set value → depth value ≤ fuel) →
    (first point).val set = (second point).val set

@[trust_claim] theorem unroll_exact_within (F : PositiveMap X Y X Y)
    (depth : Y.Carrier → Nat) (positive : ∀ value, 0 < depth value)
    (step : ∀ fuel first second, AgreeWithin depth fuel first second →
      AgreeWithin depth (fuel + 1) (F.operator first) (F.operator second))
    (fuel : Nat) : AgreeWithin depth fuel (unroll F fuel) (least F) := by
  induction fuel with
  | zero =>
      intro point set _ bounded
      have empty : set = Set.empty := by
        funext value
        exact propext ⟨fun member => (Nat.not_lt_of_ge (bounded value member)
          (positive value)).elim, False.elim⟩
      rw [empty, Measure.empty_apply, Measure.empty_apply]
  | succ fuel induction =>
      rw [unroll, ← least_unfold F]
      exact step fuel _ _ induction

end

end Probability.QuasiBorel.SFinite
