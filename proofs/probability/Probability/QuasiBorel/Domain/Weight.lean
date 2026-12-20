module

public import Probability.Domain.Open
public import Probability.QuasiBorel.Domain.Space
public import Probability.QuasiBorel.SFinite.Mass

/-!
# The weight predomain

This module formalizes the predomain `W` of extended nonnegative weights. Its
quasi-Borel space is the measurable weight space `SFinite.weightSpace`, so its
random elements are exactly the Borel measurable curves. Its order is
`ENNReal.le`, with countable chain suprema `ENNReal.iSup` and bottom zero.
Measurable curves are closed under pointwise suprema, which is the predomain
law. The unrestricted space on the same order would admit every curve and is
not used.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

universe v

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace)

/-- Extended nonnegative weights ordered by `ENNReal.le`, with suprema `ENNReal.iSup`. -/
@[expose, implicit_reducible] noncomputable def weightOrder : CPO ENNReal where
  le := ENNReal.le
  refl := ENNReal.le_refl
  trans := ENNReal.le_trans
  antisymm := ENNReal.le_antisymm
  sup := fun chain _ => ENNReal.iSup chain
  below_sup := fun chain _ index => ENNReal.le_iSup chain index
  sup_least := fun _ _ _ below => ENNReal.iSup_le below

/-- The weight predomain `W` on the measurable weight space. -/
@[expose, implicit_reducible] noncomputable def weight : Predomain realSource where
  space := weightSpace
  order := weightOrder
  random_sup := fun _ _ accepted =>
    (ENNRealMeasurable.iSup (fun index =>
      ENNRealMeasurable.of_measurableMap (accepted index))).measurableMap

theorem weight_le (left right : ENNReal) :
    weight.order.le left right = ENNReal.le left right := rfl

theorem weight_sup (chain : Nat → ENNReal) (increasing : weight.order.Chain chain) :
    weight.order.sup chain increasing = ENNReal.iSup chain := rfl

theorem weight_bottom (value : ENNReal) : weight.order.le ENNReal.zero value :=
  ENNReal.zero_le value

/-- Zero is the bottom of `W`. -/
@[expose] noncomputable def weightPointed : Pointed weight.order where
  bottom := ENNReal.zero
  below := weight_bottom

/-! ### Indicators

The indicator of a measurable Scott-open predicate is a continuous weight
reading on any predomain. -/

open Classical in
/-- The zero/one weight reading of a measurable Scott-open predicate. -/
noncomputable def weightIndicator
    (D : Predomain.{0, v} realSource) (region : D.space.Carrier → Prop)
    (scottOpen : D.order.ScottOpen region)
    (measurable : D.space.toMeasurable.Measurable region) : Hom D weight :=
  ⟨⟨ennrealIndicator region (fun _ => ENNReal.one),
    fun {random} accepted => by
      show weightSpace.Random (ennrealIndicator (Set.preimage random region)
        (fun _ => ENNReal.one))
      exact (ENNRealMeasurable.indicator (measurable accepted)
        (ENNRealMeasurable.constant _ ENNReal.one)).measurableMap⟩,
   { monotone := by
       intro lower upper below
       change ENNReal.le (if region lower then ENNReal.one else ENNReal.zero)
         (if region upper then ENNReal.one else ENNReal.zero)
       by_cases inside : region lower
       · rw [ite_eq_left inside, ite_eq_left (scottOpen.1 below inside)]
         exact ENNReal.le_refl _
       · rw [ite_eq_right inside]
         exact ENNReal.zero_le _
     preserves := by
       intro chain increasing
       change (if region (D.order.sup chain increasing) then ENNReal.one else ENNReal.zero) =
         ENNReal.iSup (fun index => if region (chain index) then ENNReal.one else ENNReal.zero)
       apply ENNReal.le_antisymm
       · by_cases inside : region (D.order.sup chain increasing)
         · obtain ⟨index, stageInside⟩ := scottOpen.2 chain increasing inside
           rw [ite_eq_left inside]
           have below := ENNReal.le_iSup
             (fun index => if region (chain index) then ENNReal.one else ENNReal.zero) index
           rw [ite_eq_left stageInside] at below
           exact below
         · rw [ite_eq_right inside]
           exact ENNReal.zero_le _
       · apply ENNReal.iSup_le
         intro index
         by_cases inside : region (chain index)
         · rw [ite_eq_left inside, ite_eq_left (scottOpen.1
             (D.order.below_sup chain increasing index) inside)]
           exact ENNReal.le_refl _
         · rw [ite_eq_right inside]
           exact ENNReal.zero_le _ }⟩

open Classical in
theorem weightIndicator_apply
    (D : Predomain.{0, v} realSource) (region : D.space.Carrier → Prop)
    (scottOpen : D.order.ScottOpen region)
    (measurable : D.space.toMeasurable.Measurable region) (point : D.space.Carrier) :
    weightIndicator D region scottOpen measurable point =
      if region point then ENNReal.one else ENNReal.zero := by
  rfl

/-! ### Weight arithmetic

Addition, multiplication and countable sums of weights are continuous maps.
Measurable curves are closed under each operation, and each operation
preserves chain suprema in every argument, by monotone convergence for the
countable sum. -/

/-- Addition of weights. -/
@[expose] noncomputable def weightAdd : Hom (product weight weight) weight :=
  ⟨{ toFun := fun pair => ENNReal.add pair.1 pair.2
     map_random := fun accepted => (ENNRealMeasurable.add
       (ENNRealMeasurable.of_measurableMap accepted.1)
       (ENNRealMeasurable.of_measurableMap accepted.2)).measurableMap },
   CPO.Continuous.of_separate
     (fun right =>
       { monotone := fun below => ENNReal.add_le_add_right below right
         preserves := fun chain _ => by
           show ENNReal.add (ENNReal.iSup chain) right =
             ENNReal.iSup (fun index => ENNReal.add (chain index) right)
           rw [ENNReal.add_comm, ENNReal.add_iSup]
           exact congrArg ENNReal.iSup
             (funext (fun index => ENNReal.add_comm right (chain index))) })
     (fun left =>
       { monotone := fun below => ENNReal.add_le_add_left below left
         preserves := fun chain _ => ENNReal.add_iSup left chain })⟩

theorem weightAdd_apply (left right : ENNReal) :
    weightAdd (left, right) = ENNReal.add left right := rfl

/-- Multiplication of weights, with `0 · ∞ = 0`. -/
@[expose] noncomputable def weightMul : Hom (product weight weight) weight :=
  ⟨{ toFun := fun pair => ENNReal.mul pair.1 pair.2
     map_random := fun accepted => (ENNRealMeasurable.mul
       (ENNRealMeasurable.of_measurableMap accepted.1)
       (ENNRealMeasurable.of_measurableMap accepted.2)).measurableMap },
   CPO.Continuous.of_separate
     (fun right =>
       { monotone := fun below => ENNReal.mul_le_mul_right below right
         preserves := fun chain _ => by
           show ENNReal.mul (ENNReal.iSup chain) right =
             ENNReal.iSup (fun index => ENNReal.mul (chain index) right)
           rw [ENNReal.mul_comm, ENNReal.mul_iSup]
           exact congrArg ENNReal.iSup
             (funext (fun index => ENNReal.mul_comm right (chain index))) })
     (fun left =>
       { monotone := fun below => ENNReal.mul_le_mul_left below left
         preserves := fun chain _ => ENNReal.mul_iSup left chain })⟩

theorem weightMul_apply (left right : ENNReal) :
    weightMul (left, right) = ENNReal.mul left right := rfl

/-- The countable sum of a sequence of weights. -/
@[expose] noncomputable def weightSum : Hom (pi (fun _ : Nat => weight)) weight :=
  ⟨{ toFun := fun values => ENNReal.tsum values
     map_random := fun accepted => (ENNRealMeasurable.tsum
       (fun index => ENNRealMeasurable.of_measurableMap (accepted index))).measurableMap },
   { monotone := fun below => ENNReal.tsum_le_tsum below
     preserves := fun chain increasing => by
       show ENNReal.tsum (fun index => ENNReal.iSup (fun stage => chain stage index)) =
         ENNReal.iSup (fun stage => ENNReal.tsum (chain stage))
       exact ENNReal.tsum_iSup chain
         (fun stage index => increasing stage (stage + 1) (Nat.le_succ stage) index) }⟩

theorem weightSum_apply (values : Nat → ENNReal) :
    weightSum values = ENNReal.tsum values := rfl

end

end Probability.QuasiBorel.Domain.Predomain
