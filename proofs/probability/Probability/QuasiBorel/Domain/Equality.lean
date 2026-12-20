module

public import Probability.QuasiBorel.Equality
public import Probability.QuasiBorel.Domain.Space

/-!
# Key equality on predomains

Given a semantic `KeyEquality` on a predomain's space, its equality morphism is
continuous exactly when the order is equality (`keyEquality_continuous_iff`).
The measurability of the test is a separate premise: this does not say that
every equality-ordered space has a measurable equality.

Under an order with an increasing chain that never reaches its supremum,
distinctness of pairs is not closed under suprema (`distinct_not_admissible`).
This is a specific obstruction, not a claim about every non-discrete order: on a
finite two-element chain every increasing chain stabilizes, and every predicate
is closed.

Keys used by a store are `discrete K` for a space with `KeyEquality`, so the
equality test is a morphism of predomains (`keyDecide`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

universe u v

open Probability.Domain
open Predomain

variable {Ω : Type u} {source : Source Ω}

/-- An equality morphism is continuous exactly when the order is equality. -/
theorem keyEquality_continuous_iff (K : Predomain.{u, v} source) (key : KeyEquality K.space) :
    (K.order.product K.order).Continuous (boolean source).order (fun pair => key.decide pair) ↔
      ∀ x y, K.order.le x y → x = y := by
  constructor
  · intro continuous x y below
    have step : key.decide (x, x) = key.decide (x, y) :=
      continuous.monotone (x := (x, x)) (y := (x, y)) ⟨K.order.refl x, below⟩
    exact (key.decide_iff x y).mp (step ▸ (key.decide_iff x x).mpr rfl)
  · intro flat
    have pairFlat : ∀ {a b : K.space.Carrier × K.space.Carrier},
        (K.order.product K.order).le a b → a = b :=
      fun below => Prod.ext (flat _ _ below.1) (flat _ _ below.2)
    refine ⟨fun below => pairFlat below ▸ (boolean source).order.refl _,
      fun chain increasing => ?_⟩
    have top : (K.order.product K.order).sup chain increasing = chain 0 :=
      (pairFlat ((K.order.product K.order).below_sup chain increasing 0)).symm
    have rest : (fun n => key.decide (chain n)) = fun _ => key.decide (chain 0) :=
      funext fun n => congrArg (fun pair => key.decide pair)
        (pairFlat (increasing 0 n (Nat.zero_le n))).symm
    show key.decide ((K.order.product K.order).sup chain increasing) = _
    rw [top, CPO.sup_congr _ _ (fun _ _ _ => (boolean source).order.refl _) rest]
    exact (CPO.sup_const (boolean source).order _).symm

/-- Distinctness is not closed under suprema at a chain strictly below its
supremum: `(chain n, sup)` is distinct at every stage, and its supremum is
diagonal. -/
theorem distinct_not_admissible (K : Predomain.{u, v} source) (chain : Nat → K.space.Carrier)
    (increasing : K.order.Chain chain) (below : ∀ n, chain n ≠ K.order.sup chain increasing) :
    ¬ (K.order.product K.order).Admissible (fun pair => pair.1 ≠ pair.2) := by
  intro admissible
  have closed := admissible (fun n => (chain n, K.order.sup chain increasing))
    (fun i j h => ⟨increasing i j h, K.order.refl _⟩) below
  apply closed
  show K.order.sup chain increasing =
    K.order.sup (fun _ => K.order.sup chain increasing) (fun _ _ _ => K.order.refl _)
  exact (CPO.sup_const K.order _).symm

/-- The equality morphism on equality-ordered keys, as a morphism of predomains. -/
noncomputable def keyDecide {K : Space.{u, v} source} (key : KeyEquality K) :
    Hom (product (discrete K) (discrete K)) (boolean source) :=
  ⟨key.decide, (keyEquality_continuous_iff (discrete K) key).mpr (fun _ _ same => same)⟩

theorem keyDecide_apply {K : Space.{u, v} source} (key : KeyEquality K) (x y : K.Carrier) :
    keyDecide key (x, y) = key.decide (x, y) :=
  id rfl

end

end Probability.QuasiBorel.Domain
