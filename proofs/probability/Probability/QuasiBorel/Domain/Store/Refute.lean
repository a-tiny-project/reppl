module

public import Probability.QuasiBorel.Domain.Powerdomain.Probability

/-!
# What a typed-world store cannot be

Two refutations fix the boundary of the ranked store (Pro, types report §2.1).

Let the result space `X` have two points `yes` and `no` and a measurable
indicator with `indicator yes = 1` and `indicator no = 0`. Then no fixed-world
heap admits full-callback pack and eval maps with beta
(`no_full_total_callback_heap`). Given `pack : (H ⇒ P (X × H)) → H` and
`eval : H × H → P (X × H)` with `eval (pack f, h) = f h`, classify the
`X`-marginal of `eval (h, h)` by whether `indicator` integrates to zero there,
returning `yes` if it does and `no` otherwise. The marginal lands in
`P (discrete X)`, which has equality order (`probability_discrete_le_iff`), so
the classifier is continuous. At `h = pack d`, the marginal is a point mass at
its own classification, which contradicts both cases. `X` and `H` live at
independent universes, so the Booleans are an instance at every heap universe.

A continuous map from a pointed predomain into `P (discrete X)` is constant
(`pointed_probability_constant`): the bottom lies below every point, and the
codomain has equality order. A nonconstant heap-dependent probability read
therefore cannot be a total map on a pointed heap; validity contracts are one
way to expose it.

Not claimed: inconsistency of the store's properties without the
full-exponential assumptions. Guarded and relational models remain candidates.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Store

public section

open Probability.Domain
open Probability.Measure (ENNRealMeasurable)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength
open Probability.QuasiBorel.Domain.Powerdomain

universe v w

variable {X : Space.{0, w} realSource}

/-- A chain in `P (discrete X)` is constant. -/
private theorem chain_constant (chain : Nat → (probability (discrete X)).space.Carrier)
    (increasing : (probability (discrete X)).order.Chain chain) :
    chain = fun _ => chain 0 :=
  funext fun stage => ((probability_discrete_le_iff _ _).mp (increasing 0 stage (Nat.zero_le stage))).symm

/-- The functional at a fixed test, as a continuous map. -/
private noncomputable def reading (test : Hom (discrete X) weight) :
    Hom (probability (discrete X)) weight :=
  Hom.comp (evaluate (exponential (discrete X) weight) weight)
    (pair (Hom.comp (embed (discrete X)) (forget (powerdomain (discrete X)) (massOne (discrete X))))
      (Hom.constant _ _ test))

open Classical in
/-- `yes` where the test integrates to zero, and `no` elsewhere. -/
private noncomputable def classifier (yes no : X.Carrier) (test : Hom (discrete X) weight) :
    Hom (probability (discrete X)) (discrete X) :=
  ⟨⟨fun law => if functional law.val test = ENNReal.zero then yes else no,
    fun {random} accepted => Space.ite_random
      ((ENNRealMeasurable.of_measurableMap ((reading test).val.map_random accepted)).singleton
        ENNReal.zero)
      (X.constant yes) (X.constant no)⟩,
   ⟨fun {lower upper} below => by
      rw [(probability_discrete_le_iff lower upper).mp below]
      exact (discrete X).order.refl _,
    fun chain increasing => by
      have constant := chain_constant chain increasing
      rw [CPO.sup_congr _ increasing (fun _ _ _ => (probability (discrete X)).order.refl _) constant,
        CPO.sup_const]
      exact (CPO.sup_congr _ _ (fun _ _ _ => (discrete X).order.refl _)
        (funext fun stage => congrArg _ (congrFun constant stage))).trans (CPO.sup_const _ _) |>.symm⟩⟩

/-- No fixed-world heap packs every total probability callback (Pro §2.1). -/
theorem no_full_total_callback_heap (H : Predomain.{0, v} realSource) (X : Space.{0, w} realSource)
    (yes no : X.Carrier) (indicator : Hom (discrete X) weight)
    (hit : indicator yes = ENNReal.one) (miss : indicator no = ENNReal.zero)
    (pack : Hom (exponential H (probability (product (discrete X) H))) H)
    (eval : Hom (product H H) (probability (product (discrete X) H)))
    (beta : ∀ (f : Hom H (probability (product (discrete X) H))) h, eval (pack f, h) = f h) :
    False := by
  classical
  let classify := classifier yes no indicator
  let marginal := probabilityMap (first (discrete X) H)
  let point : Hom (product (discrete X) H) (probability (product (discrete X) H)) :=
    refine (pure _) fun pair => (massOne_holds _ _).mpr (mass_pure pair)
  let diagonal : Hom H (probability (product (discrete X) H)) :=
    Hom.comp point (pair (Hom.comp classify (Hom.comp marginal
      (Hom.comp eval (pair (Hom.identity H) (Hom.identity H))))) (Hom.identity H))
  let fixed := pack diagonal
  let law := marginal (eval (fixed, fixed))
  have reads : functional law.val indicator = indicator (classify law) := by
    have unfolded : eval (fixed, fixed) = point (classify law, fixed) := beta diagonal fixed
    calc functional law.val indicator
        = functional (eval (fixed, fixed)).val (Hom.comp indicator (first (discrete X) H)) := by
          rw [show law.val = map (first (discrete X) H) (eval (fixed, fixed)).val from
            probabilityMap_apply _ _]
          exact functional_map _ _ _
      _ = indicator (classify law) := by rw [unfolded]; rfl
  by_cases vanishes : functional law.val indicator = ENNReal.zero
  · have classified : classify law = yes := ite_eq_left vanishes
    rw [classified, hit] at reads
    exact ENNReal.one_ne_zero (reads.symm.trans vanishes)
  · have classified : classify law = no := ite_eq_right vanishes
    rw [classified, miss] at reads
    exact vanishes reads

/-- A continuous map from a pointed predomain into `P (discrete X)` is constant (Pro §2.1). -/
theorem pointed_probability_constant (H : Predomain.{0, v} realSource) (bottom : Pointed H.order)
    (X : Space.{0, w} realSource) (f : Hom H (probability (discrete X))) (h : H.space.Carrier) :
    f h = f bottom.bottom :=
  ((probability_discrete_le_iff _ _).mp (f.property.monotone (bottom.below h))).symm

end

end Probability.QuasiBorel.Domain.Store
