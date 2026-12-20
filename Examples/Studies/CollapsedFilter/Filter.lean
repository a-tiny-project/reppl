module
import RePPL.Inference.Derive.ADEV
public import RePPL.Ch.Syntax.Binding.Call

public import Examples.Studies.CollapsedFilter.Conjugate
public import Examples.Studies.CollapsedFilter.Urn
public import Probability.Discrete.List

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! # Fearnhead's filter over runtime coordinates

The model has one fold from the unseated assignment. Its fixed step draws a
label for the runtime coordinate and scores the conjugate predictive evidence
at the new assignment. Observations are values of a tensor at the declared
schema capacity; their values do not build Church syntax.

A tensor update scans the capacity, and selecting the earlier coordinates also
scans it. Recomputing their conjugate state adds at most another capacity scan.
At capacity `n` and `m` active rows the work is `O(mn)` per particle, with `O(n)`
assignment storage; traversing the entire schema remains `O(n²)`.

The laws below compare the uniform fold with the urn weighed by the predictive
product, then use conjugacy to identify the full-schema collapsed allocation.
-/

namespace Examples.Studies.CollapsedFilter.Filter

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Distributions.Normal.Statistic (State update)

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Space.Values RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Meaning.Fold.Rule RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.FirstOrder Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.ADEV RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Exact.Law
open Probability Probability.QuasiBorel
open Probability.Measure (Set)

-- Let rewrite lemmas see the semantic list carrier locally.
attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

/-! ### Scoring the assignment at the head -/

section Score

variable {current : Ctx} {n : Nat}

/-- Score a weight and return the assignment at the head. -/
def scoreBlock (weight : Val (Assignment n :: current) (.real .nonneg)) :
    Code (Assignment n :: current) .sfin (Assignment n) :=
  let returned : Code (Assignment n :: current) .sfin (Assignment n) :=
    ch% assignment ⊢ lift (pure assignment)
  ch% do
    score weight
    returned.weaken .unit

theorem scoreBlock_safe {weight : Val (Assignment n :: current) (.real .nonneg)}
    (weightS : Safe weight Set.univ) : Safe (scoreBlock weight) Set.univ :=
  Safe.bind (Safe.score weightS)
    (Safe.rename _ _
      (MemoBlock.liftRet_safe (value := .var (context := Assignment n :: current) .head)
        (Safe.var _)))

/-- The block is the Dirac law at the assignment, scaled by the weight. -/
theorem scoreBlock_apply {weight : Val (Assignment n :: current) (.real .nonneg)}
    (weightS : Safe weight Set.univ) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment current).Carrier) :
    meaning (scoreBlock weight) (scoreBlock_safe weightS) (assignment, outer) =
      SFinite.scale _
        (Real.ENNReal.finite (meaning weight weightS (assignment, outer)),
          SFinite.pure _ assignment) := by
  have liftS : Safe
      (Phrase.lift (Phrase.ret (Phrase.var (context := Assignment n :: current) .head))) Set.univ :=
    Safe.lift (Safe.ret (Safe.var _))
  have bodyS := Safe.rename _ (Renaming.weaken .unit) liftS
  refine (Urn.meaning_score_bind weight _ (scoreBlock_safe weightS) weightS bodyS
      (assignment, outer)).trans
    ?_
  rw [show meaning ((Phrase.lift (Phrase.ret (Phrase.var .head))).weaken .unit) bodyS
        ((), (assignment, outer)) = meaning _ liftS (assignment, outer)
      from rename_at _ liftS _ _ _ _ (fun _ => rfl),
    lift_ret_at, var_apply]
  rfl

end Score

/-! ### The predictive weight -/

section Predictive

open Probability.Real

variable {context : Ctx} {n : Nat}
  (priorVariance likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all)))

/-- Read the key at the runtime coordinate and compute its predictive
evidence by one pure fold over the earlier schema coordinates. -/
def predictive (item : Val (Assignment n :: context) (.index [n])) :
    Val (Assignment n :: context) (.real .nonneg) :=
  let previous : Val (.nat :: Assignment n :: context) State := Conjugate.stateAfter
    likelihoodVariance observations (ch% assignment, key ⊢
      (earlierItems (n := n) (m := n)) (itemCoordinates n) item)
    (Conjugate.priorState (n := n) priorVariance)
  ch% assignment ⊢
    let key := assignment[item]
    ((fun (coordinate : Fin [n]) => fun (state : (ℝ × ℝ>0) × ℝ≥0) => Conjugate.step likelihoodVariance observations)
      item (previous.1, 1)).2

variable {priorVariance likelihoodVariance observations} (priorS : Safe priorVariance Set.univ)
  (likelihoodS : Safe likelihoodVariance Set.univ) (observationsS : Safe observations Set.univ)

include priorS likelihoodS observationsS in
theorem predictive_safe {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) :
    Safe (predictive priorVariance likelihoodVariance observations item) Set.univ :=
  Safe.app
    (Safe.lam (Safe.projectSecond (Safe.app
      (Safe.app (Safe.lam (Safe.lam (Conjugate.step_safe likelihoodS observationsS)))
        (Safe.rename _ _ itemS))
      (Safe.pair
        (Safe.projectFirst (Conjugate.stateAfter_safe likelihoodS observationsS
          (earlierItems_safe (item := item.weaken .nat)
            (Safe.rename _ (Renaming.weaken .nat) itemS))
          (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)))
        (Safe.literal (.real .nonneg) _)))))
    (Safe.tensorIndex (Safe.var _) itemS)

include priorS in
/-- The prior state is its literal mean and precision weight beside the prior
variance read beneath the key. -/
private theorem priorState_apply (point : (environment (.nat :: Assignment n :: context)).Carrier) :
    meaning (Conjugate.priorState (n := n) priorVariance)
        (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS) point =
      ((literalPoint (place := .top) (.real .all) ⟨0, rfl⟩,
          meaning (priorVariance.rename Conjugate.beneathValue) (Safe.rename _ _ priorS) point),
        literalPoint (place := .top) (.real .nonneg) ⟨1, rfl⟩) := by
  refine (pair_apply _ _ _ (Safe.pair (Safe.literal (.real .all) _) (Safe.rename _ _ priorS))
      (Safe.literal (.real .nonneg) _) point).trans
    ?_
  rw [pair_apply _ _ _ (Safe.literal (.real .all) _) (Safe.rename _ _ priorS), literal_apply,
    literal_apply]

include priorS in
/-- The prior state reads the outer context alone. -/
theorem priorState_at (key other : Nat) (assignment moved : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    meaning (Conjugate.priorState (n := n) priorVariance)
        (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
        (key, (assignment, outer)) =
      meaning (Conjugate.priorState (n := n) priorVariance)
        (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
        (other, (moved, outer)) := by
  have read := rename_at priorVariance priorS (Conjugate.beneathValue (n := n) (head := .nat))
    (Safe.rename _ _ priorS)
  rw [priorState_apply priorS, priorState_apply priorS]
  exact Prod.ext (Prod.ext rfl ((read _ outer fun _ => rfl).trans (read _ outer fun _ => rfl).symm))
    rfl

/-- Interpret the predictive call while its update and state expressions
are abstract. Renaming the runtime coordinate is the only environment law. -/
private theorem predictiveCall_apply {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ)
    (update : Val (State :: .index [n] :: .nat :: Assignment n :: context) State)
    (updateS : Safe update Set.univ) (state : Val (.nat :: Assignment n :: context) State)
    (stateS : Safe state Set.univ)
    (wholeS : Safe
      (.app (.lam (.projectSecond (.app (.app (.lam (.lam update)) (item.weaken .nat)) state)))
        (.tensorIndex (.var .head) item))
      Set.univ)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    meaning
        (.app (.lam (.projectSecond (.app (.app (.lam (.lam update)) (item.weaken .nat)) state)))
          (.tensorIndex (.var .head) item))
        wholeS (assignment, outer) =
      (meaning update updateS
        (meaning state stateS
            (assignment (meaning item itemS (assignment, outer)), assignment, outer),
          meaning item itemS (assignment, outer),
          assignment (meaning item itemS (assignment, outer)), assignment, outer)).2 := by
  let coordinate := meaning item itemS (assignment, outer)
  let key := assignment coordinate
  have itemAt : meaning (item.weaken .nat) (Safe.rename _ (Renaming.weaken .nat) itemS)
        (key, assignment, outer) = coordinate :=
    rename_at item itemS (Renaming.weaken .nat) (Safe.rename _ (Renaming.weaken .nat) itemS)
      (key, assignment, outer) (assignment, outer) (fun _ => rfl)
  have lam1S : Safe (Phrase.lam update) Set.univ := Safe.lam updateS
  have lam2S : Safe (Phrase.lam (Phrase.lam update)) Set.univ := Safe.lam lam1S
  have fnS : Safe (Phrase.app (Phrase.lam (Phrase.lam update)) (item.weaken .nat)) Set.univ :=
    Safe.app lam2S (Safe.rename _ _ itemS)
  have innerS : Safe
      (Phrase.app (Phrase.app (Phrase.lam (Phrase.lam update)) (item.weaken .nat)) state)
      Set.univ := Safe.app fnS stateS
  have bodyS := Safe.projectSecond innerS
  have outerS : Safe
      (Phrase.lam (Phrase.projectSecond
        (Phrase.app (Phrase.app (Phrase.lam (Phrase.lam update)) (item.weaken .nat)) state)))
      Set.univ := Safe.lam bodyS
  refine (app_apply _ _ wholeS outerS (Safe.tensorIndex (Safe.var _) itemS)
      (assignment, outer)).trans
    ?_
  refine (lam_apply _ outerS bodyS _ _).trans ?_
  refine (projectSecond_apply _ bodyS innerS _).trans ?_
  rw [tensorIndex_apply _ _ _ (Safe.var _) itemS, var_apply]
  refine congrArg Prod.snd ?_
  refine (app_apply _ _ innerS fnS stateS _).trans ?_
  rw [app_apply _ _ fnS lam2S (Safe.rename _ _ itemS), lam_apply _ lam2S lam1S]
  refine (lam_apply _ lam1S updateS _ _).trans ?_
  change meaning update updateS (meaning state stateS (key, assignment, outer),
    meaning (item.weaken .nat) (Safe.rename _ _ itemS) (key, assignment, outer), key,
      assignment, outer) = _
  rw [itemAt]

attribute [local irreducible] Conjugate.stateAfter itemCoordinates earlierItems

/-- The fixed predictive program reads as Fearnhead's weight at its runtime
coordinate. The theorem covers every assignment and coordinate at once. -/
theorem predictive_apply {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ)
    (safe : Safe (predictive priorVariance likelihoodVariance observations item) Set.univ)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    ENNReal.finite (meaning (predictive priorVariance likelihoodVariance observations item) safe
        (assignment, outer)) =
      Conjugate.stepWeight (meaning likelihoodVariance likelihoodS outer)
        (fun coordinate => (meaning observations observationsS outer (coordinate, ())).val)
        (fun coordinate => assignment (coordinate, ()))
        (meaning (Conjugate.priorState (n := n) priorVariance)
          (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
          ((0 : Nat), (assignment, outer)))
        (meaning item itemS (assignment, outer)).1 := by
  let coordinate := meaning item itemS (assignment, outer)
  let key := assignment coordinate
  have itemAt : meaning (item.weaken .nat) (Safe.rename _ _ itemS) (key, assignment, outer) =
      coordinate :=
    rename_at item itemS (Renaming.weaken .nat) (Safe.rename _ _ itemS) (key, assignment, outer)
      (assignment, outer) (fun _ => rfl)
  let selected := Phrase.app
    (Phrase.app ((earlierItems (n := n)).subst RePPL.Ch.Syntax.Binding.Substitution.empty) (itemCoordinates n))
    (item.weaken .nat)
  have selectedS : Safe selected Set.univ :=
    earlierItems_safe (item := item.weaken .nat) (Safe.rename _ (Renaming.weaken .nat) itemS)
  have selectedAt : (List.decode (meaning selected selectedS (key, assignment, outer))).map
        Prod.fst = (List.finRange n).take coordinate.1.val := by
    have selectedAt := congrArg
      (fun values => (List.decode (element := .index [n]) values).map Prod.fst)
      (earlierItems_call_apply (n := n) (item := item.weaken .nat)
        (Safe.rename _ (Renaming.weaken .nat) itemS) (key, assignment, outer))
    simp only [List.decode_encode] at selectedAt
    rw [itemAt, List.map_map] at selectedAt
    exact selectedAt.trans (List.map_id' _)
  have stateS := Conjugate.stateAfter_safe (likelihoodVariance := likelihoodVariance)
    (observations := observations) (items := selected)
    (start := Conjugate.priorState (n := n) priorVariance) likelihoodS observationsS selectedS
    (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
  let unit := meaning (Phrase.rat (context := .nat :: Assignment n :: context) .nonneg ⟨1, rfl⟩)
    (Safe.literal (.real .nonneg) _) (key, assignment, outer)
  refine (congrArg ENNReal.finite
      (predictiveCall_apply itemS (Conjugate.step likelihoodVariance observations)
        (Conjugate.step_safe likelihoodS observationsS)
        (.pair
          (.projectFirst (Conjugate.stateAfter likelihoodVariance observations selected
            (Conjugate.priorState (n := n) priorVariance)))
          ((.rat .nonneg ⟨1, rfl⟩)))
        (Safe.pair (Safe.projectFirst stateS) (Safe.literal (.real .nonneg) _)) safe assignment
        outer)).trans
    ?_
  rw [pair_apply _ _ _ (Safe.projectFirst stateS) (Safe.literal (.real .nonneg) _),
    projectFirst_apply _ _ stateS, Conjugate.step_apply likelihoodS observationsS,
    Conjugate.updateAt, ite_eq_left rfl]
  change ENNReal.finite ((update (meaning likelihoodVariance likelihoodS outer)
    ((meaning (Conjugate.stateAfter likelihoodVariance observations selected (Conjugate.priorState (n := n) priorVariance))
      stateS (key, assignment, outer)).1, unit)
    (meaning observations observationsS outer coordinate).val).2) = _
  rw [Conjugate.stateAfter_apply likelihoodS observationsS selectedS
      (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS) stateS key
      assignment outer,
    selectedAt, priorState_at priorS key 0 assignment assignment outer]
  change ENNReal.finite (NNReal.mul unit _) = _
  rw [← ENNReal.finite_mul_finite, MemoBlock.finite_one, ENNReal.one_mul]
  unfold Conjugate.stepWeight
  rw [show coordinate = (coordinate.1, ()) from Prod.ext rfl (by cases coordinate.2; rfl)]
  rfl

end Predictive

/-! ### Which keys a predictive weight reads -/

section Keys

open Probability.Real

variable {n : Nat} (variance : (space (.real .positive)).Carrier)
  (observations : Fin n → Probability.Measure.Real.Carrier) (prior : (space State).Carrier)

/-- A key's state after the listed items reads the keys of those items alone. -/
theorem foldAt_congr {keys moved : Fin n → Nat} (key : Nat) :
    ∀ items : List (Fin n),
      (∀ item ∈ items, keys item = moved item) →
        ∀ state,
          Conjugate.foldAt variance observations keys key items state =
            Conjugate.foldAt variance observations moved key items state
  | [], _, _ => rfl
  | item :: items, same, state => by
      have head : Conjugate.updateAt variance (observations item) (keys item) key state =
          Conjugate.updateAt variance (observations item) (moved item) key state := by
        rw [same item (List.Mem.head _)]
      unfold Conjugate.foldAt
      rw [List.foldl_cons, List.foldl_cons, head]
      exact foldAt_congr key items (fun other member => same other (List.Mem.tail _ member)) _

/-- An item's predictive weight reads the keys of the item and the items before
it alone. -/
theorem stepWeight_congr {keys moved : Fin n → Nat} (item : Fin n)
    (same : ∀ other : Fin n, other.val ≤ item.val → keys other = moved other) :
    Conjugate.stepWeight variance observations keys prior item =
      Conjugate.stepWeight variance observations moved prior item := by
  unfold Conjugate.stepWeight
  rw [same item (Nat.le_refl _),
    foldAt_congr variance observations (moved item) _
      (fun other member =>
        same other (Nat.le_of_lt (Probability.Discrete.List.lt_of_mem_take_finRange member)))
      prior]

end Keys

/-! ### The filter's chain -/

section Chain

open Probability.Real

variable {context : Ctx} {n : Nat} (draw : Code (.list .nat :: context) .prob (.product .nat .unit))
  (priorVariance likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all)))

/-- The context below a fresh assignment, past the previous one. -/
def skipPrevious : Renaming (Assignment n :: context) (Assignment n :: Assignment n :: context)
  | _, .head => .head
  | _, .tail boundVar => .tail (.tail boundVar)

/-- Item `k`'s step: seat it by the urn's draw, then score its predictive
weight at the new assignment. -/
def filterStep (item : Val (Assignment n :: context) (.index [n])) :
    Code (Assignment n :: context) .sfin (Assignment n) :=
  ch% do
    let assignment ← lift (Urn.drawStep draw item)
    scoreBlock ((predictive priorVariance likelihoodVariance observations item).rename skipPrevious)

/-- The fixed extension with its runtime coordinate at the outer head. -/
abbrev filterBody : Code (.index [n] :: Assignment n :: context) .sfin (Assignment n) :=
  (filterStep (draw.rename (Renaming.lift (Renaming.weaken (.index [n]))))
      (priorVariance.weaken (.index [n])) (likelihoodVariance.weaken (.index [n]))
      (observations.weaken (.index [n])) (ch% item, assignment ⊢ item)).rename
    Laws.swap

/-- One fixed filter traverses its runtime coordinate list. -/
def filterUpTo (items : Val context (.list (.index [n]))) : Code context .sfin (Assignment n) :=
  ch% Code.foldM Urn.unseated (filterBody draw priorVariance likelihoodVariance observations) items

variable {draw priorVariance likelihoodVariance observations} (drawS : Safe draw Set.univ)
  (priorS : Safe priorVariance Set.univ) (likelihoodS : Safe likelihoodVariance Set.univ)
  (observationsS : Safe observations Set.univ)

attribute [local irreducible] predictive Conjugate.stateAfter earlierItems seatAt itemCoordinates

section
variable (priorVariance likelihoodVariance observations)

include priorS likelihoodS observationsS in
/-- The one row-open predictive value, with only the assignment left open. -/
noncomputable def factorAt (coordinate : Shape.Index [n]) (outer : (environment context).Carrier) :
    Hom (space (Assignment n)) (space (.real .nonneg)) :=
  Hom.comp
    (meaning
      (predictive (priorVariance.weaken (.index [n])) (likelihoodVariance.weaken (.index [n]))
        (observations.weaken (.index [n])) (.var (.tail .head)))
      (predictive_safe (Safe.rename _ _ priorS) (Safe.rename _ _ likelihoodS)
        (Safe.rename _ _ observationsS)
        (item := (ch% item, _ ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
        (Safe.var _)))
    (Space.pair (Hom.identity _)
      (Space.pair (Hom.constant _ _ coordinate) (Hom.constant _ _ outer)))

end

include priorS likelihoodS observationsS in
private theorem factorAt_law (coordinate : Shape.Index [n]) (outer : (environment context).Carrier)
    (assignment : (space (Assignment n)).Carrier) :
    Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS likelihoodS
        observationsS coordinate outer assignment) =
      Conjugate.stepWeight (meaning likelihoodVariance likelihoodS outer)
        (fun position => (meaning observations observationsS outer (position, ())).val)
        (fun position => assignment (position, ()))
        (meaning (Conjugate.priorState (n := n) priorVariance)
          (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
          ((0 : Nat), assignment, outer))
        coordinate.1 := by
  let weakened : Renaming context (.index [n] :: context) := Renaming.weaken (.index [n])
  have priorAt : meaning (Conjugate.priorState (n := n) (priorVariance.weaken (.index [n])))
        (Conjugate.priorState_safe (Safe.rename _ weakened priorS))
        ((0 : Nat), assignment, coordinate, outer) =
      meaning (Conjugate.priorState (n := n) priorVariance)
        (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
        ((0 : Nat), assignment, outer) := by
    rw [priorState_apply (priorVariance := priorVariance.weaken (.index [n]))
        (Safe.rename _ weakened priorS),
      priorState_apply priorS]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact (rename_at (priorVariance.weaken (.index [n])) (Safe.rename _ weakened priorS)
        (Conjugate.beneathValue (head := .nat)) _ ((0 : Nat), assignment, coordinate, outer)
        (coordinate, outer) (fun _ => rfl)).trans
      ((rename_at priorVariance priorS weakened (Safe.rename _ weakened priorS) (coordinate, outer)
          outer (fun _ => rfl)).trans
        (rename_at priorVariance priorS (Conjugate.beneathValue (head := .nat)) _
          ((0 : Nat), assignment, outer) outer (fun _ => rfl)).symm)
  have reading := predictive_apply (Safe.rename _ weakened priorS)
    (Safe.rename _ weakened likelihoodS) (Safe.rename _ weakened observationsS)
    (item := (ch% item, _ ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
    (Safe.var _)
    (predictive_safe (Safe.rename _ weakened priorS) (Safe.rename _ weakened likelihoodS)
      (Safe.rename _ weakened observationsS)
      (item := (ch% item, _ ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
      (Safe.var _))
    assignment (coordinate, outer)
  rw [var_apply] at reading
  change Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS likelihoodS observationsS coordinate outer assignment) =
    Conjugate.stepWeight (meaning (likelihoodVariance.weaken (.index [n])) (Safe.rename _ weakened likelihoodS) (coordinate, outer))
      (fun position => (meaning (observations.weaken (.index [n])) (Safe.rename _ weakened observationsS)
        (coordinate, outer) (position, ())).val) (fun position => assignment (position, ()))
      (meaning (Conjugate.priorState (n := n) (priorVariance.weaken (.index [n])))
        (Conjugate.priorState_safe (Safe.rename _ weakened priorS)) ((0 : Nat), assignment, coordinate, outer))
      coordinate.1 at reading
  have likelihoodAt : meaning (likelihoodVariance.weaken (.index [n]))
        (Safe.rename _ weakened likelihoodS) (coordinate, outer) =
      meaning likelihoodVariance likelihoodS outer :=
    rename_at likelihoodVariance likelihoodS weakened (Safe.rename _ weakened likelihoodS)
      (coordinate, outer) outer (fun _ => rfl)
  have observationsAt : meaning (observations.weaken (.index [n]))
        (Safe.rename _ weakened observationsS) (coordinate, outer) =
      meaning observations observationsS outer :=
    rename_at observations observationsS weakened (Safe.rename _ weakened observationsS)
      (coordinate, outer) outer (fun _ => rfl)
  rw [likelihoodAt, observationsAt, priorAt] at reading
  exact reading

section
variable (priorVariance likelihoodVariance observations)

include priorS likelihoodS observationsS in
/-- Score one row's factor and retain the assignment. This is a mathematical
kernel, not a Church program constructed from a list. -/
noncomputable def predictiveScoreKernel (coordinate : Shape.Index [n])
    (outer : (environment context).Carrier) :
    Hom (space (Assignment n)) (SFinite.object (space (Assignment n))) :=
  SFinite.bindContext
    (Hom.comp scoreValue
      (factorAt priorVariance likelihoodVariance observations priorS likelihoodS observationsS
        coordinate outer))
    (Hom.comp (SFinite.unit _) (Space.first _ _))

end

include priorS likelihoodS observationsS in
private theorem predictiveScoreKernel_apply (coordinate : Shape.Index [n])
    (outer : (environment context).Carrier) (assignment : (space (Assignment n)).Carrier) :
    predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS
        observationsS coordinate outer assignment =
      SFinite.scale _
        (Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS
            likelihoodS observationsS coordinate outer assignment),
          SFinite.pure _ assignment) := by
  rw [predictiveScoreKernel, SFinite.bindContext_apply]
  change SFinite.bind (scoreValue (factorAt priorVariance likelihoodVariance observations priorS likelihoodS observationsS coordinate outer assignment))
    (Hom.constant _ (SFinite.object (space (Assignment n))) (SFinite.pure _ assignment)) = _
  rw [scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  rfl

include priorS likelihoodS observationsS in
/-- A semantic list of score kernels is the Dirac law scaled by their product.
The list occurs only in the mathematical kernel and in the proposition. -/
private theorem predictiveWeight_apply (outer : (environment context).Carrier) :
    ∀ (coordinates : List (Shape.Index [n])) (assignment : (space (Assignment n)).Carrier),
      Fold.kernel
          (fun coordinate =>
            predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS
              observationsS coordinate outer)
          coordinates assignment =
        SFinite.scale _
          (Measure.Pi.massProduct coordinates (fun coordinate =>
              Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS
                likelihoodS observationsS coordinate outer assignment)),
            SFinite.pure _ assignment) := by
  intro coordinates
  induction coordinates with
  | nil =>
      intro assignment
      exact (SFinite.scale_one (SFinite.pure _ assignment)).symm
  | cons coordinate coordinates rest =>
      intro assignment
      change SFinite.bind (predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS observationsS coordinate outer assignment)
        (Fold.kernel (fun coordinate => predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS observationsS coordinate outer)
          coordinates) = _
      rw [predictiveScoreKernel_apply priorS likelihoodS observationsS, ← SFinite.scale_bind,
        SFinite.pure_bind, rest, SFinite.scale_scale, Measure.Pi.massProduct_cons]

section
variable (priorVariance likelihoodVariance observations)

include priorS likelihoodS observationsS in
/-- The semantic prefix's scores, with no count-indexed Church source. -/
private noncomputable def scorePrefix (count : Nat) (outer : (environment context).Carrier) :
    Hom (space (Assignment n)) (SFinite.object (space (Assignment n))) :=
  Fold.kernel
    (fun position : Fin n =>
      predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS
        observationsS (position, ()) outer)
    ((List.finRange n).take count)

end

include priorS likelihoodS observationsS in
private theorem scorePrefix_apply (count : Nat) (outer : (environment context).Carrier)
    (assignment : (space (Assignment n)).Carrier) :
    scorePrefix priorVariance likelihoodVariance observations priorS likelihoodS observationsS count
        outer assignment =
      SFinite.scale _
        (Measure.Pi.massProduct ((List.finRange n).take count) (fun position =>
            Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS
              likelihoodS observationsS (position, ()) outer assignment)),
          SFinite.pure _ assignment) := by
  have read := predictiveWeight_apply priorS likelihoodS observationsS outer
    (((List.finRange n).take count).map (fun position => (position, ()))) assignment
  rw [Fold.kernel_map, Measure.Pi.massProduct_map] at read
  exact read

include drawS priorS likelihoodS observationsS in
theorem filterStep_safe {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) :
    Safe (filterStep draw priorVariance likelihoodVariance observations item) Set.univ :=
  Safe.bind (Safe.lift (Urn.drawStep_safe drawS itemS))
    (scoreBlock_safe (Safe.rename _ _ (predictive_safe priorS likelihoodS observationsS itemS)))

include drawS priorS likelihoodS observationsS in
private theorem filterBody_safe :
    Safe (filterBody draw priorVariance likelihoodVariance observations) Set.univ :=
  Safe.rename _ Laws.swap
    (filterStep_safe (draw := draw.rename (Renaming.lift (Renaming.weaken (.index [n]))))
      (Safe.rename _ (Renaming.lift (Renaming.weaken (.index [n]))) drawS) (Safe.rename _ _ priorS)
      (Safe.rename _ _ likelihoodS) (Safe.rename _ _ observationsS)
      (item := (ch% item, _ ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
      (Safe.var _))

include drawS priorS likelihoodS observationsS in
theorem filterUpTo_safe {items : Val context (.list (.index [n]))} (itemsS : Safe items Set.univ) :
    Safe (filterUpTo draw priorVariance likelihoodVariance observations items) Set.univ :=
  Fold.foldM_safe (initial := Urn.unseated) Urn.unseated_safe
    (filterBody_safe drawS priorS likelihoodS observationsS) itemsS

include drawS priorS likelihoodS observationsS in
/-- The fixed filter step is its probability draw followed by the one row's
score kernel. The previous assignment is absent from that score. -/
private theorem filterBody_bind (coordinate : Shape.Index [n])
    (outer : (environment context).Carrier) (assignment : (space (Assignment n)).Carrier) :
    Fold.stepKernel (filterBody draw priorVariance likelihoodVariance observations)
        (filterBody_safe drawS priorS likelihoodS observationsS) outer coordinate assignment =
      SFinite.bind
        (Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer coordinate
          assignment)
        (predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS
          observationsS coordinate outer) := by
  let movedDraw := draw.rename (Renaming.lift (Renaming.weaken (.index [n])))
  let item : Val (Assignment n :: .index [n] :: context) (.index [n]) := ch% item, _ ⊢ item
  let predicted := predictive (priorVariance.weaken (.index [n]))
    (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n])) item
  have itemS : Safe item Set.univ := Safe.var _
  have drawAtS : Safe (Urn.drawStep movedDraw item) Set.univ :=
    Urn.drawStep_safe (draw := movedDraw) (Safe.rename _ _ drawS) itemS
  have predictedS : Safe predicted Set.univ := predictive_safe (Safe.rename _ _ priorS)
    (Safe.rename _ _ likelihoodS) (Safe.rename _ _ observationsS) itemS
  have canonicalS : Safe
      (filterStep movedDraw (priorVariance.weaken (.index [n]))
        (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n])) item)
      Set.univ :=
    Safe.bind (Safe.lift drawAtS) (scoreBlock_safe (Safe.rename _ skipPrevious predictedS))
  have drawn := rename_at (Urn.drawStep movedDraw item) drawAtS Laws.swap (Urn.drawBody_safe drawS)
    (coordinate, assignment, outer) (assignment, coordinate, outer) (Laws.swap_agreement _ _ _)
  change meaning (filterBody draw priorVariance likelihoodVariance observations)
      (filterBody_safe drawS priorS likelihoodS observationsS) (coordinate, assignment, outer) =
    SFinite.bind (Laws.embed .prob _ (meaning (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS)
      (coordinate, assignment, outer))) (predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS observationsS coordinate outer)
  refine (rename_at _ canonicalS Laws.swap _ (coordinate, assignment, outer)
      (assignment, coordinate, outer) (Laws.swap_agreement _ _ _)).trans
    ?_
  refine (bind_embed_everywhere (left := .sfin) (right := .sfin)
      (.lift (Urn.drawStep movedDraw item)) (scoreBlock (predicted.rename skipPrevious)) canonicalS
      (Safe.lift drawAtS) (scoreBlock_safe (Safe.rename _ skipPrevious predictedS))
      (assignment, coordinate, outer)).trans
    ?_
  rw [MemoBlock.lift_everywhere _ _ drawAtS]
  refine SFinite.bind_congr (congrArg (Laws.embed .prob _) drawn.symm) fun moved => ?_
  change meaning (scoreBlock (predicted.rename skipPrevious))
      (scoreBlock_safe (Safe.rename _ skipPrevious predictedS))
      (moved, assignment, coordinate, outer) =
    predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS observationsS coordinate outer moved
  rw [scoreBlock_apply (Safe.rename _ skipPrevious predictedS),
    predictiveScoreKernel_apply priorS likelihoodS observationsS]
  exact congrArg
    (fun weight : (space (.real .nonneg)).Carrier =>
      SFinite.scale _ (Real.ENNReal.finite weight, SFinite.pure _ moved))
    (rename_at predicted predictedS skipPrevious (Safe.rename _ _ predictedS)
      (moved, assignment, coordinate, outer) (moved, coordinate, outer)
      (fun boundVar => by cases boundVar <;> rfl))

include drawS in
/-- Seating one item draws its label from the seating of the items before it
and records the label at the item's slot. -/
theorem drawStep_bind {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom (space (Assignment n)) (SFinite.object target)) :
    SFinite.bind
        (Laws.embed .prob _
          (meaning (Urn.drawStep draw item) (Urn.drawStep_safe drawS itemS) (assignment, outer)))
        kernel =
      SFinite.bind
        (Laws.embed .prob _
          (meaning (draw.subst (Urn.seatingSubst item))
            (Safe.subst draw _ (Urn.seatingSubst_images itemS) drawS) (assignment, outer)))
        (Hom.comp kernel
          (Hom.comp (meaning (Urn.seated item) (Urn.seated_safe itemS))
            (Space.pair (Hom.identity _) (Hom.constant _ _ (assignment, outer))))) := by
  rw [show Laws.embed .prob _
        (meaning (Urn.drawStep draw item) (Urn.drawStep_safe drawS itemS) (assignment, outer)) = _
      from bind_embed_everywhere (left := .prob) (right := .prob) _ _
        (Urn.drawStep_safe drawS itemS) (Safe.subst draw _ (Urn.seatingSubst_images itemS) drawS)
        (Safe.ret (Urn.seated_safe itemS)) (assignment, outer),
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun choice => ?_
  change SFinite.bind (Laws.embed .prob _ (meaning (Phrase.ret (Urn.seated item))
    (Safe.ret (Urn.seated_safe itemS))
    (choice, (assignment, outer)))) kernel = _
  erw [ret_everywhere, Laws.embed_unit, SFinite.pure_bind]
  rfl

include drawS in
/-- A draw at one runtime coordinate leaves all earlier slots unchanged. -/
private theorem drawBody_keeps_before (item : Fin n) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    SFinite.Concentrated
      (Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer (item, ())
        assignment)
      (fun moved =>
        ∀ position : Fin n,
          position.val < item.val → moved (position, ()) = assignment (position, ())) := by
  intro target first second agree
  let movedDraw := draw.rename (Renaming.lift (Renaming.weaken (.index [n])))
  let coordinate : Val (Assignment n :: .index [n] :: context) (.index [n]) := ch% item, _ ⊢ item
  have coordinateS : Safe coordinate Set.univ := Safe.var _
  have movedS : Safe movedDraw Set.univ := Safe.rename _ _ drawS
  have canonicalS := Urn.drawStep_safe (draw := movedDraw) movedS coordinateS
  have same := congrArg (Laws.embed .prob _)
    (rename_at (Urn.drawStep movedDraw coordinate) canonicalS Laws.swap (Urn.drawBody_safe drawS)
      ((item, ()), assignment, outer) (assignment, (item, ()), outer) (Laws.swap_agreement _ _ _))
  change SFinite.bind (Laws.embed .prob _ (meaning (Urn.drawBody (n := n) draw)
      (Urn.drawBody_safe drawS) ((item, ()), assignment, outer))) first =
    SFinite.bind (Laws.embed .prob _ (meaning (Urn.drawBody (n := n) draw)
      (Urn.drawBody_safe drawS) ((item, ()), assignment, outer))) second
  refine (congrArg (fun law => SFinite.bind law first) same).trans ?_
  refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law second) same).symm
  refine (drawStep_bind movedS coordinateS assignment ((item, ()), outer) first).trans ?_
  refine Eq.trans (SFinite.bind_congr rfl (fun choice => ?_))
    (drawStep_bind movedS coordinateS assignment ((item, ()), outer) second).symm
  apply agree
  intro position before
  have changed := seatAt_apply
    (assignment := (.var (.tail .head) : Val
      (.product .nat .unit :: Assignment n :: .index [n] :: context) (Assignment n)))
    (item := .var (.tail (.tail .head))) (key := .projectFirst (.var .head)) (Safe.var _)
    (Safe.var _) (Safe.projectFirst (Safe.var _)) (Urn.seated_safe coordinateS)
    (choice, assignment, (item, ()), outer) (position, ())
  rw [projectFirst_apply _ _ (Safe.var _)] at changed
  simp only [var_apply] at changed
  refine changed.trans (ite_eq_right ?_)
  intro same
  exact Nat.ne_of_lt before (congrArg Fin.val (congrArg Prod.fst (same.trans (var_apply _ _ _))))

include priorS likelihoodS observationsS in
/-- Later slots cannot change the product of earlier predictive factors. -/
private theorem weights_before (item : Fin n) (assignment moved : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier)
    (same : ∀ position : Fin n,
      position.val < item.val → moved (position, ()) = assignment (position, ())) :
    Measure.Pi.massProduct ((List.finRange n).take item.val) (fun position =>
        Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS
          likelihoodS observationsS (position, ()) outer moved)) =
      Measure.Pi.massProduct ((List.finRange n).take item.val) (fun position =>
        Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS
          likelihoodS observationsS (position, ()) outer assignment)) := by
  refine Measure.Pi.massProduct_congr fun position member => ?_
  rw [factorAt_law priorS likelihoodS observationsS, factorAt_law priorS likelihoodS observationsS,
    priorState_at priorS 0 0 moved assignment outer]
  exact stepWeight_congr _ _ _ position (fun earlier fits =>
    same earlier
      (Nat.lt_of_le_of_lt fits (Probability.Discrete.List.lt_of_mem_take_finRange member)))

include drawS priorS likelihoodS observationsS in
/-- Earlier scores commute past the next draw because that draw keeps every
earlier slot. Its own score supplies the next factor. -/
private theorem scorePrefix_step (item : Fin n) (outer : (environment context).Carrier)
    (assignment : (space (Assignment n)).Carrier) :
    SFinite.bind
        (scorePrefix priorVariance likelihoodVariance observations priorS likelihoodS observationsS
          item.val outer assignment)
        (Fold.stepKernel (filterBody draw priorVariance likelihoodVariance observations)
          (filterBody_safe drawS priorS likelihoodS observationsS) outer (item, ())) =
      SFinite.bind
        (Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer (item, ())
          assignment)
        (scorePrefix priorVariance likelihoodVariance observations priorS likelihoodS observationsS
          (item.val + 1) outer) := by
  let earlier := Measure.Pi.massProduct ((List.finRange n).take item.val) (fun position =>
    Real.ENNReal.finite (factorAt priorVariance likelihoodVariance observations priorS likelihoodS
      observationsS (position, ()) outer assignment))
  let scored := predictiveScoreKernel priorVariance likelihoodVariance observations priorS
    likelihoodS observationsS (item, ()) outer
  let scaled : Hom (space (Assignment n)) (SFinite.object (space (Assignment n))) :=
    Hom.comp (SFinite.scale _) (Space.pair (Hom.constant _ _ earlier) scored)
  rw [scorePrefix_apply, ← SFinite.scale_bind, SFinite.pure_bind,
    filterBody_bind drawS priorS likelihoodS observationsS]
  refine (Examples.Studies.CollapsedFilter.Support.scale_bind_kernel earlier
      (Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer (item, ())
        assignment)
      scored scaled (fun _ => rfl)).trans
    ?_
  refine drawBody_keeps_before drawS item assignment outer scaled
    (scorePrefix priorVariance likelihoodVariance observations priorS likelihoodS observationsS
      (item.val + 1) outer)
    (fun moved held => ?_)
  change SFinite.scale _ (earlier, scored moved) = _
  rw [predictiveScoreKernel_apply priorS likelihoodS observationsS, scorePrefix_apply,
    take_finRange_succ item.isLt, Measure.Pi.massProduct_append, Measure.Pi.massProduct_cons,
    Measure.Pi.massProduct_nil, Real.ENNReal.mul_one,
    weights_before priorS likelihoodS observationsS item assignment moved outer held,
    SFinite.scale_scale]

include drawS priorS likelihoodS observationsS in
/-- The mathematical prefix induction relates the two fixed runtime steps.
Its count occurs in semantic lists, never in Church source construction. -/
private theorem filterPrefix_law (outer : (environment context).Carrier) :
    ∀ count,
      count ≤ n →
        ∀ assignment : (space (Assignment n)).Carrier,
          Fold.kernel
              (fun position : Fin n =>
                Fold.stepKernel (filterBody draw priorVariance likelihoodVariance observations)
                  (filterBody_safe drawS priorS likelihoodS observationsS) outer (position, ()))
              ((List.finRange n).take count) assignment =
            SFinite.bind
              (Fold.kernel
                (fun position : Fin n =>
                  Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer
                    (position, ()))
                ((List.finRange n).take count) assignment)
              (scorePrefix priorVariance likelihoodVariance observations priorS likelihoodS
                observationsS count outer) := by
  intro count
  induction count with
  | zero =>
      intro fits assignment
      rw [List.take_zero, Fold.kernel_nil_apply, Fold.kernel_nil_apply, SFinite.pure_bind,
        scorePrefix_apply, List.take_zero, Measure.Pi.massProduct_nil, SFinite.scale_one]
  | succ count rest =>
      intro fits assignment
      let item : Fin n := ⟨count, by omega⟩
      let filterK := fun position : Fin n =>
        Fold.stepKernel (filterBody draw priorVariance likelihoodVariance observations)
          (filterBody_safe drawS priorS likelihoodS observationsS) outer (position, ())
      let drawK := fun position : Fin n =>
        Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer (position, ())
      have oneFilter : Fold.kernel filterK [item] = filterK item := Hom.ext fun point =>
        SFinite.bind_unit (filterK item point)
      have oneDraw : Fold.kernel drawK [item] = drawK item := Hom.ext fun point =>
        SFinite.bind_unit (drawK item point)
      change Fold.kernel filterK ((List.finRange n).take (count + 1)) assignment =
        SFinite.bind (Fold.kernel drawK ((List.finRange n).take (count + 1)) assignment)
          (scorePrefix priorVariance likelihoodVariance observations priorS likelihoodS observationsS (count + 1) outer)
      rw [take_finRange_succ item.isLt, Fold.kernel_append, Fold.kernel_append, oneFilter, oneDraw,
        rest (by omega) assignment, SFinite.bind_assoc, SFinite.bind_assoc]
      exact SFinite.bind_congr rfl fun moved =>
        scorePrefix_step drawS priorS likelihoodS observationsS item outer moved

include drawS priorS likelihoodS observationsS in
/-- Every runtime list that reads the ordered schema prefix gives the same
weighted law in the filter and in the urn followed by its predictive product. -/
theorem filterUpTo_law {items : Val context (.list (.index [n]))} (itemsS : Safe items Set.univ)
    (outer : (environment context).Carrier) (count : Nat) (fits : count ≤ n)
    (reads : meaning items itemsS outer =
      List.encode (element := .index [n])
        (((List.finRange n).take count).map (fun position => (position, ())))) :
    meaning (filterUpTo draw priorVariance likelihoodVariance observations items)
        (filterUpTo_safe drawS priorS likelihoodS observationsS itemsS) outer =
      SFinite.bind
        (Laws.embed .prob _
          (meaning (Urn.drawUpTo draw items) (Urn.drawUpTo_safe drawS itemsS) outer))
        (Fold.kernel
          (fun coordinate =>
            predictiveScoreKernel priorVariance likelihoodVariance observations priorS likelihoodS
              observationsS coordinate outer)
          (List.decode (meaning items itemsS outer))) := by
  let emptyAssignment : (space (Assignment n)).Carrier :=
    Hom.constant (space (.index [n])) (space .nat) (0 : Nat)
  have emptyAt : meaning (.tabulate (.nat 0) : Val context (Assignment n))
        (Safe.tabulate (Safe.nat 0)) outer = emptyAssignment := Hom.ext fun index =>
    (tabulate_apply _ _ (Safe.nat 0) outer index).trans (nat_apply 0 _ _)
  have initialAt : meaning (Urn.unseated (context := context) (n := n)) Urn.unseated_safe outer =
      SFinite.pure _ emptyAssignment :=
    (lift_ret_at (.tabulate (.nat 0) : Val context (Assignment n)) Urn.unseated_safe outer).trans
      (congrArg (SFinite.unit _) emptyAt)
  let drawInitial : Code context .prob (Assignment n) := ch% pure ⟨(item : Fin [n]) ↦ 0⟩
  have drawInitialS : Safe drawInitial Set.univ := Safe.ret (Safe.tabulate (Safe.nat 0))
  have drawStarts : Laws.embed .prob _ (meaning drawInitial drawInitialS outer) =
      SFinite.pure _ emptyAssignment := by
    rw [ret_everywhere, Laws.embed_unit]
    exact congrArg (SFinite.pure _) emptyAt
  have drawAt : Laws.embed .prob _
        (meaning (Urn.drawUpTo draw items) (Urn.drawUpTo_safe drawS itemsS) outer) =
      Fold.kernel (Fold.stepKernel (Urn.drawBody (n := n) draw) (Urn.drawBody_safe drawS) outer)
        (List.decode (meaning items itemsS outer)) emptyAssignment := by
    refine (foldM_embed drawInitial (Urn.drawBody (n := n) draw) items
        (Urn.drawUpTo_safe drawS itemsS) drawInitialS (Urn.drawBody_safe drawS) itemsS outer).trans
      ?_
    rw [drawStarts, SFinite.pure_bind, RePPL.Ch.Meaning.Fold.Rule.Fold.rest]
  refine (foldM_sfin_apply Urn.unseated
      (filterBody draw priorVariance likelihoodVariance observations) items
      (filterUpTo_safe drawS priorS likelihoodS observationsS itemsS) Urn.unseated_safe
      (filterBody_safe drawS priorS likelihoodS observationsS) itemsS outer).trans
    ?_
  rw [initialAt, SFinite.pure_bind, drawAt, RePPL.Ch.Meaning.Fold.Rule.Fold.rest, reads, List.decode_encode, Fold.kernel_map,
    Fold.kernel_map, Fold.kernel_map]
  exact filterPrefix_law drawS priorS likelihoodS observationsS outer count fits emptyAssignment

include drawS priorS likelihoodS observationsS in
/-- On the complete schema the runtime filter has the collapsed allocation
law: its predictive factors telescope to the occupied keys' masses.

The equality compares two unnormalized laws on assignments of `n` observations
to natural-number cluster labels, at the same environment `outer`.
`filterUpTo` processes `itemCoordinates n`, all observation indices in order,
drawing each label and scoring its predictive likelihood. On the right,
`Urn.urnUpTo` draws the complete assignment first, and `MemoBlock.collapsed`
weights it by the product of the occupied clusters' integrated likelihoods.
`Conjugate.keyMass` supplies each cluster's Gaussian marginal likelihood,
and `fullCount` includes all observations in that calculation.

The probability proposal `draw`, the s-finite chooser `chooser`, both positive
variance expressions, and the observation tensor must be safe in every
environment (`drawS`, `chooserS`, `priorS`, `likelihoodS`, and `observationsS`).
`lifted` requires the chooser to be exactly the proposal embedded into s-finite
code. Safety supplies the semantic interpretation used by `meaning`.
The conclusion preserves the target's total mass as well as its relative
weights. It concerns the programs' mathematical laws. -/
theorem filter_law {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)}
    (chooserS : Safe chooser Set.univ) (lifted : chooser = .lift draw)
    (outer : (environment context).Carrier) :
    meaning (filterUpTo draw priorVariance likelihoodVariance observations (itemCoordinates n))
        (filterUpTo_safe drawS priorS likelihoodS observationsS (itemCoordinates_safe n)) outer =
      meaning
        (MemoBlock.collapsed (Urn.urnUpTo chooser (itemCoordinates n))
          (Conjugate.keyMass priorVariance likelihoodVariance observations (fullCount (n := n))))
        (MemoBlock.collapsed_safe (Urn.urnUpTo_safe chooserS (itemCoordinates_safe n))
          (Conjugate.keyMass_safe priorS likelihoodS observationsS
            (fullCount_safe (current := context) (n := n))))
        outer := by
  have coordinatesS := itemCoordinates_safe (current := context) n
  have reads : meaning (itemCoordinates (current := context) n) coordinatesS outer =
      List.encode (element := .index [n])
        (((List.finRange n).take n).map (fun position => (position, ()))) := by
    rw [itemCoordinates_apply, List.take_of_length_le (by simp)]
  have massS := Conjugate.keyMass_safe priorS likelihoodS observationsS
    (fullCount_safe (current := context) (n := n))
  have collapsedS : Safe
      (MemoBlock.collapsed (Urn.urnUpTo chooser (itemCoordinates n))
        (Conjugate.keyMass priorVariance likelihoodVariance observations (fullCount (n := n))))
      Set.univ := MemoBlock.collapsed_safe (Urn.urnUpTo_safe chooserS coordinatesS) massS
  refine (filterUpTo_law drawS priorS likelihoodS observationsS coordinatesS outer n (Nat.le_refl n)
      reads).trans
    ?_
  rw [show meaning _ collapsedS outer = _
      from bind_embed_everywhere (left := .sfin) (right := .sfin) _ _ collapsedS
        (Urn.urnUpTo_safe chooserS coordinatesS) (MemoBlock.collapsedBlock_safe massS) outer,
    Urn.drawUpTo_law drawS chooserS lifted coordinatesS outer]
  refine SFinite.bind_congr rfl fun assignment => ?_
  rw [predictiveWeight_apply priorS likelihoodS observationsS outer]
  change SFinite.scale _ (_, SFinite.pure _ assignment) =
    meaning (scoreBlock _) (scoreBlock_safe (MemoBlock.collapsedWeight_safe massS))
      (assignment, outer)
  rw [scoreBlock_apply (MemoBlock.collapsedWeight_safe massS), itemCoordinates_apply,
    List.decode_encode, Measure.Pi.massProduct_map,
    ← Conjugate.telescoping priorS likelihoodS observationsS assignment outer]
  exact congrArg (fun weight => SFinite.scale _ (weight, SFinite.pure _ assignment))
    (Measure.Pi.massProduct_congr fun item _ =>
      factorAt_law priorS likelihoodS observationsS (item, ()) outer assignment)

end Chain

/-! ### The collapsed-filter example's filter chain -/

section Mixture

variable {context : Ctx} {n : Nat} (horizon : Nat)

attribute [local irreducible] PitmanYorFilter.Model.choose Urn.urnStep Urn.urnUpTo Urn.drawBody Urn.drawUpTo filterUpTo

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (observationsP : Pure observations)

/-- The filter chain over every item has the law of the collapsed
allocation that `collapsedFilter` samples: the urn over every item, weighed by
the delivered key masses.

Specializes `filter_law` to the Pitman–Yor seating proposal. `Urn.seatDraw
horizon` draws a cluster label from its finite categorical table, and
`PitmanYorFilter.Model.choose horizon` embeds that same draw into s-finite
code. Both sides process `itemCoordinates n`, all observation indices in
order. The left scores each predictive likelihood during the fold. The right
uses `MemoBlock.collapsed` to weight the completed assignment by the product
of the occupied clusters' integrated Gaussian likelihoods, computed by
`Conjugate.keyMass` using all observations (`fullCount`). `Laws.embed .sfin`
expresses both meanings as s-finite laws.

`priorP`, `likelihoodP`, and `observationsP` require the variance and observation
expressions to be pure, and their types require positive variances. The
statement holds at every environment `outer` and every table parameter
`horizon`: it imposes no relation between `horizon` and the observation count
`n`. It compares these two programs with the same finite label table. -/
theorem mixture_filter_law (outer : (environment context).Carrier) :
    Laws.embed .sfin _
        (meaning
          (filterUpTo (Urn.seatDraw horizon) priorVariance likelihoodVariance observations
            (itemCoordinates n))
          (filterUpTo_safe (Urn.seatDraw_safe horizon) (Safe.of_pure priorP _)
            (Safe.of_pure likelihoodP _) (Safe.of_pure observationsP _) (itemCoordinates_safe n))
          outer) =
      Laws.embed .sfin _
        (meaning
          (MemoBlock.collapsed
            (Urn.urnUpTo (PitmanYorFilter.Model.choose horizon) (itemCoordinates n))
            (Conjugate.keyMass priorVariance likelihoodVariance observations (fullCount (n := n))))
          (MemoBlock.collapsed_safe
            (Urn.urnUpTo_safe (PitmanYorFilter.Model.choose_safe horizon) (itemCoordinates_safe n))
            (Conjugate.keyMass_safe (Safe.of_pure priorP _) (Safe.of_pure likelihoodP _)
              (Safe.of_pure observationsP _) (fullCount_safe (current := context) (n := n))))
          outer) :=
  filter_law (Urn.seatDraw_safe horizon) (Safe.of_pure priorP _) (Safe.of_pure likelihoodP _)
    (Safe.of_pure observationsP _) (PitmanYorFilter.Model.choose_safe horizon)
    (Urn.seatDraw_lift horizon) outer

end Mixture

end Examples.Studies.CollapsedFilter.Filter
