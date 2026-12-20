module

public import Examples.Studies.CollapsedFilter.Support.Block
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Study-local leave-one-out laws for collapsed Gibbs

Per-key leave-one-out laws on `Examples.Studies.CollapsedFilter.Support.MemoBlock`,
used by `Examples.Studies.CollapsedGibbs.Likelihood`. -/

namespace Examples.Studies.CollapsedFilter.Support.MemoBlock

open Probability Probability.QuasiBorel
open Probability.Real Probability.Measure Probability.Measure.Measure
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context n result}

/-- The assignment with `item` moved to key `away`, every other item kept. -/
noncomputable def reassign
    (assignment : (space (Assignment n)).Carrier) (item : Fin n) (away : Nat) :
    (space (Assignment n)).Carrier :=
  Space.Comparison.ofAtomic (.tensor [n] .nat) fun index =>
    if index.1 = item then away else assignment index

/-- A key's local score is measurable in the entry. -/
theorem localScore_measurable {α : Type} {space : Space α} (keys : Fin n → Nat)
    {score : Fin n → α → ENNReal} (measurable : ∀ item, ENNRealMeasurable space (score item))
    (key : Nat) :
    ENNRealMeasurable space (Pi.localScore keys score key) :=
  Pi.massProduct_measurable (List.finRange n) fun item _ => by
    by_cases keyed : keys item = key
    · simp only [keyed, ite_true]
      exact measurable item
    · simp only [keyed, ite_false]
      exact ENNRealMeasurable.constant _ _

/-- Moving an item off its key divides its score out of the key's local score. -/
theorem localScore_reassign {α : Type} (keys : Fin n → Nat) (score : Fin n → α → ENNReal)
    (item : Fin n) {away : Nat} (moved : away ≠ keys item) (value : α) :
    Pi.localScore keys score (keys item) value =
      ENNReal.mul
        (Pi.localScore (fun other => if other = item then away else keys other) score (keys item) value)
        (score item value) := by
  obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_finRange item)
  have distinct : (before ++ item :: after).Nodup := split ▸ List.nodup_finRange n
  have outside : ∀ other ∈ before ++ after, other ≠ item := by
    intro other member same
    subst same
    have parts := List.pairwise_append.mp distinct
    rcases List.mem_append.mp member with inBefore | inAfter
    · exact parts.2.2 other inBefore other List.mem_cons_self rfl
    · exact (List.nodup_cons.mp parts.2.1).1 inAfter
  unfold Pi.localScore
  rw [split, Pi.massProduct_middle, Pi.massProduct_middle]
  simp only [↓reduceIte, moved, ENNReal.one_mul]
  rw [ENNReal.mul_comm (score item value)]
  congr 1
  exact Pi.massProduct_congr fun other member => by simp only [outside other member, ite_false]

/-- A probability law's measure on the carrier has mass one. -/
theorem lawMeasure_prob_univ {ty : Ty} (evidence : FirstOrder ty)
    (law : (laws .prob (space ty)).Carrier) :
    FirstOrder.Values.lawMeasure .prob evidence law Set.univ = ENNReal.one := by
  rw [FirstOrder.Values.lawMeasure_eq]
  exact (Measure.map_apply _ _ _ evidence.space.univ).trans (SFinite.ofProbability_univ _)

/-- Where a scored law is a mass times a posterior, its total mass is the mass. -/
theorem mass_of_scored {ty : Ty} (evidence : FirstOrder ty)
    {law : (laws .sfin (space ty)).Carrier} {mass : NNReal}
    {posterior : (laws .prob (space ty)).Carrier}
    (scored : Laws.embed .sfin (space ty) law =
      SFinite.scale (space ty) (ENNReal.finite mass, Laws.embed .prob (space ty) posterior)) :
    FirstOrder.Values.lawMeasure .sfin evidence (Laws.embed .sfin (space ty) law) Set.univ =
      ENNReal.finite mass := by
  rw [scored, FirstOrder.Values.lawMeasure_scale, smul_apply_measurable _ _ evidence.space.univ,
    lawMeasure_prob_univ, ENNReal.mul_one]

variable (b) in
/-- Every item's score reads its entry and the outer context, not the assignment. -/
def ScoresIgnore (ready : Ready b) : Prop :=
  ∀ (item : Fin n) (value : (space result).Carrier)
    (first second : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier),
    meaning (b.score item) (ready.score item) (value, (first, outer)) =
      meaning (b.score item) (ready.score item) (value, (second, outer))

variable (b) in
/-- The body draws one law at every key. -/
def BodyIgnoresKey (ready : Ready b) : Prop :=
  ∀ (first second : Nat) (outer : (environment context).Carrier),
    FirstOrder.Values.lawMeasure .prob ready.firstOrder (meaning b.body ready.body (first, outer)) =
      FirstOrder.Values.lawMeasure .prob ready.firstOrder (meaning b.body ready.body (second, outer))

/-- An item's score on the result's carrier. -/
noncomputable def scoreOn (ready : Ready b)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) :
    result.denote Carrier.Base.base → ENNReal :=
  fun value =>
    ENNReal.finite (meaning (b.score item) (ready.score item)
      (Space.Comparison.ofAtomic ready.firstOrder value, (assignment, outer)))

theorem scoreOn_measurable (ready : Ready b)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) :
    ENNRealMeasurable ready.firstOrder.space (scoreOn ready assignment outer item) :=
  finite_measurable ready.firstOrder
    (Hom.comp (meaning (b.score item) (ready.score item))
      (Space.pair (Space.Comparison.ofAtomic ready.firstOrder) (Hom.constant _ _ (assignment, outer))))

theorem scoreOn_ignore (ready : Ready b) (ignores : ScoresIgnore b ready)
    (first second : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    scoreOn ready first outer = scoreOn ready second outer :=
  funext fun item => funext fun _ => congrArg ENNReal.finite (ignores item _ first second outer)

theorem body'_apply (ready : Ready b) (key : Nat)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    meaning b.body' (body'_safe ready) (key, (assignment, outer)) =
      meaning b.body ready.body (key, outer) :=
  rename_at _ ready.body _ _ _ _ fun boundVar => by cases boundVar <;> rfl

theorem localScored_scoreOn (ready : Ready b)
    (current : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat) :
    FirstOrder.Values.lawMeasure .sfin ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (key, (current, outer)))) =
      (FirstOrder.Values.lawMeasure .prob ready.firstOrder
          (meaning b.body ready.body (key, outer))).withDensity
        (Pi.localScore (ι := Nat) (fun item => current (item, ()))
          (scoreOn ready current outer) key) := by
  rw [localScored_lawMeasure ready current outer key, body'_apply ready]
  rfl

@[trust_claim] theorem localScored_congr (ready : Ready b)
    (ignores : ScoresIgnore b ready) (bodyIgnores : BodyIgnoresKey b ready)
    {first second : (space (Assignment n)).Carrier} {firstKey secondKey : Nat}
    (outer : (environment context).Carrier)
    (same : ∀ item, first (item, ()) = firstKey ↔ second (item, ()) = secondKey) :
    FirstOrder.Values.lawMeasure .sfin ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (firstKey, (first, outer)))) =
      FirstOrder.Values.lawMeasure .sfin ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (secondKey, (second, outer)))) := by
  rw [localScored_scoreOn ready first outer firstKey,
    localScored_scoreOn ready second outer secondKey,
    bodyIgnores firstKey secondKey outer]
  congr 1
  funext value
  refine Pi.massProduct_congr fun item _ => ?_
  have read := congrArg (fun scores => scores item value)
    (scoreOn_ignore ready ignores first second outer)
  rcases Classical.em (first (item, ()) = firstKey) with keyed | keyed
  · simp only [keyed, (same item).mp keyed, ↓reduceIte]
    exact read
  · have other : ¬second (item, ()) = secondKey := fun other => keyed ((same item).mpr other)
    simp only [keyed, other, ↓reduceIte]

@[trust_claim] theorem localScored_reassign (ready : Ready b)
    (ignores : ScoresIgnore b ready)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) {away : Nat}
    (moved : away ≠ assignment (item, ())) :
    FirstOrder.Values.lawMeasure .sfin ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (assignment (item, ()), (assignment, outer)))) =
      (FirstOrder.Values.lawMeasure .sfin ready.firstOrder
          (Laws.embed .sfin (space result)
            (meaning b.localScored (localScored_safe ready)
              (assignment (item, ()), (reassign assignment item away, outer))))).withDensity
        (scoreOn ready assignment outer item) := by
  rw [localScored_scoreOn ready assignment outer,
    localScored_scoreOn ready (reassign assignment item away) outer,
    Measure.withDensity_withDensity _
      (localScore_measurable _ (scoreOn_measurable ready _ outer) _)
      (scoreOn_measurable ready assignment outer item)]
  congr 1
  funext value
  exact (localScore_reassign (fun other => assignment (other, ())) _ item moved value).trans
    (congrArg (fun scores => ENNReal.mul (Pi.localScore _ scores _ value) _)
      (scoreOn_ignore ready ignores assignment (reassign assignment item away) outer))

theorem localScored_alone (ready : Ready b)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat)
    (empty : ∀ item, assignment (item, ()) ≠ key) :
    FirstOrder.Values.lawMeasure .sfin ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (key, (assignment, outer)))) =
      FirstOrder.Values.lawMeasure .prob ready.firstOrder
        (meaning b.body ready.body (key, outer)) := by
  rw [localScored_scoreOn ready assignment outer key]
  refine Eq.trans (congrArg (Measure.withDensity _) (funext fun value => ?_)) (withDensity_one _)
  refine (Pi.massProduct_congr fun item _ => ite_eq_right (empty item)).trans ?_
  generalize List.finRange n = items
  induction items with
  | nil => rfl
  | cons _ _ induction =>
      exact (Pi.massProduct_cons _ _ _).trans ((ENNReal.one_mul _).trans induction)

@[trust_claim] theorem mass_reassign (ready : Ready b) (ignores : ScoresIgnore b ready)
    {mass : Val (.nat :: Assignment n :: context) (.real .nonneg)}
    (massSafe : Safe mass Measure.Set.univ)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorSafe : Safe posterior Measure.Set.univ)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) {away : Nat}
    (moved : away ≠ assignment (item, ()))
    (full : ∀ current : (space (Assignment n)).Carrier,
      Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (assignment (item, ()), (current, outer))) =
        SFinite.scale (space result)
          (ENNReal.finite (meaning mass massSafe (assignment (item, ()), (current, outer))),
            Laws.embed .prob (space result)
              (meaning posterior posteriorSafe (assignment (item, ()), (current, outer))))) :
    ENNReal.finite (meaning mass massSafe (assignment (item, ()), (assignment, outer))) =
      ENNReal.mul
        (ENNReal.finite (meaning mass massSafe
          (assignment (item, ()), (reassign assignment item away, outer))))
        (lintegral
          (FirstOrder.Values.lawMeasure .prob ready.firstOrder
            (meaning posterior posteriorSafe
              (assignment (item, ()), (reassign assignment item away, outer))))
          (scoreOn ready assignment outer item)) := by
  rw [← mass_of_scored ready.firstOrder (full assignment),
    localScored_reassign ready ignores assignment outer item moved,
    full, FirstOrder.Values.lawMeasure_scale, withDensity_apply _ _ ready.firstOrder.space.univ,
    restrict_univ, lintegral_smul_measure]

end Examples.Studies.CollapsedFilter.Support.MemoBlock
