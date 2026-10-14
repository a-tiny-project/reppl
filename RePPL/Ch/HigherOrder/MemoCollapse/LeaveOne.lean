import RePPL.Ch.HigherOrder.MemoCollapse

set_option autoImplicit false

/-!
# One item left out of a memo block's key

A key's scored law depends only on which items the assignment sends to the
key, when the scores read their entry and the outer context but not the
assignment (`ScoresIgnore`), and when the body draws one law at every key
(`BodyIgnoresKey`) for a change of key (`localScored_congr`).

Moving one item off its key leaves the scored law of the others there. The
key's scored law with the item is that law weighted by the item's score
(`localScored_reassign`). Where both laws are a mass times a posterior, the
key's mass with the item is the others' mass times the item's score integrated
against the others' posterior: its posterior predictive (`mass_reassign`). When
no other item shares the key, the others' scored law is the body's law and the
integral is the prior predictive (`localScored_alone`).

This is A's per-key factor step read with one item moved: `localScored_lawMeasure`
writes each scored law as the body's law with the items' scores as its density,
and one factor of that product is the item's score.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

namespace MemoBlock

open Problib.Real Problib.Measure Problib.Measure.Measure

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context n result}

/-- The assignment with `item` moved to key `away`, every other item kept. -/
noncomputable def reassign (assignment : (space (Assignment n)).Carrier) (item : Fin n) (away : Nat) :
    (space (Assignment n)).Carrier :=
  ofAtomic (.tensor [n] .nat) fun index => if index.1 = item then away else assignment index

variable (b) in
/-- Every item's score reads its entry and the outer context, not the assignment. -/
def ScoresIgnore (ready : b.Ready) : Prop :=
  ∀ (item : Fin n) (value : (space result).Carrier) (first second : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier),
    interpret (b.score item) (ready.score item) (value, (first, outer)) =
      interpret (b.score item) (ready.score item) (value, (second, outer))

variable (b) in
/-- The body draws one law at every key. -/
def BodyIgnoresKey (ready : b.Ready) : Prop :=
  ∀ (first second : Nat) (outer : (environment context).Carrier),
    lawMeasure .prob ready.firstOrder (interpret b.body ready.body (first, outer)) =
      lawMeasure .prob ready.firstOrder (interpret b.body ready.body (second, outer))

/-- An item's score on the result's carrier. -/
noncomputable def scoreOn (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) : result.denote Semantics.base → ENNReal :=
  fun value => ENNReal.finite (interpret (b.score item) (ready.score item)
    (ofAtomic ready.firstOrder value, (assignment, outer)))

theorem scoreOn_measurable (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) :
    ENNRealMeasurable ready.firstOrder.space (scoreOn ready assignment outer item) :=
  finite_measurable ready.firstOrder (Hom.comp (interpret (b.score item) (ready.score item))
    (Space.pair (ofAtomic ready.firstOrder) (Hom.constant _ _ (assignment, outer))))

/-- Scores that ignore the assignment read the same at every assignment. -/
theorem scoreOn_ignore (ready : b.Ready) (ignores : b.ScoresIgnore ready)
    (first second : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    scoreOn ready first outer = scoreOn ready second outer :=
  funext fun item => funext fun _ => congrArg ENNReal.finite (ignores item _ first second outer)

/-- A key's local score is measurable in the entry. -/
theorem localScore_measurable {α : Type} {space : Space α} (keys : Fin n → Nat)
    {score : Fin n → α → ENNReal} (measurable : ∀ item, ENNRealMeasurable space (score item))
    (key : Nat) : ENNRealMeasurable space (Pi.localScore keys score key) :=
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
      ENNReal.mul (Pi.localScore (fun other => if other = item then away else keys other) score
        (keys item) value) (score item value) := by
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

/-- The body beneath an assignment reads the body at the key. -/
theorem body'_apply (ready : b.Ready) (key : Nat) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret b.body' (body'_interpretable ready) (key, (assignment, outer)) =
      interpret b.body ready.body (key, outer) :=
  interpret_rename_at _ ready.body _ _ _ _ fun boundVar => by cases boundVar <;> rfl

/-- A key's scored law on the carrier is the body's law with the local score of
the items' scores as its density. -/
theorem localScored_scoreOn (ready : b.Ready) (current : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat) :
    lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready) (key, (current, outer)))) =
      (lawMeasure .prob ready.firstOrder (interpret b.body ready.body (key, outer))).withDensity
        (Pi.localScore (ι := Nat) (fun item => current (item, ())) (scoreOn ready current outer) key) := by
  rw [localScored_lawMeasure ready current outer key, body'_apply ready]
  rfl

/-- A key's scored law depends only on which items are at the key. -/
@[trust_claim] theorem localScored_congr (ready : b.Ready) (ignores : b.ScoresIgnore ready)
    (bodyIgnores : b.BodyIgnoresKey ready) {first second : (space (Assignment n)).Carrier}
    {firstKey secondKey : Nat} (outer : (environment context).Carrier)
    (same : ∀ item, first (item, ()) = firstKey ↔ second (item, ()) = secondKey) :
    lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready) (firstKey, (first, outer)))) =
      lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready) (secondKey, (second, outer)))) := by
  rw [localScored_scoreOn ready first outer firstKey, localScored_scoreOn ready second outer secondKey,
    bodyIgnores firstKey secondKey outer]
  congr 1
  funext value
  refine Pi.massProduct_congr fun item _ => ?_
  have read := congrArg (fun scores => scores item value) (scoreOn_ignore ready ignores first second outer)
  rcases Classical.em (first (item, ()) = firstKey) with keyed | keyed
  · simp only [keyed, (same item).mp keyed, ↓reduceIte]
    exact read
  · have other : ¬second (item, ()) = secondKey := fun other => keyed ((same item).mpr other)
    simp only [keyed, other, ↓reduceIte]

/-- Moving an item off its key: the key's scored law is the others' scored law
there, weighted by the item's score. -/
@[trust_claim] theorem localScored_reassign (ready : b.Ready) (ignores : b.ScoresIgnore ready)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier)
    (item : Fin n) {away : Nat} (moved : away ≠ assignment (item, ())) :
    lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready)
          (assignment (item, ()), (assignment, outer)))) =
      (lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready)
          (assignment (item, ()), (reassign assignment item away, outer))))).withDensity
        (scoreOn ready assignment outer item) := by
  rw [localScored_scoreOn ready assignment outer, localScored_scoreOn ready (reassign assignment item away) outer,
    withDensity_withDensity _ (localScore_measurable _ (scoreOn_measurable ready _ outer) _)
      (scoreOn_measurable ready assignment outer item)]
  congr 1
  funext value
  exact (localScore_reassign (fun other => assignment (other, ())) _ item moved value).trans
    (congrArg (fun scores => ENNReal.mul (Pi.localScore _ scores _ value) _)
      (scoreOn_ignore ready ignores assignment (reassign assignment item away) outer))

/-- With no item at the key, the scored law there is the body's law. -/
theorem localScored_alone (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat) (empty : ∀ item, assignment (item, ()) ≠ key) :
    lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready) (key, (assignment, outer)))) =
      lawMeasure .prob ready.firstOrder (interpret b.body ready.body (key, outer)) := by
  rw [localScored_scoreOn ready assignment outer key]
  refine Eq.trans (congrArg (Measure.withDensity _) (funext fun value => ?_)) (withDensity_one _)
  refine (Pi.massProduct_congr fun item _ => ite_eq_right (empty item)).trans ?_
  generalize List.finRange n = items
  induction items with
  | nil => rfl
  | cons _ _ induction => exact (Pi.massProduct_cons _ _ _).trans ((ENNReal.one_mul _).trans induction)

/-- A probability law's measure on the carrier has mass one. -/
theorem lawMeasure_prob_univ {ty : Ty} (evidence : Semantics.FirstOrder ty)
    (law : (laws .prob (space ty)).Carrier) :
    lawMeasure .prob evidence law Set.univ = ENNReal.one := by
  rw [lawMeasure_eq]
  exact (Measure.map_apply _ _ _ evidence.space.univ).trans (SFinite.ofProbability_univ _)

/-- Where a scored law is a mass times a posterior, its total mass is the mass. -/
theorem mass_of_scored {ty : Ty} (evidence : Semantics.FirstOrder ty)
    {law : (laws .sfin (space ty)).Carrier} {mass : NNReal} {posterior : (laws .prob (space ty)).Carrier}
    (scored : Laws.embed .sfin (space ty) law =
      SFinite.scale (space ty) (ENNReal.finite mass, Laws.embed .prob (space ty) posterior)) :
    lawMeasure .sfin evidence (Laws.embed .sfin (space ty) law) Set.univ = ENNReal.finite mass := by
  rw [scored, lawMeasure_scale, smul_apply_measurable _ _ evidence.space.univ,
    lawMeasure_prob_univ, ENNReal.mul_one]

/-- The key's mass with the item is the others' mass there times the item's
score integrated against the others' posterior: its posterior predictive. -/
@[trust_claim] theorem mass_reassign (ready : b.Ready) (ignores : b.ScoresIgnore ready)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier)
    (item : Fin n) {away : Nat} (moved : away ≠ assignment (item, ()))
    (full : ∀ current : (space (Assignment n)).Carrier,
      Laws.embed .sfin (space result) (interpret b.localScored (localScored_interpretable ready)
          (assignment (item, ()), (current, outer))) =
        SFinite.scale (space result) (ENNReal.finite (interpret mass massI (assignment (item, ()), (current, outer))),
          Laws.embed .prob (space result) (interpret posterior posteriorI (assignment (item, ()), (current, outer))))) :
    ENNReal.finite (interpret mass massI (assignment (item, ()), (assignment, outer))) =
      ENNReal.mul (ENNReal.finite (interpret mass massI (assignment (item, ()), (reassign assignment item away, outer))))
        (lintegral (lawMeasure .prob ready.firstOrder
            (interpret posterior posteriorI (assignment (item, ()), (reassign assignment item away, outer))))
          (scoreOn ready assignment outer item)) := by
  rw [← mass_of_scored ready.firstOrder (full assignment), localScored_reassign ready ignores assignment outer item moved,
    full, lawMeasure_scale, withDensity_apply _ _ ready.firstOrder.space.univ, restrict_univ,
    lintegral_smul_measure]

end MemoBlock

end RePPL.Ch.HigherOrder
