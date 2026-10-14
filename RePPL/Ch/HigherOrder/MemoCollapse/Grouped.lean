import RePPL.Ch.HigherOrder.MemoCollapse.PerKey
import Problib.Measure.Integral.Density.Algebra
import Problib.Measure.Integral.Density.Change
import Problib.Measure.Integral.Lebesgue.Algebra
import Problib.Measure.Integral.Lebesgue.Measure

set_option autoImplicit false

/-!
# The grouped fold of a read view

A grouped fold walks a read view's atoms once, keeping one statistic per key
and the evidence so far. Each atom updates the statistic at its key and
multiplies in its evidence there. The per-key contract is sequential: the
posterior at a statistic, weighted by one atom's likelihood, is the atom's
evidence times the posterior at the updated statistic.

At one key the contract folds along the key's atoms (`key_law`): the posterior
at the starting statistic, weighted by the key's atoms' likelihoods, is the
key's evidence times the posterior at its final statistic. The fold's evidence
is the product of the used keys' evidence (`groupedFold_evidence`), so
`read_view_per_key` gives the whole table (`grouped_law`): the table drawn from
the posteriors at the starting statistics, weighted by the atoms' likelihoods,
is the fold's evidence times the table drawn from the posteriors at the fold's
statistics. The atoms are a host list, the empty list included.

The fold is `List.foldr`, the order of a Church `listFold`: the last atom is
folded first.
-/

namespace RePPL.Ch.HigherOrder.PerKey

open Problib Problib.Real Problib.Measure Problib.Measure.Measure Problib.Measure.Pi

universe u v w s

variable {ι : Type u} {α : Type v} {β : Type w} {S : Type s} {space : Space α}

/-- A density of a density is the density of their product. -/
theorem withDensity_withDensity (measure : Measure space) {first second : α → ENNReal}
    (firstMeasurable : ENNRealMeasurable space first) (secondMeasurable : ENNRealMeasurable space second) :
    (measure.withDensity first).withDensity second =
      measure.withDensity fun value => ENNReal.mul (first value) (second value) := by
  apply Measure.ext
  intro set measurable
  have inside := ENNRealMeasurable.indicator measurable secondMeasurable
  rw [Measure.withDensity_apply _ _ measurable, Measure.withDensity_apply _ _ measurable,
    ← lintegral_indicator _ _ measurable, ← lintegral_indicator _ _ measurable,
    lintegral_withDensity _ firstMeasurable inside]
  refine lintegral_congr _ fun value => ?_
  by_cases held : set value
  · rw [ennrealIndicator_of_mem held, ennrealIndicator_of_mem held]
  · rw [ennrealIndicator_of_not_mem held, ennrealIndicator_of_not_mem held, ENNReal.mul_zero]

/-- A density of a scaled measure is the scaled density. -/
theorem smul_then_withDensity (measure : Measure space) (factor : ENNReal) (density : α → ENNReal) :
    (Measure.smul factor measure).withDensity density = Measure.smul factor (measure.withDensity density) := by
  apply Measure.ext
  intro set measurable
  rw [Measure.withDensity_apply _ _ measurable, smul_apply_measurable _ _ measurable,
    Measure.withDensity_apply _ _ measurable, ← lintegral_indicator _ _ measurable,
    ← lintegral_indicator _ _ measurable, lintegral_smul_measure]

variable [DecidableEq ι]

/-- One atom's step: update the statistic at the atom's key and multiply in
the atom's evidence there. -/
noncomputable def groupedStep (keyOf : β → ι) (update : S → β → S) (evidence : S → β → NNReal) (atom : β)
    (current : (ι → S) × ENNReal) : (ι → S) × ENNReal :=
  (fun key => if key = keyOf atom then update (current.1 key) atom else current.1 key,
    ENNReal.mul (ENNReal.finite (evidence (current.1 (keyOf atom)) atom)) current.2)

/-- The grouped fold over the atoms from the statistics `start`. -/
noncomputable def groupedFold (keyOf : β → ι) (update : S → β → S) (evidence : S → β → NNReal) (atoms : List β)
    (start : ι → S) : (ι → S) × ENNReal :=
  atoms.foldr (groupedStep keyOf update evidence) (start, ENNReal.one)

/-- The fold at one key: its statistic and its evidence. -/
noncomputable def keyFold (keyOf : β → ι) (update : S → β → S) (evidence : S → β → NNReal) (atoms : List β)
    (start : S) (key : ι) : S × ENNReal :=
  atoms.foldr (fun atom current => if key = keyOf atom then
      (update current.1 atom, ENNReal.mul (ENNReal.finite (evidence current.1 atom)) current.2) else current)
    (start, ENNReal.one)

variable {keyOf : β → ι} {update : S → β → S} {evidence : S → β → NNReal}

/-- The grouped fold's statistic at a key is the key's own fold. -/
theorem groupedFold_statistic (atoms : List β) (start : ι → S) (key : ι) :
    (groupedFold keyOf update evidence atoms start).1 key =
      (keyFold keyOf update evidence atoms (start key) key).1 := by
  induction atoms with
  | nil => rfl
  | cons atom rest induction =>
      change (if key = keyOf atom then update ((groupedFold keyOf update evidence rest start).1 key) atom
          else (groupedFold keyOf update evidence rest start).1 key) =
        (if key = keyOf atom then _ else keyFold keyOf update evidence rest (start key) key).1
      by_cases same : key = keyOf atom
      · rw [ite_eq_left same, ite_eq_left same, induction]
        rfl
      · rw [ite_eq_right same, ite_eq_right same, induction]

/-- A key no atom reads keeps its statistic and has evidence one. -/
theorem keyFold_unused {atoms : List β} (start : S) {key : ι} (unused : key ∉ atoms.map keyOf) :
    keyFold keyOf update evidence atoms start key = (start, ENNReal.one) := by
  induction atoms with
  | nil => rfl
  | cons atom rest induction =>
      have different : key ≠ keyOf atom := fun same => unused (by rw [same]; exact List.Mem.head _)
      change (if key = keyOf atom then _ else keyFold keyOf update evidence rest start key) = _
      rw [ite_eq_right different]
      exact induction fun member => unused (List.Mem.tail _ member)

theorem keyFold_finite (atoms : List β) (start : S) (key : ι) :
    ENNReal.Finite (keyFold keyOf update evidence atoms start key).2 := by
  induction atoms with
  | nil => exact True.intro
  | cons atom rest induction =>
      change ENNReal.Finite (if key = keyOf atom then _ else keyFold keyOf update evidence rest start key).2
      by_cases same : key = keyOf atom
      · rw [ite_eq_left same]
        exact ENNReal.mul_finite True.intro induction
      · rw [ite_eq_right same]
        exact induction

/-- The grouped fold's evidence is the product of the evidence of the keys it
reads, counted over any list of distinct keys holding them. -/
theorem groupedFold_evidence_over (atoms : List β) (start : ι → S) {keys : List ι} (distinctKeys : keys.Nodup)
    (holds : ∀ key ∈ atoms.map keyOf, key ∈ keys) :
    (groupedFold keyOf update evidence atoms start).2 =
      massProduct keys fun key => (keyFold keyOf update evidence atoms (start key) key).2 := by
  induction atoms with
  | nil => exact (massProduct_one keys).symm
  | cons atom rest induction =>
      have restHolds : ∀ key ∈ rest.map keyOf, key ∈ keys := fun key member => holds key (List.Mem.tail _ member)
      have split : ∀ key, (keyFold keyOf update evidence (atom :: rest) (start key) key).2 =
          ENNReal.mul (if key = keyOf atom then ENNReal.finite (evidence
              (keyFold keyOf update evidence rest (start key) key).1 atom) else ENNReal.one)
            (keyFold keyOf update evidence rest (start key) key).2 := by
        intro key
        change (if key = keyOf atom then _ else keyFold keyOf update evidence rest (start key) key).2 = _
        by_cases same : key = keyOf atom
        · rw [ite_eq_left same, ite_eq_left same]
          rfl
        · rw [ite_eq_right same, ite_eq_right same, ENNReal.one_mul]
      change ENNReal.mul (ENNReal.finite (evidence ((groupedFold keyOf update evidence rest start).1 (keyOf atom))
          atom)) (groupedFold keyOf update evidence rest start).2 = _
      rw [massProduct_congr fun key _ => split key, massProduct_mul, ← induction restHolds,
        groupedFold_statistic]
      congr 1
      refine Eq.symm ((massProduct_inside distinctKeys (List.nodup_cons.mpr ⟨(by simp),
        List.nodup_nil⟩) (fun key member => by
          rw [List.mem_singleton.mp member]; exact holds _ (List.Mem.head _))
        fun key _ outside => ite_eq_right fun same => outside (by rw [same]; exact List.Mem.head _)).trans ?_)
      rw [massProduct_cons, massProduct_nil, ite_eq_left rfl, ENNReal.mul_one]

/-- At one key the sequential contract folds along the key's atoms: the
posterior at the starting statistic, weighted by the likelihoods of the
key's atoms, is the key's evidence times the posterior at its final
statistic. -/
@[trust_claim] theorem key_law {posterior : S → Measure space} {score : β → α → ENNReal}
    (scoreMeasurable : ∀ atom, ENNRealMeasurable space (score atom))
    (contract : ∀ statistic atom, (posterior statistic).withDensity (score atom) =
      Measure.smul (ENNReal.finite (evidence statistic atom)) (posterior (update statistic atom)))
    (atoms : List β) (start : S) (key : ι) :
    (posterior start).withDensity (keyScore atoms keyOf score key) =
      Measure.smul (keyFold keyOf update evidence atoms start key).2
        (posterior (keyFold keyOf update evidence atoms start key).1) := by
  induction atoms with
  | nil =>
      change _ = Measure.smul ENNReal.one (posterior start)
      rw [show keyScore [] keyOf score key = fun _ => ENNReal.one from funext fun _ => massProduct_nil _,
        withDensity_one]
      apply Measure.ext
      intro set measurable
      rw [smul_apply_measurable _ _ measurable, ENNReal.one_mul]
  | cons atom rest induction =>
      have restMeasurable := keyScore_measurable (atoms := rest) (keyOf := keyOf)
        (fun other _ => scoreMeasurable other) key
      rw [show keyScore (atom :: rest) keyOf score key = fun value =>
          ENNReal.mul (if keyOf atom = key then score atom value else ENNReal.one)
            (keyScore rest keyOf score key value) from funext fun _ => massProduct_cons _ _ _]
      change _ =
        Measure.smul (if key = keyOf atom then _ else keyFold keyOf update evidence rest start key).2
          (posterior (if key = keyOf atom then _ else keyFold keyOf update evidence rest start key).1)
      by_cases same : key = keyOf atom
      · rw [ite_eq_left same]
        have flipped : keyOf atom = key := same.symm
        simp only [flipped, ite_true]
        calc (posterior start).withDensity (fun value =>
              ENNReal.mul (score atom value) (keyScore rest keyOf score key value))
            = ((posterior start).withDensity (keyScore rest keyOf score key)).withDensity (score atom) := by
              rw [withDensity_withDensity _ restMeasurable (scoreMeasurable atom)]
              congr 1
              funext value
              exact ENNReal.mul_comm _ _
          _ = _ := by
              rw [induction, smul_then_withDensity, contract, smul_smul]
              exact congrArg (fun factor => Measure.smul factor _) (ENNReal.mul_comm _ _)
      · have flipped : keyOf atom ≠ key := fun equal => same equal.symm
        rw [ite_eq_right same]
        simp only [flipped, ite_false, ENNReal.one_mul]
        exact induction

/-- The grouped fold's law. The table drawn from the posteriors at the starting
statistics, weighted by the atoms' likelihoods, is the fold's evidence times
the table drawn from the posteriors at the fold's statistics, when each atom's
likelihood updates the posterior at its key. -/
@[trust_claim] theorem grouped_law {posterior : S → Measure space} {start : ι → S}
    {measure : Measure (Space.pi fun _ : ι => space)}
    (product : IsProduct measure fun key => posterior (start key))
    {score : β → α → ENNReal} (scoreMeasurable : ∀ atom, ENNRealMeasurable space (score atom))
    (contract : ∀ statistic atom, (posterior statistic).withDensity (score atom) =
      Measure.smul (ENNReal.finite (evidence statistic atom)) (posterior (update statistic atom)))
    (atoms : List β) {table : Measure (Space.pi fun _ : ι => space)}
    (tableProduct : IsProduct table fun key => posterior ((groupedFold keyOf update evidence atoms start).1 key)) :
    measure.withDensity (fun point => massProduct atoms fun atom => score atom (point (keyOf atom))) =
      Measure.smul (groupedFold keyOf update evidence atoms start).2 table := by
  have laws : posteriorLaws atoms keyOf (fun key => posterior (start key))
      (fun key => posterior ((groupedFold keyOf update evidence atoms start).1 key)) =
        fun key => posterior ((groupedFold keyOf update evidence atoms start).1 key) := by
    funext key
    unfold posteriorLaws
    by_cases used : key ∈ atoms.map keyOf
    · exact ite_eq_left used
    · rw [ite_eq_right used, groupedFold_statistic, keyFold_unused _ used]
  refine (read_view_per_key product atoms keyOf (fun atom _ => scoreMeasurable atom)
    (mass := fun key => (keyFold keyOf update evidence atoms (start key) key).2)
    (fun key _ => keyFold_finite atoms (start key) key)
    (posteriors := fun key => posterior ((groupedFold keyOf update evidence atoms start).1 key))
    (fun key _ => (key_law scoreMeasurable contract atoms (start key) key).trans (by rw [groupedFold_statistic]))
    (by rw [laws]; exact tableProduct)).trans ?_
  exact congrArg (fun factor => Measure.smul factor table)
    (groupedFold_evidence_over (keys := used atoms keyOf) atoms start (nodup_distinct _)
      fun key member => mem_distinct.mpr member).symm

end RePPL.Ch.HigherOrder.PerKey
