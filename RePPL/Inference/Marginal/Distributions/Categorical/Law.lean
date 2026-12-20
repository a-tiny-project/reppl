module

public import RePPL.Distributions.Categorical.Runtime.Code

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Categorical.Law

open Probability Probability.Measure Probability.Real Probability.Analysis
open RePPL.Distributions.Categorical.Runtime.Code (law readAt total)

noncomputable def readsOf (weights : List NNReal) : List NNReal := by
  classical
  exact if weights = [] then [NNReal.one]
    else if total weights = NNReal.zero then weights.map fun _ => NNReal.one else weights

noncomputable def readOf (weights : List NNReal) (position : Nat) : NNReal :=
  (readsOf weights).getD position NNReal.zero

noncomputable def movedOf (weights : List NNReal) (table : Nat → NNReal) : List NNReal :=
  (List.range (readsOf weights).length).map fun position =>
    NNReal.mul (readOf weights position) (table position)

theorem range_getD {α : Type} (values : List α) (fallback : α) :
    (List.range values.length).map (fun position => values.getD position fallback) = values := by
  apply List.ext_getElem
  · simp
  · intro position within _
    simp [List.getElem?_eq_getElem (by simpa using within)]

theorem total_eq (values : List NNReal) :
    total values = NNReal.additiveLaws.listSum
      ((List.range values.length).map fun position => values.getD position NNReal.zero) := by
  rw [range_getD]
  rfl

theorem readsOf_ne_nil (weights : List NNReal) : readsOf weights ≠ [] := by
  unfold readsOf
  split
  · simp
  · next nonempty =>
    split
    · simpa using nonempty
    · exact nonempty

theorem readsOf_length {weights : List NNReal} (nonempty : weights ≠ []) :
    (readsOf weights).length = weights.length := by
  unfold readsOf
  rw [ite_eq_right nonempty]
  split <;> simp

theorem readOf_eq {weights : List NNReal} (nonempty : weights ≠ []) {position : Nat}
    (within : position < weights.length) : readOf weights position = readAt weights position := by
  unfold readOf readsOf readAt
  rw [ite_eq_right nonempty]
  split <;> simp [within]

theorem movedOf_nil (table : Nat → NNReal) :
    movedOf [] table = [NNReal.mul NNReal.one (table 0)] := by
  simp [movedOf, readOf, readsOf]

theorem movedOf_length (weights : List NNReal) (table : Nat → NNReal) :
    (movedOf weights table).length = (readsOf weights).length := by
  simp [movedOf]

theorem movedOf_getD (weights : List NNReal) (table : Nat → NNReal) {position : Nat}
    (within : position < (readsOf weights).length) :
    (movedOf weights table).getD position NNReal.zero =
      NNReal.mul (readOf weights position) (table position) := by
  simp [movedOf, within]

theorem categorical_congr {ι : Type} (categories : List ι) {first second : ι → NNReal}
    (agree : ∀ category, category ∈ categories → first category = second category) :
    categorical categories first = categorical categories second := by
  unfold categorical categoricalShare
  rw [NNReal.additiveLaws.listSum_map_congr categories agree]
  exact congrArg Measure.listSum (List.map_congr_left fun category member => by
    rw [agree category member])

theorem categorical_singleton {ι : Type} (category : ι) {weights : ι → NNReal}
    (nonzero : weights category ≠ NNReal.zero) :
    categorical [category] weights = Measure.dirac (Space.discrete ι) category := by
  apply Measure.ext
  intro set measurable
  rw [categorical_apply]
  have share : categoricalShare [category] weights category = ENNReal.one := by
    unfold categoricalShare
    show ENNReal.finite (NNReal.div (weights category)
      (NNReal.add (weights category) NNReal.zero)) = _
    rw [NNReal.add_zero, NNReal.div_self nonzero]
    rfl
  show ENNReal.add (ENNReal.mul (categoricalShare [category] weights category) _) ENNReal.zero = _
  rw [share, ENNReal.one_mul, ENNReal.add_zero]

theorem law_eq (weights : List NNReal) :
    law weights = categorical (List.range (readsOf weights).length) (readOf weights) := by
  classical
  by_cases empty : weights = []
  · subst empty
    have reads : readsOf [] = [NNReal.one] := by simp [readsOf]
    unfold law
    rw [ite_eq_left rfl]
    simp only [reads, List.length_singleton, List.range_one]
    refine (categorical_singleton 0 ?_).symm
    rw [show readOf [] 0 = NNReal.one by simp [readOf, reads]]
    exact NNReal.one_ne_zero
  · unfold law
    rw [ite_eq_right empty, readsOf_length empty]
    apply categorical_congr
    intro position member
    exact (readOf_eq empty (List.mem_range.mp member)).symm

theorem readsOf_total_ne_zero (weights : List NNReal) : total (readsOf weights) ≠ NNReal.zero := by
  classical
  by_cases empty : weights = []
  · subst empty
    rw [show readsOf [] = [NNReal.one] by simp [readsOf]]
    intro zero
    exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp zero).1
  · by_cases zero : total weights = NNReal.zero
    · obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil empty
      rw [show readsOf (first :: rest) = NNReal.one :: rest.map (fun _ => NNReal.one) by
        simp [readsOf, zero]]
      intro sum
      exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp sum).1
    · rw [show readsOf weights = weights by simp [readsOf, empty, zero]]
      exact zero

theorem law_isProbability (weights : List NNReal) : Measure.IsProbability (law weights) := by
  rw [law_eq]
  have positive := readsOf_total_ne_zero weights
  rw [total_eq] at positive
  exact categorical_isProbability _ positive

theorem listSum_terms_zero {ι : Type} (categories : List ι) (values : ι → NNReal)
    (zero : NNReal.additiveLaws.listSum (categories.map values) = NNReal.zero) :
    ∀ category, category ∈ categories → values category = NNReal.zero := by
  induction categories with
  | nil => intro _ member; cases member
  | cons first rest induction =>
    have split := NNReal.add_eq_zero_iff.mp zero
    intro category member
    cases List.mem_cons.mp member with
    | inl same => subst same; exact split.1
    | inr later => exact induction split.2 category later

theorem law_withDensity (weights : List NNReal) (table : Nat → NNReal) :
    (law weights).withDensity (fun position => ENNReal.finite (table position)) =
      Measure.smul (ENNReal.finite (NNReal.div (total (movedOf weights table)) (total (readsOf weights))))
        (law (movedOf weights table)) := by
  classical
  have movedTotal : total (movedOf weights table) =
      NNReal.additiveLaws.listSum ((List.range (readsOf weights).length).map fun position =>
        NNReal.mul (readOf weights position) (table position)) := rfl
  have readsTotal : total (readsOf weights) =
      NNReal.additiveLaws.listSum ((List.range (readsOf weights).length).map (readOf weights)) :=
    total_eq _
  by_cases zero : total (movedOf weights table) = NNReal.zero
  · rw [zero, NNReal.zero_div]
    show _ = Measure.smul ENNReal.zero _
    rw [Measure.zero_smul, law_eq]
    have terms := listSum_terms_zero _ _ (movedTotal ▸ zero)
    apply Measure.ext
    intro set measurable
    rw [Measure.withDensity_apply _ _ measurable, ← lintegral_indicator _ _ measurable,
      lintegral_categorical, Measure.zero_apply]
    apply ENNReal.additiveLaws.listSum_map_eq_zero
    intro position member
    cases (NNReal.mul_eq_zero_iff).mp (terms position member) with
    | inl readZero =>
      have share : categoricalShare (List.range (readsOf weights).length) (readOf weights) position =
          ENNReal.zero := by
        unfold categoricalShare
        rw [readZero, NNReal.zero_div]
        rfl
      rw [share, ENNReal.zero_mul]
    | inr tableZero =>
      by_cases inside : set position
      · rw [ennrealIndicator_of_mem inside, tableZero]
        exact ENNReal.mul_zero _
      · rw [ennrealIndicator_of_not_mem inside]
        exact ENNReal.mul_zero _
  · have positive : NNReal.additiveLaws.listSum ((List.range (readsOf weights).length).map
        fun position => NNReal.mul (readOf weights position) (table position)) ≠ NNReal.zero :=
      movedTotal ▸ zero
    rw [law_eq, withDensity_categorical _ _ _ positive, ← movedTotal, ← readsTotal]
    congr 1
    have movedReads : readsOf (movedOf weights table) = movedOf weights table := by
      unfold readsOf
      rw [ite_eq_right (by
        intro empty
        have length := congrArg List.length empty
        rw [movedOf_length] at length
        exact readsOf_ne_nil weights (List.eq_nil_of_length_eq_zero length)), ite_eq_right zero]
    rw [law_eq, show (readsOf (movedOf weights table)).length = (readsOf weights).length by
      rw [movedReads, movedOf_length]]
    apply categorical_congr
    intro position member
    unfold readOf
    rw [movedReads, movedOf_getD _ _ (List.mem_range.mp member)]
    rfl

end RePPL.Inference.Marginal.Distributions.Categorical.Law
