module

public import Probability.Measure.Real.Affine
public import Probability.Measure.StandardBorel.Countable
public import Probability.Measure.Real.Lebesgue
public import Probability.Real.Basis
public import Probability.Real.Grind.Basic
import Probability.Real.Grind

/-!
# Vitali sets

Two reals are related when they differ by a rational. The Vitali set holds, for
each class that meets `[0, 1]`, one chosen member of `[0, 1]`. The chooser reads
only the class as a set, so related reals choose the same member.

Let a σ-algebra on the reals contain `[0, 1]` and be closed under rational
translations, and let a measure on it be invariant under rational translations,
with `0 < μ [0, 1] < ∞`. Then the Vitali set is not measurable
(`vitali_not_measurable`):

- Its translates by every rational, repetitions allowed, cover `[0, 1]`. A null
  Vitali set would make `[0, 1]` null by countable subadditivity.
- Its translates by the distinct rationals `1 / (n + 1)` of
  `StandardBorel.naturalCode` are pairwise disjoint and lie in `[0, 2]`, which
  two translates of `[0, 1]` cover. A Vitali set of positive mass would give
  `[0, 2]` infinite mass.

So no rationally invariant measure on all subsets of the reals gives `[0, 1]`
finite positive mass (`no_invariant_measure`), and the Vitali set is not Borel
(`vitali_not_borel`).
-/

set_option autoImplicit false

namespace Probability.Measure.Real.Vitali

public section

open Probability.Real (ENNReal)
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind (selection)

/-- The translate `set + shift`. -/
@[expose] def translate (shift : Carrier) (set : Set Carrier) : Set Carrier :=
  fun value => set (Dedekind.sub value shift)

/-- Two reals are related when they differ by a rational. -/
@[expose] def Related (left right : Carrier) : Prop :=
  ∃ shift : Rat, right = Dedekind.add (selection.ofRat shift) left

/-- A member of `[0, 1]` chosen from a set of reals, when it has one. -/
@[expose] noncomputable def choose (members : Set Carrier) : Carrier :=
  open Classical in
  if found : ∃ value, unitSet value ∧ members value then Classical.choose found
  else Dedekind.zero

/-- The Vitali set: the chosen members of the classes that meet `[0, 1]`. -/
@[expose] noncomputable def vitali : Set Carrier :=
  fun value => unitSet value ∧ choose (Related value) = value

theorem related_refl (value : Carrier) : Related value value :=
  Exists.intro 0 (by rw [Dedekind.ofRat_zero]; real_grind)

theorem related_symm {left right : Carrier} (related : Related left right) :
    Related right left := by
  obtain ⟨shift, rfl⟩ := related
  exact Exists.intro (-shift) (by rw [Dedekind.ofRat_neg]; real_grind)

theorem related_trans {left middle right : Carrier} (first : Related left middle)
    (second : Related middle right) : Related left right := by
  obtain ⟨shift, rfl⟩ := first
  obtain ⟨shift', rfl⟩ := second
  exact Exists.intro (shift' + shift) (by rw [Dedekind.ofRat_add]; real_grind)

/-- Related reals have the same class. -/
theorem related_class {left right : Carrier} (related : Related left right) :
    Related left = Related right :=
  funext fun _ => propext
    ⟨fun reached => related_trans (related_symm related) reached,
      fun reached => related_trans related reached⟩

/-- A real in `[0, 1]` has a chosen member of its class, in `[0, 1]`. -/
theorem choose_spec {value : Carrier} (member : unitSet value) :
    unitSet (choose (Related value)) ∧ Related value (choose (Related value)) := by
  classical
  have found : ∃ other, unitSet other ∧ Related value other := ⟨value, member, related_refl value⟩
  unfold choose
  rw [dite_eq_left found]
  exact Classical.choose_spec found

/-- The chosen member of a class meeting `[0, 1]` lies in the Vitali set. -/
theorem vitali_choose {value : Carrier} (member : unitSet value) :
    vitali (choose (Related value)) := by
  obtain ⟨inside, related⟩ := choose_spec member
  refine And.intro inside ?_
  rw [← related_class related]

/-- The Vitali set meets each class at most once. -/
theorem vitali_unique {left right : Carrier} (leftMember : vitali left)
    (rightMember : vitali right) (related : Related left right) : left = right :=
  calc left = choose (Related left) := leftMember.2.symm
    _ = choose (Related right) := by rw [related_class related]
    _ = right := rightMember.2

/-- Translates of the Vitali set by distinct rationals are disjoint. -/
theorem translate_disjoint {first second : Rat} {value : Carrier}
    (firstMember : translate (selection.ofRat first) vitali value)
    (secondMember : translate (selection.ofRat second) vitali value) : first = second := by
  have related : Related (Dedekind.sub value (selection.ofRat first))
      (Dedekind.sub value (selection.ofRat second)) :=
    Exists.intro (first - second) (by rw [Dedekind.ofRat_sub]; real_grind)
  have equal := vitali_unique (left := Dedekind.sub value (selection.ofRat first))
    (right := Dedekind.sub value (selection.ofRat second)) firstMember secondMember related
  apply Dedekind.ofRat_injective
  real_grind

/-- A rational behind each element of the rational basis. -/
private noncomputable def basisCode (index : Nat) : Rat :=
  open Classical in
  if found : ∃ shift, Dedekind.rationalBasis index = selection.ofRat shift then
    Classical.choose found
  else 0

private theorem basisCode_eq {index : Nat} {shift : Rat}
    (basis : Dedekind.rationalBasis index = selection.ofRat shift) : basisCode index = shift := by
  have found : ∃ shift, Dedekind.rationalBasis index = selection.ofRat shift := ⟨shift, basis⟩
  unfold basisCode
  rw [dite_eq_left found]
  exact Dedekind.ofRat_injective ((Classical.choose_spec found).symm.trans basis)

/-- The translates of the Vitali set by every rational cover `[0, 1]`. -/
private theorem unit_covered {value : Carrier} (member : unitSet value) :
    ∃ index, translate (selection.ofRat (basisCode index)) vitali value := by
  obtain ⟨_, shift, equal⟩ := choose_spec member
  obtain ⟨index, basis⟩ := Dedekind.exists_rationalBasis (-shift)
  refine ⟨index, ?_⟩
  have same : Dedekind.sub value (selection.ofRat (basisCode index)) =
      choose (Related value) := by
    rw [basisCode_eq basis, Dedekind.ofRat_neg]
    real_grind
  show vitali (Dedekind.sub value (selection.ofRat (basisCode index)))
  rw [same]
  exact vitali_choose member

/-- The rational shift `1 / (n + 1)` behind `StandardBorel.naturalCode`. -/
private def reciprocal (index : Nat) : Rat :=
  (Nat.succ index : Rat)⁻¹

/-- A translate of the Vitali set by a reciprocal shift lies in `[0, 2]`, inside
`[0, 1]` and its translate by one. -/
private theorem translate_reciprocal_subset (index : Nat) :
    Set.Subset (translate (selection.ofRat (reciprocal index)) vitali)
      (Set.union unitSet (translate (selection.ofRat 1) unitSet)) := by
  intro value member
  have bounds : unitSet (selection.ofRat (reciprocal index)) :=
    (congrArg unitSet (StandardBorel.naturalCode_val index)).mp
      (StandardBorel.naturalCode index).property
  obtain ⟨lower, upper⟩ := bounds
  obtain ⟨⟨low, high⟩, _⟩ := member
  by_cases small : Dedekind.le value Dedekind.one
  · exact Or.inl (show Dedekind.le Dedekind.zero value ∧ Dedekind.le value Dedekind.one from
      ⟨by real_grind, small⟩)
  · exact Or.inr (show Dedekind.le Dedekind.zero (Dedekind.sub value (selection.ofRat 1)) ∧
        Dedekind.le (Dedekind.sub value (selection.ofRat 1)) Dedekind.one from
      ⟨by real_grind, by real_grind⟩)

/-- No σ-algebra containing `[0, 1]` and closed under rational translations
carries a rationally invariant measure with `0 < μ [0, 1] < ∞` and the Vitali
set. -/
theorem vitali_not_measurable (space : Probability.Measure.Space Carrier)
    (measure : Measure space) (unitMeasurable : space.Measurable unitSet)
    (closed : ∀ (shift : Rat) {set : Set Carrier}, space.Measurable set →
      space.Measurable (translate (selection.ofRat shift) set))
    (invariant : ∀ (shift : Rat) {set : Set Carrier}, space.Measurable set →
      measure (translate (selection.ofRat shift) set) = measure set)
    (positive : ENNReal.lt ENNReal.zero (measure unitSet))
    (finite : ENNReal.Finite (measure unitSet)) : ¬ space.Measurable vitali := by
  intro measurable
  by_cases null : measure vitali = ENNReal.zero
  · apply ENNReal.zero_lt_iff_ne_zero.mp positive
    have each : ∀ index,
        measure (translate (selection.ofRat (basisCode index)) vitali) = ENNReal.zero :=
      fun index => (invariant (basisCode index) measurable).trans null
    have total : ENNReal.tsum (fun index =>
        measure (translate (selection.ofRat (basisCode index)) vitali)) = ENNReal.zero :=
      (ENNReal.tsum_congr each).trans ENNReal.tsum_zero
    have covered : Set.Subset unitSet
        (Set.iUnion fun index => translate (selection.ofRat (basisCode index)) vitali) := by
      intro value member
      exact unit_covered member
    have bound := ENNReal.le_trans (measure.mono covered) (measure.iUnion_le _)
    rw [total] at bound
    exact ENNReal.le_zero_iff.mp bound
  · have injective : Function.Injective reciprocal := fun first second equal =>
      StandardBorel.naturalCode_injective (Subtype.ext ((StandardBorel.naturalCode_val first).trans
        ((congrArg selection.ofRat equal).trans (StandardBorel.naturalCode_val second).symm)))
    have disjoint : Set.PairwiseDisjoint fun index =>
        translate (selection.ofRat (reciprocal index)) vitali := by
      intro first second distinct value firstMember secondMember
      exact distinct (injective (translate_disjoint firstMember secondMember))
    have each : ∀ index,
        measure (translate (selection.ofRat (reciprocal index)) vitali) = measure vitali :=
      fun index => invariant (reciprocal index) measurable
    have union : measure (Set.iUnion fun index =>
        translate (selection.ofRat (reciprocal index)) vitali) = ENNReal.top :=
      ((measure.iUnion_disjoint _ (fun index => closed (reciprocal index) measurable)
        disjoint).trans (ENNReal.tsum_congr each)).trans (ENNReal.tsum_const_of_ne_zero null)
    have covered : Set.Subset
        (Set.iUnion fun index => translate (selection.ofRat (reciprocal index)) vitali)
        (Set.union unitSet (translate (selection.ofRat 1) unitSet)) := by
      intro value member
      obtain ⟨index, inside⟩ := member
      exact translate_reciprocal_subset index inside
    have bounded := ENNReal.le_trans (measure.mono covered) (measure.union_le _ _)
    rw [invariant 1 unitMeasurable, union, ENNReal.top_le_iff] at bounded
    exact ENNReal.finite_iff_ne_top.mp (ENNReal.add_finite finite finite) bounded

/-- No rationally invariant measure on all subsets of the reals gives `[0, 1]`
finite positive mass. -/
theorem no_invariant_measure :
    ¬ ∃ measure : Measure (Probability.Measure.Space.discrete Carrier),
      (∀ (shift : Rat) (set : Set Carrier),
        measure (translate (selection.ofRat shift) set) = measure set) ∧
      ENNReal.lt ENNReal.zero (measure unitSet) ∧ ENNReal.Finite (measure unitSet) := by
  rintro ⟨measure, invariant, positive, finite⟩
  exact vitali_not_measurable _ measure True.intro (fun _ {_} _ => True.intro)
    (fun shift {set} _ => invariant shift set) positive finite True.intro

/-- The translate by `shift` is the preimage under adding `-shift`. -/
theorem translate_eq_preimage (shift : Carrier) (set : Set Carrier) :
    translate shift set = Set.preimage (Dedekind.add (Dedekind.neg shift)) set := by
  funext value
  show set (Dedekind.sub value shift) = set (Dedekind.add (Dedekind.neg shift) value)
  congr 1
  real_grind

/-- The Vitali set is not Borel. -/
theorem vitali_not_borel : ¬ borel.Measurable vitali := by
  apply vitali_not_measurable borel volume (measurable_icc _ _)
  · intro shift set measurable
    rw [translate_eq_preimage]
    exact translate_measurable _ measurable
  · intro shift set measurable
    rw [translate_eq_preimage, ← Measure.map_apply volume _ (translate_measurable _) measurable,
      map_volume_translate]
  · rw [volume_icc_zero_one]
    exact ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero
  · rw [volume_icc_zero_one]
    exact True.intro

end

end Probability.Measure.Real.Vitali
