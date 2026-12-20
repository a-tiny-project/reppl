module

public import Probability.Measure.Additive.Map
public import Probability.Measure.AlmostEverywhere.Basic

set_option autoImplicit false

/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl

Adapted from Mathlib/MeasureTheory/Measure/Dirac/Def.lean at commit
15fe1e4eb92a37c66db923a0fa96596d7b504a35.
-/

namespace Probability.Measure

open Probability.Real

universe u v

namespace Measure

variable {α : Type u} {β : Type v}
  {source : Space α} {target : Space β}

attribute [local instance] Classical.propDecidable

/-- A point mass (`δ x`) representing complete certainty at a single outcome
`point`, assigning probability `1` to every event containing `point` and `0` to
every event excluding it.

On measurable sets `A`, `dirac space point A` equals `ENNReal.one` when
`point ∈ A` and `ENNReal.zero` otherwise. Its canonical outer envelope is used
away from measurable sets. -/
@[expose] public noncomputable def dirac
    (space : Space α) (point : α) : Measure space := by
  classical
  exact {
    content := fun set _ =>
      if set point then ENNReal.one else ENNReal.zero
    empty := by simp [Set.empty]
    content_iUnion_disjoint := by
      intro sets _ pairwise
      by_cases member : Set.iUnion sets point
      · rcases member with ⟨index, indexMember⟩
        have zeroAway : ∀ current, current ≠ index →
            (if sets current point then ENNReal.one else ENNReal.zero) =
              ENNReal.zero := by
          intro current different
          apply ite_eq_right
          intro currentMember
          exact pairwise current index different currentMember indexMember
        rw [ite_eq_left ⟨index, indexMember⟩,
          ENNReal.tsum_eq_of_at_most_one_nonzero
            (fun current =>
              if sets current point then ENNReal.one else ENNReal.zero)
            index zeroAway,
          ite_eq_left indexMember]
      · have allZero : ∀ index,
            (if sets index point then ENNReal.one else ENNReal.zero) =
              ENNReal.zero := by
          intro index
          apply ite_eq_right
          exact fun indexMember => member ⟨index, indexMember⟩
        rw [ite_eq_right member, ENNReal.tsum_eq_zero_iff.mpr allZero]
  }

@[simp] public theorem dirac_apply (space : Space α) (point : α)
    {set : Set α} (setMeasurable : space.Measurable set) :
    (dirac space point) set =
      if set point then ENNReal.one else ENNReal.zero := by
  classical
  rw [(dirac space point).apply_measurable setMeasurable]
  unfold dirac
  rfl

public theorem dirac_apply_of_mem (space : Space α) (point : α)
    {set : Set α} (setMeasurable : space.Measurable set)
    (member : set point) : (dirac space point) set = ENNReal.one := by
  rw [dirac_apply space point setMeasurable, ite_eq_left member]

public theorem dirac_apply_of_not_mem (space : Space α) (point : α)
    {set : Set α} (setMeasurable : space.Measurable set)
    (notMember : ¬set point) :
    (dirac space point) set = ENNReal.zero := by
  rw [dirac_apply space point setMeasurable, ite_eq_right notMember]

@[simp] public theorem dirac_apply_univ (space : Space α) (point : α) :
    (dirac space point) Set.univ = ENNReal.one := by
  rw [dirac_apply space point space.univ]
  simp [Set.univ]

public theorem restrict_singleton (measure : Measure source) (point : α) :
    measure.restrict (Set.singleton point) =
      smul (measure (Set.singleton point)) (dirac source point) := by
  apply Measure.ext
  intro region measurable
  rw [restrict_apply _ _ measurable, smul_apply_measurable _ _ measurable]
  by_cases member : region point
  · have inter : Set.inter region (Set.singleton point) = Set.singleton point :=
      Set.ext fun _ => ⟨And.right, fun same => ⟨same.symm ▸ member, same⟩⟩
    rw [inter, dirac_apply_of_mem _ _ measurable member, ENNReal.mul_one]
  · have inter : Set.inter region (Set.singleton point) = Set.empty :=
      Set.ext fun _ => ⟨fun both => member (both.2 ▸ both.1), False.elim⟩
    rw [inter, empty_apply, dirac_apply_of_not_mem _ _ measurable member, ENNReal.mul_zero]

public theorem map_dirac (function : α → β)
    (measurable : MeasurableMap source target function) (point : α) :
    (dirac source point).map function measurable =
    dirac target (function point) := by
  apply Measure.ext
  intro set setMeasurable
  rw [(dirac source point).map_apply function measurable setMeasurable,
    dirac_apply source point (measurable setMeasurable),
    dirac_apply target (function point) setMeasurable]
  unfold Set.preimage
  rfl

/-- Under a point mass, a measurable predicate that holds almost everywhere
holds at the point. -/
public theorem AE.dirac_point {space : Space α} {point : α} {predicate : α → Prop}
    (measurable : space.Measurable predicate) (holds : (dirac space point).AE predicate) :
    predicate point :=
  Classical.byContradiction fun fails =>
    ENNReal.one_ne_zero ((dirac_apply_of_mem space point
      (space.complement measurable) fails).symm.trans holds)

/-- Under a point mass with a measurable singleton, a predicate that holds at
the point holds almost everywhere. -/
public theorem ae_dirac_of_point {space : Space α} {point : α} {predicate : α → Prop}
    (singleton : space.Measurable (Set.singleton point)) (holds : predicate point) :
    (dirac space point).AE predicate :=
  AE.mono (left := fun value => value = point)
    (dirac_apply_of_not_mem space point (space.complement singleton) fun outside => outside rfl)
    fun _ same => same ▸ holds

end Measure

end Probability.Measure
