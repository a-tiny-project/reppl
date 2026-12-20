module
public import Probability.Measure.Additive.Restrict
public import Probability.Measure.Space.Countable

set_option autoImplicit false

/-!
# Measures determined by their atoms

On a space with measurable singletons and an injection into the natural
numbers, every measurable set is a countable disjoint union of singletons and
empty pieces, so a measure is fixed by its atoms.
-/

namespace Probability.Measure
open Probability.Real
public section
universe u

namespace Measure

variable {α : Type u} {space : Space α}

public theorem apply_eq_of_atoms {region : Set α} (code : Subtype region → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ point : Subtype region, space.Measurable (Set.singleton point.val))
    {left right : Measure space}
    (atoms : ∀ point : Subtype region, left (Set.singleton point.val) = right (Set.singleton point.val)) :
    left region = right region := by
  let pieces := fun index value => ∃ point : Subtype region, code point = index ∧ value = point.val
  have piece (index : Nat) : (∃ point : Subtype region, pieces index = Set.singleton point.val) ∨
      pieces index = Set.empty := by
    by_cases present : ∃ point, code point = index
    · obtain ⟨point, coded⟩ := present
      exact Or.inl ⟨point, Set.ext fun _ =>
        ⟨fun ⟨other, same, equal⟩ =>
            equal.trans (congrArg Subtype.val (injective (same.trans coded.symm))),
          fun equal => ⟨point, coded, equal⟩⟩⟩
    · exact Or.inr (Set.ext fun _ =>
        ⟨fun ⟨point, coded, _⟩ => present ⟨point, coded⟩, False.elim⟩)
  have measurable (index : Nat) : space.Measurable (pieces index) := by
    rcases piece index with ⟨point, equal⟩ | equal
    · exact equal ▸ singletons point
    · exact equal ▸ space.empty
  have disjoint : Set.PairwiseDisjoint pieces := by
    rintro first second different value ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
    exact different (hp.symm.trans ((congrArg code (Subtype.ext (ep.symm.trans eq))).trans hq))
  have union : Set.iUnion pieces = region :=
    Set.ext fun value => ⟨fun ⟨_, point, _, equal⟩ => equal ▸ point.property,
      fun member => ⟨code ⟨value, member⟩, ⟨value, member⟩, rfl, rfl⟩⟩
  rw [← union, left.iUnion_disjoint pieces measurable disjoint,
    right.iUnion_disjoint pieces measurable disjoint]
  apply ENNReal.tsum_congr
  intro index
  rcases piece index with ⟨point, equal⟩ | equal
  · rw [equal]
    exact atoms point
  · rw [equal, left.empty_apply, right.empty_apply]

/-- Measures on a countable space with measurable singletons agree when their
atoms agree. -/
public theorem ext_of_atoms (code : α → Nat) (injective : Function.Injective code)
    (singletons : ∀ value, space.Measurable (Set.singleton value))
    {left right : Measure space}
    (atoms : ∀ value, left (Set.singleton value) = right (Set.singleton value)) :
    left = right := by
  apply Measure.ext
  intro region _
  exact apply_eq_of_atoms (fun point => code point.val)
    (fun _ _ same => Subtype.ext (injective same)) (fun point => singletons point.val)
    (fun point => atoms point.val)

public theorem ext_iff_atoms_on {region : Set α} (code : Subtype region → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ point : Subtype region, space.Measurable (Set.singleton point.val))
    {left right : Measure space} :
    left = right ↔
      (∀ point : Subtype region, left (Set.singleton point.val) = right (Set.singleton point.val)) ∧
      left.restrict (Set.complement region) = right.restrict (Set.complement region) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩
  · rintro ⟨atoms, outside⟩
    have inside : left.restrict region = right.restrict region := by
      apply Measure.ext
      intro event measurable
      rw [restrict_apply _ _ measurable, restrict_apply _ _ measurable]
      let point (p : Subtype (Set.inter event region)) : Subtype region := ⟨p.val, p.property.2⟩
      exact apply_eq_of_atoms (fun p => code (point p))
        (fun _ _ same => Subtype.ext (congrArg (fun p : Subtype region => p.val) (injective same)))
        (fun p => singletons (point p)) (fun p => atoms (point p))
    have measurable := Space.measurable_of_countable_singletons code injective singletons
    rw [← left.restrict_add_complement measurable, inside, outside,
      right.restrict_add_complement measurable]

end Measure
end
end Probability.Measure
