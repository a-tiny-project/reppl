module

public import Probability.Measure.Kernel.Pi.Recursive.Resolve
import Probability.Measure.Kernel.Product.Transport

@[expose] public section

/-! A copy body: each key draws a pointer to a key beside a fresh value, and copies the pointed
key's entry when that key ranks below, or else takes the fresh value. Its table is the fresh
values read at the roots of the pointers, where a key's root follows pointers while they point
below (`resolveTable_copy`). A layered law with a copy body whose pointer and fresh value are
independent is the fresh product read at the roots of the pointer product (`IsLayered.eq_copy`).
Two independent products zip into the product of the paired laws (`Pi.IsProduct.zip`). -/

set_option autoImplicit false

namespace Probability.Measure.Pi.IsProduct
open Probability.Real

universe u v w
variable {ι : Type u} {α : Type v} {β : Type w} {first : Space α} {second : Space β}

theorem zip_measurable :
    MeasurableMap (Space.product (Space.pi fun _ : ι => first) (Space.pi fun _ : ι => second))
      (Space.pi fun _ : ι => Space.product first second)
      (fun pair key => (pair.1 key, pair.2 key)) :=
  Space.pi_measurable fun key => Space.pair_measurable
    (MeasurableMap.comp (Space.coordinate_measurable (fun _ : ι => first) key)
      (Space.first_measurable _ _))
    (MeasurableMap.comp (Space.coordinate_measurable (fun _ : ι => second) key)
      (Space.second_measurable _ _))

/-- Two independent products, read key by key as pairs, are the product of the paired laws. -/
theorem zip {left : Measure (Space.pi fun _ : ι => first)}
    {right : Measure (Space.pi fun _ : ι => second)}
    {leftLaws : ι → Measure first} {rightLaws : ι → Measure second}
    (leftProduct : IsProduct left leftLaws) (rightProduct : IsProduct right rightLaws)
    (rightFinite : Measure.SFinite right) (lawsFinite : ∀ key, Measure.SFinite (rightLaws key)) :
    IsProduct ((Measure.prod left right rightFinite).map (fun pair key => (pair.1 key, pair.2 key))
        zip_measurable)
      (fun key => Measure.prod (leftLaws key) (rightLaws key) (lawsFinite key)) := by
  classical
  refine of_determining (generator := Space.Rectangle first second)
    (Determining.of_generate (Space.product_eq_generated_rectangles first second)
      (Space.rectangle_piSystem first second) (Space.rectangle_contains_univ first second))
    (fun key => ?_) ?_
  · constructor
    have whole : (Set.univ : Set (α × β)) = Set.product Set.univ Set.univ :=
      Set.ext fun _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
    rw [whole, Measure.prod_apply_product _ _ _ first.univ second.univ,
      (leftProduct.law_probability key).univ_eq_one, (rightProduct.law_probability key).univ_eq_one,
      ENNReal.mul_one]
    exact True.intro
  · intro keys distinct sets rectangles
    have choice : ∀ key, ∃ pair : Set α × Set β, key ∈ keys →
        first.Measurable pair.1 ∧ second.Measurable pair.2 ∧ sets key = Set.product pair.1 pair.2 := by
      intro key
      by_cases member : key ∈ keys
      · obtain ⟨leftSet, rightSet, leftMeasurable, rightMeasurable, equal⟩ := rectangles key member
        exact ⟨(leftSet, rightSet), fun _ => ⟨leftMeasurable, rightMeasurable, equal⟩⟩
      · exact ⟨(Set.univ, Set.univ), fun inside => absurd inside member⟩
    let pieces := fun key => Classical.choose (choice key)
    have spec := fun key => Classical.choose_spec (choice key)
    have preimage : Set.preimage (fun pair : (ι → α) × (ι → β) => fun key => (pair.1 key, pair.2 key))
        (cylinder keys sets) =
        Set.product (cylinder keys fun key => (pieces key).1) (cylinder keys fun key => (pieces key).2) := by
      apply Set.ext
      intro pair
      constructor
      · intro inside
        refine ⟨fun key member => ?_, fun key member => ?_⟩
        · have at_key := inside key member
          rw [((spec key) member).2.2] at at_key
          exact at_key.1
        · have at_key := inside key member
          rw [((spec key) member).2.2] at at_key
          exact at_key.2
      · intro inside key member
        show sets key (pair.1 key, pair.2 key)
        rw [((spec key) member).2.2]
        exact ⟨inside.1 key member, inside.2 key member⟩
    have leftMeasurable : ∀ key ∈ keys, first.Measurable (pieces key).1 :=
      fun key member => ((spec key) member).1
    have rightMeasurable : ∀ key ∈ keys, second.Measurable (pieces key).2 :=
      fun key member => ((spec key) member).2.1
    rw [Measure.map_apply _ _ _ (cylinder_measurable fun key member => by
        rw [((spec key) member).2.2]
        exact Space.product_set_measurable first second (leftMeasurable key member)
          (rightMeasurable key member)),
      preimage, Measure.prod_apply_product _ _ _ (cylinder_measurable leftMeasurable)
        (cylinder_measurable rightMeasurable),
      leftProduct keys distinct _ leftMeasurable, rightProduct keys distinct _ rightMeasurable,
      ← massProduct_mul]
    refine massProduct_congr fun key member => ?_
    rw [((spec key) member).2.2, Measure.prod_apply_product _ _ _ (leftMeasurable key member)
      (rightMeasurable key member)]

end Probability.Measure.Pi.IsProduct

namespace Probability.Measure.Kernel
open Probability.Real Probability.Measure.Real

universe u v w x
variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β}

attribute [local instance] Classical.propDecidable

/-- A copy choice: a key to copy, beside a fresh value. The entry copies the key when the table
shows it, and is the fresh value otherwise, so a pointer to a key not below, the key itself among
them, draws fresh. -/
def copyResolve (pair : (κ × Masked κ β × α) × (κ × β)) : β :=
  Sum.elim (fun _ => pair.2.2) id (pair.1.2.1 pair.2.1)

/-- Each key's root: follow its pointer while it points below, and stop at a key whose pointer
does not. -/
noncomputable def root (order : WellOrder ι) (rank : κ → ι) (pointers : κ → κ) :
    κ → κ :=
  (InvImage.wf rank order.wf).fix fun key recurse =>
    if below : order.lt (rank (pointers key)) (rank key) then recurse (pointers key) below else key

theorem root_unfold (order : WellOrder ι) (rank : κ → ι) (pointers : κ → κ) (key : κ) :
    root order rank pointers key =
      if order.lt (rank (pointers key)) (rank key) then root order rank pointers (pointers key)
      else key := by
  refine (WellFounded.fix_eq _ _ key).trans ?_
  by_cases below : order.lt (rank (pointers key)) (rank key)
  · rw [dite_eq_left below, ite_eq_left below]
    rfl
  · rw [dite_eq_right below, ite_eq_right below]

/-- A copy table is its fresh values read at the roots of its pointers. -/
theorem resolveTable_copy (order : WellOrder ι) (rank : κ → ι) (input : α)
    (pointers : κ → κ) (fresh : κ → β) :
    resolveTable order rank copyResolve input (fun key => (pointers key, fresh key)) =
      fun key => fresh (root order rank pointers key) := by
  funext key
  refine (InvImage.wf rank order.wf).induction
    (C := fun key => resolveTable order rank copyResolve input
      (fun key => (pointers key, fresh key)) key = fresh (root order rank pointers key)) key ?_
  intro key previous
  rw [resolveTable_unfold, root_unfold]
  show Sum.elim (fun _ => fresh key) id (lowerTable order rank (rank key) _ (pointers key)) = _
  by_cases below : order.lt (rank (pointers key)) (rank key)
  · rw [lowerTable_below below, ite_eq_left below]
    exact previous (pointers key) below
  · rw [lowerTable_above below, ite_eq_right below]
    rfl

theorem copyTable_measurable (order : WellOrder ι) (rank : κ → ι) (input : α)
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target)
      (Space.product keySpace target)) target copyResolve) :
    MeasurableMap (Space.product (Space.pi fun _ : κ => keySpace) (Space.pi fun _ : κ => target))
      (Space.pi fun _ : κ => target) (fun pair key => pair.2 (root order rank pair.1 key)) := by
  have composed : MeasurableMap
      (Space.product (Space.pi fun _ : κ => keySpace) (Space.pi fun _ : κ => target))
      (Space.pi fun _ : κ => target) (fun pair : (κ → κ) × (κ → β) =>
        resolveTable order rank copyResolve input (fun key => (pair.1 key, pair.2 key))) :=
    MeasurableMap.comp (resolveTable_measurable order rank measurable input)
      Pi.IsProduct.zip_measurable
  have equal : (fun pair : (κ → κ) × (κ → β) =>
      resolveTable order rank copyResolve input (fun key => (pair.1 key, pair.2 key))) =
      fun pair key => pair.2 (root order rank pair.1 key) :=
    funext fun pair => resolveTable_copy order rank input pair.1 pair.2
  rw [← equal]
  exact @composed

/-- A layered probability law whose body copies a pointed key or draws fresh, pointer and fresh
value drawn independently at each key, is the product of the fresh values read at the roots of
the product of the pointers. -/
theorem IsLayered.eq_copy {order : WellOrder ι} {rank : κ → ι}
    {body : Kernel (RecSource keySpace source target) target} {input : α}
    {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure) (probability : measure.IsProbability)
    (encode : κ → Nat) (injective : Function.Injective encode)
    {choice : Kernel (Space.product keySpace source) (Space.product keySpace target)}
    (selection : Randomizer choice)
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target)
      (Space.product keySpace target)) target copyResolve)
    {pointerLaws : κ → Measure keySpace} {freshLaws : κ → Measure target}
    (lawsFinite : ∀ key, Measure.SFinite (freshLaws key))
    (splits : ∀ key, choice (key, input) =
      Measure.prod (pointerLaws key) (freshLaws key) (lawsFinite key))
    {pointers : Measure (Space.pi fun _ : κ => keySpace)}
    {fresh : Measure (Space.pi fun _ : κ => target)}
    (pointerProduct : Pi.IsProduct pointers pointerLaws)
    (freshProduct : Pi.IsProduct fresh freshLaws) (freshFinite : Measure.SFinite fresh)
    (copies : ∀ key lower, body (key, lower, input) =
      (choice (key, input)).map (fun value => copyResolve ((key, lower, input), value))
        (resolve_section_measurable measurable (key, lower, input))) :
    measure = (Measure.prod pointers fresh freshFinite).map
      (fun pair key => pair.2 (root order rank pair.1 key))
      (copyTable_measurable order rank input measurable) := by
  rw [layered.eq_resolve probability encode injective selection measurable copies]
  have paired : Kernel.pi encode selection input =
      (Measure.prod pointers fresh freshFinite).map (fun pair key => (pair.1 key, pair.2 key))
        Pi.IsProduct.zip_measurable :=
    (pi_isProduct encode injective selection input).ext
      ((pointerProduct.zip freshProduct freshFinite lawsFinite).congr_laws
        fun key => (splits key).symm)
  rw [paired, Measure.map_comp]
  exact Measure.map_congr_function _ _ _
    (funext fun pair => resolveTable_copy order rank input pair.1 pair.2)

end Probability.Measure.Kernel
