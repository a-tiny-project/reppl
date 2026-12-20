module

public import Probability.Measure.Space.Tree
public import Probability.Measure.Kernel.Product.Finite

set_option autoImplicit false

/-!
# A reference measure on trees

Given an s-finite measure on every field space, the trees of one sort carry an
s-finite reference measure. The trees of one shape are its fields, one per
node, so they get the product of the field measures (`TreeSpace.shapeMeasure`):
a node's field measure times the finite product of its children's shape
measures. The shapes of a sort are countably many when the constructors of
every sort are coded, and the reference sums the shape measures over them
(`TreeSpace.reference`).
-/

namespace Probability.Measure

public section

universe v s c

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}

/-- A shape's measure with its s-finiteness. The two are built together
because each node's product needs its children's witnesses. -/
private noncomputable def shapeBundle {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) :
    {sort : Sorts} → Tree.Shape signature sort →
      Σ measure : Measure (Space.tree fields sort), Measure.SFinite measure
  | sort, .node ctor _ children =>
      let pieces := fun index => shapeBundle measures finite (children index)
      let family := fun index => Kernel.const (Space.discrete Unit) (pieces index).1
      let familyFinite := fun index => Kernel.IsSFinite.const (Space.discrete Unit) (pieces index).2
      let measurable : MeasurableMap
          (Space.product (fields sort ctor)
            (Space.pi fun index => Space.tree fields (signature.childSort sort ctor index)))
          (Space.tree fields sort) (fun pair => Tree.node ctor pair.1 pair.2) :=
        MeasurableMap.comp (TreeSpace.roll_measurable fields sort)
          (MeasurableMap.sigma_mk _ ctor)
      let childrenFinite := (Kernel.IsSFinite.finProduct _ family familyFinite).measure ()
      ⟨(Measure.prod (measures sort ctor) (Kernel.finProduct _ family familyFinite ())
          childrenFinite).map _ measurable,
        ((finite sort ctor).prod childrenFinite).map _ measurable⟩

/-- The trees of one shape: the product of the field measures over its nodes. -/
noncomputable def TreeSpace.shapeMeasure {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) {sort : Sorts}
    (shape : Tree.Shape signature sort) : Measure (Space.tree fields sort) :=
  (shapeBundle measures finite shape).1

/-- A shape's measure is s-finite. -/
noncomputable def Measure.SFinite.shapeMeasure {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) {sort : Sorts}
    (shape : Tree.Shape signature sort) :
    Measure.SFinite (TreeSpace.shapeMeasure measures finite shape) :=
  (shapeBundle measures finite shape).2

theorem TreeSpace.shapeMeasure_node {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor))
    {sort : Sorts} (ctor : signature.Ctor sort)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree.Shape signature (signature.childSort sort ctor index)) :
    TreeSpace.shapeMeasure measures finite (.node ctor () children) =
      (Measure.prod (measures sort ctor)
        (Kernel.finProduct _
          (fun index => Kernel.const (Space.discrete Unit)
            (TreeSpace.shapeMeasure measures finite (children index)))
          (fun index => Kernel.IsSFinite.const (Space.discrete Unit)
            (Measure.SFinite.shapeMeasure measures finite (children index))) ())
        ((Kernel.IsSFinite.finProduct _ _
          (fun index => Kernel.IsSFinite.const (Space.discrete Unit)
            (Measure.SFinite.shapeMeasure measures finite (children index)))).measure ())).map
        (fun pair => Tree.node ctor pair.1 pair.2)
        (MeasurableMap.comp (TreeSpace.roll_measurable fields sort)
          (MeasurableMap.sigma_mk _ ctor)) := by
  rfl

/-- The shape measure of the shape with a code, or zero when no shape has it. -/
private noncomputable def codeBundle (coding : signature.FibreCode)
    {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) (sort : Sorts) (code : Nat) :
    Σ measure : Measure (Space.tree fields sort), Measure.SFinite measure :=
  have := Classical.propDecidable
  if found : ∃ form : Tree.Shape signature sort, Tree.code coding (fun _ _ _ => 0) form = code then
    shapeBundle measures finite (Classical.choose found)
  else ⟨Measure.zero _, Measure.SFinite.ofFinite (Measure.IsFinite.zero _)⟩

/-- The reference measure on the trees of one sort: the sum of the shape
measures over every shape, counted once each through the shapes' code. -/
noncomputable def TreeSpace.reference (coding : signature.FibreCode)
    {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) (sort : Sorts) :
    Measure (Space.tree fields sort) :=
  Measure.sum fun code => (codeBundle coding measures finite sort code).1

private theorem codeBundle_shape (coding : signature.FibreCode)
    {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) {sort : Sorts}
    (form : Tree.Shape signature sort) :
    (codeBundle coding measures finite sort (Tree.code coding (fun _ _ _ => 0) form)).1 =
      TreeSpace.shapeMeasure measures finite form := by
  classical
  have present : ∃ other : Tree.Shape signature sort,
      Tree.code coding (fun _ _ _ => 0) other = Tree.code coding (fun _ _ _ => 0) form := ⟨form, rfl⟩
  have same : Classical.choose present = form :=
    Tree.code_injective coding (fun _ _ _ _ _ => rfl) (Classical.choose_spec present)
  simp only [codeBundle, dite_eq_left present]
  rw [same]
  rfl

theorem TreeSpace.reference_eq_sum (coding : signature.FibreCode)
    {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) (sort : Sorts)
    (forms : Nat → Tree.Shape signature sort) (index : Tree.Shape signature sort → Nat)
    (index_forms : ∀ n, index (forms n) = n)
    (forms_index : ∀ form, forms (index form) = form) :
    TreeSpace.reference coding measures finite sort =
      Measure.sum (fun n => TreeSpace.shapeMeasure measures finite (forms n)) := by
  classical
  let shapeCode : Tree.Shape signature sort → Nat := Tree.code coding (fun _ _ _ => 0)
  have code_injective : ∀ {left right : Tree.Shape signature sort},
      shapeCode left = shapeCode right → left = right :=
    fun same => Tree.code_injective coding (fun _ _ _ _ _ => rfl) same
  have at_code (n : Nat) :
      (codeBundle coding measures finite sort (shapeCode (forms n))).1 =
        TreeSpace.shapeMeasure measures finite (forms n) :=
    codeBundle_shape coding measures finite (forms n)
  apply Measure.ext
  intro region measurable
  let entries : Nat → Nat → Probability.Real.ENNReal := fun n code =>
    if shapeCode (forms n) = code then
      TreeSpace.shapeMeasure measures finite (forms n) region else Probability.Real.ENNReal.zero
  have row (n : Nat) : Probability.Real.ENNReal.tsum (entries n) =
      TreeSpace.shapeMeasure measures finite (forms n) region := by
    rw [Probability.Real.ENNReal.tsum_eq_of_at_most_one_nonzero _ (shapeCode (forms n))]
    · simp only [entries, ↓reduceIte]
    · intro code different
      exact ite_eq_right (fun same => different same.symm)
  have column (code : Nat) : Probability.Real.ENNReal.tsum (fun n => entries n code) =
      (codeBundle coding measures finite sort code).1 region := by
    by_cases found : ∃ form : Tree.Shape signature sort, shapeCode form = code
    · obtain ⟨form, equal⟩ := found
      have encoded : shapeCode (forms (index form)) = code := by rw [forms_index, equal]
      rw [← encoded, at_code]
      rw [Probability.Real.ENNReal.tsum_eq_of_at_most_one_nonzero _ (index form)]
      · simp only [entries, ↓reduceIte]
      · intro n different
        apply ite_eq_right
        intro same
        apply different
        have positions := congrArg index (code_injective same)
        simpa only [index_forms] using positions
    · have zero : ∀ n, entries n code = Probability.Real.ENNReal.zero := by
        intro n
        exact ite_eq_right (fun same => found ⟨forms n, same⟩)
      rw [Probability.Real.ENNReal.tsum_congr zero, Probability.Real.ENNReal.tsum_zero]
      have absent : ¬ ∃ form : Tree.Shape signature sort,
          Tree.code coding (fun _ _ _ => 0) form = code := found
      simp only [codeBundle, dite_eq_right absent, Measure.zero_apply]
  rw [TreeSpace.reference, Measure.sum_apply _ measurable, Measure.sum_apply _ measurable]
  calc
    _ = Probability.Real.ENNReal.tsum (fun code =>
        Probability.Real.ENNReal.tsum (fun n => entries n code)) :=
      Probability.Real.ENNReal.tsum_congr (fun code => (column code).symm)
    _ = Probability.Real.ENNReal.tsum (fun n => Probability.Real.ENNReal.tsum (entries n)) :=
      (Probability.Real.ENNReal.tsum_comm entries).symm
    _ = _ := Probability.Real.ENNReal.tsum_congr row

/-- The reference measure is s-finite. -/
noncomputable def Measure.SFinite.reference (coding : signature.FibreCode)
    {fields : ∀ sort ctor, Space (Field sort ctor)}
    (measures : ∀ sort ctor, Measure (fields sort ctor))
    (finite : ∀ sort ctor, Measure.SFinite (measures sort ctor)) (sort : Sorts) :
    Measure.SFinite (TreeSpace.reference coding measures finite sort) :=
  Measure.SFinite.sum _ fun code => (codeBundle coding measures finite sort code).2

end

end Probability.Measure
