module

public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.FirstOrder
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Carrier.Base
public import Probability.Measure.Space.Sum
public import Probability.Measure.Space.List
public import Probability.Measure.Space.Tree
public import Probability.Measure.Space.SumProduct
public import Probability.Measure.Pi
public import Probability.Measure.Product
public import Probability.Measure.Extended.Conversion
public import Probability.Discrete.NNRat.Real
public import Probability.Measure.Real.Order
public import Probability.Measure.Real.Arithmetic
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Space

open Probability.Measure Probability.Measure.Real Probability.Real

abbrev realSpace (domain : Syntax.Type.Domain) : Space (Base.base.Refined domain) :=
  subtypeBorel domain.Holds

theorem domain_measurable (domain : Syntax.Type.Domain) : borel.Measurable domain.Holds := by
  cases domain with
  | all => exact borel.univ
  | nonneg =>
      exact measurable_le (MeasurableMap.constant borel borel _) (MeasurableMap.identity borel)
  | positive =>
      exact measurable_lt (MeasurableMap.constant borel borel _) (MeasurableMap.identity borel)
  | nonzero =>
      exact borel.complement
        (measurable_eq (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _))
  | aboveMinusOne =>
      exact measurable_lt (MeasurableMap.constant borel borel _) (MeasurableMap.identity borel)
  | unitInterval =>
      exact borel.inter
        (measurable_le (MeasurableMap.constant borel borel _) (MeasurableMap.identity borel))
        (measurable_le (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _))

namespace FirstOrder

mutual

/-- The standard measurable space of concrete outcomes for a first-order `λCh`
type, giving the events over which a model's probabilities, expectations, and
densities are defined.

Discrete types (`unit`, `bool`, `atom`, `nat`, `index`) receive the discrete
sigma-algebra, real domains receive their Borel subspace (`realSpace`), and
products, sums, tensors, countable-key tables, and finite trees receive the
corresponding product, sum, pi, and tree measurable spaces. -/
@[implicit_reducible] def _root_.RePPL.Ch.Syntax.FirstOrder.space {ty : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder ty) : Space (ty.denote Base.base) :=
  match ty, evidence with
  | .unit, _ => Space.discrete Unit
  | .bool, _ => Space.discrete Bool
  | .atom, _ => Space.discrete String
  | .nat, _ => Space.discrete Nat
  | .real domain, _ => realSpace domain
  | .index shape, _ => Space.discrete (Syntax.Type.Shape.Index shape)
  | .product _ _, evidence =>
      Space.product (space evidence.product_left) (space evidence.product_right)
  | .sum _ _, evidence => Space.sum (space evidence.sum_left) (space evidence.sum_right)
  | .tensor shape _, evidence =>
      Space.pi fun _ : Syntax.Type.Shape.Index shape => space evidence.tensor_element
  | .arrow key _, evidence => Space.pi fun _ : key.denote Base.base => space evidence.memo_result
  | .thunk _ _, evidence => False.elim (by cases evidence)
  | .data children _ sort, evidence =>
      Space.tree (signature := Syntax.Type.Children.signature children)
        (fun sort ctor => fieldsSpace evidence.data_fields sort ctor.val) sort

@[implicit_reducible] def _root_.RePPL.Ch.Syntax.FirstOrder.fieldsSpace
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    (evidence : Syntax.FirstOrder.FirstOrderFields fields) (sort ctor : Nat) :
    Space (fields.fieldDenote Base.base sort ctor) :=
  match children, fields, evidence, sort, ctor with
  | _, .nil, _, _, _ => Space.discrete Unit
  | _, .cons _ _, evidence, 0, ctor => fieldListSpace evidence.head ctor
  | _, .cons _ _, evidence, sort + 1, ctor => fieldsSpace evidence.tail sort ctor

@[implicit_reducible] def _root_.RePPL.Ch.Syntax.FirstOrder.fieldListSpace {ctors : List (List Nat)}
    {fields : Syntax.Type.FieldList ctors} (evidence : Syntax.FirstOrder.FirstOrderFieldList fields)
    (ctor : Nat) : Space (fields.fieldDenote Base.base ctor) :=
  match ctors, fields, evidence, ctor with
  | _, .nil, _, _ => Space.discrete Unit
  | _, .cons _ _, evidence, 0 => space evidence.head
  | _, .cons _ _, evidence, ctor + 1 => fieldListSpace evidence.tail ctor

end

end FirstOrder

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.LiteralForm.firstOrder :
    {place : Syntax.Core.LiteralPlace} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.LiteralForm place ty →
      Syntax.FirstOrder ty
  | _, _, .bool => .bool
  | _, _, .nat => .nat
  | _, _, .real domain => .real domain
  | _, _, .atom => .atom
  | _, _, .index shape => .index shape
  | _, _, .product left right => .product left.firstOrder right.firstOrder
  | _, _, .tensor shape element => .tensor shape element.firstOrder

mutual

theorem _root_.RePPL.Ch.Syntax.FirstOrder.total :
    {ty : Syntax.Type.Ty} → Syntax.FirstOrder ty → ty.total = true
  | _, .unit => rfl
  | _, .bool => rfl
  | _, .atom => rfl
  | _, .nat => rfl
  | _, .real _ => rfl
  | _, .index _ => rfl
  | _, .product left right => Bool.and_eq_true_iff.mpr ⟨left.total, right.total⟩
  | _, .sum left right => Bool.and_eq_true_iff.mpr ⟨left.total, right.total⟩
  | _, .tensor _ element => element.total
  | _, .memo key result => Bool.and_eq_true_iff.mpr ⟨key.total, result.total⟩
  | _, .data _ evidence => evidence.total

theorem _root_.RePPL.Ch.Syntax.FirstOrder.FirstOrderFields.total :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      Syntax.FirstOrder.FirstOrderFields fields →
      fields.total = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => Bool.and_eq_true_iff.mpr ⟨head.total, tail.total⟩

theorem _root_.RePPL.Ch.Syntax.FirstOrder.FirstOrderFieldList.total :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      Syntax.FirstOrder.FirstOrderFieldList fields →
      fields.total = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => Bool.and_eq_true_iff.mpr ⟨head.total, tail.total⟩
end

mutual
/-- Every countable carrier is first order. `Key` names `unit`, `bool`,
`nat`, a shape index, and their products, sums, tensors, and trees, which is a
subset of the first-order carriers, so a superposition's binder always has a
measurable space. The name sits beside `Key` rather than beside
`FirstOrder` so that a superposition rule reads `countable.firstOrder`, and the
fact itself belongs here because `FirstOrder` is this module's. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Key.firstOrder :
    {ty : Syntax.Type.Ty} → Syntax.Core.Key ty → Syntax.FirstOrder ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .index shape => .index shape
  | _, .product left right =>
      .product (Syntax.Core.Key.firstOrder left) (Syntax.Core.Key.firstOrder right)
  | _, .sum left right => .sum (Syntax.Core.Key.firstOrder left) (Syntax.Core.Key.firstOrder right)
  | _, .tensor shape element => .tensor shape (Syntax.Core.Key.firstOrder element)
  | _, .data sort evidence => .data sort (Syntax.Core.KeyFields.firstOrder evidence)
/-- A countable declaration's fields are first order. -/
theorem _root_.RePPL.Ch.Syntax.Core.KeyFields.firstOrder :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      Syntax.Core.KeyFields fields →
      Syntax.FirstOrder.FirstOrderFields fields
  | _, _, .nil => .nil
  | _, _, .cons head tail =>
      .cons (Syntax.Core.KeyFieldList.firstOrder head) (Syntax.Core.KeyFields.firstOrder tail)
/-- Countable constructors' fields are first order. -/
theorem _root_.RePPL.Ch.Syntax.Core.KeyFieldList.firstOrder :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      Syntax.Core.KeyFieldList fields →
      Syntax.FirstOrder.FirstOrderFieldList fields
  | _, _, .nil => .nil
  | _, _, .cons head tail =>
      .cons (Syntax.Core.Key.firstOrder head) (Syntax.Core.KeyFieldList.firstOrder tail)
end

/-- Evidence that every input parameter in a model's context has a concrete
first-order type, so the full parameter tuple carries a standard measurable
space and can serve as the input domain of a Markov or s-finite kernel.

`FirstOrderContext Γ` requires `FirstOrder τ` for every type `τ` listed in
`Γ`. An empty context holds trivially. -/
def FirstOrderContext : Syntax.Core.Ctx → Prop
  | [] => True
  | ty :: context => Syntax.FirstOrder ty ∧ FirstOrderContext context

namespace FirstOrderContext

@[trust_claim] theorem nil : FirstOrderContext [] := True.intro

theorem cons {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (head : Syntax.FirstOrder ty)
    (tail : FirstOrderContext context) : FirstOrderContext (ty :: context) :=
  ⟨head, tail⟩

/-- The product measurable space of all parameter values in a first-order
context, pairing the measurable spaces of the parameters from innermost to
outermost.

Used as the domain space of `FirstOrderInterpretation.kernel` when reading a
parameterized `λCh` program as a measurable kernel from inputs to outcome
measures. -/
@[implicit_reducible] def space {context : Syntax.Core.Ctx} (evidence : FirstOrderContext context) :
    Space (Syntax.Core.Env Base.base context) :=
  match context, evidence with
  | [], _ => Space.discrete Unit
  | _ :: _, evidence => Space.product evidence.1.space (space evidence.2)

@[simp] theorem space_nil (evidence : FirstOrderContext []) :
    space evidence = Space.discrete Unit :=
  rfl

@[simp] theorem space_cons {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (evidence : FirstOrderContext (ty :: context)) :
    space evidence = Space.product evidence.1.space (space evidence.2) :=
  rfl

theorem lookup :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      FirstOrderContext context →
      Syntax.Core.Var context ty →
      Syntax.FirstOrder ty
  | _ :: _, _, evidence, .head => evidence.1
  | _ :: _, _, evidence, .tail boundVar => lookup evidence.2 boundVar

end FirstOrderContext

@[trust_claim] theorem natFloor_measurable :
    MeasurableMap borel (Space.discrete Nat) Base.base.natFloor := by
  apply MeasurableMap.to_discrete
  intro event
  have below : ∀ n : Nat, borel.Measurable fun value => Base.BelowSucc value n := fun _ =>
    measurable_lt (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)
  have fiber : ∀ n : Nat, borel.Measurable fun value => Base.natFloor value = n := by
    intro n
    have equal : (fun value => Base.natFloor value = n) =
        Set.inter (fun value => Base.BelowSucc value n)
          (Set.iInter fun m value => m < n → ¬Base.BelowSucc value m) := Set.ext fun value =>
      Base.natFloor_eq_iff value n
    rw [equal]
    refine borel.inter (below n) (borel.iInter fun m => ?_)
    by_cases earlier : m < n
    · have same : (fun value => m < n → ¬Base.BelowSucc value m) = Set.complement fun value =>
        Base.BelowSucc value m := Set.ext fun _ =>
        ⟨fun outside => outside earlier, fun outside _ => outside⟩
      rw [same]
      exact borel.complement (below m)
    · have same : (fun value => m < n → ¬Base.BelowSucc value m) = Set.univ := Set.ext fun _ =>
        ⟨fun _ => True.intro, fun _ less => absurd less earlier⟩
      rw [same]
      exact borel.univ
  have equal : Set.preimage Base.base.natFloor event = Set.iUnion fun n =>
    Set.inter (fun value => Base.natFloor value = n) (Set.preimage (fun _ => n) event) :=
    Set.ext fun value =>
      ⟨fun member => ⟨Base.natFloor value, rfl, member⟩, fun ⟨_, selected, member⟩ => by
        change event (Base.natFloor value)
        rw [selected]
        exact member⟩
  rw [equal]
  exact borel.iUnion fun n =>
    borel.inter (fiber n) (MeasurableMap.constant borel (Space.discrete Nat) n True.intro)

@[trust_claim] theorem nnreal_measurable {α : Type} {source : Space α} {function : α → NNReal}
    (embedded : ENNRealMeasurable source (fun input => ENNReal.finite (function input))) :
    MeasurableMap source (nonnegativeBorel) function :=
  nonnegative_measurable embedded.measurableMap

@[trust_claim] theorem ennreal_of_nnreal_measurable {α : Type} {source : Space α}
    {function : α → NNReal} (measurable : MeasurableMap source (nonnegativeBorel) function) :
    ENNRealMeasurable source (fun input => ENNReal.finite (function input)) :=
  ENNRealMeasurable.of_measurableMap (MeasurableMap.comp finite_measurable measurable)

@[trust_claim] theorem subtype_measurable {α : Type} {source : Space α} {holds : Carrier → Prop}
    {function : α → { value : Carrier // holds value }}
    (embedded : MeasurableMap source borel fun input => (function input).val) :
    MeasurableMap source (Space.comap Subtype.val borel) function := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, same⟩ :=
    (Space.comap_measurable_iff Subtype.val borel region).mp regionMeasurable
  rw [same]
  exact embedded targetMeasurable

@[trust_claim] theorem classify_measurable {holds : Carrier → Prop}
    (holdsMeasurable : borel.Measurable holds) :
    MeasurableMap borel (Space.sum (Space.discrete Unit) (Space.comap Subtype.val borel))
      (Base.classify holds) := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, same⟩ :=
    (Space.comap_measurable_iff Subtype.val borel _).mp regionMeasurable.2
  have equal : Set.preimage (Base.classify holds) region =
      Set.union (Set.inter holds target)
        (Set.inter (Set.complement holds)
          (Set.preimage (fun _ => ()) (Set.preimage Sum.inl region))) := by
    apply Set.ext
    intro value
    by_cases inside : holds value
    · change region (Base.classify holds value) ↔ _
      rw [Base.classify_of_holds inside]
      have inTarget : region (.inr ⟨value, inside⟩) ↔ target value := Iff.of_eq
        (congrArg (fun set : Set { value : Carrier // holds value } => set ⟨value, inside⟩) same)
      rw [inTarget]
      exact ⟨fun member => Or.inl ⟨inside, member⟩,
        fun member => member.elim (fun within => within.2) (fun outside => absurd inside outside.1)⟩
    · change region (Base.classify holds value) ↔ _
      rw [Base.classify_of_not_holds inside]
      exact ⟨fun member => Or.inr ⟨inside, member⟩,
        fun member => member.elim (fun within => absurd within.1 inside) (fun outside => outside.2)⟩
  rw [equal]
  exact borel.union (borel.inter holdsMeasurable targetMeasurable)
    (borel.inter (borel.complement holdsMeasurable)
      (MeasurableMap.constant borel (Space.discrete Unit) () regionMeasurable.1))

@[trust_claim] theorem fold_list_measurable {α β : Type} {source : Space α} {target : Space β}
    {shape : Syntax.Type.Shape} {step : β → β → β} {tensor : α → Syntax.Type.Shape.Index shape → β}
    (stepMeasurable : ∀ {left right : α → β},
      MeasurableMap source target left →
        MeasurableMap source target right →
        MeasurableMap source target fun input => step (left input) (right input))
    (coordinates : ∀ index, MeasurableMap source target fun input => tensor input index)
    {start : α → β} (startMeasurable : MeasurableMap source target start) :
    (indices : List (Syntax.Type.Shape.Index shape)) → MeasurableMap source target fun input =>
      indices.foldr (fun index total => step (tensor input index) total) (start input)
  | [] => startMeasurable
  | index :: rest =>
      stepMeasurable (coordinates index)
        (fold_list_measurable stepMeasurable coordinates startMeasurable rest)

theorem fold_measurable {α β : Type} {source : Space α} {target : Space β}
    {shape : Syntax.Type.Shape} {step : β → β → β} {tensor : α → Syntax.Type.Shape.Index shape → β}
    (stepMeasurable : ∀ {left right : α → β},
      MeasurableMap source target left →
        MeasurableMap source target right →
        MeasurableMap source target fun input => step (left input) (right input))
    (coordinates : ∀ index, MeasurableMap source target fun input => tensor input index)
    (unit : β) :
    MeasurableMap source target fun input => Syntax.Type.Shape.fold step unit (tensor input) :=
  fold_list_measurable stepMeasurable coordinates (MeasurableMap.constant _ _ unit) _

theorem foldFirst_measurable {α β : Type} {source : Space α} {target : Space β}
    {shape : Syntax.Type.Shape} {step : β → β → β} {tensor : α → Syntax.Type.Shape.Index shape → β}
    (stepMeasurable : ∀ {left right : α → β},
      MeasurableMap source target left →
        MeasurableMap source target right →
        MeasurableMap source target fun input => step (left input) (right input))
    (coordinates : ∀ index, MeasurableMap source target fun input => tensor input index)
    (empty : β) :
    MeasurableMap source target fun input =>
      Syntax.Type.Shape.foldFirst step empty (tensor input) := by
  unfold Syntax.Type.Shape.foldFirst
  generalize Syntax.Type.Shape.enumerate shape = indices
  cases indices with
  | nil => exact MeasurableMap.constant _ _ empty
  | cons first rest =>
      exact fold_list_measurable stepMeasurable coordinates (coordinates first) rest

@[trust_claim] theorem cond_measurable {α β : Type} {source : Space α} {target : Space β}
    {condition : α → Bool} {left right : α → β}
    (conditionMeasurable : MeasurableMap source (Space.discrete Bool) condition)
    (leftMeasurable : MeasurableMap source target left)
    (rightMeasurable : MeasurableMap source target right) :
    MeasurableMap source target fun input =>
      bif condition input then left input else right input := by
  intro region regionMeasurable
  have same : Set.preimage (fun input => bif condition input then left input else right input)
        region =
      Set.union (Set.inter (fun input => condition input = true) (Set.preimage left region))
        (Set.inter (fun input => condition input = false) (Set.preimage right region)) := by
    apply Set.ext
    intro input
    cases equal : condition input <;> simp [equal, Set.preimage, Set.union, Set.inter]
  rw [same]
  exact source.union
    (source.inter (conditionMeasurable (Space.discrete_measurable (Set.singleton true)))
      (leftMeasurable regionMeasurable))
    (source.inter (conditionMeasurable (Space.discrete_measurable (Set.singleton false)))
      (rightMeasurable regionMeasurable))

theorem nonnegative_mul_eval (left right : Base.base.Refined .nonneg) :
    Syntax.Core.BinaryOp.eval Base.base (.mul (d := .nonneg) (e := .nonneg) rfl) left right =
      NNReal.mul left right :=
  rfl

@[trust_claim] theorem denote_unit : (ty% Unit).denote Base.base = Unit := rfl
@[trust_claim] theorem denote_bool : (ty% 𝔹).denote Base.base = Bool := rfl
@[trust_claim] theorem denote_atom : (ty% String).denote Base.base = String := rfl
@[trust_claim] theorem denote_nat : (ty% ℕ).denote Base.base = Nat := rfl
@[trust_claim] theorem denote_real (domain : Syntax.Type.Domain) :
    (Syntax.Type.Ty.real domain).denote Base.base = Base.base.Refined domain :=
  rfl
@[trust_claim] theorem denote_nnreal : (ty% ℝ≥0).denote Base.base = NNReal := rfl
@[trust_claim] theorem denote_unitInterval : (ty% 𝕀).denote Base.base = UnitInterval := rfl
@[trust_claim] theorem denote_index (shape : Syntax.Type.Shape) :
    (ty% Fin shape).denote Base.base = Syntax.Type.Shape.Index shape :=
  rfl

@[trust_claim] theorem nnrealLiteral_finite (literal : Syntax.Type.Domain.RatIn .nonneg) :
    ENNReal.finite
        ((Syntax.Core.LiteralForm.real (place := .top) .nonneg).denote Base.base literal) =
      literal.toNNRat.toENNReal :=
  rfl

theorem nnrealLiteral_ne_zero (value : Syntax.Type.Domain.RatIn .nonneg)
    (positive : 0 < value.val) :
    (Syntax.Core.LiteralForm.real (place := .top) .nonneg).denote Base.base value ≠
      NNReal.zero := by
  intro zero
  have below := (NNReal.ofRat_lt_iff 0 value.val (by decide) value.toNNRat.nonnegative).mpr positive
  rw [NNReal.ofRat_zero] at below
  change NNReal.lt NNReal.zero ((Syntax.Core.LiteralForm.real (place := .top) .nonneg).denote Base.base value) at below
  rw [zero] at below
  exact NNReal.lt_irrefl _ below

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.unit_space
    (evidence : Syntax.FirstOrder (ty% Unit)) : evidence.space = Space.discrete Unit :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.bool_space
    (evidence : Syntax.FirstOrder (ty% 𝔹)) : evidence.space = Space.discrete Bool :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.atom_space
    (evidence : Syntax.FirstOrder (ty% String)) : evidence.space = Space.discrete String :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.nat_space
    (evidence : Syntax.FirstOrder (ty% ℕ)) : evidence.space = Space.discrete Nat :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.real_space {domain : Syntax.Type.Domain}
    (evidence : Syntax.FirstOrder (.real domain)) : evidence.space = realSpace domain :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.nnreal_space
    (evidence : Syntax.FirstOrder (ty% ℝ≥0)) : evidence.space = nonnegativeBorel :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.unitInterval_space
    (evidence : Syntax.FirstOrder (ty% 𝕀)) : evidence.space = unitBorel :=
  rfl
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.index_space {shape : Syntax.Type.Shape}
    (evidence : Syntax.FirstOrder (ty% Fin shape)) :
    evidence.space = Space.discrete (Syntax.Type.Shape.Index shape) :=
  rfl

theorem congrBoth {α β γ : Type} (function : α → β → γ) {first first' : α}
    {second second' : β} (firstEqual : first = first') (secondEqual : second = second') :
    function first second = function first' second' := by
  subst firstEqual
  subst secondEqual
  rfl

end RePPL.Ch.Carrier.Space
