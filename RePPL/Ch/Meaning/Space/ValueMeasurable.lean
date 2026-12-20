module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Carrier.Scalar
public import RePPL.Ch.Meaning.Space.Atoms
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Measurable pure values

The kernel semantics reads a pure source value as a map between first-order
carriers. `ValueMeasurable` asks that map to be measurable, and the lemmas
below discharge it constructor by constructor.
-/

namespace RePPL.Ch.Meaning.Space.ValueMeasurable

open Probability.Measure Probability.Measure.Real Probability.Real

theorem both {first second : Bool} (left : first = true) (right : second = true) :
    (first && second) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

/-- Measurability is indexed by the actual pure source value, its `Pure`
evidence, and its context. -/
abbrev _root_.RePPL.Ch.Meaning.Space.ValueMeasurable {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (environment : Carrier.Space.FirstOrderContext context)
    (result : Syntax.FirstOrder ty) (value : context ⊢ ty) (pure : Syntax.Core.Pure value) : Prop :=
  MeasurableMap environment.space result.space (value.eval Carrier.Base.base pure)

namespace ValueMeasurable

/-- Source variables are measurable coordinate projections. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.var {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (environment : Carrier.Space.FirstOrderContext context)
    (boundVar : Syntax.Core.Var context ty) :
    ValueMeasurable environment (environment.lookup boundVar) (.var boundVar)
      (environment.lookup boundVar).total := by
  simp only [ValueMeasurable, phrase_eval]
  induction boundVar with
  | head => exact Space.first_measurable _ _
  | tail boundVar induction =>
      exact MeasurableMap.comp (induction environment.2) (Space.second_measurable _ _)

/-- Unit literals are measurable in every first-order context. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.unit {context : Syntax.Core.Ctx}
    (environment : Carrier.Space.FirstOrderContext context) :
    ValueMeasurable environment .unit .unit rfl :=
  MeasurableMap.constant _ _ ()

/-- Boolean literals are measurable in every first-order context. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.bool {context : Syntax.Core.Ctx}
    (environment : Carrier.Space.FirstOrderContext context) (value : Bool) :
    ValueMeasurable environment .bool (.bool value) rfl := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.constant _ _ value

/-- Atom literals are measurable in every first-order context. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.atom {context : Syntax.Core.Ctx}
    (environment : Carrier.Space.FirstOrderContext context) (value : String) :
    ValueMeasurable environment .atom (.atom value) rfl := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.constant _ _ value

/-- Natural literals are measurable in every first-order context. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.nat {context : Syntax.Core.Ctx}
    (environment : Carrier.Space.FirstOrderContext context) (value : Nat) :
    ValueMeasurable environment .nat (.nat value) rfl := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.constant _ _ value

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.nullary
    {context : Syntax.Core.Ctx} (environment : Carrier.Space.FirstOrderContext context)
    {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result) :
    ValueMeasurable environment op.firstOrder (.nullary op) rfl := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.constant _ _ (op.eval Carrier.Base.base)

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.literal
    {context : Syntax.Core.Ctx} (environment : Carrier.Space.FirstOrderContext context)
    {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
    ValueMeasurable environment form.firstOrder (.literal form value) rfl := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.constant _ _ (form.denote Carrier.Base.base value)

/-- Pairing preserves the source-indexed measurable interpretation. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.pair
    {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {leftType : Syntax.FirstOrder left}
    {rightType : Syntax.FirstOrder right} {leftValue : context ⊢ left}
    {rightValue : context ⊢ right} {leftPure : Syntax.Core.Pure leftValue}
    {rightPure : Syntax.Core.Pure rightValue}
    (leftMeasurable : ValueMeasurable environment leftType leftValue leftPure)
    (rightMeasurable : ValueMeasurable environment rightType rightValue rightPure) :
    ValueMeasurable environment (.product leftType rightType) (.pair leftValue rightValue)
      (both leftPure rightPure) := by
  simp only [ValueMeasurable, phrase_eval]
  exact Space.pair_measurable leftMeasurable rightMeasurable

/-- First projection preserves the source-indexed measurable interpretation. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.fst {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {leftType : Syntax.FirstOrder left} {rightType : Syntax.FirstOrder right}
    {value : context ⊢ left × right} {pure : Syntax.Core.Pure value}
    (measurable : ValueMeasurable environment (.product leftType rightType) value pure) :
    ValueMeasurable environment leftType (.fst value)
      (both leftType.total (both rightType.total pure)) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp (Space.first_measurable _ _) measurable

/-- Second projection preserves the source-indexed measurable interpretation. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.snd {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {leftType : Syntax.FirstOrder left} {rightType : Syntax.FirstOrder right}
    {value : context ⊢ left × right} {pure : Syntax.Core.Pure value}
    (measurable : ValueMeasurable environment (.product leftType rightType) value pure) :
    ValueMeasurable environment rightType (.snd value)
      (both leftType.total (both rightType.total pure)) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp (Space.second_measurable _ _) measurable

/-- Branch selection along a measurable Boolean preserves value measurability. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.ite {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {result : Syntax.FirstOrder ty} {condition : context ⊢ 𝔹} {thenValue elseValue : context ⊢ ty}
    {conditionPure : Syntax.Core.Pure condition} {thenPure : Syntax.Core.Pure thenValue}
    {elsePure : Syntax.Core.Pure elseValue}
    (conditionMeasurable : ValueMeasurable environment .bool condition conditionPure)
    (thenMeasurable : ValueMeasurable environment result thenValue thenPure)
    (elseMeasurable : ValueMeasurable environment result elseValue elsePure) :
    ValueMeasurable environment result (.ite condition thenValue elseValue)
      (both conditionPure (both thenPure elsePure)) := by
  intro region regionMeasurable
  have trueMeasurable : environment.space.Measurable
      (fun input => condition.eval Carrier.Base.base conditionPure input = true) :=
    conditionMeasurable (Space.discrete_measurable (Set.singleton true))
  have falseMeasurable : environment.space.Measurable
      (fun input => condition.eval Carrier.Base.base conditionPure input = false) :=
    conditionMeasurable (Space.discrete_measurable (Set.singleton false))
  have combined := environment.space.union
    (environment.space.inter trueMeasurable (thenMeasurable regionMeasurable))
    (environment.space.inter falseMeasurable (elseMeasurable regionMeasurable))
  have same : Set.preimage
        ((Syntax.Core.Val.ite condition thenValue elseValue).eval Carrier.Base.base
          (both conditionPure (both thenPure elsePure)))
        region =
      Set.union
        (Set.inter (fun input => condition.eval Carrier.Base.base conditionPure input = true)
          (Set.preimage (thenValue.eval Carrier.Base.base thenPure) region))
        (Set.inter (fun input => condition.eval Carrier.Base.base conditionPure input = false)
          (Set.preimage (elseValue.eval Carrier.Base.base elsePure) region)) := by
    apply Set.ext
    intro input
    cases equal : condition.eval Carrier.Base.base conditionPure input <;>
      simp [phrase_eval, equal, Set.preimage, Set.union, Set.inter]
  rw [same]
  exact combined

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.unary
    {context : Syntax.Core.Ctx} {environment : Carrier.Space.FirstOrderContext context}
    {operand result : Syntax.Type.Ty} {resultType : Syntax.FirstOrder result}
    (op : Syntax.Core.UnaryOp operand result) {child : context ⊢ operand}
    {pure : Syntax.Core.Pure child}
    (measurable : ValueMeasurable environment op.operand_firstOrder child pure) :
    ValueMeasurable environment resultType (.unary op child) pure := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp
    (Carrier.Scalar.unary_eval_measurable op op.operand_firstOrder resultType) measurable

/-- Equality of naturals is measurable. An event's preimage is the union, over
the left operand's value, of the inputs where the left operand takes that value
and the comparison lands in the event; both pieces are measurable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.natEq
    {context : Syntax.Core.Ctx} {environment : Carrier.Space.FirstOrderContext context}
    {left right : context ⊢ ℕ} {leftPure : Syntax.Core.Pure left}
    {rightPure : Syntax.Core.Pure right}
    (leftMeasurable : ValueMeasurable environment .nat left leftPure)
    (rightMeasurable : ValueMeasurable environment .nat right rightPure) :
    ValueMeasurable environment .bool (.natEq left right) (both leftPure rightPure) := by
  intro event _
  have equal : Set.preimage
        ((Syntax.Core.Val.natEq left right).eval Carrier.Base.base (both leftPure rightPure))
        event =
      Set.iUnion (fun n =>
        Set.inter (Set.preimage (left.eval Carrier.Base.base leftPure) fun m => m = n)
          (Set.preimage (right.eval Carrier.Base.base rightPure) fun m =>
            event (Nat.beq n m))) := by
    apply Set.ext
    intro input
    simp only [phrase_eval]
    exact ⟨fun member => ⟨left.eval Carrier.Base.base leftPure input, rfl, member⟩,
      fun ⟨n, selected, member⟩ => by
        change event (Nat.beq (left.eval Carrier.Base.base leftPure input) (right.eval Carrier.Base.base rightPure input))
        rw [selected]
        exact member⟩
  rw [equal]
  exact environment.space.iUnion fun _ =>
    environment.space.inter (leftMeasurable trivial) (rightMeasurable trivial)

/-- A row of two naturals is measurable at any result, by the argument of
`natEq`: an event's preimage is the union, over the left operand's value, of
the inputs where the left operand takes that value and the row lands in the
event. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.natRow
    {context : Syntax.Core.Ctx} {environment : Carrier.Space.FirstOrderContext context}
    {result : Syntax.Type.Ty} {resultType : Syntax.FirstOrder result}
    (op : Syntax.Core.BinaryOp .nat .nat result) {left right : context ⊢ ℕ}
    {leftPure : Syntax.Core.Pure left} {rightPure : Syntax.Core.Pure right}
    (leftMeasurable : ValueMeasurable environment .nat left leftPure)
    (rightMeasurable : ValueMeasurable environment .nat right rightPure) :
    ValueMeasurable environment resultType (.binary op left right) (both leftPure rightPure) := by
  intro event _
  have equal : Set.preimage
        ((Syntax.Core.Phrase.binary op left right).eval Carrier.Base.base (both leftPure rightPure))
        event =
      Set.iUnion (fun n =>
        Set.inter (Set.preimage (left.eval Carrier.Base.base leftPure) fun m => m = n)
          (Set.preimage (right.eval Carrier.Base.base rightPure) fun m =>
            event (op.eval Carrier.Base.base n m))) := by
    apply Set.ext
    intro input
    simp only [phrase_eval]
    exact ⟨fun member => ⟨left.eval Carrier.Base.base leftPure input, rfl, member⟩,
      fun ⟨n, selected, member⟩ => by
        change event (op.eval Carrier.Base.base (left.eval Carrier.Base.base leftPure input) (right.eval Carrier.Base.base rightPure input))
        rw [selected]
        exact member⟩
  rw [equal]
  exact environment.space.iUnion fun _ =>
    environment.space.inter (leftMeasurable trivial) (rightMeasurable trivial)

/-- A binary operation of measurable operands is measurable, by the lemma of
its row. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.binary
    {context : Syntax.Core.Ctx} {environment : Carrier.Space.FirstOrderContext context}
    {left right result : Syntax.Type.Ty} {resultType : Syntax.FirstOrder result}
    (op : Syntax.Core.BinaryOp left right result) {leftValue : context ⊢ left}
    {rightValue : context ⊢ right} {leftPure : Syntax.Core.Pure leftValue}
    {rightPure : Syntax.Core.Pure rightValue}
    (leftMeasurable : ValueMeasurable environment op.left_firstOrder leftValue leftPure)
    (rightMeasurable : ValueMeasurable environment op.right_firstOrder rightValue rightPure) :
    ValueMeasurable environment resultType (.binary op leftValue rightValue)
      (both leftPure rightPure) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp
    (Carrier.Scalar.binary_eval_measurable op op.left_firstOrder op.right_firstOrder resultType)
    (Space.pair_measurable leftMeasurable rightMeasurable)

/-- Left sum injection preserves the source-indexed measurable interpretation. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.inl {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {leftType : Syntax.FirstOrder left} (rightType : Syntax.FirstOrder right)
    {value : context ⊢ left} {pure : Syntax.Core.Pure value}
    (measurable : ValueMeasurable environment leftType value pure) :
    ValueMeasurable environment (.sum leftType rightType) (.inl value)
      (both leftType.total (both rightType.total pure)) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp (MeasurableMap.inl _ _) measurable

/-- Right sum injection preserves the source-indexed measurable interpretation. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.inr {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    (leftType : Syntax.FirstOrder left) {rightType : Syntax.FirstOrder right}
    {value : context ⊢ right} {pure : Syntax.Core.Pure value}
    (measurable : ValueMeasurable environment rightType value pure) :
    ValueMeasurable environment (.sum leftType rightType) (.inr value)
      (both leftType.total (both rightType.total pure)) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp (MeasurableMap.inr _ _) measurable

/-- Value sum elimination preserves the branch payload and its captured environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.sumCases
    {context : Syntax.Core.Ctx} {left right ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} (leftType : Syntax.FirstOrder left)
    (rightType : Syntax.FirstOrder right) {result : Syntax.FirstOrder ty}
    {scrutinee : context ⊢ left ⊕ right} {first : (context, left) ⊢ ty}
    {second : (context, right) ⊢ ty} {scrutineePure : Syntax.Core.Pure scrutinee}
    {firstPure : Syntax.Core.Pure first} {secondPure : Syntax.Core.Pure second}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee scrutineePure)
    (firstMeasurable : ValueMeasurable (Carrier.Space.FirstOrderContext.cons leftType environment)
      result first firstPure)
    (secondMeasurable : ValueMeasurable (Carrier.Space.FirstOrderContext.cons rightType environment)
      result second secondPure) :
    ValueMeasurable environment result (.sumCases scrutinee first second)
      (both scrutineePure (both firstPure secondPure)) := by
  have equal : (Syntax.Core.Val.sumCases scrutinee first second).eval Carrier.Base.base
        (both scrutineePure (both firstPure secondPure)) =
      fun input =>
        Sum.elim (first.eval Carrier.Base.base firstPure) (second.eval Carrier.Base.base secondPure)
          (Sum.elim (fun value => Sum.inl (value, input)) (fun value => Sum.inr (value, input))
            (scrutinee.eval Carrier.Base.base scrutineePure input)) := by
    funext input
    simp only [phrase_eval]
    cases scrutinee.eval Carrier.Base.base scrutineePure input <;> rfl
  rw [ValueMeasurable, equal]
  exact MeasurableMap.comp (MeasurableMap.sum_elim firstMeasurable secondMeasurable)
    (MeasurableMap.comp
      (Space.distribute_sum_measurable leftType.space rightType.space environment.space)
      (Space.pair_measurable measurable (MeasurableMap.identity environment.space)))

/-- A tabulated tensor is measurable one coordinate at a time. The product
space is generated by its coordinate readings, and each reading is the body at
a fixed index. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.tabulate
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context}
    {elementType : Syntax.FirstOrder element} {body : (context, Fin shape) ⊢ element}
    {pure : Syntax.Core.Pure body}
    (measurable : ValueMeasurable (Carrier.Space.FirstOrderContext.cons (.index shape) environment)
      elementType body pure) :
    ValueMeasurable environment (.tensor shape elementType) (.tabulate body) pure := by
  simp only [ValueMeasurable, phrase_eval]
  exact Space.pi_measurable fun index =>
    MeasurableMap.comp measurable
      (Space.pair_measurable (MeasurableMap.constant _ _ index)
        (MeasurableMap.identity environment.space))

/-- A finite union of measurable sets is measurable. -/
private theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.fold_union_measurable {α β : Type}
    (space : Space α) (family : β → Set α) (measurable : ∀ value, space.Measurable (family value)) :
    (values : List β) →
      space.Measurable (values.foldr (fun value rest => Set.union (family value) rest) Set.empty)
  | [] => space.empty
  | value :: rest =>
      space.union (measurable value) (fold_union_measurable space family measurable rest)

/-- A point of a finite union lies in one of its listed pieces. -/
private theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.fold_union_iff {α β : Type}
    (family : β → Set α) (point : α) :
    (values : List β) →
      ((values.foldr (fun value rest => Set.union (family value) rest) Set.empty) point ↔
        ∃ value ∈ values, family value point)
  | [] => ⟨fun empty => empty.elim, fun ⟨_, member, _⟩ => nomatch member⟩
  | value :: rest => by
      constructor
      · rintro (here | there)
        · exact ⟨value, List.Mem.head _, here⟩
        · obtain ⟨inner, member, holds⟩ := (fold_union_iff family point rest).mp there
          exact ⟨inner, List.Mem.tail _ member, holds⟩
      · rintro ⟨inner, member, holds⟩
        cases member with
        | head => exact Or.inl holds
        | tail _ member =>
            exact Or.inr ((fold_union_iff family point rest).mpr ⟨inner, member, holds⟩)

/-- Reading a measurable tensor at a measurable index is measurable. The index
type is finite and discrete, so the preimage splits into one piece per index of
the shape: where the index takes that value, the reading is a coordinate of the
tensor. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.tensorIndex
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context}
    {elementType : Syntax.FirstOrder element} {tensor : context ⊢ element^shape}
    {index : context ⊢ Fin shape} {tensorPure : Syntax.Core.Pure tensor}
    {indexPure : Syntax.Core.Pure index}
    (tensorMeasurable : ValueMeasurable environment (.tensor shape elementType) tensor tensorPure)
    (indexMeasurable : ValueMeasurable environment (.index shape) index indexPure) :
    ValueMeasurable environment elementType (.tensorIndex tensor index)
      (both tensorPure indexPure) := by
  intro region regionMeasurable
  let pieces : Syntax.Type.Shape.Index shape →
      Set (Syntax.Core.Env Carrier.Base.base context) := fun position =>
        Set.inter (fun input => index.eval Carrier.Base.base indexPure input = position)
          (Set.preimage (fun input => tensor.eval Carrier.Base.base tensorPure input position)
            region)
  have same : Set.preimage
        ((Syntax.Core.Val.tensorIndex tensor index).eval Carrier.Base.base
          (both tensorPure indexPure))
        region =
      (Syntax.Type.Shape.enumerate shape).foldr
        (fun position rest => Set.union (pieces position) rest) Set.empty := by
    apply Set.ext
    intro input
    simp only [phrase_eval]
    rw [fold_union_iff pieces input (Syntax.Type.Shape.enumerate shape)]
    constructor
    · intro member
      exact ⟨index.eval Carrier.Base.base indexPure input, Syntax.Type.Shape.mem_enumerate shape _,
        rfl, member⟩
    · rintro ⟨position, _, selected, member⟩
      show region (tensor.eval Carrier.Base.base tensorPure input
        (index.eval Carrier.Base.base indexPure input))
      rw [selected]
      exact member
  rw [same]
  refine fold_union_measurable environment.space pieces (fun position => ?_) _
  exact environment.space.inter
    (indexMeasurable (Space.discrete_measurable (Set.singleton position)))
    (MeasurableMap.comp (Space.coordinate_measurable _ position) tensorMeasurable regionMeasurable)

/-- Any function of two measurable finite indices is measurable. Partition
by the left index, then read the corresponding preimage through the right. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.indexPairMap {α β : Type}
    {source : Space α} {target : Space β} {leftShape rightShape : Syntax.Type.Shape}
    {left : α → Syntax.Type.Shape.Index leftShape} {right : α → Syntax.Type.Shape.Index rightShape}
    (function : Syntax.Type.Shape.Index leftShape → Syntax.Type.Shape.Index rightShape → β)
    (leftMeasurable : MeasurableMap source (Space.discrete _) left)
    (rightMeasurable : MeasurableMap source (Space.discrete _) right) :
    MeasurableMap source target (fun input => function (left input) (right input)) := by
  intro region _
  let pieces := fun position =>
    Set.inter (fun input => left input = position)
      (fun input => region (function position (right input)))
  have same : Set.preimage (fun input => function (left input) (right input)) region =
      (Syntax.Type.Shape.enumerate leftShape).foldr
        (fun position rest => Set.union (pieces position) rest) Set.empty := by
    apply Set.ext
    intro input
    rw [fold_union_iff pieces input (Syntax.Type.Shape.enumerate leftShape)]
    constructor
    · intro member
      exact ⟨left input, Syntax.Type.Shape.mem_enumerate leftShape _, rfl, member⟩
    · rintro ⟨position, _, equal, member⟩
      change region (function (left input) (right input))
      rw [equal]
      exact member
  rw [same]
  exact fold_union_measurable source pieces
    (fun position =>
      source.inter (leftMeasurable (Space.discrete_measurable (Set.singleton position)))
        (rightMeasurable
          (Space.discrete_measurable (fun index => region (function position index)))))
    _

/-- Index equality is one map of two finite indices. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.indexEq
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape}
    {environment : Carrier.Space.FirstOrderContext context} {left right : context ⊢ Fin shape}
    {leftPure : Syntax.Core.Pure left} {rightPure : Syntax.Core.Pure right}
    (leftMeasurable : ValueMeasurable environment (.index shape) left leftPure)
    (rightMeasurable : ValueMeasurable environment (.index shape) right rightPure) :
    ValueMeasurable environment .bool (.indexEq left right) (both leftPure rightPure) := by
  simp only [ValueMeasurable, phrase_eval]
  exact indexPairMap (Syntax.Type.Shape.indexEqual shape) leftMeasurable rightMeasurable

/-- Checked arithmetic is measurable into its nested sum of index spaces. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.indexArith
    {context : Syntax.Core.Ctx} {n m : Nat} {environment : Carrier.Space.FirstOrderContext context}
    (op : Syntax.Core.IndexArith) {left : context ⊢ Fin [n]} {right : context ⊢ Fin [m]}
    {leftPure : Syntax.Core.Pure left} {rightPure : Syntax.Core.Pure right}
    (leftMeasurable : ValueMeasurable environment (.index [n]) left leftPure)
    (rightMeasurable : ValueMeasurable environment (.index [m]) right rightPure) :
    ValueMeasurable environment (.sum (.sum (.index [n]) (.index [n])) (.index [n]))
      (.indexArith op left right) (both leftPure rightPure) := by
  simp only [ValueMeasurable, phrase_eval]
  exact indexPairMap (Syntax.Core.IndexArith.eval op) leftMeasurable rightMeasurable

/-- A reduction of a measurable numeric tensor is measurable. Each carrier's
reduction is measurable in the tensor's coordinates, and the product space makes
every coordinate reading measurable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.reduce
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context}
    {elementType : Syntax.FirstOrder element} (op : Syntax.Core.Reduction)
    (numeric : Syntax.Core.Numeric element) {tensor : context ⊢ element^shape}
    {pure : Syntax.Core.Pure tensor}
    (measurable : ValueMeasurable environment (.tensor shape elementType) tensor pure) :
    ValueMeasurable environment elementType (.reduce op numeric tensor) pure := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp (Carrier.Scalar.reduce_eval_measurable op numeric elementType shape)
    measurable

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.weight
    {context : Syntax.Core.Ctx} {environment : Carrier.Space.FirstOrderContext context}
    {value : context ⊢ ℝ≥0} {pure : Syntax.Core.Pure value}
    (measurable : ValueMeasurable environment (.real .nonneg) value pure) :
    ENNRealMeasurable environment.space
      (fun input => ENNReal.finite (value.eval Carrier.Base.base pure input)) :=
  Carrier.Space.ennreal_of_nnreal_measurable (measurable)

end ValueMeasurable

/-! ### Atom comparison and redexes -/

theorem atomEq_pure {context : Syntax.Core.Ctx} {left right : context ⊢ String}
    (leftPure : Syntax.Core.Pure left) (rightPure : Syntax.Core.Pure right) :
    Syntax.Core.Pure (Syntax.Core.Phrase.atomEq left right) :=
  Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩

/-- Atom equality is measurable, because equality of countable atoms is jointly
measurable (`HigherOrder.atomEqual_measurable`). -/
@[trust_claim] theorem atomEq {context : Syntax.Core.Ctx}
    {environment : Carrier.Space.FirstOrderContext context} {left right : context ⊢ String}
    {leftPure : Syntax.Core.Pure left} {rightPure : Syntax.Core.Pure right}
    (leftMeasurable : ValueMeasurable environment .atom left leftPure)
    (rightMeasurable : ValueMeasurable environment .atom right rightPure) :
    ValueMeasurable environment .bool (.atomEq left right) (atomEq_pure leftPure rightPure) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp Atoms.atomEqual_measurable
    (Space.pair_measurable leftMeasurable rightMeasurable)

/-- A redex of an abstraction evaluates to its body at the argument and the
captured environment. -/
@[trust_claim] theorem Phrase.eval_beta {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} {body : (context, argument) ⊢ result}
    {value : context ⊢ argument}
    (pure : Syntax.Core.Pure (Syntax.Core.Phrase.app (.lam body) value))
    (input : Syntax.Core.Env Carrier.Base.base context) :
    (Syntax.Core.Phrase.app (.lam body) value).eval Carrier.Base.base pure input =
      body.eval Carrier.Base.base
        (Syntax.Core.Pure.right (Syntax.Core.Pure.right (Syntax.Core.Pure.left pure)))
        (value.eval Carrier.Base.base (Syntax.Core.Pure.right pure) input, input) := by
  simp only [phrase_eval]

theorem beta_pure {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    {body : (context, argument) ⊢ result} {value : context ⊢ argument}
    (argumentType : Syntax.FirstOrder argument) (resultType : Syntax.FirstOrder result)
    (bodyPure : Syntax.Core.Pure body) (valuePure : Syntax.Core.Pure value) :
    Syntax.Core.Pure (Syntax.Core.Phrase.app (.lam body) value) :=
  Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr
        ⟨argumentType.total, Bool.and_eq_true_iff.mpr ⟨resultType.total, bodyPure⟩⟩,
      valuePure⟩

/-- A redex of an abstraction over a first-order argument is measurable when its
body is, at the extended environment, and its argument is (`Phrase.eval_beta`). -/
@[trust_claim] theorem beta {context : Syntax.Core.Ctx}
    {environment : Carrier.Space.FirstOrderContext context} {argument result : Syntax.Type.Ty}
    {argumentType : Syntax.FirstOrder argument} {resultType : Syntax.FirstOrder result}
    {body : (context, argument) ⊢ result} {value : context ⊢ argument}
    {bodyPure : Syntax.Core.Pure body} {valuePure : Syntax.Core.Pure value}
    (bodyMeasurable : ValueMeasurable
      (Carrier.Space.FirstOrderContext.cons argumentType environment) resultType body bodyPure)
    (valueMeasurable : ValueMeasurable environment argumentType value valuePure) :
    ValueMeasurable environment resultType (Syntax.Core.Phrase.app (.lam body) value)
      (beta_pure argumentType resultType bodyPure valuePure) := by
  simp only [ValueMeasurable, phrase_eval]
  exact MeasurableMap.comp bodyMeasurable
    (Space.pair_measurable valueMeasurable (MeasurableMap.identity environment.space))

end RePPL.Ch.Meaning.Space.ValueMeasurable
