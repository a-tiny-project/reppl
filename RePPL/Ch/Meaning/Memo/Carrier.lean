module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.Memo
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Meaning.Space.Keys
public import RePPL.Ch.Carrier.Kernel.Rows
meta import Trust.Claim

@[expose] public section

/-! The first-order carrier facts of a finite-key memo table.

Finite-key memoization draws an explicit table whose carrier is built from
products, sums, and tensors of the body's result. This module gives that
table's value facts: every finite key is first order, reading a key from a
drawn table is a pure, measurable value, and the substitutions the draws run the
body under are measurable. It also gives the mass of a finite product kernel on
one table. Reading is deterministic: reading one key twice is the same phrase
applied twice to the same drawn table. Countable-key memoizers have a direct
arrow carrier in `CountableMemo`.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Carrier

open RePPL.Ch Probability.Measure Probability.Real

/-- Every finite key is countable, hence first order, so a key binder always
has a measurable space.

This and the two facts below are declared in `RePPL.Ch` rather than here, so
that `finite.firstOrder` and its neighbours resolve by dot notation on the
evidence. They belong to this module because they mention `FirstOrder`, which
only the continuous base defines. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Memo.FiniteKey.firstOrder
    {ty : Syntax.Type.Ty} (finite : Surface.Derived.Memo.FiniteKey ty) : Syntax.FirstOrder ty :=
  Syntax.Core.Key.firstOrder finite.key

/-- The memo table is first order whenever the body's result is. Its type is
built from products, sums, and tensors, and `FirstOrder` is closed under all
three. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Memo.FiniteKey.table_firstOrder :
    {ty : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      Syntax.FirstOrder result →
      Syntax.FirstOrder (finite.table result)
  | _, .unit, _, resultType => resultType
  | _, .bool, _, resultType => .product resultType resultType
  | _, .index shape, _, resultType => .tensor shape resultType
  | _, .product left right, _, resultType =>
      Surface.Derived.Memo.FiniteKey.table_firstOrder left
        (Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType)
  | _, .sum left right, _, resultType =>
      .product (Surface.Derived.Memo.FiniteKey.table_firstOrder left resultType)
        (Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType)

/-- The identity tensor of indices is pure. -/
@[trust_claim] theorem index_table_pure {shape : Syntax.Type.Shape} {context : Syntax.Core.Ctx} :
    Syntax.Core.Pure (Syntax.Core.Val.tabulate (shape := shape) (element := .index shape)
      (context := context) (Syntax.Core.Val.var .head)) :=
  rfl

/-- The identity tensor of indices is measurable: each coordinate reading is a
constant. -/
@[trust_claim] theorem index_table_measurable {shape : Syntax.Type.Shape}
    {context : Syntax.Core.Ctx} (environment : Carrier.Space.FirstOrderContext context) :
    Space.ValueMeasurable environment (.tensor shape (Syntax.FirstOrder.index shape))
      (Syntax.Core.Val.tabulate (Syntax.Core.Val.var .head)) index_table_pure :=
  Space.ValueMeasurable.tabulate (Space.ValueMeasurable.var
    (Carrier.Space.FirstOrderContext.cons (Syntax.FirstOrder.index shape) environment) .head)

/-- The lookup is admitted whenever the table and the key are. The projections
and injections it uses also demand that their types be total, which the
first-order evidence supplies. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Memo.FiniteKey.read_pure :
    {ty : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      {context : Syntax.Core.Ctx} →
      (resultType : Syntax.FirstOrder result) →
      (table : context ⊢ finite.table result) →
      Syntax.Core.Pure table →
      (key : context ⊢ ty) →
      Syntax.Core.Pure key →
      Syntax.Core.Pure (finite.read table key)
  | _, .unit, _, _, _, _, tablePure, _, _ => tablePure
  | _, .bool, _, _, resultType, _, tablePure, _, keyPure =>
      have projection := Bool.and_eq_true_iff.mpr
        ⟨resultType.total, Bool.and_eq_true_iff.mpr ⟨resultType.total, tablePure⟩⟩
      Bool.and_eq_true_iff.mpr ⟨keyPure, Bool.and_eq_true_iff.mpr ⟨projection, projection⟩⟩
  | _, .index _, _, _, _, _, tablePure, _, keyPure => Bool.and_eq_true_iff.mpr ⟨tablePure, keyPure⟩
  | _, .product left right, _, _, resultType, table, tablePure, key, keyPure =>
      have leftTotal := (Surface.Derived.Memo.FiniteKey.firstOrder left).total
      have rightTotal := (Surface.Derived.Memo.FiniteKey.firstOrder right).total
      have firstPure : Syntax.Core.Pure (Syntax.Core.Val.fst key) :=
        Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, keyPure⟩⟩
      have secondPure : Syntax.Core.Pure (Syntax.Core.Val.snd key) :=
        Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, keyPure⟩⟩
      Surface.Derived.Memo.FiniteKey.read_pure right resultType _
        (Surface.Derived.Memo.FiniteKey.read_pure left
          (Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType) table tablePure
          (Syntax.Core.Val.fst key) firstPure)
        (Syntax.Core.Val.snd key) secondPure
  | _, .sum left right, _, _, resultType, table, tablePure, _, keyPure =>
      have leftTable := Surface.Derived.Memo.FiniteKey.table_firstOrder left resultType
      have rightTable := Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType
      have firstPure : Syntax.Core.Pure (Syntax.Core.Val.fst table) := Bool.and_eq_true_iff.mpr
        ⟨leftTable.total, Bool.and_eq_true_iff.mpr ⟨rightTable.total, tablePure⟩⟩
      have secondPure : Syntax.Core.Pure (Syntax.Core.Val.snd table) := Bool.and_eq_true_iff.mpr
        ⟨leftTable.total, Bool.and_eq_true_iff.mpr ⟨rightTable.total, tablePure⟩⟩
      Bool.and_eq_true_iff.mpr ⟨keyPure,
        Bool.and_eq_true_iff.mpr
          ⟨Surface.Derived.Memo.FiniteKey.read_pure left resultType _
              ((Syntax.Core.Phrase.admitted_rename _ (Syntax.Binding.Renaming.weaken _)).trans
                firstPure)
              (Syntax.Core.Val.var .head) (Surface.Derived.Memo.FiniteKey.firstOrder left).total,
            Surface.Derived.Memo.FiniteKey.read_pure right resultType _
              ((Syntax.Core.Phrase.admitted_rename _ (Syntax.Binding.Renaming.weaken _)).trans
                secondPure)
              (Syntax.Core.Val.var .head) (Surface.Derived.Memo.FiniteKey.firstOrder right).total⟩⟩

/-- The lookup is measurable at every finite key. Each case is the
measurability of the form the lookup uses: a conditional at a boolean key, a
tensor reading at an index key, projections at a product, and a case split at a
sum. `FirstOrder` and `Pure` are both `Prop`, so the evidence the induction
hands a branch and the evidence that branch asks for agree by proof
irrelevance. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.read :
    {ty : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      {context : Syntax.Core.Ctx} →
      (environment : Carrier.Space.FirstOrderContext context) →
      (resultType : Syntax.FirstOrder result) →
      (table : context ⊢ finite.table result) →
      (tablePure : Syntax.Core.Pure table) →
      Space.ValueMeasurable environment (finite.table_firstOrder resultType) table tablePure →
      (key : context ⊢ ty) →
      (keyPure : Syntax.Core.Pure key) →
      Space.ValueMeasurable environment finite.firstOrder key keyPure →
      Space.ValueMeasurable environment resultType (finite.read table key)
        (Surface.Derived.Memo.FiniteKey.read_pure finite resultType table tablePure key keyPure)
  | _, .unit, _, _, _, _, _, _, tableMeasurable, _, _, _ => tableMeasurable
  | _, .bool, _, _, _, resultType, _, _, tableMeasurable, _, _, keyMeasurable =>
      Space.ValueMeasurable.ite keyMeasurable
        (Space.ValueMeasurable.snd (leftType := resultType) (rightType := resultType)
          tableMeasurable)
        (Space.ValueMeasurable.fst (leftType := resultType) (rightType := resultType)
          tableMeasurable)
  | _, .index _, _, _, _, _, _, _, tableMeasurable, _, _, keyMeasurable =>
      Space.ValueMeasurable.tensorIndex tableMeasurable keyMeasurable
  | _, .product left right, _, _, environment, resultType, table, tablePure, tableMeasurable,
      key, keyPure, keyMeasurable =>
      have componentPure : Bool →
          Syntax.Core.Pure key →
          Syntax.Core.Pure (Syntax.Core.Val.fst key) := fun _ pure =>
            Bool.and_eq_true_iff.mpr ⟨(Surface.Derived.Memo.FiniteKey.firstOrder left).total,
              Bool.and_eq_true_iff.mpr
                ⟨(Surface.Derived.Memo.FiniteKey.firstOrder right).total, pure⟩⟩
      Space.ValueMeasurable.read right environment resultType _
        (Surface.Derived.Memo.FiniteKey.read_pure left
          (Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType) table tablePure
          (Syntax.Core.Val.fst key) (componentPure true keyPure))
        (Space.ValueMeasurable.read left environment
          (Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType) table tablePure
          tableMeasurable (Syntax.Core.Val.fst key) (componentPure true keyPure)
          (Space.ValueMeasurable.fst (leftType := Surface.Derived.Memo.FiniteKey.firstOrder left)
            (rightType := Surface.Derived.Memo.FiniteKey.firstOrder right) keyMeasurable))
        (Syntax.Core.Val.snd key) (componentPure false keyPure)
        (Space.ValueMeasurable.snd (leftType := Surface.Derived.Memo.FiniteKey.firstOrder left)
          (rightType := Surface.Derived.Memo.FiniteKey.firstOrder right) keyMeasurable)
  | _, .sum left right, _, _, _, resultType, _, _, tableMeasurable, _, _, keyMeasurable =>
      Space.ValueMeasurable.sumCases (Surface.Derived.Memo.FiniteKey.firstOrder left)
        (Surface.Derived.Memo.FiniteKey.firstOrder right) keyMeasurable
        (Space.ValueMeasurable.read left _ resultType _ _
          (Space.ValueMeasurable.rename
            (Space.ValueMeasurable.fst
              (leftType := Surface.Derived.Memo.FiniteKey.table_firstOrder left resultType)
              (rightType := Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType)
              tableMeasurable)
            _ (Syntax.Binding.Renaming.weaken _))
          (Syntax.Core.Val.var .head) _ (Space.ValueMeasurable.var _ .head))
        (Space.ValueMeasurable.read right _ resultType _ _
          (Space.ValueMeasurable.rename
            (Space.ValueMeasurable.snd
              (leftType := Surface.Derived.Memo.FiniteKey.table_firstOrder left resultType)
              (rightType := Surface.Derived.Memo.FiniteKey.table_firstOrder right resultType)
              tableMeasurable)
            _ (Syntax.Binding.Renaming.weaken _))
          (Syntax.Core.Val.var .head) _ (Space.ValueMeasurable.var _ .head))

/-- The pair two sequenced draws return, as a value in the two draws' context. -/
abbrev pairOfDraws {first second : Syntax.Type.Ty} {context : Syntax.Core.Ctx} :
    (context, first, second) ⊢ first × second :=
  ch% firstDraw, secondDraw ⊢ (firstDraw, secondDraw)

theorem pairOfDraws_pure {first second : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (firstTotal : first.total = true) (secondTotal : second.total = true) :
    Syntax.Core.Pure (pairOfDraws (first := first) (second := second) (context := context)) :=
  Bool.and_eq_true_iff.mpr ⟨firstTotal, secondTotal⟩

/-! ### Every finite key draws

The draws at unit, bool, product, and sum keys run the body under a
substitution: the key literal at unit and bool, `uncurry` at a product, and
`inject` at each side of a sum. The three substitutions below are measurable
whenever their images are, so the body is read at the substituted
environment.
-/

/-- Replacing the newest variable by a measurable pure value is measurable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Measurable.Substitution.MeasurableSubstitution.single
    {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} (carrier : Syntax.FirstOrder bound)
    {value : context ⊢ bound} {pure : Syntax.Core.Pure value}
    (measurable : Space.ValueMeasurable environment carrier value pure) :
    Measurable.Substitution.MeasurableSubstitution
      (Carrier.Space.FirstOrderContext.cons carrier environment) environment
      (RePPL.Ch.Syntax.Binding.Substitution.single value) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar => exact Space.ValueMeasurable.var environment boundVar

/-- Splitting a product binder into its two components is measurable. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Measurable.Substitution.MeasurableSubstitution.uncurry
    {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} (leftType : Syntax.FirstOrder left)
    (rightType : Syntax.FirstOrder right) :
    Measurable.Substitution.MeasurableSubstitution
      (Carrier.Space.FirstOrderContext.cons (.product leftType rightType) environment)
      (Carrier.Space.FirstOrderContext.cons rightType
        (Carrier.Space.FirstOrderContext.cons leftType environment))
      Surface.Derived.Memo.FiniteKey.uncurry where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact Bool.and_eq_true_iff.mpr ⟨leftType.total, rightType.total⟩
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact Space.ValueMeasurable.pair
          (Space.ValueMeasurable.var
            (Carrier.Space.FirstOrderContext.cons rightType
              (Carrier.Space.FirstOrderContext.cons leftType environment))
            (.tail .head))
          (Space.ValueMeasurable.var
            (Carrier.Space.FirstOrderContext.cons rightType
              (Carrier.Space.FirstOrderContext.cons leftType environment))
            .head)
    | tail boundVar =>
        exact Space.ValueMeasurable.var
          (Carrier.Space.FirstOrderContext.cons rightType
            (Carrier.Space.FirstOrderContext.cons leftType environment))
          (.tail (.tail boundVar))

/-- Rebuilding a key from a narrower binder is measurable when the rebuilt key is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Measurable.Substitution.MeasurableSubstitution.inject
    {context : Syntax.Core.Ctx} {key source : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} (keyType : Syntax.FirstOrder key)
    (sourceType : Syntax.FirstOrder source) {built : (context, source) ⊢ key}
    {pure : Syntax.Core.Pure built}
    (measurable : Space.ValueMeasurable
      (Carrier.Space.FirstOrderContext.cons sourceType environment) keyType built pure) :
    Measurable.Substitution.MeasurableSubstitution
      (Carrier.Space.FirstOrderContext.cons keyType environment)
      (Carrier.Space.FirstOrderContext.cons sourceType environment)
      (Surface.Derived.Memo.FiniteKey.inject built) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar =>
        exact Space.ValueMeasurable.var
          (Carrier.Space.FirstOrderContext.cons sourceType environment) (.tail boundVar)

/-- `uncurry` reads the pair of its two new binders. -/
@[trust_claim] theorem uncurry_eval {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} (leftType : Syntax.FirstOrder left)
    (rightType : Syntax.FirstOrder right) (first : left.denote Carrier.Base.base)
    (second : right.denote Carrier.Base.base) (input : Syntax.Core.Env Carrier.Base.base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base
        Surface.Derived.Memo.FiniteKey.uncurry
        (Measurable.Substitution.MeasurableSubstitution.uncurry (environment := environment)
          leftType rightType).pure
        (second, (first, input)) = ((first, second), input) := by
  apply Syntax.Core.Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Syntax.Core.Var.get_tabulate]
  cases boundVar with
  | head =>
      change Syntax.Core.Phrase.eval Carrier.Base.base (Syntax.Core.Val.pair (Syntax.Core.Val.var (.tail .head)) (Syntax.Core.Val.var .head)) _ _ = _
      simp only [phrase_eval, Syntax.Core.Var.get]
  | tail boundVar =>
      change Syntax.Core.Phrase.eval Carrier.Base.base (Syntax.Core.Val.var (.tail (.tail boundVar))) _ _ = _
      simp only [phrase_eval, Syntax.Core.Var.get]

/-- `inject` reads the rebuilt key and keeps the captured environment. -/
@[trust_claim] theorem inject_eval {context : Syntax.Core.Ctx} {key source : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} (keyType : Syntax.FirstOrder key)
    (sourceType : Syntax.FirstOrder source) {built : (context, source) ⊢ key}
    {pure : Syntax.Core.Pure built}
    (measurable : Space.ValueMeasurable
      (Carrier.Space.FirstOrderContext.cons sourceType environment) keyType built pure)
    (value : source.denote Carrier.Base.base) (input : Syntax.Core.Env Carrier.Base.base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base
        (Surface.Derived.Memo.FiniteKey.inject built)
        (Measurable.Substitution.MeasurableSubstitution.inject (environment := environment) keyType
          sourceType measurable).pure
        (value, input) = (built.eval Carrier.Base.base pure (value, input), input) := by
  apply Syntax.Core.Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Syntax.Core.Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      change Syntax.Core.Phrase.eval Carrier.Base.base (Syntax.Core.Val.var (.tail boundVar)) _ _ = _
      simp only [phrase_eval, Syntax.Core.Var.get]

/-! ### The mass a draw puts on one table

A table is a finite object, so its law is fixed by the mass it puts on each
single table. That mass is a product with one factor per key, the body's mass
at that key on that key's entry, and the lemmas below compute it at every
finite key. The factors are listed in `FiniteKey.keys` order.
-/

/-- The product of one mass per listed key. -/
@[trust_claim] noncomputable def massProduct {α : Type} (keys : List α) (mass : α → ENNReal) :
    ENNReal :=
  keys.foldr (fun key total => ENNReal.mul (mass key) total) ENNReal.one

@[trust_claim] theorem massProduct_append {α : Type} (first second : List α) (mass : α → ENNReal) :
    massProduct (first ++ second) mass =
      ENNReal.mul (massProduct first mass) (massProduct second mass) := by
  induction first with
  | nil => exact (ENNReal.one_mul _).symm
  | cons key rest restEqual =>
      change ENNReal.mul (mass key) (massProduct (rest ++ second) mass) = _
      rw [restEqual]
      exact (ENNReal.mul_assoc _ _ _).symm

@[trust_claim] theorem massProduct_map {α β : Type} (function : β → α) (keys : List β)
    (mass : α → ENNReal) :
    massProduct (keys.map function) mass = massProduct keys fun key => mass (function key) := by
  induction keys with
  | nil => rfl
  | cons key rest restEqual =>
      change ENNReal.mul _ (massProduct (rest.map function) mass) = ENNReal.mul _ _
      rw [restEqual]
      rfl

@[trust_claim] theorem massProduct_congr {α : Type} {keys : List α} {left right : α → ENNReal}
    (same : ∀ key, key ∈ keys → left key = right key) :
    massProduct keys left = massProduct keys right := by
  induction keys with
  | nil => rfl
  | cons key rest restEqual =>
      change ENNReal.mul _ (massProduct rest left) = ENNReal.mul _ (massProduct rest right)
      rw [same key (List.Mem.head _),
        restEqual fun other member => same other (List.Mem.tail _ member)]

private theorem fin_singletons {result : Type} {target : Space result}
    (singletons : ∀ value, target.Measurable (Set.singleton value)) (extent : Nat)
    (table : Fin extent → result) :
    (Space.pi fun _ : Fin extent => target).Measurable (Set.singleton table) :=
  Space.Keys.singleton_pi Fin.val (fun _ _ same => Fin.ext same) target singletons table

private theorem shape_singletons {result : Type} {target : Space result}
    (singletons : ∀ value, target.Measurable (Set.singleton value)) (shape : Syntax.Type.Shape)
    (table : Syntax.Type.Shape.Index shape → result) :
    (Space.pi fun _ : Syntax.Type.Shape.Index shape => target).Measurable (Set.singleton table) :=
  Space.Keys.singleton_pi (Syntax.Countable.Enumeration.shapeIndex shape).encode
    (fun _ _ same => (Syntax.Countable.Enumeration.shapeIndex shape).encode_injective _ _ same)
    target singletons table

/-- A finite product's mass on one tuple is the product of its factors' masses
on the tuple's coordinates. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.finProduct_singleton
    {carrier result : Type} {source : Space carrier} {target : Space result}
    {grade : Syntax.Type.Grade} (singletons : ∀ value, target.Measurable (Set.singleton value)) :
    (extent : Nat) →
      (family : Fin extent → Carrier.Kernel.GradedKernel source target grade) →
      (input : carrier) →
      (table : Fin extent → result) →
      (Carrier.Kernel.GradedKernel.finProduct extent family).kernel input (Set.singleton table) =
        massProduct (List.finRange extent) fun coordinate =>
          (family coordinate).kernel input (Set.singleton (table coordinate))
  | 0, _, _, table => by
      change Measure.dirac _ (fun coordinate : Fin 0 => coordinate.elim0) (Set.singleton table) =
        ENNReal.one
      exact Measure.dirac_apply_of_mem _ _ (fin_singletons singletons 0 table)
        (funext fun coordinate => coordinate.elim0)
  | extent + 1, family, input, table => by
      change (Kernel.map ((family 0).pair _).kernel _ _) input (Set.singleton table) = _
      rw [Kernel.map_apply, Measure.map_apply _ _ _ (fin_singletons singletons _ table)]
      have preimage : Set.preimage
            (fun pair : result × (Fin extent → result) =>
              (Fin.cases pair.1 pair.2 : Fin (extent + 1) → result))
            (Set.singleton table) =
          Set.product (Set.singleton (table 0))
            (Set.singleton fun coordinate => table coordinate.succ) := by
        apply Set.ext
        intro pair
        constructor
        · intro same
          change (Fin.cases pair.1 pair.2 : Fin (extent + 1) → result) = table at same
          rw [← same]
          exact ⟨rfl, rfl⟩
        · intro same
          change pair.1 = table 0 ∧ pair.2 = fun coordinate => table coordinate.succ at same
          change (Fin.cases pair.1 pair.2 : Fin (extent + 1) → result) = table
          funext coordinate
          induction coordinate using Fin.cases with
          | zero => exact same.1
          | succ coordinate => exact congrFun same.2 coordinate
      rw [preimage, Carrier.Kernel.GradedKernel.pair_apply,
        Measure.prod_apply_product _ _ _ (singletons _) (fin_singletons singletons _ _),
        Carrier.Kernel.GradedKernel.finProduct_singleton singletons extent _ input _,
        List.finRange_succ]
      change _ = ENNReal.mul _ (massProduct (List.map Fin.succ (List.finRange extent)) _)
      rw [massProduct_map]

/-- A shaped product's mass on one tensor is the product, in enumeration order,
of its factors' masses on the tensor's entries. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.product_singleton
    {carrier result : Type} {source : Space carrier} {target : Space result}
    {grade : Syntax.Type.Grade} (singletons : ∀ value, target.Measurable (Set.singleton value))
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target grade)
    (input : carrier) (table : Syntax.Type.Shape.Index shape → result) :
    (Carrier.Kernel.GradedKernel.product shape family).kernel input (Set.singleton table) =
      massProduct (Syntax.Type.Shape.enumerate shape) fun index =>
        (family index).kernel input (Set.singleton (table index)) := by
  rw [Carrier.Kernel.GradedKernel.product_flat,
    Measure.map_apply _ _ _ (shape_singletons singletons shape table)]
  have preimage : Set.preimage (Carrier.Kernel.GradedKernel.readPositions shape)
        (Set.singleton table) =
      Set.singleton fun place => table (Syntax.Type.Shape.unposition shape place) := by
    apply Set.ext
    intro flat
    constructor
    · intro same
      change Carrier.Kernel.GradedKernel.readPositions shape flat = table at same
      funext place
      rw [← same]
      show flat place = flat (Syntax.Type.Shape.position shape
        (Syntax.Type.Shape.unposition shape place))
      rw [Syntax.Type.Shape.position_unposition]
    · intro same
      change flat = fun place => table (Syntax.Type.Shape.unposition shape place) at same
      change Carrier.Kernel.GradedKernel.readPositions shape flat = table
      funext index
      show flat (Syntax.Type.Shape.position shape index) = table index
      rw [same]
      exact congrArg table (Syntax.Type.Shape.unposition_position shape index)
  rw [preimage, Carrier.Kernel.GradedKernel.finProduct_singleton singletons,
    Syntax.Type.Shape.enumerate_positions,
    show List.ofFn (Syntax.Type.Shape.unposition shape) =
        (List.finRange (Syntax.Type.Shape.size shape)).map (Syntax.Type.Shape.unposition shape)
      from List.map_ofFn.symm,
    massProduct_map]

/-- Reading one key out of a table is measurable in the table. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Memo.FiniteKey.lookup_measurable :
    {ty : Syntax.Type.Ty} →
      (finite : Surface.Derived.Memo.FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      (resultType : Syntax.FirstOrder result) →
      (key : ty.denote Carrier.Base.base) →
      MeasurableMap (finite.table_firstOrder resultType).space resultType.space
        (fun table => finite.lookup table key)
  | _, .unit, _, _, _ => MeasurableMap.identity _
  | _, .bool, _, _, true => Space.second_measurable _ _
  | _, .bool, _, _, false => Space.first_measurable _ _
  | _, .index _, _, resultType, key => Space.coordinate_measurable (fun _ => resultType.space) key
  | _, .product left right, _, resultType, key =>
      MeasurableMap.comp (Surface.Derived.Memo.FiniteKey.lookup_measurable right resultType key.2)
        (Surface.Derived.Memo.FiniteKey.lookup_measurable left (right.table_firstOrder resultType)
          key.1)
  | _, .sum left _, _, resultType, .inl key =>
      MeasurableMap.comp (Surface.Derived.Memo.FiniteKey.lookup_measurable left resultType key)
        (Space.first_measurable _ _)
  | _, .sum _ right, _, resultType, .inr key =>
      MeasurableMap.comp (Surface.Derived.Memo.FiniteKey.lookup_measurable right resultType key)
        (Space.second_measurable _ _)

end RePPL.Ch.Meaning.Memo.Carrier
