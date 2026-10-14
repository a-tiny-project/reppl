import RePPL.Ch.Memo
import RePPL.Ch.Semantics.Renaming
import RePPL.Ch.Semantics.Keys
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The continuous reading of a finite-key memo table.

This module interprets the explicit table used by finite-key memoization.
Its carrier is built from products, sums, and tensors of the body's result.
Countable-key memoizers have a direct arrow carrier and source rule in
`CountableMemo`, at every first-order result. The finite-key construction here
keeps its existing table representation and lookup. At a `Bool` result
`CountableMemo` proves the two agree: the drawn table, read as a function on its
key, has the carrier's law.

An index key is the case the brief names. Its draw is one `vmap`, so its
meaning is the product kernel `Meaning.vmap` already builds and this module
adds no measure theory to it. The other finite keys draw by a chain of binds,
and their meaning is the corresponding chain of `Meaning.bind`.

Reading is deterministic. `FiniteKey.read` is a value, so a read contributes a
`Meaning.ret` and no mass moves: reading one key twice is the same phrase
applied twice to the same drawn table, and reading every key of a boolean table
recovers the table itself. That is why sharing needs no lemma here.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open RePPL.Ch Problib.Measure Problib.Real

/-- Every finite key is countable, hence first order, so a key binder always
has a measurable space.

This and the two facts below are declared in `RePPL.Ch` rather than here, so
that `finite.firstOrder` and its neighbours resolve by dot notation on the
evidence. They belong to this module because they mention `FirstOrder`, which
only the continuous base defines. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.firstOrder {ty : Ty} (finite : FiniteKey ty) : FirstOrder ty :=
  Countable.firstOrder finite.key.countable

/-- The memo table is first order whenever the body's result is. Its type is
built from products, sums, and tensors, and `FirstOrder` is closed under all
three. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.table_firstOrder : {ty : Ty} → (finite : FiniteKey ty) → {result : Ty} →
    FirstOrder result → FirstOrder (finite.table result)
  | _, .unit, _, resultType => resultType
  | _, .bool, _, resultType => .product resultType resultType
  | _, .index shape, _, resultType => .tensor shape resultType
  | _, .product left right, _, resultType =>
      FiniteKey.table_firstOrder left (FiniteKey.table_firstOrder right resultType)
  | _, .sum left right, _, resultType =>
      .product (FiniteKey.table_firstOrder left resultType)
        (FiniteKey.table_firstOrder right resultType)

/-- The identity tensor of indices is pure. -/
@[trust_claim] theorem index_table_pure {shape : Shape} {context : Ctx} :
    Pure (Val.tabulate (shape := shape) (element := .index shape)
      (context := context) (Val.var .head)) :=
  rfl

/-- The identity tensor of indices is measurable: each coordinate reading is a
constant. -/
@[trust_claim] theorem index_table_measurable {shape : Shape} {context : Ctx}
    (environment : FirstOrderContext context) :
    ValueMeasurable environment (.tensor shape (FirstOrder.index shape))
      (Val.tabulate (Val.var .head)) index_table_pure :=
  ValueMeasurable.tabulate
    (ValueMeasurable.var (FirstOrderContext.cons (FirstOrder.index shape) environment) .head)

/-- An index key's draw is one `vmap`, so its meaning is the product kernel.

This is the rule the brief names, and it is exactly `Derivation.vmap` at the
identity tensor of indices: the body runs once per index, at that index, and
independently of every other one.
-/
@[trust_claim] theorem Derivation.draws_index {shape : Shape} {ty : Ty} {context : Ctx}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : (context, Fin shape) ⊢ Prob ty}
    {bodyMeaning : Meaning (FirstOrderContext.cons (FirstOrder.index shape) environment)
      result .prob}
    (bodyDerivation : Derivation body bodyMeaning) :
    Derivation (FiniteKey.draws (.index shape) body)
      (Meaning.vmap (FirstOrder.index shape) (Val.tabulate (Val.var .head))
        (index_table_measurable environment) bodyMeaning) :=
  Derivation.vmap (FirstOrder.index shape) (index_table_measurable environment) bodyDerivation

/-- The lookup is admitted whenever the table and the key are. The projections
and injections it uses also demand that their types be total, which the
first-order evidence supplies. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.read_pure : {ty : Ty} → (finite : FiniteKey ty) → {result : Ty} →
    {context : Ctx} → (resultType : FirstOrder result) →
    (table : context ⊢ finite.table result) → Pure table →
    (key : context ⊢ ty) → Pure key → Pure (finite.read table key)
  | _, .unit, _, _, _, _, tablePure, _, _ => tablePure
  | _, .bool, _, _, resultType, _, tablePure, _, keyPure =>
      have projection := Bool.and_eq_true_iff.mpr
        ⟨resultType.total, Bool.and_eq_true_iff.mpr ⟨resultType.total, tablePure⟩⟩
      Bool.and_eq_true_iff.mpr ⟨keyPure, Bool.and_eq_true_iff.mpr ⟨projection, projection⟩⟩
  | _, .index _, _, _, _, _, tablePure, _, keyPure =>
      Bool.and_eq_true_iff.mpr ⟨tablePure, keyPure⟩
  | _, .product left right, _, _, resultType, table, tablePure, key, keyPure =>
      have leftTotal := (FiniteKey.firstOrder left).total
      have rightTotal := (FiniteKey.firstOrder right).total
      have firstPure : Pure (Val.fst key) :=
        Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, keyPure⟩⟩
      have secondPure : Pure (Val.snd key) :=
        Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, keyPure⟩⟩
      FiniteKey.read_pure right resultType _
        (FiniteKey.read_pure left (FiniteKey.table_firstOrder right resultType) table tablePure
          (Val.fst key) firstPure)
        (Val.snd key) secondPure
  | _, .sum left right, _, _, resultType, table, tablePure, _, keyPure =>
      have leftTable := FiniteKey.table_firstOrder left resultType
      have rightTable := FiniteKey.table_firstOrder right resultType
      have firstPure : Pure (Val.fst table) :=
        Bool.and_eq_true_iff.mpr ⟨leftTable.total,
          Bool.and_eq_true_iff.mpr ⟨rightTable.total, tablePure⟩⟩
      have secondPure : Pure (Val.snd table) :=
        Bool.and_eq_true_iff.mpr ⟨leftTable.total,
          Bool.and_eq_true_iff.mpr ⟨rightTable.total, tablePure⟩⟩
      Bool.and_eq_true_iff.mpr ⟨keyPure, Bool.and_eq_true_iff.mpr
        ⟨FiniteKey.read_pure left resultType _
            ((Phrase.admitted_rename _ (Renaming.weaken _)).trans firstPure)
            (Val.var .head) (FiniteKey.firstOrder left).total,
          FiniteKey.read_pure right resultType _
            ((Phrase.admitted_rename _ (Renaming.weaken _)).trans secondPure)
            (Val.var .head) (FiniteKey.firstOrder right).total⟩⟩

/-- The lookup is measurable at every finite key. Each case is the
measurability of the form the lookup uses: a conditional at a boolean key, a
tensor reading at an index key, projections at a product, and a case split at a
sum. `FirstOrder` and `Pure` are both `Prop`, so the evidence the induction
hands a branch and the evidence that branch asks for agree by proof
irrelevance. -/
@[trust_claim] theorem ValueMeasurable.read : {ty : Ty} → (finite : FiniteKey ty) → {result : Ty} →
    {context : Ctx} → (environment : FirstOrderContext context) →
    (resultType : FirstOrder result) → (table : context ⊢ finite.table result) →
    (tablePure : Pure table) →
    ValueMeasurable environment (finite.table_firstOrder resultType) table tablePure →
    (key : context ⊢ ty) → (keyPure : Pure key) →
    ValueMeasurable environment finite.firstOrder key keyPure →
    ValueMeasurable environment resultType (finite.read table key)
      (FiniteKey.read_pure finite resultType table tablePure key keyPure)
  | _, .unit, _, _, _, _, _, _, tableMeasurable, _, _, _ => tableMeasurable
  | _, .bool, _, _, _, resultType, _, _, tableMeasurable, _, _, keyMeasurable =>
      ValueMeasurable.ite keyMeasurable
        (ValueMeasurable.snd (leftType := resultType) (rightType := resultType) tableMeasurable)
        (ValueMeasurable.fst (leftType := resultType) (rightType := resultType) tableMeasurable)
  | _, .index _, _, _, _, _, _, _, tableMeasurable, _, _, keyMeasurable =>
      ValueMeasurable.tensorIndex tableMeasurable keyMeasurable
  | _, .product left right, _, _, environment, resultType, table, tablePure, tableMeasurable,
      key, keyPure, keyMeasurable =>
      have componentPure : Bool → Pure key → Pure (Val.fst key) := fun _ pure =>
        Bool.and_eq_true_iff.mpr ⟨(FiniteKey.firstOrder left).total,
          Bool.and_eq_true_iff.mpr ⟨(FiniteKey.firstOrder right).total, pure⟩⟩
      ValueMeasurable.read right environment resultType _
        (FiniteKey.read_pure left (FiniteKey.table_firstOrder right resultType) table tablePure
          (Val.fst key) (componentPure true keyPure))
        (ValueMeasurable.read left environment (FiniteKey.table_firstOrder right resultType)
          table tablePure tableMeasurable (Val.fst key) (componentPure true keyPure)
          (ValueMeasurable.fst
            (leftType := FiniteKey.firstOrder left) (rightType := FiniteKey.firstOrder right)
            keyMeasurable))
        (Val.snd key) (componentPure false keyPure)
        (ValueMeasurable.snd
          (leftType := FiniteKey.firstOrder left) (rightType := FiniteKey.firstOrder right)
          keyMeasurable)
  | _, .sum left right, _, _, _, resultType, _, _, tableMeasurable, _, _, keyMeasurable =>
      ValueMeasurable.sumCases (FiniteKey.firstOrder left) (FiniteKey.firstOrder right)
        keyMeasurable
        (ValueMeasurable.read left _ resultType _ _
          (ValueMeasurable.rename
            (ValueMeasurable.fst (leftType := FiniteKey.table_firstOrder left resultType)
              (rightType := FiniteKey.table_firstOrder right resultType) tableMeasurable)
            _ (Renaming.weaken _))
          (Val.var .head) _ (ValueMeasurable.var _ .head))
        (ValueMeasurable.read right _ resultType _ _
          (ValueMeasurable.rename
            (ValueMeasurable.snd (leftType := FiniteKey.table_firstOrder left resultType)
              (rightType := FiniteKey.table_firstOrder right resultType) tableMeasurable)
            _ (Renaming.weaken _))
          (Val.var .head) _ (ValueMeasurable.var _ .head))

/-- The pair two sequenced draws return, as a value in the two draws' context. -/
private abbrev pairOfDraws {first second : Ty} {context : Ctx} :
    (context, first, second) ⊢ first × second :=
  Val.pair (Val.var (.tail .head)) (Val.var .head)

private theorem pairOfDraws_pure {first second : Ty} {context : Ctx}
    (firstTotal : first.total = true) (secondTotal : second.total = true) :
    Pure (pairOfDraws (first := first) (second := second) (context := context)) :=
  Bool.and_eq_true_iff.mpr ⟨firstTotal, secondTotal⟩

private theorem pairOfDraws_measurable {first second : Ty} {context : Ctx}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (secondType : FirstOrder second) :
    ValueMeasurable
      (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
      (.product firstType secondType) pairOfDraws
      (pairOfDraws_pure firstType.total secondType.total) :=
  ValueMeasurable.pair
    (ValueMeasurable.var
      (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
      (.tail .head))
    (ValueMeasurable.var
      (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment)) .head)

/-- A boolean key's draw is the two instantiated bodies bound in sequence and
paired. The two binders are disjoint, so the pair's law is the product of the
two draws' laws, and the entry a key reads was drawn by the body at that key.

The weakened second derivation is not an extra assumption: `Derivation.rename`
supplies it from the body's own derivation at `true`.
-/
@[trust_claim] theorem Derivation.draws_bool {ty : Ty} {context : Ctx}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : (context, 𝔹) ⊢ Prob ty}
    {atFalse atTrue : Meaning environment result .prob}
    (falseDerivation : Derivation (body.instantiate (Val.bool false)) atFalse)
    (trueDerivation : Derivation (body.instantiate (Val.bool true)) atTrue) :
    Derivation (FiniteKey.draws .bool body)
      (atFalse.bind
        ((atTrue.rename (FirstOrderContext.cons result environment) (Renaming.weaken ty)).bind
          (Meaning.ret pairOfDraws (pairOfDraws_measurable environment result result)))) :=
  Derivation.bind falseDerivation
    (Derivation.bind
      (trueDerivation.rename (FirstOrderContext.cons result environment) (Renaming.weaken ty))
      (Derivation.ret pairOfDraws (pairOfDraws_measurable environment result result)))

/-! ### Every finite key draws

The draws at unit, bool, product, and sum keys run the body under a
substitution: the key literal at unit and bool, `uncurry` at a product, and
`inject` at each side of a sum. The three substitutions below are measurable
whenever their images are, so `Derivation.subst` reads the body's own kernel
at the substituted environment and every finite key has a draws derivation.
-/

/-- Replacing the newest variable by a measurable pure value is measurable. -/
@[trust_claim] theorem MeasurableSubstitution.single {context : Ctx} {bound : Ty}
    {environment : FirstOrderContext context} (carrier : FirstOrder bound)
    {value : context ⊢ bound} {pure : Pure value}
    (measurable : ValueMeasurable environment carrier value pure) :
    MeasurableSubstitution (FirstOrderContext.cons carrier environment) environment
      (RePPL.Ch.Substitution.single value) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar => exact ValueMeasurable.var environment boundVar

/-- Splitting a product binder into its two components is measurable. -/
@[trust_claim] theorem MeasurableSubstitution.uncurry {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) :
    MeasurableSubstitution (FirstOrderContext.cons (.product leftType rightType) environment)
      (FirstOrderContext.cons rightType (FirstOrderContext.cons leftType environment))
      FiniteKey.uncurry where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact Bool.and_eq_true_iff.mpr ⟨leftType.total, rightType.total⟩
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact ValueMeasurable.pair
          (ValueMeasurable.var
            (FirstOrderContext.cons rightType (FirstOrderContext.cons leftType environment))
            (.tail .head))
          (ValueMeasurable.var
            (FirstOrderContext.cons rightType (FirstOrderContext.cons leftType environment)) .head)
    | tail boundVar =>
        exact ValueMeasurable.var
          (FirstOrderContext.cons rightType (FirstOrderContext.cons leftType environment))
          (.tail (.tail boundVar))

/-- Rebuilding a key from a narrower binder is measurable when the rebuilt key is. -/
@[trust_claim] theorem MeasurableSubstitution.inject {context : Ctx} {key source : Ty}
    {environment : FirstOrderContext context} (keyType : FirstOrder key)
    (sourceType : FirstOrder source) {built : (context, source) ⊢ key} {pure : Pure built}
    (measurable : ValueMeasurable (FirstOrderContext.cons sourceType environment) keyType built pure) :
    MeasurableSubstitution (FirstOrderContext.cons keyType environment)
      (FirstOrderContext.cons sourceType environment) (FiniteKey.inject built) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons sourceType environment) (.tail boundVar)

/-- `uncurry` reads the pair of its two new binders. -/
@[trust_claim] theorem uncurry_eval {context : Ctx} {left right : Ty} {environment : FirstOrderContext context}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (first : left.denote base) (second : right.denote base) (input : Env base context) :
    RePPL.Ch.Substitution.eval base FiniteKey.uncurry
        (MeasurableSubstitution.uncurry (environment := environment) leftType rightType).pure
        (second, (first, input)) =
      ((first, second), input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

/-- `inject` reads the rebuilt key and keeps the captured environment. -/
@[trust_claim] theorem inject_eval {context : Ctx} {key source : Ty} {environment : FirstOrderContext context}
    (keyType : FirstOrder key) (sourceType : FirstOrder source)
    {built : (context, source) ⊢ key} {pure : Pure built}
    (measurable : ValueMeasurable (FirstOrderContext.cons sourceType environment) keyType built pure)
    (value : source.denote base) (input : Env base context) :
    RePPL.Ch.Substitution.eval base (FiniteKey.inject built)
        (MeasurableSubstitution.inject (environment := environment) keyType sourceType
          measurable).pure (value, input) =
      (built.eval base pure (value, input), input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

/-- The draws at every finite key, from any interpretation of the body.

Each case is the source rule its draws are written in. Unit and bool keys
substitute the key literal, an index key is one `vmap`, a product key draws the
right tables under each left key through `uncurry`, and a sum key draws each
side under its injection and pairs the two tables.
-/
@[trust_claim] noncomputable def _root_.RePPL.Ch.FiniteKey.drawsInterpretation : {ty : Ty} →
    (finite : FiniteKey ty) → {result : Ty} → {context : Ctx} →
    {environment : FirstOrderContext context} → {resultType : FirstOrder result} →
    {body : (context, ty) ⊢ Prob result} →
    Interpretation (FirstOrderContext.cons finite.firstOrder environment) resultType body →
    Interpretation environment (finite.table_firstOrder resultType) (finite.draws body)
  | _, .unit, _, _, environment, _, _, interpretation =>
      interpretation.subst environment _
        (MeasurableSubstitution.single .unit (ValueMeasurable.unit environment))
  | _, .bool, _, _, environment, _, _, interpretation =>
      ⟨_, Derivation.draws_bool
        (interpretation.subst environment _
          (MeasurableSubstitution.single .bool (ValueMeasurable.bool environment false))).derivation
        (interpretation.subst environment _
          (MeasurableSubstitution.single .bool (ValueMeasurable.bool environment true))).derivation⟩
  | _, .index _, _, _, _, _, _, interpretation =>
      ⟨_, Derivation.draws_index interpretation.derivation⟩
  | _, .product left right, _, _, environment, _, _, interpretation =>
      FiniteKey.drawsInterpretation left (environment := environment)
        (FiniteKey.drawsInterpretation right
          (environment := FirstOrderContext.cons (FiniteKey.firstOrder left) environment)
        (interpretation.subst
          (FirstOrderContext.cons (FiniteKey.firstOrder right)
            (FirstOrderContext.cons (FiniteKey.firstOrder left) environment))
          FiniteKey.uncurry
          (MeasurableSubstitution.uncurry (environment := environment)
            (FiniteKey.firstOrder left) (FiniteKey.firstOrder right))))
  | _, .sum left right, _, _, environment, resultType, _, interpretation =>
      (FiniteKey.drawsInterpretation left (environment := environment) (interpretation.subst
          (FirstOrderContext.cons (FiniteKey.firstOrder left) environment) _
          (MeasurableSubstitution.inject (environment := environment) (.sum (FiniteKey.firstOrder left) (FiniteKey.firstOrder right))
            (FiniteKey.firstOrder left)
            (ValueMeasurable.inl (FiniteKey.firstOrder right)
              (ValueMeasurable.var (FirstOrderContext.cons (FiniteKey.firstOrder left) environment)
                .head))))).bind
        (((FiniteKey.drawsInterpretation right (environment := environment) (interpretation.subst
            (FirstOrderContext.cons (FiniteKey.firstOrder right) environment) _
            (MeasurableSubstitution.inject (environment := environment) (.sum (FiniteKey.firstOrder left) (FiniteKey.firstOrder right))
              (FiniteKey.firstOrder right)
              (ValueMeasurable.inr (FiniteKey.firstOrder left)
                (ValueMeasurable.var (FirstOrderContext.cons (FiniteKey.firstOrder right) environment)
                  .head))))).rename
            (FirstOrderContext.cons (FiniteKey.table_firstOrder left resultType) environment)
            (Renaming.weaken _)).bind
          (Interpretation.ret pairOfDraws
            (pairOfDraws_measurable environment (FiniteKey.table_firstOrder left resultType)
              (FiniteKey.table_firstOrder right resultType))))

/-! ### The mass a draw puts on one table

A table is a finite object, so its law is fixed by the mass it puts on each
single table. That mass is a product with one factor per key, the body's mass
at that key on that key's entry, and the lemmas below compute it at every
finite key. The factors are listed in `FiniteKey.keys` order.
-/

/-- The product of one mass per listed key. -/
@[trust_claim] noncomputable def massProduct {α : Type} (keys : List α) (mass : α → ENNReal) : ENNReal :=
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

@[trust_claim] theorem massProduct_map {α β : Type} (function : β → α) (keys : List β) (mass : α → ENNReal) :
    massProduct (keys.map function) mass = massProduct keys fun key => mass (function key) := by
  induction keys with
  | nil => rfl
  | cons key rest restEqual =>
      change ENNReal.mul _ (massProduct (rest.map function) mass) = ENNReal.mul _ _
      rw [restEqual]
      rfl

@[trust_claim] theorem massProduct_flatMap {α β : Type} (keys : List β) (family : β → List α)
    (mass : α → ENNReal) :
    massProduct (keys.flatMap family) mass = massProduct keys fun key => massProduct (family key) mass := by
  induction keys with
  | nil => rfl
  | cons key rest restEqual =>
      rw [List.flatMap_cons, massProduct_append, restEqual]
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

private theorem singleton_pair {α β : Type} (first : α) (second : β) :
    Set.singleton (first, second) = Set.product (Set.singleton first) (Set.singleton second) := by
  apply Set.ext
  intro other
  exact ⟨fun same => ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩,
    fun same => Prod.ext same.1 same.2⟩

/-- Two draws bound in sequence and paired are independent: the pair's mass on
a rectangle is the product of the two draws' masses on its sides. The second
draw is weakened past the first, so it cannot read it. -/
private theorem pairOfDraws_product {context : Ctx} {first second : Ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {secondType : FirstOrder second} (left : Meaning environment firstType .prob)
    (right : Meaning environment secondType .prob) (input : Env base context)
    {leftSet : Set (first.denote base)} {rightSet : Set (second.denote base)}
    (leftMeasurable : firstType.space.Measurable leftSet)
    (rightMeasurable : secondType.space.Measurable rightSet) :
    (left.bind ((right.rename (FirstOrderContext.cons firstType environment)
        (Renaming.weaken first)).bind
      (Meaning.ret pairOfDraws (pairOfDraws_measurable environment firstType secondType)))).kernel
        input (Set.product leftSet rightSet) =
      ENNReal.mul (left.kernel input leftSet) (right.kernel input rightSet) := by
  have joint : (left.bind ((right.rename (FirstOrderContext.cons firstType environment)
        (Renaming.weaken first)).bind
      (Meaning.ret pairOfDraws (pairOfDraws_measurable environment firstType secondType)))).kernel
        input = Measure.prod (left.kernel input) (right.kernel input) (right.sfinite.measure input) := by
    rw [Meaning.bind_apply, Measure.prod, Measure.semiproduct]
    apply congrArg (Measure.bind (left.kernel input))
    apply Kernel.ext
    intro value
    have renamed : (right.rename (FirstOrderContext.cons firstType environment)
        (Renaming.weaken first)).kernel ((value, input) : Env base (first :: context)) =
          right.kernel input := by
      change right.kernel (Renaming.eval base (Renaming.weaken first)
        ((value, input) : Env base (first :: context))) = _
      exact congrArg (fun environment => right.kernel environment) (Renaming.eval_tail base value input)
    rw [Kernel.precomp_apply, Meaning.bind_apply, Kernel.attach_apply, Kernel.const_apply, renamed,
      ← Measure.bind_deterministic]
    rfl
  rw [joint]
  exact Measure.prod_apply_product _ _ _ leftMeasurable rightMeasurable

/-- The paired draws' mass on one pair is the product of the two draws' masses. -/
private theorem pairOfDraws_singleton {context : Ctx} {first second : Ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {secondType : FirstOrder second} (left : Meaning environment firstType .prob)
    (right : Meaning environment secondType .prob) (input : Env base context)
    (firstValue : first.denote base) (secondValue : second.denote base)
    (leftMeasurable : firstType.space.Measurable (Set.singleton firstValue))
    (rightMeasurable : secondType.space.Measurable (Set.singleton secondValue)) :
    (left.bind ((right.rename (FirstOrderContext.cons firstType environment)
        (Renaming.weaken first)).bind
      (Meaning.ret pairOfDraws (pairOfDraws_measurable environment firstType secondType)))).kernel
        input (Set.singleton (firstValue, secondValue)) =
      ENNReal.mul (left.kernel input (Set.singleton firstValue))
        (right.kernel input (Set.singleton secondValue)) := by
  have product := pairOfDraws_product left right input leftMeasurable rightMeasurable
  rw [← singleton_pair] at product
  exact product

private theorem fin_singletons {result : Type} {target : Space result}
    (singletons : ∀ value, target.Measurable (Set.singleton value)) (extent : Nat)
    (table : Fin extent → result) :
    (Space.pi fun _ : Fin extent => target).Measurable (Set.singleton table) :=
  singleton_pi Fin.val (fun _ _ same => Fin.ext same) target singletons table

private theorem shape_singletons {result : Type} {target : Space result}
    (singletons : ∀ value, target.Measurable (Set.singleton value)) (shape : Shape)
    (table : Shape.Index shape → result) :
    (Space.pi fun _ : Shape.Index shape => target).Measurable (Set.singleton table) :=
  singleton_pi (Enumeration.shapeIndex shape).encode
    (fun _ _ same => (Enumeration.shapeIndex shape).encode_injective _ _ same) target singletons table

/-- A finite product's mass on one tuple is the product of its factors' masses
on the tuple's coordinates. -/
@[trust_claim] theorem GradedKernel.finProduct_singleton {carrier result : Type} {source : Space carrier}
    {target : Space result} {grade : Grade}
    (singletons : ∀ value, target.Measurable (Set.singleton value)) :
    (extent : Nat) → (family : Fin extent → GradedKernel source target grade) →
      (input : carrier) → (table : Fin extent → result) →
      (GradedKernel.finProduct extent family).kernel input (Set.singleton table) =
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
          (fun pair : result × (Fin extent → result) => (Fin.cases pair.1 pair.2 : Fin (extent + 1) → result))
          (Set.singleton table) =
          Set.product (Set.singleton (table 0)) (Set.singleton fun coordinate => table coordinate.succ) := by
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
      rw [preimage, GradedKernel.pair_apply,
        Measure.prod_apply_product _ _ _ (singletons _) (fin_singletons singletons _ _),
        GradedKernel.finProduct_singleton singletons extent _ input _, List.finRange_succ]
      change _ = ENNReal.mul _ (massProduct (List.map Fin.succ (List.finRange extent)) _)
      rw [massProduct_map]

/-- A shaped product's mass on one tensor is the product, in enumeration order,
of its factors' masses on the tensor's entries. -/
@[trust_claim] theorem GradedKernel.product_singleton {carrier result : Type} {source : Space carrier}
    {target : Space result} {grade : Grade}
    (singletons : ∀ value, target.Measurable (Set.singleton value)) :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target grade) →
      (input : carrier) → (table : Shape.Index shape → result) →
      (GradedKernel.product shape family).kernel input (Set.singleton table) =
        massProduct (Shape.enumerate shape) fun index =>
          (family index).kernel input (Set.singleton (table index))
  | [], family, input, table => by
      change (Kernel.map (family ()).kernel _ _) input (Set.singleton table) = _
      rw [Kernel.map_apply, Measure.map_apply _ _ _ (shape_singletons singletons [] table)]
      have preimage : Set.preimage (fun (value : result) (_ : Shape.Index []) => value)
          (Set.singleton table) = Set.singleton (table ()) := by
        apply Set.ext
        intro value
        exact ⟨fun same => congrFun same (), fun same => funext fun () => same⟩
      rw [preimage]
      exact (ENNReal.mul_one _).symm
  | extent :: rest, family, input, table => by
      change (Kernel.map (GradedKernel.finProduct _ _).kernel _ _) input (Set.singleton table) = _
      rw [Kernel.map_apply, Measure.map_apply _ _ _ (shape_singletons singletons _ table)]
      have preimage : Set.preimage
          (fun (tables : Fin extent → Shape.Index rest → result)
            (index : Fin extent × Shape.Index rest) => tables index.1 index.2)
          (Set.singleton table) =
          Set.singleton fun coordinate index => table (coordinate, index) := by
        apply Set.ext
        intro tables
        constructor
        · intro same
          funext coordinate index
          exact congrFun same (coordinate, index)
        · intro same
          funext index
          exact congrFun (congrFun same index.1) index.2
      erw [preimage]
      rw [GradedKernel.finProduct_singleton (shape_singletons singletons rest)]
      change _ = massProduct (List.flatMap _ (List.finRange extent)) _
      rw [massProduct_flatMap]
      apply massProduct_congr
      intro coordinate _
      rw [GradedKernel.product_singleton singletons rest _ input _, massProduct_map]

/-- The drawn table's mass on one table is the product, over every key, of the
body's mass at that key on that key's entry. The entries are countable, so each
factor is the mass of a measurable singleton. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.drawsInterpretation_singleton : {ty : Ty} →
    (finite : FiniteKey ty) → {result : Ty} → (entriesCountable : Countable result) →
    {context : Ctx} → {environment : FirstOrderContext context} →
    {body : (context, ty) ⊢ Prob result} →
    (interpretation : Interpretation (FirstOrderContext.cons finite.firstOrder environment)
      entriesCountable.firstOrder body) →
    (input : Env base context) → (entries : ty.denote base → result.denote base) →
    (finite.drawsInterpretation (environment := environment) interpretation).meaning.kernel input
        (Set.singleton (finite.tabulate entries)) =
      massProduct (finite.keys base) fun key =>
        interpretation.meaning.kernel (key, input) (Set.singleton (entries key))
  | _, .unit, _, _, _, environment, _, interpretation, input, entries => by
      change interpretation.meaning.kernel (RePPL.Ch.Substitution.eval base _
          (MeasurableSubstitution.single .unit (ValueMeasurable.unit environment)).pure input)
        (Set.singleton (entries ())) = ENNReal.mul _ ENNReal.one
      rw [RePPL.Ch.Substitution.eval_single base _ rfl _ input, ENNReal.mul_one]
      rfl
  | _, .bool, result, entriesCountable, _, environment, _, interpretation, input, entries => by
      refine (pairOfDraws_singleton _ _ input (entries false) (entries true)
        (entriesCountable.firstOrder.singleton_measurable _)
        (entriesCountable.firstOrder.singleton_measurable _)).trans ?_
      change ENNReal.mul
          (interpretation.meaning.kernel (RePPL.Ch.Substitution.eval base _
            (MeasurableSubstitution.single .bool (ValueMeasurable.bool environment false)).pure
            input) _)
          (interpretation.meaning.kernel (RePPL.Ch.Substitution.eval base _
            (MeasurableSubstitution.single .bool (ValueMeasurable.bool environment true)).pure
            input) _) =
        ENNReal.mul _ (ENNReal.mul _ ENNReal.one)
      rw [RePPL.Ch.Substitution.eval_single base _ rfl _ input,
        RePPL.Ch.Substitution.eval_single base _ rfl _ input, ENNReal.mul_one]
      rfl
  | _, .index shape, _, entriesCountable, _, _, _, _, input, entries =>
      GradedKernel.product_singleton entriesCountable.firstOrder.singleton_measurable shape _ input
        entries
  | _, .product left right, _, entriesCountable, _, environment, _, interpretation, input,
      entries => by
      refine (FiniteKey.drawsInterpretation_singleton left (right.tableCountable entriesCountable)
        (environment := environment)
        (FiniteKey.drawsInterpretation right
          (environment := FirstOrderContext.cons (FiniteKey.firstOrder left) environment)
          (interpretation.subst
            (FirstOrderContext.cons (FiniteKey.firstOrder right)
              (FirstOrderContext.cons (FiniteKey.firstOrder left) environment))
            FiniteKey.uncurry
            (MeasurableSubstitution.uncurry (environment := environment)
              (FiniteKey.firstOrder left) (FiniteKey.firstOrder right))))
        input (fun first => right.tabulate fun second => entries (first, second))).trans ?_
      change _ = massProduct (List.flatMap _ (left.keys base)) _
      rw [massProduct_flatMap]
      apply massProduct_congr
      intro first _
      rw [FiniteKey.drawsInterpretation_singleton right entriesCountable
        (environment := FirstOrderContext.cons (FiniteKey.firstOrder left) environment),
        massProduct_map]
      apply massProduct_congr
      intro second _
      change interpretation.meaning.kernel
        (RePPL.Ch.Substitution.eval base FiniteKey.uncurry
          (MeasurableSubstitution.uncurry (environment := environment)
            (FiniteKey.firstOrder left) (FiniteKey.firstOrder right)).pure
          (second, (first, input))) _ = _
      rw [uncurry_eval (environment := environment) (FiniteKey.firstOrder left)
        (FiniteKey.firstOrder right)]
  | _, .sum left right, result, entriesCountable, _, environment, _, interpretation, input,
      entries => by
      refine (pairOfDraws_singleton _ _ input _ _
        ((left.table_firstOrder entriesCountable.firstOrder).singleton_measurable
          (left.tabulate fun key => entries (.inl key)))
        ((right.table_firstOrder entriesCountable.firstOrder).singleton_measurable
          (right.tabulate fun key => entries (.inr key)))).trans ?_
      rw [FiniteKey.drawsInterpretation_singleton left entriesCountable (environment := environment),
        FiniteKey.drawsInterpretation_singleton right entriesCountable (environment := environment)]
      refine Eq.trans ?_ (massProduct_append (List.map Sum.inl (left.keys base))
        (List.map Sum.inr (right.keys base)) _).symm
      rw [massProduct_map, massProduct_map]
      congr 1
      · apply massProduct_congr
        intro key _
        change interpretation.meaning.kernel
          (RePPL.Ch.Substitution.eval base (FiniteKey.inject _)
            (MeasurableSubstitution.inject (environment := environment)
              (.sum (FiniteKey.firstOrder left) (FiniteKey.firstOrder right))
              (FiniteKey.firstOrder left)
              (ValueMeasurable.inl (FiniteKey.firstOrder right)
                (ValueMeasurable.var (FirstOrderContext.cons (FiniteKey.firstOrder left) environment)
                  .head))).pure (key, input)) _ = _
        rw [inject_eval (environment := environment)
          (.sum (FiniteKey.firstOrder left) (FiniteKey.firstOrder right)) (FiniteKey.firstOrder left)
          (ValueMeasurable.inl (FiniteKey.firstOrder right)
            (ValueMeasurable.var (FirstOrderContext.cons (FiniteKey.firstOrder left) environment)
              .head))]
        rfl
      · apply massProduct_congr
        intro key _
        change interpretation.meaning.kernel
          (RePPL.Ch.Substitution.eval base (FiniteKey.inject _)
            (MeasurableSubstitution.inject (environment := environment)
              (.sum (FiniteKey.firstOrder left) (FiniteKey.firstOrder right))
              (FiniteKey.firstOrder right)
              (ValueMeasurable.inr (FiniteKey.firstOrder left)
                (ValueMeasurable.var (FirstOrderContext.cons (FiniteKey.firstOrder right) environment)
                  .head))).pure (key, input)) _ = _
        rw [inject_eval (environment := environment)
          (.sum (FiniteKey.firstOrder left) (FiniteKey.firstOrder right)) (FiniteKey.firstOrder right)
          (ValueMeasurable.inr (FiniteKey.firstOrder left)
            (ValueMeasurable.var (FirstOrderContext.cons (FiniteKey.firstOrder right) environment)
              .head))]
        rfl

/-- The singleton masses hold for every derivation of the draws, not only the
one `drawsInterpretation` builds, because two derivations of one program have
one kernel. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.draws_singleton {ty : Ty} (finite : FiniteKey ty)
    {result : Ty} (entriesCountable : Countable result) {context : Ctx}
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob result}
    (interpretation : Interpretation (FirstOrderContext.cons finite.firstOrder environment)
      entriesCountable.firstOrder body)
    {tableMeaning : Meaning environment (finite.table_firstOrder entriesCountable.firstOrder) .prob}
    (drawn : Derivation (finite.draws body) tableMeaning)
    (input : Env base context) (entries : ty.denote base → result.denote base) :
    tableMeaning.kernel input (Set.singleton (finite.tabulate entries)) =
      massProduct (finite.keys base) fun key =>
        interpretation.meaning.kernel (key, input) (Set.singleton (entries key)) := by
  rw [Derivation.functional drawn
    (finite.drawsInterpretation (environment := environment) interpretation).derivation]
  exact finite.drawsInterpretation_singleton entriesCountable interpretation input entries

/-- Reading one key out of a table is measurable in the table. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.lookup_measurable : {ty : Ty} → (finite : FiniteKey ty) →
    {result : Ty} → (resultType : FirstOrder result) → (key : ty.denote base) →
    MeasurableMap (finite.table_firstOrder resultType).space resultType.space
      (fun table => finite.lookup table key)
  | _, .unit, _, _, _ => MeasurableMap.identity _
  | _, .bool, _, _, true => Space.second_measurable _ _
  | _, .bool, _, _, false => Space.first_measurable _ _
  | _, .index _, _, resultType, key =>
      Space.coordinate_measurable (fun _ => resultType.space) key
  | _, .product left right, _, resultType, key =>
      MeasurableMap.comp (FiniteKey.lookup_measurable right resultType key.2)
        (FiniteKey.lookup_measurable left (right.table_firstOrder resultType) key.1)
  | _, .sum left _, _, resultType, .inl key =>
      MeasurableMap.comp (FiniteKey.lookup_measurable left resultType key)
        (Space.first_measurable _ _)
  | _, .sum _ right, _, resultType, .inr key =>
      MeasurableMap.comp (FiniteKey.lookup_measurable right resultType key)
        (Space.second_measurable _ _)

/-- The syntactic lookup evaluates to the semantic one. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.lookup_eval : {ty : Ty} → (finite : FiniteKey ty) →
    {result : Ty} → {context : Ctx} → (resultType : FirstOrder result) →
    (table : context ⊢ finite.table result) → (tablePure : Pure table) →
    (key : context ⊢ ty) → (keyPure : Pure key) → (input : Env base context) →
    (finite.read table key).eval base (finite.read_pure resultType table tablePure key keyPure) input =
      finite.lookup (table.eval base tablePure input) (key.eval base keyPure input)
  | _, .unit, _, _, _, _, _, _, _, _ => rfl
  | _, .bool, _, _, _, _, _, key, keyPure, input => by
      simp only [FiniteKey.read, FiniteKey.lookup, Phrase.eval]
      cases key.eval base keyPure input <;> rfl
  | _, .index _, _, _, _, _, _, _, _, _ => rfl
  | _, .product left right, _, _, resultType, table, tablePure, key, keyPure, input => by
      have leftTotal := (FiniteKey.firstOrder left).total
      have rightTotal := (FiniteKey.firstOrder right).total
      have componentPure : Pure (Val.fst key) :=
        Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, keyPure⟩⟩
      have secondPure : Pure (Val.snd key) :=
        Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, keyPure⟩⟩
      have innerPure := FiniteKey.read_pure left (right.table_firstOrder resultType) table tablePure
        (Val.fst key) componentPure
      exact (FiniteKey.lookup_eval right resultType _ innerPure (Val.snd key) secondPure input).trans
        (congrArg (fun inner => FiniteKey.lookup right inner (key.eval base keyPure input).2)
          (FiniteKey.lookup_eval left (right.table_firstOrder resultType) table tablePure
            (Val.fst key) componentPure input))
  | _, @FiniteKey.sum leftKey rightKey left right, _, _, resultType, table, tablePure, key, keyPure,
      input => by
      have leftTable := FiniteKey.table_firstOrder left resultType
      have rightTable := FiniteKey.table_firstOrder right resultType
      have firstPure : Pure (Val.fst table) :=
        Bool.and_eq_true_iff.mpr ⟨leftTable.total,
          Bool.and_eq_true_iff.mpr ⟨rightTable.total, tablePure⟩⟩
      have secondPure : Pure (Val.snd table) :=
        Bool.and_eq_true_iff.mpr ⟨leftTable.total,
          Bool.and_eq_true_iff.mpr ⟨rightTable.total, tablePure⟩⟩
      simp only [FiniteKey.read, FiniteKey.lookup, Phrase.eval]
      cases key.eval base keyPure input with
      | inl value =>
          have weakened := (Phrase.admitted_rename _ (Renaming.weaken leftKey)).trans firstPure
          refine (FiniteKey.lookup_eval left resultType _ weakened (Val.var .head)
            (FiniteKey.firstOrder left).total (value, input)).trans ?_
          have renamed := congrFun (Phrase.eval_rename base (Val.fst table) (Renaming.weaken leftKey)
            weakened) (value, input)
          simp only [JDen.comap] at renamed
          change FiniteKey.lookup left _ value = FiniteKey.lookup left (table.eval base tablePure input).1 value
          rw [renamed]
          exact congrArg (fun environment => left.lookup ((Val.fst table).eval base firstPure environment)
            value) (Renaming.eval_tail base value input)
      | inr value =>
          have weakened := (Phrase.admitted_rename _ (Renaming.weaken rightKey)).trans secondPure
          refine (FiniteKey.lookup_eval right resultType _ weakened (Val.var .head)
            (FiniteKey.firstOrder right).total (value, input)).trans ?_
          have renamed := congrFun (Phrase.eval_rename base (Val.snd table) (Renaming.weaken rightKey)
            weakened) (value, input)
          simp only [JDen.comap] at renamed
          change FiniteKey.lookup right _ value = FiniteKey.lookup right (table.eval base tablePure input).2 value
          rw [renamed]
          exact congrArg (fun environment => right.lookup ((Val.snd table).eval base secondPure environment)
            value) (Renaming.eval_tail base value input)

end RePPL.Ch.Semantics
