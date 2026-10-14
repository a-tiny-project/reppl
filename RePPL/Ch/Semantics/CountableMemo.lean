import RePPL.Ch.Semantics.Build
import Problib.Measure.Memo.Sparse
import Problib.Measure.Memo.Pi
import RePPL.Ch.Semantics.Memo
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics
open Problib.Measure Problib.Real Problib.Measure.Real

/-! ### The table law

A memoizer's table, at any countable key and first-order result, is the
countable product of its body over the keys. Each key has the body's law at
that key with the original captured environment, and distinct keys draw
independently. The product law is unique, so these laws pin the table down.
-/

/-- At each input the table's law is the product of the body's laws at the
keys. -/
@[trust_claim] theorem Interpretation.mem_isProduct {context : Ctx} {ty result : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {body : (context, ty) ⊢ Prob result}
    (interpretation : Interpretation
      (FirstOrderContext.cons evidence.countable.firstOrder environment) resultType body)
    (input : Env base context) :
    Pi.IsProduct (⟦interpretation.mem evidence (environment := environment)⟧ input)
      fun key => interpretation.meaning.kernel (key, input) :=
  Meaning.mem_isProduct evidence (environment := environment) interpretation.meaning input

/-- Each read recovers the body's law with the original captured environment. -/
@[trust_claim] theorem Interpretation.mem_coordinate {context : Ctx} {ty result : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {body : (context, ty) ⊢ Prob result}
    (interpretation : Interpretation
      (FirstOrderContext.cons evidence.countable.firstOrder environment) resultType body)
    (input : Env base context) (key : ty.denote base) :
    (⟦interpretation.mem evidence (environment := environment)⟧ input).map (fun table => table key)
      (Space.coordinate_measurable (fun _ : ty.denote base => resultType.space) key) =
        interpretation.meaning.kernel (key, input) :=
  (interpretation.mem_isProduct evidence (environment := environment) input).coordinate key

/-- Reads at two distinct keys are independent: a joint event on the two has
the product of the body's masses at those keys. -/
@[trust_claim] theorem Interpretation.mem_pair {context : Ctx} {ty result : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {body : (context, ty) ⊢ Prob result}
    (interpretation : Interpretation
      (FirstOrderContext.cons evidence.countable.firstOrder environment) resultType body)
    (input : Env base context) {first second : ty.denote base} (different : first ≠ second)
    {firstSet secondSet : Set (result.denote base)}
    (firstMeasurable : resultType.space.Measurable firstSet)
    (secondMeasurable : resultType.space.Measurable secondSet) :
    ⟦interpretation.mem evidence (environment := environment)⟧ input
        (fun table => firstSet (table first) ∧ secondSet (table second)) =
      ENNReal.mul (interpretation.meaning.kernel (first, input) firstSet)
        (interpretation.meaning.kernel (second, input) secondSet) :=
  (interpretation.mem_isProduct evidence (environment := environment) input).pair different
    firstMeasurable secondMeasurable

/-- The joint law of reads at two distinct keys is the product of the body's
laws at those keys. -/
@[trust_claim] theorem Interpretation.mem_independent {context : Ctx} {ty result : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {body : (context, ty) ⊢ Prob result}
    (interpretation : Interpretation
      (FirstOrderContext.cons evidence.countable.firstOrder environment) resultType body)
    (input : Env base context) {first second : ty.denote base} (different : first ≠ second) :
    (⟦interpretation.mem evidence (environment := environment)⟧ input).map
        (fun table => (table first, table second))
        (Space.pair_measurable
          (Space.coordinate_measurable (fun _ : ty.denote base => resultType.space) first)
          (Space.coordinate_measurable (fun _ : ty.denote base => resultType.space) second)) =
      Measure.prod (interpretation.meaning.kernel (first, input))
        (interpretation.meaning.kernel (second, input))
        (Measure.SigmaFinite.ofFinite (interpretation.probability (second, input)).to_finite).toSFinite :=
  (interpretation.mem_isProduct evidence (environment := environment) input).pair_prod different

/-! ### Boolean tables

At a `Bool` result the countable product is Problib's Boolean memo kernel,
which decodes one uniform seed into a whole table. The two kernels agree
because product laws are unique, so the Boolean laws below, the sparse
operational reading among them, hold of the general table.
-/

/-- At a `Bool` result the memoizer's kernel is the Boolean memo kernel. -/
@[trust_claim] theorem Meaning.mem_bool {context : Ctx} {ty : Ty} (key : Key ty)
    {environment : FirstOrderContext context}
    (body : Meaning (FirstOrderContext.cons key.countable.firstOrder environment) .bool .prob) :
    (Meaning.mem key (environment := environment) body).kernel =
      Memo.Indexed.ofBody (key.countable.enumeration base).encode
        (key.countable.enumeration base).decode body.kernel :=
  (Memo.Indexed.ofBody_eq_pi (key.countable.enumeration base).encode
    (key.countable.enumeration base).decode (key.countable.enumeration base).decode_encode
    body.kernel (Kernel.Randomizer.ofStandardBorel body.kernel FirstOrder.bool.standardBorel
      (body.probability rfl))).symm

/-- At a `Bool` result the interpreted memoizer is the Boolean memo kernel. -/
@[trust_claim] theorem Interpretation.mem_bool {context : Ctx} {ty : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob 𝔹}
    (interpretation : Interpretation
      (FirstOrderContext.cons evidence.countable.firstOrder environment) .bool body) :
    ⟦interpretation.mem evidence (environment := environment)⟧ =
      Memo.Indexed.ofBody (evidence.countable.enumeration base).encode
        (evidence.countable.enumeration base).decode interpretation.meaning.kernel :=
  Meaning.mem_bool evidence (environment := environment) interpretation.meaning

/-- The sparse operational equivalence applies to the actual Church memoizer's kernel. -/
@[trust_claim] theorem Interpretation.mem_lazy {context : Ctx} {ty : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob 𝔹}
    (interpretation : Interpretation (FirstOrderContext.cons evidence.countable.firstOrder environment) .bool body)
    (input : Env base context) {α : Type} (queries : Memo.Query α (ty.denote base)) (event : Set α) :
    ⟦interpretation.mem evidence (environment := environment)⟧ input (Set.preimage queries.eval event) =
      Memo.Sparse.run (Memo.bodyBias interpretation.meaning.kernel input) [] queries event := by
  rw [interpretation.mem_bool evidence (environment := environment), Memo.Indexed.ofBody_apply]
  exact Memo.Indexed.lazy_eq_table _ _ (evidence.countable.enumeration base).decode_encode _ _ _

/-! ### One table's mass under the carrier

A finite key's table is fixed by a finite adaptive query: ask every key once,
and answer `true` exactly when each reading matches. The sparse run of that
query is the carrier's mass on one table, and it is the product of the body's
per-key weights.
-/

/-- Ask each listed key once, and answer `true` when every reading matches
`entries`. -/
@[trust_claim] def checkQuery {κ : Type} (entries : κ → Bool) : List κ → Memo.Query Bool κ
  | [] => .ret true
  | key :: rest => match entries key with
      | false => .ask key (checkQuery entries rest) (.ret false)
      | true => .ask key (.ret false) (checkQuery entries rest)

@[trust_claim] theorem eval_check {κ : Type} (entries : κ → Bool) (table : κ → Bool) :
    (keys : List κ) → ((checkQuery entries keys).eval table = true ↔ ∀ key ∈ keys, table key = entries key)
  | [] => ⟨fun _ _ member => (nomatch member), fun _ => rfl⟩
  | key :: rest => by
      have tail := eval_check entries table rest
      simp only [List.mem_cons, forall_eq_or_imp]
      cases found : entries key <;> cases reading : table key <;>
        simp [checkQuery, Memo.Query.eval, found, reading, tail]

/-- The sparse run of the check, from a cache that holds none of its keys, is
the product of the body's weights on the checked entries. -/
@[trust_claim] theorem run_check {κ : Type} (bias : κ → UnitInterval) (entries : κ → Bool) :
    (keys : List κ) → keys.Nodup → (cache : List (κ × Bool)) →
    (∀ key ∈ keys, Memo.Sparse.lookup cache key = none) →
    Memo.Sparse.run bias cache (checkQuery entries keys) (Set.singleton true) =
      massProduct keys fun key => ENNReal.ofReal (Memo.Cell.weight (bias key) (entries key))
  | [], _, _, _ => by
      simp only [checkQuery, Memo.Sparse.run, Set.singleton]
      rfl
  | key :: rest, distinct, cache, fresh => by
      have restFresh (value : Bool) : ∀ other ∈ rest,
          Memo.Sparse.lookup ((key, value) :: cache) other = none := by
        intro other member
        have different : other ≠ key := fun same =>
          (List.nodup_cons.mp distinct).1 (same ▸ member)
        simp only [Memo.Sparse.lookup, different, ↓reduceIte]
        exact fresh other (List.Mem.tail _ member)
      have restRun (value : Bool) := run_check bias entries rest (List.nodup_cons.mp distinct).2
        ((key, value) :: cache) (restFresh value)
      change _ = ENNReal.mul _ (massProduct rest _)
      cases found : entries key with
      | false =>
          simp only [checkQuery, found, Memo.Sparse.run, fresh key (List.Mem.head _), restRun,
            Set.singleton, Bool.false_eq_true, ↓reduceIte, ENNReal.mul_zero, ENNReal.add_zero]
      | true =>
          simp only [checkQuery, found, Memo.Sparse.run, fresh key (List.Mem.head _), restRun,
            Set.singleton, Bool.false_eq_true, ↓reduceIte, ENNReal.mul_zero, ENNReal.zero_add]

/-- The carrier's mass on one function at a finite key is the product, over
every key, of the body's weight on that key's reading. -/
@[trust_claim] theorem Interpretation.mem_singleton {context : Ctx} {ty : Ty} (finite : FiniteKey ty)
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob 𝔹}
    (interpretation : Interpretation (FirstOrderContext.cons finite.key.countable.firstOrder environment) .bool body)
    (input : Env base context) (entries : ty.denote base → Bool) :
    ⟦interpretation.mem finite.key (environment := environment)⟧ input (Set.singleton entries) =
      massProduct (finite.keys base) fun key =>
        ENNReal.ofReal (Memo.Cell.weight (Memo.bodyBias interpretation.meaning.kernel input key) (entries key)) := by
  have equal : Set.singleton entries =
      Set.preimage (checkQuery entries (finite.keys base)).eval (Set.singleton true) := by
    apply Set.ext
    intro table
    change table = entries ↔ (checkQuery entries (finite.keys base)).eval table = true
    rw [eval_check]
    exact ⟨fun same _ _ => same ▸ rfl,
      fun agree => funext fun key => agree key (finite.mem_keys base key)⟩
  refine (congrArg (⟦interpretation.mem finite.key (environment := environment)⟧ input) equal).trans ?_
  refine (interpretation.mem_lazy finite.key (environment := environment) input _ _).trans ?_
  exact run_check _ entries _ (finite.keys_nodup base) [] fun _ _ => rfl

/-- Each per-key weight of the carrier is the body's mass on that reading. -/
@[trust_claim] theorem Interpretation.mem_weight {context : Ctx} {ty : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob 𝔹}
    (interpretation : Interpretation (FirstOrderContext.cons evidence.countable.firstOrder environment) .bool body)
    (input : Env base context) (key : ty.denote base) (reading : Bool) :
    ENNReal.ofReal (Memo.Cell.weight (Memo.bodyBias interpretation.meaning.kernel input key) reading) =
      interpretation.meaning.kernel (key, input) (Set.singleton reading) := by
  refine Eq.trans ?_ (congrArg (fun law => law (Set.singleton reading))
    (interpretation.mem_coordinate evidence (environment := environment) input key))
  refine Eq.trans ?_ (Measure.map_apply _ _ _ (Space.discrete_measurable _)).symm
  have equal : Set.preimage (fun table : ty.denote base → Bool => table key) (Set.singleton reading) =
      Set.preimage (Memo.Query.ask key (.ret false) (.ret true)).eval (Set.singleton reading) := by
    apply Set.ext
    intro table
    change table key = reading ↔ (if table key then true else false) = reading
    cases table key <;> rfl
  refine Eq.trans ?_ (congrArg (⟦interpretation.mem evidence (environment := environment)⟧ input) equal).symm
  refine Eq.trans ?_ (interpretation.mem_lazy evidence (environment := environment) input _ _).symm
  cases reading <;>
    simp [Memo.Sparse.run, Memo.Sparse.lookup, Set.singleton, ENNReal.mul_zero, ENNReal.mul_one,
      ENNReal.add_zero, ENNReal.zero_add]

/-- Two measures on a space with measurable singletons and an injective code
into the naturals agree once they agree on every singleton. Each measurable set
is the disjoint union of the points carrying each code. -/
@[trust_claim] theorem measure_ext_of_singletons {α : Type} {space : Space α} (code : α → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ point, space.Measurable (Set.singleton point)) {left right : Measure space}
    (equal : ∀ point, left (Set.singleton point) = right (Set.singleton point)) :
    left = right := by
  classical
  apply Measure.ext
  intro set _
  let pieces : Nat → Set α := fun index point => set point ∧ code point = index
  have piece (index : Nat) : pieces index = Set.empty ∨ ∃ point, pieces index = Set.singleton point := by
    by_cases found : ∃ point, set point ∧ code point = index
    · obtain ⟨point, member, coded⟩ := found
      refine Or.inr ⟨point, Set.ext fun other => ⟨fun inside => ?_, fun same => ?_⟩⟩
      · exact injective (inside.2.trans coded.symm)
      · change other = point at same
        subst same
        exact ⟨member, coded⟩
    · refine Or.inl (Set.ext fun other => ⟨fun inside => found ⟨other, inside⟩, False.elim⟩)
  have pieceMeasurable (index : Nat) : space.Measurable (pieces index) := by
    rcases piece index with empty | ⟨point, single⟩
    · rw [empty]; exact space.empty
    · rw [single]; exact singletons point
  have pieceEqual (index : Nat) : left (pieces index) = right (pieces index) := by
    rcases piece index with empty | ⟨point, single⟩
    · rw [empty, Measure.empty_apply, Measure.empty_apply]
    · rw [single]; exact equal point
  have disjoint : Set.PairwiseDisjoint pieces := fun _ _ different _ first second =>
    different (first.2.symm.trans second.2)
  have union : set = Set.iUnion pieces :=
    Set.ext fun point => ⟨fun member => ⟨code point, member, rfl⟩, fun ⟨_, inside⟩ => inside.1⟩
  rw [union, Measure.iUnion_disjoint _ _ pieceMeasurable disjoint,
    Measure.iUnion_disjoint _ _ pieceMeasurable disjoint]
  exact ENNReal.tsum_congr pieceEqual

/-! ### Finite-key memoization agrees with the carrier

At a finite key with a `Bool` result, the desugared draws and `Code.mem` have
one law. The table form reads the drawn table as a function on its key without
forming the arrow, which is how the continuous base consumes a memo table. The
program form is its corollary for the whole desugaring `FiniteKey.memo`.
-/

/-- Reading a table at every key is measurable into the carrier's function
space. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.lookup_memo {ty : Ty} (finite : FiniteKey ty) :
    MeasurableMap (finite.table_firstOrder FirstOrder.bool).space
      (FirstOrder.memo finite.key FirstOrder.bool).space
      finite.lookup :=
  Space.pi_measurable fun key => finite.lookup_measurable .bool key

/-- The drawn table, read as a function on its key, has `Code.mem`'s law. The
statement holds for any derivation of the draws, and the context, environment,
and input stay free. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.draws_agree {context : Ctx} {ty : Ty} (finite : FiniteKey ty)
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob 𝔹}
    (interpretation : Interpretation (FirstOrderContext.cons finite.firstOrder environment) .bool body)
    {tableMeaning : Meaning environment (finite.table_firstOrder .bool) .prob}
    (drawn : Derivation (finite.draws body) tableMeaning) (input : Env base context) :
    (tableMeaning.kernel input).map finite.lookup finite.lookup_memo =
      ⟦interpretation.mem finite.key (environment := environment)⟧ input := by
  let enumeration := (finite.tableCountable Countable.bool).enumeration base
  have keyInjective : Function.Injective (finite.key.countable.enumeration base).encode :=
    fun _ _ same => (finite.key.countable.enumeration base).encode_injective _ _ same
  have singletons (entries : ty.denote base → Bool) :
      (FirstOrder.memo finite.key FirstOrder.bool).space.Measurable (Set.singleton entries) :=
    singleton_pi _ keyInjective (Space.discrete Bool) (fun _ => Space.discrete_measurable _) entries
  refine measure_ext_of_singletons (fun entries => enumeration.encode (finite.tabulate entries))
    (fun left right same => (finite.lookup_tabulate left).symm.trans
      ((congrArg finite.lookup (enumeration.encode_injective _ _ same)).trans
        (finite.lookup_tabulate right)))
    singletons fun entries => ?_
  refine (Measure.map_apply _ _ _ (singletons entries)).trans ?_
  have preimage : Set.preimage finite.lookup (Set.singleton entries) =
      Set.singleton (finite.tabulate entries) := by
    apply Set.ext
    intro table
    change finite.lookup table = entries ↔ table = finite.tabulate entries
    exact ⟨fun same => same ▸ (finite.tabulate_lookup table).symm,
      fun same => same ▸ finite.lookup_tabulate entries⟩
  refine (congrArg (tableMeaning.kernel input) preimage).trans ?_
  refine (finite.draws_singleton Countable.bool interpretation drawn input entries).trans ?_
  refine Eq.trans ?_ (interpretation.mem_singleton finite input entries).symm
  exact massProduct_congr fun key _ =>
    (interpretation.mem_weight finite.key (environment := environment) input key (entries key)).symm

/-- The desugared program `FiniteKey.memo` has `Code.mem`'s law at every finite
key with a `Bool` result, for any interpretation of either side. -/
@[trust_claim] theorem _root_.RePPL.Ch.FiniteKey.memo_agrees {context : Ctx} {ty : Ty} (finite : FiniteKey ty)
    {environment : FirstOrderContext context} {body : (context, ty) ⊢ Prob 𝔹}
    (interpretation : Interpretation (FirstOrderContext.cons finite.firstOrder environment) .bool body)
    (desugared : Interpretation environment (.memo finite.key .bool) (finite.memo body))
    (input : Env base context) :
    ⟦desugared⟧ input = ⟦interpretation.mem finite.key (environment := environment)⟧ input := by
  let tableType := finite.table_firstOrder FirstOrder.bool
  let tableVar : (context, finite.table .bool, ty) ⊢ finite.table .bool := .var (.tail .head)
  let keyVar : (context, finite.table .bool, ty) ⊢ ty := .var .head
  let inner := FirstOrderContext.cons finite.key.countable.firstOrder
    (FirstOrderContext.cons tableType environment)
  have readPure : Pure (finite.read tableVar keyVar) :=
    FiniteKey.read_pure finite .bool tableVar tableType.total keyVar finite.firstOrder.total
  have lamPure : Pure (Val.lam (finite.read tableVar keyVar)) :=
    Bool.and_eq_true_iff.mpr ⟨finite.key.countable.total, Bool.and_eq_true_iff.mpr ⟨rfl, readPure⟩⟩
  have entryMeasurable : ValueMeasurable inner .bool (finite.read tableVar keyVar) readPure :=
    ValueMeasurable.read finite inner .bool tableVar tableType.total
      (ValueMeasurable.var inner (.tail .head)) keyVar finite.firstOrder.total
      (ValueMeasurable.var inner .head)
  have readMeasurable : ValueMeasurable (FirstOrderContext.cons tableType environment)
      (.memo finite.key .bool) (Val.lam (finite.read tableVar keyVar)) lamPure :=
    ValueMeasurable.memo_lam finite.key entryMeasurable
  let drawn := finite.drawsInterpretation (environment := environment) interpretation
  let built := drawn.bind (Interpretation.ret _ readMeasurable)
  refine (congrArg (fun kernel => kernel input)
    (Derivation.functional desugared.derivation built.derivation)).trans ?_
  refine Eq.trans ?_ (finite.draws_agree interpretation drawn.derivation input)
  refine (Meaning.bind_apply _ _ input).trans ?_
  have reads : (fun table => (Val.lam (finite.read tableVar keyVar)).eval base lamPure
      (table, input)) = finite.lookup := by
    funext table key
    exact FiniteKey.lookup_eval finite .bool tableVar tableType.total keyVar
      finite.firstOrder.total (key, table, input)
  rw [← Measure.bind_deterministic]
  apply congrArg (drawn.meaning.kernel input).bind
  apply Kernel.ext
  intro table
  exact congrArg (Measure.dirac _) (congrFun reads table)

/-- Fresh allocations have separate table coordinates, even when their keys agree. -/
@[trust_claim] theorem independent_instances (left right : Memo.Bias) (first second : Memo.Cache) :
    Measure.prod (Memo.law left) (Memo.law right)
      (Measure.SFinite.ofFinite (Memo.law_probability right).to_finite)
      (Set.product (Memo.Cylinder first) (Memo.Cylinder second)) =
      ENNReal.mul (Memo.cacheWeight left first) (Memo.cacheWeight right second) := by
  rw [Measure.prod_apply_product _ _ _ (Memo.cylinder_measurable first)
    (Memo.cylinder_measurable second), Memo.law_cylinder, Memo.law_cylinder]

end RePPL.Ch.Semantics
