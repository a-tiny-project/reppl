import RePPL.Choir.Sound.Tree
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Soundness of the value and argument fragment.

The shapes `emit` builds for a construct with one, two, or three value
children, and the induction over every value and argument phrase.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### Sequencing value children

A value constructor lowers to its children's operations, each run where the one
before it stopped, and then one operation that reads their levels. `sound_then`
runs one child and hands its reading to whatever runs next, and `sound_last` is
the final operation. A constructor with one, two, or three children uses
`sound_then` that many times. -/

/-- Run one value child from `next`, then a continuation from where it stopped.
The continuation sees the child's reading, related to its evaluation, the
child's `Emitted` facts, and the scope and agreement one frame on. -/
theorem sound_then {context : Ctx} {ty : Ty} {child : context ⊢ ty}
    (childSound : Sound budget child) (pure : Native child) {scope : List Nat} {next : Nat}
    {store : Store} {environment : Env Finite.base context}
    (long : context.length ≤ scope.length) (fresh : ∀ level ∈ scope, level < next)
    (agrees : Agrees scope environment store) {rest : List Op} {goal : Store → Prop}
    (continuation : ∀ (middle : Store) (carried : Value ty),
      Emitted budget child scope next → Extends store middle next →
      middle.read (emit budget child scope next).1 ty = some carried →
      Related ty carried (child.eval Finite.base (Native.pure pure) environment) →
      (∀ level ∈ scope, level < (emit budget child scope next).2.2) →
      Agrees scope environment middle →
      ∃ final, evalOps middle (emit budget child scope next).2.2 rest = some final ∧
        goal final ∧ Extends middle final (emit budget child scope next).2.2) :
    ∃ final, evalOps store next ((emit budget child scope next).2.1 ++ rest) = some final ∧
      goal final ∧ Extends store final next := by
  obtain ⟨middle, carried, ran, read, related, grown⟩ :=
    childSound pure scope next store environment long fresh agrees
  have emitted := emit_scoped (budget := budget) child scope next pure long fresh
  obtain ⟨final, restRan, reached, restGrown⟩ := continuation middle carried emitted grown read
    related (fun level member => Nat.lt_of_lt_of_le (fresh level member) emitted.growth)
    (agrees_of_extends (scope_bounded long fresh) agrees grown)
  refine ⟨final, ?_, reached, extends_trans emitted.growth grown restGrown⟩
  rw [evalOps_append _ _ _ _ _ ran, ← emitted.2.1]
  exact restRan

/-- The last operation of a value constructor, writing its answer at the counter. -/
theorem sound_last {store : Store} {counter : Nat} {op : Op} {ty : Ty} {answer : Value ty}
    {semantic : ty.denote Finite.base} (answered : evalOp store counter op = some ⟨ty, answer⟩)
    (related : Related ty answer semantic) :
    ∃ final, evalOps store counter [op] = some final ∧
      (∃ carried, final.read counter ty = some carried ∧ Related ty carried semantic) ∧
      Extends store final counter :=
  ⟨store.set counter ⟨ty, answer⟩, by simp only [evalOps, answered, Option.bind_some],
    ⟨answer, Store.read_set_self _ _ _ _, related⟩, extends_set _ _ _⟩

/-- The shape of a value constructor with one subphrase: the child's operations,
then one operation reading the level the child left its value at. -/
theorem sound_unary {context : Ctx} {childTy resultTy : Ty}
    {child : context ⊢ childTy} (childSound : Sound budget child) (childPure : Native child)
    (make : Nat → Op)
    (semantic : childTy.denote Finite.base → resultTy.denote Finite.base)
    (step : ∀ (store : Store) (level counter : Nat) (carried : Value childTy)
        (value : childTy.denote Finite.base),
        store.read level childTy = some carried → Related childTy carried value →
        ∃ answer, evalOp store counter (make level) = some ⟨resultTy, answer⟩ ∧
          Related resultTy answer (semantic value))
    (scope : List Nat) (next : Nat) (store : Store)
    (environment : Env Finite.base context)
    (long : context.length ≤ scope.length)
    (fresh : ∀ level ∈ scope, level < next)
    (agrees : Agrees scope environment store) :
    ∃ final carried,
      evalOps store next ((emit budget child scope next).2.1 ++ [make (emit budget child scope next).1])
          = some final ∧
      final.read (emit budget child scope next).2.2 resultTy = some carried ∧
      Related resultTy carried (semantic (child.eval Finite.base (Native.pure childPure) environment)) ∧
      Extends store final next := by
  obtain ⟨final, ran, ⟨carried, read, related⟩, grown⟩ :=
    sound_then childSound childPure long fresh agrees
      fun middle carried _ _ read related _ _ => by
        obtain ⟨answer, answered, answerRelated⟩ := step middle _ _ carried _ read related
        exact sound_last answered answerRelated
  exact ⟨final, carried, ran, read, related, grown⟩

/-- The value shape `emit` builds for a construct with two value children: the
first child's operations, the second child's, and one operation naming both
their levels.

The first child's result must still be readable after the second child's
operations have run. It is, because the first child's level is below the
counter the second child starts from, and a run only writes at or above its
own counter. -/
theorem sound_binary {context : Ctx} {firstTy secondTy resultTy : Ty}
    {first : context ⊢ firstTy} {second : context ⊢ secondTy}
    (firstSound : Sound budget first) (secondSound : Sound budget second)
    (firstPure : Native first) (secondPure : Native second)
    (make : Nat → Nat → Op)
    (semantic : firstTy.denote Finite.base → secondTy.denote Finite.base →
      resultTy.denote Finite.base)
    (step : ∀ (store : Store) (firstLevel secondLevel counter : Nat)
        (firstCarried : Value firstTy) (secondCarried : Value secondTy)
        (firstValue : firstTy.denote Finite.base)
        (secondValue : secondTy.denote Finite.base),
        store.read firstLevel firstTy = some firstCarried →
        store.read secondLevel secondTy = some secondCarried →
        Related firstTy firstCarried firstValue →
        Related secondTy secondCarried secondValue →
        ∃ answer, evalOp store counter (make firstLevel secondLevel)
            = some ⟨resultTy, answer⟩ ∧
          Related resultTy answer (semantic firstValue secondValue))
    (scope : List Nat) (next : Nat) (store : Store)
    (environment : Env Finite.base context)
    (long : context.length ≤ scope.length)
    (fresh : ∀ level ∈ scope, level < next)
    (agrees : Agrees scope environment store) :
    ∃ final carried,
      evalOps store next ((emit budget first scope next).2.1 ++
            (emit budget second scope (emit budget first scope next).2.2).2.1 ++
            [make (emit budget first scope next).1
              (emit budget second scope (emit budget first scope next).2.2).1])
          = some final ∧
      final.read (emit budget second scope (emit budget first scope next).2.2).2.2 resultTy
          = some carried ∧
      Related resultTy carried
        (semantic (first.eval Finite.base (Native.pure firstPure) environment)
          (second.eval Finite.base (Native.pure secondPure) environment)) ∧
      Extends store final next := by
  obtain ⟨final, ran, ⟨carried, read, related⟩, grown⟩ :=
    sound_then firstSound firstPure long fresh agrees
      fun firstStore firstCarried firstEmitted _ firstRead firstRelated middleFresh
          middleAgrees =>
        sound_then secondSound secondPure long middleFresh middleAgrees
          fun secondStore secondCarried _ secondGrown secondRead secondRelated _ _ => by
            rw [← read_of_extends secondGrown firstEmitted.2.2] at firstRead
            obtain ⟨answer, answered, answerRelated⟩ := step secondStore _ _ _ firstCarried
              secondCarried _ _ firstRead secondRead firstRelated secondRelated
            exact sound_last answered answerRelated
  exact ⟨final, carried, by rw [List.append_assoc]; exact ran, read, related, grown⟩

/-- The value shape `emit` builds for a construct with three value children.
`select` is the only one: a conditional lowers to both branches followed by the
operation that chooses between them, because an SSA block has no control flow
to skip an arm with.

Emitting both arms is only sound because every arm is a value, and the value
fragment never fails: the one construct that could, `app`, applies a function
that the relation already guarantees is defined at every related argument. -/
theorem sound_ternary {context : Ctx} {firstTy secondTy thirdTy resultTy : Ty}
    {first : context ⊢ firstTy} {second : context ⊢ secondTy}
    {third : context ⊢ thirdTy}
    (firstSound : Sound budget first) (secondSound : Sound budget second) (thirdSound : Sound budget third)
    (firstPure : Native first) (secondPure : Native second) (thirdPure : Native third)
    (make : Nat → Nat → Nat → Op)
    (semantic : firstTy.denote Finite.base → secondTy.denote Finite.base →
      thirdTy.denote Finite.base → resultTy.denote Finite.base)
    (step : ∀ (store : Store) (firstLevel secondLevel thirdLevel counter : Nat)
        (firstCarried : Value firstTy) (secondCarried : Value secondTy)
        (thirdCarried : Value thirdTy)
        (firstValue : firstTy.denote Finite.base)
        (secondValue : secondTy.denote Finite.base)
        (thirdValue : thirdTy.denote Finite.base),
        store.read firstLevel firstTy = some firstCarried →
        store.read secondLevel secondTy = some secondCarried →
        store.read thirdLevel thirdTy = some thirdCarried →
        Related firstTy firstCarried firstValue →
        Related secondTy secondCarried secondValue →
        Related thirdTy thirdCarried thirdValue →
        ∃ answer, evalOp store counter (make firstLevel secondLevel thirdLevel)
            = some ⟨resultTy, answer⟩ ∧
          Related resultTy answer (semantic firstValue secondValue thirdValue))
    (scope : List Nat) (next : Nat) (store : Store)
    (environment : Env Finite.base context)
    (long : context.length ≤ scope.length)
    (fresh : ∀ level ∈ scope, level < next)
    (agrees : Agrees scope environment store) :
    ∃ final carried,
      evalOps store next ((emit budget first scope next).2.1 ++
              (emit budget second scope (emit budget first scope next).2.2).2.1 ++
              (emit budget third scope
                (emit budget second scope (emit budget first scope next).2.2).2.2).2.1 ++
            [make (emit budget first scope next).1
              (emit budget second scope (emit budget first scope next).2.2).1
              (emit budget third scope
                (emit budget second scope (emit budget first scope next).2.2).2.2).1])
          = some final ∧
      final.read (emit budget third scope
          (emit budget second scope (emit budget first scope next).2.2).2.2).2.2 resultTy = some carried ∧
      Related resultTy carried
        (semantic (first.eval Finite.base (Native.pure firstPure) environment)
          (second.eval Finite.base (Native.pure secondPure) environment)
          (third.eval Finite.base (Native.pure thirdPure) environment)) ∧
      Extends store final next := by
  obtain ⟨final, ran, ⟨carried, read, related⟩, grown⟩ :=
    sound_then firstSound firstPure long fresh agrees
      fun firstStore firstCarried firstEmitted _ firstRead firstRelated firstFresh
          firstAgrees =>
        sound_then secondSound secondPure long firstFresh firstAgrees
          fun secondStore secondCarried secondEmitted secondGrown secondRead secondRelated
              secondFresh secondAgrees =>
            sound_then thirdSound thirdPure long secondFresh secondAgrees
              fun thirdStore thirdCarried _ thirdGrown thirdRead thirdRelated _ _ => by
                rw [← read_of_extends secondGrown firstEmitted.2.2,
                  ← read_of_extends thirdGrown
                    (Nat.lt_of_lt_of_le firstEmitted.2.2 secondEmitted.growth)] at firstRead
                rw [← read_of_extends thirdGrown secondEmitted.2.2] at secondRead
                obtain ⟨answer, answered, answerRelated⟩ := step thirdStore _ _ _ _
                  firstCarried secondCarried thirdCarried _ _ _ firstRead secondRead thirdRead
                  firstRelated secondRelated thirdRelated
                exact sound_last answered answerRelated
  exact ⟨final, carried, by simp only [List.append_assoc]; exact ran, read, related, grown⟩

/-! ### The induction

Two structural recursions over `Phrase`. The first is the deterministic layer:
values and argument tuples, which never contain a computation, so their
soundness is proved before any computation's and is available at any phrase,
not only at a sub-phrase. The second is the computations, with the
judgment-indexed motive `Sound` carries. Every clause is the same shape: read
what the sub-phrases deliver, compute what `emit` wrote, and hand back the facts
the judgment owes. -/

/-- `Sound` at a value or an argument tuple, and nothing at a computation. -/
def ValueSound (budget : Nat) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, .val _, phrase => Sound budget phrase
  | _, .args _, phrase => Sound budget phrase
  | _, .code _ _, _ => True

/-- Related total steps make the dialect's partial list fold succeed. -/
theorem list_fold_related {element result : Ty}
    {function : Value (ty% element → result → result)}
    {semanticFunction : element.denote Finite.base → result.denote Finite.base → result.denote Finite.base}
    {initial : Value result} {semanticInitial : result.denote Finite.base}
    {values : List (Value element)} {semanticValues : List (element.denote Finite.base)}
    (steps : Related (ty% element → result → result) function semanticFunction)
    (start : Related result initial semanticInitial)
    (lists : Problib.Relation.ListLift (Related element) values semanticValues) :
    ∃ answer, values.foldrM (fun head rest => do let next ← function head; next rest) initial =
        some answer ∧ Related result answer (semanticValues.foldr semanticFunction semanticInitial) := by
  induction lists with
  | nil => exact ⟨initial, rfl, start⟩
  | @cons head other tail rest headRelated tailRelated induction =>
      obtain ⟨accumulator, folded, related⟩ := induction
      obtain ⟨next, applied, nextRelated⟩ := steps head other headRelated
      obtain ⟨answer, finished, answerRelated⟩ := nextRelated accumulator _ related
      refine ⟨answer, ?_, answerRelated⟩
      rw [List.foldrM_cons, folded]
      change (function head).bind (fun next => next accumulator) = some answer
      rw [applied]
      exact finished

/-- A natural stores its value. -/
theorem evalOp_naturalOp (store : Store) (next value : Nat) :
    evalOp store next (naturalOp value) = some ⟨.nat, value⟩ :=
  evalOp_natural store next value

/-- The coordinate payload reads back the index it encodes. -/
@[trust_claim] theorem readCoordinates_indexCoordinates : (shape : Shape) → (value : Shape.Index shape) →
    readCoordinates shape ((indexCoordinates shape value).map fun (n : Nat) => Attr.int (n : Int)) = some value
  | [], () => rfl
  | extent :: rest, (coordinate, tail) => by
      simp only [indexCoordinates, List.map_cons, readCoordinates, Int.natCast_nonneg,
        ↓reduceDIte, ↓reduceIte, Int.toNat_natCast, coordinate.isLt,
        readCoordinates_indexCoordinates rest tail, Option.map_some]

/-- An axis whose rows each read reads as the tensor of those rows. -/
@[trust_claim] theorem readTensorWith_array {α : Type} (leaf : Attr → Option α) {extent : Nat} {rest : Shape}
    (items : List Attr) (rows : Fin extent → Shape.Index rest → α)
    (length : items.length = extent)
    (read : ∀ coordinate : Fin extent,
      readTensorWith leaf rest (items[coordinate.val]'(length ▸ coordinate.isLt)) =
        some (rows coordinate)) :
    readTensorWith leaf (extent :: rest) (.array items) =
      some fun index => rows index.1 index.2 := by
  have every : ∀ coordinate : Fin extent,
      (readTensorWith leaf rest (items[coordinate.val]'(length ▸ coordinate.isLt))).isSome :=
    fun coordinate => by rw [read coordinate]; rfl
  unfold readTensorWith
  rw [dite_eq_left length, dite_eq_left every]
  congr 1
  funext index
  exact congrFun (Option.some.inj ((Option.some_get (every index.1)).trans (read index.1))) index.2

/-- A related leaf readback lifts through every finite tensor axis. -/
@[trust_claim] theorem readTensorWith_attributes {α β : Type} (encode : α → Attr) (read : Attr → Option β)
    (relation : β → α → Prop)
    (each : ∀ value, ∃ stored, read (encode value) = some stored ∧ relation stored value) :
    (shape : Shape) → (value : Shape.Curried shape α) →
    ∃ table, readTensorWith read shape (tensorAttributes encode shape value) = some table ∧
      ∀ index, relation (table index) (value.apply index)
  | [], value => by
      obtain ⟨stored, read, related⟩ := each value
      exact ⟨fun _ => stored, by simp only [tensorAttributes, readTensorWith, read, Option.map_some],
        fun _ => related⟩
  | extent :: rest, tensor => by
      have rows := fun coordinate : Fin extent =>
        readTensorWith_attributes encode read relation each rest (tensor coordinate)
      refine ⟨fun index => Classical.choose (rows index.1) index.2, ?_,
        fun index => (Classical.choose_spec (rows index.1)).2 index.2⟩
      simp only [tensorAttributes]
      exact readTensorWith_array read _ (fun coordinate => Classical.choose (rows coordinate))
        (by simp) (fun coordinate => by
          simp only [List.getElem_map, List.getElem_finRange]
          exact (Classical.choose_spec (rows coordinate)).1)

/-- Every recursive literal entry reads back related to its finite meaning. -/
theorem readScalar_scalarAttr {ty : Ty} : (kind : LiteralType ty) →
    (value : kind.Carrier) →
    ∃ stored, readScalar ty (scalarAttr kind value) = some stored ∧
      Related ty stored (kind.denote Finite.base value)
  | .bool, value => ⟨value, rfl, rfl⟩
  | .nat, value => ⟨value, by simp [readScalar, scalarAttr, Attr.int?], rfl⟩
  | .real, value =>
      ⟨Finite.base.realLiteral value, by
        simp only [readScalar, scalarAttr, rational?_rationalAttr, Option.map_some], rfl⟩
  | .nnreal, value =>
      ⟨Finite.base.nnrealLiteral value, by
        simp only [readScalar, scalarAttr, rational?_rationalAttr, Option.bind_some,
          dite_eq_left value.nonnegative]
        rfl, rfl⟩
  | .positive, value =>
      ⟨Finite.base.positiveLiteral value, by
        simp only [readScalar, scalarAttr, rational?_rationalAttr, Option.bind_some,
          dite_eq_left value.property], rfl⟩
  | .unitInterval, value =>
      ⟨Finite.base.intervalLiteral value, by
        simp only [readScalar, scalarAttr, rational?_rationalAttr, Option.bind_some,
          dite_eq_left value.value.nonnegative, dite_eq_left value.at_most_one]
        rfl, rfl⟩
  | .index shape, value =>
      ⟨value, readCoordinates_indexCoordinates shape value, rfl⟩
  | .product left right, value => by
      obtain ⟨first, firstRead, firstRelated⟩ := readScalar_scalarAttr left value.1
      obtain ⟨second, secondRead, secondRelated⟩ := readScalar_scalarAttr right value.2
      refine ⟨(first, second), ?_, firstRelated, secondRelated⟩
      simp only [scalarAttr, readScalar, firstRead, secondRead, Option.bind_some, Option.map_some]
  | .tensor shape element, value =>
      readTensorWith_attributes (scalarAttr element) (readScalar _) _
        (readScalar_scalarAttr element) shape value

/-- An axis of typed entries reads back its validated rows. -/
theorem readTensor_array {element : Ty} {extent : Nat} {rest : Shape} (items : List Attr)
    (rows : Fin extent → Shape.Index rest → Value element) (length : items.length = extent)
    (read : ∀ coordinate : Fin extent,
      readTensor element rest (items[coordinate.val]'(length ▸ coordinate.isLt)) =
        some (rows coordinate)) :
    readTensor element (extent :: rest) (.array items) =
      some fun index => rows index.1 index.2 :=
  readTensorWith_array (readScalar element) items rows length read

/-- Tensor readback preserves every recursive entry and its row-major index. -/
theorem readTensor_entries {ty : Ty} (kind : LiteralType ty) (shape : Shape)
    (value : Shape.Curried shape kind.Carrier) :
    ∃ table, readTensor ty shape (tensorEntries kind shape value) = some table ∧
      ∀ index, Related ty (table index) (kind.denote Finite.base (value.apply index)) :=
  readTensorWith_attributes (scalarAttr kind) (readScalar ty) _
    (readScalar_scalarAttr kind) shape value

/-- An index literal's naturals store its coordinates, one level per axis from
`next`, and the `index` reading those levels back reads the literal. -/
theorem evalOps_coordinates : (shape : Shape) → (value : Shape.Index shape) → (store : Store) →
    (next : Nat) →
    ∃ final, evalOps store next ((indexCoordinates shape value).map naturalOp) = some final ∧
      readIndex final (List.range' next shape.length) shape = some value ∧
      Extends store final next
  | [], (), store, next =>
      ⟨store, by simp only [indexCoordinates, List.map_nil, evalOps],
        by simp only [List.length_nil, List.range'_zero, readIndex], extends_refl _ _⟩
  | extent :: rest, (coordinate, tail), store, next => by
      obtain ⟨final, ran, read, grown⟩ :=
        evalOps_coordinates rest tail (store.set next ⟨.nat, coordinate.val⟩) (next + 1)
      have head : final.read next .nat = some coordinate.val := by
        rw [read_of_extends grown (Nat.lt_succ_self next)]
        exact Store.read_set_self _ _ _ _
      refine ⟨final, ?_, ?_, extends_trans (Nat.le_succ next) (extends_set _ _ _) grown⟩
      · simp only [indexCoordinates, List.map_cons, evalOps, evalOp_naturalOp, Option.bind_some,
          naturalOp_levels]
        exact ran
      · simp only [List.length_cons, List.range'_succ, readIndex, head, Option.bind_some,
          coordinate.isLt, ↓reduceDIte, read, Option.map_some]

/-- The guard's answer is related to itself, branch by branch. -/
private theorem sum_related_self (answer : Value (.sum .unit .positive)) :
    Related (.sum .unit .positive) answer answer := by
  cases answer <;> rfl

/-- A unary operation's instruction, at a level holding a value related to its
operand, answers a value related to the operation's. -/
theorem unary_step {operand result : Ty} (op : UnaryOp operand result)
    (store : Store) (level counter : Nat) (carried : Value operand)
    (value : operand.denote Finite.base) (read : store.read level operand = some carried)
    (related : Related operand carried value) :
    ∃ answer, evalOp store counter (.mk (Mnemonic.unary op) [level] result [] [])
        = some ⟨result, answer⟩ ∧ Related result answer (op.eval Finite.base value) := by
  cases op
  case toPositive =>
    simp only [Related] at related
    subst related
    refine ⟨_, ?_, sum_related_self _⟩
    simp only [evalOp, Mnemonic.unary, read]
    rfl
  all_goals
    simp only [Related] at related
    subst related
    refine ⟨_, ?_, rfl⟩
    simp only [evalOp, Mnemonic.unary, read]
    rfl

/-- A binary operation's instruction, at levels holding values related to its
operands, answers a value related to the operation's. -/
theorem binary_step {left right result : Ty} (op : BinaryOp left right result)
    (store : Store) (first second counter : Nat)
    (firstCarried : Value left) (secondCarried : Value right)
    (firstValue : left.denote Finite.base) (secondValue : right.denote Finite.base)
    (firstRead : store.read first left = some firstCarried)
    (secondRead : store.read second right = some secondCarried)
    (firstRelated : Related left firstCarried firstValue)
    (secondRelated : Related right secondCarried secondValue) :
    ∃ answer, evalOp store counter (.mk (Mnemonic.binary op) [first, second] result [] [])
        = some ⟨result, answer⟩ ∧
      Related result answer (op.eval Finite.base firstValue secondValue) := by
  cases op
  case realDivPositive =>
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    have divisor : store.read second .real = none := by
      simp [Store.read, read_some secondRead]
    refine ⟨_, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, firstRead, secondRead, divisor, Option.bind_some]
    rfl
  case positiveAddNNReal =>
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    have addend : store.read second .positive = none := by
      simp [Store.read, read_some secondRead]
    refine ⟨_, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, firstRead, secondRead, addend, Option.bind_some]
    rfl
  case natEq =>
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    refine ⟨Nat.beq firstCarried secondCarried, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, read_some firstRead, secondRead, Option.bind_some,
      Option.map_some]
  case natAdd =>
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    refine ⟨Nat.add firstCarried secondCarried, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, firstRead, secondRead, Option.bind_some, Option.map_some]
  case natSub =>
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    refine ⟨Nat.sub firstCarried secondCarried, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, firstRead, secondRead, Option.bind_some, Option.map_some]
  case natLt =>
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    refine ⟨Nat.blt firstCarried secondCarried, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, firstRead, secondRead, Option.bind_some, Option.map_some]
  all_goals
    simp only [Related] at firstRelated secondRelated
    subst firstRelated
    subst secondRelated
    refine ⟨_, ?_, rfl⟩
    simp only [evalOp, Mnemonic.binary, firstRead, secondRead, Option.bind_some]
    rfl

/-- Every value's and argument tuple's lowering is sound. -/
theorem value_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : ValueSound budget phrase := by
  induction phrase with
  | var bound =>
      intro pure scope next store environment long fresh agrees
      obtain ⟨carried, read, related⟩ := agrees bound
      refine ⟨store, carried, ?_, ?_, related, fun _ _ => rfl⟩
      · simp only [emit, evalOps]
      · simp only [emit]; exact read
  | unit =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.unit, ()⟩, (), ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp]; rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | bool value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.bool, value⟩, value, ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, attribute?]; rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | atom value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.atom, value⟩, value, ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, attribute?]; rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | nat value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.nat, value⟩, value, ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, attribute?]
        rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | thunk _ _ =>
      intro lowered
      exact absurd lowered (by simp [Phrase.lowered])
  | literal form value =>
      intro pure scope next store environment long fresh agrees
      cases form with
      | index shape =>
          obtain ⟨middle, ran, read, grown⟩ := evalOps_coordinates shape value store next
          have answered := evalOp_index middle (next + shape.length)
            (List.range' next shape.length) shape []
          rw [read, Option.map_some] at answered
          refine ⟨middle.set (next + shape.length) ⟨.index shape, value⟩, value, ?_, ?_, ?_,
            extends_trans (Nat.le_add_right next shape.length) grown (extends_set _ _ _)⟩
          · simp only [emit, literalOps]
            rw [evalOps_append _ _ _ _ _ ran, (naturals_scoped _ next).2, indexCoordinates_length]
            simp only [evalOps, answered, Option.bind_some]
          · simp only [emit, literalOps]
            exact Store.read_set_self _ _ _ _
          · show value = _
            simp only [Phrase.eval, LiteralForm.kind, LiteralType.denote]
      | tensor shape kind =>
          obtain ⟨table, read, related⟩ := readTensor_entries kind shape value
          refine ⟨store.set next ⟨.tensor shape _, table⟩, table, ?_, ?_, ?_, extends_set _ _ _⟩
          · simp only [emit, literalOps, evalOps, evalOp_tensor, attribute?, List.find?,
              beq_self_eq_true, Option.map_some, Option.bind_some, read]
          · simp only [emit, literalOps]
            exact Store.read_set_self _ _ _ _
          · exact related
  | ret _ _ | realFn _ _ _ | prim _ _ _ | lift _ _ | bind _ _ _ _ | score _ | normalize _
  | superpose _ _ _ | mem _ _ _ | sumCases _ _ _ _ _ _ | vmap _ _ _ _
  | force _ _ | recur _ _ =>
      trivial
  | @lam bodyContext argument result body bodySound =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.arrow argument result,
        fun value =>
          (evalRegion store (next + 1)
              (.mk (some argument) (emit budget body ((next + 1) :: scope) (next + 2)).2.1
                (emit budget body ((next + 1) :: scope) (next + 2)).1)
              ⟨argument, value⟩).bind fun entry => entry.read result⟩,
        fun value =>
          (evalRegion store (next + 1)
              (.mk (some argument) (emit budget body ((next + 1) :: scope) (next + 2)).2.1
                (emit budget body ((next + 1) :: scope) (next + 2)).1)
              ⟨argument, value⟩).bind fun entry => entry.read result,
        ?_, ?_, ?_, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, Region.argument]
        rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
      · intro storedArgument semanticArgument relatedArgument
        obtain ⟨bodyFinal, bodyCarried, ran, read, related, _⟩ :=
          bodySound (Ch.Pure.right (Ch.Pure.right pure)) ((next + 1) :: scope) (next + 2)
            (store.set (next + 1) ⟨argument, storedArgument⟩)
            (semanticArgument, environment)
            (by simpa using Nat.succ_le_succ long)
            (by
              intro level member
              rcases List.mem_cons.mp member with head | tail
              · omega
              · have := fresh level tail; omega)
            (agrees_cons long (fun other member => Nat.lt_succ_of_lt (fresh other member))
              agrees relatedArgument)
        refine ⟨bodyCarried, ?_, related⟩
        simp only [evalRegion, Region.body, Region.result]
        rw [ran, Option.bind_some, ← read_eq_bind]
        exact read
  | real value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.real, Finite.base.realLiteral value⟩, Finite.base.realLiteral value,
        ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, rational?_rational]
        rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | nnrat value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.nnreal, Finite.base.nnrealLiteral value⟩, Finite.base.nnrealLiteral value,
        ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, rational?_rational, Option.bind_some,
          dite_eq_left value.nonnegative]
        rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | positive value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.positive, Finite.base.positiveLiteral value⟩,
        Finite.base.positiveLiteral value, ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, rational?_rational, Option.bind_some,
          dite_eq_left value.property]
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | nullary op =>
      intro pure scope next store environment long fresh agrees
      cases op
      refine ⟨(store.set next ⟨.real, Finite.base.realLiteral 0⟩).set (next + 1) ⟨.positive, Finite.base.positivePi⟩,
        Finite.base.positivePi, ?_, ?_, rfl,
        extends_trans (Nat.le_succ next) (extends_set _ _ _) (extends_set _ _ _)⟩
      · simp only [emit, nullaryOps, evalOps, evalOp, rational?_rational]
        rfl
      · simp only [emit, nullaryOps]; exact Store.read_set_self _ _ _ _
  | interval value =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.unitInterval, Finite.base.intervalLiteral value⟩,
        Finite.base.intervalLiteral value, ?_, ?_, rfl, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, rational?_rational, Option.bind_some,
          dite_eq_left value.value.nonnegative, dite_eq_left value.at_most_one]
        rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | @inl childContext left right child childSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit]
      exact sound_unary (resultTy := .sum left right) childSound
        (Ch.Pure.right (Ch.Pure.right pure))
        (fun level => .mk .inl [level] (.sum left right) [] []) Sum.inl
        (fun store level counter carried value read related =>
          ⟨Sum.inl carried, by simp only [evalOp, read, Option.map_some], related⟩)
        scope next store environment long fresh agrees
  | @inr childContext left right child childSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit]
      exact sound_unary (resultTy := .sum left right) childSound
        (Ch.Pure.right (Ch.Pure.right pure))
        (fun level => .mk .inr [level] (.sum left right) [] []) Sum.inr
        (fun store level counter carried value read related =>
          ⟨Sum.inr carried, by simp only [evalOp, read, Option.map_some], related⟩)
        scope next store environment long fresh agrees
  | @projectFirst childContext left right child childSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit]
      exact sound_unary (resultTy := left) childSound
        (Ch.Pure.right (Ch.Pure.right pure))
        (fun level => .mk .first [level] left [] []) Prod.fst
        (fun store level counter carried value read related =>
          ⟨carried.1, by simp [evalOp, read_some read],
            related.1⟩)
        scope next store environment long fresh agrees
  | @projectSecond childContext left right child childSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit]
      exact sound_unary (resultTy := right) childSound
        (Ch.Pure.right (Ch.Pure.right pure))
        (fun level => .mk .second [level] right [] []) Prod.snd
        (fun store level counter carried value read related =>
          ⟨carried.2, by simp [evalOp, read_some read],
            related.2⟩)
        scope next store environment long fresh agrees
  | atomEq left right leftSound rightSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := .bool) leftSound rightSound (Ch.Pure.left pure)
        (Ch.Pure.right pure)
        (fun first second => .mk .atomEq [first, second] .bool [] [])
        (fun first second => (String.decEq first second).decide)
        (fun store first second counter firstCarried secondCarried firstValue
            secondValue firstRead secondRead firstRelated secondRelated => by
          simp only [Related] at firstRelated secondRelated
          subst firstRelated
          subst secondRelated
          refine ⟨(String.decEq firstCarried secondCarried).decide, ?_, rfl⟩
          simp only [evalOp, firstRead, secondRead, Option.bind_some]
          rfl)
        scope next store environment long fresh agrees
  | @indexEq valueContext shape left right leftSound rightSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := .bool) leftSound rightSound (Ch.Pure.left pure)
        (Ch.Pure.right pure)
        (fun first second => .mk .indexEq [first, second] .bool [] [])
        (fun first second => Shape.indexEqual shape first second)
        (fun store first second counter firstCarried secondCarried firstValue
            secondValue firstRead secondRead firstRelated secondRelated => by
          simp only [Related] at firstRelated secondRelated
          subst firstRelated
          subst secondRelated
          refine ⟨Shape.indexEqual shape firstCarried secondCarried, ?_, rfl⟩
          simp only [evalOp, read_some firstRead, secondRead, Option.bind_some,
            Option.map_some])
        scope next store environment long fresh agrees
  | @indexArith valueContext n m op left right leftSound rightSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := Checked n) leftSound rightSound (Ch.Pure.left pure)
        (Ch.Pure.right pure)
        (fun first second => .mk (Mnemonic.indexArith op) [first, second] (Checked n) [] [])
        op.eval
        (fun store first second counter firstCarried secondCarried firstValue
            secondValue firstRead secondRead firstRelated secondRelated => by
          simp only [Related] at firstRelated secondRelated
          subst firstRelated
          subst secondRelated
          refine ⟨op.eval firstCarried secondCarried, ?_, ?_⟩
          · cases op <;>
              simp only [Mnemonic.indexArith, evalOp, evalIndexArith, read_some firstRead,
                read_some secondRead, Option.bind_some] <;> simp
          · cases op <;> simp only [IndexArith.eval] <;> split <;> simp only [Related] <;> rfl)
        scope next store environment long fresh agrees
  | @pair valueContext left right first second firstSound secondSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := .product left right) firstSound secondSound
        (Ch.Pure.left pure) (Ch.Pure.right pure)
        (fun head tail => .mk .pair [head, tail] (.product left right) [] [])
        (fun head tail => (head, tail))
        (fun store head tail counter headCarried tailCarried headValue tailValue
            headRead tailRead headRelated tailRelated =>
          ⟨(headCarried, tailCarried), by simp [evalOp, headRead, tailRead],
            ⟨headRelated, tailRelated⟩⟩)
        scope next store environment long fresh agrees
  | @listNil valueContext element =>
      intro pure scope next store environment long fresh agrees
      refine ⟨store.set next ⟨.list element, []⟩, [], ?_, ?_, .nil, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp]; rfl
      · simp only [emit]; exact Store.read_set_self _ _ _ _
  | @listCons valueContext element head tail headSound tailSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := .list element) headSound tailSound
        (Ch.Pure.left pure) (Ch.Pure.right pure)
        (fun head tail => .mk .listCons [head, tail] (.list element) [] []) List.cons
        (fun store head tail counter headCarried tailCarried headValue tailValue
            headRead tailRead headRelated tailRelated =>
          ⟨headCarried :: tailCarried, by simp only [evalOp, headRead, tailRead, Option.bind_some]; rfl,
            .cons headRelated tailRelated⟩)
        scope next store environment long fresh agrees
  | @listView valueContext element child childSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      obtain ⟨final, carried, ran, read, related, grown⟩ := sound_unary (resultTy := .sum .unit (.product element (.list element))) childSound pure
        (fun level => .mk .listView [level] (.sum .unit (.product element (.list element))) [] [])
        (fun values => match values with | [] => .inl () | head :: tail => .inr (head, tail))
        (fun store level counter carried value read related => by
          cases related with
          | nil => exact ⟨.inl (), by simp [evalOp, read], rfl⟩
          | @cons head other tail rest headRelated tailRelated =>
              exact ⟨.inr (head, tail), by simp [evalOp, read], ⟨headRelated, tailRelated⟩⟩)
        scope next store environment long fresh agrees
      refine ⟨final, carried, ran, read, ?_, grown⟩
      generalize h : child.eval Finite.base (Native.pure pure) environment = list at related ⊢
      cases list <;> exact related
  | @listFold valueContext element result step initial values stepSound initialSound valuesSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_ternary (resultTy := result) stepSound initialSound valuesSound
        (Ch.Pure.left pure) (Ch.Pure.left (Ch.Pure.right pure)) (Ch.Pure.right (Ch.Pure.right pure))
        (fun step initial values => .mk .listFold [step, initial, values] result [] [])
        (fun step initial values => values.foldr step initial)
        (fun store step initial values counter stepCarried initialCarried valuesCarried
            stepValue initialValue valuesValue stepRead initialRead valuesRead steps start lists => by
          obtain ⟨answer, folded, related⟩ := list_fold_related steps start lists
          refine ⟨answer, ?_, related⟩
          simp only [evalOp, read_some valuesRead, stepRead, initialRead, Option.bind_some]
          change (List.foldrM (m := Option)
            (fun head rest => (stepCarried head).bind (fun next => next rest))
            initialCarried valuesCarried).bind
            (fun value => some (Entry.mk result value)) = some (Entry.mk result answer)
          change List.foldrM (m := Option)
            (fun head rest => (stepCarried head).bind (fun next => next rest))
            initialCarried valuesCarried = some answer at folded
          rw [folded]
          rfl)
        scope next store environment long fresh agrees
  | @app valueContext argument result function value functionSound valueSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := result) functionSound valueSound
        (Ch.Pure.left pure) (Ch.Pure.right pure)
        (fun head tail => .mk .app [head, tail] result [] [])
        (fun head tail => head tail)
        (fun store head tail counter headCarried tailCarried headValue tailValue
            headRead tailRead headRelated tailRelated => by
          obtain ⟨answer, applied, answerRelated⟩ := headRelated tailCarried tailValue tailRelated
          exact ⟨answer, by simp [evalOp, read_some headRead, tailRead, applied],
            answerRelated⟩)
        scope next store environment long fresh agrees
  | binary op left right leftSound rightSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary leftSound rightSound (Ch.Pure.left pure) (Ch.Pure.right pure)
        (fun first second => .mk _ [first, second] _ [] []) _ (binary_step op)
        scope next store environment long fresh agrees
  | unary op child childSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_unary childSound pure
        (fun level => .mk _ [level] _ [] []) _ (unary_step op)
        scope next store environment long fresh agrees
  | reduce op numeric tensor tensorSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_unary tensorSound pure
        (fun level => .mk (Mnemonic.reduction op) [level] _ [] [])
        (Finite.base.reduce op numeric)
        (fun store level counter carried value read related => by
          cases numeric <;>
          · have same : carried = value := funext related
            subst same
            refine ⟨_, ?_, rfl⟩
            cases op <;> simp [evalOp, reduceEntry, read_some read, Mnemonic.reduction] <;> rfl)
        scope next store environment long fresh agrees
  | @tensorIndex valueContext shape element table coordinate tableSound coordinateSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit, Phrase.eval]
      exact sound_binary (resultTy := element) tableSound coordinateSound
        (Ch.Pure.left pure) (Ch.Pure.right pure)
        (fun head tail => .mk .tensorIndex [head, tail] element [] [])
        (fun head tail => head tail)
        (fun store head tail counter headCarried tailCarried headValue tailValue
            headRead tailRead headRelated tailRelated => by
          simp only [Related] at tailRelated
          subst tailRelated
          refine ⟨headCarried tailCarried, ?_, headRelated tailCarried⟩
          simp [evalOp, read_some headRead, tailRead] <;>
            exact ⟨tailCarried, rfl, rfl⟩)
        scope next store environment long fresh agrees
  | @ite valueContext result condition onTrue onFalse conditionSound trueSound falseSound =>
      intro pure scope next store environment long fresh agrees
      simp only [emit]
      obtain ⟨final, carried, ran, read, related, grown⟩ :=
        sound_ternary (resultTy := result) conditionSound trueSound falseSound
        (Ch.Pure.left pure) (Ch.Pure.left (Ch.Pure.right pure))
        (Ch.Pure.right (Ch.Pure.right pure))
        (fun flag yes no => .mk .select [flag, yes, no] result [] [])
        (fun flag yes no => match flag with | true => yes | false => no)
        (fun store flag yes no counter flagCarried yesCarried noCarried flagValue
            yesValue noValue flagRead yesRead noRead flagRelated yesRelated noRelated => by
          simp only [Related] at flagRelated
          cases flagValue with
          | true =>
              rw [flagRelated] at flagRead
              refine ⟨yesCarried, ?_, yesRelated⟩
              simp only [evalOp, flagRead, Option.bind_some, yesRead]
              rfl
          | false =>
              rw [flagRelated] at flagRead
              refine ⟨noCarried, ?_, noRelated⟩
              simp only [evalOp, flagRead, Option.bind_some, noRead]
              rfl)
        scope next store environment long fresh agrees
      refine ⟨final, carried, ran, read, ?_, grown⟩
      simp only [Phrase.eval]
      cases flag : Phrase.eval Finite.base condition (Native.pure (Ch.Pure.left pure)) environment
      · rw [flag] at related
        exact related
      · rw [flag] at related
        exact related
  | argsNil =>
      intro _ scope next store environment _ _ _
      refine ⟨store, ?_, trivial, extends_refl store next⟩
      simp only [emit, evalOps]
  | @argsCons valueContext ty types first rest firstSound restSound =>
      intro pure scope next store environment long fresh agrees
      obtain ⟨firstFinal, firstCarried, firstRan, firstRead, firstRelated, firstGrown⟩ :=
        firstSound (Ch.Pure.left pure) scope next store environment long fresh agrees
      have firstEmitted := emit_scoped (budget := budget) first scope next (Ch.Pure.left pure) long fresh
      have restFresh : ∀ level ∈ scope, level < (emit budget first scope next).2.2 :=
        fun level member => Nat.lt_of_lt_of_le (fresh level member) firstEmitted.growth
      have restAgrees : Agrees scope environment firstFinal :=
        agrees_of_extends (fun bound => scope_bounded long fresh bound) agrees firstGrown
      obtain ⟨restFinal, restRan, restRelated, restGrown⟩ :=
        restSound (Ch.Pure.right pure) scope (emit budget first scope next).2.2 firstFinal
          environment long restFresh restAgrees
      refine ⟨restFinal, ?_, ?_, ?_⟩
      · simp only [emit]
        rw [evalOps_append _ _ _ _ _ firstRan, ← firstEmitted.2.1]
        exact restRan
      · simp only [emit, Phrase.eval, RelatedArgs, List.getD_cons_zero, List.drop_one,
          List.tail_cons]
        refine ⟨⟨firstCarried, ?_, firstRelated⟩, restRelated⟩
        rw [read_of_extends restGrown firstEmitted.2.2]
        exact firstRead
      · exact extends_trans firstEmitted.growth firstGrown restGrown
  | @tabulate valueContext shape element body bodySound =>
      intro pure scope next store environment long fresh agrees
      have witness : ∀ index : Shape.Index shape,
          ∃ carried : Value element,
            ((evalRegion store (next + 1)
                (.mk (some (.index shape))
                  (emit budget body ((next + 1) :: scope) (next + 2)).2.1
                  (emit budget body ((next + 1) :: scope) (next + 2)).1)
                ⟨.index shape, index⟩).bind fun entry => entry.read element)
              = some carried ∧
            Related element carried (body.eval Finite.base (Native.pure pure) (index, environment)) := by
        intro index
        obtain ⟨bodyFinal, bodyCarried, ran, read, related, _⟩ :=
          bodySound pure ((next + 1) :: scope) (next + 2)
            (store.set (next + 1) ⟨.index shape, index⟩)
            (index, environment)
            (by simpa using Nat.succ_le_succ long)
            (by
              intro level member
              rcases List.mem_cons.mp member with head | tail
              · omega
              · have := fresh level tail; omega)
            (agrees_cons long (fun other member => Nat.lt_succ_of_lt (fresh other member))
              agrees (show Related (.index shape) index index from rfl))
        refine ⟨bodyCarried, ?_, related⟩
        simp only [evalRegion, Region.body, Region.result]
        rw [ran, Option.bind_some, ← read_eq_bind]
        exact read
      refine ⟨store.set next ⟨.tensor shape element, fun index => (witness index).choose⟩,
        (fun index => (witness index).choose), ?_, ?_, ?_, extends_set _ _ _⟩
      · simp only [emit, evalOps, evalOp, Region.argument, ite_true]
        rw [Shape.product_some shape _ (fun index => (witness index).choose)
          (fun index => (witness index).choose_spec.1)]
        rfl
      · simp only [emit]
        exact Store.read_set_self _ _ _ _
      · intro index
        exact (witness index).choose_spec.2
  | @valueSumCases valueContext left right result scrutinee onLeft onRight
      scrutineeSound leftSound rightSound =>
      intro pure scope next store environment long fresh agrees
      obtain ⟨scrutineeFinal, scrutineeCarried, scrutineeRan, scrutineeRead,
        scrutineeRelated, scrutineeGrown⟩ :=
        scrutineeSound (Ch.Pure.left pure) scope next store environment long fresh agrees
      have scrutineeEmitted := emit_scoped (budget := budget) scrutinee scope next (Ch.Pure.left pure) long fresh
      have innerAgrees : Agrees scope environment scrutineeFinal :=
        agrees_of_extends (fun bound => scope_bounded long fresh bound) agrees scrutineeGrown
      have innerFresh : ∀ other ∈ scope, other < (emit budget scrutinee scope next).2.2 + 1 :=
        fun other member =>
          Nat.lt_succ_of_lt
            (Nat.lt_of_lt_of_le (fresh other member) scrutineeEmitted.growth)
      have longer : (left :: valueContext).length ≤
          (((emit budget scrutinee scope next).2.2 + 1) :: scope).length := by
        simpa using Nat.succ_le_succ long
      simp only [emit, Phrase.eval]
      cases scrutineeCarried with
      | inl storedValue =>
          cases semantic :
            scrutinee.eval Finite.base (Native.pure (Ch.Pure.left pure)) environment with
          | inr semanticValue =>
              rw [semantic] at scrutineeRelated
              exact scrutineeRelated.elim
          | inl semanticValue =>
              rw [semantic] at scrutineeRelated
              have branchRelated : Related left storedValue semanticValue := scrutineeRelated
              obtain ⟨bodyFinal, bodyCarried, bodyRan, bodyRead, bodyRelated, _⟩ :=
                leftSound (Ch.Pure.left (Ch.Pure.right pure))
                  (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                  ((emit budget scrutinee scope next).2.2 + 2)
                  (scrutineeFinal.set ((emit budget scrutinee scope next).2.2 + 1)
                    ⟨left, storedValue⟩)
                  (semanticValue, environment) longer
                  (by
                    intro level member
                    rcases List.mem_cons.mp member with head | tail
                    · omega
                    · have := innerFresh level tail; omega)
                  (agrees_cons long innerFresh innerAgrees branchRelated)
              refine ⟨scrutineeFinal.set (emit budget scrutinee scope next).2.2
                ⟨result, bodyCarried⟩, bodyCarried, ?_, ?_, bodyRelated, ?_⟩
              · rw [evalOps_append _ _ _ _ _ scrutineeRan, ← scrutineeEmitted.2.1, evalOps]
                simp only [evalOp, Region.argument, scrutineeRead, Option.bind_some,
                  evalRegion, Region.body, Region.result]
                rw [bodyRan, Option.bind_some, read_some bodyRead]
                simp [Entry.read, evalOps]
              · exact Store.read_set_self _ _ _ _
              · exact extends_trans scrutineeEmitted.growth scrutineeGrown
                  (extends_set scrutineeFinal _ _)
      | inr storedValue =>
          cases semantic :
            scrutinee.eval Finite.base (Native.pure (Ch.Pure.left pure)) environment with
          | inl semanticValue =>
              rw [semantic] at scrutineeRelated
              exact scrutineeRelated.elim
          | inr semanticValue =>
              rw [semantic] at scrutineeRelated
              have branchRelated : Related right storedValue semanticValue := scrutineeRelated
              have leftEmitted := emit_scoped (budget := budget) onLeft
                (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                ((emit budget scrutinee scope next).2.2 + 2)
                (Ch.Pure.left (Ch.Pure.right pure)) longer
                (by
                  intro level member
                  rcases List.mem_cons.mp member with head | tail
                  · omega
                  · have := innerFresh level tail; omega)
              obtain ⟨bodyFinal, bodyCarried, bodyRan, bodyRead, bodyRelated, _⟩ :=
                rightSound (Ch.Pure.right (Ch.Pure.right pure))
                  ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                    ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
                  ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                    ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)
                  (scrutineeFinal.set
                    (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                      ((emit budget scrutinee scope next).2.2 + 2)).2.2 ⟨right, storedValue⟩)
                  (semanticValue, environment) (by simpa using Nat.succ_le_succ long)
                  (by
                    intro level member
                    have count := leftEmitted.2.1
                    rcases List.mem_cons.mp member with head | tail
                    · omega
                    · have := innerFresh level tail; omega)
                  (agrees_cons long
                    (fun other member => by
                      have count := leftEmitted.2.1
                      have := innerFresh other member
                      omega)
                    innerAgrees branchRelated)
              refine ⟨scrutineeFinal.set (emit budget scrutinee scope next).2.2
                ⟨result, bodyCarried⟩, bodyCarried, ?_, ?_, bodyRelated, ?_⟩
              · rw [evalOps_append _ _ _ _ _ scrutineeRan, ← scrutineeEmitted.2.1, evalOps]
                simp only [evalOp, Region.argument, scrutineeRead, Option.bind_some,
                  Region.levels, Option.isSome_some, ite_true]
                rw [show (emit budget scrutinee scope next).2.2 + 1 +
                    (1 + Op.levelsOf (emit budget onLeft
                      (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                      ((emit budget scrutinee scope next).2.2 + 2)).2.1)
                    = (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                      ((emit budget scrutinee scope next).2.2 + 2)).2.2 by
                  have count := leftEmitted.2.1
                  omega]
                simp only [evalRegion, Region.body, Region.result]
                rw [bodyRan, Option.bind_some, read_some bodyRead]
                simp [Entry.read, evalOps]
              · exact Store.read_set_self _ _ _ _
              · exact extends_trans scrutineeEmitted.growth scrutineeGrown
                  (extends_set scrutineeFinal _ _)

end RePPL.Choir
