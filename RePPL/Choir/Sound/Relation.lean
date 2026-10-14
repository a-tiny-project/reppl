import RePPL.Choir.Fragment
import RePPL.Choir.Wellformed
import RePPL.Choir.Weaken
import RePPL.Ch.Finite.Same

/-! What a lowered module means, related to the term evaluator's table.

`runModule` reads an arbitrary module and knows nothing about `emit`. This
module is where the two meet: a logical relation between the dialect's carrier
and lambda-Ch's, lifted to measures, and the statement `Sound` that one phrase's
lowering satisfies it.

The relation on measures is not equality and cannot be. A `.code` judgment at an
arrow type is reachable, because `Code.ret (Val.lam ...)` is admitted and the
term evaluator answers on it, and no total function is recoverable from the
partial one a region computes. So the computation case says that no pair of
integrands which cannot tell related values apart can tell the two tables
apart, which is true at every type and becomes `Equivalent` at an arrow-free
one.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-- A store agrees with an environment under a scope when every variable of the
context reads back, at the level `emit` would give it, as a value related to the
one the environment holds. The shape mirrors `emit`'s `.var` clause and
`Phrase.eval`'s together, so neither proof has to do list surgery. -/
def Agrees {context : Ctx} (scope : List Nat)
    (environment : Env Finite.base context) (store : Store) : Prop :=
  ∀ {ty : Ty} (bound : Var context ty),
    ∃ carried, store.read (scope.getD (varIndex bound) 0) ty = some carried ∧
      Related ty carried (bound.get Finite.base environment)

/-- A store extends another when it leaves every level below the counter alone.
Emitted operations only ever write at the counter and above, and every later
operand names a level below it, so this is what carries a value across a
sequence. -/
def Extends (store final : Store) (next : Nat) : Prop :=
  ∀ level, level < next → final level = store level

theorem extends_refl (store : Store) (next : Nat) : Extends store store next :=
  fun _ _ => rfl

theorem extends_set (store : Store) (next : Nat) (entry : Entry) :
    Extends store (store.set next entry) next :=
  fun level below => by simp only [Store.set, ite_eq_right (Nat.ne_of_lt below)]

theorem extends_trans {first second third : Store} {next other : Nat}
    (growth : next ≤ other) (left : Extends first second next)
    (right : Extends second third other) : Extends first third next :=
  fun level below => (right level (Nat.lt_of_lt_of_le below growth)).trans (left level below)

theorem agrees_of_extends {context : Ctx} {scope : List Nat}
    {environment : Env Finite.base context} {store final : Store} {next : Nat}
    (bounded : ∀ {ty : Ty} (bound : Var context ty),
      scope.getD (varIndex bound) 0 < next)
    (agrees : Agrees scope environment store)
    (grown : Extends store final next) : Agrees scope environment final := by
  intro ty bound
  obtain ⟨carried, read, related⟩ := agrees bound
  refine ⟨carried, ?_, related⟩
  rw [Store.read, grown _ (bounded bound)]
  exact read

/-- Every level the scope names is below the counter. A scope at least as long
as the context lists a level for each variable, and every level it lists was
allocated before the counter, so no variable's reading can be disturbed by a
run that starts there. -/
theorem scope_bounded {context : Ctx} {scope : List Nat} {next : Nat}
    (long : context.length ≤ scope.length) (fresh : ∀ level ∈ scope, level < next)
    {ty : Ty} (bound : Var context ty) : scope.getD (varIndex bound) 0 < next := by
  have inRange : varIndex bound < scope.length :=
    Nat.lt_of_lt_of_le (varIndex_lt bound) long
  refine fresh _ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange]
  exact List.getElem_mem inRange

/-- A frame preserves every read below its counter. -/
theorem read_of_extends {store final : Store} {next level : Nat} {ty : Ty}
    (grown : Extends store final next) (below : level < next) :
    final.read level ty = store.read level ty := by
  rw [Store.read, Store.read, grown level below]

/-- A tuple of levels carries an argument telescope when each level reads back
as a value related to the corresponding component. -/
def RelatedArgs : (types : List Ty) → List Nat → Store →
    Args.Denote Finite.base types → Prop
  | [], _, _, _ => True
  | ty :: rest, levels, store, denotation =>
      (∃ carried, store.read (levels.getD 0 0) ty = some carried ∧
          Related ty carried denotation.1) ∧
        RelatedArgs rest (levels.drop 1) store denotation.2


/-- At an arrow-free type the relation is a function: a related pair decodes to
the lambda-Ch value it is related to. This is what turns the logical relation
the induction carries into the `Equivalent` the theorem states. -/
theorem decode_of_related : (ty : Ty) → Ground ty = true →
    (stored : Value ty) → (semantic : ty.denote Finite.base) →
    Related ty stored semantic → decode ty stored = some semantic
  | .unit, _, _, _, related => by rw [decode, related]
  | .bool, _, _, _, related => by rw [decode, related]
  | .atom, _, _, _, related => by rw [decode, related]
  | .nat, _, _, _, related => by rw [decode, related]
  | .real, _, _, _, related => by rw [decode, related]
  | .nnreal, _, _, _, related => by rw [decode, related]
  | .positive, _, _, _, related => by rw [decode, related]
  | .unitInterval, _, _, _, related => by rw [decode, related]
  | .index _, _, _, _, related => by rw [decode, related]
  | .product left right, ground, stored, semantic, related => by
      rw [decode]
      rw [decode_of_related left (Bool.and_eq_true_iff.mp ground).1 _ _ related.1]
      rw [Option.bind]
      rw [decode_of_related right (Bool.and_eq_true_iff.mp ground).2 _ _ related.2]
      rfl
  | .sum left right, ground, stored, semantic, related => by
      match stored, semantic, related with
      | .inl stored, .inl semantic, related =>
          show (decode left stored).map Sum.inl = some (Sum.inl semantic)
          rw [decode_of_related left (Bool.and_eq_true_iff.mp ground).1 _ _ related]
          rfl
      | .inr stored, .inr semantic, related =>
          show (decode right stored).map Sum.inr = some (Sum.inr semantic)
          rw [decode_of_related right (Bool.and_eq_true_iff.mp ground).2 _ _ related]
          rfl
  | .arrow _ _, ground, _, _, _ => by simp [Ground] at ground
  | .thunk _ _, ground, _, _, _ => by simp [Ground] at ground
  | .list element, ground, stored, semantic, related => by
      change stored.mapM (decode element) = some semantic
      induction related with
      | nil => rfl
      | cons head tail induction =>
          simp only [List.mapM_cons, decode_of_related element ground _ _ head, induction]
          rfl
  | .tensor shape element, ground, stored, semantic, related => by
      show Shape.product (fun result => some result) Option.bind shape
          (fun index => decode element (stored index)) = some semantic
      exact Shape.product_some shape _ semantic
        fun index => decode_of_related element ground _ _ (related index)
termination_by ty => ty


/-- Two tables on the two carriers agree when no pair of integrands that cannot
tell related values apart can tell them apart either. Weights are terms, and
two tables that group the same mass differently give integrals that are equal
as reals but not as terms, so the integrals are compared by the reals they
denote.

The induction cannot state its computation case with `decode`. A `.code`
judgment at an arrow type is reachable -- `Code.ret (Val.lam ...)` is admitted
and the term evaluator answers on it -- and `decode` is `none` there, so the
agreement the theorem states is false at that judgment. This is the relation
that is true at every type and becomes that agreement at an arrow-free one. -/
def RelatedMeasure (ty : Ty) (answers : Finite.Table (Value ty))
    (mu : Finite.Table (ty.denote Finite.base)) : Prop :=
  ∀ (left : Value ty → Finite.NNTerm) (right : ty.denote Finite.base → Finite.NNTerm),
    (∀ stored semantic, Related ty stored semantic → (left stored).denote = (right semantic).denote) →
    (answers.integral left).denote = (mu.integral right).denote

/-- Two tables over one carrier integrate every integrand to the same real. -/
def Equivalent {α : Type} (left right : Finite.Table α) : Prop :=
  ∀ integrand : α → Finite.NNTerm,
    (left.integral integrand).denote = (right.integral integrand).denote

/-- At an arrow-free type the relation on tables is equivalence of the decoded
table and the term evaluator's. -/
theorem equivalent_of_relatedMeasure {ty : Ty} (ground : Ground ty = true)
    {answers : Finite.Table (Value ty)}
    {mu : Finite.Table (ty.denote Finite.base)}
    (related : RelatedMeasure ty answers mu) :
    Equivalent (answers.map (decode ty)) (mu.map some) := by
  intro integrand
  rw [Finite.Table.integral_map, Finite.Table.integral_map]
  refine related _ _ fun stored semantic pair => ?_
  rw [decode_of_related ty ground stored semantic pair]

/-! ### Relating a code's stores to the graph's measure

`RelatedMeasure` compares two measures over the *values* they carry. That is
the right strength for the result, and it is not enough to sequence a `bind`:
a bind runs its continuation from the store its source reached, and that
continuation reads more of the store than the one level the source's answer
lives at. So the relation a code carries is stated over stores.

It stays an equality of integrals rather than a row-by-row correspondence,
because the dialect may answer one of the graph's rows with several of its own.
A lowered `ite` under a live uniform draw evaluates both arms; when the arm the
draw did not select compares the draw again, the sub-interval that the graph
covers in one row comes out of the dialect in two. The two carry the same mass
at the same value, and no row-wise relation can say so.

Two side conditions keep the statement provable. The integrands need only agree
at stores the run can reach, which is what `frame` names, and at values the
graph's measure carries, which is what `Supported` names -- a bind learns its
continuation's table only at the rows its source produced. -/

/-- A value one of a measure's rows carries. -/
def Supported {α : Type} (measure : Finite.Table α) (value : α) : Prop :=
  ∃ row ∈ measure.weights, row.1 = value

/-- Every store a code reaches reads a value at its level, and that value is
related to one of the values the graph's measure carries.

An integral cannot say this, and a `bind` cannot do without it: to run its
continuation from one of its source's stores it must know the environment the
graph ran that continuation in, and this is what names it. It is much weaker
than a row-by-row correspondence -- it says nothing about mass -- so splitting
one of the graph's rows into several of the dialect's preserves it. -/
def Reaches (ty : Ty) (level : Nat) (measure : Finite.Table Store)
    (mu : Finite.Table (ty.denote Finite.base)) : Prop :=
  ∀ row ∈ measure.weights, ∃ (carried : Value ty) (semantic : ty.denote Finite.base),
    row.1.read level ty = some carried ∧ Related ty carried semantic ∧
      Supported mu semantic

/-- A code's stores and the graph's measure, integrating alike. -/
def RelatedStores (ty : Ty) (level : Nat) (frame : Store → Prop)
    (measure : Finite.Table Store)
    (mu : Finite.Table (ty.denote Finite.base)) : Prop :=
  ∀ (atStored : Store → Finite.NNTerm) (atSemantic : ty.denote Finite.base → Finite.NNTerm),
    (∀ (mid : Store), frame mid → ∀ (carried : Value ty)
      (semantic : ty.denote Finite.base), Supported mu semantic →
        mid.read level ty = some carried → Related ty carried semantic →
        (atStored mid).denote = (atSemantic semantic).denote) →
    (measure.integral atStored).denote = (mu.integral atSemantic).denote

/-- What one computation's lowering, started at `next` from `store`, delivers
against the table `mu`: a table over stores that sequences with whatever
follows, leaves every level below `next` alone, and reads back at the result
level as `mu` does. Sequencing gives the bind's rows only up to `Same`,
because the run nests its binds the other way round and term weights are
associative only as the reals they denote. `Sound` promises it against the finite output graph's
measure. The guarded loop promises it against a measure that graph does not
compute. -/
abbrev Realizes (budget : Nat) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) (scope : List Nat) (next : Nat) (store : Store)
    (mu : Finite.Table (ty.denote Finite.base)) : Prop :=
  ∃ measure : Finite.Table Store,
    (∀ (rest : List Op) (kernel : Store → Finite.Table Store),
      (∀ row ∈ measure.weights,
        runOps row.1 (next + Op.levelsOf (emit budget code scope next).2.1) rest
          = some (kernel row.1)) →
      ∃ ran, runOps store next ((emit budget code scope next).2.1 ++ rest) = some ran ∧
        Finite.Table.Same ran (Finite.Table.bind measure kernel)) ∧
    (∀ row ∈ measure.weights, Extends store row.1 next) ∧
    Reaches ty (emit budget code scope next).1 measure mu ∧
    RelatedStores ty (emit budget code scope next).1
      (fun mid => Extends store mid next) measure mu

/-- Where a lowering starts: `scope` names a level for every variable of the
context, each of them below `next`, and `store` holds at each a value related to
the environment's. A computation's lowering is sound from every such start, and
entering a binder or a region starts its body from another. -/
structure Placed {context : Ctx} (scope : List Nat) (next : Nat) (store : Store)
    (environment : Env Finite.base context) : Prop where
  long : context.length ≤ scope.length
  fresh : ∀ level ∈ scope, level < next
  agrees : Agrees scope environment store

/-- What the lowering of one phrase guarantees, indexed by its judgment.
A value and an argument tuple extend the store with values related to what
`Phrase.eval` computes. A computation produces a measure over stores whose
reading at the result level agrees with the term evaluator's table.
All three carry the frame condition, because an operand emitted later names a
level defined earlier and nothing may disturb it. -/
def Sound (budget : Nat) : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Prop
  | context, .val ty, value =>
      ∀ (pure : Native value) (scope : List Nat) (next : Nat) (store : Store)
        (environment : Env Finite.base context),
        context.length ≤ scope.length →
        (∀ level ∈ scope, level < next) →
        Agrees scope environment store →
        ∃ final carried,
          evalOps store next (emit budget value scope next).2.1 = some final ∧
          final.read (emit budget value scope next).1 ty = some carried ∧
          Related ty carried (value.eval Finite.base (Native.pure pure) environment) ∧
          Extends store final next
  | context, .code _ ty, code =>
      ∀ (_admitted : code.lowered = true) (_flips : DrawsByThreshold code)
        (scope : List Nat) (next : Nat)
        (store : Store) (environment : Env Finite.base context)
        (mu : Finite.Table (ty.denote Finite.base)),
        Placed scope next store environment →
        Finite.table? code environment = some mu →
        Realizes budget code scope next store mu
  | context, .args types, arguments =>
      ∀ (pure : Native arguments) (scope : List Nat) (next : Nat) (store : Store)
        (environment : Env Finite.base context),
        context.length ≤ scope.length →
        (∀ level ∈ scope, level < next) →
        Agrees scope environment store →
        ∃ final,
          evalOps store next (emit budget arguments scope next).2.1 = some final ∧
          RelatedArgs types (emit budget arguments scope next).1 final
            (arguments.eval Finite.base (Native.pure pure) environment) ∧
          Extends store final next

/-- The empty context agrees with the empty store under any scope, because it
has no variables to disagree about. -/
theorem agrees_empty (scope : List Nat) (store : Store) :
    Agrees (context := []) scope () store :=
  fun bound => nomatch bound

/-- The sequencing clause with nothing following is the plain run, up to
`Same`. -/
theorem runOps_of_sequence {store : Store} {next : Nat} {ops : List Op}
    {measure : Finite.Table Store}
    (sequences : ∀ (rest : List Op) (kernel : Store → Finite.Table Store),
      (∀ row ∈ measure.weights,
        runOps row.1 (next + Op.levelsOf ops) rest = some (kernel row.1)) →
      ∃ ran, runOps store next (ops ++ rest) = some ran ∧
        Finite.Table.Same ran (Finite.Table.bind measure kernel)) :
    ∃ ran, runOps store next ops = some ran ∧ Finite.Table.Same ran measure := by
  obtain ⟨ran, found, same⟩ := sequences [] Finite.Table.dirac (fun row _ => runOps.eq_1 row.1 _)
  rw [List.append_nil] at found
  exact ⟨ran, found, same.trans (Finite.Table.Same.bind_dirac measure)⟩

end RePPL.Choir
