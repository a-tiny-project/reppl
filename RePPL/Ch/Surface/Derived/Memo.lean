module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.Shape
import RePPL.Ch.Surface.Core
meta import Trust.Claim

@[expose] public section

/-! Finite-key memoization, desugared.

`mem` memoizes a `prob` computation at a key and hands back an arrow, so one
key read twice must return one draw. Nothing in the core interprets it: the
finite base returns no table for it and the continuous base has no carrier at
an arrow type at all.

This module removes the need for a core rule at finitely many keys. The whole
table is drawn once, up front and independently across keys, and the arrow is
the lookup into that table. Sharing is then a property of the syntax rather
than a new semantic object: both reads project the same drawn value.

The table is shaped like the key rather than flattened onto one tensor axis.
That is forced, not chosen. `Phrase` mentions `.index shape` in exactly two
forms, `tabulate`, which binds an index, and `tensorIndex`, which consumes one,
so no phrase constructs an index value and a closed `Val [] (.index shape)`
does not exist. A key cannot be encoded into an index, and a tensor of
enumerated keys cannot be tabulated, because the only eliminator of a bound
index needs a tensor that a `tabulate` in the same context must have built.
A single `vmap` over enumerated keys is therefore writable at an `.index` key
and nowhere else, and that is exactly where this module writes one.

Every recursion here is structural in the finiteness evidence, so the work is
bounded by the key type and a closed program reduces in the kernel.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Memo

/-- Syntactic evidence that a key type has finitely many inhabitants.

`Key` admits `.nat` and tensors over `.nat`, which have infinitely many
inhabitants when the tensor has an entry. This is a proper subset of the keys
`mem` accepts. It is the fragment the desugaring covers.

The constructors cover unit, Boolean, and finite tensor-index types, then
products and sums of those types. This is a sufficient structural criterion,
not a characterization of every finite key type: for example, a finite tensor
of Boolean keys is finite but has no direct `FiniteKey` constructor. The
evidence determines a finite table representation that can be sampled once
and read repeatedly by the memoization expansion.
-/
inductive FiniteKey : Syntax.Type.Ty → Type where
  | unit : FiniteKey .unit
  | bool : FiniteKey .bool
  | index (shape : Syntax.Type.Shape) : FiniteKey (.index shape)
  | product {left right : Syntax.Type.Ty} :
      FiniteKey left → FiniteKey right → FiniteKey (.product left right)
  | sum {left right : Syntax.Type.Ty} :
      FiniteKey left → FiniteKey right → FiniteKey (.sum left right)

/-- Every finite key is a key `mem` accepts. -/
@[trust_claim] def FiniteKey.key : {ty : Syntax.Type.Ty} → FiniteKey ty → Syntax.Core.Key ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .index shape => .index shape
  | _, .product left right => .product (FiniteKey.key left) (FiniteKey.key right)
  | _, .sum left right => .sum (FiniteKey.key left) (FiniteKey.key right)

/-- The type of the memo table: one entry per key, shaped like the key.

A product key curries, so the table for `left × right` is a table of tables.
A sum key pairs the two sides' tables. An index key is the tensor the brief
asks for, and it is the only case that is one.
-/
@[trust_claim] def FiniteKey.table :
    {ty : Syntax.Type.Ty} → FiniteKey ty → Syntax.Type.Ty → Syntax.Type.Ty
  | _, .unit, result => result
  | _, .bool, result => .product result result
  | _, .index shape, result => .tensor shape result
  | _, .product left right, result => FiniteKey.table left (FiniteKey.table right result)
  | _, .sum left right, result =>
      .product (FiniteKey.table left result) (FiniteKey.table right result)

/-- Read one key's entry out of the table. This is the memoized arrow's body,
and it is a value, so reading twice at one key is literally the same phrase
applied twice to the same drawn table. -/
@[trust_claim] def FiniteKey.read :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      {context : Syntax.Core.Ctx} →
      Syntax.Core.Val context (finite.table result) →
      Syntax.Core.Val context ty →
      Syntax.Core.Val context result
  | _, .unit, _, _, table, _ => table
  | _, .bool, result, context, table, key =>
      let entries : Syntax.Core.Val context (.product result result) := table
      ch% if key then entries.2 else entries.1
  | _, .index shape, result, context, table, key =>
      let entries : Syntax.Core.Val context (.tensor shape result) := table
      ch% entries[key]
  | _, .product left right, _, _, table, key =>
      FiniteKey.read right (FiniteKey.read left table (ch% key.1)) (ch% key.2)
  | _, .sum left right, result, context, table, key =>
      let entries : Syntax.Core.Val context (.product (left.table result) (right.table result)) :=
        table
      ch% match key with
        | inl part => FiniteKey.read left entries.1 part
        | inr part => FiniteKey.read right entries.2 part

/-- Split a product key's binder into its two components. -/
@[trust_claim] def FiniteKey.uncurry {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} :
    Syntax.Binding.Substitution (.product left right :: context) (right :: left :: context)
  | _, .head => ch% left, right ⊢ (left, right)
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- Rebuild a key from a narrower binder, for the two sides of a sum. -/
@[trust_claim] def FiniteKey.inject {context : Syntax.Core.Ctx} {key source : Syntax.Type.Ty}
    (built : Syntax.Core.Val (source :: context) key) :
    Syntax.Binding.Substitution (key :: context) (source :: context)
  | _, .head => built
  | _, .tail boundVar => .var (.tail boundVar)

/-- Draw the whole table: one run of the body per key, independent of the rest.

At an `.index` key this is one `vmap` of the body over the identity tensor of
indices. Everywhere else it is a chain of binds over the body instantiated at
each constructor, which is the same independent product written out in
sequence, because no branch's binder is in scope in another.
-/
@[trust_claim] def FiniteKey.draws :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      {context : Syntax.Core.Ctx} →
      Syntax.Core.Code (ty :: context) .prob result →
      Syntax.Core.Code context .prob (finite.table result)
  | _, .unit, _, _, body => body.instantiate (ch% ())
  | _, .bool, _, _, body =>
      let onFalse := body.instantiate (ch% false)
      let onTrue := body.instantiate (ch% true)
      ch% do
        let first ← onFalse
        let second ← onTrue
        return (first, second)
  | _, .index shape, _, _, body =>
      ch% vmap (tabulate fun (index : Fin shape) => index) fun key => body
  | _, .product left right, _, _, body =>
      FiniteKey.draws left (FiniteKey.draws right (body.subst FiniteKey.uncurry))
  | .sum leftTy rightTy, .sum left right, _, context, body =>
      let onLeft := FiniteKey.draws left
        (body.subst (FiniteKey.inject
          (ch% key ⊢ inl key : Syntax.Core.Val (leftTy :: context) (.sum leftTy rightTy))))
      let onRight := FiniteKey.draws right
        (body.subst (FiniteKey.inject
          (ch% key ⊢ inr key : Syntax.Core.Val (rightTy :: context) (.sum leftTy rightTy))))
      ch% do
        let first ← onLeft
        let second ← onRight
        return (first, second)

/-- `mem` at a finite key: draw the table, then return the lookup as an arrow.

The judgment is exactly `Code.mem`'s, so this is a drop-in meaning for the
constructor the core leaves uninterpreted.
-/
@[trust_claim] def FiniteKey.memo {ty : Syntax.Type.Ty} (finite : FiniteKey ty)
    {result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (body : Syntax.Core.Code (ty :: context) .prob result) :
    Syntax.Core.Code context .prob (.arrow ty result) :=
  ch% do
    let table ← finite.draws body
    return fun (key : ty) => FiniteKey.read finite table key

/-- The desugaring's shape, spelled out once so a reader need not unfold it. -/
@[trust_claim] theorem FiniteKey.memo_expands {ty : Syntax.Type.Ty} (finite : FiniteKey ty)
    {result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (body : Syntax.Core.Code (ty :: context) .prob result) :
    finite.memo body =
      Syntax.Core.Code.bind (finite.draws body)
        (Syntax.Core.Code.ret (.lam (finite.read (.var (.tail .head)) (.var .head)))) :=
  rfl

/-! ### The table as a function on its key

`FiniteKey.read` is the syntactic lookup. The two definitions below are its
meaning in any base, a pair of inverse maps between a table and the function
it tabulates, so a law on tables is a law on functions and back. `keys` lists
every inhabitant of a finite key once, in the order the draws visit them.
-/

/-- Read one entry of a denoted table. It is the meaning of `FiniteKey.read`. -/
@[trust_claim] def FiniteKey.lookup {base : Syntax.Core.Base} :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      (finite.table result).denote base →
      ty.denote base →
      result.denote base
  | _, .unit, _, table, _ => table
  | _, .bool, _, table, key =>
      match key with
      | true => table.2
      | false => table.1
  | _, .index _, _, table, key => table key
  | _, .product left right, _, table, key =>
      FiniteKey.lookup right (FiniteKey.lookup left table key.1) key.2
  | _, .sum left right, _, table, key =>
      match key with
      | .inl key => FiniteKey.lookup left table.1 key
      | .inr key => FiniteKey.lookup right table.2 key

/-- Store a function on a finite key as its table. -/
@[trust_claim] def FiniteKey.tabulate {base : Syntax.Core.Base} :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      (ty.denote base → result.denote base) →
      (finite.table result).denote base
  | _, .unit, _, entries => entries ()
  | _, .bool, _, entries => (entries false, entries true)
  | _, .index _, _, entries => entries
  | _, .product left right, _, entries =>
      FiniteKey.tabulate left fun first =>
        FiniteKey.tabulate right fun second => entries (first, second)
  | _, .sum left right, _, entries =>
      (FiniteKey.tabulate left fun key => entries (.inl key),
        FiniteKey.tabulate right fun key => entries (.inr key))

/-- Reading a tabulated function returns the function. -/
@[trust_claim] theorem FiniteKey.lookup_tabulate {base : Syntax.Core.Base} :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      (entries : ty.denote base → result.denote base) →
      finite.lookup (finite.tabulate entries) = entries
  | _, .unit, _, _ => rfl
  | _, .bool, _, entries => by
      funext key
      cases key <;> rfl
  | _, .index _, _, _ => rfl
  | _, .product left right, _, entries => by
      funext key
      change FiniteKey.lookup right (FiniteKey.lookup left (FiniteKey.tabulate left _) key.1) key.2 = _
      rw [FiniteKey.lookup_tabulate left, FiniteKey.lookup_tabulate right]
      rfl
  | _, .sum left right, _, entries => by
      funext key
      cases key with
      | inl key =>
          change FiniteKey.lookup left (FiniteKey.tabulate left _) key = _
          rw [FiniteKey.lookup_tabulate left]
      | inr key =>
          change FiniteKey.lookup right (FiniteKey.tabulate right _) key = _
          rw [FiniteKey.lookup_tabulate right]

/-- Tabulating a table's readings returns the table. -/
@[trust_claim] theorem FiniteKey.tabulate_lookup {base : Syntax.Core.Base} :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      (table : (finite.table result).denote base) →
      finite.tabulate (finite.lookup table) = table
  | _, .unit, _, _ => rfl
  | _, .bool, _, _ => rfl
  | _, .index _, _, _ => rfl
  | _, .product left right, _, table => by
      change FiniteKey.tabulate left (fun first => FiniteKey.tabulate right
        (FiniteKey.lookup right (FiniteKey.lookup left table first))) = table
      simp only [FiniteKey.tabulate_lookup right]
      exact FiniteKey.tabulate_lookup left table
  | _, .sum left right, _, table => by
      change (FiniteKey.tabulate left (FiniteKey.lookup left table.1),
        FiniteKey.tabulate right (FiniteKey.lookup right table.2)) = table
      rw [FiniteKey.tabulate_lookup left, FiniteKey.tabulate_lookup right]
      rfl

/-- Two tables with the same readings are the same table. -/
@[trust_claim] theorem FiniteKey.lookup_injective {base : Syntax.Core.Base} {ty : Syntax.Type.Ty}
    (finite : FiniteKey ty) {result : Syntax.Type.Ty}
    {left right : (finite.table result).denote base}
    (same : finite.lookup left = finite.lookup right) : left = right := by
  rw [← FiniteKey.tabulate_lookup finite left, same, FiniteKey.tabulate_lookup]

/-- Every inhabitant of a finite key, in the order its table is drawn. -/
@[trust_claim] def FiniteKey.keys (base : Syntax.Core.Base) :
    {ty : Syntax.Type.Ty} → FiniteKey ty → List (ty.denote base)
  | _, .unit => [()]
  | _, .bool => [false, true]
  | _, .index shape => Syntax.Type.Shape.enumerate shape
  | _, .product left right =>
      (FiniteKey.keys base left).flatMap fun first =>
        (FiniteKey.keys base right).map fun second => (first, second)
  | _, .sum left right =>
      (FiniteKey.keys base left).map Sum.inl ++ (FiniteKey.keys base right).map Sum.inr

/-- The key list is complete. -/
@[trust_claim] theorem FiniteKey.mem_keys (base : Syntax.Core.Base) :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      (key : ty.denote base) →
      key ∈ finite.keys base
  | _, .unit, () => List.Mem.head _
  | _, .bool, false => List.Mem.head _
  | _, .bool, true => List.Mem.tail _ (List.Mem.head _)
  | _, .index shape, key => Syntax.Type.Shape.mem_enumerate shape key
  | _, .product left right, key =>
      List.mem_flatMap.mpr ⟨key.1, FiniteKey.mem_keys base left key.1,
        List.mem_map.mpr ⟨key.2, FiniteKey.mem_keys base right key.2, rfl⟩⟩
  | _, .sum left _, .inl key =>
      List.mem_append_left _ (List.mem_map.mpr ⟨key, FiniteKey.mem_keys base left key, rfl⟩)
  | _, .sum _ right, .inr key =>
      List.mem_append_right _ (List.mem_map.mpr ⟨key, FiniteKey.mem_keys base right key, rfl⟩)

/-- The key list names each inhabitant once, so a product over it counts no
key twice. -/
@[trust_claim] theorem FiniteKey.keys_nodup (base : Syntax.Core.Base) :
    {ty : Syntax.Type.Ty} → (finite : FiniteKey ty) → (finite.keys base).Nodup
  | _, .unit => List.pairwise_singleton _ _
  | _, .bool => List.Pairwise.cons (by simp) (List.pairwise_singleton _ _)
  | _, .index shape => Syntax.Shape.enumerate_nodup shape
  | _, .product left right => by
      refine List.pairwise_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩
      · exact List.pairwise_map.mpr ((FiniteKey.keys_nodup base right).imp fun different same =>
          different (congrArg Prod.snd same))
      · refine (FiniteKey.keys_nodup base left).imp fun different => ?_
        intro first firstMember second secondMember same
        obtain ⟨_, _, firstEqual⟩ := List.mem_map.mp firstMember
        obtain ⟨_, _, secondEqual⟩ := List.mem_map.mp secondMember
        rw [← firstEqual, ← secondEqual] at same
        exact different (congrArg Prod.fst same)
  | _, .sum left right => by
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr
          ((FiniteKey.keys_nodup base left).imp fun different same => different (Sum.inl.inj same))
      · exact List.pairwise_map.mpr
          ((FiniteKey.keys_nodup base right).imp fun different same => different (Sum.inr.inj same))
      · intro first firstMember second secondMember same
        obtain ⟨_, _, firstEqual⟩ := List.mem_map.mp firstMember
        obtain ⟨_, _, secondEqual⟩ := List.mem_map.mp secondMember
        rw [← firstEqual, ← secondEqual] at same
        cases same

/-- A table of countable entries is countable. -/
@[trust_claim] def FiniteKey.tableCountable :
    {ty : Syntax.Type.Ty} →
      (finite : FiniteKey ty) →
      {result : Syntax.Type.Ty} →
      Syntax.Core.Key result →
      Syntax.Core.Key (finite.table result)
  | _, .unit, _, entries => entries
  | _, .bool, _, entries => .product entries entries
  | _, .index shape, _, entries => .tensor shape entries
  | _, .product left right, _, entries =>
      FiniteKey.tableCountable left (FiniteKey.tableCountable right entries)
  | _, .sum left right, _, entries =>
      .product (FiniteKey.tableCountable left entries) (FiniteKey.tableCountable right entries)

/-! ### What sharing is, in either base

Both statements below hold at every `Base`, and both are `rfl`. That is the
point of desugaring rather than adding a rule: the sharing a memo table is
supposed to provide is a property of the phrase, not a claim a semantics has to
make, so neither base has to prove it and the two cannot disagree about it.
-/

/-- Reading one key twice returns one value twice. The two components of the
pair are the same evaluated phrase, so the reading lies on the diagonal at
every environment. -/
@[trust_claim] theorem FiniteKey.read_shared {ty result : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} (base : Syntax.Core.Base) (finite : FiniteKey ty)
    (table : Syntax.Core.Val context (finite.table result)) (key : Syntax.Core.Val context ty)
    (pure : Syntax.Core.Pure (Syntax.Core.Val.pair (finite.read table key) (finite.read table key)))
    (input : Syntax.Core.Env base context) :
    ((Syntax.Core.Val.pair (finite.read table key) (finite.read table key)).eval base pure
        input).1 =
      ((Syntax.Core.Val.pair (finite.read table key) (finite.read table key)).eval base pure
        input).2 := by
  simp only [phrase_eval]

/-- Reading both keys of a boolean table recovers the table. Distinct keys read
distinct entries and nothing else, so whatever law the draw gave the table is
exactly the joint law of the two readings. -/
@[trust_claim] theorem FiniteKey.read_bool_recovers {result : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} (base : Syntax.Core.Base)
    (table : Syntax.Core.Val context (.product result result))
    (pure : Syntax.Core.Pure (Syntax.Core.Val.pair
      (FiniteKey.read .bool table (Syntax.Core.Val.bool false))
      (FiniteKey.read .bool table (Syntax.Core.Val.bool true))))
    (tablePure : Syntax.Core.Pure table) (input : Syntax.Core.Env base context) :
    (Syntax.Core.Val.pair (FiniteKey.read .bool table (Syntax.Core.Val.bool false))
          (FiniteKey.read .bool table (Syntax.Core.Val.bool true))).eval
        base pure input = table.eval base tablePure input := by
  simp only [FiniteKey.read, phrase_eval] <;> rfl

end RePPL.Ch.Surface.Derived.Memo
