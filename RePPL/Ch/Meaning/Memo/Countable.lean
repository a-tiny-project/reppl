module

import Probability.Measure.Additive.Atom
public import Probability.Measure.Memo.Sparse
public import Probability.Measure.Memo.Pi
public import RePPL.Ch.Meaning.Memo.Carrier
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Countable
open Probability.Measure Probability.Real Probability.Measure.Real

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
  | key :: rest =>
      match entries key with
      | false => .ask key (checkQuery entries rest) (.ret false)
      | true => .ask key (.ret false) (checkQuery entries rest)

@[trust_claim] theorem eval_check {κ : Type} (entries : κ → Bool) (table : κ → Bool) :
    (keys : List κ) →
      ((checkQuery entries keys).eval table = true ↔ ∀ key ∈ keys, table key = entries key)
  | [] => ⟨fun _ _ member => (nomatch member), fun _ => rfl⟩
  | key :: rest => by
      have tail := eval_check entries table rest
      simp only [List.mem_cons, forall_eq_or_imp]
      cases found : entries key <;>
        cases reading : table key <;>
        simp [checkQuery, Memo.Query.eval, found, reading, tail]

/-- The sparse run of the check, from a cache that holds none of its keys, is
the product of the body's weights on the checked entries. -/
@[trust_claim] theorem run_check {κ : Type} (bias : κ → UnitInterval) (entries : κ → Bool) :
    (keys : List κ) →
      keys.Nodup →
      (cache : List (κ × Bool)) →
      (∀ key ∈ keys, Memo.Sparse.lookup cache key = none) →
      Memo.Sparse.run bias cache (checkQuery entries keys) (Set.singleton true) =
        Carrier.massProduct keys fun key =>
          ENNReal.ofReal (Memo.Cell.weight (bias key) (entries key))
  | [], _, _, _ => by
      simp only [checkQuery, Memo.Sparse.run, Set.singleton]
      rfl
  | key :: rest, distinct, cache, fresh => by
      have restFresh (value : Bool) : ∀ other ∈ rest,
          Memo.Sparse.lookup ((key, value) :: cache) other = none := by
        intro other member
        have different : other ≠ key := fun same => (List.nodup_cons.mp distinct).1 (same ▸ member)
        simp only [Memo.Sparse.lookup, different, ↓reduceIte]
        exact fresh other (List.Mem.tail _ member)
      have restRun (value : Bool) := run_check bias entries rest (List.nodup_cons.mp distinct).2
        ((key, value) :: cache) (restFresh value)
      change _ = ENNReal.mul _ (Carrier.massProduct rest _)
      cases found : entries key with
      | false =>
          simp only [checkQuery, found, Memo.Sparse.run, fresh key (List.Mem.head _), restRun,
            Set.singleton, Bool.false_eq_true, ↓reduceIte, ENNReal.mul_zero, ENNReal.add_zero]
      | true =>
          simp only [checkQuery, found, Memo.Sparse.run, fresh key (List.Mem.head _), restRun,
            Set.singleton, Bool.false_eq_true, ↓reduceIte, ENNReal.mul_zero, ENNReal.zero_add]

universe u

/-- Two measures on a space with measurable singletons and an injective code
into the naturals agree once they agree on every singleton. Each measurable set
is the disjoint union of the points carrying each code. -/
@[trust_claim] theorem measure_ext_of_singletons {α : Type u} {space : Space α} (code : α → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ point, space.Measurable (Set.singleton point)) {left right : Measure space}
    (equal : ∀ point, left (Set.singleton point) = right (Set.singleton point)) : left = right :=
  Measure.ext_of_atoms code injective singletons equal

/-! ### Reading a finite-key table as a memo carrier

The table form reads a drawn finite-key table as a function on its key without
forming the arrow, which is how the continuous base consumes a memo table.
Fresh allocations draw independent tables.
-/

/-- Reading a table at every key is measurable into the carrier's function
space. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Memo.FiniteKey.lookup_memo
    {ty : Syntax.Type.Ty} (finite : Surface.Derived.Memo.FiniteKey ty) :
    MeasurableMap (finite.table_firstOrder Syntax.FirstOrder.bool).space
      (Syntax.FirstOrder.memo finite.key Syntax.FirstOrder.bool).space finite.lookup :=
  Space.pi_measurable fun key => finite.lookup_measurable .bool key

/-- Fresh allocations have separate table coordinates, even when their keys agree. -/
@[trust_claim] theorem independent_instances (left right : Memo.Bias) (first second : Memo.Cache) :
    Measure.prod (Memo.law left) (Memo.law right)
        (Measure.SFinite.ofFinite (Memo.law_probability right).to_finite)
        (Set.product (Memo.Cylinder first) (Memo.Cylinder second)) =
      ENNReal.mul (Memo.cacheWeight left first) (Memo.cacheWeight right second) := by
  rw [Measure.prod_apply_product _ _ _ (Memo.cylinder_measurable first)
      (Memo.cylinder_measurable second),
    Memo.law_cylinder, Memo.law_cylinder]

end RePPL.Ch.Meaning.Memo.Countable
