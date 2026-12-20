module

public import RePPL.Ch.Data.IndexSplit
public import RePPL.Ch.Data.IndexedStore
public import RePPL.Ch.Meaning.Safe.ClosedCall
public import RePPL.Ch.Meaning.Safe.ValueCalls
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

open Probability Syntax.Core Syntax.Type Meaning Meaning.Space.Types Meaning.Safe.Meaning
open Meaning.Safe.ClosedCall Meaning.Safe.Values Meaning.Safe.Rules

variable {keys rows columns : Shape} {value : Ty}
  (split : IndexSplit keys rows columns) (inner : IndexedStore columns value)

namespace Blocks

def read : Val [.index keys, .tensor rows inner.Store] (.sum .unit value) :=
  ch% table, key ⊢ inner.read table[split.row key] (split.column key)

theorem read_safe : Safe (read split inner) Measure.Set.univ :=
  two_safe inner.readSafe (one_safe split.columnSafe (Safe.var _))
    (Safe.tensorIndex (Safe.var _) (one_safe split.rowSafe (Safe.var _)))

theorem read_apply (i : Shape.Index keys) (s : (space (.tensor rows inner.Store)).Carrier) :
    meaning (read split inner) (read_safe split inner) (i, s, ()) =
      meaning inner.read inner.readSafe
        (meaning split.column split.columnSafe (i, ()), s (meaning split.row split.rowSafe (i, ())), ()) := by
  unfold read
  erw [two_apply inner.readSafe (one_safe split.columnSafe (Safe.var _))
         (Safe.tensorIndex (Safe.var _) (one_safe split.rowSafe (Safe.var _))),
    one_apply split.columnSafe (Safe.var _),
    tensorIndex_apply _ _ _ (Safe.var _) (one_safe split.rowSafe (Safe.var _)),
    one_apply split.rowSafe (Safe.var _)]
  simp only [var_apply, lookup]
  rfl

def changed : Val [value, .index keys, .tensor rows inner.Store] inner.Store :=
  ch% table, key, item ⊢ inner.put table[split.row key] (split.column key) item

theorem changed_safe : Safe (changed split inner) Measure.Set.univ :=
  three_safe inner.putSafe (Safe.var _) (one_safe split.columnSafe (Safe.var _))
    (Safe.tensorIndex (Safe.var _) (one_safe split.rowSafe (Safe.var _)))

def replace : Val [inner.Store, value, .index keys, .tensor rows inner.Store] (.tensor rows inner.Store) :=
  let setRow := Surface.Derived.TabulateM.write (context := []) (shape := rows) (ty := inner.Store)
  ch% table, key, item, block ⊢ setRow table (split.row key) block

theorem replace_safe : Safe (replace split inner) Measure.Set.univ :=
  three_safe Fold.TabulateM.write_safe (Safe.var _) (one_safe split.rowSafe (Safe.var _)) (Safe.var _)

def write : Val [value, .index keys, .tensor rows inner.Store] (.tensor rows inner.Store) :=
  ch%
    let block := changed split inner
    replace split inner

theorem write_safe : Safe (write split inner) Measure.Set.univ :=
  Safe.app (Safe.lam (replace_safe split inner)) (changed_safe split inner)

theorem write_apply (i : Shape.Index keys) (s : (space (.tensor rows inner.Store)).Carrier)
    (v : (space value).Carrier) :
    meaning (write split inner) (write_safe split inner) (v, i, s, ()) =
      Fold.TabulateM.written s (meaning split.row split.rowSafe (i, ()))
        (meaning inner.put inner.putSafe
          (v, meaning split.column split.columnSafe (i, ()), s (meaning split.row split.rowSafe (i, ())), ())) := by
  unfold write
  erw [bindVal _ (replace_safe split inner) (changed_safe split inner)]
  unfold replace changed
  erw [three_apply Fold.TabulateM.write_safe (Safe.var _) (one_safe split.rowSafe (Safe.var _)) (Safe.var _),
    three_apply inner.putSafe (Safe.var _) (one_safe split.columnSafe (Safe.var _))
      (Safe.tensorIndex (Safe.var _) (one_safe split.rowSafe (Safe.var _))),
    tensorIndex_apply _ _ _ (Safe.var _) (one_safe split.rowSafe (Safe.var _)),
    one_apply split.columnSafe (Safe.var _), one_apply split.rowSafe (Safe.var _),
    one_apply split.rowSafe (Safe.var _)]
  simp only [var_apply, lookup]
  rfl

end Blocks

@[trust_claim] def blocks : IndexedStore keys value where
  Store := .tensor rows inner.Store
  empty := ch% ⟨_ ↦ inner.initial⟩
  read := Blocks.read split inner
  put := Blocks.write split inner
  emptySafe := Safe.tabulate inner.initial_safe
  readSafe := Blocks.read_safe split inner
  putSafe := Blocks.write_safe split inner
  readEmpty i := by
    erw [Blocks.read_apply, tabulate_apply _ _ inner.initial_safe, inner.initial_apply, inner.readEmpty]
  readPut s i v j := by
    erw [Blocks.read_apply, Blocks.read_apply, Blocks.write_apply, Fold.TabulateM.written_apply]
    by_cases same : j = i
    · subst j
      erw [Shape.indexEqual_iff.mpr rfl, Shape.indexEqual_iff.mpr rfl]
      exact (inner.readPut _ _ _ _).trans (by erw [Shape.indexEqual_iff.mpr rfl])
    · erw [Bool.eq_false_iff.mpr (mt Shape.indexEqual_iff.mp same)]
      by_cases row : meaning split.row split.rowSafe (j, ()) = meaning split.row split.rowSafe (i, ())
      · have different := mt (split.injective j i row) same
        erw [Shape.indexEqual_iff.mpr row, row]
        exact (inner.readPut _ _ _ _).trans
          (by erw [Bool.eq_false_iff.mpr (mt Shape.indexEqual_iff.mp different)])
      · erw [Bool.eq_false_iff.mpr (mt Shape.indexEqual_iff.mp row)]
        rfl

end RePPL.Ch.Data.IndexedStore
