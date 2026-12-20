module

public import RePPL.Ch.Data.IndexedStore
public import RePPL.Ch.Meaning.Memo.Cache
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Meaning Meaning.Space.Types Meaning.Safe.Meaning
open FirstOrder.MemoCache FirstOrder.MemoCache.Keyed

namespace Association

variable {shape : Shape} {value : Ty}

abbrev Entries (shape : Shape) (value : Ty) := keyedCacheTy (.index shape) value

def read : Val [.index shape, Entries shape value] (.sum .unit value) :=
  ch% entries, key ⊢ match Keyed.lookupAt (.index shape) key entries with
  | inl item => some item
  | inr _ => none

theorem read_safe : Safe (read (shape := shape) (value := value)) Measure.Set.univ :=
  Safe.valueSumCases (Memo.Cache.Keyed.lookupAt_safe _ (Safe.var _) (Safe.var _))
    (Safe.inr (Safe.var _)) (Safe.inl Safe.unit)

attribute [local instance low] Classical.propDecidable

theorem read_apply (i : Shape.Index shape) (s : (space (Entries shape value)).Carrier) :
    meaning read read_safe (i, s, ()) =
      (Keyed.cacheRead (FirstOrder.List.decode (element := .product (.index shape) value) s) i).swap := by
  unfold read
  erw [Safe.Values.valueSumCases_apply _ _ _ _ (Memo.Cache.Keyed.lookupAt_safe _ (Safe.var _) (Safe.var _))
         (Safe.inr (Safe.var _)) (Safe.inl Safe.unit),
       Space.Operations.sumCases_apply,
       Memo.Cache.Keyed.lookupAt_apply _ _ _ _ (Safe.var _) (Safe.var _)]
  simp only [Safe.Values.var_apply, Space.Types.lookup, Space.first, Space.second, Hom.comp_apply]
  cases Keyed.cacheRead (FirstOrder.List.decode (element := .product (.index shape) value) s) i with
  | inl item =>
    change meaning (.inr (.var .head) : Val [value, .index shape, Entries shape value] (.sum .unit value))
      (Safe.inr (Safe.var _)) (item, i, s, ()) = .inr item
    erw [Safe.Rules.inr_apply _ _ (Safe.var _), Safe.Values.var_apply]
    rfl
  | inr absent =>
    cases absent
    change meaning (.inl .unit : Val [.unit, .index shape, Entries shape value] (.sum .unit value))
      (Safe.inl Safe.unit) ((), i, s, ()) = .inl ()
    erw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]

end Association

open Association

def association (shape : Shape) (value : Ty) : IndexedStore shape value where
  Store := Entries shape value
  empty := ch% []
  read := Association.read
  put := ch% entries, key, item ⊢ (key, item) :: entries
  emptySafe := Safe.listNil
  readSafe := read_safe
  putSafe := Safe.listCons (Safe.pair (Safe.var _) (Safe.var _)) (Safe.var _)
  readEmpty i := by
    erw [read_apply, Safe.Rules.listNil_apply, FirstOrder.List.decode_encode]
    rfl
  readPut s i v j := by
    erw [read_apply, read_apply, Safe.Rules.listCons_apply _ _ _ (Safe.pair (Safe.var _) (Safe.var _))
      (Safe.var _), FirstOrder.List.decode_encode, Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _)]
    simp only [Safe.Values.var_apply, Space.Types.lookup, Space.first, Space.second, Hom.comp_apply, Keyed.cacheRead, List.foldr_cons]
    by_cases same : j = i
    · erw [ite_eq_left same, Shape.indexEqual_iff.mpr same]
      rfl
    · erw [ite_eq_right same, Bool.eq_false_iff.mpr (mt Shape.indexEqual_iff.mp same)]
      rfl

end RePPL.Ch.Data.IndexedStore
