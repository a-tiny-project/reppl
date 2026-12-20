module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Translate.Typed
public import RePPL.Ch.Data.IndexedStore
public import RePPL.Ch.Syntax.Shape
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed.Cache

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type FirstOrder.MemoCache
open Space.Types (space)
open Data.IndexedStore (Cells)

attribute [local instance low] Classical.propDecidable

variable {shape : Shape} {result : Ty}

abbrev ListStore (shape : Shape) (result : Ty) : Ty := Translate.Store (.index shape) result

private def gather : Val [ListStore shape result, .index shape, Cells shape result] (ListStore shape result) :=
  ch% cells, index, stored ⊢
    match cells[index] with
    | inl _ => stored
    | inr value => (index, value) :: stored

private theorem gather_safe : Safe (gather (shape := shape) (result := result)) Measure.Set.univ :=
  Safe.valueSumCases (Safe.tensorIndex (Safe.var _) (Safe.var _)) (Safe.var _)
    (Safe.listCons (Safe.pair (Safe.var _) (Safe.var _)) (Safe.var _))

private noncomputable def gatherAt : List (Shape.Index shape) →
    Hom (space (Cells shape result)) (space (ListStore shape result))
  | [] => Hom.constant _ _ (FirstOrder.List.encode [])
  | i :: rest => Hom.comp (Safe.Meaning.meaning gather gather_safe)
      (Space.pair (gatherAt rest) (Space.pair (Hom.constant _ _ i)
        (Space.pair (Hom.identity _) (Space.terminate _))))

private theorem entries_cons (i : Shape.Index shape) (rest : List (Shape.Index shape))
    (s : (space (Cells shape result)).Carrier) :
    Sound.entries (gatherAt (i :: rest) s) = Sum.elim (fun _ => Sound.entries (gatherAt rest s))
      (fun v => (i, v) :: Sound.entries (gatherAt rest s)) (s i) := by
  change Sound.entries (Safe.Meaning.meaning gather gather_safe (gatherAt rest s, i, s, ())) = _
  unfold gather
  erw [Safe.Values.valueSumCases_apply _ _ _ gather_safe (Safe.tensorIndex (Safe.var _) (Safe.var _))
    (Safe.var _) (Safe.listCons (Safe.pair (Safe.var _) (Safe.var _)) (Safe.var _)),
    Space.Operations.sumCases_apply, Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _)]
  simp only [Safe.Values.var_apply, Space.Types.lookup, Space.first, Space.second, Hom.comp_apply]
  cases held : s i with
  | inl _ => rfl
  | inr value =>
      simp only [Sum.elim_inr, Safe.Rules.listCons_apply _ _ _ (Safe.pair (Safe.var _) (Safe.var _))
        (Safe.var _), Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
        Sound.entries, FirstOrder.List.decode_encode]
      rfl

private theorem read_gatherAt (s : (space (Cells shape result)).Carrier) (i : Shape.Index shape)
    (lanes : List (Shape.Index shape)) :
    Keyed.cacheRead (Sound.entries (gatherAt lanes s)) i =
      if i ∈ lanes then (s i).swap else .inr () := by
  induction lanes with
  | nil =>
      change Keyed.cacheRead (Sound.entries (FirstOrder.List.encode [] :
        (space (ListStore shape result)).Carrier)) i = _
      simp [Sound.entries, FirstOrder.List.decode_encode, Keyed.cacheRead]
  | cons j js ih =>
      rw [entries_cons]
      by_cases same : i = j
      · subst j
        cases h : s i with
        | inl absent => cases absent; simpa [h, Keyed.cacheRead, Sum.swap] using ih
        | inr value => simp [Keyed.cacheRead, Sum.swap]
      · cases s j <;> simpa [Keyed.cacheRead, same] using ih

noncomputable def toCache : Hom (space (Cells shape result)) (space (ListStore shape result)) :=
  gatherAt (Shape.enumerate shape)

@[trust_claim] theorem read_toCache (s : (space (Cells shape result)).Carrier) (i : Shape.Index shape) :
    Keyed.cacheRead (Sound.entries (toCache s)) i = (s i).swap :=
  (read_gatherAt s i (Shape.enumerate shape)).trans (ite_eq_left (Shape.mem_enumerate shape i))

@[expose] noncomputable def emptyVal : (space (Cells shape result)).Carrier := Hom.constant _ _ (.inl ())

@[trust_claim] theorem toCache_empty :
    toCache (emptyVal (shape := shape) (result := result)) = FirstOrder.List.encode [] := by
  have none (lanes : List (Shape.Index shape)) :
      Sound.entries (gatherAt lanes (emptyVal (result := result))) = [] := by
    induction lanes with
    | nil => exact FirstOrder.List.decode_encode []
    | cons i is ih =>
        rw [entries_cons]
        exact ih
  exact (FirstOrder.List.encode_decode _).symm.trans (congrArg FirstOrder.List.encode
    (none (Shape.enumerate shape)))

open Fold.TabulateM (written written_apply)

@[trust_claim] theorem read_written (s : (space (Cells shape result)).Carrier) (i : Shape.Index shape)
    (miss : s i = .inl ()) (value : (space result).Carrier) (j : Shape.Index shape) :
    Keyed.cacheRead (Sound.entries (toCache (written s i (.inr value)))) j =
      Keyed.cacheRead (Sound.entries (toCache s) ++ ([(i, value)] : KeyedCache (.index shape) result)) j := by
  have fresh : Keyed.cacheRead (Sound.entries (toCache s)) i = .inr () := by
    rw [read_toCache, miss]
    rfl
  erw [read_toCache, written_apply, ← Keyed.cacheRead_cons_of_miss fresh]
  cases same : Shape.indexEqual shape j i with
  | false =>
      have ne : j ≠ i := fun eq => Bool.false_ne_true (same.symm.trans (Shape.indexEqual_iff.mpr eq))
      change (s j).swap = _
      simpa [Keyed.cacheRead, ne] using (read_toCache s j).symm
  | true =>
      rw [Shape.indexEqual_iff.mp same]
      change Sum.inl value = _
      simp [Keyed.cacheRead]

theorem extends_on_miss (s : (space (Cells shape result)).Carrier) (i : Shape.Index shape)
    (miss : s i = .inl ()) (value : (space result).Carrier) :
    Sound.storeWorld.le (toCache s) (toCache (written s i (.inr value))) := by
  intro j held found
  rw [read_written s i miss]
  exact Keyed.cacheExtends_append _ _ _ j held found

end RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed.Cache
