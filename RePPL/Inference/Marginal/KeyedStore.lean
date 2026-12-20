module
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.List

public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Safe.Rules

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.KeyedStore

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.FirstOrder.MemoCache (keyedCacheTy KeyedCache)
open RePPL.Ch.Meaning.Memo.Cache.Keyed (overlay overlay_apply overlayHom overlayCode_safe)

variable {key cell : Ty}

open FirstOrder.MemoCache.Keyed in
theorem cacheRead_filter {κ : Type _} {α : Type _} [DecidableEq κ] (keep : κ → Bool)
    (cache : List (κ × α)) (k : κ) (kept : keep k = true) :
    cacheRead (cache.filter fun entry => keep entry.1) k = cacheRead cache k := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨i, value⟩ := entry
      by_cases h : k = i
      · subst i
        simp [cacheRead, kept]
      · unfold cacheRead at *
        cases found : keep i <;> simp [found, h, ih]

private theorem cond_of_iff {condition : Prop} [Decidable condition] {value : Bool}
    (same : value = true ↔ condition) {α : Type} (yes no : α) :
    cond value yes no = if condition then yes else no := by
  by_cases holds : condition
  · rw [ite_eq_left holds, same.mpr holds]
    rfl
  · rw [ite_eq_right holds]
    cases found : value
    · rfl
    · exact (holds (same.mp found)).elim

theorem drop_fold [DecidableEq (space key).Carrier] (at_ : (space key).Carrier) :
    ∀ entries : List (space (.product key cell)).Carrier,
      entries.foldr
          (fun (entry : (space (.product key cell)).Carrier)
              (held : (space (keyedCacheTy key cell)).Carrier) =>
            if at_ = entry.1 then held
            else FirstOrder.List.encode (element := .product key cell)
              (entry :: FirstOrder.List.decode held))
          (FirstOrder.List.encode (element := .product key cell) []) =
        FirstOrder.List.encode (element := .product key cell)
          (entries.filter fun entry => entry.1 ≠ at_)
  | [] => rfl
  | entry :: rest => by
      show (if at_ = entry.1 then _
        else FirstOrder.List.encode (element := .product key cell)
          (entry :: FirstOrder.List.decode _)) = _
      rw [drop_fold at_ rest, FirstOrder.List.decode_encode, List.filter_cons]
      by_cases here : at_ = entry.1
      · rw [ite_eq_left here,
          ite_eq_right fun kept : decide (entry.1 ≠ at_) = true => (of_decide_eq_true kept) here.symm]
      · rw [ite_eq_right here,
          ite_eq_left (decide_eq_true (show entry.1 ≠ at_ from fun back => here back.symm))]

section Code

variable (keyType : Key key)
  {context : Ctx}

@[reducible] def dropStep (at_ : Val context key) :
    Val (keyedCacheTy key cell :: .product key cell :: context) (keyedCacheTy key cell) :=
  ch% entry, rest ⊢
    if Ch.Syntax.KeyCompare.keyEq keyType at_ entry.1 then rest else entry :: rest

@[reducible] def dropAt (at_ : Val context key) (store : Val context (keyedCacheTy key cell)) :
    Val context (keyedCacheTy key cell) :=
  ch% foldr (fun entry rest => dropStep keyType at_) [] store

@[reducible] def writeOver (at_ : Val context key) (c : Val context cell)
    (store : Val context (keyedCacheTy key cell)) : Val context (keyedCacheTy key cell) :=
  ch% (at_, c) :: dropAt keyType at_ store

theorem dropStep_safe {at_ : Val context key} (atSafe : Safe at_ Measure.Set.univ) :
    Safe (dropStep (cell := cell) keyType at_) Measure.Set.univ :=
  Safe.ite
    (Memo.Keys.keyEq_safe keyType (Safe.rename at_ _ atSafe)
      (Safe.projectFirst (Safe.var _)))
    (Safe.var _) (Safe.listCons (Safe.var _) (Safe.var _))

theorem dropAt_safe {at_ : Val context key} {store : Val context (keyedCacheTy key cell)}
    (atSafe : Safe at_ Measure.Set.univ) (storeSafe : Safe store Measure.Set.univ) :
    Safe (dropAt keyType at_ store) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (dropStep_safe keyType atSafe))) Safe.listNil storeSafe

theorem writeOver_safe {at_ : Val context key} {c : Val context cell}
    {store : Val context (keyedCacheTy key cell)} (atSafe : Safe at_ Measure.Set.univ)
    (cSafe : Safe c Measure.Set.univ) (storeSafe : Safe store Measure.Set.univ) :
    Safe (writeOver keyType at_ c store) Measure.Set.univ :=
  Safe.listCons (Safe.pair atSafe cSafe) (dropAt_safe keyType atSafe storeSafe)

variable [DecidableEq (space key).Carrier]

theorem dropStep_apply {at_ : Val context key} (atSafe : Safe at_ Measure.Set.univ)
    (input : (environment context).Carrier) (entry : (space (.product key cell)).Carrier)
    (held : (space (keyedCacheTy key cell)).Carrier) :
    Safe.Meaning.meaning (dropStep keyType at_) (dropStep_safe keyType atSafe)
        ((held, (entry, input)) :
          (environment (keyedCacheTy key cell :: .product key cell :: context)).Carrier) =
      if Safe.Meaning.meaning at_ atSafe input = entry.1 then held
      else FirstOrder.List.encode (element := .product key cell)
        (entry :: FirstOrder.List.decode held) := by
  let shift : Renaming context (keyedCacheTy key cell :: .product key cell :: context) :=
    Renaming.skip _ (Renaming.weaken _)
  have weakened := Safe.rename at_ shift atSafe
  have entryKey : Safe (.projectFirst (.var (.tail .head)) :
      Val (keyedCacheTy key cell :: .product key cell :: context) key) Measure.Set.univ :=
    Safe.projectFirst (Safe.var _)
  refine (Safe.Values.ite_apply _ _ _ (dropStep_safe keyType atSafe)
    (Memo.Keys.keyEq_safe keyType weakened entryKey) (Safe.var _)
    (Safe.listCons (Safe.var _) (Safe.var _)) _).trans ?_
  rw [Safe.Rules.listCons_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
    Safe.Values.var_apply]
  have searched : Safe.Meaning.meaning
        (at_.rename shift) weakened
        ((held, (entry, input)) :
          (environment (keyedCacheTy key cell :: .product key cell :: context)).Carrier) =
      Safe.Meaning.meaning at_ atSafe input :=
    Safe.Meaning.rename_at at_ atSafe shift weakened _ input (fun _ => rfl)
  have same := Memo.Keys.meaning_keyEq keyType weakened entryKey
    ((held, (entry, input)) :
      (environment (keyedCacheTy key cell :: .product key cell :: context)).Carrier)
  rw [searched, Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply] at same
  exact cond_of_iff same _ _

theorem dropAt_apply {at_ : Val context key} {store : Val context (keyedCacheTy key cell)}
    (atSafe : Safe at_ Measure.Set.univ) (storeSafe : Safe store Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (dropAt keyType at_ store)
        (dropAt_safe keyType atSafe storeSafe) input =
      FirstOrder.List.encode (element := .product key cell)
        ((FirstOrder.List.decode (Safe.Meaning.meaning store storeSafe input)).filter
          fun entry => entry.1 ≠ Safe.Meaning.meaning at_ atSafe input) := by
  have branch := dropStep_safe (cell := cell) keyType atSafe
  have step :
      (fun (entry : (space (.product key cell)).Carrier)
          (held : (space (keyedCacheTy key cell)).Carrier) =>
        Safe.Meaning.meaning (Phrase.lam (Phrase.lam (dropStep (cell := cell) keyType at_)))
          (Safe.lam (Safe.lam branch)) input entry held) =
        fun entry held =>
          if Safe.Meaning.meaning at_ atSafe input = entry.1 then held
          else FirstOrder.List.encode (element := .product key cell)
            (entry :: FirstOrder.List.decode held) := by
    funext entry held
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam branch)) (Safe.lam branch) input entry,
      Safe.Values.lam_apply _ (Safe.lam branch) branch (entry, input) held]
    exact dropStep_apply keyType atSafe input entry held
  refine (Safe.Values.listFold_apply _ _ store (dropAt_safe keyType atSafe storeSafe)
    (Safe.lam (Safe.lam branch)) Safe.listNil storeSafe input).trans ?_
  rw [Safe.Rules.listNil_apply]
  exact (congrArg
    (fun fold => (FirstOrder.List.decode (Safe.Meaning.meaning store storeSafe input)).foldr fold
      (FirstOrder.List.encode (element := .product key cell) [])) step).trans
    (drop_fold (Safe.Meaning.meaning at_ atSafe input) _)

theorem writeOver_apply {at_ : Val context key} {c : Val context cell}
    {store : Val context (keyedCacheTy key cell)} (atSafe : Safe at_ Measure.Set.univ)
    (cSafe : Safe c Measure.Set.univ) (storeSafe : Safe store Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (writeOver keyType at_ c store)
        (writeOver_safe keyType atSafe cSafe storeSafe) input =
      FirstOrder.List.encode (element := .product key cell)
        ((Safe.Meaning.meaning at_ atSafe input, Safe.Meaning.meaning c cSafe input) ::
          (FirstOrder.List.decode (Safe.Meaning.meaning store storeSafe input)).filter
            fun entry => entry.1 ≠ Safe.Meaning.meaning at_ atSafe input) :=
  (Safe.Rules.listCons_apply _ _ _ (Safe.pair atSafe cSafe)
    (dropAt_safe keyType atSafe storeSafe) input).trans
    (congrArg (FirstOrder.List.encode (element := .product key cell))
      (congr (congrArg List.cons (Safe.Rules.pair_apply _ _ _ atSafe cSafe input))
        ((congrArg (FirstOrder.List.decode (element := .product key cell))
          (dropAt_apply keyType atSafe storeSafe input)).trans
          (FirstOrder.List.decode_encode (element := .product key cell) _))))

end Code

variable (keyType : Key key)

@[reducible] def writeCode : Val [cell, key, keyedCacheTy key cell] (keyedCacheTy key cell) :=
  ch% store, address, value ⊢ writeOver keyType address value store

theorem writeCode_safe : Safe (writeCode (cell := cell) keyType) Measure.Set.univ :=
  writeOver_safe keyType (Safe.var _) (Safe.var _) (Safe.var _)

variable [DecidableEq (space key).Carrier]

theorem write_apply (at_ : (space key).Carrier) (c : (space cell).Carrier)
    (store : (space (keyedCacheTy key cell)).Carrier) :
    Safe.Meaning.meaning (writeCode keyType) (writeCode_safe keyType)
        ((c, (at_, (store, ()))) : (environment [cell, key, keyedCacheTy key cell]).Carrier) =
      FirstOrder.List.encode (element := .product key cell)
        ((at_, c) :: (FirstOrder.List.decode store).filter fun entry => entry.1 ≠ at_) := by
  refine (writeOver_apply keyType (context := [cell, key, keyedCacheTy key cell])
    (at_ := .var (.tail .head)) (c := .var .head) (store := .var (.tail (.tail .head)))
    (Safe.var _) (Safe.var _) (Safe.var _)
    ((c, (at_, (store, ()))) : (environment [cell, key, keyedCacheTy key cell]).Carrier)).trans ?_
  rw [Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

theorem read_written (cache : KeyedCache key cell) (table : (space (.arrow key cell)).Carrier)
    (at_ : (space key).Carrier) (c : (space cell).Carrier) :
    overlay keyType ((at_, c) :: cache) table at_ = c := by
  rw [overlay_apply]
  simp [FirstOrder.MemoCache.Keyed.cacheRead]

theorem read_other (cache : KeyedCache key cell) (table : (space (.arrow key cell)).Carrier)
    (at_ k : (space key).Carrier) (c : (space cell).Carrier) (different : k ≠ at_) :
    overlay keyType ((at_, c) :: cache) table k =
      overlay keyType cache table k := by
  rw [overlay_apply, overlay_apply]
  simp [FirstOrder.MemoCache.Keyed.cacheRead, different]

theorem read_dropped (cache : KeyedCache key cell) (table : (space (.arrow key cell)).Carrier)
    (at_ k : (space key).Carrier) (different : k ≠ at_) :
    overlay keyType (cache.filter fun entry => entry.1 ≠ at_) table k =
      overlay keyType cache table k := by
  rw [overlay_apply, overlay_apply]
  refine congrArg (Sum.elim id fun _ => table k) ?_
  exact cacheRead_filter (fun i => i ≠ at_) cache k (decide_eq_true different)

theorem read_empty (table : (space (.arrow key cell)).Carrier) (k : (space key).Carrier) :
    overlay keyType [] table k = table k := by
  rw [overlay_apply]
  rfl

end RePPL.Inference.Marginal.KeyedStore
