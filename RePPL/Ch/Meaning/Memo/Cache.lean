module

public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Memo.Keys
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

/-!
# The keyed cache on global meanings

The cache code reads as `MemoChain/Cache` reads it, with each value's global
meaning in place of its interpretation: a lookup is `cacheRead`
(`lookupAt_apply`), and a table read through a cache is `overlay`
(`overlayAt_eq`). A chain of s-finite steps followed by a tail is the
initial law bound against the chain's ordered kernel, then the tail
(`chain_embed`). Every part is safe everywhere and is its own argument.

`lintegral_memoRead` and `lazyRead` read no interpretation and are shared.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Cache

open Probability Probability.QuasiBorel

/-- Natural keys compare decidably: their carrier is `Nat`. -/
instance natDecidableEq : DecidableEq (Space.Types.space .nat).Carrier := by
  change DecidableEq Nat
  infer_instance

/-! ### Cache code -/

section Code

variable {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}

@[trust_claim, safe_rule] theorem appendAt_safe {element : Syntax.Type.Ty}
    {values : Syntax.Core.Val context (.list element)} {entry : Syntax.Core.Val context element}
    (valuesSafe : Safe values Measure.Set.univ) (entrySafe : Safe entry Measure.Set.univ) :
    Safe (FirstOrder.MemoCache.appendAt values entry) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (Safe.listCons (Safe.var _) (Safe.var _))))
    (Safe.listCons entrySafe Safe.listNil) valuesSafe

namespace Keyed

variable {keyTy : Syntax.Type.Ty}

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

private theorem lookupStep_safe (keyType : Syntax.Core.Key keyTy)
    {key : Syntax.Core.Val context keyTy}
    (keySafe : Safe key Measure.Set.univ) :
    Safe
      (Syntax.Core.Phrase.ite
        (Syntax.KeyCompare.keyEq keyType ((key.weaken (.product keyTy result)).weaken (.sum result .unit))
          (.projectFirst (.var (.tail .head))))
        (.inl (.projectSecond (.var (.tail .head)))) (.var .head))
      Measure.Set.univ :=
  Safe.ite
    (Keys.keyEq_safe keyType (Safe.rename _ _ (Safe.rename key _ keySafe))
      (Safe.projectFirst (Safe.var _)))
    (Safe.inl (Safe.projectSecond (Safe.var _))) (Safe.var _)

@[trust_claim, safe_rule] theorem lookupAt_safe (keyType : Syntax.Core.Key keyTy)
    {key : Syntax.Core.Val context keyTy}
    {cache : Syntax.Core.Val context (FirstOrder.MemoCache.keyedCacheTy keyTy result)}
    (keySafe : Safe key Measure.Set.univ) (cacheSafe : Safe cache Measure.Set.univ) :
    Safe (FirstOrder.MemoCache.Keyed.lookupAt keyType key cache) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (lookupStep_safe keyType keySafe))) (Safe.inr Safe.unit) cacheSafe

@[trust_claim, safe_rule] theorem overlayAt_safe (keyType : Syntax.Core.Key keyTy)
    {cache : Syntax.Core.Val context (FirstOrder.MemoCache.keyedCacheTy keyTy result)}
    {table : Syntax.Core.Val context (.arrow keyTy result)} (cacheSafe : Safe cache Measure.Set.univ)
    (tableSafe : Safe table Measure.Set.univ) :
    Safe (FirstOrder.MemoCache.Keyed.overlayAt keyType cache table) Measure.Set.univ :=
  Safe.lam (Safe.valueSumCases (lookupAt_safe keyType (Safe.var _) (Safe.rename cache _ cacheSafe))
    (Safe.var _) (Safe.app (Safe.rename _ _ (Safe.rename table _ tableSafe)) (Safe.var _)))


@[trust_claim] theorem lookupAt_apply [DecidableEq (Space.Types.space keyTy).Carrier] (keyType : Syntax.Core.Key keyTy)
    (key : Syntax.Core.Val context keyTy)
    (cache : Syntax.Core.Val context (FirstOrder.MemoCache.keyedCacheTy keyTy result))
    (safe : Safe (FirstOrder.MemoCache.Keyed.lookupAt keyType key cache) Measure.Set.univ)
    (keySafe : Safe key Measure.Set.univ) (cacheSafe : Safe cache Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (FirstOrder.MemoCache.Keyed.lookupAt keyType key cache) safe input =
      FirstOrder.MemoCache.Keyed.cacheRead
        (FirstOrder.List.decode (element := .product keyTy result)
          (Safe.Meaning.meaning cache cacheSafe input))
        (Safe.Meaning.meaning key keySafe input) := by
  have branch := lookupStep_safe keyType (result := result) keySafe
  have weakened : Safe ((key.weaken (.product keyTy result)).weaken (.sum result .unit))
      Measure.Set.univ := Safe.rename _ _ (Safe.rename key _ keySafe)
  refine (Safe.Values.listFold_apply _ _ cache safe (Safe.lam (Safe.lam branch))
      (Safe.inr Safe.unit) cacheSafe input).trans
    ?_
  rw [Safe.Rules.inr_apply _ _ Safe.unit, Safe.Rules.unit_apply]
  unfold FirstOrder.MemoCache.Keyed.cacheRead
  congr 1
  funext entry rest
  rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam branch)) (Safe.lam branch) input entry,
    Safe.Values.lam_apply _ (Safe.lam branch) branch (entry, input) rest,
    Safe.Values.ite_apply _ _ _ branch
      (Keys.keyEq_safe keyType weakened (Safe.projectFirst (Safe.var _)))
      (Safe.inl (Safe.projectSecond (Safe.var _))) (Safe.var _),
    Safe.Rules.inl_apply _ _ (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  have keyEq : Safe.Meaning.meaning ((key.weaken (.product keyTy result)).weaken (.sum result .unit))
        weakened (rest, (entry, input)) = Safe.Meaning.meaning key keySafe input :=
    (Safe.Meaning.rename_at (key.weaken (.product keyTy result)) (Safe.rename key _ keySafe)
        (Syntax.Binding.Renaming.weaken _) weakened (rest, (entry, input)) (entry, input) fun _ =>
          rfl).trans
      (Safe.Meaning.rename_at key keySafe (Syntax.Binding.Renaming.weaken _) _ (entry, input) input
        fun _ => rfl)
  have same := Keys.meaning_keyEq keyType
    (right := (.projectFirst (.var (.tail .head)) : Syntax.Core.Val
      (.sum result .unit :: .product keyTy result :: context) keyTy))
    weakened (Safe.projectFirst (Safe.var _)) (rest, (entry, input))
  rw [keyEq, Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply] at same
  exact cond_of_iff same (Sum.inl entry.2) rest

@[trust_claim] theorem overlayAt_apply [DecidableEq (Space.Types.space keyTy).Carrier] (keyType : Syntax.Core.Key keyTy)
    (cache : Syntax.Core.Val context (FirstOrder.MemoCache.keyedCacheTy keyTy result))
    (table : Syntax.Core.Val context (.arrow keyTy result))
    (safe : Safe (FirstOrder.MemoCache.Keyed.overlayAt keyType cache table) Measure.Set.univ)
    (cacheSafe : Safe cache Measure.Set.univ) (tableSafe : Safe table Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (point : (Space.Types.space keyTy).Carrier) :
    Safe.Meaning.meaning (FirstOrder.MemoCache.Keyed.overlayAt keyType cache table) safe input point =
      Sum.elim id (fun _ => Safe.Meaning.meaning table tableSafe input point)
        (FirstOrder.MemoCache.Keyed.cacheRead
          (FirstOrder.List.decode (element := .product keyTy result)
            (Safe.Meaning.meaning cache cacheSafe input))
          point) := by
  have weakCache := Safe.rename cache (Syntax.Binding.Renaming.weaken keyTy) cacheSafe
  have lookupSafe := lookupAt_safe keyType (result := result) (key := .var .head) (Safe.var _) weakCache
  have weakTable : Safe ((table.weaken keyTy).weaken .unit) Measure.Set.univ :=
    Safe.rename _ _ (Safe.rename table _ tableSafe)
  have readSafe : Safe
      (Syntax.Core.Phrase.app ((table.weaken keyTy).weaken .unit) (.var (.tail .head)))
      Measure.Set.univ := Safe.app weakTable (Safe.var _)
  have headSafe : Safe (.var .head : Syntax.Core.Val (result :: keyTy :: context) result)
      Measure.Set.univ := Safe.var _
  have body := Safe.valueSumCases lookupSafe headSafe readSafe
  refine (Safe.Values.lam_apply _ safe body input point).trans ?_
  refine (Safe.Values.valueSumCases_apply _ _ _ body lookupSafe headSafe readSafe
      (point, input)).trans
    ?_
  rw [Space.Operations.sumCases_apply, lookupAt_apply keyType _ _ lookupSafe (Safe.var _) weakCache]
  have read : FirstOrder.MemoCache.Keyed.cacheRead
        (FirstOrder.List.decode (element := .product keyTy result)
          (Safe.Meaning.meaning _ weakCache (point, input)))
        (Safe.Meaning.meaning (.var .head : Syntax.Core.Val (keyTy :: context) keyTy) (Safe.var _)
          (point, input)) =
      FirstOrder.MemoCache.Keyed.cacheRead
        (FirstOrder.List.decode (element := .product keyTy result)
          (Safe.Meaning.meaning cache cacheSafe input))
        point := by
    rw [Safe.Values.var_apply]
    exact congrArg
      (fun cache =>
        FirstOrder.MemoCache.Keyed.cacheRead
          (FirstOrder.List.decode (element := .product keyTy result) cache) point)
      (Safe.Meaning.rename_at cache cacheSafe (Syntax.Binding.Renaming.weaken keyTy) weakCache
        (point, input) input fun _ => rfl)
  rw [read]
  cases FirstOrder.MemoCache.Keyed.cacheRead (FirstOrder.List.decode (element := .product keyTy result) (Safe.Meaning.meaning cache cacheSafe input)) point with
  | inl held => exact Safe.Values.var_apply _ _ _
  | inr empty =>
      refine (Safe.Values.app_apply _ _ readSafe weakTable (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      exact congrArg
        (fun function : (Space.Types.space (.arrow keyTy result)).Carrier => function point)
        ((Safe.Meaning.rename_at (table.weaken keyTy) (Safe.rename table _ tableSafe)
            (Syntax.Binding.Renaming.weaken .unit) weakTable ((), (point, input)) (point, input)
            fun _ => rfl).trans
          (Safe.Meaning.rename_at table tableSafe (Syntax.Binding.Renaming.weaken keyTy) _
            (point, input) input fun _ => rfl))

end Keyed

@[trust_claim, safe_rule] theorem lookupAt_safe {key : Syntax.Core.Val context .nat}
    {cache : Syntax.Core.Val context (FirstOrder.MemoCache.cacheTy result)}
    (keySafe : Safe key Measure.Set.univ) (cacheSafe : Safe cache Measure.Set.univ) :
    Safe (FirstOrder.MemoCache.lookupAt key cache) Measure.Set.univ :=
  Keyed.lookupAt_safe .nat keySafe cacheSafe

@[trust_claim, safe_rule] theorem overlayAt_safe
    {cache : Syntax.Core.Val context (FirstOrder.MemoCache.cacheTy result)}
    {table : Syntax.Core.Val context (.arrow .nat result)} (cacheSafe : Safe cache Measure.Set.univ)
    (tableSafe : Safe table Measure.Set.univ) :
    Safe (FirstOrder.MemoCache.overlayAt cache table) Measure.Set.univ :=
  Keyed.overlayAt_safe .nat cacheSafe tableSafe

@[trust_claim] theorem lookupAt_apply (key : Syntax.Core.Val context .nat)
    (cache : Syntax.Core.Val context (FirstOrder.MemoCache.cacheTy result))
    (safe : Safe (FirstOrder.MemoCache.lookupAt key cache) Measure.Set.univ)
    (keySafe : Safe key Measure.Set.univ) (cacheSafe : Safe cache Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (FirstOrder.MemoCache.lookupAt key cache) safe input =
      FirstOrder.MemoCache.cacheRead
        (FirstOrder.List.decode (element := .product .nat result)
          (Safe.Meaning.meaning cache cacheSafe input))
        (Safe.Meaning.meaning key keySafe input) :=
  Keyed.lookupAt_apply .nat key cache safe keySafe cacheSafe input

@[trust_claim] theorem overlayAt_apply
    (cache : Syntax.Core.Val context (FirstOrder.MemoCache.cacheTy result))
    (table : Syntax.Core.Val context (.arrow .nat result))
    (safe : Safe (FirstOrder.MemoCache.overlayAt cache table) Measure.Set.univ)
    (cacheSafe : Safe cache Measure.Set.univ) (tableSafe : Safe table Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (point : Nat) :
    Safe.Meaning.meaning (FirstOrder.MemoCache.overlayAt cache table) safe input point =
      Sum.elim id (fun _ => Safe.Meaning.meaning table tableSafe input point)
        (FirstOrder.MemoCache.cacheRead
          (FirstOrder.List.decode (element := .product .nat result)
            (Safe.Meaning.meaning cache cacheSafe input))
          point) :=
  Keyed.overlayAt_apply .nat cache table safe cacheSafe tableSafe input point

end Code

namespace Keyed

variable {keyTy : Syntax.Type.Ty}

@[trust_claim] theorem overlayCode_safe (keyType : Syntax.Core.Key keyTy)
    (result : Syntax.Type.Ty) :
    Safe (FirstOrder.MemoCache.Keyed.overlayCode keyType result) Measure.Set.univ :=
  overlayAt_safe keyType (Safe.var _) (Safe.var _)

noncomputable def overlay (keyType : Syntax.Core.Key keyTy)
    {result : Syntax.Type.Ty}
    (cache : FirstOrder.MemoCache.KeyedCache keyTy result)
    (table : (Space.Types.space (.arrow keyTy result)).Carrier) :
    (Space.Types.space (.arrow keyTy result)).Carrier :=
  Safe.Meaning.meaning (FirstOrder.MemoCache.Keyed.overlayCode keyType result)
    (overlayCode_safe keyType result)
    (table, (FirstOrder.List.encode (element := .product keyTy result) cache, ()))

noncomputable def overlayHom (keyType : Syntax.Core.Key keyTy)
    {result : Syntax.Type.Ty} {domain : Space SFinite.realSource}
    (cache : Hom domain (Space.Types.space (FirstOrder.MemoCache.keyedCacheTy keyTy result)))
    (table : Hom domain (Space.Types.space (.arrow keyTy result))) :
    Hom domain (Space.Types.space (.arrow keyTy result)) :=
  Hom.comp
    (Safe.Meaning.meaning (FirstOrder.MemoCache.Keyed.overlayCode keyType result)
      (overlayCode_safe keyType result))
    (Space.pair table (Space.pair cache (Hom.constant _ _ ())))

@[trust_claim] theorem overlay_apply [DecidableEq (Space.Types.space keyTy).Carrier]
    (keyType : Syntax.Core.Key keyTy)
    {result : Syntax.Type.Ty}
    (cache : FirstOrder.MemoCache.KeyedCache keyTy result)
    (table : (Space.Types.space (.arrow keyTy result)).Carrier)
    (point : (Space.Types.space keyTy).Carrier) :
    overlay keyType cache table point =
      Sum.elim id (fun _ => table point) (FirstOrder.MemoCache.Keyed.cacheRead cache point) :=
  (overlayAt_apply keyType
      (context := [.arrow keyTy result, FirstOrder.MemoCache.keyedCacheTy keyTy result])
      (.var (.tail .head)) (.var .head) _ (Safe.var _) (Safe.var _) _ point).trans
    (by
      simp only [Safe.Values.var_apply]
      exact congrArg (Sum.elim id fun _ => table point)
        (congrArg (FirstOrder.MemoCache.Keyed.cacheRead · point)
          (FirstOrder.List.decode_encode (element := .product keyTy result) cache)))


theorem overlayAt_eq [DecidableEq (Space.Types.space keyTy).Carrier]
    (keyType : Syntax.Core.Key keyTy) {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (cache : Syntax.Core.Val context (FirstOrder.MemoCache.keyedCacheTy keyTy result))
    (table : Syntax.Core.Val context (.arrow keyTy result))
    (safe : Safe (FirstOrder.MemoCache.Keyed.overlayAt keyType cache table) Measure.Set.univ)
    (cacheSafe : Safe cache Measure.Set.univ) (tableSafe : Safe table Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (FirstOrder.MemoCache.Keyed.overlayAt keyType cache table) safe input =
      overlay keyType
        (FirstOrder.List.decode (element := .product keyTy result)
          (Safe.Meaning.meaning cache cacheSafe input))
        (Safe.Meaning.meaning table tableSafe input) :=
  Hom.ext fun point =>
    (overlayAt_apply keyType cache table safe cacheSafe tableSafe input point).trans
      (overlay_apply keyType _ _ point).symm

section Overlay

variable [DecidableEq (Space.Types.space keyTy).Carrier] (keyType : Syntax.Core.Key keyTy)
  {result : Syntax.Type.Ty}

theorem overlay_nil (table : (Space.Types.space (.arrow keyTy result)).Carrier) :
    overlay keyType [] table = table :=
  Hom.ext fun point => overlay_apply keyType [] table point

theorem overlay_hit {cache : FirstOrder.MemoCache.KeyedCache keyTy result}
    (table : (Space.Types.space (.arrow keyTy result)).Carrier) {key : (Space.Types.space keyTy).Carrier}
    {held : (Space.Types.space result).Carrier}
    (hit : FirstOrder.MemoCache.Keyed.cacheRead cache key = .inl held) :
    overlay keyType cache table key = held :=
  (overlay_apply keyType cache table key).trans (congrArg (Sum.elim id fun _ => table key) hit)

theorem overlay_miss {cache : FirstOrder.MemoCache.KeyedCache keyTy result}
    (table : (Space.Types.space (.arrow keyTy result)).Carrier) {key : (Space.Types.space keyTy).Carrier}
    (miss : FirstOrder.MemoCache.Keyed.cacheRead cache key = .inr ()) :
    overlay keyType cache table key = table key :=
  (overlay_apply keyType cache table key).trans (congrArg (Sum.elim id fun _ => table key) miss)

/-- Appending the table's own value at a key leaves the overlay unchanged. -/
theorem overlay_append_self (cache : FirstOrder.MemoCache.KeyedCache keyTy result)
    (table : (Space.Types.space (.arrow keyTy result)).Carrier) (key : (Space.Types.space keyTy).Carrier) :
    overlay keyType (cache ++ [(key, table key)]) table = overlay keyType cache table := by
  refine Hom.ext fun point => ?_
  rw [overlay_apply, overlay_apply, FirstOrder.MemoCache.Keyed.cacheRead_append]
  cases FirstOrder.MemoCache.Keyed.cacheRead cache point with
  | inl held => rfl
  | inr empty =>
      by_cases same : point = key
      · subst same
        simp [FirstOrder.MemoCache.Keyed.cacheRead]
      · simp [FirstOrder.MemoCache.Keyed.cacheRead, same]

/-- After an entry at a key, the overlay ignores the table's value there. -/
theorem overlay_append_agree (cache : FirstOrder.MemoCache.KeyedCache keyTy result)
    (key : (Space.Types.space keyTy).Carrier) (value : (Space.Types.space result).Carrier)
    {table other : (Space.Types.space (.arrow keyTy result)).Carrier}
    (agree : ∀ point, point ≠ key → table point = other point) :
    overlay keyType (cache ++ [(key, value)]) table = overlay keyType (cache ++ [(key, value)]) other := by
  refine Hom.ext fun point => ?_
  rw [overlay_apply, overlay_apply, FirstOrder.MemoCache.Keyed.cacheRead_append]
  cases FirstOrder.MemoCache.Keyed.cacheRead cache point with
  | inl held => rfl
  | inr empty =>
      by_cases same : point = key
      · simp [FirstOrder.MemoCache.Keyed.cacheRead, same]
      · simp [FirstOrder.MemoCache.Keyed.cacheRead, same, agree point same]

end Overlay

theorem appendCode_safe {result : Syntax.Type.Ty} :
    Safe
      (FirstOrder.MemoCache.appendAt (.var (.tail .head)) (.pair (.var (.tail (.tail .head))) (.var .head)) :
        Syntax.Core.Val [result, FirstOrder.MemoCache.keyedCacheTy keyTy result, keyTy]
          (FirstOrder.MemoCache.keyedCacheTy keyTy result))
      Measure.Set.univ :=
  appendAt_safe (Safe.var _) (Safe.pair (Safe.var _) (Safe.var _))

/-- The cache with one entry appended, as a morphism of the entry's value. -/
noncomputable def appendHom {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.KeyedCache keyTy result)
    (key : (Space.Types.space keyTy).Carrier) :
    Hom (Space.Types.space result) (Space.Types.space (FirstOrder.MemoCache.keyedCacheTy keyTy result)) :=
  Hom.comp
    (Safe.Meaning.meaning
      (FirstOrder.MemoCache.appendAt (.var (.tail .head)) (.pair (.var (.tail (.tail .head))) (.var .head)) :
        Syntax.Core.Val [result, FirstOrder.MemoCache.keyedCacheTy keyTy result, keyTy]
          (FirstOrder.MemoCache.keyedCacheTy keyTy result))
      appendCode_safe)
    (Space.pair (Hom.identity _)
      (Hom.constant _ _ (FirstOrder.List.encode (element := .product keyTy result) cache, (key, ()))))

theorem appendHom_apply {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.KeyedCache keyTy result)
    (key : (Space.Types.space keyTy).Carrier) (value : (Space.Types.space result).Carrier) :
    appendHom cache key value =
      FirstOrder.List.encode (element := .product keyTy result) (cache ++ [(key, value)]) :=
  Safe.Values.appendAt_apply (context := [result, FirstOrder.MemoCache.keyedCacheTy keyTy result, keyTy])
      (.var (.tail .head)) (.pair (.var (.tail (.tail .head))) (.var .head)) appendCode_safe (Safe.var _)
      (Safe.pair (Safe.var _) (Safe.var _))
      (value, (FirstOrder.List.encode (element := .product keyTy result) cache, (key, ()))) |>.trans
    (by
      rw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
        Safe.Values.var_apply, Safe.Values.var_apply]
      exact congrArg
        (fun values : FirstOrder.MemoCache.KeyedCache keyTy result =>
          FirstOrder.List.encode (element := .product keyTy result) (values ++ [(key, value)]))
        (FirstOrder.List.decode_encode (element := .product keyTy result) cache))

end Keyed

@[trust_claim] theorem overlayCode_safe (result : Syntax.Type.Ty) :
    Safe (FirstOrder.MemoCache.overlayCode result) Measure.Set.univ :=
  Keyed.overlayCode_safe .nat result

noncomputable def overlay {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.Cache result)
    (table : (Space.Types.space (.arrow .nat result)).Carrier) :
    (Space.Types.space (.arrow .nat result)).Carrier :=
  Safe.Meaning.meaning (FirstOrder.MemoCache.overlayCode result) (overlayCode_safe result)
    (table, (FirstOrder.List.encode (element := .product .nat result) cache, ()))

noncomputable def overlayHom {result : Syntax.Type.Ty} {domain : Space SFinite.realSource}
    (cache : Hom domain (Space.Types.space (FirstOrder.MemoCache.cacheTy result)))
    (table : Hom domain (Space.Types.space (.arrow .nat result))) :
    Hom domain (Space.Types.space (.arrow .nat result)) :=
  Keyed.overlayHom .nat cache table

@[trust_claim] theorem overlay_apply {result : Syntax.Type.Ty}
    (cache : FirstOrder.MemoCache.Cache result)
    (table : (Space.Types.space (.arrow .nat result)).Carrier) (point : Nat) :
    overlay cache table point =
      Sum.elim id (fun _ => table point) (FirstOrder.MemoCache.cacheRead cache point) :=
  Keyed.overlay_apply .nat cache table point

theorem overlayAt_eq {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (cache : Syntax.Core.Val context (FirstOrder.MemoCache.cacheTy result))
    (table : Syntax.Core.Val context (.arrow .nat result))
    (safe : Safe (FirstOrder.MemoCache.overlayAt cache table) Measure.Set.univ)
    (cacheSafe : Safe cache Measure.Set.univ) (tableSafe : Safe table Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (FirstOrder.MemoCache.overlayAt cache table) safe input =
      overlay
        (FirstOrder.List.decode (element := .product .nat result)
          (Safe.Meaning.meaning cache cacheSafe input))
        (Safe.Meaning.meaning table tableSafe input) :=
  Hom.ext fun point =>
    (overlayAt_apply cache table safe cacheSafe tableSafe input point).trans
      (overlay_apply _ _ point).symm

theorem overlay_nil {result : Syntax.Type.Ty}
    (table : (Space.Types.space (.arrow .nat result)).Carrier) : overlay [] table = table :=
  Hom.ext fun point => overlay_apply [] table point

theorem overlay_hit {result : Syntax.Type.Ty} {cache : FirstOrder.MemoCache.Cache result}
    (table : (Space.Types.space (.arrow .nat result)).Carrier) {key : Nat}
    {held : (Space.Types.space result).Carrier}
    (hit : FirstOrder.MemoCache.cacheRead cache key = .inl held) : overlay cache table key = held :=
  (overlay_apply cache table key).trans (congrArg (Sum.elim id fun _ => table key) hit)

theorem overlay_miss {result : Syntax.Type.Ty} {cache : FirstOrder.MemoCache.Cache result}
    (table : (Space.Types.space (.arrow .nat result)).Carrier) {key : Nat}
    (miss : FirstOrder.MemoCache.cacheRead cache key = .inr ()) :
    overlay cache table key = table key :=
  (overlay_apply cache table key).trans (congrArg (Sum.elim id fun _ => table key) miss)

/-- Appending the table's own value at a key leaves the overlay unchanged. -/
theorem overlay_append_self {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.Cache result)
    (table : (Space.Types.space (.arrow .nat result)).Carrier) (key : Nat) :
    overlay (cache ++ [(key, table key)]) table = overlay cache table := by
  refine Hom.ext fun point => ?_
  rw [overlay_apply, overlay_apply, FirstOrder.MemoCache.cacheRead_append]
  cases FirstOrder.MemoCache.cacheRead cache point with
  | inl held => rfl
  | inr empty =>
      by_cases same : point = key
      · subst same
        simp [FirstOrder.MemoCache.cacheRead]
      · simp [FirstOrder.MemoCache.cacheRead, same]

/-- After an entry at a key, the overlay ignores the table's value there. -/
theorem overlay_append_agree {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.Cache result)
    (key : Nat) (value : (Space.Types.space result).Carrier)
    {table other : (Space.Types.space (.arrow .nat result)).Carrier}
    (agree : ∀ point, point ≠ key → table point = other point) :
    overlay (cache ++ [(key, value)]) table = overlay (cache ++ [(key, value)]) other := by
  refine Hom.ext fun point => ?_
  rw [overlay_apply, overlay_apply, FirstOrder.MemoCache.cacheRead_append]
  cases FirstOrder.MemoCache.cacheRead cache point with
  | inl held => rfl
  | inr empty =>
      by_cases same : point = key
      · simp [FirstOrder.MemoCache.cacheRead, same]
      · simp [FirstOrder.MemoCache.cacheRead, same, agree point same]

theorem appendCode_safe {result : Syntax.Type.Ty} (key : Nat) :
    Safe
      (FirstOrder.MemoCache.appendAt (.var (.tail .head)) (.pair (.nat key) (.var .head)) :
        Syntax.Core.Val [result, FirstOrder.MemoCache.cacheTy result]
          (FirstOrder.MemoCache.cacheTy result))
      Measure.Set.univ :=
  appendAt_safe (Safe.var _) (Safe.pair (Safe.nat _) (Safe.var _))

/-- The cache with one entry appended, as a morphism of the entry's value. -/
noncomputable def appendHom {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.Cache result)
    (key : Nat) :
    Hom (Space.Types.space result) (Space.Types.space (FirstOrder.MemoCache.cacheTy result)) :=
  Hom.comp
    (Safe.Meaning.meaning
      (FirstOrder.MemoCache.appendAt (.var (.tail .head)) (.pair (.nat key) (.var .head)) :
        Syntax.Core.Val [result, FirstOrder.MemoCache.cacheTy result]
          (FirstOrder.MemoCache.cacheTy result))
      (appendCode_safe key))
    (Space.pair (Hom.identity _)
      (Hom.constant _ _ (FirstOrder.List.encode (element := .product .nat result) cache, ())))

theorem appendHom_apply {result : Syntax.Type.Ty} (cache : FirstOrder.MemoCache.Cache result)
    (key : Nat) (value : (Space.Types.space result).Carrier) :
    appendHom cache key value =
      FirstOrder.List.encode (element := .product .nat result) (cache ++ [(key, value)]) :=
  Safe.Values.appendAt_apply (context := [result, FirstOrder.MemoCache.cacheTy result])
      (.var (.tail .head)) (.pair (.nat key) (.var .head)) (appendCode_safe key) (Safe.var _)
      (Safe.pair (Safe.nat _) (Safe.var _))
      (value, (FirstOrder.List.encode (element := .product .nat result) cache, ())) |>.trans
    (by
      rw [Safe.Rules.pair_apply _ _ _ (Safe.nat _) (Safe.var _), Safe.Rules.nat_apply,
        Safe.Values.var_apply, Safe.Values.var_apply]
      exact congrArg
        (fun values : FirstOrder.MemoCache.Cache result =>
          FirstOrder.List.encode (element := .product .nat result) (values ++ [(key, value)]))
        (FirstOrder.List.decode_encode (element := .product .nat result) cache))

/-! ### Chains -/

/-- The steps of a chain followed by a tail, as one s-finite kernel of the
state and the context. -/
noncomputable def chainRun {context : Syntax.Core.Ctx} {state observed : Syntax.Type.Ty}
    {input : Type} {grade : Syntax.Type.Grade}
    (step : input → Syntax.Core.Code (state :: context) .sfin state)
    (tail : Syntax.Core.Code (state :: context) grade observed)
    (tailSafe : Safe tail Measure.Set.univ) :
    (inputs : List input) →
      (∀ y ∈ inputs, Safe (step y) Measure.Set.univ) →
      Hom (Space.Types.environment (state :: context)) (SFinite.object (Space.Types.space observed))
  | [], _ =>
      Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space observed))
        (Safe.Meaning.meaning tail tailSafe)
  | y :: ys, ready =>
      SFinite.bindContext
        (Hom.comp (Space.Monad.Laws.embed .sfin (Space.Types.space state))
          (Safe.Meaning.meaning (step y) (ready y (List.Mem.head _))))
        (Hom.comp (chainRun step tail tailSafe ys fun z member => ready z (List.Mem.tail _ member))
          FirstOrder.MemoCache.shiftHead)

theorem chainRun_cons {context : Syntax.Core.Ctx} {state observed : Syntax.Type.Ty} {input : Type}
    {grade : Syntax.Type.Grade} (step : input → Syntax.Core.Code (state :: context) .sfin state)
    (tail : Syntax.Core.Code (state :: context) grade observed)
    (tailSafe : Safe tail Measure.Set.univ) (y : input) (ys : List input)
    (ready : ∀ z ∈ y :: ys, Safe (step z) Measure.Set.univ)
    (point : (Space.Types.environment (state :: context)).Carrier) :
    chainRun step tail tailSafe (y :: ys) ready point =
      SFinite.bind
        (Space.Monad.Laws.embed .sfin (Space.Types.space state)
          (Safe.Meaning.meaning (step y) (ready y (List.Mem.head _)) point))
        (Space.curry
          (Hom.comp
            (chainRun step tail tailSafe ys fun z member => ready z (List.Mem.tail _ member))
            FirstOrder.MemoCache.shiftHead)
          point) :=
  SFinite.bindContext_apply _ _ point

theorem chainCode_safe {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty} {input : Type}
    (step : input → Syntax.Core.Code (state :: context) .sfin state) :
    ∀ (inputs : List input) (initial : Syntax.Core.Code context .sfin state),
      Safe initial Measure.Set.univ →
        (∀ y ∈ inputs, Safe (step y) Measure.Set.univ) →
        Safe (FirstOrder.MemoCache.chainCode step inputs initial) Measure.Set.univ
  | [], _, initialSafe, _ => initialSafe
  | y :: ys, initial, initialSafe, ready =>
      chainCode_safe step ys (.bind initial (step y))
        (Safe.Meaning.bind_safe initial (step y) initialSafe
          (Safe.safe_restrict (step y) (fun _ _ => trivial) (ready y (List.Mem.head _))))
        fun z member => ready z (List.Mem.tail _ member)

/-- A chain's law is concentrated on a predicate indexed by the number of steps
taken, when its start is at zero and every step advances it by one. -/
theorem chainCode_concentrated {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty} {input : Type}
    (step : input → Syntax.Core.Code (state :: context) .sfin state)
    (x : (Space.Types.environment context).Carrier) :
    ∀ (inputs : List input) (initial : Syntax.Core.Code context .sfin state)
      (initialSafe : Safe initial Measure.Set.univ)
      (stepsSafe : ∀ y ∈ inputs, Safe (step y) Measure.Set.univ)
      (holds : Nat → (Space.Types.space state).Carrier → Prop),
      SFinite.Concentrated (Safe.Meaning.meaning initial initialSafe x) (holds 0) →
        (∀ y (member : y ∈ inputs) count point,
          holds count point →
            SFinite.Concentrated (Safe.Meaning.meaning (step y) (stepsSafe y member) (point, x))
              (holds (count + 1))) →
        SFinite.Concentrated
          (Safe.Meaning.meaning (FirstOrder.MemoCache.chainCode step inputs initial)
            (chainCode_safe step inputs initial initialSafe stepsSafe) x)
          (holds inputs.length)
  | [], _, _, _, _, start, _ => start
  | y :: ys, initial, initialSafe, stepsSafe, holds, start, advance => by
      have stepped : Safe
          (Syntax.Core.Phrase.bind (left := .sfin) (right := .sfin) initial (step y))
          Measure.Set.univ :=
        Safe.Meaning.bind_safe initial (step y) initialSafe
          (Safe.safe_restrict (step y) (fun _ _ => trivial) (stepsSafe y (List.Mem.head _)))
      refine chainCode_concentrated step x ys _ stepped
        (fun z member => stepsSafe z (List.Mem.tail _ member)) (fun count => holds (count + 1))
        ((congrArg (SFinite.Concentrated · (holds 1))
            (Safe.Meaning.bind_embed_everywhere initial (step y) stepped initialSafe
              (stepsSafe y (List.Mem.head _)) x)).mpr
          ?_)
        fun z member count => advance z (List.Mem.tail _ member) (count + 1)
      refine SFinite.concentrated_bind_on _ _ ?_
      intro _ first second agree
      exact start first second fun point here =>
        agree point (advance y (List.Mem.head _) 0 point here)

/-- A chain's step, keeping its context: an s-finite kernel of the state and
the context. -/
noncomputable def chainStep {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty}
    (step : Syntax.Core.Code (state :: context) .sfin state)
    (stepSafe : Safe step Measure.Set.univ) :
    Hom (Space.Types.environment (state :: context))
      (SFinite.object (Space.Types.environment (state :: context))) :=
  SFinite.bindContext
    (Hom.comp (Space.Monad.Laws.embed .sfin (Space.Types.space state))
      (Safe.Meaning.meaning step stepSafe))
    (Hom.comp (SFinite.unit _) FirstOrder.MemoCache.shiftHead)

theorem chainStep_apply {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty}
    {codomain : Space SFinite.realSource} (step : Syntax.Core.Code (state :: context) .sfin state)
    (stepSafe : Safe step Measure.Set.univ)
    (point : (Space.Types.environment (state :: context)).Carrier)
    (kernel : Hom (Space.Types.environment (state :: context)) (SFinite.object codomain)) :
    SFinite.bind (chainStep step stepSafe point) kernel =
      SFinite.bind
        (Space.Monad.Laws.embed .sfin (Space.Types.space state)
          (Safe.Meaning.meaning step stepSafe point))
        (Space.curry (Hom.comp kernel FirstOrder.MemoCache.shiftHead) point) := by
  rw [chainStep, SFinite.bindContext_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun next => SFinite.pure_bind _ _

/-- A chain's steps along host inputs, as the ordered kernel of the steps that
keep their context. -/
noncomputable def chainKernel {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty} {input : Type}
    (step : input → Syntax.Core.Code (state :: context) .sfin state) (inputs : List input)
    (ready : ∀ y ∈ inputs, Safe (step y) Measure.Set.univ) :
    Hom (Space.Types.environment (state :: context))
      (SFinite.object (Space.Types.environment (state :: context))) :=
  FirstOrder.Fold.kernel
    (fun y : {y : input // Safe (step y) Measure.Set.univ} => chainStep (step y.1) y.2)
    (inputs.pmap Subtype.mk ready)

/-- The chain's kernel, indexed by the inputs' membership. -/
theorem chainKernel_attach {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty} {input : Type}
    (step : input → Syntax.Core.Code (state :: context) .sfin state) (inputs : List input)
    (ready : ∀ y ∈ inputs, Safe (step y) Measure.Set.univ) :
    chainKernel step inputs ready =
      FirstOrder.Fold.kernel
        (fun y : {y : input // y ∈ inputs} => chainStep (step y.1) (ready y.1 y.2))
        inputs.attach := by
  rw [chainKernel, List.pmap_eq_map_attach, FirstOrder.Fold.kernel_map]

/-- A chain's steps followed by a tail are the chain's ordered kernel, then the
tail. -/
@[trust_claim] theorem chainRun_kernel {context : Syntax.Core.Ctx} {state observed : Syntax.Type.Ty}
    {input : Type} {grade : Syntax.Type.Grade}
    (step : input → Syntax.Core.Code (state :: context) .sfin state)
    (tail : Syntax.Core.Code (state :: context) grade observed)
    (tailSafe : Safe tail Measure.Set.univ) :
    ∀ (inputs : List input) (ready : ∀ y ∈ inputs, Safe (step y) Measure.Set.univ)
      (point : (Space.Types.environment (state :: context)).Carrier),
      chainRun step tail tailSafe inputs ready point =
        SFinite.bind (chainKernel step inputs ready point)
          (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space observed))
            (Safe.Meaning.meaning tail tailSafe))
  | [], _, point => (SFinite.pure_bind point _).symm
  | y :: ys, ready, point => by
      rw [chainRun_cons]
      show _ = SFinite.bind
          (SFinite.bind (chainStep (step y) (ready y (List.mem_cons_self ..)) point)
            (chainKernel step ys fun z member => ready z (List.mem_cons_of_mem _ member)))
          _
      rw [SFinite.bind_assoc, chainStep_apply]
      exact SFinite.bind_congr rfl fun next => chainRun_kernel step tail tailSafe ys _ _

/-- A chain followed by a kernel binds the initial law against the chain's
ordered kernel, then the kernel. -/
@[trust_claim] theorem chainCode_kernel {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty}
    {input : Type} {codomain : Space SFinite.realSource}
    (step : input → Syntax.Core.Code (state :: context) .sfin state)
    (kernel : Hom (Space.Types.environment (state :: context)) (SFinite.object codomain))
    (x : (Space.Types.environment context).Carrier) :
    ∀ (inputs : List input) (ready : ∀ y ∈ inputs, Safe (step y) Measure.Set.univ)
      (initial : Syntax.Core.Code context .sfin state) (initialSafe : Safe initial Measure.Set.univ)
      (chainSafe : Safe (FirstOrder.MemoCache.chainCode step inputs initial) Measure.Set.univ),
      SFinite.bind
          (Safe.Meaning.meaning (FirstOrder.MemoCache.chainCode step inputs initial) chainSafe x)
          (Hom.comp kernel (Space.pair (Hom.identity _) (Hom.constant _ _ x))) =
        SFinite.bind (Safe.Meaning.meaning initial initialSafe x)
          (Hom.comp (SFinite.extend kernel)
            (Hom.comp (chainKernel step inputs ready)
              (Space.pair (Hom.identity _) (Hom.constant _ _ x))))
  | [], _, _, _, _ => SFinite.bind_congr rfl fun point => (SFinite.pure_bind _ kernel).symm
  | y :: ys, ready, initial, initialSafe, chainSafe => by
      have stepSafe := ready y (List.mem_cons_self ..)
      have stepped : Safe
          (Syntax.Core.Phrase.bind (left := .sfin) (right := .sfin) initial (step y))
          Measure.Set.univ :=
        Safe.Meaning.bind_safe initial (step y) initialSafe
          (Safe.safe_restrict (step y) (fun _ _ => trivial) stepSafe)
      refine (chainCode_kernel step kernel x ys
          (fun z member => ready z (List.mem_cons_of_mem _ member)) _ stepped chainSafe).trans
        ?_
      rw [show Safe.Meaning.meaning
            (Syntax.Core.Phrase.bind (left := .sfin) (right := .sfin) initial (step y)) stepped x =
          _
          from Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin) initial (step y)
            stepped initialSafe stepSafe x,
        SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun point => ?_
      show _ = SFinite.bind
          (SFinite.bind (chainStep (step y) stepSafe (point, x))
            (chainKernel step ys fun z member => ready z (List.mem_cons_of_mem _ member)))
          kernel
      rw [SFinite.bind_assoc, chainStep_apply]
      rfl

/-- A chain followed by a tail binds the initial law against the steps. -/
theorem chain_embed {context : Syntax.Core.Ctx} {state observed : Syntax.Type.Ty} {input : Type}
    {grade : Syntax.Type.Grade} (step : input → Syntax.Core.Code (state :: context) .sfin state)
    (tail : Syntax.Core.Code (state :: context) grade observed)
    (tailSafe : Safe tail Measure.Set.univ) :
    ∀ (inputs : List input) (ready : ∀ y ∈ inputs, Safe (step y) Measure.Set.univ)
      (initial : Syntax.Core.Code context .sfin state) (initialSafe : Safe initial Measure.Set.univ)
      (_chainSafe : Safe (FirstOrder.MemoCache.chainCode step inputs initial) Measure.Set.univ)
      (input : (Space.Types.environment context).Carrier)
      (safe : Safe
        (Syntax.Core.Phrase.bind (left := .sfin) (right := grade)
          (FirstOrder.MemoCache.chainCode step inputs initial) tail)
        Measure.Set.univ),
      Space.Monad.Laws.embed (Syntax.Type.Grade.join .sfin grade) (Space.Types.space observed)
          (Safe.Meaning.meaning _ safe input) =
        SFinite.bind (Safe.Meaning.meaning initial initialSafe input)
          (Hom.comp (chainRun step tail tailSafe inputs ready)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))) := by
  intro inputs ready initial initialSafe chainSafe input safe
  refine (Safe.Meaning.bind_embed_everywhere (FirstOrder.MemoCache.chainCode step inputs initial)
      tail safe chainSafe tailSafe input).trans
    ?_
  refine (chainCode_kernel step
      (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space observed))
        (Safe.Meaning.meaning tail tailSafe))
      input inputs ready initial initialSafe chainSafe).trans
    ?_
  exact SFinite.bind_congr rfl fun point =>
    (chainRun_kernel step tail tailSafe inputs ready (point, input)).symm

end RePPL.Ch.Meaning.Memo.Cache
