module

import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.KeyCompare
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.FirstOrder.Fold
public import Probability.Measure.Kernel.Pi.Reads
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A keyed cache for a memo table

A cache is a list of entries, each a natural key and the value read there, in
first-access order. `cacheStep` reads a key: a hit leaves the cache, and a miss
appends one entry, so a read keeps the keys distinct (`cacheStep_nodup`). A
cache grows in one order, `cacheExtends`: a later cache reads every entry an
earlier one reads. `lookupAt`, `appendAt` and `overlayAt` are the cache as
Church values: one fold for a lookup, one for an append, and the table read
through the cache. Their meanings are `lookupAt_apply`,
`appendAt_apply` and `overlayAt_apply`.

`lazyRead` is why a cache is exact. Reading a memo table at a key, when nothing
after the read sees the table's own value there, is a fresh draw from the body
at the key followed by the table. It is Probability's `lintegral_read` on the
table's measurable carrier. `chainCode` folds steps over a list of inputs.

A lookup scans the whole cache and a miss appends to it, so `n` reads do
`O(n²)` cache work, though the code is one fold per read.
-/

namespace RePPL.Ch.Meaning.FirstOrder.MemoCache

open Probability Probability.QuasiBorel

universe u v

/-! ### The keyed cache -/

/-- A cache: entries of a natural key and the value read there. -/
abbrev keyedCacheTy (key result : Syntax.Type.Ty) : Syntax.Type.Ty := .list (.product key result)

abbrev cacheTy (result : Syntax.Type.Ty) : Syntax.Type.Ty := keyedCacheTy .nat result

/-- A cache's carrier. -/
abbrev KeyedCache (key result : Syntax.Type.Ty) : Type :=
  List ((Space.Types.space key).Carrier × (Space.Types.space result).Carrier)

abbrev Cache (result : Syntax.Type.Ty) : Type := List (Nat × (Space.Types.space result).Carrier)

namespace Keyed

section Algebra

variable {κ : Type v} [DecidableEq κ]

/-- The value a cache holds at a key: the first entry with the key, or `inr ()`. -/
def cacheRead {α : Type u} (cache : List (κ × α)) (key : κ) : α ⊕ Unit :=
  cache.foldr (fun entry rest => if key = entry.1 then .inl entry.2 else rest) (.inr ())

/-- The cache after a read: unchanged on a hit, the entry appended on a miss. -/
def cacheStep {α : Type u} (cache : List (κ × α)) (key : κ) (value : α) : List (κ × α) :=
  Sum.elim (fun _ => cache) (fun _ => cache ++ [(key, value)]) (cacheRead cache key)

@[trust_claim] theorem cacheRead_append {α : Type u} (cache : List (κ × α)) (key other : κ)
    (value : α) :
    cacheRead (cache ++ [(key, value)]) other =
      Sum.elim Sum.inl (fun _ => cacheRead [(key, value)] other) (cacheRead cache other) := by
  induction cache with
  | nil => rfl
  | cons entry cache induction =>
      show (if other = entry.1 then Sum.inl entry.2
        else cacheRead (cache ++ [(key, value)]) other) =
        Sum.elim Sum.inl _ (if other = entry.1 then Sum.inl entry.2 else cacheRead cache other)
      by_cases same : other = entry.1
      · simp only [ite_eq_left same, Sum.elim_inl]
      · simp only [ite_eq_right same]
        exact induction

theorem cacheRead_cons_of_miss {α : Type u} {cache : List (κ × α)} {key : κ}
    (miss : cacheRead cache key = .inr ()) (value : α) (other : κ) :
    cacheRead ((key, value) :: cache) other = cacheRead (cache ++ [(key, value)]) other := by
  rw [cacheRead_append]
  show (if other = key then Sum.inl value else cacheRead cache other) = _
  by_cases same : other = key
  · subst other
    rw [miss]
    simp [cacheRead]
  · rw [ite_eq_right same]
    cases cacheRead cache other <;> simp [cacheRead, same]

@[trust_claim] theorem cacheRead_eq_inr {α : Type u} {key : κ} :
    ∀ {cache : List (κ × α)}, cacheRead cache key = .inr () ↔ key ∉ cache.map Prod.fst
  | [] => by simp [cacheRead]
  | entry :: cache => by
      show (if key = entry.1 then Sum.inl entry.2 else cacheRead cache key) = Sum.inr () ↔
        key ∉ entry.1 :: cache.map Prod.fst
      by_cases same : key = entry.1
      · simp [same]
      · rw [ite_eq_right same, cacheRead_eq_inr]
        simp [same]

theorem cacheStep_hit {α : Type u} {cache : List (κ × α)} {key : κ} {held : α} (value : α)
    (hit : cacheRead cache key = .inl held) : cacheStep cache key value = cache :=
  congrArg (Sum.elim (fun _ => cache) fun _ => cache ++ [(key, value)]) hit

theorem cacheStep_miss {α : Type u} {cache : List (κ × α)} {key : κ} (value : α)
    (miss : cacheRead cache key = .inr ()) : cacheStep cache key value = cache ++ [(key, value)] :=
  congrArg (Sum.elim (fun _ => cache) fun _ => cache ++ [(key, value)]) miss

/-- That `later` reads every entry `earlier` reads, at the same value. -/
def cacheExtends {α : Type u} (earlier later : List (κ × α)) : Prop :=
  ∀ (key : κ) (value : α), cacheRead earlier key = .inl value → cacheRead later key = .inl value

theorem cacheExtends_refl {α : Type u} (cache : List (κ × α)) : cacheExtends cache cache :=
  fun _ _ read => read

theorem cacheExtends_trans {α : Type u} {first second third : List (κ × α)}
    (earlier : cacheExtends first second) (later : cacheExtends second third) :
    cacheExtends first third :=
  fun key value read => later key value (earlier key value read)

/-- Appending an entry extends a cache: the cache's own entries come first. -/
theorem cacheExtends_append {α : Type u} (cache : List (κ × α)) (key : κ) (value : α) :
    cacheExtends cache (cache ++ [(key, value)]) := by
  intro other held read
  rw [cacheRead_append, read]
  rfl

/-- A read keeps a cache's keys in first-access order: a hit leaves them, and a
miss appends the new key. -/
@[trust_claim] theorem cacheStep_keys {α : Type u} (cache : List (κ × α)) (key : κ)
    (value : α) :
    (cacheStep cache key value).map Prod.fst =
      if key ∈ cache.map Prod.fst then cache.map Prod.fst else cache.map Prod.fst ++ [key] := by
  cases read : cacheRead cache key with
  | inl held =>
      rw [cacheStep_hit value read,
        ite_eq_left (Decidable.byContradiction fun absent =>
          Sum.inl_ne_inr (read.symm.trans (cacheRead_eq_inr.mpr absent)))]
  | inr empty =>
      cases empty
      rw [cacheStep_miss value read, ite_eq_right (cacheRead_eq_inr.mp read)]
      simp

/-- A read keeps a cache's keys distinct. -/
@[trust_claim] theorem cacheStep_nodup {α : Type u} {cache : List (κ × α)} (key : κ) (value : α)
    (nodup : (cache.map Prod.fst).Nodup) : ((cacheStep cache key value).map Prod.fst).Nodup := by
  rw [cacheStep_keys]
  split
  · exact nodup
  · next absent =>
      refine List.nodup_append.mpr ⟨nodup, by simp, fun first member second single same => ?_⟩
      exact absent (by rw [← List.mem_singleton.mp single, ← same]; exact member)

end Algebra

end Keyed

def cacheRead {α : Type u} (cache : List (Nat × α)) (key : Nat) : α ⊕ Unit :=
  cache.foldr (fun entry rest => if key = entry.1 then .inl entry.2 else rest) (.inr ())

def cacheStep {α : Type u} (cache : List (Nat × α)) (key : Nat) (value : α) : List (Nat × α) :=
  Sum.elim (fun _ => cache) (fun _ => cache ++ [(key, value)]) (cacheRead cache key)

def cacheExtends {α : Type u} (earlier later : List (Nat × α)) : Prop :=
  ∀ (key : Nat) (value : α), cacheRead earlier key = .inl value → cacheRead later key = .inl value

theorem cacheRead_append {α : Type u} (cache : List (Nat × α)) (key other : Nat)
    (value : α) :
    cacheRead (cache ++ [(key, value)]) other =
      Sum.elim Sum.inl (fun _ => cacheRead [(key, value)] other) (cacheRead cache other) :=
  Keyed.cacheRead_append cache key other value

theorem cacheRead_eq_inr {α : Type u} {key : Nat} :
    ∀ {cache : List (Nat × α)}, cacheRead cache key = .inr () ↔ key ∉ cache.map Prod.fst :=
  Keyed.cacheRead_eq_inr

theorem cacheStep_hit {α : Type u} {cache : List (Nat × α)} {key : Nat} {held : α} (value : α)
    (hit : cacheRead cache key = .inl held) : cacheStep cache key value = cache :=
  Keyed.cacheStep_hit value hit

theorem cacheStep_miss {α : Type u} {cache : List (Nat × α)} {key : Nat} (value : α)
    (miss : cacheRead cache key = .inr ()) : cacheStep cache key value = cache ++ [(key, value)] :=
  Keyed.cacheStep_miss value miss

theorem cacheExtends_refl {α : Type u} (cache : List (Nat × α)) : cacheExtends cache cache :=
  Keyed.cacheExtends_refl cache

theorem cacheExtends_trans {α : Type u} {first second third : List (Nat × α)}
    (earlier : cacheExtends first second) (later : cacheExtends second third) :
    cacheExtends first third :=
  Keyed.cacheExtends_trans earlier later

theorem cacheExtends_append {α : Type u} (cache : List (Nat × α)) (key : Nat) (value : α) :
    cacheExtends cache (cache ++ [(key, value)]) :=
  Keyed.cacheExtends_append cache key value

theorem cacheStep_keys {α : Type u} (cache : List (Nat × α)) (key : Nat)
    (value : α) :
    (cacheStep cache key value).map Prod.fst =
      if key ∈ cache.map Prod.fst then cache.map Prod.fst else cache.map Prod.fst ++ [key] :=
  Keyed.cacheStep_keys cache key value

theorem cacheStep_nodup {α : Type u} {cache : List (Nat × α)} (key : Nat) (value : α)
    (nodup : (cache.map Prod.fst).Nodup) : ((cacheStep cache key value).map Prod.fst).Nodup :=
  Keyed.cacheStep_nodup key value nodup

/-! ### Cache code -/

section Code

variable {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}

namespace Keyed

variable {keyTy : Syntax.Type.Ty}

def lookupAt (keyType : Syntax.Core.Key keyTy)
    (key : Syntax.Core.Val context keyTy)
    (cache : Syntax.Core.Val context (keyedCacheTy keyTy result)) :
    Syntax.Core.Val context (.sum result .unit) :=
  let searched := (key.weaken (.product keyTy result)).weaken (.sum result .unit)
  let condition := Syntax.KeyCompare.keyEq keyType searched
    (.projectFirst (.var (.tail .head)))
  ch% foldr (fun (entry : .product keyTy result) => fun (held : .sum result .unit) =>
    if condition then inl entry.2 else held) (inr ()) cache

end Keyed

def lookupAt (key : Syntax.Core.Val context .nat)
    (cache : Syntax.Core.Val context (cacheTy result)) :
    Syntax.Core.Val context (.sum result .unit) :=
  let searched := (key.weaken (.product .nat result)).weaken (.sum result .unit)
  ch% foldr (fun (entry : .product .nat result) => fun (held : .sum result .unit) =>
    if searched == entry.1 then inl entry.2 else held) (inr ()) cache

/-- Append an entry to a list, by one fold. -/
def appendAt {element : Syntax.Type.Ty} (values : Syntax.Core.Val context (.list element))
    (entry : Syntax.Core.Val context element) : Syntax.Core.Val context (.list element) :=
  ch% foldr (fun (value : element) => fun (rest : .list element) => value :: rest)
    (entry :: []) values

namespace Keyed

def overlayAt {keyTy : Syntax.Type.Ty} (keyType : Syntax.Core.Key keyTy)
    (cache : Syntax.Core.Val context (keyedCacheTy keyTy result))
    (table : Syntax.Core.Val context (.arrow keyTy result)) :
    Syntax.Core.Val context (.arrow keyTy result) :=
  let found := lookupAt keyType
    (.var .head : Syntax.Core.Val (keyTy :: context) keyTy) (cache.weaken keyTy)
  let fallback := (table.weaken keyTy).weaken .unit
  ch% fun (key : keyTy) => match found with
    | inl held => held
    | inr empty => (fallback : .arrow keyTy result) key

end Keyed

def overlayAt (cache : Syntax.Core.Val context (cacheTy result))
    (table : Syntax.Core.Val context (.arrow .nat result)) :
    Syntax.Core.Val context (.arrow .nat result) :=
  Keyed.overlayAt .nat cache table

end Code

namespace Keyed

def overlayCode {keyTy : Syntax.Type.Ty} (keyType : Syntax.Core.Key keyTy)
    (result : Syntax.Type.Ty) :
    Syntax.Core.Val [.arrow keyTy result, keyedCacheTy keyTy result] (.arrow keyTy result) :=
  ch% cache, table ⊢ overlayAt keyType cache table

end Keyed

def overlayCode (result : Syntax.Type.Ty) :
    Syntax.Core.Val [.arrow .nat result, cacheTy result] (.arrow .nat result) :=
  Keyed.overlayCode .nat result

/-! ### Reading a memo table lazily -/

namespace Keyed

variable {keyTy result : Syntax.Type.Ty}

/-- The table's value at a key, as a morphism of the table. -/
noncomputable def readAt (key : (Space.Types.space keyTy).Carrier) :
    Hom (Space.Types.space (.arrow keyTy result)) (Space.Types.space result) :=
  Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ key))

theorem ofAtomic_memo_apply (keyed : Syntax.Core.Key keyTy) (firstOrder : Syntax.FirstOrder result)
    (table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base)
    (point : (Space.Types.space keyTy).Carrier) :
    Space.Comparison.ofAtomic (.memo keyed firstOrder) table point =
      Space.Comparison.ofAtomic firstOrder (table (Space.Comparison.toAtomic keyed.firstOrder point)) :=
  rfl

theorem readAt_ofAtomic (keyed : Syntax.Core.Key keyTy) (firstOrder : Syntax.FirstOrder result)
    (key : (Space.Types.space keyTy).Carrier)
    (table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base) :
    readAt (result := result) key (Space.Comparison.ofAtomic (.memo keyed firstOrder) table) =
      Space.Comparison.ofAtomic firstOrder (table (Space.Comparison.toAtomic keyed.firstOrder key)) :=
  rfl

/-- The product read on the table's measurable carrier: integrating a function
of the value at `key` and the table is integrating the value first, when the
function ignores the table's own value at `key`. -/
theorem lintegral_memoRead {context : Syntax.Core.Ctx} (keyed : Syntax.Core.Key keyTy)
    (firstOrder : Syntax.FirstOrder result)
    (body : Hom (Space.Types.environment (keyTy :: context))
      (Space.Monad.laws .prob (Space.Types.space result)))
    (input : (Space.Types.environment context).Carrier) (key : keyTy.denote Carrier.Base.base)
    {codomain : Space SFinite.realSource}
    (kernel : Hom
      (Space.product (Space.Types.space result) (Space.Types.space (.arrow keyTy result)))
      (SFinite.object codomain))
    {set : Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set)
    (unread : ∀ value (table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base),
      (kernel (Space.Comparison.ofAtomic firstOrder value,
            Space.Comparison.ofAtomic (.memo keyed firstOrder)
              (Measure.Pi.replace table key value))).val
          set =
        (kernel (Space.Comparison.ofAtomic firstOrder value,
            Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
          set) :
    Measure.lintegral
        (Values.lawMeasure .prob (.memo keyed firstOrder)
          (Space.Countable.memValue keyed firstOrder body input))
        (fun table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base =>
          (kernel (Space.Comparison.ofAtomic firstOrder (table key),
              Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
            set) =
      Measure.lintegral (Values.lawMeasure .prob firstOrder
          (body (Space.Comparison.ofAtomic keyed.firstOrder key, input))) fun value =>
        Measure.lintegral
          (Values.lawMeasure .prob (.memo keyed firstOrder)
            (Space.Countable.memValue keyed firstOrder body input))
          fun table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base =>
            (kernel (Space.Comparison.ofAtomic firstOrder value,
                Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
              set :=
  Measure.Pi.IsProduct.lintegral_read
    (Space.Countable.memValue_isProduct keyed firstOrder body input) key
    (Values.lawMeasure_sfinite (.memo keyed firstOrder)
      (Space.Countable.memValue keyed firstOrder body input))
    (Values.lawMeasure_sfinite firstOrder (body (Space.Comparison.ofAtomic keyed.firstOrder key, input)))
    (function := fun pair =>
      (kernel (Space.Comparison.ofAtomic firstOrder pair.1,
          Space.Comparison.ofAtomic (.memo keyed firstOrder) pair.2)).val
        set)
    (Values.atomic_measurable (.product firstOrder (.memo keyed firstOrder))
      (Hom.comp kernel (Space.Comparison.ofAtomic (.product firstOrder (.memo keyed firstOrder))))
      (by exact measurable))
    unread

/-- Reading a memo table at a key is a fresh draw from the body there followed
by the table, when the rest ignores the table's own value at the key. -/
@[trust_claim] theorem lazyRead {context : Syntax.Core.Ctx}
    {codomain : Space SFinite.realSource} (keyed : Syntax.Core.Key keyTy)
    (firstOrder : Syntax.FirstOrder result)
    (body : Hom (Space.Types.environment (keyTy :: context))
      (Space.Monad.laws .prob (Space.Types.space result)))
    (input : (Space.Types.environment context).Carrier) (key : (Space.Types.space keyTy).Carrier)
    (kernel : Hom
      (Space.product (Space.Types.space result) (Space.Types.space (.arrow keyTy result)))
      (SFinite.object codomain))
    (hidden : ∀ value table other,
      (∀ point, point ≠ key → table point = other point) →
        kernel (value, table) = kernel (value, other)) :
    SFinite.bind
        (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow keyTy result))
          (Space.Countable.memValue keyed firstOrder body input))
        (Hom.comp kernel (Space.pair (readAt key) (Hom.identity _))) =
      SFinite.bind (Space.Monad.Laws.embed .prob (Space.Types.space result) (body (key, input)))
        (SFinite.bindContext
          (Hom.constant _ _
            (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow keyTy result))
              (Space.Countable.memValue keyed firstOrder body input)))
          kernel) := by
  refine SFinite.Law.ext
    (Measure.Measure.ext fun set (measurable : codomain.toMeasurable.Measurable set) => ?_)
  rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _
      (by exact measurable), Measure.Measure.bind_apply _ _ (by exact measurable)]
  show Measure.lintegral _
      (fun table => ((Hom.comp kernel (Space.pair (readAt key) (Hom.identity _))) table).val set) =
    Measure.lintegral _ (fun value =>
      (SFinite.bindContext
          (Hom.constant _ _
            (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow keyTy result))
              (Space.Countable.memValue keyed firstOrder body input)))
          kernel value).val
        set)
  rw [Values.lintegral_embed (.memo keyed firstOrder) _ _
      (by exact measurable), Values.lintegral_embed firstOrder _ _ (by exact measurable)]
  let atomic := Space.Comparison.toAtomic keyed.firstOrder key
  have back : Space.Comparison.ofAtomic keyed.firstOrder atomic = key :=
    Space.Comparison.ofAtomic_toAtomic keyed.firstOrder key
  have unread : ∀ value (table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base),
      (kernel (Space.Comparison.ofAtomic firstOrder value,
            Space.Comparison.ofAtomic (.memo keyed firstOrder)
              (Measure.Pi.replace table atomic value))).val
          set =
        (kernel (Space.Comparison.ofAtomic firstOrder value,
            Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
          set := fun value table =>
            congrArg (fun law : SFinite.Law codomain => law.val set)
              (hidden (Space.Comparison.ofAtomic firstOrder value)
                (Space.Comparison.ofAtomic (.memo keyed firstOrder)
                  (Measure.Pi.replace table atomic value))
                (Space.Comparison.ofAtomic (.memo keyed firstOrder) table) fun point different =>
                  (ofAtomic_memo_apply keyed firstOrder _ point).trans
                    ((congrArg (Space.Comparison.ofAtomic firstOrder)
                        (Measure.Pi.replace_other table value fun same =>
                          different ((Space.Comparison.ofAtomic_toAtomic keyed.firstOrder point).symm.trans
                            ((congrArg (Space.Comparison.ofAtomic keyed.firstOrder) same).trans back)))).trans
                      (ofAtomic_memo_apply keyed firstOrder table point).symm))
  have left : ∀ table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base,
      ((Hom.comp kernel (Space.pair (readAt key) (Hom.identity _)))
            (Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
          set =
        (kernel (Space.Comparison.ofAtomic firstOrder (table atomic),
            Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
          set := fun table =>
            congrArg
              (fun value =>
                (kernel (value, Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val set)
              (readAt_ofAtomic keyed firstOrder key table)
  have inner : ∀ value : result.denote Carrier.Base.base,
      Measure.lintegral
          (Values.lawMeasure .prob (.memo keyed firstOrder)
            (Space.Countable.memValue keyed firstOrder body input))
          (fun table : keyTy.denote Carrier.Base.base → result.denote Carrier.Base.base =>
            (kernel (Space.Comparison.ofAtomic firstOrder value,
                Space.Comparison.ofAtomic (.memo keyed firstOrder) table)).val
              set) =
        (SFinite.bindContext
            (Hom.constant _ _
              (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow keyTy result))
                (Space.Countable.memValue keyed firstOrder body input)))
            kernel (Space.Comparison.ofAtomic firstOrder value)).val
          set := fun value => by
    rw [SFinite.bindContext_apply, SFinite.bind_val,
      Measure.Measure.bind_apply _ _ (by exact measurable)]
    exact (Values.lintegral_embed (.memo keyed firstOrder) _
      (Space.curry kernel (Space.Comparison.ofAtomic firstOrder value)) (by exact measurable)).symm
  refine (congrArg (Measure.lintegral _) (funext left)).trans
    ((lintegral_memoRead keyed firstOrder body input atomic kernel measurable unread).trans ?_)
  rw [back]
  exact congrArg (Measure.lintegral _) (funext inner)

end Keyed

/-- The table's value at a natural key. -/
noncomputable def readAt {result : Syntax.Type.Ty} (key : Nat) :
    Hom (Space.Types.space (.arrow .nat result)) (Space.Types.space result) :=
  Keyed.readAt (keyTy := .nat) key

theorem readAt_ofAtomic {result : Syntax.Type.Ty} (firstOrder : Syntax.FirstOrder result)
    (key : Nat) (table : Nat → result.denote Carrier.Base.base) :
    readAt (result := result) key (Space.Comparison.ofAtomic (.memo .nat firstOrder) table) =
      Space.Comparison.ofAtomic firstOrder (table key) :=
  rfl

theorem ofAtomic_memo_apply {result : Syntax.Type.Ty} (firstOrder : Syntax.FirstOrder result)
    (table : Nat → result.denote Carrier.Base.base) (point : Nat) :
    Space.Comparison.ofAtomic (.memo .nat firstOrder) table point =
      Space.Comparison.ofAtomic firstOrder (table point) :=
  rfl

/-- `Keyed.lazyRead` at a natural key. -/
theorem lazyRead {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {codomain : Space SFinite.realSource} (firstOrder : Syntax.FirstOrder result)
    (body : Hom (Space.Types.environment (.nat :: context))
      (Space.Monad.laws .prob (Space.Types.space result)))
    (input : (Space.Types.environment context).Carrier) (key : Nat)
    (kernel : Hom
      (Space.product (Space.Types.space result) (Space.Types.space (.arrow .nat result)))
      (SFinite.object codomain))
    (hidden : ∀ value table other,
      (∀ point, point ≠ key → table point = other point) →
        kernel (value, table) = kernel (value, other)) :
    SFinite.bind
        (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow .nat result))
          (Space.Countable.memValue .nat firstOrder body input))
        (Hom.comp kernel (Space.pair (readAt key) (Hom.identity _))) =
      SFinite.bind (Space.Monad.Laws.embed .prob (Space.Types.space result) (body (key, input)))
        (SFinite.bindContext
          (Hom.constant _ _
            (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow .nat result))
              (Space.Countable.memValue .nat firstOrder body input)))
          kernel) :=
  Keyed.lazyRead .nat firstOrder body input key kernel hidden

/-! ### Chains -/

/-- Move a chain's new state to the head of its context. -/
noncomputable def shiftHead {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty} :
    Hom (Space.product (Space.Types.environment (state :: context)) (Space.Types.space state))
      (Space.Types.environment (state :: context)) :=
  Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))

/-- A chain: the initial code, then each step in turn. -/
def chainCode {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty} {input : Type}
    (step : input → Syntax.Core.Code (state :: context) .sfin state) (inputs : List input)
    (initial : Syntax.Core.Code context .sfin state) : Syntax.Core.Code context .sfin state :=
  inputs.foldl (fun (chain : Syntax.Core.Code context .sfin state) y =>
      (let next := step y
       ch% do
         let current ← chain
         next : Syntax.Core.Code context .sfin state)) initial

end RePPL.Ch.Meaning.FirstOrder.MemoCache
