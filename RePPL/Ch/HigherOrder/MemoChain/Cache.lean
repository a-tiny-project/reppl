import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.HigherOrder.Fold
import Problib.Measure.Kernel.Pi.Reads
import Trust.Claim

set_option autoImplicit false

/-!
# A keyed cache for a memo table

A cache is a list of entries, each a natural key and the value read there, in
first-access order. `cacheStep` reads a key: a hit leaves the cache, and a miss
appends one entry. Started empty, the keys stay distinct and the cache holds at
most one entry per step. `lookupAt`, `appendAt` and `overlayAt` are the cache as
Church values: one fold for a lookup, one for an append, and the table read
through the cache. Their interpretations are `cacheRead`, append and
`overlay`.

`lazyRead` is why a cache is exact. Reading a memo table at a key, when nothing
after the read sees the table's own value there, is a fresh draw from the body
at the key followed by the table. It is Problib's `lintegral_read` on the
table's measurable carrier. `chainCode` and `chainRun` fold steps over a list of
inputs, as code and as kernels.

A lookup scans the whole cache and a miss appends to it, so `n` reads do
`O(n²)` cache work, though the code is one fold per read.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

universe u

/-! ### The keyed cache -/

/-- A cache: entries of a natural key and the value read there. -/
abbrev cacheTy (result : Ty) : Ty := .list (.product .nat result)

/-- A cache's carrier. -/
abbrev Cache (result : Ty) : Type := List (Nat × (space result).Carrier)

/-- The value a cache holds at a key: the first entry with the key, or `inr ()`. -/
def cacheRead {α : Type u} (cache : List (Nat × α)) (key : Nat) : α ⊕ Unit :=
  cache.foldr (fun entry rest => if key = entry.1 then .inl entry.2 else rest) (.inr ())

/-- The cache after a read: unchanged on a hit, the entry appended on a miss. -/
def cacheStep {α : Type u} (cache : List (Nat × α)) (key : Nat) (value : α) : List (Nat × α) :=
  Sum.elim (fun _ => cache) (fun _ => cache ++ [(key, value)]) (cacheRead cache key)

@[trust_claim] theorem cacheRead_append {α : Type u} (cache : List (Nat × α)) (key other : Nat)
    (value : α) :
    cacheRead (cache ++ [(key, value)]) other =
      Sum.elim Sum.inl (fun _ => cacheRead [(key, value)] other) (cacheRead cache other) := by
  induction cache with
  | nil => rfl
  | cons entry cache induction =>
      show (if other = entry.1 then Sum.inl entry.2 else cacheRead (cache ++ [(key, value)]) other) =
        Sum.elim Sum.inl _ (if other = entry.1 then Sum.inl entry.2 else cacheRead cache other)
      by_cases same : other = entry.1
      · simp only [ite_eq_left same, Sum.elim_inl]
      · simp only [ite_eq_right same]
        exact induction

@[trust_claim] theorem cacheRead_eq_inr {α : Type u} {key : Nat} :
    ∀ {cache : List (Nat × α)}, cacheRead cache key = .inr () ↔ key ∉ cache.map Prod.fst
  | [] => by simp [cacheRead]
  | entry :: cache => by
      show (if key = entry.1 then Sum.inl entry.2 else cacheRead cache key) = Sum.inr () ↔
        key ∉ entry.1 :: cache.map Prod.fst
      by_cases same : key = entry.1
      · simp [same]
      · rw [ite_eq_right same, cacheRead_eq_inr]
        simp [same]

theorem cacheStep_hit {α : Type u} {cache : List (Nat × α)} {key : Nat} {held : α} (value : α)
    (hit : cacheRead cache key = .inl held) : cacheStep cache key value = cache :=
  congrArg (Sum.elim (fun _ => cache) fun _ => cache ++ [(key, value)]) hit

theorem cacheStep_miss {α : Type u} {cache : List (Nat × α)} {key : Nat} (value : α)
    (miss : cacheRead cache key = .inr ()) : cacheStep cache key value = cache ++ [(key, value)] :=
  congrArg (Sum.elim (fun _ => cache) fun _ => cache ++ [(key, value)]) miss

/-- A read keeps a cache's keys in first-access order: a hit leaves them, and a
miss appends the new key. -/
@[trust_claim] theorem cacheStep_keys {α : Type u} (cache : List (Nat × α)) (key : Nat) (value : α) :
    (cacheStep cache key value).map Prod.fst =
      if key ∈ cache.map Prod.fst then cache.map Prod.fst else cache.map Prod.fst ++ [key] := by
  cases read : cacheRead cache key with
  | inl held =>
      rw [cacheStep_hit value read, ite_eq_left (Decidable.byContradiction fun absent =>
        Sum.inl_ne_inr (read.symm.trans (cacheRead_eq_inr.mpr absent)))]
  | inr empty =>
      cases empty
      rw [cacheStep_miss value read, ite_eq_right (cacheRead_eq_inr.mp read)]
      simp

/-- A read keeps a cache's keys distinct. -/
@[trust_claim] theorem cacheStep_nodup {α : Type u} {cache : List (Nat × α)} (key : Nat) (value : α)
    (nodup : (cache.map Prod.fst).Nodup) : ((cacheStep cache key value).map Prod.fst).Nodup := by
  rw [cacheStep_keys]
  split
  · exact nodup
  · next absent =>
      refine List.nodup_append.mpr ⟨nodup, by simp, fun first member second single same => ?_⟩
      exact absent (by rw [← List.mem_singleton.mp single, ← same]; exact member)

/-- A read adds at most one entry. -/
@[trust_claim] theorem cacheStep_length {α : Type u} (cache : List (Nat × α)) (key : Nat) (value : α) :
    (cacheStep cache key value).length ≤ cache.length + 1 := by
  unfold cacheStep
  cases cacheRead cache key <;> simp

/-- The cache after reads from empty, each a key and the value a miss there draws. -/
def cacheRun {α : Type u} (reads : List (Nat × α)) : List (Nat × α) :=
  reads.foldl (fun cache read => cacheStep cache read.1 read.2) []

/-- Started empty, the keys stay distinct and there is at most one entry per read. -/
@[trust_claim] theorem cacheRun_bounds {α : Type u} (reads : List (Nat × α)) :
    ((cacheRun reads).map Prod.fst).Nodup ∧ (cacheRun reads).length ≤ reads.length := by
  suffices ∀ cache : List (Nat × α), (cache.map Prod.fst).Nodup →
      ((reads.foldl (fun cache read => cacheStep cache read.1 read.2) cache).map Prod.fst).Nodup ∧
        (reads.foldl (fun cache read => cacheStep cache read.1 read.2) cache).length ≤
          cache.length + reads.length from
    (this [] List.nodup_nil).imp id fun bound => by
      rw [List.length_nil, Nat.zero_add] at bound
      exact bound
  induction reads with
  | nil => exact fun cache nodup => ⟨nodup, by simp⟩
  | cons read rest induction =>
      intro cache nodup
      have ⟨keys, bound⟩ := induction _ (cacheStep_nodup read.1 read.2 nodup)
      have step := cacheStep_length cache read.1 read.2
      refine ⟨keys, Nat.le_trans bound ?_⟩
      simp only [List.length_cons]
      omega

/-! ### Cache code -/

section Code

variable {context : Ctx} {result : Ty}

/-- Read a cache at a key, by one fold over the entries. -/
def lookupAt (key : Val context .nat) (cache : Val context (cacheTy result)) :
    Val context (.sum result .unit) :=
  .listFold (.lam (.lam (.ite
      (.natEq ((key.weaken _).weaken _) (.projectFirst (.var (.tail .head))))
      (.inl (.projectSecond (.var (.tail .head)))) (.var .head))))
    (.inr .unit) cache

/-- Append an entry to a list, by one fold. -/
def appendAt {element : Ty} (values : Val context (.list element)) (entry : Val context element) :
    Val context (.list element) :=
  .listFold (.lam (.lam (.listCons (.var (.tail .head)) (.var .head))))
    (.listCons entry .listNil) values

/-- A table read through a cache: the cached value at a held key, the table's
own value elsewhere. -/
def overlayAt (cache : Val context (cacheTy result)) (table : Val context (.arrow .nat result)) :
    Val context (.arrow .nat result) :=
  .lam (.valueSumCases (lookupAt (.var .head) (cache.weaken _)) (.var .head)
    (.app ((table.weaken _).weaken _) (.var (.tail .head))))

theorem lookupAt_interpretable {key : Val context .nat} {cache : Val context (cacheTy result)}
    (keyI : Interpretable key) (cacheI : Interpretable cache) :
    Interpretable (lookupAt key cache) :=
  ⟨⟨⟨(keyI.rename _).rename _, trivial⟩, trivial, trivial⟩, trivial, cacheI⟩

theorem appendAt_interpretable {element : Ty} {values : Val context (.list element)}
    {entry : Val context element} (valuesI : Interpretable values) (entryI : Interpretable entry) :
    Interpretable (appendAt values entry) :=
  ⟨⟨trivial, trivial⟩, ⟨entryI, trivial⟩, valuesI⟩

theorem overlayAt_interpretable {cache : Val context (cacheTy result)}
    {table : Val context (.arrow .nat result)} (cacheI : Interpretable cache)
    (tableI : Interpretable table) : Interpretable (overlayAt cache table) :=
  ⟨lookupAt_interpretable trivial (cacheI.rename _), trivial, (tableI.rename _).rename _, trivial⟩

@[trust_claim] theorem interpret_lookupAt (key : Val context .nat)
    (cache : Val context (cacheTy result)) (keyI : Interpretable key)
    (cacheI : Interpretable cache) (interpretable : Interpretable (lookupAt key cache))
    (input : (environment context).Carrier) :
    interpret (lookupAt key cache) interpretable input =
      cacheRead (interpret cache cacheI input) (interpret key keyI input) := by
  refine (interpret_listFold _ _ cache interpretable input).trans ?_
  unfold cacheRead
  congr 1
  funext entry rest
  have keyEq : interpret ((key.weaken (.product .nat result)).weaken (.sum result .unit))
      ((keyI.rename _).rename _) (rest, (entry, input)) = interpret key keyI input :=
    (interpret_rename_at (key.weaken (.product .nat result)) (keyI.rename _)
      (Renaming.weaken _) _ (rest, (entry, input)) (entry, input) fun _ => rfl).trans
      (interpret_rename_at key keyI (Renaming.weaken _) _ (entry, input) input fun _ => rfl)
  show (match Nat.beq (interpret ((key.weaken (.product .nat result)).weaken (.sum result .unit)) _
      (rest, (entry, input))) entry.1 with
    | true => Sum.inl entry.2
    | false => rest) = _
  rw [keyEq]
  cases same : Nat.beq (interpret key keyI input) entry.1
  · exact (ite_eq_right (Nat.ne_of_beq_eq_false same)).symm
  · exact (ite_eq_left (Nat.eq_of_beq_eq_true same)).symm

@[trust_claim] theorem interpret_appendAt {element : Ty} (values : Val context (.list element))
    (entry : Val context element) (valuesI : Interpretable values) (entryI : Interpretable entry)
    (interpretable : Interpretable (appendAt values entry)) (input : (environment context).Carrier) :
    interpret (appendAt values entry) interpretable input =
      List.append (α := (space element).Carrier) (interpret values valuesI input)
        [interpret entry entryI input] := by
  refine (interpret_listFold _ _ values interpretable input).trans ?_
  show List.foldr (fun head rest => head :: rest) [interpret entry entryI input]
    (interpret values valuesI input) = _
  generalize interpret values valuesI input = list
  induction list with
  | nil => rfl
  | cons head tail induction => exact congrArg (head :: ·) induction

@[trust_claim] theorem interpret_overlayAt (cache : Val context (cacheTy result))
    (table : Val context (.arrow .nat result)) (cacheI : Interpretable cache)
    (tableI : Interpretable table) (interpretable : Interpretable (overlayAt cache table))
    (input : (environment context).Carrier) (point : Nat) :
    interpret (overlayAt cache table) interpretable input point =
      Sum.elim id (fun _ => interpret table tableI input point)
        (cacheRead (interpret cache cacheI input) point) := by
  have read := interpret_lookupAt (.var .head) (cache.weaken .nat) trivial (cacheI.rename _)
    interpretable.1 (point, input)
  have cacheEq : interpret (cache.weaken .nat) (cacheI.rename _) (point, input) =
      interpret cache cacheI input :=
    interpret_rename_at cache cacheI (Renaming.weaken .nat) _ (point, input) input fun _ => rfl
  rw [cacheEq] at read
  change _ = cacheRead (interpret cache cacheI input) point at read
  change sumCases (interpret (lookupAt (.var .head) (cache.weaken .nat)) interpretable.1)
      (interpret (.var .head) trivial)
      (interpret (.app ((table.weaken .nat).weaken .unit) (.var (.tail .head))) interpretable.2.2)
      (point, input) = _
  rw [sumCases_apply, read]
  cases cacheRead (interpret cache cacheI input) point with
  | inl held => rfl
  | inr empty =>
      exact congrArg (fun function : (space (.arrow .nat result)).Carrier => function point)
        ((interpret_rename_at (table.weaken .nat) (tableI.rename _) (Renaming.weaken .unit) _
            ((), (point, input)) (point, input) fun _ => rfl).trans
          (interpret_rename_at table tableI (Renaming.weaken .nat) _ (point, input) input
            fun _ => rfl))

end Code

/-- The overlay as a value of a table and a cache. -/
def overlayCode (result : Ty) : Val [.arrow .nat result, cacheTy result] (.arrow .nat result) :=
  overlayAt (.var (.tail .head)) (.var .head)

theorem overlayCode_interpretable (result : Ty) : Interpretable (overlayCode result) :=
  overlayAt_interpretable trivial trivial

/-- A table read through a cache. -/
noncomputable def overlay {result : Ty} (cache : Cache result)
    (table : (space (.arrow .nat result)).Carrier) : (space (.arrow .nat result)).Carrier :=
  interpret (overlayCode result) (overlayCode_interpretable result) (table, (cache, ()))

/-- The overlay of a jointly varying cache and table, as a morphism. -/
noncomputable def overlayHom {result : Ty} {domain : Space SFinite.realSource}
    (cache : Hom domain (space (cacheTy result))) (table : Hom domain (space (.arrow .nat result))) :
    Hom domain (space (.arrow .nat result)) :=
  Hom.comp (interpret (overlayCode result) (overlayCode_interpretable result))
    (Space.pair table (Space.pair cache (Hom.constant _ _ ())))

@[trust_claim] theorem overlay_apply {result : Ty} (cache : Cache result)
    (table : (space (.arrow .nat result)).Carrier) (point : Nat) :
    overlay cache table point = Sum.elim id (fun _ => table point) (cacheRead cache point) :=
  interpret_overlayAt (context := [.arrow .nat result, cacheTy result]) (.var (.tail .head))
    (.var .head) trivial trivial _ _ point

theorem overlayAt_eq {context : Ctx} {result : Ty} (cache : Val context (cacheTy result))
    (table : Val context (.arrow .nat result)) (cacheI : Interpretable cache)
    (tableI : Interpretable table) (interpretable : Interpretable (overlayAt cache table))
    (input : (environment context).Carrier) :
    interpret (overlayAt cache table) interpretable input =
      overlay (interpret cache cacheI input) (interpret table tableI input) :=
  Hom.ext fun point => (interpret_overlayAt cache table cacheI tableI interpretable input point).trans
    (overlay_apply _ _ point).symm

theorem overlay_nil {result : Ty} (table : (space (.arrow .nat result)).Carrier) :
    overlay [] table = table :=
  Hom.ext fun point => overlay_apply [] table point

theorem overlay_hit {result : Ty} {cache : Cache result}
    (table : (space (.arrow .nat result)).Carrier) {key : Nat} {held : (space result).Carrier}
    (hit : cacheRead cache key = .inl held) : overlay cache table key = held :=
  (overlay_apply cache table key).trans (congrArg (Sum.elim id fun _ => table key) hit)

theorem overlay_miss {result : Ty} {cache : Cache result}
    (table : (space (.arrow .nat result)).Carrier) {key : Nat}
    (miss : cacheRead cache key = .inr ()) : overlay cache table key = table key :=
  (overlay_apply cache table key).trans (congrArg (Sum.elim id fun _ => table key) miss)

/-- Appending the table's own value at a key leaves the overlay unchanged. -/
theorem overlay_append_self {result : Ty} (cache : Cache result)
    (table : (space (.arrow .nat result)).Carrier) (key : Nat) :
    overlay (cache ++ [(key, table key)]) table = overlay cache table := by
  refine Hom.ext fun point => ?_
  rw [overlay_apply, overlay_apply, cacheRead_append]
  cases cacheRead cache point with
  | inl held => rfl
  | inr empty =>
      by_cases same : point = key
      · subst same
        simp [cacheRead]
      · simp [cacheRead, same]

/-- After an entry at a key, the overlay ignores the table's value there. -/
theorem overlay_append_agree {result : Ty} (cache : Cache result) (key : Nat)
    (value : (space result).Carrier) {table other : (space (.arrow .nat result)).Carrier}
    (agree : ∀ point, point ≠ key → table point = other point) :
    overlay (cache ++ [(key, value)]) table = overlay (cache ++ [(key, value)]) other := by
  refine Hom.ext fun point => ?_
  rw [overlay_apply, overlay_apply, cacheRead_append]
  cases cacheRead cache point with
  | inl held => rfl
  | inr empty =>
      by_cases same : point = key
      · simp [cacheRead, same]
      · simp [cacheRead, same, agree point same]

/-- The cache with one entry appended, as a morphism of the entry's value. -/
noncomputable def appendHom {result : Ty} (cache : Cache result) (key : Nat) :
    Hom (space result) (space (cacheTy result)) :=
  Hom.comp (interpret (appendAt (.var (.tail .head)) (.pair (.nat key) (.var .head)) :
      Val [result, cacheTy result] (cacheTy result)) (appendAt_interpretable trivial ⟨trivial, trivial⟩))
    (Space.pair (Hom.identity _) (Hom.constant _ _ (cache, ())))

theorem appendHom_apply {result : Ty} (cache : Cache result) (key : Nat)
    (value : (space result).Carrier) : appendHom cache key value = cache ++ [(key, value)] :=
  interpret_appendAt (context := [result, cacheTy result]) (.var (.tail .head))
    (.pair (.nat key) (.var .head)) trivial ⟨trivial, trivial⟩
    (appendAt_interpretable trivial ⟨trivial, trivial⟩) (value, (cache, ()))

/-! ### Reading a memo table lazily -/

/-- The table's value at a key, as a morphism of the table. -/
noncomputable def readAt {result : Ty} (key : Nat) :
    Hom (space (.arrow .nat result)) (space result) :=
  Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ key))

/-- The memoizer's law at an environment, as `mem` over the naturals denotes it. -/
theorem interpret_mem_nat {context : Ctx} {result : Ty} (body : Code (.nat :: context) .prob result)
    (interpretable : Interpretable (Phrase.mem .nat body)) :
    interpret (.mem .nat body) interpretable = memValue .nat interpretable.2 (interpret body interpretable.1) :=
  rfl

theorem readAt_ofAtomic {result : Ty} (firstOrder : Semantics.FirstOrder result) (key : Nat)
    (table : Nat → result.denote Semantics.base) :
    readAt (result := result) key (ofAtomic (.memo .nat firstOrder) table) =
      ofAtomic firstOrder (table key) :=
  rfl

theorem ofAtomic_memo_apply {result : Ty} (firstOrder : Semantics.FirstOrder result)
    (table : Nat → result.denote Semantics.base) (point : Nat) :
    ofAtomic (.memo .nat firstOrder) table point = ofAtomic firstOrder (table point) :=
  rfl

theorem ofAtomic_pair {left right : Ty} (leftOrder : Semantics.FirstOrder left)
    (rightOrder : Semantics.FirstOrder right) (value : left.denote Semantics.base)
    (other : right.denote Semantics.base) :
    ofAtomic (.product leftOrder rightOrder) (value, other) =
      (ofAtomic leftOrder value, ofAtomic rightOrder other) :=
  rfl

/-- The product read on the table's measurable carrier: integrating a function
of the value at `key` and the table is integrating the value first, when the
function ignores the table's own value at `key`. -/
theorem lintegral_memoRead {context : Ctx} {result : Ty} (firstOrder : Semantics.FirstOrder result)
    (body : Hom (environment (.nat :: context)) (laws .prob (space result)))
    (input : (environment context).Carrier) (key : Nat) {codomain : Space SFinite.realSource}
    (kernel : Hom (Space.product (space result) (space (.arrow .nat result))) (SFinite.object codomain))
    {set : Measure.Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set)
    (unread : ∀ value (table : Nat → result.denote Semantics.base),
      (kernel (ofAtomic firstOrder value,
        ofAtomic (.memo .nat firstOrder) (Measure.Pi.replace table key value))).val set =
      (kernel (ofAtomic firstOrder value, ofAtomic (.memo .nat firstOrder) table)).val set) :
    Measure.lintegral (lawMeasure .prob (.memo .nat firstOrder) (memValue .nat firstOrder body input))
        (fun table : Nat → result.denote Semantics.base =>
          (kernel (ofAtomic firstOrder (table key), ofAtomic (.memo .nat firstOrder) table)).val set) =
      Measure.lintegral (lawMeasure .prob firstOrder (body (key, input))) fun value =>
        Measure.lintegral (lawMeasure .prob (.memo .nat firstOrder) (memValue .nat firstOrder body input))
          fun table : Nat → result.denote Semantics.base =>
            (kernel (ofAtomic firstOrder value, ofAtomic (.memo .nat firstOrder) table)).val set :=
  Measure.Pi.IsProduct.lintegral_read (memValue_isProduct .nat firstOrder body input) key
    (lawMeasure_sfinite (.memo .nat firstOrder) (memValue .nat firstOrder body input))
    (lawMeasure_sfinite firstOrder (body (key, input)))
    (function := fun pair => (kernel (ofAtomic firstOrder pair.1,
      ofAtomic (.memo .nat firstOrder) pair.2)).val set)
    (atomic_measurable (.product firstOrder (.memo .nat firstOrder))
      (Hom.comp kernel (ofAtomic (.product firstOrder (.memo .nat firstOrder)))) (by exact measurable))
    unread

/-- Reading a memo table at a key is a fresh draw from the body there followed
by the table, when the rest ignores the table's own value at the key. -/
@[trust_claim] theorem lazyRead {context : Ctx} {result : Ty} {codomain : Space SFinite.realSource}
    (firstOrder : Semantics.FirstOrder result)
    (body : Hom (environment (.nat :: context)) (laws .prob (space result)))
    (input : (environment context).Carrier) (key : Nat)
    (kernel : Hom (Space.product (space result) (space (.arrow .nat result))) (SFinite.object codomain))
    (hidden : ∀ value table other, (∀ point, point ≠ key → table point = other point) →
      kernel (value, table) = kernel (value, other)) :
    SFinite.bind (Laws.embed .prob (space (.arrow .nat result)) (memValue .nat firstOrder body input))
        (Hom.comp kernel (Space.pair (readAt key) (Hom.identity _))) =
      SFinite.bind (Laws.embed .prob (space result) (body (key, input)))
        (SFinite.bindContext (Hom.constant _ _
          (Laws.embed .prob (space (.arrow .nat result)) (memValue .nat firstOrder body input)))
          kernel) := by
  refine SFinite.Law.ext (Measure.Measure.ext
    fun set (measurable : codomain.toMeasurable.Measurable set) => ?_)
  rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable),
    Measure.Measure.bind_apply _ _ (by exact measurable)]
  show Measure.lintegral _ (fun table =>
      ((Hom.comp kernel (Space.pair (readAt key) (Hom.identity _))) table).val set) =
    Measure.lintegral _ (fun value => (SFinite.bindContext (Hom.constant _ _
      (Laws.embed .prob (space (.arrow .nat result)) (memValue .nat firstOrder body input)))
      kernel value).val set)
  rw [lintegral_embed (.memo .nat firstOrder) _ _ (by exact measurable),
    lintegral_embed firstOrder _ _ (by exact measurable)]
  have unread : ∀ value (table : Nat → result.denote Semantics.base),
      (kernel (ofAtomic firstOrder value,
        ofAtomic (.memo .nat firstOrder) (Measure.Pi.replace table key value))).val set =
      (kernel (ofAtomic firstOrder value, ofAtomic (.memo .nat firstOrder) table)).val set :=
    fun value table => congrArg (fun law : SFinite.Law codomain => law.val set)
      (hidden (ofAtomic firstOrder value)
        (ofAtomic (.memo .nat firstOrder) (Measure.Pi.replace table key value))
        (ofAtomic (.memo .nat firstOrder) table) fun point different =>
          (ofAtomic_memo_apply firstOrder _ point).trans
            ((congrArg (ofAtomic firstOrder) (Measure.Pi.replace_other table value different)).trans
              (ofAtomic_memo_apply firstOrder table point).symm))
  have left : ∀ table : Nat → result.denote Semantics.base,
      ((Hom.comp kernel (Space.pair (readAt key) (Hom.identity _)))
        (ofAtomic (.memo .nat firstOrder) table)).val set =
      (kernel (ofAtomic firstOrder (table key), ofAtomic (.memo .nat firstOrder) table)).val set :=
    fun table => congrArg (fun value => (kernel (value, ofAtomic (.memo .nat firstOrder) table)).val set)
      (readAt_ofAtomic firstOrder key table)
  have inner : ∀ value : result.denote Semantics.base,
      Measure.lintegral (lawMeasure .prob (.memo .nat firstOrder) (memValue .nat firstOrder body input))
          (fun table : Nat → result.denote Semantics.base =>
            (kernel (ofAtomic firstOrder value, ofAtomic (.memo .nat firstOrder) table)).val set) =
        (SFinite.bindContext (Hom.constant _ _
          (Laws.embed .prob (space (.arrow .nat result)) (memValue .nat firstOrder body input)))
          kernel (ofAtomic firstOrder value)).val set := fun value => by
    rw [SFinite.bindContext_apply, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable)]
    exact (lintegral_embed (.memo .nat firstOrder) _ (Space.curry kernel (ofAtomic firstOrder value))
      (by exact measurable)).symm
  exact (congrArg (Measure.lintegral _) (funext left)).trans
    ((lintegral_memoRead firstOrder body input key kernel measurable unread).trans
      (congrArg (Measure.lintegral _) (funext inner)))

/-! ### Chains -/

/-- Move a chain's new state to the head of its context. -/
noncomputable def shiftHead {context : Ctx} {state : Ty} :
    Hom (Space.product (environment (state :: context)) (space state)) (environment (state :: context)) :=
  Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))

/-- A chain: the initial code, then each step in turn. -/
def chainCode {context : Ctx} {state : Ty} {input : Type}
    (step : input → Code (state :: context) .sfin state) (inputs : List input)
    (initial : Code context .sfin state) : Code context .sfin state :=
  inputs.foldl (fun (chain : Code context .sfin state) y =>
    (Phrase.bind (left := .sfin) (right := .sfin) chain (step y) : Code context .sfin state)) initial

/-- The steps of a chain followed by a tail, as one s-finite kernel of the
state and the context. -/
noncomputable def chainRun {context : Ctx} {state observed : Ty} {input : Type} {grade : Grade}
    (step : input → Code (state :: context) .sfin state) (tail : Code (state :: context) grade observed)
    (tailI : Interpretable tail) :
    (inputs : List input) → (∀ y ∈ inputs, Interpretable (step y)) →
      Hom (environment (state :: context)) (SFinite.object (space observed))
  | [], _ => Hom.comp (Laws.embed grade (space observed)) (interpret tail tailI)
  | y :: ys, ready => SFinite.bindContext
      (Hom.comp (Laws.embed .sfin (space state)) (interpret (step y) (ready y (List.Mem.head _))))
      (Hom.comp (chainRun step tail tailI ys fun z member => ready z (List.Mem.tail _ member))
        shiftHead)

theorem chainRun_cons {context : Ctx} {state observed : Ty} {input : Type} {grade : Grade}
    (step : input → Code (state :: context) .sfin state) (tail : Code (state :: context) grade observed)
    (tailI : Interpretable tail) (y : input) (ys : List input)
    (ready : ∀ z ∈ y :: ys, Interpretable (step z)) (point : (environment (state :: context)).Carrier) :
    chainRun step tail tailI (y :: ys) ready point =
      SFinite.bind (Laws.embed .sfin (space state) (interpret (step y) (ready y (List.Mem.head _)) point))
        (Space.curry (Hom.comp (chainRun step tail tailI ys fun z member =>
          ready z (List.Mem.tail _ member)) shiftHead) point) :=
  SFinite.bindContext_apply _ _ point

theorem chainCode_interpretable {context : Ctx} {state : Ty} {input : Type}
    (step : input → Code (state :: context) .sfin state) :
    ∀ (inputs : List input) (initial : Code context .sfin state), Interpretable initial →
      (∀ y ∈ inputs, Interpretable (step y)) →
        Interpretable (chainCode step inputs initial)
  | [], _, initialI, _ => initialI
  | y :: ys, initial, initialI, ready =>
      chainCode_interpretable step ys (.bind initial (step y)) ⟨initialI, ready y (List.Mem.head _)⟩
        fun z member => ready z (List.Mem.tail _ member)

/-- A chain's law is concentrated on a predicate indexed by the number of steps
taken, when its start is at zero and every step advances it by one. -/
theorem chainCode_concentrated {context : Ctx} {state : Ty} {input : Type}
    (step : input → Code (state :: context) .sfin state) (x : (environment context).Carrier) :
    ∀ (inputs : List input) (initial : Code context .sfin state)
      (initialI : Interpretable initial) (stepsI : ∀ y ∈ inputs, Interpretable (step y))
      (holds : Nat → (space state).Carrier → Prop),
      SFinite.Concentrated (interpret initial initialI x) (holds 0) →
      (∀ y (member : y ∈ inputs) count point, holds count point →
        SFinite.Concentrated (interpret (step y) (stepsI y member) (point, x))
          (holds (count + 1))) →
      SFinite.Concentrated (interpret (chainCode step inputs initial)
        (chainCode_interpretable step inputs initial initialI stepsI) x) (holds inputs.length)
  | [], _, _, _, _, start, _ => start
  | y :: ys, initial, initialI, stepsI, holds, start, advance => by
      have stepped : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) initial (step y)) :=
        ⟨initialI, stepsI y (List.Mem.head _)⟩
      refine chainCode_concentrated step x ys _ stepped
        (fun z member => stepsI z (List.Mem.tail _ member)) (fun count => holds (count + 1))
        ((congrArg (SFinite.Concentrated · (holds 1))
          (interpret_bind_embed initial (step y) stepped x)).mpr ?_)
        fun z member count => advance z (List.Mem.tail _ member) (count + 1)
      refine SFinite.concentrated_bind_on _ _ ?_
      intro _ first second agree
      exact start first second fun point here =>
        agree point (advance y (List.Mem.head _) 0 point here)

/-- A chain's step, keeping its context: an s-finite kernel of the state and
the context. -/
noncomputable def chainStep {context : Ctx} {state : Ty} (step : Code (state :: context) .sfin state)
    (stepI : Interpretable step) :
    Hom (environment (state :: context)) (SFinite.object (environment (state :: context))) :=
  SFinite.bindContext (Hom.comp (Laws.embed .sfin (space state)) (interpret step stepI))
    (Hom.comp (SFinite.unit _) shiftHead)

theorem chainStep_apply {context : Ctx} {state : Ty} {codomain : Space SFinite.realSource}
    (step : Code (state :: context) .sfin state) (stepI : Interpretable step)
    (point : (environment (state :: context)).Carrier)
    (kernel : Hom (environment (state :: context)) (SFinite.object codomain)) :
    SFinite.bind (chainStep step stepI point) kernel =
      SFinite.bind (Laws.embed .sfin (space state) (interpret step stepI point))
        (Space.curry (Hom.comp kernel shiftHead) point) := by
  rw [chainStep, SFinite.bindContext_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun next => SFinite.pure_bind _ _

/-- A chain's steps along host inputs, as the ordered kernel of the steps that
keep their context. -/
noncomputable def chainKernel {context : Ctx} {state : Ty} {input : Type}
    (step : input → Code (state :: context) .sfin state) (inputs : List input)
    (ready : ∀ y ∈ inputs, Interpretable (step y)) :
    Hom (environment (state :: context)) (SFinite.object (environment (state :: context))) :=
  Fold.kernel (fun y : {y : input // Interpretable (step y)} => chainStep (step y.1) y.2)
    (inputs.pmap Subtype.mk ready)

/-- The chain's kernel, indexed by the inputs' membership. -/
theorem chainKernel_attach {context : Ctx} {state : Ty} {input : Type}
    (step : input → Code (state :: context) .sfin state) (inputs : List input)
    (ready : ∀ y ∈ inputs, Interpretable (step y)) :
    chainKernel step inputs ready =
      Fold.kernel (fun y : {y : input // y ∈ inputs} => chainStep (step y.1) (ready y.1 y.2)) inputs.attach := by
  rw [chainKernel, List.pmap_eq_map_attach, Fold.kernel_map]

/-- A chain's steps followed by a tail are the chain's ordered kernel, then the
tail. -/
@[trust_claim] theorem chainRun_kernel {context : Ctx} {state observed : Ty} {input : Type} {grade : Grade}
    (step : input → Code (state :: context) .sfin state) (tail : Code (state :: context) grade observed)
    (tailI : Interpretable tail) :
    ∀ (inputs : List input) (ready : ∀ y ∈ inputs, Interpretable (step y))
      (point : (environment (state :: context)).Carrier),
      chainRun step tail tailI inputs ready point =
        SFinite.bind (chainKernel step inputs ready point)
          (Hom.comp (Laws.embed grade (space observed)) (interpret tail tailI))
  | [], _, point => (SFinite.pure_bind point _).symm
  | y :: ys, ready, point => by
      rw [chainRun_cons]
      show _ = SFinite.bind (SFinite.bind (chainStep (step y) (ready y (List.mem_cons_self ..)) point)
        (chainKernel step ys fun z member => ready z (List.mem_cons_of_mem _ member))) _
      rw [SFinite.bind_assoc, chainStep_apply]
      exact SFinite.bind_congr rfl fun next => chainRun_kernel step tail tailI ys _ _

/-- A chain followed by a kernel binds the initial law against the chain's
ordered kernel, then the kernel. -/
@[trust_claim] theorem chainCode_kernel {context : Ctx} {state : Ty} {input : Type}
    {codomain : Space SFinite.realSource} (step : input → Code (state :: context) .sfin state)
    (kernel : Hom (environment (state :: context)) (SFinite.object codomain))
    (x : (environment context).Carrier) :
    ∀ (inputs : List input) (ready : ∀ y ∈ inputs, Interpretable (step y))
      (initial : Code context .sfin state) (initialI : Interpretable initial)
      (chainI : Interpretable (chainCode step inputs initial)),
      SFinite.bind (interpret (chainCode step inputs initial) chainI x)
          (Hom.comp kernel (Space.pair (Hom.identity _) (Hom.constant _ _ x))) =
        SFinite.bind (interpret initial initialI x)
          (Hom.comp (SFinite.extend kernel)
            (Hom.comp (chainKernel step inputs ready) (Space.pair (Hom.identity _) (Hom.constant _ _ x))))
  | [], _, _, _, _ => SFinite.bind_congr rfl fun point => (SFinite.pure_bind _ kernel).symm
  | y :: ys, ready, initial, initialI, chainI => by
      have stepped : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) initial (step y)) :=
        ⟨initialI, ready y (List.mem_cons_self ..)⟩
      refine (chainCode_kernel step kernel x ys (fun z member => ready z (List.mem_cons_of_mem _ member))
        _ stepped chainI).trans ?_
      rw [interpret_bind_sfin_apply initial (step y) stepped x, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun point => ?_
      show _ = SFinite.bind (SFinite.bind (chainStep (step y) (ready y (List.mem_cons_self ..)) (point, x))
        (chainKernel step ys fun z member => ready z (List.mem_cons_of_mem _ member))) kernel
      rw [SFinite.bind_assoc, chainStep_apply]
      rfl

/-- A chain followed by a tail binds the initial law against the steps. -/
theorem chain_embed {context : Ctx} {state observed : Ty} {input : Type} {grade : Grade}
    (step : input → Code (state :: context) .sfin state) (tail : Code (state :: context) grade observed)
    (tailI : Interpretable tail) :
    ∀ (inputs : List input) (ready : ∀ y ∈ inputs, Interpretable (step y))
      (initial : Code context .sfin state) (initialI : Interpretable initial)
      (input : (environment context).Carrier)
      (interpretable : Interpretable
        (Phrase.bind (left := .sfin) (right := grade) (chainCode step inputs initial) tail)),
      Laws.embed (Grade.join .sfin grade) (space observed) (interpret _ interpretable input) =
        SFinite.bind (interpret initial initialI input)
          (Hom.comp (chainRun step tail tailI inputs ready)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))) := by
  intro inputs ready initial initialI input interpretable
  refine (interpret_bind_embed (chainCode step inputs initial) tail interpretable input).trans ?_
  refine (chainCode_kernel step (Hom.comp (Laws.embed grade (space observed)) (interpret tail tailI)) input
    inputs ready initial initialI interpretable.1).trans ?_
  exact SFinite.bind_congr rfl fun point => (chainRun_kernel step tail tailI inputs ready (point, input)).symm

end RePPL.Ch.HigherOrder
