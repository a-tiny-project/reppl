import RePPL.Ch.HigherOrder.MemoChain
import Trust.Claim

set_option autoImplicit false

/-!
# The cache-only observation of a memo chain

`memChain_law` leaves a memo table drawn after the chain, because its
observation may read the table at any key. `MemoChain.cached` draws no table:
it runs the chain with the keyed cache and observes the state and the cache.
`memChain_observe` proves that it has the source's law when an invariant of
state and cache holds at the start, survives every step, and makes the
observation read the table only at cached keys.

The invariant is any predicate. A step preserves it when the step's law is
concentrated on the states that satisfy it, in the sense of
`SFinite.Concentrated`, so the predicate needs no measurability.

A cache with distinct keys holds each entry's value at the entry's key
(`cacheRead_mem`), so a table read through it at its keys in order returns its
values in order (`overlay_keys`). When the keys are `0, …, K - 1` in order, the
value at key `k` is the `k`th value (`cacheRead_range`).
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

universe u

/-! ### A cache read at its own keys -/

/-- A cache with distinct keys holds each entry's value at the entry's key. -/
@[trust_claim] theorem cacheRead_mem {α : Type u} {entry : Nat × α} :
    ∀ {cache : List (Nat × α)}, (cache.map Prod.fst).Nodup → entry ∈ cache →
      cacheRead cache entry.1 = .inl entry.2
  | [], _, member => by cases member
  | head :: cache, nodup, member => by
      have parts : head.1 ∉ cache.map Prod.fst ∧ (cache.map Prod.fst).Nodup :=
        List.nodup_cons.mp nodup
      show (if entry.1 = head.1 then Sum.inl head.2 else cacheRead cache entry.1) = _
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact ite_eq_left rfl
      · have different : entry.1 ≠ head.1 := fun same =>
          parts.1 (List.mem_map.mpr ⟨entry, later, same⟩)
        rw [ite_eq_right different]
        exact cacheRead_mem parts.2 later

/-- A table read through a cache with distinct keys returns, at the cache's
keys in order, the cache's values in order. -/
@[trust_claim] theorem overlay_keys {result : Ty} {cache : Cache result}
    (nodup : (cache.map Prod.fst).Nodup) (table : (space (.arrow .nat result)).Carrier) :
    (cache.map Prod.fst).map (fun key => overlay cache table key) = cache.map Prod.snd := by
  rw [List.map_map]
  refine List.map_congr_left fun entry member => ?_
  show overlay cache table entry.1 = entry.2
  exact (overlay_apply cache table entry.1).trans
    (congrArg (Sum.elim id fun _ => table entry.1) (cacheRead_mem nodup member))

theorem cacheRead_range' {α : Type u} : ∀ (cache : List (Nat × α)) (first : Nat),
    cache.map Prod.fst = List.range' first cache.length →
      ∀ (index : Nat) (bound : index < cache.length),
        cacheRead cache (first + index) = .inl ((cache.map Prod.snd)[index]'(by simpa using bound))
  | [], _, _, _, bound => absurd bound (Nat.not_lt_zero _)
  | entry :: cache, first, keys, index, bound => by
      have head : entry.1 = first := (List.cons.inj keys).1
      have tail : cache.map Prod.fst = List.range' (first + 1) cache.length := (List.cons.inj keys).2
      show (if first + index = entry.1 then Sum.inl entry.2 else cacheRead cache (first + index)) = _
      cases index with
      | zero => simp [head]
      | succ index =>
          have different : first + (index + 1) ≠ entry.1 := by omega
          rw [ite_eq_right different, show first + (index + 1) = first + 1 + index by omega]
          exact (cacheRead_range' cache (first + 1) tail index (Nat.lt_of_succ_lt_succ bound)).trans
            (by simp)

/-- A cache whose keys are `0, …, K - 1` in order holds at key `k < K` the
`k`th value of its value list. -/
@[trust_claim] theorem cacheRead_range {α : Type u} (cache : List (Nat × α))
    (keys : cache.map Prod.fst = List.range cache.length) (index : Nat)
    (bound : index < cache.length) :
    cacheRead cache index = .inl ((cache.map Prod.snd)[index]'(by simpa using bound)) := by
  simpa using cacheRead_range' cache 0 (keys.trans List.range_eq_range') index bound

/-! ### The cache-only chain -/

namespace MemoChain

variable {context : Ctx} {input : Type} {aux result state observed : Ty}
  (m : MemoChain context input aux result state observed)

/-- Run the chain with the cache and observe the state and the cache alone. -/
def cached (observeCached : Val (Carried state result :: context) observed) (ys : List input) :
    Code context .sfin observed :=
  Phrase.bind (left := .sfin) (right := .prob) (chainCode m.targetStep ys m.targetStart)
    (.ret observeCached)

variable {m}

theorem cached_interpretable {ys : List input} (ready : m.Ready ys)
    {observeCached : Val (Carried state result :: context) observed}
    (cachedI : Interpretable observeCached) : Interpretable (m.cached observeCached ys) :=
  ⟨chainCode_interpretable m.targetStep ys _ (targetStart_interpretable ready)
      (steps_interpretable ready), cachedI⟩

/-- When an invariant of state and cache holds from the start, survives every
step, and makes the observation read only cached keys, the chain observed
through the cache alone has the source's law. A step is asked to keep the
invariant only at a value its read can return: the cached value on a hit, any
value on a miss. -/
@[trust_claim] theorem memChain_observe (ys : List input) (ready : m.Ready ys)
    (observeCached : Val (Carried state result :: context) observed)
    (cachedI : Interpretable observeCached)
    (invariant : (space state).Carrier → Cache result → Prop)
    (start : ∀ x, SFinite.Concentrated (interpret m.start ready.start x) (invariant · []))
    (next : ∀ y (member : y ∈ ys) (v : (space result).Carrier)
      (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier) (c : Cache result)
      (x : (environment context).Carrier), invariant s c →
      (∀ held, cacheRead c ka.1 = .inl held → v = held) →
      SFinite.Concentrated (interpret (m.next y) (ready.next y member) (v, (ka, (s, x))))
        (invariant · (cacheStep c ka.1 v)))
    (observe : ∀ (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier)
      (t : (space (.arrow .nat result)).Carrier), invariant s c →
      interpret m.observe ready.observe (s, (overlay c t, x)) =
        interpret observeCached cachedI ((s, c), x)) :
    interpret (m.cached observeCached ys) (cached_interpretable ready cachedI) =
      interpret (m.source ys) (source_interpretable ready) := by
  -- Backward over the remaining inputs, at each state and cache satisfying the invariant.
  have runs : ∀ (ys : List input) (ready : m.Ready ys),
      (∀ y (member : y ∈ ys) (v : (space result).Carrier)
        (ka : (space (.product .nat aux)).Carrier) (s : (space state).Carrier) (c : Cache result)
        (x : (environment context).Carrier), invariant s c →
        (∀ held, cacheRead c ka.1 = .inl held → v = held) →
        SFinite.Concentrated (interpret (m.next y) (ready.next y member) (v, (ka, (s, x))))
          (invariant · (cacheStep c ka.1 v))) →
      (∀ (s : (space state).Carrier) (c : Cache result) (x : (environment context).Carrier)
        (t : (space (.arrow .nat result)).Carrier), invariant s c →
        interpret m.observe ready.observe (s, (overlay c t, x)) =
          interpret observeCached cachedI ((s, c), x)) →
      ∀ s c x, invariant s c →
        m.targetRun ready (Phrase.ret observeCached) cachedI ((s, c), x) =
          m.targetRun ready m.targetTail (targetTail_interpretable ready) ((s, c), x) := by
    intro ys
    induction ys with
    | nil =>
        intro ready _ observe s c x holds
        refine Eq.trans ?_ (m.targetTail_apply ready _ s c x).symm
        refine (Laws.embed_unit .prob _).trans ((SFinite.bind_probability_const
          (Laws.embed .prob (space (.arrow .nat result))
            (memValue .nat ready.firstOrder (interpret m.body ready.body) x))
          (SFinite.ofProbability_probability _) _).symm.trans (SFinite.bind_congr rfl fun t => ?_))
        exact congrArg (SFinite.pure _) (observe s c x t holds).symm
    | cons y ys induction =>
        intro ready next observe s c x holds
        obtain ⟨cachedKernel, cachedRun, cachedSpec⟩ :=
          m.targetRun_cons ready (Phrase.ret observeCached) cachedI s c x
        obtain ⟨kernel, run, spec⟩ :=
          m.targetRun_cons ready m.targetTail (targetTail_interpretable ready) s c x
        have rest := induction ready.tail (fun z member => next z (List.Mem.tail _ member)) observe
        rw [cachedRun, run]
        refine SFinite.bind_congr rfl fun ka => ?_
        cases read : cacheRead c ka.1 with
        | inl held =>
            rw [(cachedSpec ka).1 held read, (spec ka).1 held read]
            exact next y (List.Mem.head _) held ka s c x holds
              (fun other hit => Sum.inl.inj (read.symm.trans hit)) _ _ fun point kept =>
                rest point c x (cacheStep_hit held read ▸ kept)
        | inr unit =>
            cases unit
            obtain ⟨cachedDrawn, cachedEq, cachedDrawnSpec⟩ := (cachedSpec ka).2 read
            obtain ⟨drawn, drawnEq, drawnSpec⟩ := (spec ka).2 read
            rw [cachedEq, drawnEq]
            refine SFinite.bind_congr rfl fun v => ?_
            rw [cachedDrawnSpec v, drawnSpec v]
            exact next y (List.Mem.head _) v ka s c x holds
              (fun other hit => absurd (hit.symm.trans read) Sum.inl_ne_inr) _ _ fun point kept =>
                rest point (c ++ ([(ka.1, v)] : Cache result)) x (cacheStep_miss v read ▸ kept)
  refine Eq.trans (Hom.ext fun x => ?_) (memChain_law ys ready)
  refine (chain_embed m.targetStep (Phrase.ret observeCached) cachedI ys (steps_interpretable ready)
    m.targetStart (targetStart_interpretable ready) x (cached_interpretable ready cachedI)).trans
    (Eq.trans ?_ (chain_embed m.targetStep m.targetTail (targetTail_interpretable ready) ys
      (steps_interpretable ready) m.targetStart (targetStart_interpretable ready) x
      (target_interpretable ready)).symm)
  rw [m.targetStart_bind ready x, m.targetStart_bind ready x]
  exact start x _ _ fun point holds => runs ys ready next observe point [] x holds

end MemoChain

end RePPL.Ch.HigherOrder
