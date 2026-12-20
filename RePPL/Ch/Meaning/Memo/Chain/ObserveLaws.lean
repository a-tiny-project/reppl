module

public import RePPL.Ch.Meaning.Memo.Chain.Observe
public import RePPL.Ch.Meaning.Memo.Chain.Laws
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The cache-only observation of a memo chain, on global meanings

`MemoChain.memChain_law` leaves a memo table drawn after the chain,
because its observation may read the table at any key. `MemoChain.cached` draws
no table: it runs the chain with the keyed cache and observes the state and
the cache. `MemoChain.memChain_observe` proves that it has the source's
global meaning when an invariant of state and cache holds at the start,
survives every step, and makes the observation read the table only at cached
keys.

The invariant is any predicate. A step preserves it when the step's law is
concentrated on the states that satisfy it, in the sense of
`SFinite.Concentrated`, so the predicate needs no measurability. A table read
through a cache with distinct keys returns, at its keys in order, its values
in order (`overlay_keys`).
-/

namespace RePPL.Ch.Meaning.Memo.Chain.ObserveLaws

open Probability Probability.QuasiBorel

/-- A table read through a cache with distinct keys returns, at the cache's
keys in order, the cache's values in order. -/
@[trust_claim] theorem overlay_keys {result : Syntax.Type.Ty}
    {cache : FirstOrder.MemoCache.Cache result} (nodup : (cache.map Prod.fst).Nodup)
    (table : (Space.Types.space (.arrow .nat result)).Carrier) :
    (cache.map Prod.fst).map (fun key => Cache.overlay cache table key) = cache.map Prod.snd := by
  rw [List.map_map]
  refine List.map_congr_left fun entry member => ?_
  show Cache.overlay cache table entry.1 = entry.2
  exact (Cache.overlay_apply cache table entry.1).trans
    (congrArg (Sum.elim id fun _ => table entry.1) (Observe.cacheRead_mem nodup member))

namespace MemoChain

variable {context : Syntax.Core.Ctx} {input : Type} {aux result state observed : Syntax.Type.Ty}
  {m : MemoChain context input aux result state observed}

theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.cached_safe {ys : List input}
    (ready : MemoChain.Ready m ys)
    {observeCached : Syntax.Core.Val (Carried state result :: context) observed}
    (cachedSafe : Safe observeCached Measure.Set.univ) :
    Safe (m.cached observeCached ys) Measure.Set.univ :=
  Safe.bind (MemoChain.targetChain_safe ready) (Safe.ret cachedSafe)

/-- When an invariant of state and cache holds from the start, survives every
step, and makes the observation read only cached keys, the chain observed
through the cache alone has the source's global meaning. A step is asked to
keep the invariant only at a value its read can return: the cached value on a
hit, any value on a miss. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.memChain_observe
    (ys : List input) (ready : MemoChain.Ready m ys)
    (observeCached : Syntax.Core.Val (Carried state result :: context) observed)
    (cachedSafe : Safe observeCached Measure.Set.univ)
    (invariant : (Space.Types.space state).Carrier → FirstOrder.MemoCache.Cache result → Prop)
    (start : ∀ x,
      SFinite.Concentrated (Safe.Meaning.meaning m.start ready.start x) (invariant · []))
    (next : ∀ y (member : y ∈ ys) (v : (Space.Types.space result).Carrier)
      (ka : (Space.Types.space (.product .nat aux)).Carrier) (s : (Space.Types.space state).Carrier)
      (c : FirstOrder.MemoCache.Cache result) (x : (Space.Types.environment context).Carrier),
      invariant s c →
        (∀ held, FirstOrder.MemoCache.cacheRead c ka.1 = .inl held → v = held) →
        SFinite.Concentrated
          (Safe.Meaning.meaning (m.next y) (ready.next y member) (v, (ka, (s, x))))
          (invariant · (FirstOrder.MemoCache.cacheStep c ka.1 v)))
    (observe : ∀ (s : (Space.Types.space state).Carrier) (c : FirstOrder.MemoCache.Cache result)
      (x : (Space.Types.environment context).Carrier)
      (t : (Space.Types.space (.arrow .nat result)).Carrier),
      invariant s c →
        Safe.Meaning.meaning m.observe ready.observe (s, (Cache.overlay c t, x)) =
          Safe.Meaning.meaning observeCached cachedSafe
            ((s, FirstOrder.List.encode (element := .product .nat result) c), x)) :
    Safe.Meaning.meaning (m.cached observeCached ys) (MemoChain.cached_safe ready cachedSafe) =
      Safe.Meaning.meaning (m.source ys) (MemoChain.source_safe ready) := by
  -- Backward over the remaining inputs, at each state and cache satisfying the invariant.
  have runs : ∀ (ys : List input) (ready : MemoChain.Ready m ys),
      (∀ y (member : y ∈ ys) (v : (Space.Types.space result).Carrier)
          (ka : (Space.Types.space (.product .nat aux)).Carrier)
          (s : (Space.Types.space state).Carrier) (c : FirstOrder.MemoCache.Cache result)
          (x : (Space.Types.environment context).Carrier),
          invariant s c →
            (∀ held, FirstOrder.MemoCache.cacheRead c ka.1 = .inl held → v = held) →
            SFinite.Concentrated
              (Safe.Meaning.meaning (m.next y) (ready.next y member) (v, (ka, (s, x))))
              (invariant · (FirstOrder.MemoCache.cacheStep c ka.1 v))) →
        (∀ (s : (Space.Types.space state).Carrier) (c : FirstOrder.MemoCache.Cache result)
          (x : (Space.Types.environment context).Carrier)
          (t : (Space.Types.space (.arrow .nat result)).Carrier),
          invariant s c →
            Safe.Meaning.meaning m.observe ready.observe (s, (Cache.overlay c t, x)) =
              Safe.Meaning.meaning observeCached cachedSafe
                ((s, FirstOrder.List.encode (element := .product .nat result) c), x)) →
        ∀ s c x,
          invariant s c →
            MemoChain.targetRun ready (Syntax.Core.Phrase.ret observeCached) (Safe.ret cachedSafe)
                ((s, FirstOrder.List.encode (element := .product .nat result) c), x) =
              MemoChain.targetRun ready m.targetTail (MemoChain.targetTail_safe ready)
                ((s, FirstOrder.List.encode (element := .product .nat result) c), x) := by
    intro ys
    induction ys with
    | nil =>
        intro ready _ observe s c x holds
        refine Eq.trans ?_ (MemoChain.targetTail_apply ready s c x).symm
        refine (congrArg (Space.Monad.Laws.embed .prob (Space.Types.space observed))
            (Fold.Laws.ret_everywhere _ _ _)).trans
          ?_
        refine (Space.Laws.embed_unit .prob _).trans
          ((SFinite.bind_probability_const
              (Space.Monad.Laws.embed .prob (Space.Types.space (.arrow .nat result))
                (Space.Countable.memValue .nat ready.firstOrder
                  (Safe.Meaning.meaning m.body ready.body) x))
              (SFinite.ofProbability_probability _) _).symm.trans
            (SFinite.bind_congr rfl fun t => ?_))
        exact congrArg (SFinite.pure _) (observe s c x t holds).symm
    | cons y ys induction =>
        intro ready next observe s c x holds
        obtain ⟨cachedKernel, cachedRun, cachedSpec⟩ :=
          MemoChain.targetRun_cons ready (Syntax.Core.Phrase.ret observeCached) (Safe.ret cachedSafe) s c x
        obtain ⟨kernel, run, spec⟩ :=
          MemoChain.targetRun_cons ready m.targetTail (MemoChain.targetTail_safe ready) s c x
        have rest := induction ready.tail (fun z member => next z (List.Mem.tail _ member)) observe
        rw [cachedRun, run]
        refine SFinite.bind_congr rfl fun ka => ?_
        cases read : FirstOrder.MemoCache.cacheRead c ka.1 with
        | inl held =>
            rw [(cachedSpec ka).1 held read, (spec ka).1 held read]
            exact next y (List.Mem.head _) held ka s c x holds
              (fun other hit => Sum.inl.inj (read.symm.trans hit)) _ _ fun point kept =>
                rest point c x (FirstOrder.MemoCache.cacheStep_hit held read ▸ kept)
        | inr empty =>
            cases empty
            obtain ⟨cachedDrawn, cachedEq, cachedDrawnSpec⟩ := (cachedSpec ka).2 read
            obtain ⟨drawn, drawnEq, drawnSpec⟩ := (spec ka).2 read
            rw [cachedEq, drawnEq]
            refine SFinite.bind_congr rfl fun v => ?_
            rw [cachedDrawnSpec v, drawnSpec v]
            exact next y (List.Mem.head _) v ka s c x holds
              (fun other hit => absurd (hit.symm.trans read) Sum.inl_ne_inr) _ _ fun point kept =>
                rest point (c ++ ([(ka.1, v)] : FirstOrder.MemoCache.Cache result)) x
                  (FirstOrder.MemoCache.cacheStep_miss v read ▸ kept)
  refine Eq.trans (Hom.ext fun x => ?_) (MemoChain.memChain_law ys ready)
  refine (Cache.chain_embed m.targetStep (Syntax.Core.Phrase.ret observeCached)
      (Safe.ret cachedSafe) ys (MemoChain.steps_safe ready) m.targetStart
      (MemoChain.targetStart_safe ready) (MemoChain.targetChain_safe ready) x
      (MemoChain.cached_safe ready cachedSafe)).trans
    (Eq.trans ?_
      (Cache.chain_embed m.targetStep m.targetTail (MemoChain.targetTail_safe ready) ys
        (MemoChain.steps_safe ready) m.targetStart (MemoChain.targetStart_safe ready)
        (MemoChain.targetChain_safe ready) x (MemoChain.target_safe ready)).symm)
  rw [MemoChain.targetStart_bind ready x, MemoChain.targetStart_bind ready x]
  exact start x _ _ fun point holds => runs ys ready next observe point [] x holds

end MemoChain

end RePPL.Ch.Meaning.Memo.Chain.ObserveLaws
