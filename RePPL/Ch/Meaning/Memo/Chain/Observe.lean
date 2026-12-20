module
import RePPL.Ch.Surface

public import RePPL.Ch.Meaning.Memo.Chain
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The cache-only observation of a memo chain

`MemoChain.cached` draws no table: it runs the chain with the keyed cache and
observes the state and the cache. `MemoChain.memChain_observe` proves
that it has the source's law when an invariant of state and cache holds at the
start, survives every step, and makes the observation read the table only at
cached keys.

A cache with distinct keys holds each entry's value at the entry's key
(`cacheRead_mem`). When the keys are `0, …, K - 1` in order, the value at key
`k` is the `k`th value (`cacheRead_range`).
-/

namespace RePPL.Ch.Meaning.Memo.Chain.Observe

open Probability Probability.QuasiBorel

universe u

/-! ### A cache read at its own keys -/

/-- A cache with distinct keys holds each entry's value at the entry's key. -/
@[trust_claim] theorem cacheRead_mem {α : Type u} {entry : Nat × α} :
    ∀ {cache : List (Nat × α)},
      (cache.map Prod.fst).Nodup →
        entry ∈ cache →
        FirstOrder.MemoCache.cacheRead cache entry.1 = .inl entry.2
  | [], _, member => by cases member
  | head :: cache, nodup, member => by
      have parts : head.1 ∉ cache.map Prod.fst ∧ (cache.map Prod.fst).Nodup :=
        List.nodup_cons.mp nodup
      show (if entry.1 = head.1 then Sum.inl head.2
        else FirstOrder.MemoCache.cacheRead cache entry.1) = _
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact ite_eq_left rfl
      · have different : entry.1 ≠ head.1 := fun same =>
          parts.1 (List.mem_map.mpr ⟨entry, later, same⟩)
        rw [ite_eq_right different]
        exact cacheRead_mem parts.2 later

theorem cacheRead_range' {α : Type u} :
    ∀ (cache : List (Nat × α)) (first : Nat),
      cache.map Prod.fst = List.range' first cache.length →
        ∀ (index : Nat) (bound : index < cache.length),
          FirstOrder.MemoCache.cacheRead cache (first + index) =
            .inl ((cache.map Prod.snd)[index]'(by simpa using bound))
  | [], _, _, _, bound => absurd bound (Nat.not_lt_zero _)
  | entry :: cache, first, keys, index, bound => by
      have head : entry.1 = first := (List.cons.inj keys).1
      have tail : cache.map Prod.fst = List.range' (first + 1) cache.length :=
        (List.cons.inj keys).2
      show (if first + index = entry.1 then Sum.inl entry.2
        else FirstOrder.MemoCache.cacheRead cache (first + index)) = _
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
    FirstOrder.MemoCache.cacheRead cache index =
      .inl ((cache.map Prod.snd)[index]'(by simpa using bound)) := by
  simpa using cacheRead_range' cache 0 (keys.trans List.range_eq_range') index bound

/-! ### The cache-only chain -/

namespace MemoChain

variable {context : Syntax.Core.Ctx} {input : Type} {aux result state observed : Syntax.Type.Ty}
  (m : MemoChain context input aux result state observed)

/-- Run the chain with the cache and observe the state and the cache alone. -/
def _root_.RePPL.Ch.Meaning.Memo.Chain.MemoChain.cached
    (observeCached : Syntax.Core.Val (Carried state result :: context) observed) (ys : List input) :
    Syntax.Core.Code context .sfin observed :=
  let chain := FirstOrder.MemoCache.chainCode m.targetStep ys m.targetStart
  ch% do
    let carried ← chain
    return observeCached

end MemoChain

end RePPL.Ch.Meaning.Memo.Chain.Observe
