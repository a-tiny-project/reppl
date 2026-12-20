module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Recursive.Model

@[expose] public section

set_option autoImplicit false

/-!
# The residual of a recursive table is a recursive table

A body clamped at a store returns the value of a key the store holds and draws
any other key as the body does (`clampedBody`). The recursive table of that
clamped body is the table's residual at the store (`residualAt_eq_memRec`), so
the law of a partly drawn table is the meaning of code beside its store.
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Translate FirstOrder.MemoCache

attribute [local instance] Classical.propDecidable

variable {base : Ctx} {key result rankTy : Ty} (keyed : Key key) (output : Syntax.FirstOrder result)

/-- A body's variables beside a store, under a miss. -/
def underStore : Syntax.Binding.Renaming (key :: Masked key result :: base)
    (.unit :: key :: Masked key result :: Store key result :: base) :=
  Syntax.Binding.Renaming.extend
    (Syntax.Binding.Renaming.extend (fun boundVar => .tail (.tail (.tail (.tail boundVar))))
      (.tail (.tail .head)))
    (.tail .head)

/-- A body clamped at a store: a held key returns its value, and any other
key is drawn as the body draws it. -/
def clampedBody (body : Code (key :: Masked key result :: base) .prob result) :
    Code (key :: Masked key result :: Store key result :: base) .prob result :=
  ch% store, again, request ⊢
    match Keyed.lookupAt keyed request store with
    | inl value => pure value
    | inr _ => body.rename underStore

theorem clampedBody_safe {body : Code (key :: Masked key result :: base) .prob result}
    (bodySafe : Safe body Measure.Set.univ) : Safe (clampedBody keyed body) Measure.Set.univ :=
  Safe.sumCases (Cache.Keyed.lookupAt_safe keyed (Safe.var _) (Safe.var _))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename body underStore bodySafe))

theorem clampedBody_apply {body : Code (key :: Masked key result :: base) .prob result}
    (bodySafe : Safe body Measure.Set.univ) (point : (Space.Types.space key).Carrier)
    (lower : (Space.Types.space (Masked key result)).Carrier)
    (store : (Space.Types.space (Store key result)).Carrier)
    (input : (Space.Types.environment base).Carrier) :
    Safe.Meaning.meaning (clampedBody keyed body) (clampedBody_safe keyed bodySafe)
        (point, lower, store, input) =
      Sum.elim (fun held => QuasiBorel.Probability.pure (Space.Types.space result) held)
        (fun _ => Safe.Meaning.meaning body bodySafe (point, lower, input))
        (Keyed.cacheRead (entries store) point) := by
  show Safe.Meaning.meaning (Phrase.sumCases (Keyed.lookupAt keyed (.var .head) (.var (.tail (.tail .head))))
    (.ret (.var .head)) (body.rename underStore)) (clampedBody_safe keyed bodySafe) (point, lower, store, input) = _
  rw [Safe.Meaning.sumCases_everywhere _ _ _ (clampedBody_safe keyed bodySafe)
      (Cache.Keyed.lookupAt_safe keyed (Safe.var _) (Safe.var _)) (Safe.ret (Safe.var _))
      (Safe.rename body underStore bodySafe), Space.Operations.sumCases_apply,
    Cache.Keyed.lookupAt_apply keyed _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  have read : Keyed.cacheRead (FirstOrder.List.decode (element := .product key result)
      (Space.Types.lookup (.tail (.tail .head) : Var (key :: Masked key result :: Store key result :: base)
        (Store key result)) (point, lower, store, input)))
      (Space.Types.lookup (.head : Var (key :: Masked key result :: Store key result :: base) key)
        (point, lower, store, input)) = Keyed.cacheRead (entries store) point := rfl
  rw [read]
  cases Keyed.cacheRead (entries store) point with
  | inl held =>
      exact (Safe.Rules.ret_everywhere_of _ _ (Safe.var _) _).trans
        (congrArg (QuasiBorel.Probability.pure _) (Safe.Values.var_apply _ _ _))
  | inr miss =>
      exact Safe.Meaning.rename_at body bodySafe underStore _ _ _ fun
        | .head => rfl
        | .tail .head => rfl
        | .tail (.tail _) => rfl

variable (order : RankType rankTy) (rank : Val [key] rankTy)

include output in
theorem clamped_safe {body : Code (key :: Masked key result :: base) .prob result}
    (rankPure : Pure rank) (bodySafe : Safe body Measure.Set.univ) :
    Safe (.memRec keyed order rank (clampedBody keyed body)) Measure.Set.univ :=
  Safe.memRecOn keyed order rankPure output
    (Safe.safe_restrict _ (fun _ _ => trivial) (clampedBody_safe keyed bodySafe))

/-- The table's law given a store is the meaning of the clamped body's table. -/
theorem residualAt_eq_memRec {body : Code (key :: Masked key result :: base) .prob result}
    (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (.memRec keyed order rank (clampedBody keyed body)) Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier)
    (store : (Space.Types.space (Store key result)).Carrier) :
    residualAt keyed output order rank bodySafe input store =
      Safe.Meaning.meaning (.memRec keyed order rank (clampedBody keyed body)) safe (store, input) := by
  refine Eq.trans ?_ (Safe.Values.memRec_apply keyed output order rank (clampedBody keyed body) safe
    (clampedBody_safe keyed bodySafe) (store, input)).symm
  refine Space.RecursiveMemo.residual_eq_value keyed output (order.order Carrier.Base.base)
    (fun point => rank.evalV Carrier.Base.base (point, ())) (Safe.Meaning.meaning body bodySafe)
    (Safe.Meaning.meaning (clampedBody keyed body) (clampedBody_safe keyed bodySafe))
    input (store, input) (clamp keyed store) (fun point lower free => ?_) (fun point lower value fixed => ?_)
  · rw [clamp_apply] at free
    rw [clampedBody_apply keyed bodySafe]
    cases read : Keyed.cacheRead (entries store) point with
    | inl held => rw [read] at free; cases free
    | inr miss => rfl
  · rw [clamp_apply] at fixed
    rw [clampedBody_apply keyed bodySafe]
    cases read : Keyed.cacheRead (entries store) point with
    | inl held => rw [read] at fixed; cases fixed; rfl
    | inr miss => rw [read] at fixed; cases fixed

end RePPL.Ch.Meaning.Memo.Recursive
