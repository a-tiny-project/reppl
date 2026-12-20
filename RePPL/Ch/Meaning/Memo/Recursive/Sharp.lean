module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Recursive.Model
public import RePPL.Ch.Meaning.Memo.Recursive.Guard

@[expose] public section

set_option autoImplicit false

/-!
# A recursive body as the step of its ranked fetch

The translated body of a recursive table reads its masked table by calling a
fetch (`Fetch key result`). Its fetch is a `Code.rankFix` over `(key, Store)`,
ranked by the key's rank (`fetchRank`), whose recursive handle (`Again`) returns
`Sum.inl ()` above or at the current rank and `Sum.inr (value, store)` strictly
below it.

On a cache miss, `fetchStep` adapts `Again` into a `Fetch` (`maskedFetch`),
keeping the argument store when `Again` masks the key and forwarding `(Sum.inr
value, store)` when `Again` answers, and runs `step` in `missContext`. Because
`rankFix` places no syntactic restriction on its handle, `Sharpens` reduces to
the context swap (`missSwap`): `code.rename swap = step`.
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Syntax.Core Syntax.Type Syntax.Binding

/-- The state of a fetch: the key and the store. -/
abbrev FetchState (key result : Ty) : Ty := .product key (Store key result)

/-- The closed rank of a fetch state: the key's rank read at the state's first
component. -/
def fetchRank {key result rankTy : Ty} (rank : Val [key] rankTy) :
    Val [FetchState key result] rankTy := rankAt rank (ch% state ⊢ state.1)

/-- The masked recursive handle of a ranked fetch. -/
abbrev Again (key result : Ty) : Ty :=
  .arrow (FetchState key result) (.thunk .prob (.sum .unit (.product result (Store key result))))

/-- Adapt the `rankFix` handle into a store-passing `Fetch`: a masked call
returns `(Sum.inl (), store)`, and an answered call returns `(Sum.inr value,
store')`. -/
def maskedFetch {context : Ctx} {key result : Ty} (again : Var context (Again key result)) :
    Val context (Fetch key result) :=
  Translate.maskedReader (store := Store key result) (state := key) (answer := result) (.var again)

/-- Where a translated body runs inside the fetch's step on a miss: the store,
the key, and the adapted fetch bound above the miss unit, the state, and `Again`. -/
abbrev missContext (base : Ctx) (key result : Ty) : Ctx :=
  Store key result :: key :: Fetch key result :: .unit :: FetchState key result :: Again key result :: base

/-- The context swap from the translated body's context into `missContext`. -/
def missSwap {base : Ctx} {key result : Ty} :
    Renaming (Store key result :: key :: Fetch key result :: base) (missContext base key result) :=
  Renaming.lift
    (Renaming.lift
      (Renaming.lift
        (fun {_} boundVar => .tail (.tail (.tail boundVar)))))

/-- A translated recursive body placed into its fetch step's context by the
swap renaming. -/
def Sharpens {source target : Ctx} (swap : Renaming source target)
    {grade : Grade} {ty : Ty} (code : Code source grade ty) (step : Code target grade ty) : Prop :=
  code.rename swap = step

/-- The fetch's step on a state: a held key returns its value; a missing key
binds the adapted fetch, key, and store, runs the step, and appends the drawn
entry. -/
def fetchStep {base : Ctx} {key result : Ty} (keyed : Key key)
    (step : Code (missContext base key result) .prob (.product result (Store key result))) :
    Code (FetchState key result :: Again key result :: base) .prob (.product result (Store key result)) :=
  ch% again, request ⊢
    match FirstOrder.MemoCache.Keyed.lookupAt keyed request.1 request.2 with
    | inl value => pure (value, request.2)
    | inr _ => do
      let fetch := Translate.maskedReader again
      let key := request.1
      let cache := request.2
      let drawn ← step
      return (drawn.1, FirstOrder.MemoCache.appendAt drawn.2 (key, drawn.1))

end RePPL.Ch.Meaning.Memo.Recursive
