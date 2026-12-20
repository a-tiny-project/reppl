module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Called
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.RecursiveFlat
public import RePPL.Ch.Meaning.Space.RecursiveMemo

@[expose] public section

set_option autoImplicit false

/-!
# A recursive memo table carried as a store

A `mem rec` table is carried as a keyed store of the entries drawn so far.
Read as a masked table (`clamp`), a store shows the keys it holds and hides
the rest. Given a store, the table's law is the residual of that clamp
(`residualAt`): held keys keep their values and the rest are drawn as the
recursive body draws them. The store-passing translation's model of the table
(`model`) is that residual. Stores grow by extension, and at the empty store
the residual is the meaning of `memRec` (`residualAt_empty`).

The body of a recursive table runs at a key beside a fetch, and reads its
masked table by calling the fetch (`bodyModel`, an instance of
`Typed.Called.model`). What it reads, given a store, is the residual masked
below its key (`bodyRealize`), and its calls grow the store only below its key
(`belowWorld`). Its reads are sound wherever the fetch simulates the masked
table (`bodyReads`).
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Translate FirstOrder.MemoCache

attribute [local instance] Classical.propDecidable

/-- The store of a recursive table: a memo table's store. -/
abbrev Store (key result : Ty) : Ty := Translate.Store key result

/-- A table masked to some of its keys. -/
abbrev Masked (key result : Ty) : Ty := .arrow key (.sum .unit result)

/-- What the translation of a recursive table carries. -/
abbrev carried (key result : Ty) : Carried := Carried.memo key result

variable {base : Ctx} {key result rankTy : Ty} (keyed : Key key)
  (output : Syntax.FirstOrder result)

/-- A store read as a masked table: a held key shows its value. -/
def clampCode : Val [Store key result] (Masked key result) :=
  ch% cache ⊢ fun key =>
    match Keyed.lookupAt keyed key cache with
    | inl value => inr value
    | inr _ => inl ()

theorem clampCode_safe : Safe (clampCode (result := result) keyed) Measure.Set.univ :=
  Safe.lam (Safe.valueSumCases (Cache.Keyed.lookupAt_safe keyed (Safe.var _) (Safe.var _))
    (Safe.inr (Safe.var _)) (Safe.inl Safe.unit))

/-- The masked table a store shows. -/
noncomputable def clamp : Hom (Space.Types.space (Store key result))
    (Space.Types.space (Masked key result)) :=
  Hom.comp (Safe.Meaning.meaning (clampCode keyed) (clampCode_safe keyed))
    (Space.pair (Hom.identity _) (Hom.constant _ _ ()))

/-- The entries a store holds. -/
noncomputable def entries (store : (Space.Types.space (Store key result)).Carrier) :
    List ((Space.Types.space key).Carrier × (Space.Types.space result).Carrier) :=
  FirstOrder.List.decode (element := .product key result) store

theorem clamp_apply (store : (Space.Types.space (Store key result)).Carrier)
    (point : (Space.Types.space key).Carrier) :
    clamp keyed store point =
      Sum.elim (fun held => Sum.inr held) (fun _ => Sum.inl ())
        (Keyed.cacheRead (entries store) point) := by
  show Safe.Meaning.meaning (.lam (.valueSumCases
      (Keyed.lookupAt keyed (.var .head) (.var (.tail .head)))
      (.inr (.var .head)) (.inl .unit))) (clampCode_safe keyed) (store, ()) point = _
  rw [Safe.Values.lam_apply _ (clampCode_safe keyed)
      (Safe.valueSumCases (Cache.Keyed.lookupAt_safe keyed (Safe.var _) (Safe.var _))
        (Safe.inr (Safe.var _)) (Safe.inl Safe.unit)) (store, ()) point,
    Safe.Values.valueSumCases_apply _ _ _ _
      (Cache.Keyed.lookupAt_safe keyed (Safe.var _) (Safe.var _))
      (Safe.inr (Safe.var _)) (Safe.inl Safe.unit), Space.Operations.sumCases_apply,
    Cache.Keyed.lookupAt_apply keyed _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  have read : Keyed.cacheRead (FirstOrder.List.decode (element := .product key result)
      (Space.Types.lookup (.tail .head : Var [key, Store key result] (Store key result)) (point, store, ())))
      (Space.Types.lookup (.head : Var [key, Store key result] key) (point, store, ())) =
      Keyed.cacheRead (entries store) point := rfl
  rw [read]
  cases Keyed.cacheRead (entries store) point with
  | inl held => exact (Safe.Rules.inr_apply _ _ (Safe.var _) _).trans (congrArg Sum.inr (Safe.Values.var_apply _ _ _))
  | inr _ => exact (Safe.Rules.inl_apply _ _ Safe.unit _).trans (congrArg Sum.inl (Safe.Rules.unit_apply _ _))

theorem clamp_empty :
    clamp (result := result) keyed (FirstOrder.List.encode (element := .product key result) []) =
      Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)) fun _ => Sum.inl () := by
  refine Hom.ext fun point => ?_
  rw [clamp_apply]
  unfold entries
  rw [FirstOrder.List.decode_encode]
  rfl

/-- An entry put before a store shows at its key and leaves the rest as it was. -/
theorem clamp_cons (store : (Space.Types.space (Store key result)).Carrier)
    (at_ : (Space.Types.space key).Carrier) (value : (Space.Types.space result).Carrier)
    (point : (Space.Types.space key).Carrier) :
    clamp keyed (FirstOrder.List.encode (element := .product key result) ((at_, value) :: entries store)) point =
      if point = at_ then Sum.inr value else clamp keyed store point := by
  rw [clamp_apply, clamp_apply]
  unfold entries
  rw [FirstOrder.List.decode_encode]
  show Sum.elim _ _ (if point = at_ then Sum.inl value
    else Keyed.cacheRead (FirstOrder.List.decode (element := .product key result) store) point) = _
  by_cases same : point = at_
  · rw [ite_eq_left same, ite_eq_left same]
    rfl
  · rw [ite_eq_right same, ite_eq_right same]
    rfl

/-- An entry a store already holds, put before it, shows the same masked table. -/
theorem clamp_held (store : (Space.Types.space (Store key result)).Carrier)
    (at_ : (Space.Types.space key).Carrier) (value : (Space.Types.space result).Carrier)
    (held : Keyed.cacheRead (entries store) at_ = Sum.inl value) :
    clamp keyed (FirstOrder.List.encode (element := .product key result) ((at_, value) :: entries store)) =
      clamp keyed store := by
  refine Hom.ext fun point => ?_
  by_cases same : point = at_
  · refine (clamp_cons keyed store at_ value point).trans ((ite_eq_left same).trans ?_)
    rw [same, clamp_apply, held]
    rfl
  · exact (clamp_cons keyed store at_ value point).trans (ite_eq_right same)

theorem toAtomic_clamp_cons (store : (Space.Types.space (Store key result)).Carrier)
    (at_ : (Space.Types.space key).Carrier) (value : (Space.Types.space result).Carrier) :
    Space.Comparison.toAtomic (.memo keyed (.sum .unit output))
        (clamp keyed (FirstOrder.List.encode (element := .product key result) ((at_, value) :: entries store))) =
      Measure.Kernel.Residual.pin (Space.Comparison.toAtomic keyed.firstOrder at_)
        (Space.Comparison.toAtomic output value)
        (Space.Comparison.toAtomic (.memo keyed (.sum .unit output)) (clamp keyed store)) := by
  funext point
  show Space.Comparison.toAtomic (.sum .unit output)
    (clamp keyed _ (Space.Comparison.ofAtomic keyed.firstOrder point)) = _
  by_cases same : point = Space.Comparison.toAtomic keyed.firstOrder at_
  · subst same
    have read : clamp keyed (FirstOrder.List.encode (element := .product key result) ((at_, value) :: entries store))
        (Space.Comparison.ofAtomic keyed.firstOrder (Space.Comparison.toAtomic keyed.firstOrder at_)) =
        Sum.inr value := by
      rw [Space.Comparison.ofAtomic_toAtomic]
      exact (clamp_cons keyed store at_ value at_).trans (ite_eq_left rfl)
    rw [read, Measure.Kernel.Residual.pin_same]
    rfl
  · have different : Space.Comparison.ofAtomic keyed.firstOrder point ≠ at_ := fun equal =>
      same (by rw [← equal, Space.Comparison.toAtomic_ofAtomic])
    have read : clamp keyed (FirstOrder.List.encode (element := .product key result) ((at_, value) :: entries store))
        (Space.Comparison.ofAtomic keyed.firstOrder point) =
        clamp keyed store (Space.Comparison.ofAtomic keyed.firstOrder point) :=
      (clamp_cons keyed store at_ value _).trans (ite_eq_right different)
    rw [read, Measure.Kernel.Residual.pin_other same]
    rfl

/-- Stores grow by extension. -/
def storeWorld : Simulate.World (Sound.StoreSpace (Store key result)) where
  le earlier later := Keyed.cacheExtends (entries earlier) (entries later)
  refl _ := Keyed.cacheExtends_refl _
  trans := Keyed.cacheExtends_trans

variable (order : RankType rankTy) (rank : Val [key] rankTy)
  {body : Code (key :: Masked key result :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)

/-- The table's law given a store, at an outer environment: the residual of
the store's clamp. -/
noncomputable def residualAt (input : (Space.Types.environment base).Carrier) :
    Hom (Space.Types.space (Store key result))
      (Space.Monad.laws .prob (Space.Types.space (.arrow key result))) :=
  Hom.comp (Space.RecursiveMemo.residual keyed output (order.order Carrier.Base.base)
      (fun point => rank.evalV Carrier.Base.base (point, ())) (Safe.Meaning.meaning body bodySafe))
    (Space.pair (Hom.constant _ _ input) (clamp keyed))

/-- With nothing stored, the table's law is the meaning of `memRec`. -/
theorem residualAt_empty (safe : Safe (.memRec keyed order rank body) Measure.Set.univ)
    (input : (Space.Types.environment base).Carrier) :
    residualAt keyed output order rank bodySafe input
        (FirstOrder.List.encode (element := .product key result) []) =
      Safe.Meaning.meaning (.memRec keyed order rank body) safe input := by
  rw [Safe.Values.memRec_apply keyed output order rank body safe bodySafe]
  show Space.RecursiveMemo.residual keyed output _ _ _
      (input, clamp keyed (FirstOrder.List.encode (element := .product key result) [])) = _
  rw [clamp_empty keyed output, Space.RecursiveMemo.residual_free]

/-- The store-passing model of a recursive table: its residual given the store. -/
noncomputable def model : Typed.Model (carried key result) base where
  realize input := Hom.comp (Space.Monad.Laws.embed .prob _)
    (residualAt keyed output order rank bodySafe input)
  world _ := storeWorld
  admits _ := True

/-- What a fetch of a recursive table does: answer a key with its value, or
with nothing, and return the store it leaves. -/
abbrev Fetch (key result : Ty) : Ty := Evaluation.Arrow (Store key result) .reads key (.sum .unit result)

/-- What the translation of a recursive body carries: the masked table it reads. -/
abbrev bodyCarried (key result : Ty) : Carried := ⟨key, .sum .unit result, Store key result⟩

/-- Where a recursive body runs: at its key, beside the fetch, in the outer environment. -/
abbrev bodyBase (base : Ctx) (key result : Ty) : Ctx := key :: Fetch key result :: base

/-- A key on its measurable carrier. -/
noncomputable def keyPoint (point : (Space.Types.space key).Carrier) : key.denote Carrier.Base.base :=
  Space.Comparison.toAtomic keyed.firstOrder point

/-- The rank of a key. -/
noncomputable def rankOf (point : key.denote Carrier.Base.base) : rankTy.denote Carrier.Base.base :=
  rank.evalV Carrier.Base.base (point, ())

/-- A table masked to the keys ranked below a bound. -/
noncomputable def lower (bound : key.denote Carrier.Base.base) :
    Hom (Space.Types.space (.arrow key result)) (Space.Types.space (Masked key result)) :=
  Hom.comp (Space.Comparison.ofAtomic (.memo keyed (.sum .unit output)))
    (Hom.comp (Hom.ofMeasurable (source := Measure.Real.borel)
        (Measure.Kernel.lowerTable_measurable (target := output.space)
          (order.order Carrier.Base.base) (rankOf rank) (rankOf rank bound)))
      (Space.Comparison.toAtomic (.memo keyed output)))

/-- Stores that grow only below a bound: an entry ranked at or above it stays as it was. -/
def belowWorld (bound : (Space.Types.space key).Carrier) :
    Simulate.World (Sound.StoreSpace (Store key result)) where
  le earlier later := Keyed.cacheExtends (entries earlier) (entries later) ∧
    ∀ point, ¬ (order.order Carrier.Base.base).lt (rankOf rank (keyPoint keyed point))
        (rankOf rank (keyPoint keyed bound)) →
      Keyed.cacheRead (entries later) point = Keyed.cacheRead (entries earlier) point
  refl _ := ⟨Keyed.cacheExtends_refl _, fun _ _ => rfl⟩
  trans first second := ⟨Keyed.cacheExtends_trans first.1 second.1, fun point above =>
    (second.2 point above).trans (first.2 point above)⟩

/-- What a recursive body at a key reads, given a store: the table's residual
at the store, masked below the key. -/
noncomputable def bodyRealize (input : (Space.Types.environment (bodyBase base key result)).Carrier) :
    Hom (Sound.StoreSpace (Store key result)) (SFinite.object (Sound.TableSpace (bodyCarried key result))) :=
  Hom.comp (Space.Monad.Laws.embed .prob _)
    (Hom.comp (Probability.map (lower keyed output order rank (keyPoint keyed input.1)))
      (residualAt keyed output order rank bodySafe input.2.2))

/-- The store-passing model of a recursive body: it reads its masked table
through the fetch beside it. -/
noncomputable def bodyModel : Typed.Model (bodyCarried key result) (bodyBase base key result) :=
  Typed.Called.model (.tail .head) (bodyRealize keyed output order rank bodySafe)
    (fun input => belowWorld keyed order rank input.1)

theorem bodyReads :
    Typed.Reads (bodyModel keyed output order rank bodySafe) (Typed.Called.reader (.tail .head)) :=
  Typed.Called.reads _ _ _

end RePPL.Ch.Meaning.Memo.Recursive
