module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Sound

@[expose] public section

set_option autoImplicit false

/-!
# Reading a table by calling a fetch

A table can be carried by a fetch in the base environment: a store-passing
function that answers a key and returns the store it leaves. Its reader calls
the fetch (`reader`). A model of such a table is any law of the table given a
store, with a world of stores, and it admits an environment when the fetch
there simulates reading the table at every key (`ReadSquare`). Under that
admission the calls are sound reads (`reads`), so the translation of a program
that reads the table is sound whenever its fetch is.
-/

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Called

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

variable {carried : Carried} {base : Ctx}
  (fetch : Var base (Evaluation.Arrow carried.store .reads carried.key carried.answer))

/-- A read of the table calls the fetch. -/
def reader : Reader carried base := fun hole key =>
  Evaluation.call .reads (.var (hole.lower fetch)) key

/-- Reading a table at a key. -/
noncomputable def readingAt (point : (Space.Types.space carried.key).Carrier) :
    Hom (Sound.TableSpace carried) (Space.Types.space carried.answer) :=
  Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ point))

/-- The fetch at a key, as a store-passing law. -/
noncomputable def fetchingAt (input : (Space.Types.environment base).Carrier)
    (point : (Space.Types.space carried.key).Carrier) :
    Hom (Sound.StoreSpace carried.store)
      (Space.Monad.laws .prob (Space.Types.space (.product carried.answer carried.store))) :=
  Hom.comp (Space.Types.lookup fetch input) (Space.pair (Hom.constant _ _ point) (Hom.identity _))

/-- The fetch at an environment simulates reading the table at every key. -/
def ReadSquare
    (realize : (Space.Types.environment base).Carrier →
      Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : (Space.Types.environment base).Carrier → Simulate.World (Sound.StoreSpace carried.store))
    (input : (Space.Types.environment base).Carrier) : Prop :=
  ∀ point store, Simulate.Square Simulate.Observation.equal (realize input) (world input)
    (V carried (realize input) (world input) (Latent.fill .pure carried.answer)
      (Latent.passing_fill_pure carried.store carried.answer))
    (Hom.comp (SFinite.unit _) (readingAt point))
    (Hom.comp (Space.Monad.Laws.embed .prob _) (fetchingAt fetch input point)) store

/-- A table read through a fetch: its law given a store, its world, and the
environments whose fetch simulates its reads. -/
def model
    (realize : (Space.Types.environment base).Carrier →
      Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : (Space.Types.environment base).Carrier → Simulate.World (Sound.StoreSpace carried.store)) :
    Model carried base where
  realize := realize
  world := world
  admits := ReadSquare fetch realize world

theorem reads
    (realize : (Space.Types.environment base).Carrier →
      Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : (Space.Types.environment base).Carrier → Simulate.World (Sound.StoreSpace carried.store)) :
    Reads (model fetch realize world) (reader fetch) := by
  intro source target hole key key' found keySafe keySafe' safe outSafe input admitted store family related
  have sourceAt : Hom.comp (Safe.Meaning.meaning (readAt hole key) safe) family =
      readingAt (Safe.Meaning.meaning key' keySafe' input) :=
    Hom.ext (Sound.readAt_apply safe keySafe (Related.table hole store input family related)
      (Related.kept_meaning related found keySafe keySafe'))
  have targetAt : Execution.valueAt .reads (reader fetch hole key') outSafe input =
      fetchingAt fetch (Sound.lowered hole input) (Safe.Meaning.meaning key' keySafe' input) := by
    refine (Execution.call_at .reads (.var (hole.lower fetch)) key' (Safe.var _) keySafe' outSafe input).trans ?_
    have lowered : Space.Types.lookup fetch (Sound.lowered hole input) =
        Space.Types.lookup (hole.lower fetch) input :=
      Space.Traversal.lookup_assemble _ _ _
    refine Hom.ext fun later => ?_
    show Hom.apply (Safe.Meaning.meaning (Val.var (hole.lower fetch)) (Safe.var _) input) _ = _
    rw [Safe.Values.var_apply]
    unfold fetchingAt
    rw [lowered]
    rfl
  change Simulate.Square Simulate.Observation.equal _ _ _
    (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (readAt hole key) safe) family))
    (Hom.comp (Space.Monad.Laws.embed .prob _) (Execution.valueAt .reads (reader fetch hole key') outSafe input))
    store
  rw [sourceAt, targetAt]
  exact admitted _ store

end RePPL.Ch.Meaning.Memo.Translate.Typed.Called
