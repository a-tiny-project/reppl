module
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.Frame.Rec
public import RePPL.Ch.Meaning.Memo.Recursive.Fetch

@[expose] public section

set_option autoImplicit false

/-!
# Fetching a recursive table cell

A key whose body reads other keys is not answered by the store: its value
depends on entries the store does not hold. Such a key is forced by a fetch, a
computation from the store to the key's value and a larger store.

FETCH (`fetch_forces`) asks of the fetch what its translation proves: from the
cell's store it simulates reading the table at the key, and the store it
leaves holds the value it returns (`Memo.Recursive.HeldAt`). Then the fetch
forces the cell, which stays the table at the store the fetch leaves, with the
fetched entry in front. The entry is already held, so putting it in front
changes nothing the table's law reads (`clamp_held`); it is there so that the
statistic shows the key at every residual point, which READ needs.
`call_forces` is the same rule for a fetch held as a value and called.

`fetched_forces` names the fetched value: returning it leaves the cell at the
left store (`leftAt`) with that value's entry in front, the frame
`Rec.J.readHeld` reads the key at.
-/

namespace RePPL.Inference.Marginal.Frame.Rec

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Meaning.Memo.Recursive (Store Masked clamp entries)
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.ForceAt

attribute [local instance] Classical.propDecidable

variable {Γ Δ L : Ctx} {key result param rankTy : Ty} (B : RecFamily key result param rankTy)

/-- What a fetch returns: the key's value beside the store it leaves. -/
abbrev Fetched (key result : Ty) : Ty := .product result (Store key result)

/-- The statistic after a fetch: the fetched entry put before the store the fetch leaves. -/
abbrev fetchedAt (place : Val Δ (RecStat key result param)) (key' : Val Δ key) :
    Val (Fetched key result :: Δ) (RecStat key result param) :=
  ch% fetched ⊢ ((key', fetched.1) :: fetched.2, place.2)

theorem fetchedAt_safe {place : Val Δ (RecStat key result param)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ) :
    Safe (fetchedAt place key') Measure.Set.univ :=
  Safe.pair (Safe.listCons (Safe.pair (Safe.weaken keySafe) (Safe.projectFirst (Safe.var _)))
    (Safe.projectSecond (Safe.var _))) (Safe.projectSecond (Safe.weaken placeSafe))

theorem fetchedAt_apply {place : Val Δ (RecStat key result param)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (fetched : (space (Fetched key result)).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (fetchedAt place key') (fetchedAt_safe placeSafe keySafe)
        ((fetched, residual) : (environment (Fetched key result :: Δ)).Carrier) =
      (FirstOrder.List.encode (element := .product key result)
        ((Safe.Meaning.meaning key' keySafe residual, fetched.1) :: entries fetched.2),
        (Safe.Meaning.meaning place placeSafe residual).2) := by
  have atSafe : Safe (key'.weaken (Fetched key result)) Measure.Set.univ := Safe.weaken keySafe
  have weakPlace : Safe (place.weaken (Fetched key result)) Measure.Set.univ := Safe.weaken placeSafe
  have firstSafe : Safe (.projectFirst (.var .head) : Val (Fetched key result :: Δ) result) Measure.Set.univ :=
    Safe.projectFirst (Safe.var _)
  have secondSafe : Safe (.projectSecond (.var .head) : Val (Fetched key result :: Δ) (Store key result))
      Measure.Set.univ := Safe.projectSecond (Safe.var _)
  refine (Safe.Rules.pair_apply _ _ _ (Safe.listCons (Safe.pair atSafe firstSafe) secondSafe)
    (Safe.projectSecond weakPlace) _).trans ?_
  rw [Safe.Rules.listCons_apply _ _ _ (Safe.pair atSafe firstSafe) secondSafe,
    Safe.Rules.pair_apply _ _ _ atSafe firstSafe,
    Safe.Rules.projectSecond_apply _ _ weakPlace, Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Values.var_apply, Safe.Meaning.weaken key' keySafe atSafe fetched residual,
    Safe.Meaning.weaken place placeSafe weakPlace fetched residual]
  rfl

/-- FETCH. A computation that simulates reading the table at a key from the
cell's store, and leaves a store holding what it returns, forces the cell; the
cell stays the table, at the store it leaves with the fetched entry in front. -/
theorem fetch_forces {place : Val Δ (RecStat key result param)} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key result :: L) Γ} {fetch : Code Δ .prob (Fetched key result)}
    (keySafe : Safe key' Measure.Set.univ) (fetchSafe : Safe fetch Measure.Set.univ)
    (world : Simulate.World (space (Store key result)))
    (fetches : ∀ (placeSafe : Safe place Measure.Set.univ) (residual : (environment Δ).Carrier),
      Simulate.Square Simulate.Observation.equal
        (Memo.Recursive.tableLaw B.keyed B.output B.order B.rank B.bodySafe
          ((Safe.Meaning.meaning place placeSafe residual).2, ()))
        world (Memo.Recursive.HeldAt (Safe.Meaning.meaning key' keySafe residual))
        (Hom.comp (SFinite.unit _) (Memo.Recursive.tableAt (Safe.Meaning.meaning key' keySafe residual)))
        (Hom.constant _ _ (law fetch fetchSafe residual))
        (Safe.Meaning.meaning place placeSafe residual).1) :
    Frame.Forces
      (⟨.arrow key result :: L, .cons (Cell.root B.table place) rest, reads⟩ : Frame Δ Γ) fetch
      ⟨.arrow key result :: L, .cons (Cell.root B.table (fetchedAt place key')) (rest.weaken (Fetched key result)),
        reads.weaken (Fetched key result)⟩ :=
  KeyForce.refines (fun _ => fetchSafe) (fun placeSafe => fetchedAt_safe placeSafe keySafe)
    fun placeSafe residual => by
      have run := fetches placeSafe residual
        (Hom.comp (SFinite.unit _) (Space.second _ _))
        (Hom.comp B.table.drawLaw
          (Hom.comp (Safe.Meaning.meaning (fetchedAt place key') (fetchedAt_safe placeSafe keySafe))
            (Space.pair (Hom.identity _) (Hom.constant _ _ residual))))
        (fun value value' state _ held => by
          show SFinite.bind _ _ = B.table.drawLaw
            (Safe.Meaning.meaning (fetchedAt place key') (fetchedAt_safe placeSafe keySafe)
              ((value', state), residual))
          rw [B.table_drawLaw]
          refine ((SFinite.bind_congr rfl fun _ => rfl).trans (SFinite.bind_unit _)).trans ?_
          have moved := fetchedAt_apply placeSafe keySafe (value', state) residual
          generalize Safe.Meaning.meaning (fetchedAt place key') (fetchedAt_safe placeSafe keySafe)
            ((value', state), residual) = statistic at moved ⊢
          subst moved
          show Space.Monad.Laws.embed .prob _
              (Space.RecursiveMemo.residual B.keyed B.output (B.order.order Carrier.Base.base)
                (fun point => B.rank.evalV Carrier.Base.base (point, ()))
                (Safe.Meaning.meaning B.body B.bodySafe)
                (((Safe.Meaning.meaning place placeSafe residual).2, ()), clamp B.keyed state)) =
            Space.Monad.Laws.embed .prob _
              (Space.RecursiveMemo.residual B.keyed B.output (B.order.order Carrier.Base.base)
                (fun point => B.rank.evalV Carrier.Base.base (point, ()))
                (Safe.Meaning.meaning B.body B.bodySafe)
                (((Safe.Meaning.meaning place placeSafe residual).2, ()),
                  clamp B.keyed (FirstOrder.List.encode (element := .product key result)
                    ((Safe.Meaning.meaning key' keySafe residual, value') :: entries state))))
          rw [Memo.Recursive.clamp_held B.keyed state _ value' held.2])
      rw [Memo.Recursive.sourceRun_read] at run
      refine Eq.trans ?_ run
      rw [B.table_drawLaw]
      exact (SFinite.bind_unit _).symm.trans (SFinite.bind_congr rfl fun _ => rfl)

/-- The statistic at the store a fetch leaves. -/
abbrev leftAt (place : Val Δ (RecStat key result param)) :
    Val (Fetched key result :: Δ) (RecStat key result param) := ch% fetched ⊢ (fetched.2, place.2)

theorem leftAt_safe {place : Val Δ (RecStat key result param)} (placeSafe : Safe place Measure.Set.univ) :
    Safe (leftAt (key := key) (result := result) place) Measure.Set.univ :=
  Safe.pair (Safe.projectSecond (Safe.var _)) (Safe.projectSecond (Safe.weaken placeSafe))

theorem leftAt_apply {place : Val Δ (RecStat key result param)} (placeSafe : Safe place Measure.Set.univ)
    (fetched : (space (Fetched key result)).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (leftAt place) (leftAt_safe placeSafe)
        ((fetched, residual) : (environment (Fetched key result :: Δ)).Carrier) =
      (fetched.2, (Safe.Meaning.meaning place placeSafe residual).2) := by
  have weakPlace : Safe (place.weaken (Fetched key result)) Measure.Set.univ := Safe.weaken placeSafe
  refine (Safe.Rules.pair_apply _ _ _ (Safe.projectSecond (Safe.var _)) (Safe.projectSecond weakPlace) _).trans ?_
  rw [Safe.Rules.projectSecond_apply _ _ weakPlace, Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply, Safe.Meaning.weaken place placeSafe weakPlace fetched residual]
  rfl

/-- The fetched value named: after a fetch, returning its value forces
nothing new and leaves the cell at the left store with that value's entry in
front, where READ applies. -/
theorem fetched_forces {place : Val Δ (RecStat key result param)} {key' : Val Δ key}
    {rest : Cells (Fetched key result :: Δ) L}
    {reads : Reads (Fetched key result :: Δ) (.arrow key result :: L) Γ}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ) :
    Frame.Forces
      (⟨.arrow key result :: L, .cons (Cell.root B.table (fetchedAt place key')) rest, reads⟩ :
        Frame (Fetched key result :: Δ) Γ)
      (Phrase.ret (.projectFirst (.var .head)))
      ⟨.arrow key result :: L,
        .cons (Cell.root B.table (heldAt (leftAt place) (key'.weaken (Fetched key result)))) (rest.weaken result),
        reads.weaken result⟩ :=
  KeyForce.refines (fun _ => Safe.ret (Safe.projectFirst (Safe.var _)))
    (fun _ => heldAt_safe (leftAt_safe placeSafe) (Safe.weaken keySafe))
    fun fetchedSafe point => by
      obtain ⟨fetched, residual⟩ := point
      rw [law_ret _ _ (Safe.projectFirst (Safe.var _)), SFinite.pure_bind]
      refine congrArg (fun statistic => B.table.drawLaw statistic) ?_
      refine (fetchedAt_apply placeSafe keySafe fetched residual).trans ?_
      refine Eq.trans ?_ (heldAt_apply (leftAt_safe placeSafe) (Safe.weaken keySafe) _ (fetched, residual)).symm
      rw [leftAt_apply placeSafe fetched residual,
        Safe.Meaning.weaken key' keySafe (Safe.weaken keySafe) fetched residual,
        Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
      rfl

/-- A fetch: from a key and a store, the key's value beside the store it leaves. -/
abbrev FetchTy (key result : Ty) : Ty :=
  .arrow (.product key (Store key result)) (.thunk .prob (Fetched key result))

/-- A fetch called at a key and the cell's store. -/
abbrev fetchCall (fetch : Val Δ (FetchTy key result)) (place : Val Δ (RecStat key result param))
    (key' : Val Δ key) : Code Δ .prob (Fetched key result) := ch% force (fetch (key', place.1))

theorem fetchCall_safe {fetch : Val Δ (FetchTy key result)} {place : Val Δ (RecStat key result param)}
    {key' : Val Δ key} (fetchSafe : Safe fetch Measure.Set.univ) (placeSafe : Safe place Measure.Set.univ)
    (keySafe : Safe key' Measure.Set.univ) : Safe (fetchCall fetch place key') Measure.Set.univ :=
  Safe.force (Safe.app fetchSafe (Safe.pair keySafe (Safe.projectFirst placeSafe)))

/-- A fetch as a kernel from its key and store. -/
noncomputable def fetchKernel (fetch : (space (FetchTy key result)).Carrier) :
    Hom (space (.product key (Store key result))) (Space.Monad.laws .prob (space (Fetched key result))) :=
  fetch

theorem fetchCall_law {fetch : Val Δ (FetchTy key result)} {place : Val Δ (RecStat key result param)}
    {key' : Val Δ key} (fetchSafe : Safe fetch Measure.Set.univ) (placeSafe : Safe place Measure.Set.univ)
    (keySafe : Safe key' Measure.Set.univ) (residual : (environment Δ).Carrier) :
    law (fetchCall fetch place key') (fetchCall_safe fetchSafe placeSafe keySafe) residual =
      Space.Monad.Laws.embed .prob _
        (fetchKernel (Safe.Meaning.meaning fetch fetchSafe residual)
          (Safe.Meaning.meaning key' keySafe residual, (Safe.Meaning.meaning place placeSafe residual).1)) := by
  have argumentSafe : Safe (.pair key' (.projectFirst place) : Val Δ (.product key (Store key result)))
      Measure.Set.univ := Safe.pair keySafe (Safe.projectFirst placeSafe)
  have appSafe : Safe (Phrase.app fetch (.pair key' (.projectFirst place))) Measure.Set.univ :=
    Safe.app fetchSafe argumentSafe
  refine congrArg (Space.Monad.Laws.embed .prob _) ?_
  refine (Safe.Values.force_apply _ (fetchCall_safe fetchSafe placeSafe keySafe) appSafe residual).trans ?_
  refine (Safe.Values.app_apply _ _ appSafe fetchSafe argumentSafe residual).trans ?_
  rw [Safe.Rules.pair_apply _ _ argumentSafe keySafe (Safe.projectFirst placeSafe),
    Safe.Rules.projectFirst_apply _ _ placeSafe]
  rfl

/-- FETCH by a call. A fetch value that simulates reading the table at every
store, and leaves a store holding what it returns, forces the cell when called
at a key and the cell's store. -/
theorem call_forces {place : Val Δ (RecStat key result param)} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key result :: L) Γ} {fetch : Val Δ (FetchTy key result)}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (fetchSafe : Safe fetch Measure.Set.univ) (world : Simulate.World (space (Store key result)))
    (holds : ∀ residual : (environment Δ).Carrier,
      Simulate.Square Simulate.Observation.equal
        (Memo.Recursive.tableLaw B.keyed B.output B.order B.rank B.bodySafe
          ((Safe.Meaning.meaning place placeSafe residual).2, ()))
        world (Memo.Recursive.HeldAt (Safe.Meaning.meaning key' keySafe residual))
        (Hom.comp (SFinite.unit _) (Memo.Recursive.tableAt (Safe.Meaning.meaning key' keySafe residual)))
        (Hom.comp (Space.Monad.Laws.embed .prob _)
          (Hom.comp (fetchKernel (Safe.Meaning.meaning fetch fetchSafe residual))
            (Space.pair (Hom.constant _ _ (Safe.Meaning.meaning key' keySafe residual)) (Hom.identity _))))
        (Safe.Meaning.meaning place placeSafe residual).1) :
    Frame.Forces
      (⟨.arrow key result :: L, .cons (Cell.root B.table place) rest, reads⟩ : Frame Δ Γ)
      (fetchCall fetch place key')
      ⟨.arrow key result :: L, .cons (Cell.root B.table (fetchedAt place key')) (rest.weaken (Fetched key result)),
        reads.weaken (Fetched key result)⟩ :=
  fetch_forces B keySafe (fetchCall_safe fetchSafe placeSafe keySafe) world fun _ residual => by
    intro Observed continuation continuation' related
    refine (holds residual continuation continuation' related).trans ?_
    show SFinite.bind (Space.Monad.Laws.embed .prob _
        (fetchKernel (Safe.Meaning.meaning fetch fetchSafe residual)
          (Safe.Meaning.meaning key' keySafe residual, (Safe.Meaning.meaning place placeSafe residual).1)))
        continuation' =
      SFinite.bind (law (fetchCall fetch place key') (fetchCall_safe fetchSafe placeSafe keySafe) residual)
        continuation'
    rw [fetchCall_law fetchSafe placeSafe keySafe residual]

end RePPL.Inference.Marginal.Frame.Rec
