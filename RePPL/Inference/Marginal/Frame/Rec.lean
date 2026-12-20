module
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.CellRec
public import RePPL.Inference.Marginal.Frame.KeyForce
public import RePPL.Ch.Meaning.Memo.Recursive.Residual

@[expose] public section

set_option autoImplicit false

/-!
# The frame rules of a recursive table cell

DEFER (`draws_rec`): `let t ← mem rec …` adds the table as a root cell at the
empty store; `draws_rec_empty` states the same cell with the empty store in its
statistic, which is the form the entry rules continue from. FORCE (`rec_forces`): a key the store does not hold, answered by
the store, is drawn from its answer and its entry joins the store. READ
(`J.readHeld`): the table read at the key just forced is the forced value.

A key is answered when the body's law at it is the same at every table that
agrees with the store. The cell's law is the residual of the store's clamp,
which is the conditional law of the table given its held entries only for
such stores (those closed under what their keys read).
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

/-- The statistic of a table with nothing drawn. -/
abbrev emptyStore (place : Val Δ param) : Val Δ (RecStat key result param) := ch% ([], place)

/-- DEFER. A `mem rec` whose body reads the frame as the family's body reads a
place is the family's table at the empty store. -/
theorem draws_rec {b : Frame Δ Γ} {body : Code (key :: Masked key result :: Γ) .prob result}
    {place : Val Δ param} (bodySafe : Safe body Measure.Set.univ) (placeSafe : Safe place Measure.Set.univ)
    (reads : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier)
      (latent : (environment b.latents).Carrier) (k : (space key).Carrier)
      (lower : (space (Masked key result)).Carrier),
      Safe.Meaning.meaning body bodySafe (k, lower, (b.drawn safe).read (latent, residual)) =
        Safe.Meaning.meaning B.body B.bodySafe
          (k, lower, Safe.Meaning.meaning place placeSafe residual, ())) :
    DrawsAs b (Code.memRec B.keyed B.order B.rank body) B.table (emptyStore place) (.var .head) := by
  have sourceSafe : Safe (Code.memRec B.keyed B.order B.rank body) Measure.Set.univ :=
    Safe.memRecOn B.keyed B.order B.rankPure B.output (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)
  have plainSafe : Safe (Code.memRec B.keyed B.order B.rank B.body) Measure.Set.univ :=
    Safe.memRecOn B.keyed B.order B.rankPure B.output (Safe.safe_restrict _ (fun _ _ => trivial) B.bodySafe)
  refine DrawsAs.root sourceSafe (Safe.pair Safe.listNil placeSafe) fun safe residual latent => ?_
  refine congrArg (Space.Monad.Laws.embed .prob _) ?_
  refine Eq.trans ?_ (B.table_meaning _).symm
  rw [Safe.Rules.pair_apply _ _ _ Safe.listNil placeSafe, Safe.Rules.listNil_apply]
  refine Eq.trans ?_ (Memo.Recursive.residualAt_empty B.keyed B.output B.order B.rank B.bodySafe plainSafe
    (Safe.Meaning.meaning place placeSafe residual, ())).symm
  refine (Safe.Values.memRec_apply B.keyed B.output B.order B.rank body sourceSafe bodySafe _).trans ?_
  refine Eq.trans ?_ (Safe.Values.memRec_apply B.keyed B.output B.order B.rank B.body plainSafe B.bodySafe _).symm
  exact Space.RecursiveMemo.value_congr_at B.keyed B.output _ _ _ _ (reads safe residual latent)

/-- DEFER, with the empty store in the statistic. The cell's place is the
body's parameter and its statistic pairs that with the empty store, so the
frame `J.defer` leaves, whose place is the residual variable, still says that
nothing is drawn. -/
theorem draws_rec_empty {b : Frame Δ Γ} {body : Code (key :: Masked key result :: Γ) .prob result}
    {place : Val Δ param} (bodySafe : Safe body Measure.Set.univ) (placeSafe : Safe place Measure.Set.univ)
    (reads : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier)
      (latent : (environment b.latents).Carrier) (k : (space key).Carrier)
      (lower : (space (Masked key result)).Carrier),
      Safe.Meaning.meaning body bodySafe (k, lower, (b.drawn safe).read (latent, residual)) =
        Safe.Meaning.meaning B.body B.bodySafe
          (k, lower, Safe.Meaning.meaning place placeSafe residual, ())) :
    DrawsAs b (Code.memRec B.keyed B.order B.rank body) B.table place (emptyStore (.var .head)) where
  sourceSafe := (draws_rec B bodySafe placeSafe reads).sourceSafe
  placeSafe := placeSafe
  statisticSafe := fun _ => Safe.pair Safe.listNil (Safe.var _)
  draws := fun safe residual latent => by
    refine ((draws_rec B bodySafe placeSafe reads).root_draws safe residual latent).trans ?_
    refine congrArg (fun point => law B.table.draw B.table.drawSafe (point, ())) ?_
    rw [Safe.Rules.pair_apply _ _ _ Safe.listNil placeSafe,
      Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.var _), Safe.Rules.listNil_apply,
      Safe.Rules.listNil_apply, Safe.Values.var_apply]
    rfl

/-- The statistic after a key is drawn: its entry put before the store. -/
abbrev heldAt (place : Val Δ (RecStat key result param)) (key' : Val Δ key) :
    Val (result :: Δ) (RecStat key result param) := ch% held ⊢ ((key', held) :: place.1, place.2)

theorem heldAt_safe {place : Val Δ (RecStat key result param)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ) :
    Safe (heldAt place key') Measure.Set.univ :=
  Safe.pair (Safe.listCons (Safe.pair (Safe.weaken keySafe) (Safe.var _))
    (Safe.projectFirst (Safe.weaken placeSafe))) (Safe.projectSecond (Safe.weaken placeSafe))

theorem heldAt_apply {place : Val Δ (RecStat key result param)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (v : (space result).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (heldAt place key') (heldAt_safe placeSafe keySafe)
        ((v, residual) : (environment (result :: Δ)).Carrier) =
      (FirstOrder.List.encode (element := .product key result)
        ((Safe.Meaning.meaning key' keySafe residual, v) ::
          entries (Safe.Meaning.meaning place placeSafe residual).1),
        (Safe.Meaning.meaning place placeSafe residual).2) := by
  have atSafe : Safe (key'.weaken result) Measure.Set.univ := Safe.weaken keySafe
  have weakPlace : Safe (place.weaken result) Measure.Set.univ := Safe.weaken placeSafe
  refine (Safe.Rules.pair_apply _ _ _ (Safe.listCons (Safe.pair atSafe (Safe.var _))
    (Safe.projectFirst weakPlace)) (Safe.projectSecond weakPlace) _).trans ?_
  rw [Safe.Rules.listCons_apply _ _ _ (Safe.pair atSafe (Safe.var _)) (Safe.projectFirst weakPlace),
    Safe.Rules.pair_apply _ _ _ atSafe (Safe.var _),
    Safe.Rules.projectSecond_apply _ _ weakPlace, Safe.Rules.projectFirst_apply _ _ weakPlace,
    Safe.Values.var_apply, Safe.Meaning.weaken key' keySafe atSafe v residual,
    Safe.Meaning.weaken place placeSafe weakPlace v residual]
  rfl

/-- FORCE of an answered key. A key the store does not hold, whose body law is
`answer` at every table agreeing with the store, is forced by `answer`; the
cell stays the table, at the store with the key's entry. -/
theorem rec_forces {place : Val Δ (RecStat key result param)} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key result :: L) Γ} {answer : Code Δ .prob result}
    (keySafe : Safe key' Measure.Set.univ) (answerSafe : Safe answer Measure.Set.univ)
    (free : ∀ (placeSafe : Safe place Measure.Set.univ) (residual : (environment Δ).Carrier),
      clamp B.keyed (Safe.Meaning.meaning place placeSafe residual).1
        (Safe.Meaning.meaning key' keySafe residual) = Sum.inl ())
    (answers : ∀ (placeSafe : Safe place Measure.Set.univ) (residual : (environment Δ).Carrier)
      (table : key.denote Carrier.Base.base → result.denote Carrier.Base.base),
      Measure.Kernel.Residual.Agrees (Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
          (clamp B.keyed (Safe.Meaning.meaning place placeSafe residual).1)) table →
        Safe.Meaning.meaning B.body B.bodySafe
          (Safe.Meaning.meaning key' keySafe residual,
            Space.Comparison.ofAtomic (.memo B.keyed (.sum .unit B.output))
              (Measure.Kernel.lowerTable (B.order.order Carrier.Base.base)
                (fun point => B.rank.evalV Carrier.Base.base (point, ()))
                (B.rank.evalV Carrier.Base.base
                  (Space.Comparison.toAtomic B.keyed.firstOrder (Safe.Meaning.meaning key' keySafe residual), ()))
                table),
            (Safe.Meaning.meaning place placeSafe residual).2, ()) =
          Safe.Meaning.meaning answer answerSafe residual) :
    Frame.Forces
      (⟨.arrow key result :: L, .cons (Cell.root B.table place) rest, reads⟩ : Frame Δ Γ) answer
      ⟨.arrow key result :: L, .cons (Cell.root B.table (heldAt place key')) (rest.weaken result),
        reads.weaken result⟩ :=
  KeyForce.forces keySafe (fun _ => answerSafe) (fun placeSafe => heldAt_safe placeSafe keySafe)
    fun placeSafe residual => by
      rw [B.table_drawLaw]
      show SFinite.bind (Space.Monad.Laws.embed .prob _
          (Space.RecursiveMemo.residual B.keyed B.output (B.order.order Carrier.Base.base)
            (fun point => B.rank.evalV Carrier.Base.base (point, ()))
            (Safe.Meaning.meaning B.body B.bodySafe)
            (((Safe.Meaning.meaning place placeSafe residual).2, ()),
              clamp B.keyed (Safe.Meaning.meaning place placeSafe residual).1)))
          (Hom.comp (SFinite.unit _)
            (Space.pair (Memo.Recursive.tableAt (Safe.Meaning.meaning key' keySafe residual)) (Hom.identity _))) = _
      let pinned : Hom (space result) (space (Masked key result)) :=
        Hom.comp (clamp B.keyed) (Hom.comp (Space.first _ _)
          (Hom.comp (Safe.Meaning.meaning (heldAt place key') (heldAt_safe placeSafe keySafe))
            (Space.pair (Hom.identity _) (Hom.constant _ _ residual))))
      refine (Memo.Recursive.bind_answered B.keyed B.output (B.order.order Carrier.Base.base)
        (fun point => B.rank.evalV Carrier.Base.base (point, ()))
        (Safe.Meaning.meaning B.body B.bodySafe) ((Safe.Meaning.meaning place placeSafe residual).2, ())
        (clamp B.keyed (Safe.Meaning.meaning place placeSafe residual).1)
        (Safe.Meaning.meaning key' keySafe residual)
        (free placeSafe residual) (Safe.Meaning.meaning answer answerSafe residual)
        (answers placeSafe residual) pinned (fun value => ?_) (SFinite.unit _)).trans ?_
      · show Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
          (clamp B.keyed (Safe.Meaning.meaning (heldAt place key') (heldAt_safe placeSafe keySafe)
            (value, residual)).1) = _
        rw [heldAt_apply placeSafe keySafe]
        exact Memo.Recursive.toAtomic_clamp_cons B.keyed B.output _ _ _
      · refine SFinite.bind_congr rfl fun v => ?_
        rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
        refine SFinite.bind_congr ?_ fun _ => rfl
        have held := heldAt_apply placeSafe keySafe v residual
        show Space.Monad.Laws.embed .prob _
            (Space.RecursiveMemo.residual B.keyed B.output (B.order.order Carrier.Base.base)
              (fun point => B.rank.evalV Carrier.Base.base (point, ()))
              (Safe.Meaning.meaning B.body B.bodySafe)
              (((Safe.Meaning.meaning place placeSafe residual).2, ()),
                clamp B.keyed (Safe.Meaning.meaning (heldAt place key') (heldAt_safe placeSafe keySafe)
                  (v, residual)).1)) =
          B.table.drawLaw (Safe.Meaning.meaning (heldAt place key') (heldAt_safe placeSafe keySafe)
            (v, residual))
        rw [B.table_drawLaw]
        generalize Safe.Meaning.meaning (heldAt place key') (heldAt_safe placeSafe keySafe) (v, residual) =
          moved at held ⊢
        have second : moved.2 = (Safe.Meaning.meaning place placeSafe residual).2 := by rw [held]
        rw [← second]
        rfl

/-- A table at a store is concentrated on the tables holding the store's value at each key it shows. -/
theorem rec_held (statistic : (space (RecStat key result param)).Carrier) (at_ : (space key).Carrier)
    (v : (space result).Carrier) (shown : clamp B.keyed statistic.1 at_ = Sum.inr v) :
    SFinite.Concentrated (B.table.drawLaw statistic) fun table => table at_ = v := by
  rw [B.table_drawLaw]
  exact KeyForce.concentrated_of_read (RePPL.Ch.MemScope.Cache.keyEquality B.keyed) at_ v _
    (Memo.Recursive.bind_held B.keyed B.output (B.order.order Carrier.Base.base)
      (fun point => B.rank.evalV Carrier.Base.base (point, ()))
      (Safe.Meaning.meaning B.body B.bodySafe) (statistic.2, ()) (clamp B.keyed statistic.1) at_ v shown
      (SFinite.unit _))

/-- READ of the key just forced: the table read there is the forced value. -/
theorem J.readHeld {A : Ty} {place : Val Δ (RecStat key result param)} {key' : Val Δ key}
    {rest : Cells (result :: Δ) L} {reads : Reads (result :: Δ) (.arrow key result :: L) Γ}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key result :: L) ++ result :: Δ) key}
    (body : Val (result :: ((.arrow key result :: L) ++ result :: Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key result :: L)) = some (key'.weaken result)) :
    J .refl .refl (KeyForce.heldFrame B.table (heldAt place key') rest reads)
      (Phrase.ret read) (Phrase.ret .unit) (KeyForce.heldRead B.table (heldAt place key') rest reads body) :=
  KeyForce.J.readHeld keySafe (fun _ v residual => by
    refine rec_held B _ _ v ?_
    rw [heldAt_apply placeSafe keySafe]
    exact (Memo.Recursive.clamp_cons B.keyed _ _ v _).trans (ite_eq_left rfl))
    read readSafe body bodySafe reading readsKey

end RePPL.Inference.Marginal.Frame.Rec
