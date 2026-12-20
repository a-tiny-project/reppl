module
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.Frame.Rec
public import RePPL.Inference.Marginal.Frame.HeadCell

@[expose] public section

set_option autoImplicit false

/-!
# Entries of a recursive table held as cells

A recursive table's store may show, at a key, a draw of a cell that comes
before the table rather than a residual value. The table is then a head cell
(`tableCell`) whose statistic reads the cells before it.

The table's law unfolds at a key its store does not hold: when the body's law
at that key is the same at every table agreeing with the store (`Answers`),
the table is that law's draw followed by the table at the store with the
entry in front (`drawLaw_answered`).

DEFER of an entry (`defers`): the answer is a cell's law, and the entry is
held as that cell, drawn just before the table. ALIAS of an entry (`aliases`):
the answer returns a value of the cells already there, and the store shows it
at the key. A store with an entry in front shows the entry at its key
(`withEntry_shows`), which `rec_held` turns into the concentration that
`HeadCell.J.readShown` reads through.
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

/-- A statistic with an entry put before its store. -/
abbrev withEntry {context : Ctx} (statistic : Val context (RecStat key result param))
    (at_ : Val context key) (entry : Val context result) : Val context (RecStat key result param) :=
  ch% ((at_, entry) :: statistic.1, statistic.2)

theorem withEntry_safe {context : Ctx} {statistic : Val context (RecStat key result param)}
    {at_ : Val context key} {entry : Val context result} (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) (entrySafe : Safe entry Measure.Set.univ) :
    Safe (withEntry statistic at_ entry) Measure.Set.univ :=
  Safe.pair (Safe.listCons (Safe.pair atSafe entrySafe) (Safe.projectFirst statisticSafe))
    (Safe.projectSecond statisticSafe)

theorem withEntry_apply {context : Ctx} {statistic : Val context (RecStat key result param)}
    {at_ : Val context key} {entry : Val context result} (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) (entrySafe : Safe entry Measure.Set.univ)
    (point : (environment context).Carrier) :
    Safe.Meaning.meaning (withEntry statistic at_ entry) (withEntry_safe statisticSafe atSafe entrySafe) point =
      (FirstOrder.List.encode (element := .product key result)
        ((Safe.Meaning.meaning at_ atSafe point, Safe.Meaning.meaning entry entrySafe point) ::
          entries (Safe.Meaning.meaning statistic statisticSafe point).1),
        (Safe.Meaning.meaning statistic statisticSafe point).2) := by
  refine (Safe.Rules.pair_apply _ _ _ (Safe.listCons (Safe.pair atSafe entrySafe)
    (Safe.projectFirst statisticSafe)) (Safe.projectSecond statisticSafe) _).trans ?_
  rw [Safe.Rules.listCons_apply _ _ _ (Safe.pair atSafe entrySafe) (Safe.projectFirst statisticSafe),
    Safe.Rules.pair_apply _ _ _ atSafe entrySafe,
    Safe.Rules.projectSecond_apply _ _ statisticSafe, Safe.Rules.projectFirst_apply _ _ statisticSafe]
  rfl

/-- A statistic with an entry put before its store, as a map of the entry's value. -/
noncomputable def putAt (statistic : (space (RecStat key result param)).Carrier) (at_ : (space key).Carrier) :
    Hom (space result) (space (RecStat key result param)) :=
  Hom.comp (Safe.Meaning.meaning
      (heldAt (Δ := [RecStat key result param, key]) (.var .head) (.var (.tail .head)))
      (heldAt_safe (Safe.var _) (Safe.var _)))
    (Space.pair (Hom.identity _) (Hom.constant _ _ (statistic, at_, ())))

theorem putAt_apply (statistic : (space (RecStat key result param)).Carrier) (at_ : (space key).Carrier)
    (value : (space result).Carrier) :
    putAt statistic at_ value =
      (FirstOrder.List.encode (element := .product key result) ((at_, value) :: entries statistic.1),
        statistic.2) := by
  refine Eq.trans (heldAt_apply (Δ := [RecStat key result param, key]) (place := .var .head)
    (key' := .var (.tail .head)) (Safe.var _) (Safe.var _) value (statistic, at_, ())) ?_
  rw [Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- UNFOLD at a statistic. A key the store does not hold, whose body law is
`answer` at every table agreeing with the store, is drawn once from `answer`
and the table continues at the store with that entry in front. -/
theorem drawLaw_answered (statistic : (space (RecStat key result param)).Carrier)
    (at_ : (space key).Carrier) (free : clamp B.keyed statistic.1 at_ = Sum.inl ())
    (answer : (Space.Monad.laws .prob (space result)).Carrier)
    (answers : ∀ table : key.denote Carrier.Base.base → result.denote Carrier.Base.base,
      Measure.Kernel.Residual.Agrees (Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
          (clamp B.keyed statistic.1)) table →
        Safe.Meaning.meaning B.body B.bodySafe
          (at_,
            Space.Comparison.ofAtomic (.memo B.keyed (.sum .unit B.output))
              (Measure.Kernel.lowerTable (B.order.order Carrier.Base.base)
                (fun point => B.rank.evalV Carrier.Base.base (point, ()))
                (B.rank.evalV Carrier.Base.base (Space.Comparison.toAtomic B.keyed.firstOrder at_, ()))
                table),
            statistic.2, ()) = answer) :
    B.table.drawLaw statistic =
      SFinite.bind (Space.Monad.Laws.embed .prob _ answer)
        (Hom.comp B.table.drawLaw (putAt statistic at_)) := by
  have puts := putAt_apply (param := param) statistic at_
  generalize putAt statistic at_ = put at puts ⊢
  rw [B.table_drawLaw]
  let pinned : Hom (space result) (space (Masked key result)) :=
    Hom.comp (clamp B.keyed) (Hom.comp (Space.first _ _) put)
  have unfolded := Memo.Recursive.bind_answered B.keyed B.output (B.order.order Carrier.Base.base)
    (fun point => B.rank.evalV Carrier.Base.base (point, ()))
    (Safe.Meaning.meaning B.body B.bodySafe) (statistic.2, ()) (clamp B.keyed statistic.1) at_ free answer
    answers pinned (fun value => by
      show Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
        (clamp B.keyed (put value).1) = _
      rw [puts value]
      exact Memo.Recursive.toAtomic_clamp_cons B.keyed B.output _ _ _)
    (Hom.comp (SFinite.unit _) (Space.second _ _))
  refine Eq.trans ?_ (unfolded.trans ?_)
  · exact (SFinite.bind_unit _).symm.trans (SFinite.bind_congr rfl fun _ => rfl)
  · refine SFinite.bind_congr rfl fun value => ?_
    rw [SFinite.bindContext_apply]
    refine ((SFinite.bind_congr rfl fun _ => rfl).trans (SFinite.bind_unit _)).trans ?_
    show Space.Monad.Laws.embed .prob _
        (Space.RecursiveMemo.residual B.keyed B.output (B.order.order Carrier.Base.base)
          (fun point => B.rank.evalV Carrier.Base.base (point, ()))
          (Safe.Meaning.meaning B.body B.bodySafe)
          ((statistic.2, ()), clamp B.keyed (put value).1)) = B.table.drawLaw (put value)
    rw [B.table_drawLaw]
    have moved := puts value
    generalize put value = next at moved ⊢
    have second : next.2 = statistic.2 := by rw [moved]
    rw [← second]
    rfl

/-- A statistic with an entry in front shows that entry at its key. -/
theorem withEntry_shows {context : Ctx} {statistic : Val context (RecStat key result param)}
    {at_ : Val context key} {entry : Val context result} (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) (entrySafe : Safe entry Measure.Set.univ)
    (point : (environment context).Carrier) :
    clamp B.keyed
        (Safe.Meaning.meaning (withEntry statistic at_ entry) (withEntry_safe statisticSafe atSafe entrySafe)
          point).1 (Safe.Meaning.meaning at_ atSafe point) =
      Sum.inr (Safe.Meaning.meaning entry entrySafe point) := by
  rw [withEntry_apply statisticSafe atSafe entrySafe]
  exact (Memo.Recursive.clamp_cons B.keyed _ _ _ _).trans (ite_eq_left rfl)

/-- A recursive table as a cell whose store reads the cells drawn before it. -/
abbrev tableCell {param' : Ty} (place : Val Δ param')
    (statistic : Val (param' :: L) (RecStat key result param)) : Cell Δ L (.arrow key result) :=
  ⟨RecStat key result param, B.table, param', place, statistic⟩

theorem tableCell_kernel {param' : Ty} (place : Val Δ param')
    (statistic : Val (param' :: L) (RecStat key result param)) (placeSafe : Safe place Measure.Set.univ)
    (statisticSafe : Safe statistic Measure.Set.univ) (residual : (environment Δ).Carrier)
    (latent : (environment L).Carrier) :
    (tableCell B place statistic).kernel placeSafe statisticSafe (residual, latent) =
      B.table.drawLaw (Safe.Meaning.meaning statistic statisticSafe
        (Safe.Meaning.meaning place placeSafe residual, latent)) := rfl

/-- The store a table cell shows does not hold a key, at every residual point
and every draw of the cells before the table. -/
def Free {param' : Ty} (place : Val Δ param') (statistic : Val (param' :: L) (RecStat key result param))
    (at_ : Val (param' :: L) key) : Prop :=
  ∀ (placeSafe : Safe place Measure.Set.univ) (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
    clamp B.keyed
        (Safe.Meaning.meaning statistic statisticSafe (Safe.Meaning.meaning place placeSafe residual, latent)).1
        (Safe.Meaning.meaning at_ atSafe (Safe.Meaning.meaning place placeSafe residual, latent)) = Sum.inl ()

/-- The body's law at a key is `answer`, at every table agreeing with the
store a table cell shows. -/
def Answers {param' : Ty} (place : Val Δ param') (statistic : Val (param' :: L) (RecStat key result param))
    (at_ : Val (param' :: L) key)
    (answer : (environment (param' :: L)).Carrier → (Space.Monad.laws .prob (space result)).Carrier) : Prop :=
  ∀ (placeSafe : Safe place Measure.Set.univ) (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) (residual : (environment Δ).Carrier) (latent : (environment L).Carrier)
    (table : key.denote Carrier.Base.base → result.denote Carrier.Base.base),
    Measure.Kernel.Residual.Agrees (Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
        (clamp B.keyed (Safe.Meaning.meaning statistic statisticSafe
          (Safe.Meaning.meaning place placeSafe residual, latent)).1)) table →
      Safe.Meaning.meaning B.body B.bodySafe
        (Safe.Meaning.meaning at_ atSafe (Safe.Meaning.meaning place placeSafe residual, latent),
          Space.Comparison.ofAtomic (.memo B.keyed (.sum .unit B.output))
            (Measure.Kernel.lowerTable (B.order.order Carrier.Base.base)
              (fun point => B.rank.evalV Carrier.Base.base (point, ()))
              (B.rank.evalV Carrier.Base.base
                (Space.Comparison.toAtomic B.keyed.firstOrder
                  (Safe.Meaning.meaning at_ atSafe (Safe.Meaning.meaning place placeSafe residual, latent)), ()))
              table),
          (Safe.Meaning.meaning statistic statisticSafe
            (Safe.Meaning.meaning place placeSafe residual, latent)).2, ()) =
        answer (Safe.Meaning.meaning place placeSafe residual, latent)

/-- ALIAS of an entry. A key the store does not hold, whose body returns a
value of the cells drawn before the table at every table agreeing with the
store, is held as that value. -/
theorem aliases {param' : Ty} {place : Val Δ param'} {statistic : Val (param' :: L) (RecStat key result param)}
    {at_ : Val (param' :: L) key} {shown : Val (param' :: L) result} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key result :: L) Γ}
    (atSafe : Safe at_ Measure.Set.univ) (shownSafe : Safe shown Measure.Set.univ)
    (free : Free B place statistic at_)
    (answers : Answers B place statistic at_ fun point =>
      Space.Monad.Laws.unit .prob _ (Safe.Meaning.meaning shown shownSafe point)) :
    Frame.Same (⟨.arrow key result :: L, .cons (tableCell B place statistic) rest, reads⟩ : Frame Δ Γ)
      ⟨.arrow key result :: L, .cons (tableCell B place (withEntry statistic at_ shown)) rest, reads⟩ :=
  HeadCell.same_of_kernel
    (fun placeSafe statisticSafe => ⟨placeSafe, withEntry_safe statisticSafe atSafe shownSafe⟩)
    fun placeSafe statisticSafe placeSafe' statisticSafe' residual latent => by
      refine ((tableCell_kernel B place statistic placeSafe statisticSafe residual latent).trans
        (drawLaw_answered B _ _ (free placeSafe statisticSafe atSafe residual latent) _
          (answers placeSafe statisticSafe atSafe residual latent))).trans ?_
      rw [Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind, Hom.comp_apply, putAt_apply]
      refine Eq.trans ?_ (tableCell_kernel B place _ placeSafe' statisticSafe' residual latent).symm
      exact congrArg B.table.drawLaw (withEntry_apply statisticSafe atSafe shownSafe _).symm

abbrev deferredRead {param' value : Ty} (statistic : Val (param' :: L) (RecStat key result param))
    (at_ : Val (param' :: L) key) (entry : Val (param' :: value :: L) result) :
    Val (param' :: value :: L) (RecStat key result param) :=
  withEntry (statistic.rename (insertSecond value)) (at_.rename (insertSecond value)) entry

noncomputable def readChild {param' value : Ty} (entry : Val (param' :: value :: L) result)
    (entrySafe : Safe entry Measure.Set.univ) (parameter : (space param').Carrier)
    (latent : (environment L).Carrier) : Hom (space value) (space result) :=
  Hom.comp (Safe.Meaning.meaning entry entrySafe)
    (Space.pair (Hom.constant _ _ parameter)
      (Space.pair (Hom.identity _) (Hom.constant _ _ latent)))

theorem readChild_apply {param' value : Ty} (entry : Val (param' :: value :: L) result)
    (entrySafe : Safe entry Measure.Set.univ) (parameter : (space param').Carrier)
    (latent : (environment L).Carrier) (child : (space value).Carrier) :
    readChild entry entrySafe parameter latent child =
      Safe.Meaning.meaning entry entrySafe (parameter, child, latent) := rfl

abbrev deferredAt {param' : Ty} (statistic : Val (param' :: L) (RecStat key result param))
    (at_ : Val (param' :: L) key) : Val (param' :: result :: L) (RecStat key result param) :=
  deferredRead statistic at_ (.var (.tail .head))

theorem defersRead {param' value : Ty} {place : Val Δ param'}
    {statistic : Val (param' :: L) (RecStat key result param)}
    {at_ : Val (param' :: L) key} {child : Cell Δ L value} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key result :: L) Γ}
    (entry : Val (param' :: value :: L) result)
    (atSafe : Safe at_ Measure.Set.univ) (entrySafe : Safe entry Measure.Set.univ)
    (childSafe : Safe place Measure.Set.univ → Safe statistic Measure.Set.univ →
      Safe child.place Measure.Set.univ ∧ Safe child.statistic Measure.Set.univ)
    (free : Free B place statistic at_)
    {answer : (environment (param' :: L)).Carrier → (Space.Monad.laws .prob (space result)).Carrier}
    (answers : Answers B place statistic at_ answer)
    (drawn : ∀ (placeSafe : Safe place Measure.Set.univ) (childPlace : Safe child.place Measure.Set.univ)
      (childStatistic : Safe child.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      SFinite.bind (child.kernel childPlace childStatistic (residual, latent))
          (Hom.comp (SFinite.unit _) (readChild entry entrySafe
            (Safe.Meaning.meaning place placeSafe residual) latent)) =
        Space.Monad.Laws.embed .prob _ (answer (Safe.Meaning.meaning place placeSafe residual, latent))) :
    Frame.Same (⟨.arrow key result :: L, .cons (tableCell B place statistic) rest, reads⟩ : Frame Δ Γ)
      ⟨.arrow key result :: value :: L,
        .cons (tableCell B place (deferredRead statistic at_ entry)) (.cons child rest), reads.insert value⟩ :=
  HeadCell.same_of_split
    (fun placeSafe statisticSafe => ⟨childSafe placeSafe statisticSafe, placeSafe,
      withEntry_safe (Safe.rename _ _ statisticSafe) (Safe.rename _ _ atSafe) entrySafe⟩)
    fun placeSafe statisticSafe childPlace childStatistic placeSafe' statisticSafe' residual latent => by
      have renamedSafe : Safe (statistic.rename (insertSecond value)) Measure.Set.univ :=
        Safe.rename _ _ statisticSafe
      have atRenamed : Safe (at_.rename (insertSecond value)) Measure.Set.univ := Safe.rename _ _ atSafe
      refine ((tableCell_kernel B place statistic placeSafe statisticSafe residual latent).trans
        (drawLaw_answered B _ _ (free placeSafe statisticSafe atSafe residual latent) _
          (answers placeSafe statisticSafe atSafe residual latent))).trans ?_
      rw [← drawn placeSafe childPlace childStatistic residual latent, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun childValue => ?_
      conv => lhs; rw [Hom.comp_apply, Frame.Extend.extend_apply, Hom.comp_apply,
        Frame.Extend.unit_apply, SFinite.pure_bind, Hom.comp_apply, putAt_apply]
      conv => rhs; rw [Hom.comp_apply]
      refine Eq.trans ?_ (tableCell_kernel B place _ placeSafe' statisticSafe' residual (childValue, latent)).symm
      refine congrArg B.table.drawLaw ?_
      refine Eq.trans ?_ (withEntry_apply renamedSafe atRenamed entrySafe _).symm
      rw [Safe.Meaning.rename_at statistic statisticSafe (insertSecond value) renamedSafe _
          (Safe.Meaning.meaning place placeSafe residual, latent) (fun boundVar => by cases boundVar <;> rfl),
        Safe.Meaning.rename_at at_ atSafe (insertSecond value) atRenamed _
          (Safe.Meaning.meaning place placeSafe residual, latent) (fun boundVar => by cases boundVar <;> rfl)]
      rfl

theorem defers {param' : Ty} {place : Val Δ param'} {statistic : Val (param' :: L) (RecStat key result param)}
    {at_ : Val (param' :: L) key} {child : Cell Δ L result} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key result :: L) Γ}
    (atSafe : Safe at_ Measure.Set.univ)
    (childSafe : Safe place Measure.Set.univ → Safe statistic Measure.Set.univ →
      Safe child.place Measure.Set.univ ∧ Safe child.statistic Measure.Set.univ)
    (free : Free B place statistic at_)
    {answer : (environment (param' :: L)).Carrier → (Space.Monad.laws .prob (space result)).Carrier}
    (answers : Answers B place statistic at_ answer)
    (drawn : ∀ (placeSafe : Safe place Measure.Set.univ) (childPlace : Safe child.place Measure.Set.univ)
      (childStatistic : Safe child.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      child.kernel childPlace childStatistic (residual, latent) =
        Space.Monad.Laws.embed .prob _ (answer (Safe.Meaning.meaning place placeSafe residual, latent))) :
    Frame.Same (⟨.arrow key result :: L, .cons (tableCell B place statistic) rest, reads⟩ : Frame Δ Γ)
      ⟨.arrow key result :: result :: L,
        .cons (tableCell B place (deferredAt statistic at_)) (.cons child rest), reads.insert result⟩ :=
  defersRead B (.var (.tail .head)) atSafe (Safe.var _) childSafe free answers
    fun placeSafe childPlace childStatistic residual latent => by
      have reading : readChild (.var (.tail .head) : Val (param' :: result :: L) result)
          (Safe.var _) (Safe.Meaning.meaning place placeSafe residual) latent = Hom.identity _ :=
        Hom.ext fun value => Safe.Values.var_apply _ _ _
      rw [reading]
      exact (SFinite.bind_congr rfl fun _ => rfl).trans
        ((SFinite.bind_unit _).trans (drawn placeSafe childPlace childStatistic residual latent))

end RePPL.Inference.Marginal.Frame.Rec
