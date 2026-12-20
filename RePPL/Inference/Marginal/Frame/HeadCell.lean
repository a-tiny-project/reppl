module
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Ch.Meaning.Safe.Tactic.Lemmas
public import RePPL.Inference.Marginal.Frame.ForceAt
public import RePPL.Inference.Marginal.Frame.Exchange
public import RePPL.Inference.Marginal.Frame.Table
public import RePPL.Inference.Marginal.Frame.Leaves
public import RePPL.Inference.Marginal.Frame.Front

@[expose] public section

set_option autoImplicit false

/-!
# Rules at a head cell that reads the cells before it

The rules of `KeyForce` are stated for a root cell, whose statistic is its
place. A cell's statistic may also read the cells drawn before it; these are
the same rules at such a cell. Each premise is about the cell's law at a
residual point and a draw of the cells before it (`Cell.kernel`), and the
frame's entry law is the cells before, then the head cell, then the reads
(`entry_head`).

RESTATE (`same_of_kernel`) replaces the head cell by one with the same law.
CARRY (`carries`) is the instance that lets a cell's place carry a further
residual value, so a statistic can name it. SPLIT (`same_of_split`) restates a
head cell whose law is a child cell's draw followed by a head cell reading the
child: the child is held, drawn just before. FORCE (`forces_of_mixture`) is
the same decomposition with the first draw made by the residual. READ
(`J.readShown`) reads a table cell at a key where the cell is concentrated on
tables holding a value of the cells before it.
-/

namespace RePPL.Inference.Marginal.Frame.HeadCell

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (drawn_cells law_cons bind_law_cons unit_apply extend_apply)
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Leaves
open RePPL.Inference.Marginal.Frame.ForceAt
open RePPL.Inference.Marginal.Frame.Front (lookup_insertSecond)
open RePPL.Ch.MemScope.Table (overwriteAt overwrite overwrite_same overwrite_other)

variable {Γ Δ L : Ctx} {T V : Ty}

/-- The entry law of a frame, by its head cell: the cells before it are drawn,
then the head cell at them, and the source point is read. -/
theorem entry_head {cell : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    (safe : Frame.Defined (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ)) (residual : (environment Δ).Carrier) :
    (Frame.drawn (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) safe).entry residual =
      SFinite.bind (rest.law safe.cells.2.2 residual)
        (SFinite.bindContext
          (Hom.comp (cell.kernel safe.cells.1 safe.cells.2.1)
            (Space.pair (Hom.constant _ _ residual) (Hom.identity _)))
          (Hom.comp (Hom.comp (SFinite.unit _)
              (Hom.comp (reads.env safe.reads) (Space.pair (Hom.identity _) (Hom.constant _ _ residual))))
            (Space.swap _ _))) := by
  refine (Drawn.entry_apply _ residual).trans ?_
  exact bind_law_cons cell rest safe.cells residual _

theorem same_of_kernel_concentrated {cell cell' : Cell Δ L T} {rest : Cells Δ L}
    {reads : Reads Δ (T :: L) Γ}
    (defined : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ)
    (kernels : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
      (restSafe : rest.Defined) (residual : (environment Δ).Carrier),
      SFinite.Concentrated (rest.law restSafe residual) fun latent =>
        cell.kernel placeSafe statisticSafe (residual, latent) =
          cell'.kernel placeSafe' statisticSafe' (residual, latent)) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨T :: L, .cons cell' rest, reads⟩ := by
  intro safe
  have safe' : Frame.Defined (⟨T :: L, .cons cell' rest, reads⟩ : Frame Δ Γ) :=
    ⟨⟨(defined safe.cells.1 safe.cells.2.1).1, (defined safe.cells.1 safe.cells.2.1).2, safe.cells.2.2⟩,
      safe.reads⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [entry_head safe residual, entry_head safe' residual]
  refine kernels safe.cells.1 safe.cells.2.1 safe'.cells.1 safe'.cells.2.1
    safe.cells.2.2 residual _ _ fun latent same => ?_
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
  exact SFinite.bind_congr same fun _ => rfl

theorem same_of_kernel {cell cell' : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    (defined : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ)
    (kernels : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      cell.kernel placeSafe statisticSafe (residual, latent) =
        cell'.kernel placeSafe' statisticSafe' (residual, latent)) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨T :: L, .cons cell' rest, reads⟩ :=
  same_of_kernel_concentrated defined fun placeSafe statisticSafe placeSafe' statisticSafe' restSafe residual =>
    SFinite.concentrated_of_forall (rest.law restSafe residual)
      (kernels placeSafe statisticSafe placeSafe' statisticSafe' residual)

def carried (W : Ty) {param : Ty} : Substitution (param :: L) (.product param W :: L)
  | _, .head => .projectFirst (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

theorem carried_images {W param : Ty} : ∀ {ty : Ty} (boundVar : Var (param :: L) ty),
    Safe (carried (L := L) W boundVar) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail _ => Safe.var _

/-- A cell whose place carries a further residual value beside its own. -/
abbrev carry {W : Ty} (cell : Cell Δ L T) (extra : Val Δ W) : Cell Δ L T :=
  ⟨cell.stat, cell.family, .product cell.param W, .pair cell.place extra, cell.statistic.subst (carried W)⟩

/-- Carry one more residual value in the place of the head cell. -/
theorem carries {W : Ty} {cell : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    (extra : Val Δ W) (extraSafe : Safe extra Measure.Set.univ) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨T :: L, .cons (carry cell extra) rest, reads⟩ :=
  same_of_kernel (cell' := carry cell extra)
    (fun placeSafe statisticSafe =>
      ⟨Safe.pair placeSafe extraSafe, Safe.subst _ _ carried_images statisticSafe⟩)
    fun placeSafe statisticSafe placeSafe' statisticSafe' residual latent => by
      have moved : Safe.Meaning.meaning (cell.statistic.subst (carried W)) statisticSafe'
            ((Safe.Meaning.meaning (Phrase.pair cell.place extra) placeSafe' residual, latent) :
              (environment (.product cell.param W :: L)).Carrier) =
          Safe.Meaning.meaning cell.statistic statisticSafe
            ((Safe.Meaning.meaning cell.place placeSafe residual, latent) :
              (environment (cell.param :: L)).Carrier) :=
        Safe.Meaning.subst_at cell.statistic statisticSafe (carried W) carried_images statisticSafe'
          ((Safe.Meaning.meaning (Phrase.pair cell.place extra) placeSafe' residual, latent) :
            (environment (.product cell.param W :: L)).Carrier)
          ((Safe.Meaning.meaning cell.place placeSafe residual, latent) :
            (environment (cell.param :: L)).Carrier) fun
          | .head => (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
              ((congrArg Prod.fst (Safe.Values.var_apply _ _ _)).trans
                (congrArg Prod.fst (Safe.Rules.pair_apply _ _ placeSafe' placeSafe extraSafe residual)))
          | .tail boundVar => Safe.Values.var_apply (.tail boundVar) (Safe.var _) _
      refine (Cell.kernel_apply cell placeSafe statisticSafe residual latent).trans ?_
      refine Eq.trans ?_ (Cell.kernel_apply (carry cell extra) placeSafe' statisticSafe' residual latent).symm
      exact congrArg (fun point => law cell.family.draw cell.family.drawSafe (point, ())) moved.symm

/-- Suppose we can draw the head cell by first drawing a child and then
reading that child. We can represent the same law with the child held just
after the head. -/
theorem same_of_split {cell : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    {child : Cell Δ L V} {cell' : Cell Δ (V :: L) T}
    (defined : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      (Safe child.place Measure.Set.univ ∧ Safe child.statistic Measure.Set.univ) ∧
        Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ)
    (splits : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (childPlace : Safe child.place Measure.Set.univ) (childStatistic : Safe child.statistic Measure.Set.univ)
      (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      cell.kernel placeSafe statisticSafe (residual, latent) =
        SFinite.bind (child.kernel childPlace childStatistic (residual, latent))
          (Hom.comp (cell'.kernel placeSafe' statisticSafe')
            (Space.pair (Hom.constant _ _ residual)
              (Space.pair (Hom.identity _) (Hom.constant _ _ latent))))) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ)
      ⟨T :: V :: L, .cons cell' (.cons child rest), reads.insert V⟩ := by
  intro safe
  obtain ⟨⟨childPlace, childStatistic⟩, placeSafe', statisticSafe'⟩ := defined safe.cells.1 safe.cells.2.1
  have safe' : Frame.Defined (⟨T :: V :: L, .cons cell' (.cons child rest), reads.insert V⟩ : Frame Δ Γ) :=
    ⟨⟨placeSafe', statisticSafe', childPlace, childStatistic, safe.cells.2.2⟩,
      Reads.safe_rename _ _ reads safe.reads⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [entry_head safe residual, entry_head safe' residual]
  erw [bind_law_cons child rest safe'.cells.2.2 residual]
  refine SFinite.bind_congr rfl fun latent => ?_
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
  refine (SFinite.bind_congr (splits safe.cells.1 safe.cells.2.1 childPlace childStatistic placeSafe'
    statisticSafe' residual latent) fun _ => rfl).trans ?_
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  conv => rhs; rw [Space.curry_apply, Hom.comp_apply]
  conv => lhs; rw [Hom.comp_apply, extend_apply, Hom.comp_apply]
  erw [SFinite.bindContext_apply]
  refine SFinite.bind_congr rfl fun table => ?_
  refine congrArg (SFinite.pure _) ?_
  exact (Reads.env_rename (L := T :: L) (Δ' := Δ) (L' := T :: V :: L) (insertSecond V) id
    ((table, value, latent) : (environment (T :: V :: L)).Carrier) residual
    ((table, latent) : (environment (T :: L)).Carrier) residual
    (fun boundVar => lookup_insertSecond residual boundVar _) (fun _ => rfl) reads safe.reads safe'.reads).symm

/-- For each draw of the preceding cells, suppose the head cell's law factors
into a residual draw followed by a cell at a new place. We can force the head
by making that residual draw. -/
theorem forces_of_mixture {h₀ : Grade} {cell : Cell Δ L T} {cell' : Cell (V :: Δ) L T} {rest : Cells Δ L}
    {reads : Reads Δ (T :: L) Γ} {R₀ : Code Δ h₀ V}
    (drawSafe : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      Safe R₀ Measure.Set.univ)
    (defined : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ)
    (mixture : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      cell.kernel placeSafe statisticSafe (residual, latent) =
        SFinite.bind (law R₀ (drawSafe placeSafe statisticSafe) residual)
          (Hom.comp (cell'.kernel placeSafe' statisticSafe')
            (Space.pair (Space.pair (Hom.identity _) (Hom.constant _ _ residual))
              (Hom.constant _ _ latent)))) :
    Frame.Forces (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) R₀
      ⟨T :: L, .cons cell' (rest.weaken V), reads.weaken V⟩ where
  defined safe := ⟨⟨(defined safe.cells.1 safe.cells.2.1).1, (defined safe.cells.1 safe.cells.2.1).2,
      rest.safe_weaken V safe.cells.2.2⟩, Reads.safe_rename _ _ reads safe.reads⟩
  drawSafe safe := drawSafe safe.cells.1 safe.cells.2.1
  entry safe residual := by
    have restSafe : rest.Defined := safe.cells.2.2
    obtain ⟨placeSafe', statisticSafe'⟩ := defined safe.cells.1 safe.cells.2.1
    have safe' : Frame.Defined (⟨T :: L, .cons cell' (rest.weaken V), reads.weaken V⟩ : Frame (V :: Δ) Γ) :=
      ⟨⟨placeSafe', statisticSafe', rest.safe_weaken V restSafe⟩, Reads.safe_rename _ _ reads safe.reads⟩
    rw [entry_head safe residual, kept_apply, SFinite.bind_assoc]
    have swapped : SFinite.bind (rest.law restSafe residual)
          (SFinite.bindContext
            (Hom.constant _ _ (law R₀ (drawSafe safe.cells.1 safe.cells.2.1) residual))
            (SFinite.bindContext
              (Hom.comp (cell'.kernel placeSafe' statisticSafe')
                (Space.pair (Space.pair (Space.second _ _) (Hom.constant _ _ residual)) (Space.first _ _)))
              (Hom.comp (Hom.comp (SFinite.unit _)
                  (Hom.comp (reads.env safe.reads)
                    (Space.pair (Space.pair (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
                      (Hom.constant _ _ residual))))
                (Hom.identity _)))) = _ :=
      SFinite.bind_comm _ _ _
    refine Eq.trans (SFinite.bind_congr rfl fun latent => ?_) (swapped.trans ?_)
    · rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
      refine (SFinite.bind_congr (mixture safe.cells.1 safe.cells.2.1 placeSafe' statisticSafe' residual latent)
        fun _ => rfl).trans ?_
      rw [SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun value => ?_
      conv => rhs; rw [Space.curry_apply]
      conv => lhs; rw [Hom.comp_apply, extend_apply, Hom.comp_apply]
      erw [SFinite.bindContext_apply]
      rfl
    · refine SFinite.bind_congr rfl fun value => ?_
      conv => rhs; rw [Hom.comp_apply, extend_apply, Hom.comp_apply, unit_apply, SFinite.pure_bind]
      refine Eq.trans ?_ (entry_head safe' (value, residual)).symm
      rw [SFinite.bindContext_apply]
      refine SFinite.bind_congr (Cells.law_weaken V rest restSafe _ value residual).symm fun latent => ?_
      conv => lhs; rw [Space.curry_apply, Hom.comp_apply]
      refine (SFinite.bindContext_apply _ _ _).trans (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
      refine SFinite.bind_congr rfl fun table => ?_
      exact congrArg (SFinite.pure _)
        (Reads.env_weaken V reads safe.reads _ (table, latent) value residual).symm

/-- A head cell concentrated, at every draw of the cells before it, on a
predicate of that draw concentrates the cells' law on the predicate. -/
theorem head_concentrated {cell : Cell Δ L T} {rest : Cells Δ L}
    (safe : (Cells.cons cell rest).Defined) (residual : (environment Δ).Carrier)
    {holds : (environment L).Carrier → (space T).Carrier → Prop}
    (held : ∀ latent, SFinite.Concentrated (cell.kernel safe.1 safe.2.1 (residual, latent)) (holds latent)) :
    SFinite.Concentrated ((Cells.cons cell rest).law safe residual) fun latent => holds latent.2 latent.1 := by
  intro Y left right agree
  rw [bind_law_cons, bind_law_cons]
  refine SFinite.bind_congr rfl fun latent => ?_
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
  exact held latent _ _ fun table here => agree (table, latent) here

variable {key value A : Ty}

abbrev shownValue (shown : Val ((.arrow key value :: L) ++ Δ) value)
    (body : Val (value :: ((.arrow key value :: L) ++ Δ)) A) : Val ((.arrow key value :: L) ++ .unit :: Δ) A :=
  (body.subst (Substitution.single shown)).rename (underFront (Renaming.weaken .unit) (.arrow key value :: L))

noncomputable abbrev shownRead (cell : Cell Δ L (.arrow key value)) (rest : Cells Δ L)
    (reads : Reads Δ (.arrow key value :: L) Γ) (shown : Val ((.arrow key value :: L) ++ Δ) value)
    (body : Val (value :: ((.arrow key value :: L) ++ Δ)) A) : Frame (.unit :: Δ) (A :: Γ) :=
  ⟨.arrow key value :: L, (Cells.cons cell rest).weaken .unit,
    .cons (shownValue shown body) (reads.weaken .unit)⟩

/-- READ of a shown key. Under a head table cell concentrated, at every draw of
the cells before it, on tables holding a value of the latents at a key, reading
the table at that key is that value. -/
theorem shown_same {cell : Cell Δ L (.arrow key value)} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key value :: L) Γ} (keySafe : Safe key' Measure.Set.univ)
    {shown : Val ((.arrow key value :: L) ++ Δ) value} (shownSafe : Safe shown Measure.Set.univ)
    (held : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      SFinite.Concentrated (cell.kernel placeSafe statisticSafe (residual, latent)) fun table =>
        table (Safe.Meaning.meaning key' keySafe residual) =
          Safe.Meaning.meaning shown shownSafe
            (joinOf (Γ₀ := Δ) (.arrow key value :: L) ((table, latent), residual)))
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key value :: L) ++ Δ) key}
    (body : Val (value :: ((.arrow key value :: L) ++ Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) = some key')
    (safe : (⟨.arrow key value :: L, .cons cell rest, reads⟩ : Frame Δ Γ).Defined) :
    ((⟨.arrow key value :: L, .cons cell rest, reads⟩ : Frame Δ Γ).alias read).Same
      (shownRead cell rest reads shown body) := by
  intro aliasSafe
  have instantiated : Safe (body.subst (Substitution.single shown)) Measure.Set.univ :=
    Safe.subst _ _ (Safe.Equations.single_images _ shownSafe) bodySafe
  have shownReadSafe : (shownRead cell rest reads shown body).Defined :=
    ⟨aliasSafe.cells, Safe.rename _ _ instantiated, aliasSafe.reads.2⟩
  have substSafe : Safe (read.subst reads.subst) Measure.Set.univ :=
    Safe.subst _ _ (reads.allSafe safe.reads) readSafe
  have atSafe : Safe at_ Measure.Set.univ :=
    PartialRenaming.rename_of_renameOption at_ (dropFront (.arrow key value :: L)) (inBack (.arrow key value :: L))
      (fun boundVar image found => inBack_of_dropFront _ boundVar image found) readsKey ▸
        Safe.rename _ _ keySafe
  have appSafe : Safe (Phrase.app (Phrase.var .head) at_ : Val ((.arrow key value :: L) ++ Δ) value)
      Measure.Set.univ := Safe.app (Safe.var _) atSafe
  have tableSafe : Safe (body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_))) Measure.Set.univ :=
    reading ▸ substSafe
  have same : ∀ point, ((shownRead cell rest reads shown body).drawn shownReadSafe).entry point =
      (((⟨.arrow key value :: L, .cons cell rest, reads⟩ : Frame Δ Γ).alias read).drawn aliasSafe).entry point := by
    rintro ⟨tag, residual⟩
    rw [Frame.alias_entry _ read readSafe safe aliasSafe tag residual, Drawn.entry_apply, Drawn.entry_apply]
    refine (SFinite.bind_congr (Cells.law_weaken .unit _ safe.cells shownReadSafe.cells tag residual)
      fun _ => rfl).trans ?_
    refine head_concentrated safe.cells residual
      (fun latent => held safe.cells.1 safe.cells.2.1 residual latent) _ _ fun latent here => ?_
    refine congrArg (SFinite.pure _) (Prod.ext ?_ ?_)
    · show (Hom.comp (Safe.Meaning.meaning (shownValue shown body) (Safe.rename _ _ instantiated))
          (joinOf (Γ₀ := .unit :: Δ) (.arrow key value :: L))) (latent, (tag, residual)) = _
      rw [Hom.comp_apply]
      refine (Safe.Meaning.rename_at _ instantiated _ _ _
        (joinOf (Γ₀ := Δ) (.arrow key value :: L) (latent, residual))
        fun boundVar => lookup_underFront (Δ := Δ) (Δ' := .unit :: Δ) (Renaming.weaken .unit)
          (tag, residual) residual (fun _ => rfl) _ latent boundVar).trans ?_
      refine (Safe.Meaning.subst_at body bodySafe _ (Safe.Equations.single_images _ shownSafe) instantiated _ _
        (Safe.Equations.single_at _ shownSafe _)).trans ?_
      refine Eq.trans ?_ (Safe.Meaning.subst_at read readSafe reads.subst (reads.allSafe safe.reads) substSafe _ _
        (reads.lookup_env safe.reads latent residual))
      rw [Safe.Meaning.meaning_congr substSafe tableSafe reading, Safe.Meaning.subst_at body bodySafe _
        (Safe.Equations.single_images _ appSafe) tableSafe _ _ (Safe.Equations.single_at _ appSafe _)]
      refine congrArg (fun x => Safe.Meaning.meaning body bodySafe (x, _)) ?_
      have keyAt := Safe.PartialRenaming.meaning_at at_ key' _ readsKey atSafe keySafe
        (joinOf (Γ₀ := Δ) (.arrow key value :: L) (latent, residual)) residual
        fun boundVar image found => Table.lookup_dropFront boundVar image found latent residual
      rw [Safe.Values.app_apply _ _ _ (Safe.var _) atSafe, keyAt, Safe.Values.var_apply]
      exact here.symm
    · exact Reads.env_weaken .unit reads safe.reads _ latent tag residual
  exact ⟨shownReadSafe, fun point => (same point).symm⟩

theorem J.readShown {cell : Cell Δ L (.arrow key value)} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key value :: L) Γ} (keySafe : Safe key' Measure.Set.univ)
    {shown : Val ((.arrow key value :: L) ++ Δ) value} (shownSafe : Safe shown Measure.Set.univ)
    (held : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      SFinite.Concentrated (cell.kernel placeSafe statisticSafe (residual, latent)) fun table =>
        table (Safe.Meaning.meaning key' keySafe residual) =
          Safe.Meaning.meaning shown shownSafe
            (joinOf (Γ₀ := Δ) (.arrow key value :: L) ((table, latent), residual)))
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key value :: L) ++ Δ) key}
    (body : Val (value :: ((.arrow key value :: L) ++ Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) = some key') :
    J .refl .refl (⟨.arrow key value :: L, .cons cell rest, reads⟩ : Frame Δ Γ)
      (Phrase.ret read) (Phrase.ret .unit) (shownRead cell rest reads shown body) :=
  ⟨fun safe => (Exchange.J.convert_exit (J.alias read readSafe)
    (shown_same keySafe shownSafe held read readSafe body bodySafe reading readsKey safe)).holds safe⟩

end RePPL.Inference.Marginal.Frame.HeadCell
