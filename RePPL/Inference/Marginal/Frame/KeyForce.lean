module
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Tactic.Lemmas

public import RePPL.Inference.Marginal.Frame.ForceAt
public import RePPL.Inference.Marginal.Frame.Exchange
public import RePPL.Inference.Marginal.Frame.Table
public import RePPL.Inference.Marginal.Frame.Leaves
public import RePPL.Inference.Marginal.Frame.HeadCell

@[expose] public section

set_option autoImplicit false

/-!
# Forcing and reading a table cell at a key

A table cell is a root cell whose latent is a function of keys. Its rules at a
key ask one law of its draw family each, whatever the family.

`refines` is the rule beneath them, for any root cell: when the cell's law is
a draw followed by the cell at a new statistic, that draw forces the cell and
it stays, at the new statistic. The draw need not be a function of the latent.

`forces` is FORCE: when reading the table at a key is a draw followed by the
cell at a new statistic, that draw forces the key and the cell stays, at the
new statistic. `J.readHeld` is READ: when the cell is concentrated on tables
holding the front residual value at a key, the table read there is that value
(`concentrated_of_read` gives the concentration from the read law).
-/

namespace RePPL.Inference.Marginal.Frame.KeyForce

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (drawn_cells law_cons root_kernel unit_apply extend_apply)
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Leaves
open RePPL.Inference.Marginal.Frame.ForceAt

open RePPL.Ch.MemScope.Table (overwriteAt overwrite overwrite_same overwrite_other)

variable {Γ Δ L : Ctx} {key stat value A T V : Ty}

noncomputable def keyPart (key' : Val Δ key) (keySafe : Safe key' Measure.Set.univ) :
    Hom (Space.product (environment (.arrow key value :: L)) (environment Δ)) (environment (value :: Δ)) :=
  Space.pair
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
        (Hom.comp (Safe.Meaning.meaning key' keySafe) (Space.second _ _))))
    (Space.second _ _)

noncomputable def beside {rest : Cells Δ L} (restSafe : rest.Defined) (residual : (environment Δ).Carrier) :
    Hom (Space.product (space value) (space (.arrow key value)))
      (SFinite.object (Space.product (environment (value :: Δ)) (environment (.arrow key value :: L)))) :=
  SFinite.bindContext (Hom.constant _ _ (rest.law restSafe residual))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Hom.constant _ _ residual))
        (Space.pair (Hom.comp (Space.second _ _) (Space.first _ _)) (Space.second _ _))))

theorem root_bind {D : DrawFamily stat T}
    {place : Val Δ stat} {rest : Cells Δ L}
    (safe : (Cells.cons (Cell.root D place) rest).Defined) (residual : (environment Δ).Carrier)
    {Y : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (kernel : Hom (environment (T :: L)) (SFinite.object Y)) :
    SFinite.bind ((Cells.cons (Cell.root D place) rest).law safe residual) kernel =
      SFinite.bind (D.drawLaw (Safe.Meaning.meaning place safe.1 residual))
        (SFinite.bindContext (Hom.constant _ _ (rest.law safe.2.2 residual)) kernel) := by
  rw [(Cells.Forced.head (F := D) (place := place) (rest := rest)).law safe.1 residual safe
      (rest.safe_weaken _ safe.2.2), SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun table => ?_
  rw [Hom.comp_apply, extend_apply, SFinite.bindContext_apply, SFinite.bindContext_apply, Hom.comp_apply]
  erw [Cells.law_weaken _ rest safe.2.2 (rest.safe_weaken _ safe.2.2) table residual]
  refine (SFinite.bind_assoc _ _ _).trans (SFinite.bind_congr rfl fun restLatent => ?_)
  show SFinite.extend kernel (SFinite.pure _ (insertAt (T :: L) .head (table, restLatent))) =
    kernel (table, restLatent)
  rw [extend_apply, SFinite.pure_bind]
  rfl

/-- REFINE. A root cell whose law is a draw followed by the cell at a new
statistic is forced by that draw, and stays, at the new statistic. -/
theorem refines {h₀ : Grade} {D : DrawFamily stat T} {place : Val Δ stat} {place' : Val (V :: Δ) stat}
    {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ} {R₀ : Code Δ h₀ V}
    (drawSafe : Safe place Measure.Set.univ → Safe R₀ Measure.Set.univ)
    (heldSafe : Safe place Measure.Set.univ → Safe place' Measure.Set.univ)
    (mixture : ∀ (placeSafe : Safe place Measure.Set.univ) (residual : (environment Δ).Carrier),
      D.drawLaw (Safe.Meaning.meaning place placeSafe residual) =
        SFinite.bind (law R₀ (drawSafe placeSafe) residual)
          (Hom.comp D.drawLaw (Hom.comp (Safe.Meaning.meaning place' (heldSafe placeSafe))
            (Space.pair (Hom.identity _) (Hom.constant _ _ residual))))) :
    Frame.Forces
      (⟨T :: L, .cons (Cell.root D place) rest, reads⟩ : Frame Δ Γ) R₀
      ⟨T :: L, .cons (Cell.root D place') (rest.weaken V), reads.weaken V⟩ := by
  refine HeadCell.forces_of_mixture (fun placeSafe _ => drawSafe placeSafe)
    (fun placeSafe _ => ⟨heldSafe placeSafe, Safe.var _⟩) ?_
  intro placeSafe statisticSafe placeSafe' statisticSafe' residual latent
  erw [Cell.kernel_root]
  refine (mixture placeSafe residual).trans (SFinite.bind_congr rfl fun v => ?_)
  erw [Hom.comp_apply, Hom.comp_apply, Hom.comp_apply, Cell.kernel_root]
  rfl

/-- FORCE at a key. A table cell whose law, read at a key, is a draw followed by
the cell at a new statistic, is forced at that key by that draw. -/
theorem forces {D : DrawFamily stat (.arrow key value)} {place : Val Δ stat}
    {place' : Val (value :: Δ) stat} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key value :: L) Γ} {R₀ : Code Δ .prob value}
    (keySafe : Safe key' Measure.Set.univ)
    (drawSafe : Safe place Measure.Set.univ → Safe R₀ Measure.Set.univ)
    (heldSafe : Safe place Measure.Set.univ → Safe place' Measure.Set.univ)
    (joint : ∀ (placeSafe : Safe place Measure.Set.univ) (residual : (environment Δ).Carrier),
      SFinite.bind (D.drawLaw (Safe.Meaning.meaning place placeSafe residual))
          (Hom.comp (SFinite.unit _)
            (Space.pair (TableLatent.evalAt (Safe.Meaning.meaning key' keySafe residual)) (Hom.identity _))) =
        SFinite.bind (law R₀ (drawSafe placeSafe) residual)
          (SFinite.bindContext
            (Hom.comp D.drawLaw (Hom.comp (Safe.Meaning.meaning place' (heldSafe placeSafe))
              (Space.pair (Hom.identity _) (Hom.constant _ _ residual))))
            (SFinite.unit _))) :
    Frame.Forces
      (⟨.arrow key value :: L, .cons (Cell.root D place) rest, reads⟩ : Frame Δ Γ) R₀
      ⟨.arrow key value :: L, .cons (Cell.root D place') (rest.weaken value), reads.weaken value⟩ := by
  refine Frame.Forces.of_split
    (fun safe => ⟨⟨heldSafe safe.cells.1, Safe.var _, rest.safe_weaken value safe.cells.2.2⟩,
      Reads.safe_rename _ _ reads safe.reads⟩)
    (fun safe => drawSafe safe.cells.1)
    (keyPart key' keySafe) (fun safe residual => ?_)
    (fun safe residual => concentrated_of_forall fun latent =>
      Reads.env_weaken value reads safe.reads _ latent _ residual)
  have placeSafe : Safe place Measure.Set.univ := safe.cells.1
  have restSafe : rest.Defined := safe.cells.2.2
  have left : SFinite.bind ((Cells.cons (Cell.root D place) rest).law safe.cells residual)
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.comp (keyPart key' keySafe) (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
            (Hom.identity _))) =
      SFinite.bind (SFinite.bind (D.drawLaw (Safe.Meaning.meaning place placeSafe residual))
          (Hom.comp (SFinite.unit _)
            (Space.pair (TableLatent.evalAt (Safe.Meaning.meaning key' keySafe residual)) (Hom.identity _))))
        (beside restSafe residual) := by
    rw [root_bind, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun table => ?_
    rw [SFinite.bindContext_apply, Hom.comp_apply, extend_apply, Hom.comp_apply, unit_apply, SFinite.pure_bind,
      beside, SFinite.bindContext_apply]
    rfl
  rw [left, joint placeSafe residual, SFinite.bind_assoc, kept_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun v => ?_
  rw [Hom.comp_apply, Hom.comp_apply, extend_apply, extend_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
  refine Eq.trans ?_ (Eq.symm (Eq.trans (SFinite.pure_bind _ _) (SFinite.bindContext_apply _ _ _)))
  erw [root_bind]
  refine SFinite.bind_congr rfl fun table => ?_
  show SFinite.bind (SFinite.pure _ (v, table)) (beside restSafe residual) = _
  rw [SFinite.pure_bind, beside, SFinite.bindContext_apply, SFinite.bindContext_apply]
  exact SFinite.bind_congr (Cells.law_weaken value rest restSafe _ v residual).symm fun _ => rfl

/-- A table law under which reading a key is the same as returning a value is
concentrated on the tables holding that value at the key. -/
theorem concentrated_of_read (equality : KeyEquality (space key)) (at_ : (space key).Carrier)
    (v : (space value).Carrier) (law : SFinite.Law (space (.arrow key value)))
    (joint : SFinite.map (Space.pair (TableLatent.evalAt at_) (Hom.identity _)) law =
      SFinite.map (Space.pair (Hom.constant _ (space value) v) (Hom.identity _)) law) :
    SFinite.Concentrated law fun table => table at_ = v := by
  intro Y left right agree
  let back : Hom (Space.product (space value) (space (.arrow key value))) (space (.arrow key value)) :=
    Hom.comp (overwriteAt equality at_) (Space.pair (Space.second _ _) (Space.first _ _))
  have restore : ∀ kernel : Hom (space (.arrow key value)) (SFinite.object Y),
      kernel = Hom.comp (Hom.comp kernel back) (Space.pair (TableLatent.evalAt at_) (Hom.identity _)) := by
    intro kernel
    apply Hom.ext
    intro table
    show kernel table = kernel (overwriteAt equality at_ (table, table at_))
    rw [TableLatent.overwrite_self]
  have reroute : ∀ kernel : Hom (space (.arrow key value)) (SFinite.object Y),
      SFinite.bind law kernel =
        SFinite.bind law
          (Hom.comp (Hom.comp kernel back) (Space.pair (Hom.constant _ (space value) v) (Hom.identity _))) := by
    intro kernel
    refine (congrArg (SFinite.bind _) (restore kernel)).trans ?_
    rw [← SFinite.bind_map, joint, SFinite.bind_map]
  rw [reroute left, reroute right]
  refine SFinite.bind_congr rfl fun table => agree _ ?_
  show overwrite equality ((table, at_), v) at_ = v
  exact overwrite_same equality table at_ v

noncomputable abbrev heldFrame (D : DrawFamily stat (.arrow key value)) (place : Val (value :: Δ) stat)
    (rest : Cells (value :: Δ) L) (reads : Reads (value :: Δ) (.arrow key value :: L) Γ) :
    Frame (value :: Δ) Γ :=
  ⟨.arrow key value :: L, .cons (Cell.root D place) rest, reads⟩

abbrev heldValue (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) :
    Val ((.arrow key value :: L) ++ .unit :: value :: Δ) A :=
  (body.subst (Substitution.single (.var (inBack (.arrow key value :: L) .head)))).rename
    (underFront (Renaming.weaken .unit) (.arrow key value :: L))

noncomputable abbrev heldRead (D : DrawFamily stat (.arrow key value)) (place : Val (value :: Δ) stat)
    (rest : Cells (value :: Δ) L) (reads : Reads (value :: Δ) (.arrow key value :: L) Γ)
    (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) : Frame (.unit :: value :: Δ) (A :: Γ) :=
  ⟨.arrow key value :: L, (heldFrame D place rest reads).cells.weaken .unit,
    .cons (heldValue body) (reads.weaken .unit)⟩

/-- READ of a held key. Under a table cell concentrated on tables holding the
front residual value at a key, reading the table at that key is that value. -/
theorem held_same {D : DrawFamily stat (.arrow key value)} {place : Val (value :: Δ) stat} {key' : Val Δ key}
    {rest : Cells (value :: Δ) L} {reads : Reads (value :: Δ) (.arrow key value :: L) Γ}
    (keySafe : Safe key' Measure.Set.univ)
    (held : ∀ (placeSafe : Safe place Measure.Set.univ) (v : (space value).Carrier)
      (residual : (environment Δ).Carrier),
      SFinite.Concentrated (D.drawLaw (Safe.Meaning.meaning place placeSafe (v, residual)))
        fun table => table (Safe.Meaning.meaning key' keySafe residual) = v)
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key value :: L) ++ value :: Δ) key}
    (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) = some (key'.weaken value))
    (safe : (heldFrame D place rest reads).Defined) :
    ((heldFrame D place rest reads).alias read).Same (heldRead D place rest reads body) := by
  refine HeadCell.shown_same (Safe.weaken keySafe)
    (Safe.var (inBack (.arrow key value :: L) .head)) ?_
    read readSafe body bodySafe reading readsKey safe
  intro placeSafe statisticSafe point latent
  rcases point with ⟨v, residual⟩
  erw [Cell.kernel_root]
  refine concentrated_mono (held placeSafe v residual) ?_
  intro table here
  rw [Safe.Meaning.weaken key' keySafe (Safe.weaken keySafe) v residual,
    Safe.Values.var_apply, lookup_inBack, backOf_joinOf]
  exact here

theorem J.readHeld {D : DrawFamily stat (.arrow key value)} {place : Val (value :: Δ) stat} {key' : Val Δ key}
    {rest : Cells (value :: Δ) L} {reads : Reads (value :: Δ) (.arrow key value :: L) Γ}
    (keySafe : Safe key' Measure.Set.univ)
    (held : ∀ (placeSafe : Safe place Measure.Set.univ) (v : (space value).Carrier)
      (residual : (environment Δ).Carrier),
      SFinite.Concentrated (D.drawLaw (Safe.Meaning.meaning place placeSafe (v, residual)))
        fun table => table (Safe.Meaning.meaning key' keySafe residual) = v)
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key value :: L) ++ value :: Δ) key}
    (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) = some (key'.weaken value)) :
    J .refl .refl (heldFrame D place rest reads)
      (Phrase.ret read) (Phrase.ret .unit) (heldRead D place rest reads body) :=
  ⟨fun safe => (Exchange.J.convert_exit (J.alias read readSafe)
    (held_same keySafe held read readSafe body bodySafe reading readsKey safe)).holds safe⟩

end RePPL.Inference.Marginal.Frame.KeyForce
