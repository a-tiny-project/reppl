module

public import RePPL.Inference.Marginal.Frame.Extend
public import RePPL.Inference.Marginal.Frame.Exchange

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Alike

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Extend (law_cons)

variable {Γ Δ L : Ctx} {W : Ty}

/-- Two cells of one latent that draw alike: wherever the first is defined the
second is, and their kernels agree at every residual and every later latent.
The statement is on kernels, so the two may differ in family, parameter, place
and statistic. -/
structure _root_.RePPL.Inference.Marginal.Frame.Cell.Alike (cell cell' : Cell Δ L W) : Prop where
  place : Safe cell.place Measure.Set.univ → Safe cell'.place Measure.Set.univ
  statistic : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
    Safe cell'.statistic Measure.Set.univ
  kernels : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (placeSafe' : Safe cell'.place Measure.Set.univ)
    (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
    (point : (Space.product (environment Δ) (environment L)).Carrier),
    cell'.kernel placeSafe' statisticSafe' point = cell.kernel placeSafe statisticSafe point

theorem _root_.RePPL.Inference.Marginal.Frame.Cell.Alike.refl (cell : Cell Δ L W) :
    cell.Alike cell :=
  ⟨id, fun _ safe => safe, fun _ _ _ _ _ => rfl⟩

/-- **A called family is the family at the value.** A cell whose family's draw
is `F`'s draw called at a value draws as a cell of `F` whose statistic is that
value read at the cell's own statistic. The cell keeps its parameter and place,
so its statistic may read the latents behind it. -/
theorem _root_.RePPL.Inference.Marginal.Frame.Cell.Alike.called {stat given param : Ty}
    (F : DrawFamily stat W) (D : DrawFamily given W) (argument : Substitution [stat] [given])
    (argumentSafe : Safe (argument .head) Measure.Set.univ)
    (calls : D.draw = F.draw.subst argument)
    (place : Val Δ param) (statistic : Val (param :: L) given) :
    Cell.Alike (⟨given, D, param, place, statistic⟩ : Cell Δ L W)
      ⟨stat, F, param, place, (argument .head).subst fun | .head => statistic⟩ where
  place placeSafe := placeSafe
  statistic _ statisticSafe := Safe.subst _ _ (fun | .head => statisticSafe) argumentSafe
  kernels placeSafe statisticSafe placeSafe' statisticSafe' point := by
    obtain ⟨residual, latent⟩ := point
    obtain ⟨draw, drawSafe⟩ := D
    subst calls
    refine Eq.trans ?_ (F.law_call argument (fun | .head => argumentSafe) drawSafe _).symm
    exact congrArg F.drawLaw (Safe.Meaning.subst_at (argument .head) argumentSafe _
      (fun | .head => statisticSafe) statisticSafe' _ _ fun | .head => rfl)

/-- Two lists of cells that draw alike cell by cell. -/
inductive _root_.RePPL.Inference.Marginal.Frame.Cells.Alike :
    {L : Ctx} → Cells Δ L → Cells Δ L → Prop
  | nil : Cells.Alike .nil .nil
  | cons {L : Ctx} {W : Ty} {cell cell' : Cell Δ L W} {rest rest' : Cells Δ L} :
      cell.Alike cell' → Cells.Alike rest rest' → Cells.Alike (.cons cell rest) (.cons cell' rest')

theorem _root_.RePPL.Inference.Marginal.Frame.Cells.Alike.refl :
    {L : Ctx} → (cells : Cells Δ L) → Cells.Alike cells cells
  | _, .nil => .nil
  | _, .cons cell rest => .cons (Cell.Alike.refl cell) (Cells.Alike.refl rest)

theorem _root_.RePPL.Inference.Marginal.Frame.Cells.Alike.defined :
    {L : Ctx} → {cells cells' : Cells Δ L} → Cells.Alike cells cells' →
      cells.Defined → cells'.Defined
  | _, _, _, .nil, _ => trivial
  | _, _, _, .cons alike inner, safe =>
      ⟨alike.place safe.1, alike.statistic safe.1 safe.2.1, inner.defined safe.2.2⟩

/-- Cells that draw alike have the same joint law. -/
theorem _root_.RePPL.Inference.Marginal.Frame.Cells.Alike.law :
    {L : Ctx} → {cells cells' : Cells Δ L} → (alike : Cells.Alike cells cells') →
      (safe : cells.Defined) → (safe' : cells'.Defined) → (residual : (environment Δ).Carrier) →
      cells'.law safe' residual = cells.law safe residual
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons alike inner, safe, safe', residual => by
      rw [law_cons, law_cons, SFinite.bindContext_apply, SFinite.bindContext_apply,
        inner.law safe.2.2 safe'.2.2 residual]
      refine SFinite.bind_congr rfl fun latent => ?_
      rw [Space.curry_apply, Space.curry_apply, SFinite.bindContext_apply, SFinite.bindContext_apply]
      exact SFinite.bind_congr
        (alike.kernels safe.1 safe.2.1 safe'.1 safe'.2.1 (residual, latent)) fun _ => rfl

/-- **Restating cells.** A frame is the same frame with its cells replaced by
cells that draw alike, so `J.convert` restates a cell in the form a later rule
reads. -/
theorem _root_.RePPL.Inference.Marginal.Frame.Cells.Alike.same {b : Frame Δ Γ}
    {cells' : Cells Δ b.latents} (alike : Cells.Alike b.cells cells') :
    b.Same ⟨b.latents, cells', b.reads⟩ :=
  fun safe => ⟨⟨alike.defined safe.cells, safe.reads⟩, fun residual =>
    entry_congr residual (alike.law safe.cells (alike.defined safe.cells) residual).symm
      fun _ => rfl⟩

end RePPL.Inference.Marginal.Frame.Alike
