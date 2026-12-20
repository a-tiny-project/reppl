module

public import RePPL.Inference.Marginal.Frame.HeadCell

@[expose] public section

set_option autoImplicit false

/-!
# A head cell that is a point

A cell whose family returns a value of its statistic draws nothing: its latent
is that value at the cells before it. `same_of_point` removes such a head cell
where the reads at the value are another frame's reads. `same_of_ret` is the
instance at a family whose draw is a return, with the value substituted for
the latent in every read (`settle`).

A chain whose conditional is a return (`growChain`) leaves such a cell at the
head when a draw extends it: the parent, read off the child.
-/

namespace RePPL.Inference.Marginal.Frame.Point

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.HeadCell (entry_head)

variable {Γ Δ L : Ctx} {T : Ty}

/-- We can remove a head cell concentrated at one point when the reads at that
point agree with the reads of the remaining frame. -/
theorem same_of_point {cell : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    {reads' : Reads Δ L Γ}
    (value : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      (environment Δ).Carrier → (environment L).Carrier → (space T).Carrier)
    (defined : Frame.Defined (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) → reads'.Defined)
    (kernel : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      cell.kernel placeSafe statisticSafe (residual, latent) =
        SFinite.pure (space T) (value placeSafe statisticSafe residual latent))
    (read : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ) (safe : reads.Defined)
      (safe' : reads'.Defined) (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      reads.env safe ((value placeSafe statisticSafe residual latent, latent), residual) =
        reads'.env safe' (latent, residual)) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨L, rest, reads'⟩ := by
  intro safe
  have safe' : Frame.Defined (⟨L, rest, reads'⟩ : Frame Δ Γ) := ⟨safe.cells.2.2, defined safe⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [entry_head safe residual, Drawn.entry_apply]
  refine SFinite.bind_congr rfl fun latent => ?_
  rw [SFinite.bindContext_apply]
  refine (SFinite.bind_congr (kernel safe.cells.1 safe.cells.2.1 residual latent) fun _ => rfl).trans ?_
  rw [SFinite.pure_bind]
  exact congrArg (SFinite.pure _)
    (read safe.cells.1 safe.cells.2.1 safe.reads safe'.reads residual latent)

/-- The head latent as a value of the latents before it and the residual. -/
def settled (point : Val (L ++ Δ) T) : Substitution (T :: (L ++ Δ)) (L ++ Δ) := fun
  | .head => point
  | .tail boundVar => .var boundVar

theorem settled_safe {point : Val (L ++ Δ) T} (pointSafe : Safe point Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (T :: (L ++ Δ)) ty), Safe (settled point boundVar) Measure.Set.univ
  | _, .head => pointSafe
  | _, .tail _ => Safe.var _

/-- The reads with a value in place of the head latent. -/
def settle (point : Val (L ++ Δ) T) : {Γ : Ctx} → Reads Δ (T :: L) Γ → Reads Δ L Γ
  | _, .nil => .nil
  | _, .cons value rest => .cons (value.subst (settled point)) (settle point rest)
  | _, .same ending => .same ending

theorem settle_defined {point : Val (L ++ Δ) T} (pointSafe : Safe point Measure.Set.univ) :
    {Γ : Ctx} → (reads : Reads Δ (T :: L) Γ) → reads.Defined → (settle point reads).Defined
  | _, .nil, _ => trivial
  | _, .cons value rest, safe =>
      ⟨Safe.subst value _ (settled_safe pointSafe) safe.1, settle_defined pointSafe rest safe.2⟩
  | _, .same _, _ => trivial

theorem env_settle {point : Val (L ++ Δ) T} (pointSafe : Safe point Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    {Γ : Ctx} → (reads : Reads Δ (T :: L) Γ) → (safe : reads.Defined) →
    (settledSafe : (settle point reads).Defined) →
    reads.env safe
        ((Safe.Meaning.meaning point pointSafe (joinOf (Γ₀ := Δ) L (latent, residual)), latent), residual) =
      (settle point reads).env settledSafe (latent, residual)
  | _, .nil, _, _ => rfl
  | _, .cons value rest, safe, settledSafe =>
      Prod.ext
        (Safe.Meaning.subst_at value safe.1 (settled point) (settled_safe pointSafe) settledSafe.1 _ _ fun
          | .head => rfl
          | .tail _ => Safe.Values.var_apply _ _ _).symm
        (env_settle pointSafe latent residual rest safe.2 settledSafe.2)
  | _, .same _, _, _ => rfl

/-- The value a returning family gives a cell, at the cells before it. -/
def pointOf (cell : Cell Δ L T) (result : Val [cell.stat] T) : Val (L ++ Δ) T :=
  result.subst fun
    | .head => cell.statistic.subst cell.images

theorem pointOf_safe {cell : Cell Δ L T} {result : Val [cell.stat] T}
    (resultSafe : Safe result Measure.Set.univ) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ) :
    Safe (pointOf cell result) Measure.Set.univ :=
  Safe.subst result _
    (fun
      | .head => Safe.subst cell.statistic _ (cell.images_safe placeSafe) statisticSafe)
    resultSafe

theorem meaning_pointOf {cell : Cell Δ L T} {result : Val [cell.stat] T}
    (resultSafe : Safe result Measure.Set.univ) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (pointOf cell result) (pointOf_safe resultSafe placeSafe statisticSafe)
        (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning result resultSafe
        (Safe.Meaning.meaning cell.statistic statisticSafe
          (Safe.Meaning.meaning cell.place placeSafe residual, latent), ()) :=
  Safe.Meaning.subst_at result resultSafe _
    (fun
      | .head => Safe.subst cell.statistic _ (cell.images_safe placeSafe) statisticSafe)
    _ _ _ fun
    | .head => cell.meaning_images placeSafe statisticSafe _ latent residual

theorem law_of_ret {S : Ty} {draw : Code [S] .prob T} (drawSafe : Safe draw Measure.Set.univ)
    {result : Val [S] T} (resultSafe : Safe result Measure.Set.univ) (returns : draw = Phrase.ret result)
    (input : (environment [S]).Carrier) :
    law draw drawSafe input = SFinite.pure (space T) (Safe.Meaning.meaning result resultSafe input) := by
  subst returns
  exact law_ret result drawSafe resultSafe input

/-- If the head cell returns a function of its statistic, replace the latent
variable by that value in every read and remove the cell. -/
theorem same_of_ret {cell : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    (result : Val [cell.stat] T) (resultSafe : Safe result Measure.Set.univ)
    (returns : cell.family.draw = Phrase.ret result) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ)
      ⟨L, rest, settle (pointOf cell result) reads⟩ :=
  same_of_point
    (fun placeSafe statisticSafe residual latent =>
      Safe.Meaning.meaning result resultSafe
        (Safe.Meaning.meaning cell.statistic statisticSafe
          (Safe.Meaning.meaning cell.place placeSafe residual, latent), ()))
    (fun safe =>
      settle_defined (pointOf_safe resultSafe safe.cells.1 safe.cells.2.1) reads safe.reads)
    (fun placeSafe statisticSafe residual latent =>
      (cell.kernel_apply placeSafe statisticSafe residual latent).trans
        (law_of_ret cell.family.drawSafe resultSafe returns _))
    (fun placeSafe statisticSafe safe safe' residual latent =>
      (congrArg (fun point => reads.env safe ((point, latent), residual))
        (meaning_pointOf resultSafe placeSafe statisticSafe latent residual).symm).trans
        (env_settle (pointOf_safe resultSafe placeSafe statisticSafe) latent residual reads safe safe'))

end RePPL.Inference.Marginal.Frame.Point
