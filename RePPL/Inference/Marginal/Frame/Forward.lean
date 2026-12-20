module

public import RePPL.Inference.Marginal.Frame.HeadCell

@[expose] public section

set_option autoImplicit false

/-!
# A head cell carried forward

`same_of_forward` replaces a head cell by the cell of a function of its
latent: the first cell's law, carried along the function, is the second's, and
every read of the first frame is the second frame's read at the function's
value. The frame forgets what the function forgets, with no source statement:
a network read only at its newest nodes becomes the network of those nodes.

`same_of_stepped` states the reads one at a time (`Stepped`), for a function
that does not read the residual.
-/

namespace RePPL.Inference.Marginal.Frame.Forward

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.HeadCell (entry_head)
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Δ L : Ctx} {T T' : Ty}

/-- FORWARD. A head cell is replaced by the cell of a function of its latent,
where the reads are the second frame's reads at the function's value. -/
theorem same_of_forward {cell : Cell Δ L T} {cell' : Cell Δ L T'} {rest : Cells Δ L}
    {reads : Reads Δ (T :: L) Γ} {reads' : Reads Δ (T' :: L) Γ}
    (carry : (environment Δ).Carrier → Hom (space T) (space T'))
    (defined : Frame.Defined (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) →
      Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ ∧ reads'.Defined)
    (forward : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      SFinite.bind (cell.kernel placeSafe statisticSafe (residual, latent))
          (Hom.comp (SFinite.unit _) (carry residual)) =
        cell'.kernel placeSafe' statisticSafe' (residual, latent))
    (read : ∀ (safe : reads.Defined) (safe' : reads'.Defined) (value : (space T).Carrier)
      (latent : (environment L).Carrier) (residual : (environment Δ).Carrier),
      reads.env safe ((value, latent), residual) =
        reads'.env safe' ((carry residual value, latent), residual)) :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨T' :: L, .cons cell' rest, reads'⟩ := by
  intro safe
  have safe' : Frame.Defined (⟨T' :: L, .cons cell' rest, reads'⟩ : Frame Δ Γ) :=
    ⟨⟨(defined safe).1, (defined safe).2.1, safe.cells.2.2⟩, (defined safe).2.2⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [entry_head safe residual, entry_head safe' residual]
  refine SFinite.bind_congr rfl fun latent => ?_
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
  refine Eq.trans ?_ (SFinite.bind_congr
    (forward safe.cells.1 safe.cells.2.1 safe'.cells.1 safe'.cells.2.1 residual latent) fun _ => rfl)
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  refine Eq.trans ?_ (SFinite.pure_bind _ _).symm
  exact congrArg (SFinite.pure _) (read safe.reads safe'.reads value latent residual)

/-- Reads carried along a function of the head latent: each value of the first
means what the second's does at the function's value. -/
inductive Stepped (carry : Hom (space T) (space T')) :
    {Γ : Ctx} → Reads Δ (T :: L) Γ → Reads Δ (T' :: L) Γ → Prop
  | nil : Stepped carry .nil .nil
  | same {Γ : Ctx} (ending : Suffix Γ Δ) : Stepped carry (.same ending) (.same ending)
  | cons {A : Ty} {Γ : Ctx} {value : Val (T :: (L ++ Δ)) A} {value' : Val (T' :: (L ++ Δ)) A}
      {rest : Reads Δ (T :: L) Γ} {rest' : Reads Δ (T' :: L) Γ}
      (defined : Safe value Measure.Set.univ → Safe value' Measure.Set.univ)
      (same : ∀ (safe : Safe value Measure.Set.univ) (safe' : Safe value' Measure.Set.univ)
        (head : (space T).Carrier) (latent : (environment L).Carrier)
        (residual : (environment Δ).Carrier),
        Safe.Meaning.meaning value safe (head, joinOf (Γ₀ := Δ) L (latent, residual)) =
          Safe.Meaning.meaning value' safe' (carry head, joinOf (Γ₀ := Δ) L (latent, residual))) :
      Stepped carry rest rest' → Stepped carry (.cons value rest) (.cons value' rest')

/-- A read of a variable other than the head latent is carried as it stands. -/
theorem Stepped.var {carry : Hom (space T) (space T')} {A : Ty} {Γ : Ctx}
    {rest : Reads Δ (T :: L) Γ} {rest' : Reads Δ (T' :: L) Γ} (boundVar : Var (L ++ Δ) A)
    (stepped : Stepped carry rest rest') :
    Stepped carry (.cons (.var (.tail boundVar)) rest) (.cons (.var (.tail boundVar)) rest') :=
  .cons (fun _ => Safe.var _)
    (fun safe safe' head latent residual =>
      (Safe.Values.var_apply (.tail boundVar) safe _).trans
        (Safe.Values.var_apply (.tail boundVar) safe'
          (carry head, joinOf (Γ₀ := Δ) L (latent, residual))).symm) stepped

theorem Stepped.defined {carry : Hom (space T) (space T')} : {Γ : Ctx} →
    {reads : Reads Δ (T :: L) Γ} → {reads' : Reads Δ (T' :: L) Γ} → Stepped carry reads reads' →
    reads.Defined → reads'.Defined
  | _, _, _, .nil, _ => trivial
  | _, _, _, .same _, _ => trivial
  | _, _, _, .cons holds _ rest, safe => ⟨holds safe.1, rest.defined safe.2⟩

theorem Stepped.env {carry : Hom (space T) (space T')} : {Γ : Ctx} →
    {reads : Reads Δ (T :: L) Γ} → {reads' : Reads Δ (T' :: L) Γ} → Stepped carry reads reads' →
    (safe : reads.Defined) → (safe' : reads'.Defined) → (head : (space T).Carrier) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    reads.env safe ((head, latent), residual) = reads'.env safe' ((carry head, latent), residual)
  | _, _, _, .nil, _, _, _, _, _ => rfl
  | _, _, _, .same _, _, _, _, _, _ => rfl
  | _, _, _, .cons _ agrees rest, safe, safe', head, latent, residual =>
      Prod.ext (agrees safe.1 safe'.1 head latent residual)
        (rest.env safe.2 safe'.2 head latent residual)

/-- FORWARD, by reads. A head cell is replaced by the cell of a function of its
latent, under reads carried along the function. -/
theorem same_of_stepped {cell : Cell Δ L T} {cell' : Cell Δ L T'} {rest : Cells Δ L}
    {reads : Reads Δ (T :: L) Γ} {reads' : Reads Δ (T' :: L) Γ} (carry : Hom (space T) (space T'))
    (defined : Safe cell.place Measure.Set.univ → Safe cell.statistic Measure.Set.univ →
      Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ)
    (forward : ∀ (placeSafe : Safe cell.place Measure.Set.univ)
      (statisticSafe : Safe cell.statistic Measure.Set.univ)
      (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      SFinite.bind (cell.kernel placeSafe statisticSafe (residual, latent))
          (Hom.comp (SFinite.unit _) carry) =
        cell'.kernel placeSafe' statisticSafe' (residual, latent))
    (stepped : Stepped carry reads reads') :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨T' :: L, .cons cell' rest, reads'⟩ :=
  same_of_forward (fun _ => carry)
    (fun safe => ⟨(defined safe.cells.1 safe.cells.2.1).1, (defined safe.cells.1 safe.cells.2.1).2,
      stepped.defined safe.reads⟩)
    forward
    (fun safe safe' value latent residual => stepped.env safe safe' value latent residual)

end RePPL.Inference.Marginal.Frame.Forward
