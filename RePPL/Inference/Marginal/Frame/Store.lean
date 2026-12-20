module

public import RePPL.Inference.Marginal.Frame.Close
public import RePPL.Inference.Marginal.Frame.Absorb
public import RePPL.Inference.Marginal.Frame.ForceAt
public import RePPL.Inference.Marginal.Frame.Alike
public import RePPL.Inference.Marginal.CellStore

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Store

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Extend (drawn_cells law_cons root_kernel unit_apply extend_apply)
open Close
open RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.Exchange
open RePPL.Inference.Marginal.Frame.ForceAt

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {A B V : Ty} {g h : Grade} {stat obs : Ty}

inductive Cells.Stored : {L : Ctx} → Cells Δ L → Cells Δ L → Prop
  | nil : Stored .nil .nil
  | store {L : Ctx} {W stat obs : Ty} {F : CellFamily stat W obs} {place : Val Δ stat}
      {rest rest' : Cells Δ L} :
      Stored rest rest' →
        Stored (.cons (Cell.root F.toDrawFamily place) rest)
          (.cons (Cell.root F.store.toDrawFamily (.inl place)) rest')
  | keep {L : Ctx} {W : Ty} {cell : Cell Δ L W} {rest rest' : Cells Δ L} :
      Stored rest rest' → Stored (.cons cell rest) (.cons cell rest')

theorem Cells.Stored.refl : {L : Ctx} → (cells : Cells Δ L) → Cells.Stored cells cells
  | _, .nil => .nil
  | _, .cons _ rest => .keep (refl rest)

theorem Cells.Stored.alike : {L : Ctx} → {cells cells' : Cells Δ L} → Cells.Stored cells cells' →
    Cells.Alike cells cells'
  | _, _, _, .nil => .nil
  | _, _, _, .keep inner => .cons (.refl _) inner.alike
  | _, _, _, .store (F := F) (place := place) inner => by
      refine .cons ⟨fun safe => Safe.inl safe, fun _ _ => Safe.var _, ?_⟩ inner.alike
      intro safe _ safe' stat' point
      obtain ⟨residual, latent⟩ := point
      rw [root_kernel F.store.toDrawFamily (.inl place) safe' stat' (residual, latent)
          (Sum.inl (Safe.Meaning.meaning place safe residual))
          (Safe.Rules.inl_apply place safe' safe residual),
        root_kernel F.toDrawFamily place safe (Safe.var _) (residual, latent) _ rfl]
      exact F.store_drawLaw_inl _

theorem Cells.Stored.defined {cells cells' : Cells Δ L} (stored : Cells.Stored cells cells') :
    cells.Defined → cells'.Defined :=
  stored.alike.defined

theorem Cells.Stored.law {cells cells' : Cells Δ L} (stored : Cells.Stored cells cells')
    (safe : cells.Defined) (safe' : cells'.Defined) (residual : (environment Δ).Carrier) :
    cells'.law safe' residual = cells.law safe residual :=
  stored.alike.law safe safe' residual

theorem Cells.Stored.same {b : Frame Δ Γ} {cells' : Cells Δ b.latents}
    (stored : Cells.Stored b.cells cells') : b.Same ⟨b.latents, cells', b.reads⟩ :=
  stored.alike.same

def shift (W : Ty) : {ty : Ty} → Var (V :: Δ) ty → Var (V :: W :: Δ) ty
  | _, .head => .head
  | _, .tail boundVar => .tail (.tail boundVar)

def swapTo : {Δ : Ctx} → Var Δ V → {ty : Ty} → Var Δ ty → Var (V :: Δ) ty
  | _, .head, _, .head => .head
  | _, .head, _, .tail boundVar => .tail (.tail boundVar)
  | _, .tail _, _, .head => .tail .head
  | _, .tail x, _, .tail boundVar => shift _ (swapTo x boundVar)

def heldRenaming (x : Var Δ V) : (L : Ctx) → Renaming (L ++ Δ) ((V :: L) ++ Δ)
  | [], _, boundVar => swapTo x boundVar
  | _ :: _, _, .head => .tail .head
  | W :: L, _, .tail boundVar => shift W (heldRenaming x L boundVar)

def Reads.held (x : Var Δ V) (reads : Reads Δ L Γ) : Reads Δ (V :: L) Γ :=
  reads.rename (Δ' := Δ) (L' := V :: L) (heldRenaming x L) id

theorem lookup_shift (W : Ty) (value : (space V).Carrier) (other : (space W).Carrier)
    (residual : (environment Δ).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (V :: Δ) ty),
      Space.Types.lookup (shift W boundVar) (value, (other, residual)) =
        Space.Types.lookup boundVar (value, residual)
  | _, .head => rfl
  | _, .tail _ => rfl

theorem lookup_swapTo : {Δ : Ctx} → (x : Var Δ V) → (residual : (environment Δ).Carrier) →
    ∀ {ty : Ty} (boundVar : Var Δ ty),
      Space.Types.lookup (swapTo x boundVar) (Space.Types.lookup x residual, residual) =
        Space.Types.lookup boundVar residual
  | _, .head, _, _, .head => rfl
  | _, .head, _, _, .tail _ => rfl
  | _, .tail _, _, _, .head => rfl
  | _, .tail x, residual, _, .tail boundVar =>
      (lookup_shift _ _ residual.1 residual.2 (swapTo x boundVar)).trans
        (lookup_swapTo x residual.2 boundVar)

theorem lookup_held (x : Var Δ V) (residual : (environment Δ).Carrier) :
    (L : Ctx) → (latent : (environment L).Carrier) → ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      Space.Types.lookup (heldRenaming x L boundVar)
          (joinOf (Γ₀ := Δ) (V :: L) ((Space.Types.lookup x residual, latent), residual)) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (latent, residual))
  | [], _, _, boundVar => lookup_swapTo x residual boundVar
  | _ :: _, _, _, .head => rfl
  | W :: L, latent, _, .tail boundVar =>
      (lookup_shift W _ latent.1 _ (heldRenaming x L boundVar)).trans
        (lookup_held x residual L latent.2 boundVar)

theorem env_held (x : Var Δ V) (reads : Reads Δ L Γ) (safe : reads.Defined)
    (held : (Reads.held x reads).Defined) (latent : (environment L).Carrier)
    (residual : (environment Δ).Carrier) :
    (Reads.held x reads).env held ((Space.Types.lookup x residual, latent), residual) =
      reads.env safe (latent, residual) :=
  Reads.env_rename (Δ' := Δ) (L' := V :: L) (heldRenaming x L) id
    (Space.Types.lookup x residual, latent) residual latent residual
    (lookup_held x residual L latent) (fun _ => rfl) reads safe held

@[reducible] noncomputable def Frame.hold (F : CellFamily stat V obs) (x : Var Δ V) (b : Frame Δ Γ) :
    Frame Δ Γ :=
  ⟨V :: b.latents, .cons (Cell.root F.store.toDrawFamily (.inr (.var x))) b.cells,
    Reads.held x b.reads⟩

theorem Frame.hold_defined (F : CellFamily stat V obs) (x : Var Δ V) (b : Frame Δ Γ)
    (safe : b.Defined) : (Frame.hold F x b).Defined :=
  ⟨⟨Safe.inr (Safe.var _), Safe.var _, safe.cells⟩, Reads.safe_rename _ _ b.reads safe.reads⟩

theorem Frame.hold_entry (F : CellFamily stat V obs) (x : Var Δ V) (b : Frame Δ Γ)
    (safe : b.Defined)
    (held : Frame.Defined (⟨V :: b.latents,
      .cons (Cell.root F.store.toDrawFamily (.inr (.var x))) b.cells, Reads.held x b.reads⟩ : Frame Δ Γ))
    (residual : (environment Δ).Carrier) :
    (Frame.drawn _ held).entry residual = (b.drawn safe).entry residual := by
  rw [Drawn.entry_apply, Drawn.entry_apply, drawn_cells, drawn_cells, law_cons,
    SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun latent => ?_
  rw [Hom.comp_apply, extend_apply, Space.curry_apply, SFinite.bindContext_apply, SFinite.bind_assoc,
    root_kernel F.store.toDrawFamily (.inr (.var x)) held.cells.1 held.cells.2.1 (residual, latent)
      (Sum.inr (Space.Types.lookup x residual))
      ((Safe.Rules.inr_apply _ held.cells.1 (Safe.var _) residual).trans
        (congrArg Sum.inr (Safe.Values.var_apply _ _ _))),
    F.store_drawLaw_inr, SFinite.pure_bind]
  rw [Hom.comp_apply, extend_apply, Space.curry_apply, Hom.comp_apply, unit_apply, SFinite.pure_bind]
  exact congrArg (SFinite.pure _) (env_held x b.reads safe.reads held.reads latent residual)

theorem Frame.hold_same (F : CellFamily stat V obs) (x : Var Δ V) (b : Frame Δ Γ) :
    b.Same (Frame.hold F x b) :=
  fun safe => ⟨Frame.hold_defined F x b safe, fun residual =>
    (Frame.hold_entry F x b safe (Frame.hold_defined F x b safe) residual).symm⟩

theorem J.settle {F : CellFamily stat V obs} {place : Val Δ (.sum stat V)} {rest : Cells Δ L}
    {reads : Reads Δ (V :: L) Γ} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {M : Code Γ g A} {R : Code (V :: Δ) h B} {b₁ : Frame (B :: V :: Δ) (A :: Γ)} {result : Ty}
    {pack : Val (B :: V :: Δ) result} {after : Frame (result :: Δ₀) (A :: Γ₀)}
    (leaf : J .refl .refl ⟨L, rest.weaken V, Reads.forcedAt .head reads⟩ M R b₁)
    (kept : Suffix after.latents (Frame.hold F (.tail .head) b₁).latents)
    (cells : Cells.Through (closingResidual pack (.cons residualBase)) after.cells
      (Cells.keep kept (Frame.hold F (.tail .head) b₁).cells))
    (through : RePPL.Inference.Marginal.Frame.Close.Through.each (closing (Thin.ofSuffix kept) pack (.cons residualBase)) (Reads.vals _ after.reads)
      (restrict (Reads.vals _ (Frame.hold F (.tail .head) b₁).reads) sourceBase))
    (packSafe : Safe pack Measure.Set.univ) (afterSafe : after.Defined) :
    J sourceBase residualBase ⟨V :: L, .cons (Cell.root F.store.toDrawFamily place) rest, reads⟩ M
      (Phrase.bind (drawAt F.store.toDrawFamily place) (Code.bind R (Code.ret pack))) after :=
  J.force (Cells.Forced.forces (F := F.store.toDrawFamily) (place := place) .head)
    (J.close (J.convert_exit leaf (Frame.hold_same F (.tail .head) b₁))
      (.pack (Thin.ofSuffix kept) (Cells.selected_ofSuffix kept _)
        (fun _ => cells) (fun _ => through) (fun _ => packSafe) (fun _ => afterSafe)))

end RePPL.Inference.Marginal.Frame.Store
