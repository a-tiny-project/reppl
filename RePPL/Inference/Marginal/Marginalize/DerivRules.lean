module

public import RePPL.Inference.Marginal.Marginalize.Deriv
public import RePPL.Inference.Marginal.Frame.Join
public import RePPL.Ch.Syntax.Binding.Drops

@[expose] public section

/-! # Derived derivations

Forms of `Deriv`'s constructors that a plan's interpreter applies. Each is a
definition into the constructors, so `Deriv.sound`, `Deriv.footprint` and
`Deriv.strict` read it by unfolding, and none is a new rule.

`closeAt` is a block's end that captures: the pack and the frame after are
computed from the cells kept, the values captured and the body each kept source
variable reads over them, as `Frame.Closes.packAt` states them. It is `closeOver`
at a derivation that keeps everything. -/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.DerivRules

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open Leaves Absorb Store Close Case Loop Extend Join
open RePPL.Inference.Marginal.Frame.Front
open RePPL.Inference.Marginal.Frame.ForceAt
open Deriv

open RePPL.Ch.Syntax (Site)

variable {Γ Γ₀ Δ Δ₀ L L' P : Ctx} {A B B₁ B₂ C C' : Ty} {g h h₁ h₂ : Grade}

/-- **A block's end that captures.** The block returns the cells kept packed
with the values captured; the frame after holds the cells unpacked from that
result, and each source variable kept reads its body over the cells, the
captured values and the base. -/
noncomputable def closeAt {path binder : Site} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {b₁ : Frame (B :: Δ) (A :: Γ)}
    {cells' : Cells (B :: Δ) L'} {labels labels₁ : List CellId}
    (leaf : Deriv path binder .refl .refl b M R b₁ labels labels₁) (kept : Thin L' b₁.latents)
    (selected : Cells.Selected kept b₁.cells cells') (keptSafe : b₁.Defined → cells'.Defined)
    (captured : Assignment (B :: Δ) P) (body : Assignment (L' ++ (P ++ Δ₀)) (A :: Γ₀))
    (capturedSafe : b₁.Defined → ∀ {ty : Ty} (boundVar : Var P ty),
      Safe (captured.get boundVar) Measure.Set.univ)
    (bodySafe : b₁.Defined → ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
      Safe (body.get boundVar) Measure.Set.univ)
    (captures : b₁.Defined → RePPL.Inference.Marginal.Frame.Close.Through.each (packing kept captured residualBase) body
      (restrict (Reads.vals _ b₁.reads) sourceBase)) :
    Deriv path binder sourceBase residualBase b M
      (Code.bind R ((Code.ret (cells'.pack (tuple P captured))).rename (keptVar .refl)))
      ⟨L', cells'.unpack (.var .head),
        Reads.ofAssignment (L := L') _ (body.subst (opening cells'))⟩
      labels (selectLabels kept labels₁) :=
  .closeOver (sourceRest := sourceBase) (residualRest := residualBase)
    (after := ⟨L', cells'.unpack (.var .head),
      Reads.ofAssignment (L := L') _ (body.subst (opening cells'))⟩)
    leaf kept selected (fun _ => Cells.unpack_through _ (tuple P captured) _ rfl)
    (fun safe₁ {_} boundVar => by
      have capturedSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (captured.get boundVar) Measure.Set.univ :=
        fun boundVar => capturedSafe safe₁ boundVar
      have packingSafe : ∀ {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty),
          Safe (packing kept captured residualBase boundVar) Measure.Set.univ :=
        fun boundVar => beside_safe _ _ _ capturedSafe (fun _ => Safe.var _) boundVar
      have read := RePPL.Inference.Marginal.Frame.Close.Through.subst
        (closing_safe kept _ residualBase
          (Cells.pack_safe _ (keptSafe safe₁) (tuple_safe P captured capturedSafe)))
        (fun boundVar => opening_safe cells' boundVar) packingSafe
        (fun inner => opening_closing kept _ captured residualBase (keptSafe safe₁) capturedSafe inner)
        (bodySafe safe₁ boundVar) (captures safe₁ boundVar)
      rw [Reads.vals_get, Reads.ofAssignment_subst, Assignment.get_subst]
      exact read)
    (fun safe₁ => Cells.pack_safe _ (keptSafe safe₁)
      (tuple_safe P captured fun boundVar => capturedSafe safe₁ boundVar))
    (fun safe₁ => ⟨Cells.unpack_defined _ (keptSafe safe₁) (Safe.var _),
      Reads.ofAssignment_defined _ _ fun boundVar => by
        rw [Assignment.get_subst]
        exact Safe.subst _ _ (fun inner => opening_safe cells' inner) (bodySafe safe₁ boundVar)⟩)

/-- Absorb with the family read off the score's fact. -/
noncomputable def absorbFamily {path binder : Site} {V stat obs : Ty} {b : Frame Δ Γ} {index : Var b.latents V}
    {weight : Val Γ (.real .nonneg)} {observation : Val Δ obs} {place : Val Δ stat}
    {cells' : Cells (stat :: Δ) b.latents} {family : CellFamily stat V obs}
    {reading : Val (b.latents ++ Δ) V} {observed : Val (b.latents ++ Δ) obs} {labels : List CellId}
    (scores : ScoresAt b weight reading family.likelihood observed)
    (reads : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (observes : PartialRenaming.renameOption observed (dropFront b.latents) = some observation)
    (observationSafe : Safe observation Measure.Set.univ)
    (rebase : Cells.Rebase family.toDrawFamily place b.cells index cells')
    (absorbs : family.Absorbs) :
    Deriv path binder .refl .refl b (Phrase.score weight)
      (Phrase.bind (Phrase.score (family.weight.subst (two place observation)))
        (Phrase.ret ((family.move.subst (two place observation)).weaken .unit)))
      ⟨b.latents, cells', .cons .unit (b.reads.weaken stat)⟩ labels labels :=
  .absorb scores reads observes observationSafe family rfl rebase absorbs

/-- Absorb at a family's store, from the family's own score fact. -/
noncomputable def absorbStore {path binder : Site} {V stat obs : Ty} {b : Frame Δ Γ} {index : Var b.latents V}
    {weight : Val Γ (.real .nonneg)} {observation : Val Δ obs} {place : Val Δ (.sum stat V)}
    {cells' : Cells (.sum stat V :: Δ) b.latents} {family : CellFamily stat V obs}
    {reading : Val (b.latents ++ Δ) V} {observed : Val (b.latents ++ Δ) obs} {labels : List CellId}
    (scores : ScoresAt b weight reading family.likelihood observed)
    (reads : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (observes : PartialRenaming.renameOption observed (dropFront b.latents) = some observation)
    (observationSafe : Safe observation Measure.Set.univ)
    (rebase : Cells.Rebase family.store.toDrawFamily place b.cells index cells')
    (absorbs : family.Absorbs) :
    Deriv path binder .refl .refl b (Phrase.score weight)
      (Phrase.bind (Phrase.score (family.store.weight.subst (two place observation)))
        (Phrase.ret ((family.store.move.subst (two place observation)).weaken .unit)))
      ⟨b.latents, cells', .cons .unit (b.reads.weaken (.sum stat V))⟩ labels labels :=
  absorbFamily (family := family.store) scores reads observes observationSafe rebase
    (family.store_absorbs absorbs)

/-- Empty selected cells are defined. -/
theorem cellsDefined_of_selected_nil {Δ : Ctx} :
    Cells.Defined (Δ := Δ) .nil → Cells.Defined (Δ := Δ) .nil :=
  fun _ => trivial

/-- Dropping a cell preserves cell definedness. -/
theorem cellsDefined_of_selected_drop {V : Ty} {L' L : Ctx}
    {cell : Cell Δ L V} {rest : Cells Δ L} {rest' : Cells Δ L'}
    (inner : rest.Defined → rest'.Defined) :
    (Cells.cons cell rest).Defined → rest'.Defined :=
  fun safe => inner safe.2.2

/-- Keeping a cell projects its place safety directly from the input cells. -/
theorem cellsDefined_of_selected_keep {V stat param : Ty} {L' L : Ctx}
    {family : DrawFamily stat V} {place : Val Δ param}
    {statistic : Val (param :: L) stat} {statistic' : Val (param :: L') stat}
    {rest : Cells Δ L} {rest' : Cells Δ L'}
    (statSafe : Safe statistic' Measure.Set.univ)
    (inner : rest.Defined → rest'.Defined) :
    (Cells.cons ⟨stat, family, param, place, statistic⟩ rest).Defined →
      (Cells.cons ⟨stat, family, param, place, statistic'⟩ rest').Defined :=
  fun safe => ⟨safe.1, statSafe, inner safe.2.2⟩

/-- Keeping a cell whose statistic is unchanged projects both place and statistic safety. -/
theorem cellsDefined_of_selected_keep_same {V stat param : Ty} {L : Ctx}
    {family : DrawFamily stat V} {place : Val Δ param}
    {statistic : Val (param :: L) stat}
    {rest rest' : Cells Δ L}
    (inner : rest.Defined → rest'.Defined) :
    (Cells.cons ⟨stat, family, param, place, statistic⟩ rest).Defined →
      (Cells.cons ⟨stat, family, param, place, statistic⟩ rest').Defined :=
  fun safe => ⟨safe.1, safe.2.1, inner safe.2.2⟩

/-- Thinning that drops the single latent at `index` from `L ++ Δ`. -/
def dropAtThin : (L : Ctx) → {V : Ty} → (index : Var L V) →
    Drops.Thin (L ++ Δ) (without (L ++ Δ) (inFront (Δ := Δ) index))
  | A :: L, _, .head => Drops.Thin.drop (L ++ Δ) (L ++ Δ) A (Drops.Thin.refl (L ++ Δ))
  | A :: L, _, .tail index =>
      Drops.Thin.keep (L ++ Δ) (without (L ++ Δ) (inFront (Δ := Δ) index)) A (dropAtThin L index)

theorem dropAtThin_rename : (L : Ctx) → {V : Ty} → (index : Var L V) →
    ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      (dropAtThin (Δ := Δ) L index).rename boundVar = dropAt (L ++ Δ) (inFront (Δ := Δ) index) boundVar
  | _ :: _, _, .head, _, .head => rfl
  | _ :: _, _, .head, _, .tail _ => rfl
  | _ :: _, _, .tail _, _, .head => rfl
  | _ :: L, _, .tail index, _, .tail boundVar => by
      change ((dropAtThin (Δ := Δ) L index).rename boundVar).map Var.tail = _
      rw [dropAtThin_rename L index boundVar]
      rfl

theorem unreadOutside_nil {V : Ty} {L : Ctx} {index : Var L V} {inner : Nat} :
    UnreadOutside (Reads.nil (Δ := Δ) (L := L)) index inner :=
  fun boundVar => nomatch boundVar

private theorem dropAt_inBack_isSome : (L : Ctx) → {V ty : Ty} → (index : Var L V) → (w : Var Δ ty) →
    (PartialRenaming.renameOption (Phrase.var (inBack L w)) (dropAt (L ++ Δ) (inFront (Δ := Δ) index))).isSome = true
  | _ :: _, _, _, .head, _ => rfl
  | _ :: L, _, _, .tail index, w => by
      have ih := dropAt_inBack_isSome L index w
      change (Option.map _ (Option.map Var.tail
        (dropAt (L ++ Δ) (inFront (Δ := Δ) index) (inBack L w)))).isSome = true
      cases h : dropAt (L ++ Δ) (inFront (Δ := Δ) index) (inBack L w) with
      | none =>
          simp [PartialRenaming.renameOption, h] at ih
      | some v => rfl

theorem unreadOutside_same {V : Ty} {L : Ctx} {ending : Suffix Γ Δ} {index : Var L V} {inner : Nat} :
    UnreadOutside (Reads.same (L := L) ending) index inner := fun boundVar _ =>
  dropAt_inBack_isSome L index (ending.var boundVar)

theorem unreadOutside_succ {V A : Ty} {L : Ctx} {value : Val (L ++ Δ) A} {rest : Reads Δ L Γ}
    {index : Var L V} {inner : Nat} (tail : UnreadOutside rest index inner) :
    UnreadOutside (.cons value rest) index (inner + 1) := fun boundVar reaches =>
  match boundVar with
  | .head => nomatch reaches
  | .tail boundVar => tail boundVar (Nat.le_of_succ_le_succ reaches)

theorem unreadOutside_cons {V A : Ty} {L : Ctx} {value : Val (L ++ Δ) A}
    {index : Var L V} {erased : Val (without (L ++ Δ) (inFront (Δ := Δ) index)) A}
    {rest : Reads Δ L Γ}
    (drops : Drops (L ++ Δ) (without (L ++ Δ) (inFront (Δ := Δ) index))
      (dropAtThin (Δ := Δ) L index) (.val A) value erased)
    (tail : UnreadOutside rest index 0) :
    UnreadOutside (.cons value rest) index 0 := fun boundVar _ =>
  match boundVar with
  | .head => by
      have eqThin : @Drops.Thin.rename _ _ (dropAtThin (Δ := Δ) L index) =
          @dropAt V (L ++ Δ) (inFront (Δ := Δ) index) := by
        funext ty bv
        exact dropAtThin_rename L index bv
      have sound := Drops.sound drops
      rw [eqThin] at sound
      show (PartialRenaming.renameOption value (dropAt (L ++ Δ) (inFront (Δ := Δ) index))).isSome = true
      rw [sound]
      rfl
  | .tail boundVar => tail boundVar (Nat.zero_le _)

/-- A block's end that settles a drawn stored cell and captures kept cells and residual values. -/
noncomputable def settleAt {path binder : Site} {V stat obs : Ty}
    {F : CellFamily stat V obs} {place : Val Δ (.sum stat V)} {rest : Cells Δ L}
    {reads : Reads Δ (V :: L) Γ} {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {M : Code Γ g A} {R : Code (V :: Δ) h B} {b₁ : Frame (B :: V :: Δ) (A :: Γ)}
    {cells' : Cells (B :: V :: Δ) L'} {cell : CellId} {others labels₁ : List CellId}
    (leaf : Deriv path binder .refl .refl ⟨L, rest.weaken V, Reads.forcedAt .head reads⟩ M R b₁
      others labels₁)
    (kept : Thin L' (Frame.hold F (.tail .head) b₁).latents)
    (selected : Cells.Selected kept (Frame.hold F (.tail .head) b₁).cells cells')
    (keptSafe : (Frame.hold F (.tail .head) b₁).Defined → cells'.Defined)
    (captured : Assignment (B :: V :: Δ) P) (body : Assignment (L' ++ (P ++ Δ₀)) (A :: Γ₀))
    (capturedSafe : (Frame.hold F (.tail .head) b₁).Defined → ∀ {ty : Ty} (boundVar : Var P ty),
      Safe (captured.get boundVar) Measure.Set.univ)
    (bodySafe : (Frame.hold F (.tail .head) b₁).Defined → ∀ {ty : Ty} (boundVar : Var (A :: Γ₀) ty),
      Safe (body.get boundVar) Measure.Set.univ)
    (captures : (Frame.hold F (.tail .head) b₁).Defined →
      RePPL.Inference.Marginal.Frame.Close.Through.each (packing kept captured (.cons residualBase)) body
        (restrict (Reads.vals _ (Frame.hold F (.tail .head) b₁).reads) sourceBase)) :
    Deriv path binder sourceBase residualBase
      ⟨V :: L, .cons (Cell.root F.store.toDrawFamily place) rest, reads⟩ M
      (Phrase.bind (drawAt F.store.toDrawFamily place)
        (Code.bind R (Code.ret (cells'.pack (tuple P captured)))))
      ⟨L', cells'.unpack (.var .head),
        Reads.ofAssignment (L := L') _ (body.subst (opening cells'))⟩
      (cell :: others) (selectLabels kept (cell :: labels₁)) :=
  .settle (place := place) (cell := cell)
    (after := ⟨L', cells'.unpack (.var .head),
      Reads.ofAssignment (L := L') _ (body.subst (opening cells'))⟩)
    leaf kept selected (fun _ => Cells.unpack_through _ (tuple P captured) _ rfl)
    (fun safe₁ {_} boundVar => by
      have capturedSafe : ∀ {ty : Ty} (boundVar : Var P ty), Safe (captured.get boundVar) Measure.Set.univ :=
        fun boundVar => capturedSafe safe₁ boundVar
      have packingSafe : ∀ {ty : Ty} (boundVar : Var (L' ++ (P ++ Δ₀)) ty),
          Safe (packing kept captured (.cons residualBase) boundVar) Measure.Set.univ :=
        fun boundVar => beside_safe _ _ _ capturedSafe (fun _ => Safe.var _) boundVar
      have read := RePPL.Inference.Marginal.Frame.Close.Through.subst
        (closing_safe kept _ (.cons residualBase)
          (Cells.pack_safe _ (keptSafe safe₁) (tuple_safe P captured capturedSafe)))
        (fun boundVar => opening_safe cells' boundVar) packingSafe
        (fun inner => opening_closing kept _ captured (.cons residualBase) (keptSafe safe₁) capturedSafe inner)
        (bodySafe safe₁ boundVar) (captures safe₁ boundVar)
      rw [Reads.vals_get, Reads.ofAssignment_subst, Assignment.get_subst]
      exact read)
    (fun safe₁ => Cells.pack_safe _ (keptSafe safe₁)
      (tuple_safe P captured fun boundVar => capturedSafe safe₁ boundVar))
    (fun safe₁ => ⟨Cells.unpack_defined _ (keptSafe safe₁) (Safe.var _),
      Reads.ofAssignment_defined _ _ fun boundVar => by
        rw [Assignment.get_subst]
        exact Safe.subst _ _ (fun inner => opening_safe cells' inner) (bodySafe safe₁ boundVar)⟩)

end RePPL.Inference.Marginal.Marginalize.DerivRules
