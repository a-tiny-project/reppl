module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Law

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Δ : Ctx} {A B : Ty} {g h : Grade}

theorem drawAll_safe : {L : Ctx} → (cells : Cells Δ L) → cells.Defined → {rest : Code (L ++ Δ) .prob A} →
    Safe rest Measure.Set.univ → Safe (Frame.drawAll cells rest) Measure.Set.univ
  | _, .nil, _, _, restSafe => restSafe
  | _, .cons cell cells, safe, _, restSafe =>
      drawAll_safe cells safe.2.2 (Safe.bind
        (Safe.subst _ _ (fun | .head => Safe.subst _ _ (cell.images_safe safe.1) safe.2.1)
          cell.family.drawSafe)
        restSafe)

theorem subst_head {L : Ctx} : (reads : Reads Δ L (A :: Γ)) → reads.subst .head = reads.head
  | .cons _ _ => rfl
  | .same _ => rfl

theorem law_drawAll : {L : Ctx} → (cells : Cells Δ L) → (safe : cells.Defined) →
    {rest : Code (L ++ Δ) .prob A} → (restSafe : Safe rest Measure.Set.univ) →
    (drawn : Safe (Frame.drawAll cells rest) Measure.Set.univ) → (point : (environment Δ).Carrier) →
    law (Frame.drawAll cells rest) drawn point =
      SFinite.bind (cells.law safe point)
        (Hom.comp (law rest restSafe)
          (Hom.comp (joinOf L) (Space.pair (Hom.identity _) (Hom.constant _ _ point))))
  | _, .nil, _, _, _, _, point => by
      show _ = SFinite.bind (SFinite.pure (Space.terminal SFinite.realSource) ()) _
      rw [SFinite.pure_bind]
      rfl
  | _, .cons (V := V') (L := L') cell cells, safe, rest, restSafe, drawn, point => by
      have imageSafe : Safe (cell.statistic.subst cell.images) Measure.Set.univ :=
        Safe.subst _ _ (cell.images_safe safe.1) safe.2.1
      have drawSafe : Safe (cell.family.draw.subst fun | .head => cell.statistic.subst cell.images)
          Measure.Set.univ := Safe.subst _ _ (fun | .head => imageSafe) cell.family.drawSafe
      refine (law_drawAll cells safe.2.2 (Safe.bind drawSafe restSafe) drawn point).trans ?_
      simp only [Cells.law]
      rw [SFinite.bindContext_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun latent => ?_
      show (law _ (Safe.bind drawSafe restSafe)).apply ((joinOf (Γ₀ := Δ) L').apply (latent, point)) = _
      show _ = SFinite.bind (SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (point, latent)) _
      rw [law_bind _ rest _ drawSafe restSafe, SFinite.bindContext_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr ?_ fun value => ?_
      · rw [factors_subst cell.family.draw _ (fun | .head => imageSafe)
          (Space.pair (Safe.Meaning.meaning _ imageSafe) (Hom.constant _ (environment []) ()))
          (fun _ _ boundVar => match boundVar with | .head => rfl) drawSafe cell.family.drawSafe]
        show law cell.family.draw cell.family.drawSafe (Safe.Meaning.meaning _ imageSafe _, ()) =
          law cell.family.draw cell.family.drawSafe
            (Safe.Meaning.meaning cell.statistic safe.2.1 (Safe.Meaning.meaning cell.place safe.1 point, latent), ())
        rw [cell.meaning_images safe.1 safe.2.1 imageSafe latent point]
      · show _ = SFinite.bind (SFinite.pure (environment (V' :: L')) (value, latent)) _
        rw [SFinite.pure_bind]
        rfl

theorem head_safe {L : Ctx} (reads : Reads Δ L (A :: Γ)) (safe : reads.Defined) :
    Safe reads.head Measure.Set.univ :=
  subst_head reads ▸ reads.allSafe safe .head

theorem meaning_head {L : Ctx} (reads : Reads Δ L (A :: Γ)) (safe : reads.Defined)
    (headSafe : Safe reads.head Measure.Set.univ) (latent : (environment L).Carrier)
    (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning reads.head headSafe (joinOf (Γ₀ := Δ) L (latent, residual)) =
      (reads.env safe (latent, residual)).1 := by
  have looked := reads.lookup_env safe latent residual .head
  revert headSafe
  rw [← subst_head reads]
  exact fun _ => looked

theorem readback_safe (b : Frame Δ (A :: Γ)) (safe : b.Defined) :
    Safe b.readback Measure.Set.univ :=
  drawAll_safe b.cells safe.cells (Safe.ret (head_safe b.reads safe.reads))

theorem law_readback (b : Frame Δ (A :: Γ)) (safe : b.Defined)
    (readSafe : Safe b.readback Measure.Set.univ) (point : (environment Δ).Carrier) :
    law b.readback readSafe point =
      SFinite.bind ((b.drawn safe).entry point) (Hom.comp (SFinite.unit _) (Space.first _ _)) := by
  have headSafe := head_safe b.reads safe.reads
  show law (Frame.drawAll b.cells (Code.ret b.reads.head)) readSafe point = _
  rw [law_drawAll b.cells safe.cells (Safe.ret headSafe) readSafe point,
    (b.drawn safe).entry_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun latent => ?_
  show law (Code.ret b.reads.head) _ (joinOf (Γ₀ := Δ) b.latents (latent, point)) =
    SFinite.bind (SFinite.pure _ ((b.drawn safe).read (latent, point))) _
  rw [law_ret _ _ headSafe, SFinite.pure_bind]
  exact congrArg (SFinite.pure _) (meaning_head b.reads safe.reads headSafe latent point)

theorem J.law {M : Code Γ g A} {R : Code Γ h B} {b' : Frame (B :: Γ) (A :: Γ)}
    (judgment : J .refl .refl (Frame.same Γ) M R b')
    (sourceSafe : Safe M Measure.Set.univ)
    (residualSafe : Safe (Code.bind R b'.readback) Measure.Set.univ) (input : (environment Γ).Carrier) :
    law M sourceSafe input = law (Code.bind R b'.readback) residualSafe input := by
  have sameSafe : (Frame.same Γ).Defined := ⟨trivial, trivial⟩
  obtain ⟨safe', judgment⟩ := judgment.holds sameSafe
  have square := Marg.top (Frame.same_entry sameSafe ▸ judgment) input
  have readSafe := readback_safe b' safe'
  have forget : Marginal.law M sourceSafe input =
      SFinite.bind (kept M judgment.sourceSafe
        (Space.productMap (Hom.identity (space A)) (Suffix.refl (Γ := Γ)).env) input)
        (Hom.comp (SFinite.unit _) (Space.first _ _)) := by
    rw [kept_apply, SFinite.bind_assoc]
    refine (SFinite.bind_unit (Marginal.law M sourceSafe input)).symm.trans ?_
    refine SFinite.bind_congr rfl fun result => ?_
    show _ = SFinite.bind (SFinite.pure (environment (A :: Γ)) (result, input)) _
    exact (SFinite.pure_bind (result, input)
      (Hom.comp (SFinite.unit (space A)) (Space.first (space A) (environment Γ)))).symm
  rw [forget, square, law_bind R b'.readback residualSafe judgment.residualSafe readSafe, kept_apply,
    SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun result => ?_
  show SFinite.bind (SFinite.pure (environment (B :: Γ)) (result, input)) _ = Marginal.law b'.readback readSafe (result, input)
  rw [SFinite.pure_bind, law_readback b' safe' readSafe]
  rfl

end RePPL.Inference.Marginal.Frame.Law
