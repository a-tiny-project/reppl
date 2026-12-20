module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.ADEV.Reverse.Unzip
public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Split
meta import Trust.Claim

@[expose] public section

/-! Reverse-mode `CodeSplit` for the reparameterized diagonal Normal draw
`Distributions.DiagonalNormal.generated`, using `Lin.map` for lane-wise scaling
by `draw[d] - μ[d]`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Measure
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

/-- Unzip a reparameterized diagonal Normal draw
`Distributions.DiagonalNormal.generated`. -/
@[trust_claim] noncomputable def CodeSplit.diagonalNormal {D : Nat} {context : Ctx}
    (environment : FirstOrderContext context)
    (substitution : Substitution [RePPL.Distributions.DiagonalNormal.Code.parameterType D] context)
    (measurable : MeasurableSubstitution
      (RePPL.Distributions.DiagonalNormal.Code.parameterEnvironment D) environment substitution)
    (dualEvidence : ValueEvidence (Dual.Core.dual_firstOrderContext environment)
      (Dual.Core.dual_firstOrder (RePPL.Distributions.DiagonalNormal.Code.parameterOrder D))
      (Dual.Core.dualValue (substitution .head)))
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked (RePPL.Distributions.DiagonalNormal.Code.parameterType D))
      (substitution .head) (measurable.pure .head)) :
    CodeSplit tracked (trivial : Tracked (ty% ℝ^[D])) ctxFree (.tensor [D] (.real .all))
      (Inference.ADEV.Distributions.DiagonalNormal.generated environment substitution dualEvidence) :=
  let paramTy := RePPL.Distributions.DiagonalNormal.Code.parameterType D
  let vecTy : Ty := .tensor [D] (.real .all)
  let vecFO : FirstOrder vecTy := .tensor [D] (.real .all)
  let vecFree : SumFree vecTy := .tensor [D] (.real .all)
  let argTape := Ty.product paramTy argSplit.saved
  let fullTy := Ty.product vecTy argTape
  let argTapeFO : FirstOrder argTape := argSplit.tapeType
  let argTapeTotal : argTape.total = true := argSplit.tape_total
  let fullTotal : fullTy.total = true := Bool.and_eq_true_iff.mpr ⟨vecFO.total, argTapeTotal⟩
  let drawSubst : Substitution [paramTy] (argTape :: context) :=
    fun v =>
      match v with
      | .head => Phrase.projectFirst (.var .head)
      | .tail v => nomatch v
  let drawSubstPure : ∀ {t} (v : Var [paramTy] t), Pure (drawSubst v) := fun v =>
    match v with
    | .head => projectFirst_pure_val (Inference.ADEV.Code.var_pure argTapeTotal _)
    | .tail v => nomatch v
  let drawCode : Code (argTape :: context) .prob vecTy :=
    (RePPL.Distributions.DiagonalNormal.Code.diagonalNormal (D := D)).subst drawSubst
  let drawInterp : FirstOrderInterpretation (FirstOrderContext.cons argTapeFO environment)
      vecFO drawCode :=
    (RePPL.Distributions.DiagonalNormal.Code.diagonalNormalReading D).subst
      (FirstOrderContext.cons argTapeFO environment) drawSubst
      (fun v => Meaning.Safe.of_pure (drawSubstPure v) _)
  let dPrimal : Code context .prob fullTy :=
    .bind (.ret argSplit.primalAndTape)
      (.bind drawCode (.ret (.pair (.var .head) (.var (.tail .head)))))
  let dPrimalInterp : FirstOrderInterpretation environment (.product vecFO argTapeFO) dPrimal :=
    (FirstOrderInterpretation.ret (o := argTapeFO) argSplit.primalAndTape_pure).bind
      (drawInterp.bind
        (FirstOrderInterpretation.ret
          (pair_pure_val (Inference.ADEV.Code.var_pure vecFO.total .head)
            (Inference.ADEV.Code.var_pure argTapeTotal _))))
  let headFull : TapeRead (fullTy :: context) fullTy := TapeRead.head fullTotal
  let drawRead : TapeRead (fullTy :: context) vecTy := headFull.first
  let argRead : TapeRead (fullTy :: context) argTape := headFull.second
  let meanRead : TapeRead (fullTy :: context) vecTy := argRead.first.first
  let laneCtx := Ty.index [D] :: fullTy :: context
  let renLane : Renaming (fullTy :: context) laneCtx := Renaming.weaken (.index [D])
  let drawLane : TapeRead laneCtx (.real .all) :=
    ⟨Phrase.tensorIndex (drawRead.rename renLane).value (.var .head),
      Bool.and_eq_true_iff.mpr ⟨(drawRead.rename renLane).pure, rfl⟩⟩
  let meanLane : TapeRead laneCtx (.real .all) :=
    ⟨Phrase.tensorIndex (meanRead.rename renLane).value (.var .head),
      Bool.and_eq_true_iff.mpr ⟨(meanRead.rename renLane).pure, rfl⟩⟩
  let diffLane : TapeRead laneCtx (.real .all) :=
    ⟨Phrase.binary .sub drawLane.value meanLane.value,
      Bool.and_eq_true_iff.mpr ⟨drawLane.pure, meanLane.pure⟩⟩
  let scaleRho : Lin (fullTy :: context) vecTy
      (fun r => ((substitution .head).eval base (measurable.pure .head) r.2).2)
      vecTy (fun r => r.1.1) :=
    .map
      (.compose (.transport (.real .all))
        (.scale diffLane))
  let dRes : Lin (fullTy :: context) (ctxTy context) (fun r => Env.toTy r.2)
      (.product vecTy (.real .all))
      (fun r => (r.1.1, (⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩ : TapeRead (fullTy :: context) (.real .all)).at r)) :=
    .pair
      (.compose
        (.unpair (.transport vecFree) scaleRho)
        (argSplit.residual
          (fun (r : Env base (fullTy :: context)) => r.2)
          (TapeSubst.root fullTy context)
          argRead))
      .zero
  let dReads : dRes.Reads := by
    dsimp only [dRes, scaleRho, Lin.Reads, Lin.Every]
    exact ⟨freeEnds ctxFree (.product vecFree (.real .all)),
      ⟨freeEnds ctxFree vecFree,
        ⟨freeEnds (.product vecFree vecFree) vecFree,
          freeEnds vecFree vecFree,
          ⟨freeEnds vecFree vecFree,
            freeEnds (.real .all) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.real .all) (.real .all)⟩⟩,
        argSplit.reads _ _ _⟩,
      freeEnds ctxFree (.real .all)⟩
  { tape := argTape
    tapeType := argTapeFO
    primal := dPrimal
    primalInterp := dPrimalInterp
    weight := ⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩
    residual := dRes
    reads := dReads
    reconstructs := fun point direction => by
      have hStage := (Inference.ADEV.Distributions.DiagonalNormal.Split.diagonalNormalStaging
        environment substitution measurable dualEvidence argSplit.toValueStaging).reconstructs
        point direction
      refine hStage.trans ?_
      have hPrimalLaw :
          dPrimalInterp.kernel point =
          ((RePPL.Distributions.DiagonalNormal.Code.diagonalNormalReading D).kernel
            ((substitution .head).eval base (measurable.pure .head) point, ())).map
            (fun draw => (draw, argSplit.primalAndTape.eval base argSplit.primalAndTape_pure point))
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)) := by
        erw [FirstOrderInterpretation.kernel_ret_bind argTapeFO argSplit.primalAndTape_pure _
            (drawInterp.bind (FirstOrderInterpretation.ret
              (pair_pure_val (Inference.ADEV.Code.var_pure vecFO.total .head)
                (Inference.ADEV.Code.var_pure argTapeTotal _)))),
          Inference.ADEV.Rules.bind_return_apply vecFO _
            (pair_pure_val (Inference.ADEV.Code.var_pure vecFO.total .head)
              (Inference.ADEV.Code.var_pure argTapeTotal _)) _,
          FirstOrderInterpretation.kernel_subst_apply drawInterp
            (RePPL.Distributions.DiagonalNormal.Code.diagonalNormalReading D) drawSubstPure
            (fun v => Meaning.Safe.of_pure (drawSubstPure v) _)]
        have hSub : Substitution.eval base drawSubst drawSubstPure
            (argSplit.primalAndTape.eval base argSplit.primalAndTape_pure point, point) =
            ((substitution .head).eval base (measurable.pure .head) point, ()) := by
          refine Prod.ext ?_ rfl
          change (Phrase.projectFirst (.var .head)).eval base
            (projectFirst_pure_val (Inference.ADEV.Code.var_pure argTapeTotal _))
            (argSplit.primalAndTape.eval base argSplit.primalAndTape_pure point, point) = _
          simp only [phrase_eval, Var.get]
          exact argSplit.primal_eq point
        rw [hSub]
        refine Measure.map_congr_function _ _ _ (funext fun draw => ?_)
        simp only [phrase_eval, Var.get]
      rw [hPrimalLaw]
      refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
      dsimp only [Inference.ADEV.Distributions.DiagonalNormal.Split.diagonalNormalStaging,
        Staging.reparameterized, Inference.ADEV.Distributions.DiagonalNormal.Split.primalLaw]
      rw [Kernel.precomp_apply]
      change (((RePPL.Distributions.DiagonalNormal.Code.diagonalNormalReading D).kernel.precomp
          (fun parameters => (parameters, ()))
          (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ()))).toFun _).map _ _ = _
      rw [Kernel.precomp_apply]
      refine Measure.map_congr_function _ _ _ (funext fun draw => ?_)
      let argVal := argSplit.primalAndTape.eval base argSplit.primalAndTape_pure point
      let st : Env base (fullTy :: context) := ((draw, argVal), point)
      have hArgEq :
          (argSplit.residual (fun (r : Env base (fullTy :: context)) => r.2)
            (TapeSubst.root fullTy context) argRead).denote st direction =
          argSplit.rootResidual.denote (argVal, point) direction := by
        have h1 := argSplit.dual_eq (fun (r : Env base (fullTy :: context)) => r.2)
          (TapeSubst.root fullTy context) argRead st direction
          (TapeSubst.root_agrees fullTy context st) (by rw [TapeRead.second_at, TapeRead.head_at])
        have h2 := argSplit.dual_root point direction
        have hEq := h1.symm.trans h2
        simp only [zip, ty_walk, zipAlgebra, zipLane] at hEq
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · exact congrArg (fun p => (p.1 i).2) hEq
        · exact congrArg (fun p => (p.2 i).2) hEq
      have hDraw : drawRead.at st = draw := by
        dsimp only [drawRead, headFull, st]
        rw [TapeRead.first_at, TapeRead.head_at]
      have hMean : meanRead.at st = ((substitution .head).eval base (measurable.pure .head) point).1 := by
        rw [TapeRead.first_at, TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
        exact congrArg Prod.fst (argSplit.primal_eq point)
      have hDiff : ∀ (i : Shape.Index [D]),
          (diffLane.at (i, st)).val =
            Dedekind.sub (draw i).val (((substitution .head).eval base (measurable.pure .head) point).1 i).val := fun i => by
        simp only [diffLane, drawLane, meanLane, TapeRead.at, phrase_eval, BinaryOp.eval, Var.get]
        have hD : (drawRead.rename renLane).at (i, st) = draw := by
          rw [TapeRead.rename_at, Renaming.eval_weaken, hDraw]
        have hM : (meanRead.rename renLane).at (i, st) =
            ((substitution .head).eval base (measurable.pure .head) point).1 := by
          rw [TapeRead.rename_at, Renaming.eval_weaken, hMean]
        change Dedekind.sub ((drawRead.rename renLane).at (i, st) i).val
            ((meanRead.rename renLane).at (i, st) i).val = _
        rw [hD, hM]
      simp only [Inference.ADEV.Distributions.DiagonalNormal.Split.drawPrimal,
        Inference.ADEV.Distributions.DiagonalNormal.Split.drawSlope, ValueSplit.toValueStaging,
        TapeRead.at, phrase_eval, LiteralForm.denote,
        zip, ty_walk, zipAlgebra, zipLane]
      refine Prod.ext (funext fun i => Prod.ext rfl (Subtype.ext ?_))
        (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
      · simp only [dRes, scaleRho, Carrier.Stock.Real.realLift]
        change Dedekind.add _ _ =
          Dedekind.add
            (((argSplit.residual (fun r : Env base (fullTy :: context) => r.2)
              (TapeSubst.root fullTy context) argRead).denote st direction).1 i).val
            (Dedekind.mul (diffLane.at (i, st)).val
              (((argSplit.residual (fun r : Env base (fullTy :: context) => r.2)
                (TapeSubst.root fullTy context) argRead).denote st direction).2 i).val)
        rw [hArgEq, hDiff i]
      · dsimp only [dRes, Lin.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]
        exact Dedekind.ofRat_zero }

theorem CodeSplit.diagonalNormal_isUnweighted {D : Nat} {context : Ctx}
    (environment : FirstOrderContext context)
    (substitution : Substitution [RePPL.Distributions.DiagonalNormal.Code.parameterType D] context)
    (measurable : MeasurableSubstitution
      (RePPL.Distributions.DiagonalNormal.Code.parameterEnvironment D) environment substitution)
    (dualEvidence : ValueEvidence (Dual.Core.dual_firstOrderContext environment)
      (Dual.Core.dual_firstOrder (RePPL.Distributions.DiagonalNormal.Code.parameterOrder D))
      (Dual.Core.dualValue (substitution .head)))
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked (RePPL.Distributions.DiagonalNormal.Code.parameterType D))
      (substitution .head) (measurable.pure .head)) :
    (CodeSplit.diagonalNormal environment substitution measurable dualEvidence (ctxFree := ctxFree) argSplit).IsUnweighted where
  weight_one _ _ := by
    simp only [CodeSplit.diagonalNormal, TapeRead.at, phrase_eval]
    rfl
  tangent_zero _ _ _ := by
    dsimp only [CodeSplit.diagonalNormal, Lin.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]

end RePPL.Inference.ADEV.Reverse.Unzip
