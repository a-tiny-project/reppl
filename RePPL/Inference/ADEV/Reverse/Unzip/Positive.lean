module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Unzip.Value
public import Probability.Real.Grind.Basic
meta import Trust.Claim

@[expose] public section

/-! Positive-guarded `clamp` and `classify` pure-value splits.

Provides `ValueSplit.clampPositive` and `ValueSplit.classifyPositive` for
expressions proven strictly positive everywhere, keeping positive-guarded
normalization layers (`RMSNorm`, `LayerNorm`) linear in reverse mode. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

/-- Split `UnaryOp.clamp` (`toNNReal x`) when `x` is strictly positive
everywhere: `clamp` is the identity on positive reals with derivative `1`,
requiring no extra tape beyond `x`. -/
@[trust_claim] noncomputable def ValueSplit.clampPositive {context : Ctx}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure)
    (hPos : ∀ env, Dedekind.lt Dedekind.zero (x.eval base xPure env).val) :
    ValueSplit tracked (trivial : Tracked (.real .nonneg)) (Phrase.unary .clamp x) xPure :=
  let xTape := Ty.product (.real .all) sX.saved
  let primal : Val context (.product (.real .nonneg) xTape) :=
    Linear.Phrase.letIn sX.primalAndTape
      (Phrase.pair (Phrase.unary .clamp (Phrase.projectFirst (Phrase.var .head))) (Phrase.var .head))
  let primalPure : Pure primal :=
    letIn_pure_val sX.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _))
        (Inference.ADEV.Code.var_pure sX.tape_total _))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.unary .clamp x).eval base xPure env,
          sX.primalAndTape.eval base sX.primalAndTape_pure env) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk (congrArg (UnaryOp.eval base .clamp) (sX.primal_eq env)) rfl
  { free := .real .nonneg
    firstOrder := .real .nonneg
    saved := xTape
    savedType := sX.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      .compose
        (.leaf (.real (domain := .all) rfl) (.real (domain := .nonneg) rfl)
          (sourcePoint := fun t => x.eval base xPure (env t))
          (targetPoint := fun t => (Phrase.unary .clamp x).eval base xPure (env t)))
        (sX.residual env envSubst tape.second)
    reads := fun env envSubst tape =>
      PProd.mk (freeEnds ctxFree (.real .nonneg))
        (PProd.mk (freeEnds (.real .all) (.real .nonneg)) (sX.reads _ _ _))
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hX := sX.dual_eq env envSubst tape.second recorded dir envAgrees (by
        rw [TapeRead.second_at, hTape])
      have hGt : Dedekind.lt (base.rat 0) (x.eval base xPure (env recorded)).val := by
        have h0 : base.rat 0 = Dedekind.zero := Dedekind.ofRat_zero
        rw [h0]
        exact hPos (env recorded)
      have hLtTrue : base.lt (base.rat 0) (x.eval base xPure (env recorded)).val = true :=
        @decide_eq_true _ (Classical.propDecidable _) hGt
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.clamp, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote,
        Ty.share, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      dsimp only [Lin.denote, Fiber.ofReal, Fiber.toReal, Lane.ofReal, Lane.toReal,
        Carrier.Stock.Real.realLift]
      rw [hLtTrue]
      rfl }

/-- Split `valueSumCases (classify .positive x) leftArm rightArm` when `x` is
strictly positive everywhere: the `inr` branch is always taken, so the split
reduces to a shared positive `let` binding of `x` into `rightArm`. -/
@[trust_claim] noncomputable def ValueSplit.classifyPositive {context : Ctx} {res : Ty}
    {tracked : TrackedCtx context} {resTracked : Tracked res}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure)
    (hPos : ∀ env, Dedekind.lt Dedekind.zero (x.eval base xPure env).val)
    (leftArm : Val (.unit :: context) res) (leftPure : Pure leftArm)
    {rightArm : Val (.real .positive :: context) res} {rightPure : Pure rightArm}
    (sR : ValueSplit (⟨trivial, tracked⟩ : TrackedCtx (.real .positive :: context)) resTracked
      rightArm rightPure) :
    ValueSplit tracked resTracked
      (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm)
      (Bool.and_eq_true_iff.mpr ⟨xPure, Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩⟩) :=
  let fullPure : Pure (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm) :=
    Bool.and_eq_true_iff.mpr ⟨xPure, Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩⟩
  let xTape := Ty.product (.real .all) sX.saved
  let rTape := Ty.product res sR.saved
  let savedTy := Ty.product xTape rTape
  let defaultPos : Val (.unit :: xTape :: context) (.real .positive) := Phrase.rat .positive ⟨1, by decide⟩
  let fallbackSub : Substitution (.real .positive :: context) (.unit :: xTape :: context) :=
    fun v =>
      match v with
      | .head => defaultPos
      | .tail v => Phrase.var (.tail (.tail v))
  let fallbackSubAdmits : Substitution.Admits fallbackSub := fun {_} v ht =>
    match v with
    | .head => rfl
    | .tail _ => ht
  let fallbackArm : Val (.unit :: xTape :: context) (.product res savedTy) :=
    Linear.Phrase.letIn (sR.primalAndTape.subst fallbackSub)
      (Phrase.pair (Phrase.projectFirst (.var .head))
        (Phrase.pair (.var (.tail (.tail .head))) (.var .head)))
  let posArm : Val (.real .positive :: xTape :: context) (.product res savedTy) :=
    Linear.Phrase.letIn (sR.primalAndTape.rename (Renaming.lift (Renaming.weaken xTape)))
      (Phrase.pair (Phrase.projectFirst (.var .head))
        (Phrase.pair (.var (.tail (.tail .head))) (.var .head)))
  let primal : Val context (.product res savedTy) :=
    Linear.Phrase.letIn sX.primalAndTape
      (Phrase.valueSumCases (Phrase.unary (.classify .positive) (Phrase.projectFirst (.var .head)))
        fallbackArm posArm)
  let rTapeTotal : rTape.total = true := sR.tape_total
  let fallbackPure : Pure fallbackArm :=
    letIn_pure_val (Phrase.admitted_subst sR.primalAndTape fallbackSubAdmits sR.primalAndTape_pure)
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure rTapeTotal _))
        (pair_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _)
          (Inference.ADEV.Code.var_pure rTapeTotal _)))
  let posPure : Pure posArm :=
    letIn_pure_val ((Phrase.admitted_rename sR.primalAndTape _).trans sR.primalAndTape_pure)
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure rTapeTotal _))
        (pair_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _)
          (Inference.ADEV.Code.var_pure rTapeTotal _)))
  let primalPure : Pure primal :=
    letIn_pure_val sX.primalAndTape_pure
      (Bool.and_eq_true_iff.mpr
        ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _),
          Bool.and_eq_true_iff.mpr ⟨fallbackPure, posPure⟩⟩)
  let posOf : Env base context → (Ty.real .positive).denote base := fun env =>
    ⟨(x.eval base xPure env).val, hPos env⟩
  let hClassify : ∀ env,
      base.classify .positive (x.eval base xPure env).val = Sum.inr (posOf env) := fun env =>
    RePPL.Ch.Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) (hPos env)
  let hValEval : ∀ env,
      (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm).eval base fullPure env =
        rightArm.eval base rightPure (posOf env, env) := fun env => by
    simp only [phrase_eval, UnaryOp.eval]
    rw [hClassify env]
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (rightArm.eval base rightPure (posOf env, env),
          (sX.primalAndTape.eval base sX.primalAndTape_pure env,
            sR.primalAndTape.eval base sR.primalAndTape_pure (posOf env, env))) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get, UnaryOp.eval]
    rw [sX.primal_eq env, hClassify env]
    dsimp only
    have hRen :
        (Phrase.rename sR.primalAndTape (Renaming.lift (Renaming.weaken xTape))).eval base
          ((Phrase.admitted_rename sR.primalAndTape _).trans sR.primalAndTape_pure)
          (posOf env, sX.primalAndTape.eval base sX.primalAndTape_pure env, env) =
        sR.primalAndTape.eval base sR.primalAndTape_pure (posOf env, env) := by
      rw [Phrase.eval_rename]
      dsimp only [JDen.comap]
      rw [Renaming.eval_lift, Renaming.eval_weaken]
    rw [hRen]
    simp only [Ty.share]
    exact Interface.congrBoth Prod.mk (sR.primal_eq (posOf env, env)) rfl
  let targetTy := Ty.product res savedTy
  let targetFO : FirstOrder targetTy := .product sR.firstOrder (.product sX.tapeType sR.tapeType)
  { free := sR.free
    firstOrder := sR.firstOrder
    saved := savedTy
    savedType := .product sX.tapeType sR.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => (congrArg Prod.fst (hPrimalEval env)).trans (hValEval env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let extCtx := targetTy :: tapeContext
      let env' : Env base extCtx → Env base context := fun e => env e.2
      let tHead : TapeRead extCtx targetTy := TapeRead.head targetFO.total
      let xRead : TapeRead extCtx xTape := tHead.second.first
      let rRead : TapeRead extCtx rTape := tHead.second.second
      let posExpr : Val extCtx (.real .positive) :=
        Phrase.valueSumCases (Phrase.unary (.classify .positive) xRead.first.value)
          (Phrase.rat .positive ⟨1, by decide⟩) (.var .head)
      let posExprPure : Pure posExpr :=
        Bool.and_eq_true_iff.mpr ⟨xRead.first.pure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
      let extSubst : TapeSubst (.real .positive :: context) extCtx :=
        TapeSubst.cons ⟨posExpr, posExprPure⟩ (envSubst.weaken targetTy)
      let extEnv : Env base extCtx → Env base (.real .positive :: context) :=
        fun e => (posOf (env' e), env' e)
      let toPos : Lin extCtx (.real .all) (fun e => x.eval base xPure (env' e))
          (.real .positive) (fun e => posOf (env' e)) :=
        .leaf (.real (domain := .all) rfl) (.real (domain := .positive) rfl)
      let resX : Lin extCtx (ctxTy context) (fun e => Env.toTy (env' e))
          (.real .positive) (fun e => posOf (env' e)) :=
        .compose toPos (sX.residual env' (envSubst.weaken targetTy) xRead)
      let resR : Lin extCtx (ctxTy (.real .positive :: context)) (fun e => Env.toTy (extEnv e))
          res (fun e => rightArm.eval base rightPure (extEnv e)) :=
        sR.residual extEnv extSubst rRead
      let bodyLin : Lin extCtx (ctxTy context) (fun e => Env.toTy (env' e))
          res (fun e => (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm).eval base fullPure (env' e)) :=
        .compose (.transport sR.free)
          (.compose resR (.pair resX .id))
      .withLocal (sourcePoint := fun e => Env.toTy (env' e))
        (targetPoint := fun e => (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm).eval base fullPure (env' e))
        tape bodyLin
    reads := fun env envSubst tape => by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree sR.free,
        freeEnds ctxFree sR.free,
        freeEnds sR.free sR.free,
        freeEnds ctxFree sR.free,
        sR.reads _ _ _,
        ⟨freeEnds ctxFree (.product (.real .positive) ctxFree),
          ⟨freeEnds ctxFree (.real .positive),
            freeEnds (.real .all) (.real .positive),
            sX.reads _ _ _⟩,
          freeEnds ctxFree ctxFree⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let extCtx := targetTy :: tapeContext
      let env' : Env base extCtx → Env base context := fun e => env e.2
      let st : Env base extCtx := (tape.at recorded, recorded)
      let tHead : TapeRead extCtx targetTy := TapeRead.head targetFO.total
      let xRead : TapeRead extCtx xTape := tHead.second.first
      let rRead : TapeRead extCtx rTape := tHead.second.second
      let posExpr : Val extCtx (.real .positive) :=
        Phrase.valueSumCases (Phrase.unary (.classify .positive) xRead.first.value)
          (Phrase.rat .positive ⟨1, by decide⟩) (.var .head)
      let posExprPure : Pure posExpr :=
        Bool.and_eq_true_iff.mpr ⟨xRead.first.pure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
      let extSubst : TapeSubst (.real .positive :: context) extCtx :=
        TapeSubst.cons ⟨posExpr, posExprPure⟩ (envSubst.weaken targetTy)
      let extEnv : Env base extCtx → Env base (.real .positive :: context) :=
        fun e => (posOf (env' e), env' e)
      have hTape : tape.at recorded =
          (rightArm.eval base rightPure (posOf (env recorded), env recorded),
            (sX.primalAndTape.eval base sX.primalAndTape_pure (env recorded),
              sR.primalAndTape.eval base sR.primalAndTape_pure (posOf (env recorded), env recorded))) :=
        consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base (envSubst.weaken targetTy).subst (env recorded) st :=
        TapeSubst.weaken_agrees targetTy envSubst envAgrees (tape.at recorded)
      have hXRead : xRead.at st = sX.primalAndTape.eval base sX.primalAndTape_pure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape]
      have hRRead : rRead.at st =
          sR.primalAndTape.eval base sR.primalAndTape_pure (posOf (env recorded), env recorded) := by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape]
      have hPosExpr : posExpr.eval base posExprPure st = posOf (env recorded) := by
        change (Phrase.valueSumCases (Phrase.unary (.classify .positive) xRead.first.value)
          (Phrase.rat .positive ⟨1, by decide⟩) (.var .head)).eval base posExprPure st = _
        simp only [phrase_eval, UnaryOp.eval]
        have hXFst : xRead.first.value.eval base xRead.first.pure st =
            x.eval base xPure (env recorded) := by
          change xRead.first.at st = _
          rw [TapeRead.first_at, hXRead, sX.primal_eq]
        rw [hXFst, hClassify (env recorded)]
        simp only [phrase_eval, Var.get]
      have hExtAgrees : Substitution.Agrees base extSubst.subst (extEnv st) st :=
        TapeSubst.cons_agrees ⟨posExpr, posExprPure⟩ (envSubst.weaken targetTy) hPosExpr hAgrees'
      have hX := sX.dual_eq env' (envSubst.weaken targetTy) xRead st dir hAgrees' hXRead
      have hR := sR.dual_eq extEnv extSubst rRead st
        (Fiber.ofReal (.real (domain := .positive))
          (Fiber.toReal (.real (domain := .all))
            ((sX.residual env' (envSubst.weaken targetTy) xRead).denote st dir)),
          dir)
        hExtAgrees hRRead
      have hDualClassify :
          (Dual.Core.dualValue (Phrase.unary (.classify .positive) x)).eval base
            (Dual.Core.dualValue_pure (value := Phrase.unary (.classify .positive) x) xPure)
            (zipEnv tracked (env recorded) dir) =
          Sum.inr
            (posOf (env recorded),
              Carrier.Stock.Real.realLift
                ((sX.residual env' (envSubst.weaken targetTy) xRead).denote st dir).val) := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
          Dual.Core.Body.toPositive, phrase_eval, Var.get, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
        rw [hX, hClassify (env recorded)]
        rfl
      have hDualBody :
          (Dual.Core.dualValue (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm)).eval base
            (Dual.Core.dualValue_pure fullPure) (zipEnv tracked (env recorded) dir) =
          (Phrase.valueSumCases
            (Dual.Core.dualValue (Phrase.unary (.classify .positive) x))
            (Dual.Core.dualValue leftArm)
            (Dual.Core.dualValue rightArm)).eval base
            (Bool.and_eq_true_iff.mpr
              ⟨Dual.Core.dualValue_pure (value := Phrase.unary (.classify .positive) x) xPure,
                Bool.and_eq_true_iff.mpr ⟨Dual.Core.dualValue_pure leftPure, Dual.Core.dualValue_pure rightPure⟩⟩)
            (zipEnv tracked (env recorded) dir) := rfl
      rw [hDualBody]
      simp only [phrase_eval]
      rw [hDualClassify]
      dsimp only
      refine hR.trans ?_
      dsimp only [Lin.denote]
      have hZip : ∀ {a b : res.denote base} (h : a = b) (f : Fiber res a),
          zip resTracked a f = zip resTracked b (Fiber.transport sR.free b f) := fun h f => by
        subst h
        rw [Fiber.transport_self]
      exact hZip (hValEval (env recorded)).symm _ }

end RePPL.Inference.ADEV.Reverse.Unzip
