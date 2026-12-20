module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Unzip.Value
public import Probability.Real.Grind.Basic
meta import Trust.Claim

@[expose] public section

/-! Unary and binary arithmetic pure-value splits.

Every nonlinear primitive (`tanh`, `exp`, `log`, `log1p`, `sqrt`, `sin`, `cos`,
`atan`, `logNormalCdf`, `mul`, `div`) `let`-binds its primal input or output
once onto the primal tape and reads it via a local tape variable in the
residual. `tanh` uses `Lin.tanhDeriv` directly. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

/-! ### Real leaf helpers -/

/-- Widen a real value in domain `d` to `.all`, emitting zero syntax when `d = .all`. -/
def widenRealToAll {context : Ctx} : {d : Domain} → Val context (.real d) → Val context (.real .all)
  | .all, x => x
  | .nonneg, x => Phrase.unary (.widen (Domain.le_all .nonneg)) x
  | .positive, x => Phrase.unary (.widen (Domain.le_all .positive)) x
  | .nonzero, x => Phrase.unary (.widen (Domain.le_all .nonzero)) x
  | .aboveMinusOne, x => Phrase.unary (.widen (Domain.le_all .aboveMinusOne)) x
  | .unitInterval, x => Phrase.unary (.widen (Domain.le_all .unitInterval)) x

theorem widenRealToAll_pure {context : Ctx} :
    {d : Domain} → {x : Val context (.real d)} → Pure x → Pure (widenRealToAll x)
  | .all, _, p => p
  | .nonneg, _, p | .positive, _, p | .nonzero, _, p
  | .aboveMinusOne, _, p | .unitInterval, _, p => p

theorem widenRealToAll_eval_val {context : Ctx} :
    {d : Domain} → (x : Val context (.real d)) → (xPure : Pure x) →
    (pure : Pure (widenRealToAll x)) → (env : Env base context) →
    ((widenRealToAll x).eval base pure env).val = (x.eval base xPure env).val
  | .all, _, _, _, _ => rfl
  | .nonneg, _, _, _, _ | .positive, _, _, _, _ | .nonzero, _, _, _, _
  | .aboveMinusOne, _, _, _, _ | .unitInterval, _, _, _, _ => by
      simp only [widenRealToAll, phrase_eval, UnaryOp.eval]

/-- Build a `Lin.leaf` cast between moving real domains. -/
abbrev realLeafCast {context : Ctx} {d1 d2 : Domain}
    (l1 : RealLeaf (.real d1)) (l2 : RealLeaf (.real d2))
    {p1 : Env base context → (Ty.real d1).denote base}
    {p2 : Env base context → (Ty.real d2).denote base} :
    Lin context (.real d1) p1 (.real d2) p2 :=
  Lin.leaf l1 l2

/-- Negative-one scaling linear map on `ℝ`. -/
abbrev negScaleLin {context : Ctx} {point : Env base context → (Ty.real .all).denote base} :
    Lin context (.real .all) point (.real .all) point :=
  Lin.scale ⟨Phrase.rat .all ⟨-1, rfl⟩, rfl⟩

private theorem neg_eq_mul_neg_one (x : selection.Carrier) :
    Dedekind.neg x = Dedekind.mul (base.rat (-1)) x := by
  have hM1 : base.rat (-1) = Dedekind.neg Dedekind.one := by
    have h := Dedekind.ofRat_neg (1 : Rat)
    change selection.ofRat (-1) = Dedekind.neg Dedekind.one
    rw [h, Dedekind.ofRat_one]
  rw [hM1]
  real_grind

private theorem sub_eq_add_mul_neg_one (x y : selection.Carrier) :
    Dedekind.sub x y = Dedekind.add x (Dedekind.mul (base.rat (-1)) y) := by
  rw [Dedekind.sub_eq_add_neg, neg_eq_mul_neg_one]

private theorem div_eq_mul_inv (x y : selection.Carrier) (_hy : y ≠ Dedekind.zero) :
    Dedekind.div x y = Dedekind.mul (Dedekind.div (base.rat 1) y) x := by
  have h1 : base.rat 1 = Dedekind.one := Dedekind.ofRat_one
  rw [h1]
  real_grind

private theorem div_rule_linear (q y dx dy : selection.Carrier) (_hy : y ≠ Dedekind.zero) :
    Dedekind.div (Dedekind.sub dx (Dedekind.mul q dy)) y =
      Dedekind.add
        (Dedekind.mul (Dedekind.div (base.rat 1) y) dx)
        (Dedekind.mul (Dedekind.div (Dedekind.neg q) y) dy) := by
  have h1 : base.rat 1 = Dedekind.one := Dedekind.ofRat_one
  rw [h1]
  real_grind

/-! ### Generic scalar unary split combinators -/

/-- Split a smooth scalar unary op whose derivative is computed from its taped
primal output `y = op x` (evaluating `op x` once and binding `y` once). -/
noncomputable def ValueSplit.unaryByOutput {context : Ctx} {dIn dOut : Domain}
    (op : UnaryOp (.real dIn) (.real dOut))
    (inLeaf : RealLeaf (.real dIn)) (outLeaf : RealLeaf (.real dOut))
    (slope : Val (.real dOut :: context) (.real .all)) (slopePure : Pure slope)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real dIn)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure)
    (hDual : ∀ (env : Env base context) (dir : EnvFiber context env)
      (dx : Fiber (.real dIn) (x.eval base xPure env)),
      (Dual.Core.dualValue x).eval base (Dual.Core.dualValue_pure xPure) (zipEnv tracked env dir) =
        zip (trivial : Tracked (.real dIn)) (x.eval base xPure env) dx →
      (Dual.Core.dualValue (Phrase.unary op x)).eval base (Dual.Core.dualValue_pure xPure)
          (zipEnv tracked env dir) =
        zip (trivial : Tracked (.real dOut))
          ((Phrase.unary op x).eval base xPure env)
          (Fiber.ofReal outLeaf
            (Dedekind.mul
              (slope.eval base slopePure ((Phrase.unary op x).eval base xPure env, env)).val
              (Fiber.toReal inLeaf dx)))) :
    ValueSplit tracked (trivial : Tracked (.real dOut)) (Phrase.unary op x) xPure :=
  let xTape := Ty.product (.real dIn) sX.saved
  let fullTy := Ty.product (.real dOut) xTape
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sX.primalAndTape
      (Phrase.pair (Phrase.unary op (Phrase.projectFirst (Phrase.var .head))) (Phrase.var .head))
  let primalPure : Pure primal :=
    letIn_pure_val sX.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _))
        (Inference.ADEV.Code.var_pure sX.tape_total _))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.unary op x).eval base xPure env,
          sX.primalAndTape.eval base sX.primalAndTape_pure env) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk (congrArg (op.eval base) (sX.primal_eq env)) rfl
  { free := .real dOut
    firstOrder := .real dOut
    saved := xTape
    savedType := sX.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let slopeRead : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Linear.Phrase.letIn t.first.value ((subst'.lift (.real dOut)).applyVal slope slopePure).value,
          letIn_pure_val t.first.pure ((subst'.lift (.real dOut)).applyVal slope slopePure).pure⟩
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.unary op x).eval base xPure (env st.2))
        tape
        (.compose
          (.leaf (.real (domain := .all)) outLeaf
            (sourcePoint := fun st => Carrier.Stock.Real.realLift (x.eval base xPure (env' st)).val)
            (targetPoint := fun st => (Phrase.unary op x).eval base xPure (env' st)))
          (.compose
            (.scale slopeRead)
            (.compose
              (.leaf inLeaf (.real (domain := .all))
                (sourcePoint := fun st => x.eval base xPure (env' st))
                (targetPoint := fun st => Carrier.Stock.Real.realLift (x.eval base xPure (env' st)).val))
              (sX.residual env' subst' t.second))))
    reads := fun env envSubst tape => by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree (.real dOut),
        freeEnds ctxFree (.real dOut),
        freeEnds (.real .all) (.real dOut),
        freeEnds ctxFree (.real .all),
        freeEnds (.real .all) (.real .all),
        freeEnds ctxFree (.real .all),
        freeEnds (.real dIn) (.real .all),
        sX.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let slopeRead : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Linear.Phrase.letIn t.first.value ((subst'.lift (.real dOut)).applyVal slope slopePure).value,
          letIn_pure_val t.first.pure ((subst'.lift (.real dOut)).applyVal slope slopePure).pure⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hY : t.first.at st = (Phrase.unary op x).eval base xPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.head_at, hTape]
      have hX := sX.dual_eq env' subst' t.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.head_at, hTape])
      have hSlope : slopeRead.at st =
          slope.eval base slopePure ((Phrase.unary op x).eval base xPure (env recorded), env recorded) := by
        refine letIn_eval_of _ _ slopeRead.pure st (code := t.first.at st) rfl ?_
        rw [hY]
        exact TapeSubst.applyVal_at (subst'.lift (.real dOut)) slope slopePure
          (TapeSubst.lift_agrees (.real dOut) subst' hAgrees' _)
      refine (hDual (env recorded) dir ((sX.residual env' subst' t.second).denote st dir) hX).trans ?_
      change zip (trivial : Tracked (.real dOut)) _ _ =
        zip (trivial : Tracked (.real dOut)) _
          (Fiber.ofReal outLeaf (Dedekind.mul (slopeRead.at st).val
            (Fiber.toReal inLeaf ((sX.residual env' subst' t.second).denote st dir))))
      rw [hSlope] }

/-- Split a smooth scalar unary op whose derivative is computed from its taped
primal input `x` (binding `x` once for the slope). -/
noncomputable def ValueSplit.unaryByInput {context : Ctx} {dIn dOut : Domain}
    (op : UnaryOp (.real dIn) (.real dOut))
    (inLeaf : RealLeaf (.real dIn)) (outLeaf : RealLeaf (.real dOut))
    (slope : Val (.real dIn :: context) (.real .all)) (slopePure : Pure slope)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real dIn)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure)
    (hDual : ∀ (env : Env base context) (dir : EnvFiber context env)
      (dx : Fiber (.real dIn) (x.eval base xPure env)),
      (Dual.Core.dualValue x).eval base (Dual.Core.dualValue_pure xPure) (zipEnv tracked env dir) =
        zip (trivial : Tracked (.real dIn)) (x.eval base xPure env) dx →
      (Dual.Core.dualValue (Phrase.unary op x)).eval base (Dual.Core.dualValue_pure xPure)
          (zipEnv tracked env dir) =
        zip (trivial : Tracked (.real dOut))
          ((Phrase.unary op x).eval base xPure env)
          (Fiber.ofReal outLeaf
            (Dedekind.mul
              (slope.eval base slopePure (x.eval base xPure env, env)).val
              (Fiber.toReal inLeaf dx)))) :
    ValueSplit tracked (trivial : Tracked (.real dOut)) (Phrase.unary op x) xPure :=
  let xTape := Ty.product (.real dIn) sX.saved
  let fullTy := Ty.product (.real dOut) xTape
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sX.primalAndTape
      (Phrase.pair (Phrase.unary op (Phrase.projectFirst (Phrase.var .head))) (Phrase.var .head))
  let primalPure : Pure primal :=
    letIn_pure_val sX.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _))
        (Inference.ADEV.Code.var_pure sX.tape_total _))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.unary op x).eval base xPure env,
          sX.primalAndTape.eval base sX.primalAndTape_pure env) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk (congrArg (op.eval base) (sX.primal_eq env)) rfl
  { free := .real dOut
    firstOrder := .real dOut
    saved := xTape
    savedType := sX.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let slopeRead : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Linear.Phrase.letIn t.second.first.value ((subst'.lift (.real dIn)).applyVal slope slopePure).value,
          letIn_pure_val t.second.first.pure ((subst'.lift (.real dIn)).applyVal slope slopePure).pure⟩
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.unary op x).eval base xPure (env st.2))
        tape
        (.compose
          (.leaf (.real (domain := .all)) outLeaf
            (sourcePoint := fun st => Carrier.Stock.Real.realLift (x.eval base xPure (env' st)).val)
            (targetPoint := fun st => (Phrase.unary op x).eval base xPure (env' st)))
          (.compose
            (.scale slopeRead)
            (.compose
              (.leaf inLeaf (.real (domain := .all))
                (sourcePoint := fun st => x.eval base xPure (env' st))
                (targetPoint := fun st => Carrier.Stock.Real.realLift (x.eval base xPure (env' st)).val))
              (sX.residual env' subst' t.second))))
    reads := fun env envSubst tape => by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree (.real dOut),
        freeEnds ctxFree (.real dOut),
        freeEnds (.real .all) (.real dOut),
        freeEnds ctxFree (.real .all),
        freeEnds (.real .all) (.real .all),
        freeEnds ctxFree (.real .all),
        freeEnds (.real dIn) (.real .all),
        sX.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let slopeRead : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Linear.Phrase.letIn t.second.first.value ((subst'.lift (.real dIn)).applyVal slope slopePure).value,
          letIn_pure_val t.second.first.pure ((subst'.lift (.real dIn)).applyVal slope slopePure).pure⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hXVal : t.second.first.at st = x.eval base xPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape, sX.primal_eq]
      have hX := sX.dual_eq env' subst' t.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.head_at, hTape])
      have hSlope : slopeRead.at st =
          slope.eval base slopePure (x.eval base xPure (env recorded), env recorded) := by
        refine letIn_eval_of _ _ slopeRead.pure st (code := t.second.first.at st) rfl ?_
        rw [hXVal]
        exact TapeSubst.applyVal_at (subst'.lift (.real dIn)) slope slopePure
          (TapeSubst.lift_agrees (.real dIn) subst' hAgrees' _)
      refine (hDual (env recorded) dir ((sX.residual env' subst' t.second).denote st dir) hX).trans ?_
      change zip (trivial : Tracked (.real dOut)) _ _ =
        zip (trivial : Tracked (.real dOut)) _
          (Fiber.ofReal outLeaf (Dedekind.mul (slopeRead.at st).val
            (Fiber.toReal inLeaf ((sX.residual env' subst' t.second).denote st dir))))
      rw [hSlope] }

/-! ### Unary primitive splits -/

/-- Split `UnaryOp.tanh`, taping `y = tanh x` once and emitting `Lin.tanhDeriv`. -/
@[trust_claim] noncomputable def ValueSplit.tanh {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .tanh x) xPure :=
  let xTape := Ty.product (.real .all) sX.saved
  let fullTy := Ty.product (.real .all) xTape
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sX.primalAndTape
      (Phrase.pair (Phrase.unary .tanh (Phrase.projectFirst (Phrase.var .head))) (Phrase.var .head))
  let primalPure : Pure primal :=
    letIn_pure_val sX.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _))
        (Inference.ADEV.Code.var_pure sX.tape_total _))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.unary .tanh x).eval base xPure env,
          sX.primalAndTape.eval base sX.primalAndTape_pure env) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk (congrArg (UnaryOp.eval base .tanh) (sX.primal_eq env)) rfl
  { free := .real .all
    firstOrder := .real .all
    saved := xTape
    savedType := sX.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.unary .tanh x).eval base xPure (env st.2))
        tape
        (.compose
          (.transport
            (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) =>
              x.eval base xPure (env' st))
            (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
              (Phrase.unary .tanh x).eval base xPure (env' st))
            (.real .all))
          (.compose
            (Lin.scale (point := fun st => x.eval base xPure (env' st)) (TapeRead.tanhSlope t.first))
            (sX.residual env' subst' t.second)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.real .all),
        freeEnds ctxFree (.real .all),
        freeEnds (.real .all) (.real .all),
        freeEnds ctxFree (.real .all),
        freeEnds (.real .all) (.real .all),
        sX.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hY : t.first.at st = (Phrase.unary .tanh x).eval base xPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.head_at, hTape]
      have hX := sX.dual_eq env' subst' t.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.head_at, hTape])
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.tanh, Ty.share, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
        zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      refine Prod.ext rfl (Subtype.ext ?_)
      change Dedekind.mul _ _ =
        ((Lin.tanhDeriv (point := fun st => x.eval base xPure (env' st)) t.first).denote st
          ((sX.residual env' subst' t.second).denote st dir)).val
      rw [Lin.tanhDeriv_denote, hY]
      simp only [phrase_eval, UnaryOp.eval, LiteralForm.denote]
      rfl }

/-- Split `UnaryOp.exp`, taping `y = exp x` once and scaling by `widen y`. -/
noncomputable def ValueSplit.exp {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .positive)) (Phrase.unary .exp x) xPure :=
  let slope : Val (.real .positive :: context) (.real .all) :=
    Phrase.unary (.widen (Domain.le_all .positive)) (.var .head)
  ValueSplit.unaryByOutput .exp (.real (domain := .all)) (.real (domain := .positive))
    slope rfl ctxFree sX fun env dir dx hX => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.expPositive, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
        zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      rfl

/-- Split `UnaryOp.log`, taping `x : ℝ>0` once and scaling by `1 / x`. -/
noncomputable def ValueSplit.log {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .positive)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .log x) xPure :=
  let slope : Val (.real .positive :: context) (.real .all) :=
    Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
      (Phrase.rat .all ⟨1, rfl⟩) (.var .head)
  ValueSplit.unaryByInput .log (.real (domain := .positive)) (.real (domain := .all))
    slope rfl ctxFree sX fun env dir dx hX => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      refine Prod.ext rfl (Subtype.ext ?_)
      have hPos : Dedekind.lt Dedekind.zero (x.eval base xPure env).val := (x.eval base xPure env).property
      have hNe : (x.eval base xPure env).val ≠ Dedekind.zero := fun h => Dedekind.lt_irrefl _ (h ▸ hPos)
      exact div_eq_mul_inv _ _ hNe

/-- Split `UnaryOp.log1p`, taping `x : ℝ>-1` once. -/
noncomputable def ValueSplit.log1p {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .aboveMinusOne)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .log1p x) xPure :=
  let slope : Val (.real .aboveMinusOne :: context) (.real .all) :=
    Phrase.valueSumCases
      (Phrase.unary (.classify .positive)
        (Phrase.binary (.add (d := .all) (e := .all) (r := .all) rfl)
          (Phrase.rat .all ⟨1, rfl⟩)
          (Phrase.unary (.widen (Domain.le_all .aboveMinusOne)) (.var .head))))
      (Phrase.rat .all ⟨0, rfl⟩)
      (Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
        (Phrase.rat .all ⟨1, rfl⟩) (.var .head))
  ValueSplit.unaryByInput .log1p (.real (domain := .aboveMinusOne)) (.real (domain := .all))
    slope rfl ctxFree sX fun env dir dx hX => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.log1pAboveMinusOne, phrase_eval, LiteralForm.denote, Var.get, BinaryOp.eval,
        UnaryOp.eval, Ty.share, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      refine Prod.ext rfl (Subtype.ext ?_)
      dsimp only [Fiber.ofReal, Fiber.toReal, Lane.ofReal, Lane.toReal, Carrier.Stock.Real.realLift]
      cases base.classify .positive (base.add (base.rat 1) (x.eval base xPure env).val) with
      | inl _ =>
          change selection.ofRat 0 = Dedekind.mul (selection.ofRat 0) _
          rw [Dedekind.ofRat_zero, Dedekind.zero_mul]
      | inr d =>
          have hPos : Dedekind.lt Dedekind.zero d.val := d.property
          have hNe : d.val ≠ Dedekind.zero := fun h => Dedekind.lt_irrefl _ (h ▸ hPos)
          exact div_eq_mul_inv _ _ hNe

/-- Split `UnaryOp.sqrt row`, taping `x` once. -/
noncomputable def ValueSplit.sqrt {context : Ctx} {d r : Domain} (row : d.sqrtRow = some r)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real d)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real r)) (Phrase.unary (.sqrt row) x) xPure :=
  let moving := Domain.sqrtRow_dual row
  let inLeaf : RealLeaf (.real d) := .real (by rw [moving.1]; rfl)
  let outLeaf : RealLeaf (.real r) := .real (by rw [moving.2]; rfl)
  let slope : Val (.real d :: context) (.real .all) :=
    Phrase.valueSumCases
      (Phrase.unary (.classify .positive) (Phrase.unary (.widen (Domain.le_all d)) (.var .head)))
      (Phrase.rat .all ⟨0, rfl⟩)
      (Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
        (Phrase.rat .all ⟨1, rfl⟩)
        (Phrase.binary (.add (d := .positive) (e := .positive) (r := .positive) rfl)
          (Phrase.unary (.sqrt (d := .positive) (r := .positive) rfl) (.var .head))
          (Phrase.unary (.sqrt (d := .positive) (r := .positive) rfl) (.var .head))))
  ValueSplit.unaryByInput (.sqrt row) inLeaf outLeaf slope rfl ctxFree sX fun env dir dx hX => by
    cases d <;> cases r <;> cases row
    all_goals
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
        Dual.Core.dualCast, Dual.Core.unary, Dual.Core.Body.sqrt, phrase_eval, Var.get,
        BinaryOp.eval, UnaryOp.eval, Ty.share, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
      dsimp only [Fiber.ofReal, Fiber.toReal, Lane.ofReal, Lane.toReal, Carrier.Stock.Real.realLift,
        inLeaf, outLeaf]
      cases base.classify .positive (x.eval base xPure env).val with
      | inl _ =>
          change selection.ofRat 0 = Dedekind.mul (selection.ofRat 0) _
          rw [Dedekind.ofRat_zero, Dedekind.zero_mul]
      | inr rv =>
          let rvNN : { z // base.In Domain.nonneg z } :=
            ⟨rv.val, base.mono (by decide : Domain.positive ≤ .nonneg) rv.property⟩
          have hDenPos : Dedekind.lt Dedekind.zero (Dedekind.add (base.sqrt rvNN) (base.sqrt rvNN)) :=
            base.add_mem (d := .positive) (e := .positive) (r := .positive) rfl
              (base.sqrt_mem (d := .positive) (r := .positive) rfl rv.property)
              (base.sqrt_mem (d := .positive) (r := .positive) rfl rv.property)
          have hNe : Dedekind.add (base.sqrt rvNN) (base.sqrt rvNN) ≠ Dedekind.zero :=
            fun h => Dedekind.lt_irrefl _ (h ▸ hDenPos)
          exact div_eq_mul_inv _ _ hNe

/-- Split `UnaryOp.sin`, taping `x` once. -/
noncomputable def ValueSplit.sin {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .sin x) xPure :=
  ValueSplit.unaryByInput .sin (.real (domain := .all)) (.real (domain := .all))
    (Phrase.unary .cos (.var .head)) rfl ctxFree sX fun env dir dx hX => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.sin, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
        zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      rfl

/-- Split `UnaryOp.cos`, taping `x` once. -/
noncomputable def ValueSplit.cos {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .cos x) xPure :=
  ValueSplit.unaryByInput .cos (.real (domain := .all)) (.real (domain := .all))
    (Phrase.unary .neg (Phrase.unary .sin (.var .head))) rfl ctxFree sX fun env dir dx hX => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.cos, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
        zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      rfl

/-- Split `UnaryOp.atan`, taping `x` once. -/
noncomputable def ValueSplit.atan {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .atan x) xPure :=
  let slope : Val (.real .all :: context) (.real .all) :=
    Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
      (Phrase.rat .all ⟨1, rfl⟩)
      (Phrase.binary (.add (d := .positive) (e := .nonneg) (r := .positive) rfl)
        (Phrase.rat .positive ⟨1, by decide⟩)
        (Phrase.unary .clamp (Phrase.binary (.mul (d := .all) (e := .all) (r := .all) rfl)
          (.var .head) (.var .head))))
  ValueSplit.unaryByInput .atan (.real (domain := .all)) (.real (domain := .all))
    slope rfl ctxFree sX fun env dir dx hX => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.atan, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
        zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      refine Prod.ext rfl (Subtype.ext ?_)
      have hDenPos : Dedekind.lt Dedekind.zero
          (Dedekind.add (base.rat 1)
            (base.clamp (Dedekind.mul (x.eval base xPure env).val (x.eval base xPure env).val))) :=
        base.add_mem (d := .positive) (e := .nonneg) (r := .positive) rfl
          (base.rat_mem (d := .positive) (by decide))
          (base.clamp_mem (Dedekind.mul (x.eval base xPure env).val (x.eval base xPure env).val))
      have hNe : Dedekind.add (base.rat 1)
          (base.clamp (Dedekind.mul (x.eval base xPure env).val (x.eval base xPure env).val)) ≠
          Dedekind.zero :=
        fun h => Dedekind.lt_irrefl _ (h ▸ hDenPos)
      exact div_eq_mul_inv _ _ hNe

/-- Split `UnaryOp.logNormalCdf`, taping `x` once. -/
noncomputable def ValueSplit.logNormalCdf {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .logNormalCdf x) xPure :=
  let slope : Val (.real .all :: context) (.real .all) :=
    Phrase.unary (.widen (Domain.le_all .positive))
      (Phrase.unary .exp
        (Phrase.binary .sub
          (Phrase.binary .sub
            (Phrase.unary .neg
              (Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
                (Phrase.binary (.mul (d := .all) (e := .all) (r := .all) rfl) (.var .head) (.var .head))
                (Phrase.rat .positive ⟨2, by decide⟩)))
            (Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
              (Phrase.unary .log
                (Phrase.binary (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
                  (Phrase.rat .positive ⟨2, by decide⟩) (Phrase.nullary .pi)))
              (Phrase.rat .positive ⟨2, by decide⟩)))
          (Phrase.unary .logNormalCdf (.var .head))))
  ValueSplit.unaryByInput .logNormalCdf (.real (domain := .all)) (.real (domain := .all))
    slope rfl ctxFree sX fun env dir dx hX => by
      have hOuter : (Dual.Core.dualValue (Phrase.unary .logNormalCdf x)).eval base
            (Dual.Core.dualValue_pure (value := Phrase.unary .logNormalCdf x) xPure) (zipEnv tracked env dir) =
          (Dual.Core.Body.logNormalCdf (context := Dual.Core.dualCtx context)).eval base rfl
            ((Dual.Core.dualValue x).eval base (Dual.Core.dualValue_pure xPure) (zipEnv tracked env dir),
              zipEnv tracked env dir) :=
        letIn_eval_of (Dual.Core.dualValue x) Dual.Core.Body.logNormalCdf
          (Dual.Core.dualValue_pure (value := Phrase.unary .logNormalCdf x) xPure)
          (zipEnv tracked env dir) rfl rfl
      rw [hOuter, hX]
      simp only [Dual.Core.Body.logNormalCdf, slope, phrase_eval, Var.get, BinaryOp.eval,
        UnaryOp.eval, NullaryOp.eval, zip, ty_walk, zipAlgebra, zipLane]
      rfl

/-- Split `UnaryOp.neg`, reusing the operand's tape with `-1` scaling. -/
noncomputable def ValueSplit.neg {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real .all)) (Phrase.unary .neg x) xPure :=
  let xTape := Ty.product (.real .all) sX.saved
  let primal : Val context (.product (.real .all) xTape) :=
    Linear.Phrase.letIn sX.primalAndTape
      (Phrase.pair (Phrase.unary .neg (Phrase.projectFirst (Phrase.var .head))) (Phrase.var .head))
  let primalPure : Pure primal :=
    letIn_pure_val sX.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _))
        (Inference.ADEV.Code.var_pure sX.tape_total _))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.unary .neg x).eval base xPure env,
          sX.primalAndTape.eval base sX.primalAndTape_pure env) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk (congrArg (UnaryOp.eval base .neg) (sX.primal_eq env)) rfl
  { free := .real .all
    firstOrder := .real .all
    saved := xTape
    savedType := sX.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      .compose
        (.transport (.real .all))
        (.compose
          (negScaleLin (point := fun t => x.eval base xPure (env t)))
          (sX.residual env envSubst tape.second))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.real .all),
        freeEnds (.real .all) (.real .all),
        freeEnds ctxFree (.real .all),
        freeEnds (.real .all) (.real .all),
        sX.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hX := sX.dual_eq env envSubst tape.second recorded dir envAgrees (by
        rw [TapeRead.second_at, hTape])
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
        Dual.Core.Body.neg, phrase_eval, Var.get, UnaryOp.eval, Ty.share, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
      rw [hX]
      refine Prod.ext rfl (Subtype.ext ?_)
      dsimp only [Lin.denote, negScaleLin, TapeRead.at, Fiber.scale, Fiber.transport]
      simp only [phrase_eval, LiteralForm.denote]
      exact neg_eq_mul_neg_one ((sX.residual env envSubst tape.second).denote recorded dir).val }

/-- Moving leaf witness for non-unit-interval real domains. -/
def movingRealLeaf : (d : Domain) → d ≠ .unitInterval → RealLeaf (.real d)
  | .all, _ => .real (by decide)
  | .nonneg, _ => .real (by decide)
  | .positive, _ => .real (by decide)
  | .nonzero, _ => .real (by decide)
  | .aboveMinusOne, _ => .real (by decide)
  | .unitInterval, h => False.elim (h rfl)

theorem widen_ne_unitInterval {d e : Domain} (le : d ≤ e) (hd : d ≠ .unitInterval) :
    e ≠ .unitInterval := by
  cases d <;> cases e <;> simp_all [LE.le, Domain.leb]

/-- Split `UnaryOp.widen le`, reusing the operand's tape with a domain leaf cast. -/
noncomputable def ValueSplit.widen {context : Ctx} {d e : Domain} (le : d ≤ e)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real d)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.real e)) (Phrase.unary (.widen le) x) xPure :=
  if hd : d = .unitInterval then
    match d, e, hd, le, x, xPure, sX with
    | .unitInterval, .unitInterval, _, le, x, xPure, sX =>
        ValueSplit.zeroTangent tracked trivial ctxFree (.real .unitInterval) (.real .unitInterval)
          (Phrase.unary (.widen le) x) xPure fun env dir => by
            have hX := sX.dual_root env dir
            simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
              phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
            exact hX
    | .unitInterval, .all, _, le, x, xPure, sX
    | .unitInterval, .nonneg, _, le, x, xPure, sX
    | .unitInterval, .aboveMinusOne, _, le, x, xPure, sX =>
        ValueSplit.zeroTangent tracked trivial ctxFree (.real _) (.real _)
          (Phrase.unary (.widen le) x) xPure fun env dir => by
            have hX := sX.dual_root env dir
            simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
              phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
            refine Prod.ext (Subtype.ext ?_) (Subtype.ext Dedekind.ofRat_zero)
            dsimp only
            exact congrArg Subtype.val hX
    | .unitInterval, .positive, _, le, _, _, _
    | .unitInterval, .nonzero, _, le, _, _, _ => nomatch le
  else
    let he : e ≠ .unitInterval := widen_ne_unitInterval le hd
    let dLeaf : RealLeaf (.real d) := movingRealLeaf d hd
    let eLeaf : RealLeaf (.real e) := movingRealLeaf e he
    let xTape := Ty.product (.real d) sX.saved
    let primal : Val context (.product (.real e) xTape) :=
      Linear.Phrase.letIn sX.primalAndTape
        (Phrase.pair (Phrase.unary (.widen le) (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.var .head))
    let primalPure : Pure primal :=
      letIn_pure_val sX.primalAndTape_pure
        (pair_pure_val
          (projectFirst_pure_val (Inference.ADEV.Code.var_pure sX.tape_total _))
          (Inference.ADEV.Code.var_pure sX.tape_total _))
    let hPrimalEval : ∀ env,
        primal.eval base primalPure env =
          ((Phrase.unary (.widen le) x).eval base xPure env,
            sX.primalAndTape.eval base sX.primalAndTape_pure env) := fun env => by
      refine letIn_eval_of _ _ primalPure env
        (code := sX.primalAndTape.eval base sX.primalAndTape_pure env) rfl ?_
      simp only [phrase_eval, Var.get]
      exact Interface.congrBoth Prod.mk (congrArg (UnaryOp.eval base (.widen le)) (sX.primal_eq env)) rfl
    { free := .real e
      firstOrder := .real e
      saved := xTape
      savedType := sX.tapeType
      primalAndTape := primal
      primalAndTape_pure := primalPure
      primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
      residual := fun {tapeContext} env envSubst tape =>
        .compose
          (.leaf dLeaf eLeaf
            (sourcePoint := fun t => x.eval base xPure (env t))
            (targetPoint := fun t => (Phrase.unary (.widen le) x).eval base xPure (env t)))
          (sX.residual env envSubst tape.second)
      reads := fun env envSubst tape =>
        ⟨freeEnds ctxFree (.real e),
          freeEnds (.real d) (.real e),
          sX.reads _ _ _⟩
      dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
        have hTape := consistent.trans (hPrimalEval (env recorded))
        have hX := sX.dual_eq env envSubst tape.second recorded dir envAgrees (by
          rw [TapeRead.second_at, hTape])
        cases d <;> cases e
        all_goals first
          | exact False.elim (hd rfl)
          | exact False.elim (he rfl)
          | (cases le; done)
          | (simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
              Dual.Core.unary, Dual.Core.Body.widen, id, phrase_eval, Var.get, UnaryOp.eval,
              Ty.share, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
             rw [hX]
             exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }

/-- Split a zero-tangent unary op (`logistic`, `normalCdf`, `natToReal`, `natFloor`, `lgamma`). -/
noncomputable def ValueSplit.unaryZero {context : Ctx} {arg res : Ty}
    (op : UnaryOp arg res)
    {tracked : TrackedCtx context} {argTracked : Tracked arg} {resTracked : Tracked res}
    (ctxFree : SumFree (ctxTy context)) (resFree : SumFree res)
    {x : Val context arg} {xPure : Pure x}
    (sX : ValueSplit tracked argTracked x xPure)
    (hZero : ∀ env dir,
      (Dual.Core.dualValue (Phrase.unary op x)).eval base (Dual.Core.dualValue_pure xPure) (zipEnv tracked env dir) =
        zip resTracked ((Phrase.unary op x).eval base xPure env)
          (Fiber.zero res ((Phrase.unary op x).eval base xPure env))) :
    ValueSplit tracked resTracked (Phrase.unary op x) xPure :=
  let _ := sX
  ValueSplit.zeroTangent tracked resTracked ctxFree resFree op.result_firstOrder (Phrase.unary op x) xPure hZero

/-! ### Binary primitive splits -/

/-- Split `BinaryOp.add row`. -/
noncomputable def ValueSplit.binAdd {context : Ctx} {d e r : Domain} (row : d.addRow e = some r)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {left : Val context (.real d)} {right : Val context (.real e)}
    {leftPure : Pure left} {rightPure : Pure right}
    (sL : ValueSplit tracked trivial left leftPure)
    (sR : ValueSplit tracked trivial right rightPure) :
    ValueSplit tracked (trivial : Tracked (.real r))
      (Phrase.binary (.add row) left right) (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) :=
  let moving := Domain.addRow_dual row
  let lLeaf : RealLeaf (.real d) := .real (by rw [moving.1]; rfl)
  let rLeaf : RealLeaf (.real e) := .real (by rw [moving.2.1]; rfl)
  let oLeaf : RealLeaf (.real r) := .real (by rw [moving.2.2]; rfl)
  let lTape := Ty.product (.real d) sL.saved
  let rTape := Ty.product (.real e) sR.saved
  let savedTy := Ty.product lTape rTape
  let fullTy := Ty.product (.real r) savedTy
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sL.primalAndTape
      (Linear.Phrase.letIn (sR.primalAndTape.weaken lTape)
        (Phrase.pair
          (Phrase.binary (.add row) (Phrase.projectFirst (Phrase.var (.tail .head)))
            (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sL.primalAndTape_pure
      (letIn_pure_val (rename_pure_val sR.primalAndTape_pure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sL.tape_total _),
              projectFirst_pure_val (Inference.ADEV.Code.var_pure sR.tape_total _)⟩)
          (pair_pure_val
            (Inference.ADEV.Code.var_pure sL.tape_total _)
            (Inference.ADEV.Code.var_pure sR.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.binary (.add row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) env,
         (sL.primalAndTape.eval base sL.primalAndTape_pure env,
          sR.primalAndTape.eval base sR.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sL.primalAndTape.eval base sL.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sR.primalAndTape.eval base sR.primalAndTape_pure env)
      (Val.eval_weakened sR.primalAndTape lTape _ sR.primalAndTape_pure _ env) ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk
      (Interface.congrBoth (BinaryOp.eval base (.add row)) (sL.primal_eq env) (sR.primal_eq env)) rfl
  { free := .real r
    firstOrder := .real r
    saved := savedTy
    savedType := .product sL.tapeType sR.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.binary (.add row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env st.2))
        tape
        (.add
          (.compose
            (.leaf lLeaf oLeaf
              (sourcePoint := fun st => left.eval base leftPure (env' st))
              (targetPoint := fun st => (Phrase.binary (.add row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env' st)))
            (sL.residual env' subst' t.second.first))
          (.compose
            (.leaf rLeaf oLeaf
              (sourcePoint := fun st => right.eval base rightPure (env' st))
              (targetPoint := fun st => (Phrase.binary (.add row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env' st)))
            (sR.residual env' subst' t.second.second)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.real r),
        freeEnds ctxFree (.real r),
        ⟨freeEnds ctxFree (.real r), freeEnds (.real d) (.real r), sL.reads _ _ _⟩,
        ⟨freeEnds ctxFree (.real r), freeEnds (.real e) (.real r), sR.reads _ _ _⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hL := sL.dual_eq env' subst' t.second.first st dir hAgrees' (by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hR := sR.dual_eq env' subst' t.second.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      cases d <;> cases e <;> cases r <;> cases row
      all_goals
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          Dual.Core.dualCast, Dual.Core.binary, Dual.Core.Body.add, phrase_eval, Var.get,
          BinaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hL hR ⊢
        rw [hL, hR]
        exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }

/-- Split `BinaryOp.sub`. -/
noncomputable def ValueSplit.binSub {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {left right : Val context (.real .all)} {leftPure : Pure left} {rightPure : Pure right}
    (sL : ValueSplit tracked trivial left leftPure)
    (sR : ValueSplit tracked trivial right rightPure) :
    ValueSplit tracked (trivial : Tracked (.real .all))
      (Phrase.binary .sub left right) (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) :=
  let lTape := Ty.product (.real .all) sL.saved
  let rTape := Ty.product (.real .all) sR.saved
  let savedTy := Ty.product lTape rTape
  let fullTy := Ty.product (.real .all) savedTy
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sL.primalAndTape
      (Linear.Phrase.letIn (sR.primalAndTape.weaken lTape)
        (Phrase.pair
          (Phrase.binary .sub (Phrase.projectFirst (Phrase.var (.tail .head)))
            (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sL.primalAndTape_pure
      (letIn_pure_val (rename_pure_val sR.primalAndTape_pure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sL.tape_total _),
              projectFirst_pure_val (Inference.ADEV.Code.var_pure sR.tape_total _)⟩)
          (pair_pure_val
            (Inference.ADEV.Code.var_pure sL.tape_total _)
            (Inference.ADEV.Code.var_pure sR.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.binary .sub left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) env,
         (sL.primalAndTape.eval base sL.primalAndTape_pure env,
          sR.primalAndTape.eval base sR.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sL.primalAndTape.eval base sL.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sR.primalAndTape.eval base sR.primalAndTape_pure env)
      (Val.eval_weakened sR.primalAndTape lTape _ sR.primalAndTape_pure _ env) ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk
      (Interface.congrBoth (BinaryOp.eval base .sub) (sL.primal_eq env) (sR.primal_eq env)) rfl
  { free := .real .all
    firstOrder := .real .all
    saved := savedTy
    savedType := .product sL.tapeType sR.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.binary .sub left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env st.2))
        tape
        (.add
          (.compose (.transport (.real .all)) (sL.residual env' subst' t.second.first))
          (.compose (.transport (.real .all))
            (.compose (negScaleLin (point := fun st => right.eval base rightPure (env' st)))
              (sR.residual env' subst' t.second.second))))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.real .all),
        freeEnds ctxFree (.real .all),
        ⟨freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all), sL.reads _ _ _⟩,
        ⟨freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all),
          freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all), sR.reads _ _ _⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hL := sL.dual_eq env' subst' t.second.first st dir hAgrees' (by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hR := sR.dual_eq env' subst' t.second.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
        Dual.Core.binary, Dual.Core.Body.sub, phrase_eval, Var.get, BinaryOp.eval,
        zip, ty_walk, zipAlgebra, zipLane] at hL hR ⊢
      rw [hL, hR]
      refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
      dsimp only [Lin.denote, negScaleLin, TapeRead.at, Fiber.add, Fiber.scale, Fiber.transport]
      simp only [phrase_eval, LiteralForm.denote]
      exact sub_eq_add_mul_neg_one
        ((sL.residual env' subst' t.second.first).denote st dir).val
        ((sR.residual env' subst' t.second.second).denote st dir).val }

private theorem mulRow_cases {d e r : Domain} (row : d.mulRow e = some r) :
    (d = .positive ∧ e = .positive ∧ r = .positive) ∨
      (d = .nonneg ∧ e = .nonneg ∧ r = .nonneg) ∨
      (d = .all ∧ e = .all ∧ r = .all) := by
  cases d <;> cases e <;> cases r <;> simp [Domain.mulRow] at row ⊢

/-- Split `BinaryOp.mul row`, reading primal operands directly from the tape. -/
noncomputable def ValueSplit.binMul {context : Ctx} {d e r : Domain} (row : d.mulRow e = some r)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {left : Val context (.real d)} {right : Val context (.real e)}
    {leftPure : Pure left} {rightPure : Pure right}
    (sL : ValueSplit tracked trivial left leftPure)
    (sR : ValueSplit tracked trivial right rightPure) :
    ValueSplit tracked (trivial : Tracked (.real r))
      (Phrase.binary (.mul row) left right) (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) :=
  let moving := Domain.mulRow_dual row
  let lLeaf : RealLeaf (.real d) := .real (by rw [moving.1]; rfl)
  let rLeaf : RealLeaf (.real e) := .real (by rw [moving.2.1]; rfl)
  let oLeaf : RealLeaf (.real r) := .real (by rw [moving.2.2]; rfl)
  let lTape := Ty.product (.real d) sL.saved
  let rTape := Ty.product (.real e) sR.saved
  let savedTy := Ty.product lTape rTape
  let fullTy := Ty.product (.real r) savedTy
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sL.primalAndTape
      (Linear.Phrase.letIn (sR.primalAndTape.weaken lTape)
        (Phrase.pair
          (Phrase.binary (.mul row) (Phrase.projectFirst (Phrase.var (.tail .head)))
            (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sL.primalAndTape_pure
      (letIn_pure_val (rename_pure_val sR.primalAndTape_pure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sL.tape_total _),
              projectFirst_pure_val (Inference.ADEV.Code.var_pure sR.tape_total _)⟩)
          (pair_pure_val
            (Inference.ADEV.Code.var_pure sL.tape_total _)
            (Inference.ADEV.Code.var_pure sR.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.binary (.mul row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) env,
         (sL.primalAndTape.eval base sL.primalAndTape_pure env,
          sR.primalAndTape.eval base sR.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sL.primalAndTape.eval base sL.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sR.primalAndTape.eval base sR.primalAndTape_pure env)
      (Val.eval_weakened sR.primalAndTape lTape _ sR.primalAndTape_pure _ env) ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk
      (Interface.congrBoth (BinaryOp.eval base (.mul row)) (sL.primal_eq env) (sR.primal_eq env)) rfl
  { free := .real r
    firstOrder := .real r
    saved := savedTy
    savedType := .product sL.tapeType sR.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let scaleByR : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨widenRealToAll t.second.second.first.value, widenRealToAll_pure t.second.second.first.pure⟩
      let scaleByL : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨widenRealToAll t.second.first.first.value, widenRealToAll_pure t.second.first.first.pure⟩
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.binary (.mul row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env st.2))
        tape
        (.add
          (.compose
            (.leaf (.real (domain := .all)) oLeaf
              (sourcePoint := fun st => Carrier.Stock.Real.realLift (left.eval base leftPure (env' st)).val)
              (targetPoint := fun st => (Phrase.binary (.mul row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env' st)))
            (.compose (.scale scaleByR)
              (.compose
                (.leaf lLeaf (.real (domain := .all))
                  (sourcePoint := fun st => left.eval base leftPure (env' st))
                  (targetPoint := fun st => Carrier.Stock.Real.realLift (left.eval base leftPure (env' st)).val))
                (sL.residual env' subst' t.second.first))))
          (.compose
            (.leaf (.real (domain := .all)) oLeaf
              (sourcePoint := fun st => Carrier.Stock.Real.realLift (right.eval base rightPure (env' st)).val)
              (targetPoint := fun st => (Phrase.binary (.mul row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env' st)))
            (.compose (.scale scaleByL)
              (.compose
                (.leaf rLeaf (.real (domain := .all))
                  (sourcePoint := fun st => right.eval base rightPure (env' st))
                  (targetPoint := fun st => Carrier.Stock.Real.realLift (right.eval base rightPure (env' st)).val))
                (sR.residual env' subst' t.second.second)))))
    reads := fun env envSubst tape => by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree (.real r),
        freeEnds ctxFree (.real r),
        ⟨freeEnds ctxFree (.real r), freeEnds (.real .all) (.real r),
          freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all),
          freeEnds ctxFree (.real .all), freeEnds (.real d) (.real .all), sL.reads _ _ _⟩,
        ⟨freeEnds ctxFree (.real r), freeEnds (.real .all) (.real r),
          freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all),
          freeEnds ctxFree (.real .all), freeEnds (.real e) (.real .all), sR.reads _ _ _⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let scaleByR : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨widenRealToAll t.second.second.first.value, widenRealToAll_pure t.second.second.first.pure⟩
      let scaleByL : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨widenRealToAll t.second.first.first.value, widenRealToAll_pure t.second.first.first.pure⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hL := sL.dual_eq env' subst' t.second.first st dir hAgrees' (by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hR := sR.dual_eq env' subst' t.second.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hLVal : t.second.first.first.at st = left.eval base leftPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape, sL.primal_eq]
      have hRVal : t.second.second.first.at st = right.eval base rightPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape, sR.primal_eq]
      have hSL : (scaleByL.at st).val = (left.eval base leftPure (env recorded)).val :=
        (widenRealToAll_eval_val _ t.second.first.first.pure scaleByL.pure st).trans
          (congrArg Subtype.val hLVal)
      have hSR : (scaleByR.at st).val = (right.eval base rightPure (env recorded)).val :=
        (widenRealToAll_eval_val _ t.second.second.first.pure scaleByR.pure st).trans
          (congrArg Subtype.val hRVal)
      rcases mulRow_cases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          Dual.Core.dualCast, Dual.Core.binary, Dual.Core.Body.mul, phrase_eval, Var.get,
          BinaryOp.eval, Dual.Core.widenValue_eval_val, zip, ty_walk, zipAlgebra, zipLane] at hL hR ⊢
        rw [hL, hR]
        refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
        dsimp only [Lin.denote, Fiber.add, Fiber.scale, Fiber.ofReal, Fiber.toReal,
          Lane.add, Lane.scale, Lane.ofReal, Lane.toReal, Carrier.Stock.Real.realLift,
          lLeaf, rLeaf, oLeaf]
        rw [hSR, hSL]
        exact congrArg (fun a => Dedekind.add a _)
          (Dedekind.mul_comm _ (right.eval base rightPure (env recorded)).val) }

private theorem fiber_ofReal_add {d : Domain} (leaf : RealLeaf (.real d))
    {v : (Ty.real d).denote base} (a b : base.real) :
    Fiber.add (Fiber.ofReal (value := v) leaf a) (Fiber.ofReal (value := v) leaf b) =
      Fiber.ofReal (value := v) leaf (Dedekind.add a b) := by
  cases leaf with
  | real lane => cases d <;> first | rfl | exact nomatch lane

private theorem dualBinaryDiv_eval {context : Ctx} {d e r : Domain} (row : d.divRow e = some r)
    (l : Val context (.real d)) (rVal : Val context (.real e))
    (lPure : Pure l) (rPure : Pure rVal)
    (env : Env base (Dual.Core.dualCtx context))
    (lv : (Ty.real d).denote base) (dl : Fiber (.real d) lv)
    (rv : (Ty.real e).denote base) (dr : Fiber (.real e) rv)
    (hL : (Dual.Core.dualValue l).eval base (Dual.Core.dualValue_pure lPure) env =
      zip (trivial : Tracked (.real d)) lv dl)
    (hR : (Dual.Core.dualValue rVal).eval base (Dual.Core.dualValue_pure rPure) env =
      zip (trivial : Tracked (.real e)) rv dr) :
    (Dual.Core.dualValue (Phrase.binary (.div row) l rVal)).eval base
        (Dual.Core.dualValue_pure (Bool.and_eq_true_iff.mpr ⟨lPure, rPure⟩)) env =
      zip (trivial : Tracked (.real r))
        (BinaryOp.eval base (.div row) lv rv)
        (Fiber.ofReal (.real (by rw [(Domain.divRow_dual row).2.2]; rfl))
          (Dedekind.div
            (Dedekind.sub (Fiber.toReal (.real (by rw [(Domain.divRow_dual row).1]; rfl)) dl)
              (Dedekind.mul (Dedekind.div lv.val rv.val)
                (Fiber.toReal (.real (by rw [(Domain.divRow_dual row).2.1]; rfl)) dr)))
            rv.val)) := by
  cases d <;> cases e <;> cases row
  all_goals
    simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
      Dual.Core.dualCast, Dual.Core.binary, zip, ty_walk, zipAlgebra, zipLane] at hL hR ⊢
    refine letIn_eval_of (bound := .product (.product (.real _) (.real .all))
      (.product (.real _) (.real .all))) _ _ _ env (code := ((lv, dl), (rv, dr))) ?_ ?_
    · exact (pair_eval _ _ _ env).trans (Interface.congrBoth Prod.mk hL hR)
    · simp only [Dual.Core.Body.div, Dual.Core.Body.firstPrimal, Dual.Core.Body.secondPrimal,
        Dual.Core.Body.firstTangent, Dual.Core.Body.secondTangent, Dual.Core.widenValue_eval_val,
        phrase_eval, Var.get, BinaryOp.eval]
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Split `BinaryOp.div row`, reading quotient `q = left / right` and `right`
directly from the tape. -/
noncomputable def ValueSplit.binDiv {context : Ctx} {d e r : Domain} (row : d.divRow e = some r)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {left : Val context (.real d)} {right : Val context (.real e)}
    {leftPure : Pure left} {rightPure : Pure right}
    (sL : ValueSplit tracked trivial left leftPure)
    (sR : ValueSplit tracked trivial right rightPure) :
    ValueSplit tracked (trivial : Tracked (.real r))
      (Phrase.binary (.div row) left right) (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) :=
  let moving := Domain.divRow_dual row
  let lLeaf : RealLeaf (.real d) := .real (by rw [moving.1]; rfl)
  let rLeaf : RealLeaf (.real e) := .real (by rw [moving.2.1]; rfl)
  let oLeaf : RealLeaf (.real r) := .real (by rw [moving.2.2]; rfl)
  let lTape := Ty.product (.real d) sL.saved
  let rTape := Ty.product (.real e) sR.saved
  let savedTy := Ty.product lTape rTape
  let fullTy := Ty.product (.real r) savedTy
  let primal : Val context fullTy :=
    Linear.Phrase.letIn sL.primalAndTape
      (Linear.Phrase.letIn (sR.primalAndTape.weaken lTape)
        (Phrase.pair
          (Phrase.binary (.div row) (Phrase.projectFirst (Phrase.var (.tail .head)))
            (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sL.primalAndTape_pure
      (letIn_pure_val (rename_pure_val sR.primalAndTape_pure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sL.tape_total _),
              projectFirst_pure_val (Inference.ADEV.Code.var_pure sR.tape_total _)⟩)
          (pair_pure_val
            (Inference.ADEV.Code.var_pure sL.tape_total _)
            (Inference.ADEV.Code.var_pure sR.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.binary (.div row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) env,
         (sL.primalAndTape.eval base sL.primalAndTape_pure env,
          sR.primalAndTape.eval base sR.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sL.primalAndTape.eval base sL.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sR.primalAndTape.eval base sR.primalAndTape_pure env)
      (Val.eval_weakened sR.primalAndTape lTape _ sR.primalAndTape_pure _ env) ?_
    simp only [phrase_eval, Var.get]
    exact Interface.congrBoth Prod.mk
      (Interface.congrBoth (BinaryOp.eval base (.div row)) (sL.primal_eq env) (sR.primal_eq env)) rfl
  { free := .real r
    firstOrder := .real r
    saved := savedTy
    savedType := .product sL.tapeType sR.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let invR : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Phrase.binary (.div (Domain.divRow_all_left row)) (Phrase.rat .all ⟨1, rfl⟩)
            t.second.second.first.value,
          Bool.and_eq_true_iff.mpr ⟨rfl, t.second.second.first.pure⟩⟩
      let negQOverR : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Phrase.binary (.div (Domain.divRow_all_left row))
            (Phrase.unary .neg (widenRealToAll t.first.value))
            t.second.second.first.value,
          Bool.and_eq_true_iff.mpr ⟨widenRealToAll_pure t.first.pure, t.second.second.first.pure⟩⟩
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.binary (.div row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env st.2))
        tape
        (.add
          (.compose
            (.leaf (.real (domain := .all)) oLeaf
              (sourcePoint := fun st => Carrier.Stock.Real.realLift (left.eval base leftPure (env' st)).val)
              (targetPoint := fun st => (Phrase.binary (.div row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env' st)))
            (.compose (.scale invR)
              (.compose
                (.leaf lLeaf (.real (domain := .all))
                  (sourcePoint := fun st => left.eval base leftPure (env' st))
                  (targetPoint := fun st => Carrier.Stock.Real.realLift (left.eval base leftPure (env' st)).val))
                (sL.residual env' subst' t.second.first))))
          (.compose
            (.leaf (.real (domain := .all)) oLeaf
              (sourcePoint := fun st => Carrier.Stock.Real.realLift (right.eval base rightPure (env' st)).val)
              (targetPoint := fun st => (Phrase.binary (.div row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env' st)))
            (.compose (.scale negQOverR)
              (.compose
                (.leaf rLeaf (.real (domain := .all))
                  (sourcePoint := fun st => right.eval base rightPure (env' st))
                  (targetPoint := fun st => Carrier.Stock.Real.realLift (right.eval base rightPure (env' st)).val))
                (sR.residual env' subst' t.second.second)))))
    reads := fun env envSubst tape => by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree (.real r),
        freeEnds ctxFree (.real r),
        ⟨freeEnds ctxFree (.real r), freeEnds (.real .all) (.real r),
          freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all),
          freeEnds ctxFree (.real .all), freeEnds (.real d) (.real .all), sL.reads _ _ _⟩,
        ⟨freeEnds ctxFree (.real r), freeEnds (.real .all) (.real r),
          freeEnds ctxFree (.real .all), freeEnds (.real .all) (.real .all),
          freeEnds ctxFree (.real .all), freeEnds (.real e) (.real .all), sR.reads _ _ _⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let invR : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Phrase.binary (.div (Domain.divRow_all_left row)) (Phrase.rat .all ⟨1, rfl⟩)
            t.second.second.first.value,
          Bool.and_eq_true_iff.mpr ⟨rfl, t.second.second.first.pure⟩⟩
      let negQOverR : TapeRead (fullTy :: tapeContext) (.real .all) :=
        ⟨Phrase.binary (.div (Domain.divRow_all_left row))
            (Phrase.unary .neg (widenRealToAll t.first.value))
            t.second.second.first.value,
          Bool.and_eq_true_iff.mpr ⟨widenRealToAll_pure t.first.pure, t.second.second.first.pure⟩⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hL := sL.dual_eq env' subst' t.second.first st dir hAgrees' (by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hR := sR.dual_eq env' subst' t.second.second st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hQVal : t.first.at st =
          (Phrase.binary (.div row) left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env recorded) := by
        rw [TapeRead.first_at, TapeRead.head_at, hTape]
      have hRVal : t.second.second.first.at st = right.eval base rightPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape, sR.primal_eq]
      have hInvR : (invR.at st).val =
          Dedekind.div (base.rat 1) (right.eval base rightPure (env recorded)).val := by
        simp only [invR, TapeRead.at, phrase_eval, BinaryOp.eval]
        change Dedekind.div (base.rat 1) (t.second.second.first.at st).val = _
        rw [hRVal]
      have hNegQ : (negQOverR.at st).val =
          Dedekind.div
            (Dedekind.neg
              (Dedekind.div (left.eval base leftPure (env recorded)).val
                (right.eval base rightPure (env recorded)).val))
            (right.eval base rightPure (env recorded)).val := by
        simp only [negQOverR, TapeRead.at, phrase_eval, BinaryOp.eval, UnaryOp.eval]
        change Dedekind.div
            (Dedekind.neg ((widenRealToAll t.first.value).eval base (widenRealToAll_pure t.first.pure) st).val)
            (t.second.second.first.at st).val = _
        rw [widenRealToAll_eval_val _ t.first.pure (widenRealToAll_pure t.first.pure) st,
          hRVal]
        have hQVal' : (t.first.at st).val =
            Dedekind.div (left.eval base leftPure (env recorded)).val
              (right.eval base rightPure (env recorded)).val := by
          rw [hQVal]
          simp only [phrase_eval, BinaryOp.eval]
          rfl
        exact congrArg (fun a => Dedekind.div (Dedekind.neg a) _) hQVal'
      have hRNe : (right.eval base rightPure (env recorded)).val ≠ Dedekind.zero :=
        base.mono (Domain.divRow_le row) (right.eval base rightPure (env recorded)).property
      refine (dualBinaryDiv_eval row left right leftPure rightPure _ _ _ _ _ hL hR).trans ?_
      dsimp only [Lin.denote]
      rw [show (Phrase.binary (.div row) left right).eval base
          (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env recorded) =
        BinaryOp.eval base (.div row) (left.eval base leftPure (env recorded))
          (right.eval base rightPure (env recorded)) from
        binary_eval (.div row) left right (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) (env recorded)]
      change zip (trivial : Tracked (.real r)) _ _ =
        zip (trivial : Tracked (.real r)) _
          (Fiber.add
            (Fiber.ofReal oLeaf (Dedekind.mul (invR.at st).val
              (Fiber.toReal lLeaf ((sL.residual env' subst' t.second.first).denote st dir))))
            (Fiber.ofReal oLeaf (Dedekind.mul (negQOverR.at st).val
              (Fiber.toReal rLeaf ((sR.residual env' subst' t.second.second).denote st dir)))))
      rw [fiber_ofReal_add oLeaf, hInvR, hNegQ]
      exact congrArg (zip (trivial : Tracked (.real r)) _)
        (congrArg (Fiber.ofReal oLeaf) (div_rule_linear _ _ _ _ hRNe)) }

/-- Split a zero-tangent binary comparison or natural-number operation. -/
noncomputable def ValueSplit.binZero {context : Ctx} {l r res : Ty}
    (op : BinaryOp l r res)
    {tracked : TrackedCtx context} {lTracked : Tracked l} {rTracked : Tracked r} {resTracked : Tracked res}
    (ctxFree : SumFree (ctxTy context)) (resFree : SumFree res)
    {left : Val context l} {right : Val context r}
    {leftPure : Pure left} {rightPure : Pure right}
    (sL : ValueSplit tracked lTracked left leftPure)
    (sR : ValueSplit tracked rTracked right rightPure)
    (hZero : ∀ env dir,
      (Dual.Core.dualValue (Phrase.binary op left right)).eval base
          (Dual.Core.dualValue_pure (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩)) (zipEnv tracked env dir) =
        zip resTracked ((Phrase.binary op left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) env)
          (Fiber.zero res ((Phrase.binary op left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) env))) :
    ValueSplit tracked resTracked (Phrase.binary op left right) (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) :=
  let _ := (sL, sR)
  ValueSplit.zeroTangent tracked resTracked ctxFree resFree op.result_firstOrder
    (Phrase.binary op left right) (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) hZero

end RePPL.Inference.ADEV.Reverse.Unzip
