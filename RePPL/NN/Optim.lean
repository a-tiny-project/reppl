module

public import RePPL.NN.Activations
public import RePPL.Inference.ADEV.Requests.Directional
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Pure `λCh` optimizer update combinators (`sgdStep` and `adamwStep`)

Provides pure structural parameter-space update combinators over any
`Euclidean ty` parameter tree (`zeroParam`, `sgdUpdate`, `sgdStep`,
`AdamWState`, `adamwUpdate`, `adamwStep`) with zero runtime `classify` casts.
Because every step takes `(State, StepArg)` and returns `(State, StepAnswer)`,
compiled steps bind `(θ, m, v, step)` directly into `Church`'s device-resident
mutable GPU state slots (`compileStateProfileWritten`). -/

set_option autoImplicit false

namespace RePPL.NN.Optim

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.NN.Activations

/-- Construct the all-zero parameter tree for any `Euclidean ty`. -/
def zeroParam {context : Ctx} : {ty : Ty} → Euclidean ty → Val context ty
  | _, .real => ch% 0
  | _, .product l r => ch% (zeroParam l, zeroParam r)
  | _, .tensor _ e => ch% ⟨_ ↦ zeroParam e⟩

/-- Purity of `zeroParam`. -/
@[trust_claim] theorem zeroParam_pure {context : Ctx} :
    {ty : Ty} → (euc : Euclidean ty) → Pure (zeroParam (context := context) euc)
  | _, .real => rfl
  | _, .product l r => by
      simp only [zeroParam, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, zeroParam_pure l,
        zeroParam_pure r, Bool.and_true]
  | _, .tensor _ e => zeroParam_pure e

/-- Pure `λCh` decoupled weight-decay SGD parameter update across any
`Euclidean ty` tree: `θ' = (1 - lr * wd) * θ - lr * grad`. -/
def sgdUpdate {context : Ctx} :
    {ty : Ty} → Euclidean ty →
    Val context (.real .all) → Val context (.real .all) →
    Val context ty → Val context ty → Val context ty
  | _, .real, lr, wd, theta, grad =>
      ch% (1 - lr * wd) * theta - lr * grad
  | _, .product l r, lr, wd, theta, grad =>
      ch% (sgdUpdate l lr wd theta.1 grad.1, sgdUpdate r lr wd theta.2 grad.2)
  | _, .tensor _ e, lr, wd, theta, grad =>
      ch% ⟨i ↦ sgdUpdate e lr wd theta[i] grad[i]⟩

private theorem projectFirst_pure_val {context : Ctx} {l r : Ty}
    {p : Val context (.product l r)} (hp : Pure p) : Pure (Phrase.projectFirst p) := by
  have hTot : (l.total && r.total) = true := Phrase.admitted_total p hp
  have both := Bool.and_eq_true_iff.mp hTot
  exact Bool.and_eq_true_iff.mpr ⟨both.1, Bool.and_eq_true_iff.mpr ⟨both.2, hp⟩⟩

private theorem projectSecond_pure_val {context : Ctx} {l r : Ty}
    {p : Val context (.product l r)} (hp : Pure p) : Pure (Phrase.projectSecond p) := by
  have hTot : (l.total && r.total) = true := Phrase.admitted_total p hp
  have both := Bool.and_eq_true_iff.mp hTot
  exact Bool.and_eq_true_iff.mpr ⟨both.1, Bool.and_eq_true_iff.mpr ⟨both.2, hp⟩⟩

/-- Purity of `sgdUpdate`. -/
@[trust_claim] theorem sgdUpdate_pure {context : Ctx} :
    {ty : Ty} → (euc : Euclidean ty) →
    {lr wd : Val context (.real .all)} → {theta grad : Val context ty} →
    Pure lr → Pure wd → Pure theta → Pure grad →
    Pure (sgdUpdate euc lr wd theta grad)
  | _, .real, _, _, _, _, hlr, hwd, ht, hg => by
      simp only [sgdUpdate, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, hlr, hwd, ht, hg, Bool.and_true]
  | _, .product l r, _, _, theta, grad, hlr, hwd, ht, hg =>
      Bool.and_eq_true_iff.mpr
        ⟨sgdUpdate_pure l hlr hwd (projectFirst_pure_val ht) (projectFirst_pure_val hg),
         sgdUpdate_pure r hlr hwd (projectSecond_pure_val ht) (projectSecond_pure_val hg)⟩
  | _, .tensor shape e, lr, wd, theta, grad, hlr, hwd, ht, hg => by
      have hlrW : Pure (lr.weaken (.index shape)) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hlr
      have hwdW : Pure (wd.weaken (.index shape)) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hwd
      have htW : Pure (Phrase.tensorIndex (theta.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, ht, Bool.and_true]
      have hgW : Pure (Phrase.tensorIndex (grad.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hg, Bool.and_true]
      exact sgdUpdate_pure e hlrW hwdW htW hgW

/-- Stateful SGD step `(θ, (grad, (lr, wd))) → (θ', loss)` matching
`Church.Native.compileStateProfileWritten`. -/
def sgdStep {context : Ctx} {ty stepAnswer : Ty} (euc : Euclidean ty)
    (theta : Val context ty) (grad : Val context ty)
    (lr wd : Val context (.real .all)) (answer : Val context stepAnswer) :
    Val context (.product ty stepAnswer) :=
  ch% (sgdUpdate euc lr wd theta grad, answer)

/-- Purity of `sgdStep`. -/
@[trust_claim] theorem sgdStep_pure {context : Ctx} {ty stepAnswer : Ty} (euc : Euclidean ty)
    {theta grad : Val context ty} {lr wd : Val context (.real .all)}
    {answer : Val context stepAnswer}
    (ht : Pure theta) (hg : Pure grad) (hlr : Pure lr) (hwd : Pure wd) (ha : Pure answer) :
    Pure (sgdStep euc theta grad lr wd answer) := by
  simp only [sgdStep, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, sgdUpdate_pure euc hlr hwd ht hg,
    ha, Bool.and_true]

/-- AdamW hyperparameters with statically typed positive stabilization constant
`eps : Domain.RatIn .positive`. -/
structure AdamWHyperparams where
  beta1 : Domain.RatIn .all := ⟨9 / 10, rfl⟩
  beta2 : Domain.RatIn .all := ⟨999 / 1000, rfl⟩
  eps : Domain.RatIn .positive := ⟨1 / 100000000, by decide +kernel⟩
  weightDecay : Domain.RatIn .all := ⟨1 / 1000, rfl⟩
  biasEps : Domain.RatIn .positive := ⟨1 / 100000000, by decide +kernel⟩

/-- Persistent mutable GPU optimizer state `(θ, (m, (v, (β₁^t, β₂^t))))` for
bias-corrected AdamW over any `Euclidean ty` parameter tree. Carrying the
running powers `(β₁^t, β₂^t)` initialized to `(1, 1)` keeps bias correction
purely multiplicative inside `λCh` with zero `pow` calls. -/
abbrev AdamWState (ty : Ty) : Ty :=
  .product ty (.product ty (.product ty (.product (.real .all) (.real .all))))

/-- Initial `AdamWState ty` value `(θ₀, (0, (0, (1, 1))))`. -/
def AdamWState.init {context : Ctx} {ty : Ty} (euc : Euclidean ty) (theta0 : Val context ty) :
    Val context (AdamWState ty) :=
  ch% (theta0, zeroParam euc, zeroParam euc, 1, 1)

/-- Exponential moving average first-moment update `m' = β₁ * m + (1 - β₁) * g`
across any `Euclidean ty` tree. -/
def adamFirstMoment {context : Ctx} (beta1 : Domain.RatIn .all) :
    {ty : Ty} → Euclidean ty → Val context ty → Val context ty → Val context ty
  | _, .real, m, g =>
      let oneMinusB1 : Domain.RatIn .all := ⟨1 - beta1.val, rfl⟩
      ch% beta1 * m + oneMinusB1 * g
  | _, .product l r, m, g =>
      ch% (adamFirstMoment beta1 l m.1 g.1, adamFirstMoment beta1 r m.2 g.2)
  | _, .tensor _ e, m, g =>
      ch% ⟨i ↦ adamFirstMoment beta1 e m[i] g[i]⟩

/-- Exponential moving average second-moment update `v' = β₂ * v + (1 - β₂) * g^2`
across any `Euclidean ty` tree. -/
def adamSecondMoment {context : Ctx} (beta2 : Domain.RatIn .all) :
    {ty : Ty} → Euclidean ty → Val context ty → Val context ty → Val context ty
  | _, .real, v, g =>
      let oneMinusB2 : Domain.RatIn .all := ⟨1 - beta2.val, rfl⟩
      ch%
        let gv := g
        beta2 * v + oneMinusB2 * (gv * gv)
  | _, .product l r, v, g =>
      ch% (adamSecondMoment beta2 l v.1 g.1, adamSecondMoment beta2 r v.2 g.2)
  | _, .tensor _ e, v, g =>
      ch% ⟨i ↦ adamSecondMoment beta2 e v[i] g[i]⟩

/-- Decoupled AdamW parameter update from updated moments `(m', v')` and
hoisted scalar coefficients `decayFactor = 1 - lr * wd`, `stepScale = lr / denom1`,
`invDenom2 = 1 / denom2`:
`θ' = decayFactor * θ - stepScale * (m' / (eps + sqrt(toNNReal(v' * invDenom2))))`. -/
def adamwParamUpdate {context : Ctx} (hp : AdamWHyperparams) :
    {ty : Ty} → Euclidean ty →
    Val context (.real .all) →
    Val context (.real .all) → Val context (.real .all) →
    Val context ty → Val context ty → Val context ty → Val context ty
  | _, .real, decayFactor, stepScale, invDenom2, theta, mNew, vNew =>
      ch%
        decayFactor * theta -
          stepScale * (mNew / (hp.eps + sqrt (toNNReal (vNew * invDenom2))))
  | _, .product l r, decayFactor, stepScale, invDenom2, theta, mNew, vNew =>
      ch%
        (adamwParamUpdate hp l decayFactor stepScale invDenom2 theta.1 mNew.1 vNew.1,
         adamwParamUpdate hp r decayFactor stepScale invDenom2 theta.2 mNew.2 vNew.2)
  | _, .tensor _ e, decayFactor, stepScale, invDenom2, theta, mNew, vNew =>
      ch%
        ⟨i ↦ adamwParamUpdate hp e decayFactor stepScale invDenom2
          theta[i] mNew[i] vNew[i]⟩

/-- Full pure `λCh` bias-corrected AdamW state transition:
`(θ, (m, (v, (β₁^t, β₂^t)))) × grad × lr ↦ (θ', (m', (v', (β₁^{t+1}, β₂^{t+1}))))`. -/
def adamwUpdate {context : Ctx} {ty : Ty} (euc : Euclidean ty)
    (hp : AdamWHyperparams := {})
    (state : Val context (AdamWState ty))
    (grad : Val context ty)
    (lr : Val context (.real .all)) :
    Val context (AdamWState ty) :=
  ch%
    let st := state
    let g := grad
    let lrVal := lr
    let mNew := adamFirstMoment hp.beta1 euc st.2.1 g
    let vNew := adamSecondMoment hp.beta2 euc st.2.2.1 g
    let b1Pow := hp.beta1 * st.2.2.2.1
    let b2Pow := hp.beta2 * st.2.2.2.2
    let decayFactor := 1 - lrVal * hp.weightDecay
    let stepScale := lrVal / (hp.biasEps + toNNReal (1 - b1Pow))
    let invDenom2 := 1 / (hp.biasEps + toNNReal (1 - b2Pow))
    let thetaNew := adamwParamUpdate hp euc decayFactor stepScale invDenom2 st.1 mNew vNew
    (thetaNew, mNew, vNew, b1Pow, b2Pow)

/-- Complete stateful AdamW step `(AdamWState ty, ...) → (AdamWState ty, stepAnswer)`
ready for `Church.Native.compileStateProfileWritten` device-resident execution. -/
def adamwStep {context : Ctx} {ty stepAnswer : Ty} (euc : Euclidean ty)
    (hp : AdamWHyperparams := {})
    (state : Val context (AdamWState ty))
    (grad : Val context ty)
    (lr : Val context (.real .all))
    (answer : Val context stepAnswer) :
    Val context (.product (AdamWState ty) stepAnswer) :=
  ch% (adamwUpdate euc hp state grad lr, answer)

/-! ### Purity theorems -/

@[trust_claim] theorem adamFirstMoment_pure {context : Ctx} (beta1 : Domain.RatIn .all) :
    {ty : Ty} → (euc : Euclidean ty) → {m g : Val context ty} →
    Pure m → Pure g → Pure (adamFirstMoment beta1 euc m g)
  | _, .real, _, _, hm, hg => by
      simp only [adamFirstMoment, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, hm, hg, Bool.and_true]
  | _, .product l r, _, _, hm, hg =>
      Bool.and_eq_true_iff.mpr
        ⟨adamFirstMoment_pure beta1 l (projectFirst_pure_val hm) (projectFirst_pure_val hg),
         adamFirstMoment_pure beta1 r (projectSecond_pure_val hm) (projectSecond_pure_val hg)⟩
  | _, .tensor shape e, m, g, hm, hg => by
      have hmW : Pure (Phrase.tensorIndex (m.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hm, Bool.and_true]
      have hgW : Pure (Phrase.tensorIndex (g.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hg, Bool.and_true]
      exact adamFirstMoment_pure beta1 e hmW hgW

@[trust_claim] theorem adamSecondMoment_pure {context : Ctx} (beta2 : Domain.RatIn .all) :
    {ty : Ty} → (euc : Euclidean ty) → {v g : Val context ty} →
    Pure v → Pure g → Pure (adamSecondMoment beta2 euc v g)
  | _, .real, v, _, hv, hg => by
      refine letVal_pure hg ?_
      simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
        Ty.total, hv, Bool.and_true]
  | _, .product l r, _, _, hv, hg =>
      Bool.and_eq_true_iff.mpr
        ⟨adamSecondMoment_pure beta2 l (projectFirst_pure_val hv) (projectFirst_pure_val hg),
         adamSecondMoment_pure beta2 r (projectSecond_pure_val hv) (projectSecond_pure_val hg)⟩
  | _, .tensor shape e, v, g, hv, hg => by
      have hvW : Pure (Phrase.tensorIndex (v.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hv, Bool.and_true]
      have hgW : Pure (Phrase.tensorIndex (g.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hg, Bool.and_true]
      exact adamSecondMoment_pure beta2 e hvW hgW

@[trust_claim] theorem adamwParamUpdate_pure {context : Ctx} (hp : AdamWHyperparams) :
    {ty : Ty} → (euc : Euclidean ty) →
    {decayFactor stepScale invDenom2 : Val context (.real .all)} →
    {theta mNew vNew : Val context ty} →
    Pure decayFactor → Pure stepScale → Pure invDenom2 → Pure theta → Pure mNew → Pure vNew →
    Pure (adamwParamUpdate hp euc decayFactor stepScale invDenom2 theta mNew vNew)
  | _, .real, _, _, _, _, _, _, hdf, hss, hid, ht, hm, hv => by
      simp only [adamwParamUpdate, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, hdf, hss, hid, ht,
        hm, hv, Bool.and_true]
  | _, .product l r, _, _, _, _, _, _, hdf, hss, hid, ht, hm, hv =>
      Bool.and_eq_true_iff.mpr
        ⟨adamwParamUpdate_pure hp l hdf hss hid
            (projectFirst_pure_val ht) (projectFirst_pure_val hm) (projectFirst_pure_val hv),
         adamwParamUpdate_pure hp r hdf hss hid
            (projectSecond_pure_val ht) (projectSecond_pure_val hm) (projectSecond_pure_val hv)⟩
  | _, .tensor shape e, decayFactor, stepScale, invDenom2, theta, mNew, vNew,
      hdf, hss, hid, ht, hm, hv => by
      have hdfW : Pure (decayFactor.weaken (.index shape)) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hdf
      have hssW : Pure (stepScale.weaken (.index shape)) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hss
      have hidW : Pure (invDenom2.weaken (.index shape)) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hid
      have htW : Pure (Phrase.tensorIndex (theta.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, ht, Bool.and_true]
      have hmW : Pure (Phrase.tensorIndex (mNew.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hm, Bool.and_true]
      have hvW : Pure (Phrase.tensorIndex (vNew.weaken (.index shape)) (.var .head)) := by
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
          Ty.total, hv, Bool.and_true]
      exact adamwParamUpdate_pure hp e hdfW hssW hidW htW hmW hvW

@[trust_claim] theorem euclidean_total {ty : Ty} (euc : Euclidean ty) : ty.total = true :=
  euc.parameter_context.1.total

@[trust_claim] theorem adamwUpdate_pure {context : Ctx} {ty : Ty} (euc : Euclidean ty)
    (hp : AdamWHyperparams := {})
    {state : Val context (AdamWState ty)} {grad : Val context ty}
    {lr : Val context (.real .all)}
    (hs : Pure state) (hg : Pure grad) (hlr : Pure lr) :
    Pure (adamwUpdate euc hp state grad lr) := by
  have hT : ty.total = true := euclidean_total euc
  have hSt : (AdamWState ty).total = true :=
    Bool.and_eq_true_iff.mpr
      ⟨hT, Bool.and_eq_true_iff.mpr ⟨hT, Bool.and_eq_true_iff.mpr ⟨hT, rfl⟩⟩⟩
  have hgW : Pure (grad.weaken (AdamWState ty)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hg
  have hlrW : Pure (lr.rename (Renaming.skip ty (Renaming.weaken (AdamWState ty)))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hlr
  have hVarSt : ∀ {c : Ctx} (v : Var c (AdamWState ty)), Pure (Phrase.var v) := fun _ => hSt
  have hVarTy : ∀ {c : Ctx} (v : Var c ty), Pure (Phrase.var v) := fun _ => hT
  refine letVal_pure hs (letVal_pure hgW (letVal_pure hlrW
    (letVal_pure (adamFirstMoment_pure hp.beta1 euc (projectFirst_pure_val (projectSecond_pure_val (hVarSt _))) (hVarTy _))
      (letVal_pure (adamSecondMoment_pure hp.beta2 euc (projectFirst_pure_val (projectSecond_pure_val (projectSecond_pure_val (hVarSt _)))) (hVarTy _))
        (letVal_pure ?_ (letVal_pure ?_ (letVal_pure rfl (letVal_pure rfl (letVal_pure rfl
          (letVal_pure ?_ ?_))))))))))
  · exact Bool.and_eq_true_iff.mpr
      ⟨rfl, projectFirst_pure_val (projectSecond_pure_val (projectSecond_pure_val (projectSecond_pure_val (hVarSt _))))⟩
  · exact Bool.and_eq_true_iff.mpr
      ⟨rfl, projectSecond_pure_val (projectSecond_pure_val (projectSecond_pure_val (projectSecond_pure_val (hVarSt _))))⟩
  · exact adamwParamUpdate_pure hp euc (rfl : Pure (Phrase.var _)) rfl rfl
      (projectFirst_pure_val (hVarSt _)) (hVarTy _) (hVarTy _)
  · exact Bool.and_eq_true_iff.mpr
      ⟨hVarTy _, Bool.and_eq_true_iff.mpr ⟨hVarTy _, Bool.and_eq_true_iff.mpr ⟨hVarTy _, rfl⟩⟩⟩

@[trust_claim] theorem adamwStep_pure {context : Ctx} {ty stepAnswer : Ty} (euc : Euclidean ty)
    (hp : AdamWHyperparams := {})
    {state : Val context (AdamWState ty)} {grad : Val context ty}
    {lr : Val context (.real .all)} {answer : Val context stepAnswer}
    (hs : Pure state) (hg : Pure grad) (hlr : Pure lr) (ha : Pure answer) :
    Pure (adamwStep euc hp state grad lr answer) := by
  simp only [adamwStep, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, adamwUpdate_pure euc hp hs hg hlr,
    ha, Bool.and_true]

/-- Packed flat AdamW optimizer state `ℝ^([n])` of `(θ_i, (m_i, v_i))` triples.
Lowers to three coalesced device-resident GPU state slots (`θ`, `m`, `v`) while
allowing the entire bias-corrected AdamW update to run in one fused `tabulate`
regardless of parameter-tree depth. -/
abbrev AdamWPackedState (n : Nat) : Ty :=
  .tensor [n] (.product (.real .all) (.product (.real .all) (.real .all)))

/-- Single-pass bias-corrected AdamW update over a packed flat parameter state
`AdamWPackedState n`, given scalar schedule coefficients `decayFactor = 1 - lr * wd`,
`stepScale = lr / (1 - β₁^t)`, and `invDenom2 = 1 / (1 - β₂^t)`. -/
def adamwPackedUpdate {context : Ctx} {n : Nat} (hp : AdamWHyperparams := {})
    (state : Val context (AdamWPackedState n))
    (grad : Val context (.tensor [n] (.real .all)))
    (decayFactor stepScale invDenom2 : Val context (.real .all)) :
    Val context (AdamWPackedState n) :=
  let oneMinusB1 : Domain.RatIn .all := ⟨1 - hp.beta1.val, rfl⟩
  let oneMinusB2 : Domain.RatIn .all := ⟨1 - hp.beta2.val, rfl⟩
  ch%
    let env := (state, grad, decayFactor, stepScale, invDenom2)
    ⟨i ↦
      let gVal := env.2.1[i]
      let mNew := hp.beta1 * env.1[i].2.1 + oneMinusB1 * gVal
      let vNew := hp.beta2 * env.1[i].2.2 + oneMinusB2 * (gVal * gVal)
      let denom : ℝ>0 := hp.eps + sqrt (toNNReal (vNew * env.2.2.2.2))
      let thetaNew := env.2.2.1 * env.1[i].1 - env.2.2.2.1 * (mNew / denom)
      (thetaNew, mNew, vNew)⟩

/-- Complete single-pass stateful packed AdamW step
`(AdamWPackedState n, ...) → (AdamWPackedState n, stepAnswer)`. -/
def adamwPackedStep {context : Ctx} {n : Nat} {stepAnswer : Ty} (hp : AdamWHyperparams := {})
    (state : Val context (AdamWPackedState n))
    (grad : Val context (.tensor [n] (.real .all)))
    (decayFactor stepScale invDenom2 : Val context (.real .all))
    (answer : Val context stepAnswer) :
    Val context (.product (AdamWPackedState n) stepAnswer) :=
  ch% (adamwPackedUpdate hp state grad decayFactor stepScale invDenom2, answer)

/-- Purity of `adamwPackedUpdate`. -/
@[trust_claim] theorem adamwPackedUpdate_pure {context : Ctx} {n : Nat}
    (hp : AdamWHyperparams := {})
    {state : Val context (AdamWPackedState n)}
    {grad : Val context (.tensor [n] (.real .all))}
    {decayFactor stepScale invDenom2 : Val context (.real .all)}
    (hs : Pure state) (hg : Pure grad)
    (hdf : Pure decayFactor) (hss : Pure stepScale) (hid : Pure invDenom2) :
    Pure (adamwPackedUpdate hp state grad decayFactor stepScale invDenom2) := by
  have hIn : Pure (Phrase.pair state
      (Phrase.pair grad (Phrase.pair decayFactor (Phrase.pair stepScale invDenom2)))) := by
    simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, hs, hg, hdf, hss, hid, Bool.and_true]
  refine letVal_pure hIn ?_
  change Pure (Phrase.tabulate _)
  simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]

/-- Purity of `adamwPackedStep`. -/
@[trust_claim] theorem adamwPackedStep_pure {context : Ctx} {n : Nat} {stepAnswer : Ty}
    (hp : AdamWHyperparams := {})
    {state : Val context (AdamWPackedState n)}
    {grad : Val context (.tensor [n] (.real .all))}
    {decayFactor stepScale invDenom2 : Val context (.real .all)}
    {answer : Val context stepAnswer}
    (hs : Pure state) (hg : Pure grad)
    (hdf : Pure decayFactor) (hss : Pure stepScale) (hid : Pure invDenom2)
    (ha : Pure answer) :
    Pure (adamwPackedStep hp state grad decayFactor stepScale invDenom2 answer) := by
  simp only [adamwPackedStep, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    adamwPackedUpdate_pure hp hs hg hdf hss hid, ha, Bool.and_true]

end RePPL.NN.Optim
