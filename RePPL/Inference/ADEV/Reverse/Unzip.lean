module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Unzip.Auto
public import RePPL.Inference.ADEV.Reverse.Staged
public import RePPL.Inference.ADEV.Reverse.StagedAnswer
public import RePPL.Inference.ADEV.Distributions.Normal.Split
public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Split
public import RePPL.Inference.ADEV.Distributions.Categorical.Split
public import RePPL.Inference.ADEV.Rules.Score
meta import Trust.Claim

@[expose] public section

/-! Unzipping generated ADEV programs into a direction-independent primal
probability program and a linear residual `Lin` over its recorded tape.

Each `CodeSplit` packages a primal `Code context .prob (.product ty tape)` with
its `FirstOrderInterpretation`, a taped weight readout, and a `Lin` residual
with `Lin.Reads` whose reconstruction agrees with the forward generated program
at every zipped environment. Measurability of the zipped reconstruction follows
automatically from `Lin.toPhrase` and `Evidence.valueMeasurable` via
`zip_encode_measurable` and `lin_denote_encode_measurable`.

Combinators cover pure returns (`ret`, preserving `recompute` checkpoint
boundaries with `tape = .unit`), grade lifts (`lift`), `score`, `uniform`,
sequential `bind` (evaluating each child residual once without duplication),
reparameterized `gaussian` and `diagonalNormal` draws, score-function
`categorical` draws, and `normalize`. `toUnweightedStagedAnswer` and
`toStagedAnswer` connect any `CodeSplit` of a sound `ADEV.Plan.Built` to
`Staged.StagedAnswer`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Inference.Derivative.Continuous (Estimates)
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Scalar RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging
open RePPL.Inference.ADEV.Reverse.Staged

/-! ### Automatic measurability of zipped `Lin` residuals -/

/-- Zipping a measurable primal map with a measurable encoded fiber map on a
sum-free first-order type is measurable into the dual space. -/
@[trust_claim] theorem zip_encode_measurable {α : Type} {space : Space α} :
    {ty : Ty} → (fo : FirstOrder ty) → (free : SumFree ty) → (tr : Tracked ty) →
    (v : α → ty.denote base) → (hv : MeasurableMap space fo.space v) →
    (t : (a : α) → Fiber ty (v a)) →
    (ht : MeasurableMap space (fiberTy_firstOrder ty).space (fun a => Fiber.encode (t a))) →
    MeasurableMap space (Dual.Core.dual_firstOrder fo).space (fun a => zip tr (v a) (t a))
  | .unit, .unit, .unit, _, _, hv, _, _ => hv
  | .bool, .bool, .bool, _, _, hv, _, _ => hv
  | .atom, .atom, .atom, _, _, hv, _, _ => hv
  | .nat, .nat, .nat, _, _, hv, _, _ => hv
  | .index _, .index _, .index _, _, _, hv, _, _ => hv
  | .real .unitInterval, .real .unitInterval, .real .unitInterval, _, _, hv, _, _ => hv
  | .real .all, .real .all, .real .all, _, _, hv, _, ht => Space.pair_measurable hv ht
  | .real .nonneg, .real .nonneg, .real .nonneg, _, _, hv, _, ht => Space.pair_measurable hv ht
  | .real .positive, .real .positive, .real .positive, _, _, hv, _, ht => Space.pair_measurable hv ht
  | .real .nonzero, .real .nonzero, .real .nonzero, _, _, hv, _, ht => Space.pair_measurable hv ht
  | .real .aboveMinusOne, .real .aboveMinusOne, .real .aboveMinusOne, _, _, hv, _, ht =>
      Space.pair_measurable hv ht
  | .product _ _, .product lF rF, .product lFr rFr, tr, v, hv, t, ht =>
      Space.pair_measurable
        (zip_encode_measurable lF lFr tr.1 (fun a => (v a).1)
          (MeasurableMap.comp (Space.first_measurable _ _) hv)
          (fun a => (t a).1)
          (MeasurableMap.comp (Space.first_measurable _ _) ht))
        (zip_encode_measurable rF rFr tr.2 (fun a => (v a).2)
          (MeasurableMap.comp (Space.second_measurable _ _) hv)
          (fun a => (t a).2)
          (MeasurableMap.comp (Space.second_measurable _ _) ht))
  | .tensor _ _, .tensor _ eF, .tensor _ eFr, tr, v, hv, t, ht =>
      Space.pi_measurable fun i =>
        zip_encode_measurable eF eFr tr (fun a => v a i)
          (MeasurableMap.comp (Space.coordinate_measurable _ i) hv)
          (fun a => t a i)
          (MeasurableMap.comp (Space.coordinate_measurable _ i) ht)

/-- For any `Lin` residual with `Reads`, evaluating it on a fixed direction
across samples yields a measurable encoded fiber map. -/
@[trust_claim] theorem lin_denote_encode_measurable {context : Ctx} {latent source target : Ty}
    (envFO : FirstOrderContext context) (latentFO : FirstOrder latent)
    {sourcePoint : Env base context → source.denote base}
    {targetPoint : Env base (latent :: context) → target.denote base}
    (lin : Lin (latent :: context) source (fun r => sourcePoint r.2) target targetPoint)
    (reads : lin.Reads)
    (point : Env base context)
    (direction : Fiber source (sourcePoint point)) :
    MeasurableMap latentFO.space (fiberTy_firstOrder target).space
      (fun sample => Fiber.encode (lin.denote (sample, point) direction)) := by
  have hVal : MeasurableMap
      (FirstOrderContext.cons (fiberTy_firstOrder source)
        (FirstOrderContext.cons latentFO envFO)).space
      (fiberTy_firstOrder target).space
      (fun e => (lin.toPhrase reads).eval base (Lin.toPhrase_pure lin reads) e) :=
    Evidence.valueMeasurable
      (FirstOrderContext.cons (fiberTy_firstOrder source)
        (FirstOrderContext.cons latentFO envFO))
      (fiberTy_firstOrder target)
      (lin.toPhrase reads) (Lin.toPhrase_pure lin reads)
  have hComp : MeasurableMap latentFO.space (fiberTy_firstOrder target).space
      (fun sample => (lin.toPhrase reads).eval base (Lin.toPhrase_pure lin reads)
        (Fiber.encode direction, (sample, point))) :=
    MeasurableMap.comp hVal
      (Space.pair_measurable
        (MeasurableMap.constant latentFO.space (fiberTy_firstOrder source).space
          (Fiber.encode direction))
        (Space.pair_measurable (MeasurableMap.identity latentFO.space)
          (MeasurableMap.constant latentFO.space envFO.space point)))
  intro set hSet
  exact Staging.measurable_congr hComp
    (fun sample => Lin.toPhrase_denote_encode lin reads (sample, point) direction) hSet

/-- Automatic measurability of a `CodeSplit`'s zipped sample reconstruction. -/
theorem codeSplit_zip_measurable {context : Ctx} {ty tape : Ty}
    (envFO : FirstOrderContext context) (resultFO : FirstOrder ty) (tapeFO : FirstOrder tape)
    (resultFree : SumFree ty) (resultTracked : Tracked ty)
    (weight : TapeRead (.product ty tape :: context) (.real .all))
    (residual : Lin (.product ty tape :: context)
      (ctxTy context) (fun recorded => Env.toTy recorded.2)
      (.product ty (.real .all)) (fun recorded => (recorded.1.1, weight.at recorded)))
    (reads : residual.Reads)
    (point : Env base context) (direction : EnvFiber context point) :
    MeasurableMap (FirstOrder.product resultFO tapeFO).space
      (Inference.ADEV.Code.entry_firstOrder resultFO).space
      (fun sample =>
        zip resultTracked.weighted (sample.1, weight.at (sample, point))
          (residual.denote (sample, point) direction)) := by
  have hWeightVal : MeasurableMap
      (FirstOrderContext.cons (FirstOrder.product resultFO tapeFO) envFO).space
      (FirstOrder.real .all).space
      (fun e => weight.at e) :=
    Evidence.valueMeasurable (FirstOrderContext.cons (FirstOrder.product resultFO tapeFO) envFO)
      (.real .all) weight.value weight.pure
  have hWeightSample : MeasurableMap (FirstOrder.product resultFO tapeFO).space
      (FirstOrder.real .all).space (fun sample => weight.at (sample, point)) :=
    MeasurableMap.comp hWeightVal
      (Space.pair_measurable (MeasurableMap.identity (FirstOrder.product resultFO tapeFO).space)
        (MeasurableMap.constant (FirstOrder.product resultFO tapeFO).space envFO.space point))
  have hPair : MeasurableMap (FirstOrder.product resultFO tapeFO).space
      (FirstOrder.product resultFO (.real .all)).space
      (fun sample => (sample.1, weight.at (sample, point))) :=
    Space.pair_measurable (Space.first_measurable resultFO.space tapeFO.space) hWeightSample
  intro set hSet
  exact zip_encode_measurable (.product resultFO (.real .all)) (.product resultFree (.real .all))
    resultTracked.weighted
    (fun sample => (sample.1, weight.at (sample, point))) hPair
    (fun sample => residual.denote (sample, point) direction)
    (lin_denote_encode_measurable envFO (.product resultFO tapeFO) residual reads point direction) hSet

/-! ### Total safe reciprocal for score-function and normalization linear maps -/

/-- Total reciprocal `if x = 0 then 0 else 1 / x` in Church syntax, matching
`Dedekind.div dx x` for every real `x` (including `x = 0`). -/
def safeInvVal {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch% match toNonzero? x with
  | none => 0
  | some value => (1 : ℝ) / value

theorem safeInvVal_pure {context : Ctx} {x : Val context (.real .all)} (pure : Pure x) :
    Pure (safeInvVal x) := by
  simp only [safeInvVal, Syntax.Core.Pure, Phrase.admitted, Ty.total, pure, Bool.and_true]

theorem safeInvVal_zero {context : Ctx} (x : Val context (.real .all)) (pure : Pure x)
    (env : Env base context) (hz : (x.eval base pure env).val = Dedekind.zero) :
    ((safeInvVal x).eval base (safeInvVal_pure pure) env).val = Dedekind.zero := by
  have hNot : ¬ Domain.nonzero.Holds (x.eval base pure env).val := fun h => h hz
  simp only [safeInvVal, phrase_eval, UnaryOp.eval]
  have hCl : base.classify .nonzero (x.eval base pure env).val = .inl () :=
    RePPL.Ch.Carrier.Base.classify_of_not_holds hNot
  rw [hCl]
  exact Dedekind.ofRat_zero

theorem safeInvVal_nonzero {context : Ctx} (x : Val context (.real .all)) (pure : Pure x)
    (env : Env base context) (hne : (x.eval base pure env).val ≠ Dedekind.zero) :
    ((safeInvVal x).eval base (safeInvVal_pure pure) env).val =
      Dedekind.div (base.rat 1) (x.eval base pure env).val := by
  simp only [safeInvVal, phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get]
  have hCl : base.classify .nonzero (x.eval base pure env).val = .inr ⟨_, hne⟩ :=
    RePPL.Ch.Carrier.Base.classify_of_holds (holds := Domain.nonzero.Holds) hne
  rw [hCl]
  rfl

/-- Multiplying any tangent `dx` by `safeInvVal x` equals `Dedekind.div dx x`
at every real `x`, including `x = 0`. -/
theorem safeInvVal_mul_eq_div {context : Ctx} (x : Val context (.real .all)) (pure : Pure x)
    (env : Env base context) (dx : base.real) :
    Dedekind.mul ((safeInvVal x).eval base (safeInvVal_pure pure) env).val dx =
      Dedekind.div dx (x.eval base pure env).val := by
  by_cases h : (x.eval base pure env).val = Dedekind.zero
  · rw [safeInvVal_zero x pure env h, h, Dedekind.zero_mul, Dedekind.div_zero]
  · rw [safeInvVal_nonzero x pure env h]
    have h1 : base.rat 1 = Dedekind.one := Dedekind.ofRat_one
    rw [h1]
    real_grind

/-- `TapeRead` wrapper for `safeInvVal`. -/
def safeInvRead {context : Ctx} (read : TapeRead context (.real .all)) :
    TapeRead context (.real .all) :=
  ⟨safeInvVal read.value, safeInvVal_pure read.pure⟩

/-! ### `CodeSplit` -/

/-- A reverse-mode unzipping of a generated ADEV program: a direction-free
primal probability program returning the result beside a first-order tape, a
taped weight readout, and a linear residual `Lin` whose reconstruction matches
the forward generated kernel at every zipped environment. -/
structure CodeSplit {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (tracked : TrackedCtx context) (resultTracked : Tracked ty)
    (ctxFree : SumFree (ctxTy context)) (resultFree : SumFree ty)
    (generated : Inference.ADEV.Code.Generated environment result) where
  tape : Ty
  tapeType : FirstOrder tape
  primal : Code context .prob (.product ty tape)
  primalInterp : FirstOrderInterpretation environment (.product result tapeType) primal
  weight : TapeRead (.product ty tape :: context) (.real .all)
  residual : Lin (.product ty tape :: context)
    (ctxTy context) (fun recorded => Env.toTy recorded.2)
    (.product ty (.real .all)) (fun recorded => (recorded.1.1, weight.at recorded))
  reads : residual.Reads
  reconstructs : ∀ (point : Env base context) (direction : EnvFiber context point),
    generated.interpretation.kernel (zipEnv tracked point direction) =
      (primalInterp.kernel point).map
        (fun sample =>
          zip resultTracked.weighted (sample.1, weight.at (sample, point))
            (residual.denote (sample, point) direction))
        (codeSplit_zip_measurable environment result tapeType resultFree resultTracked
          weight residual reads point direction)

namespace CodeSplit

/-- Every `CodeSplit` yields a `Staging` certificate. -/
@[trust_claim] noncomputable def toStaging {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {generated : Inference.ADEV.Code.Generated environment result}
    (split : CodeSplit tracked resultTracked ctxFree resultFree generated) :
    Staging tracked resultTracked generated where
  latent := .product ty split.tape
  latentType := .product result split.tapeType
  law := split.primalInterp.kernel
  primal point sample := (sample.1, split.weight.at (sample, point))
  tangent point sample dir := split.residual.denote (sample, point) dir
  linear point sample := split.residual.denote_linear (sample, point)
  measurable point dir :=
    codeSplit_zip_measurable environment result split.tapeType resultFree resultTracked
      split.weight split.residual split.reads point dir
  reconstructs := split.reconstructs

/-- The split's primal law is a point mass at every environment (true for all
draw-free programs). -/
def IsPointMass {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {generated : Inference.ADEV.Code.Generated environment result}
    (split : CodeSplit tracked resultTracked ctxFree resultFree generated) : Prop :=
  ∀ point : Env base context, ∃ sample, split.primalInterp.kernel point = Measure.dirac _ sample

/-- The split carries constant unit weight with zero weight tangent (true for
`ret`, `uniform`, `gaussian`, `diagonalNormal`, and their `bind` compositions). -/
structure IsUnweighted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {generated : Inference.ADEV.Code.Generated environment result}
    (split : CodeSplit tracked resultTracked ctxFree resultFree generated) : Prop where
  weight_one : ∀ sample point, (split.weight.at (sample, point)).val = base.rat 1
  tangent_zero : ∀ sample point dir, (split.residual.denote (sample, point) dir).2.val = Dedekind.zero

/-! ### Combinators: `ret`, `lift`, `score`, `uniform` -/

/-- Unzip a pure return `Code.Generated.ret value pure` from a `ValueSplit`.
Preserves `recompute` checkpoint boundaries verbatim (`tape = valueSplit.saved`). -/
@[trust_claim] noncomputable def ret {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)}
    {value : Val context ty} {pure : Pure value}
    (valueSplit : ValueSplit tracked resultTracked value pure) :
    CodeSplit tracked resultTracked ctxFree valueSplit.free
      (Inference.ADEV.Code.Generated.ret (environment := environment) (result := result) value pure) where
  tape := valueSplit.saved
  tapeType := valueSplit.savedType
  primal := .ret valueSplit.primalAndTape
  primalInterp := FirstOrderInterpretation.ret valueSplit.primalAndTape_pure
  weight := ⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩
  residual :=
    .pair
      (.compose
        (.transport
          (sourcePoint := fun (recorded : Env base (.product ty valueSplit.saved :: context)) =>
            value.eval base pure recorded.2)
          (targetPoint := fun (recorded : Env base (.product ty valueSplit.saved :: context)) =>
            recorded.1.1)
          valueSplit.free)
        valueSplit.rootResidual)
      .zero
  reads := by
    dsimp only [Lin.Reads, Lin.Every]
    exact ⟨freeEnds ctxFree (.product valueSplit.free (.real .all)),
      ⟨freeEnds ctxFree valueSplit.free,
        freeEnds valueSplit.free valueSplit.free,
        valueSplit.reads _ _ _⟩,
      freeEnds ctxFree (.real .all)⟩
  reconstructs point direction := by
    rw [Inference.ADEV.Code.Generated.ret_kernel,
      FirstOrderInterpretation.kernel_ret_eval valueSplit.primalAndTape_pure _ point,
      Measure.map_dirac]
    refine congrArg (Measure.dirac _) ?_
    refine Prod.ext ?_ ?_
    · refine (valueSplit.dual_root point direction).trans ?_
      exact (zip_transport valueSplit.free resultTracked (valueSplit.primal_eq point).symm _).symm
    · simp only [Inference.ADEV.Code.unitJetValue, zip, ty_walk, zipAlgebra, zipLane,
        Lin.denote, TapeRead.at, phrase_eval, LiteralForm.denote, Fiber.zero, Lane.zero,
        Carrier.Stock.Real.realLift]
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext Dedekind.ofRat_zero)

theorem ret_isPointMass {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)}
    {value : Val context ty} {pure : Pure value}
    (valueSplit : ValueSplit tracked resultTracked value pure) :
    (CodeSplit.ret (environment := environment) (result := result) (ctxFree := ctxFree)
      valueSplit).IsPointMass := fun point => by
  dsimp only [CodeSplit.ret]
  exact ⟨_, FirstOrderInterpretation.kernel_ret_eval valueSplit.primalAndTape_pure _ point⟩

theorem ret_isUnweighted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)}
    {value : Val context ty} {pure : Pure value}
    (valueSplit : ValueSplit tracked resultTracked value pure) :
    (CodeSplit.ret (environment := environment) (result := result) (ctxFree := ctxFree)
      valueSplit).IsUnweighted where
  weight_one _ _ := by
    simp only [CodeSplit.ret, TapeRead.at, phrase_eval]
    rfl
  tangent_zero _ _ _ := by
    dsimp only [CodeSplit.ret, Lin.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]

/-- Lifting a probability program to `sfin` preserves its `CodeSplit` unchanged. -/
abbrev lift {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {generated : Inference.ADEV.Code.Generated environment result}
    (split : CodeSplit tracked resultTracked ctxFree resultFree generated) :
    CodeSplit tracked resultTracked ctxFree resultFree generated :=
  split

/-- Unzip a `score` statement `Code.Generated.score weightVal pure` from a
`ValueSplit` of its nonnegative weight. -/
@[trust_claim] noncomputable def score {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    {weightVal : Val context (.real .nonneg)} {weightPure : Pure weightVal}
    (weightSplit : ValueSplit tracked (trivial : Tracked (.real .nonneg)) weightVal weightPure) :
    CodeSplit tracked (trivial : Tracked .unit) ctxFree .unit
      (Inference.ADEV.Code.Generated.score (environment := environment) weightVal weightPure) :=
  let wTape := Ty.product (.real .nonneg) weightSplit.saved
  let fullTy := Ty.product .unit wTape
  let fullTotal : fullTy.total = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, weightSplit.tape_total⟩
  let headRead : TapeRead (fullTy :: context) fullTy := TapeRead.head fullTotal
  let wRead : TapeRead (fullTy :: context) (.real .all) :=
    ⟨widenRealToAll headRead.second.first.value, widenRealToAll_pure headRead.second.first.pure⟩
  { tape := wTape
    tapeType := weightSplit.tapeType
    primal := .ret (.pair .unit weightSplit.primalAndTape)
    primalInterp := FirstOrderInterpretation.ret (pair_pure_val rfl weightSplit.primalAndTape_pure)
    weight := wRead
    residual :=
      .pair .zero
        (.compose
          (.leaf (.real (domain := .nonneg)) (.real (domain := .all))
            (sourcePoint := fun (recorded : Env base (fullTy :: context)) =>
              weightVal.eval base weightPure recorded.2)
            (targetPoint := fun (recorded : Env base (fullTy :: context)) => wRead.at recorded))
          (weightSplit.residual
            (fun (recorded : Env base (fullTy :: context)) => recorded.2)
            (TapeSubst.root fullTy context)
            headRead.second))
    reads := by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree (.product .unit (.real .all)),
        freeEnds ctxFree .unit,
        ⟨freeEnds ctxFree (.real .all),
          freeEnds (.real .nonneg) (.real .all),
          weightSplit.reads _ _ _⟩⟩
    reconstructs := fun point direction => by
      rw [Inference.ADEV.Code.Generated.score_kernel,
        FirstOrderInterpretation.kernel_ret_eval (pair_pure_val rfl weightSplit.primalAndTape_pure) _ point,
        Measure.map_dirac]
      refine congrArg (Measure.dirac _) ?_
      let st : Env base (fullTy :: context) :=
        (Phrase.eval base (Phrase.pair .unit weightSplit.primalAndTape)
          (pair_pure_val rfl weightSplit.primalAndTape_pure) point, point)
      have hStPair : st = (((), weightSplit.primalAndTape.eval base weightSplit.primalAndTape_pure point), point) := by
        simp only [st, phrase_eval]
      have hW := weightSplit.dual_eq
        (fun (recorded : Env base (fullTy :: context)) => recorded.2)
        (TapeSubst.root fullTy context)
        headRead.second st direction
        (TapeSubst.root_agrees fullTy context st)
        (by
          rw [TapeRead.second_at, TapeRead.head_at]
          simp only [st, phrase_eval])
      have hWVal : (wRead.at st).val = (weightVal.eval base weightPure point).val := by
        refine (widenRealToAll_eval_val _ headRead.second.first.pure wRead.pure st).trans ?_
        change (headRead.second.first.at st).val = _
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
        simp only [phrase_eval]
        exact congrArg Subtype.val (weightSplit.primal_eq point)
      simp only [Inference.ADEV.Dual.embedJet, Inference.ADEV.Dual.projectJet,
        zip, ty_walk, zipAlgebra, zipLane, Lin.denote, Fiber.ofReal, Fiber.toReal,
        Lane.ofReal, Lane.toReal] at hW ⊢
      rw [hW]
      exact Prod.ext rfl (Prod.ext (Subtype.ext hWVal.symm) (Subtype.ext rfl)) }

theorem score_isPointMass {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    {weightVal : Val context (.real .nonneg)} {weightPure : Pure weightVal}
    (weightSplit : ValueSplit tracked (trivial : Tracked (.real .nonneg)) weightVal weightPure) :
    (CodeSplit.score (environment := environment) (ctxFree := ctxFree) weightSplit).IsPointMass :=
  fun point => by
    dsimp only [CodeSplit.score]
    exact ⟨_, FirstOrderInterpretation.kernel_ret_eval (pair_pure_val rfl weightSplit.primalAndTape_pure) _ point⟩

/-- Unzip a `uniform` draw `Code.Generated.uniform environment`. -/
@[trust_claim] noncomputable def uniform {context : Ctx}
    (environment : FirstOrderContext context)
    (tracked : TrackedCtx context) (ctxFree : SumFree (ctxTy context)) :
    CodeSplit tracked (trivial : Tracked (.real .unitInterval)) ctxFree (.real .unitInterval)
      (Inference.ADEV.Code.Generated.uniform environment) where
  tape := .unit
  tapeType := .unit
  primal := .bind (.prim .uniform .argsNil) (.ret (.pair (.var .head) .unit))
  primalInterp :=
    (FirstOrderInterpretation.uniform (e := environment) (o := .real .unitInterval)).bind
      (FirstOrderInterpretation.ret (pair_pure_val rfl rfl))
  weight := ⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩
  residual := .zero
  reads := freeEnds ctxFree (.product (.real .unitInterval) (.real .all))
  reconstructs point direction := by
    rw [Inference.ADEV.Code.Generated.uniform_kernel]
    have hLaw := FirstOrderInterpretation.kernel_bind_ret
      (o := FirstOrder.product (.real .unitInterval) .unit)
      (value := Phrase.pair (.var .head) .unit) (.real .unitInterval)
      (pair_pure_val rfl rfl)
      ((FirstOrderInterpretation.uniform (e := environment) (o := .real .unitInterval)).bind
        (FirstOrderInterpretation.ret (o := FirstOrder.product (.real .unitInterval) .unit)
          (pair_pure_val rfl rfl)))
      (FirstOrderInterpretation.ret (o := FirstOrder.product (.real .unitInterval) .unit)
        (pair_pure_val rfl rfl)) point
      (by
        simp only [phrase_eval, Var.get]
        intro set hSet
        exact Space.pair_measurable
          (MeasurableMap.identity (FirstOrder.real .unitInterval).space)
          (MeasurableMap.constant (FirstOrder.real .unitInterval).space FirstOrder.unit.space ()) hSet)
    have hUni := FirstOrderInterpretation.kernel_uniform_apply
      (FirstOrderInterpretation.uniform (e := environment) (o := .real .unitInterval)) point
    erw [hLaw, hUni]
    refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
    refine Measure.map_congr_function _ _ _ (funext fun draw => ?_)
    simp only [phrase_eval, Var.get, Inference.ADEV.Code.unitJetValue, zip, ty_walk, zipAlgebra, zipLane,
      Lin.denote, TapeRead.at, LiteralForm.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]
    exact Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext Dedekind.ofRat_zero))

theorem uniform_isUnweighted {context : Ctx}
    (environment : FirstOrderContext context)
    (tracked : TrackedCtx context) (ctxFree : SumFree (ctxTy context)) :
    (CodeSplit.uniform environment tracked ctxFree).IsUnweighted where
  weight_one _ _ := by
    simp only [CodeSplit.uniform, TapeRead.at, phrase_eval]
    rfl
  tangent_zero _ _ _ := by
    dsimp only [CodeSplit.uniform, Lin.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]

/-! ### Sequential `bind` without residual duplication -/

private theorem renaming_eval_tail4 {a b c d : Ty} :
    {context : Ctx} → (va : a.denote base) → (vb : b.denote base) →
    (vc : c.denote base) → (vd : d.denote base) → (env : Env base context) →
    Renaming.eval base (fun v => Var.tail (Var.tail (Var.tail (Var.tail v))))
      (va, vb, vc, vd, env) = env
  | [], _, _, _, _, () => rfl
  | _ :: _, va, vb, vc, vd, (_, t) =>
      Prod.ext rfl (renaming_eval_tail4 va vb vc vd t)

/-- Unzip a sequential `Code.Generated.bind source continuation`, running each
child primal and each child residual exactly once (strictly linear in depth). -/
@[trust_claim] noncomputable def bind {context : Ctx} {first ty : Ty}
    {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {firstTracked : Tracked first} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {firstFree : SumFree first} {resultFree : SumFree ty}
    {source : Inference.ADEV.Code.Generated environment firstType .point}
    {continuation : Inference.ADEV.Code.Generated (FirstOrderContext.cons firstType environment) result .point}
    (s1 : CodeSplit tracked firstTracked ctxFree firstFree source)
    (s2 : CodeSplit (context := first :: context) (⟨firstTracked, tracked⟩ : TrackedCtx (first :: context))
      resultTracked (.product firstFree ctxFree) resultFree continuation) :
    CodeSplit tracked resultTracked ctxFree resultFree
      (Inference.ADEV.Code.Generated.bind source continuation) :=
  let raw1Ty := Ty.product first s1.tape
  let raw2Ty := Ty.product ty s2.tape
  let tapeTy := Ty.product raw1Ty s2.tape
  let fullTy := Ty.product ty tapeTy
  let raw1FO : FirstOrder raw1Ty := .product firstType s1.tapeType
  let raw2FO : FirstOrder raw2Ty := .product result s2.tapeType
  let tapeFO : FirstOrder tapeTy := .product raw1FO s2.tapeType
  let raw1Total : raw1Ty.total = true := raw1FO.total
  let raw2Total : raw2Ty.total = true := raw2FO.total
  let fullTotal : fullTy.total = true := (FirstOrder.product result tapeFO).total
  let skip1 : Renaming (first :: context) (first :: raw1Ty :: context) :=
    Renaming.lift (Renaming.weaken raw1Ty)
  let retBind : Val (raw2Ty :: first :: raw1Ty :: context) fullTy :=
    .pair (.projectFirst (.var .head))
      (.pair (.var (.tail (.tail .head))) (.projectSecond (.var .head)))
  let retBindPure : Pure retBind :=
    pair_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw2Total _))
      (pair_pure_val (Inference.ADEV.Code.var_pure raw1Total _)
        (projectSecond_pure_val (Inference.ADEV.Code.var_pure raw2Total _)))
  let bindPrimal : Code context .prob fullTy :=
    .bind s1.primal
      (.bind (.ret (.projectFirst (.var .head)))
        (.bind (s2.primal.rename skip1) (.ret retBind)))
  let bindPrimalInterp : FirstOrderInterpretation environment (.product result tapeFO) bindPrimal :=
    s1.primalInterp.bind
      ((FirstOrderInterpretation.ret
          (o := firstType)
          (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total _))).bind
        ((s2.primalInterp.rename skip1
            (FirstOrderContext.cons firstType (FirstOrderContext.cons raw1FO environment))).bind
          (FirstOrderInterpretation.ret retBindPure)))
  let r1Ctx := raw1Ty :: fullTy :: context
  let r2Ctx := raw2Ty :: first :: r1Ctx
  let headFull : TapeRead (fullTy :: context) fullTy := TapeRead.head fullTotal
  let mkRaw1 : TapeRead (fullTy :: context) raw1Ty := headFull.second.first
  let mkX1 : TapeRead r1Ctx first := (TapeRead.head raw1Total).first
  let mkRaw2 : TapeRead (first :: r1Ctx) raw2Ty :=
    ⟨.pair (.projectFirst (.var (.tail (.tail .head))))
        (.projectSecond (.projectSecond (.var (.tail (.tail .head))))),
      pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure fullTotal _))
        (projectSecond_pure_val (projectSecond_pure_val (Inference.ADEV.Code.var_pure fullTotal _)))⟩
  let ren1 : Renaming (raw1Ty :: context) r2Ctx :=
    fun v =>
      match v with
      | .head => .tail (.tail .head)
      | .tail v => .tail (.tail (.tail (.tail v)))
  let ren2 : Renaming (raw2Ty :: first :: context) r2Ctx :=
    fun v =>
      match v with
      | .head => .head
      | .tail .head => .tail .head
      | .tail (.tail v) => .tail (.tail (.tail (.tail v)))
  let w1Read : TapeRead r2Ctx (.real .all) := s1.weight.rename ren1
  let w2Read : TapeRead r2Ctx (.real .all) := s2.weight.rename ren2
  let prodWeight : TapeRead (fullTy :: context) (.real .all) :=
    ⟨Linear.Phrase.letIn mkRaw1.value
        (Linear.Phrase.letIn mkX1.value
          (Linear.Phrase.letIn mkRaw2.value
            (.binary (.mul (d := .all) (e := .all) (r := .all) rfl) w1Read.value w2Read.value))),
      letIn_pure_val mkRaw1.pure
        (letIn_pure_val mkX1.pure
          (letIn_pure_val mkRaw2.pure
            (Bool.and_eq_true_iff.mpr ⟨w1Read.pure, w2Read.pure⟩)))⟩
  let hProdWeightAt : ∀ (st : Env base (fullTy :: context)),
      prodWeight.at st =
        Carrier.Stock.Real.realLift
          (Dedekind.mul
            (s1.weight.at (st.1.2.1, st.2)).val
            (s2.weight.at ((st.1.1, st.1.2.2), (st.1.2.1.1, st.2))).val) := fun st => by
    have hMk1 : mkRaw1.at st = st.1.2.1 := by
      cases st with
      | mk s p =>
          dsimp only [mkRaw1, headFull]
          rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
    have hMkX : mkX1.at (st.1.2.1, st) = st.1.2.1.1 := by
      dsimp only [mkX1]
      rw [TapeRead.first_at, TapeRead.head_at]
    have hMk2 : mkRaw2.at (st.1.2.1.1, st.1.2.1, st) = ((st.1.1, st.1.2.2) : raw2Ty.denote base) := by
      simp only [mkRaw2, TapeRead.at, phrase_eval, Var.get]
    refine letIn_eval_of _ _ prodWeight.pure st (code := st.1.2.1) hMk1 ?_
    refine letIn_eval_of _ _ _ _ (code := st.1.2.1.1) hMkX ?_
    refine letIn_eval_of (bound := raw2Ty) _ _ _ _ (code := ((st.1.1, st.1.2.2) : raw2Ty.denote base)) hMk2 ?_
    have hRen1 : Renaming.eval base ren1 (((st.1.1, st.1.2.2) : raw2Ty.denote base), st.1.2.1.1, st.1.2.1, st) =
        (st.1.2.1, st.2) :=
      Prod.ext rfl (renaming_eval_tail4 (a := raw2Ty) (st.1.1, st.1.2.2) st.1.2.1.1 st.1.2.1 st.1 st.2)
    have hRen2 : Renaming.eval base ren2 (((st.1.1, st.1.2.2) : raw2Ty.denote base), st.1.2.1.1, st.1.2.1, st) =
        (((st.1.1, st.1.2.2) : raw2Ty.denote base), st.1.2.1.1, st.2) :=
      Prod.ext rfl (Prod.ext rfl
        (renaming_eval_tail4 (a := raw2Ty) (st.1.1, st.1.2.2) st.1.2.1.1 st.1.2.1 st.1 st.2))
    refine (binary_eval (.mul (d := .all) (e := .all) (r := .all) rfl) w1Read.value w2Read.value _ _).trans ?_
    have hW1 : w1Read.at ((st.1.1, st.1.2.2), st.1.2.1.1, st.1.2.1, st) =
        s1.weight.at (st.1.2.1, st.2) :=
      (TapeRead.rename_at s1.weight ren1 _).trans (congrArg s1.weight.at hRen1)
    have hW2 : w2Read.at ((st.1.1, st.1.2.2), st.1.2.1.1, st.1.2.1, st) =
        s2.weight.at ((st.1.1, st.1.2.2), (st.1.2.1.1, st.2)) :=
      (TapeRead.rename_at s2.weight ren2 _).trans (congrArg s2.weight.at hRen2)
    change BinaryOp.eval base (.mul rfl) (w1Read.at _) (w2Read.at _) = _
    rw [hW1, hW2]
    rfl
  let step1 : Lin r2Ctx (ctxTy context) (fun e => Env.toTy (Renaming.eval base ren1 e).2)
      (.product (.product first (.real .all)) (ctxTy context))
      (fun e =>
        (((Renaming.eval base ren1 e).1.1, s1.weight.at (Renaming.eval base ren1 e)),
         Env.toTy (Renaming.eval base ren1 e).2)) :=
    .pair (.rebind ren1 s1.residual) .id
  let step2Tr : Lin r2Ctx (.product first (ctxTy context))
      (fun (e : Env base r2Ctx) =>
        ((Renaming.eval base ren1 e).1.1, Env.toTy (Renaming.eval base ren1 e).2))
      (ctxTy (first :: context))
      (fun (e : Env base r2Ctx) => Env.toTy (Renaming.eval base ren2 e).2) :=
    .transport (.product firstFree ctxFree)
  let step2 : Lin r2Ctx (.product (.product first (.real .all)) (ctxTy context))
      (fun e =>
        (((Renaming.eval base ren1 e).1.1, s1.weight.at (Renaming.eval base ren1 e)),
         Env.toTy (Renaming.eval base ren1 e).2))
      (.product (.product ty (.real .all)) (.real .all))
      (fun e =>
        (((Renaming.eval base ren2 e).1.1, s2.weight.at (Renaming.eval base ren2 e)),
         s1.weight.at (Renaming.eval base ren1 e))) :=
    .pair
      (.compose (.rebind ren2 s2.residual)
        (.compose step2Tr
          (.pair
            (.compose
              (middle := .product first (.real .all))
              (middlePoint := fun (e : Env base r2Ctx) =>
                ((Renaming.eval base ren1 e).1.1, s1.weight.at (Renaming.eval base ren1 e)))
              .fst .fst)
            .snd)))
      (.compose .snd .fst)
  let step3 : Lin r2Ctx (.product (.product ty (.real .all)) (.real .all))
      (fun e =>
        (((Renaming.eval base ren2 e).1.1, s2.weight.at (Renaming.eval base ren2 e)),
         s1.weight.at (Renaming.eval base ren1 e)))
      (.product ty (.real .all))
      (fun e => (e.2.2.2.1.1, prodWeight.at e.2.2.2)) :=
    .pair
      (.compose (.transport resultFree) (.compose .fst .fst))
      (.add
        (.compose (.transport (.real .all))
          (.compose (.scale w2Read) .snd))
        (.compose (.transport (.real .all))
          (.compose (.scale w1Read) (.compose .snd .fst))))
  let innerLin : Lin r2Ctx (ctxTy context) (fun e => Env.toTy e.2.2.2.2)
      (.product ty (.real .all)) (fun e => (e.2.2.2.1.1, prodWeight.at e.2.2.2)) :=
    .compose step3 (.compose step2 (.compose step1 (.transport ctxFree)))
  let fullResidual : Lin (fullTy :: context) (ctxTy context) (fun st => Env.toTy st.2)
      (.product ty (.real .all)) (fun st => (st.1.1, prodWeight.at st)) :=
    .withLocal (source := ctxTy context) (target := .product ty (.real .all))
      (sourcePoint := fun (e : Env base r1Ctx) => Env.toTy e.2.2)
      (targetPoint := fun (e : Env base r1Ctx) => (e.2.1.1, prodWeight.at e.2))
      mkRaw1
      (.withLocal (source := ctxTy context) (target := .product ty (.real .all))
        (sourcePoint := fun (e : Env base (first :: r1Ctx)) => Env.toTy e.2.2.2)
        (targetPoint := fun (e : Env base (first :: r1Ctx)) => (e.2.2.1.1, prodWeight.at e.2.2))
        mkX1
        (.withLocal (source := ctxTy context) (target := .product ty (.real .all))
          (sourcePoint := fun (e : Env base r2Ctx) => Env.toTy e.2.2.2.2)
          (targetPoint := fun (e : Env base r2Ctx) => (e.2.2.2.1.1, prodWeight.at e.2.2.2))
          mkRaw2 innerLin))
  let fullReads : fullResidual.Reads := by
    dsimp only [fullResidual, innerLin, step1, step2, step2Tr, step3, Lin.Reads, Lin.Every]
    exact ⟨freeEnds ctxFree (.product resultFree (.real .all)),
      freeEnds ctxFree (.product resultFree (.real .all)),
      freeEnds ctxFree (.product resultFree (.real .all)),
      freeEnds ctxFree (.product resultFree (.real .all)),
      ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.product resultFree (.real .all)),
        ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) resultFree,
          freeEnds resultFree resultFree,
          freeEnds (.product (.product resultFree (.real .all)) (.real .all)) resultFree,
          freeEnds (.product resultFree (.real .all)) resultFree,
          freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.product resultFree (.real .all))⟩,
        ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
          ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all)⟩,
          ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.product resultFree (.real .all)) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.product resultFree (.real .all))⟩⟩⟩,
      freeEnds ctxFree (.product (.product resultFree (.real .all)) (.real .all)),
      ⟨freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.product (.product resultFree (.real .all)) (.real .all)),
        ⟨freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.product resultFree (.real .all)),
          ⟨freeEnds (.product firstFree ctxFree) (.product resultFree (.real .all)), s2.reads⟩,
          freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.product firstFree ctxFree),
          freeEnds (.product firstFree ctxFree) (.product firstFree ctxFree),
          freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.product firstFree ctxFree),
          ⟨freeEnds (.product (.product firstFree (.real .all)) ctxFree) firstFree,
            freeEnds (.product firstFree (.real .all)) firstFree,
            freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.product firstFree (.real .all))⟩,
          freeEnds (.product (.product firstFree (.real .all)) ctxFree) ctxFree⟩,
        freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.real .all),
        freeEnds (.product firstFree (.real .all)) (.real .all),
        freeEnds (.product (.product firstFree (.real .all)) ctxFree) (.product firstFree (.real .all))⟩,
      freeEnds ctxFree (.product (.product firstFree (.real .all)) ctxFree),
      ⟨freeEnds ctxFree (.product (.product firstFree (.real .all)) ctxFree),
        ⟨freeEnds ctxFree (.product firstFree (.real .all)), s1.reads⟩,
        freeEnds ctxFree ctxFree⟩,
      freeEnds ctxFree ctxFree⟩
  have hResDenote : ∀ (point : Env base context) (raw1 : raw1Ty.denote base)
      (raw2 : raw2Ty.denote base) (direction : EnvFiber context point),
      let sample : fullTy.denote base := (raw2.1, (raw1, raw2.2))
      let d1 := s1.residual.denote (raw1, point) direction
      let d2 := s2.residual.denote (raw2, raw1.1, point) (d1.1, direction)
      fullResidual.denote (sample, point) direction =
        (d2.1,
         Carrier.Stock.Real.realLift
           (Staging.productTangent (s1.weight.at (raw1, point)).val d1.2.val
             (s2.weight.at (raw2, raw1.1, point)).val d2.2.val)) := by
    intro point raw1 raw2 direction
    let sample : fullTy.denote base := (raw2.1, (raw1, raw2.2))
    let st : Env base (fullTy :: context) := (sample, point)
    let e : Env base r2Ctx := (raw2, raw1.1, raw1, st)
    have hRen1 : Renaming.eval base ren1 e = (raw1, point) :=
      Prod.ext rfl (renaming_eval_tail4 raw2 raw1.1 raw1 sample point)
    have hRen2 : Renaming.eval base ren2 e = (raw2, raw1.1, point) :=
      Prod.ext rfl (Prod.ext rfl (renaming_eval_tail4 raw2 raw1.1 raw1 sample point))
    have hW1 : w1Read.at e = s1.weight.at (raw1, point) :=
      (TapeRead.rename_at s1.weight ren1 e).trans (congrArg s1.weight.at hRen1)
    have hW2 : w2Read.at e = s2.weight.at (raw2, raw1.1, point) :=
      (TapeRead.rename_at s2.weight ren2 e).trans (congrArg s2.weight.at hRen2)
    have hS1 : s1.residual.denote (Renaming.eval base ren1 e)
        (Fiber.transport ctxFree (Env.toTy (Renaming.eval base ren1 e).2) direction) =
        Fiber.transport (.product firstFree (.real .all)) _
          (s1.residual.denote (raw1, point) direction) := by
      generalize hR1 : Renaming.eval base ren1 e = r1 at hRen1 ⊢
      subst hRen1
      rw [Fiber.transport_self, Fiber.transport_self]
    have hS2 : ∀ (d1 : Fiber first raw1.1),
        s2.residual.denote (Renaming.eval base ren2 e)
          (Fiber.transport (ty := ctxTy (first :: context)) (.product firstFree ctxFree)
            (Env.toTy (Renaming.eval base ren2 e).2)
            ((Fiber.transport firstFree (Renaming.eval base ren1 e).1.1 d1,
              Fiber.transport ctxFree (Env.toTy (Renaming.eval base ren1 e).2) direction) :
              Fiber (.product first (ctxTy context))
                ((Renaming.eval base ren1 e).1.1, Env.toTy (Renaming.eval base ren1 e).2))) =
        Fiber.transport (.product resultFree (.real .all)) _
          (s2.residual.denote (raw2, raw1.1, point) (d1, direction)) := by
      intro d1
      generalize hR1 : Renaming.eval base ren1 e = r1 at hRen1 ⊢
      generalize hR2 : Renaming.eval base ren2 e = r2 at hRen2 ⊢
      subst hRen1; subst hRen2
      rw [Fiber.transport_self, Fiber.transport_self, Fiber.transport_self]
      change s2.residual.denote (raw2, raw1.1, point)
        (Fiber.transport (ty := ctxTy (first :: context)) (.product firstFree ctxFree)
          (raw1.1, Env.toTy point)
          ((d1, direction) : Fiber (ctxTy (first :: context)) (raw1.1, Env.toTy point))) = _
      exact congrArg (s2.residual.denote (raw2, raw1.1, point))
        (Fiber.transport_self (ty := ctxTy (first :: context)) (.product firstFree ctxFree)
          ((d1, direction) : Fiber (ctxTy (first :: context)) (raw1.1, Env.toTy point)))
    have hMk1 : mkRaw1.at st = raw1 := by
      dsimp only [mkRaw1, headFull, st]
      rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
    have hMkX : mkX1.at (raw1, st) = raw1.1 := by
      dsimp only [mkX1]
      rw [TapeRead.first_at, TapeRead.head_at]
    have hMk2 : mkRaw2.at (raw1.1, raw1, st) = raw2 := by
      simp only [mkRaw2, TapeRead.at, phrase_eval, Var.get, st, sample]
      exact Prod.ext rfl rfl
    change innerLin.denote (mkRaw2.at (mkX1.at (mkRaw1.at st, st), mkRaw1.at st, st),
        mkX1.at (mkRaw1.at st, st), mkRaw1.at st, st) direction = _
    rw [hMk1, hMkX, hMk2]
    change innerLin.denote e direction = _
    dsimp only [innerLin, step3, step2, step2Tr, step1, Lin.denote]
    have hS1Fst : (s1.residual.denote (Renaming.eval base ren1 e)
        (Fiber.transport ctxFree (Env.toTy (Renaming.eval base ren1 e).2) direction)).1 =
        Fiber.transport firstFree (Renaming.eval base ren1 e).1.1
          (s1.residual.denote (raw1, point) direction).1 :=
      congrArg Prod.fst hS1
    have hS1Snd : (s1.residual.denote (Renaming.eval base ren1 e)
        (Fiber.transport ctxFree (Env.toTy (Renaming.eval base ren1 e).2) direction)).2 =
        (s1.residual.denote (raw1, point) direction).2 := by
      have h := congrArg Prod.snd hS1
      dsimp only [Fiber.transport] at h
      exact h
    rw [hS1Fst, hS1Snd]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · have h2 := hS2 (s1.residual.denote (raw1, point) direction).1
      have hFst := congrArg Prod.fst h2
      rw [hFst]
      generalize hR2 : Renaming.eval base ren2 e = r2 at hRen2 ⊢
      subst hRen2
      rw [Fiber.transport_self, Fiber.transport_self]
    · have h2 := hS2 (s1.residual.denote (raw1, point) direction).1
      have hSnd := congrArg Prod.snd h2
      rw [hSnd, hW1, hW2]
      dsimp only [Fiber.add, Fiber.scale, Fiber.transport, Lane.add, Lane.scale,
        Staging.productTangent, Carrier.Stock.Real.realLift]
      rw [Dedekind.mul_comm (s2.weight.at (raw2, raw1.1, point)).val]
  { tape := tapeTy
    tapeType := tapeFO
    primal := bindPrimal
    primalInterp := bindPrimalInterp
    weight := prodWeight
    residual := fullResidual
    reads := fullReads
    reconstructs := fun point direction => by
      let run := Inference.ADEV.Code.Generated.pointRun
        (environment := environment) (firstType := firstType) continuation
      dsimp only [Inference.ADEV.Code.Generated.bind]
      erw [FirstOrderInterpretation.kernel_bind_apply
          (Inference.ADEV.Code.entry_firstOrder firstType) _
          ((FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
            (Inference.ADEV.Code.Generated.entryDual_pure
              (Dual.Core.dual_firstOrder firstType).total)).bind run),
        s1.reconstructs point direction, Measure.bind_map]
      let k2 : FirstOrderInterpretation
          (FirstOrderContext.cons firstType (FirstOrderContext.cons raw1FO environment))
          (.product result tapeFO)
          (.bind (s2.primal.rename skip1) (.ret retBind)) :=
        (s2.primalInterp.rename skip1
            (FirstOrderContext.cons firstType (FirstOrderContext.cons raw1FO environment))).bind
          (FirstOrderInterpretation.ret (o := .product result tapeFO) retBindPure)
      let k1 : FirstOrderInterpretation (FirstOrderContext.cons raw1FO environment)
          (.product result tapeFO)
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (s2.primal.rename skip1) (.ret retBind))) :=
        (FirstOrderInterpretation.ret (e := FirstOrderContext.cons raw1FO environment)
            (o := firstType)
            (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total (.head : Var _ raw1Ty)))).bind k2
      have hPrimalBind :
          (bindPrimalInterp.kernel point).map
            (fun sample =>
              zip resultTracked.weighted (sample.1, prodWeight.at (sample, point))
                (fullResidual.denote (sample, point) direction))
            (codeSplit_zip_measurable environment result tapeFO resultFree resultTracked
              prodWeight fullResidual fullReads point direction) =
          (s1.primalInterp.kernel point).bind
            (Kernel.map
              (k1.kernel.precomp
                (fun raw1 => (raw1, point))
                (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ point)))
              (fun sample =>
                zip resultTracked.weighted (sample.1, prodWeight.at (sample, point))
                  (fullResidual.denote (sample, point) direction))
              (codeSplit_zip_measurable environment result tapeFO resultFree resultTracked
                prodWeight fullResidual fullReads point direction)) := by
        erw [FirstOrderInterpretation.kernel_bind_apply raw1FO bindPrimalInterp k1 point]
        exact Measure.map_bind _ _ _ _
      rw [hPrimalBind]
      refine congrArg (Measure.bind (s1.primalInterp.kernel point)) ?_
      apply Kernel.ext
      intro raw1
      rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.precomp_apply]
      erw [FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder firstType)
          (Inference.ADEV.Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)
          _ run,
        Inference.ADEV.Rules.bind_return_apply (Inference.ADEV.Code.entry_firstOrder result) _
          (Inference.ADEV.Code.Generated.productEntry_pure
            (Dual.Core.dual_firstOrder firstType).total
            (Dual.Core.dual_firstOrder result).total) run,
        FirstOrderInterpretation.kernel_rename_apply _ continuation.interpretation,
        Inference.ADEV.Rules.skipPair_eval]
      have hLhsRec :
          continuation.interpretation.kernel
            (Phrase.eval base (Phrase.var Var.head).projectFirst
                (Inference.ADEV.Code.Generated.entryDual_pure
                  (Dual.Core.dual_firstOrder firstType).total)
                (zip firstTracked.weighted (raw1.1, s1.weight.at (raw1, point))
                  (s1.residual.denote (raw1, point) direction),
                  zipEnv tracked point direction),
              zipEnv tracked point direction) =
          (s2.primalInterp.kernel (raw1.1, point)).map
            (fun raw2 =>
              zip resultTracked.weighted (raw2.1, s2.weight.at (raw2, raw1.1, point))
                (s2.residual.denote (raw2, raw1.1, point)
                  ((s1.residual.denote (raw1, point) direction).1, direction)))
            (codeSplit_zip_measurable (FirstOrderContext.cons firstType environment) result
              s2.tapeType resultFree resultTracked s2.weight s2.residual s2.reads
              (raw1.1, point) ((s1.residual.denote (raw1, point) direction).1, direction)) := by
        simp only [phrase_eval, Var.get]
        exact s2.reconstructs (raw1.1, point) ((s1.residual.denote (raw1, point) direction).1, direction)
      have hRhsRec :
          (k1.kernel (raw1, point)) =
          (s2.primalInterp.kernel (raw1.1, point)).map
            (fun raw2 => (raw2.1, (raw1, raw2.2)))
            (Space.pair_measurable (Space.first_measurable _ _)
              (Space.pair_measurable (MeasurableMap.constant _ _ raw1)
                (Space.second_measurable _ _))) := by
        erw [FirstOrderInterpretation.kernel_ret_bind firstType
            (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total _)) k1 k2,
          Inference.ADEV.Rules.bind_return_apply raw2FO _ retBindPure k2,
          FirstOrderInterpretation.kernel_rename_apply _ s2.primalInterp]
        have hSkip : Renaming.eval base skip1
            ((Phrase.projectFirst (.var .head)).eval base
              (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total _)) (raw1, point),
              raw1, point) = (raw1.1, point) := by
          rw [Renaming.eval_lift, Renaming.eval_weaken]
          simp only [phrase_eval, Var.get]
        rw [hSkip]
        refine Measure.map_congr_function _ _ _ (funext fun raw2 => ?_)
        simp only [retBind, phrase_eval, Var.get]
      rw [Kernel.precomp_apply, hLhsRec, hRhsRec]
      refine (Measure.map_comp _ _ _ _ _).trans ?_
      refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
      refine Measure.map_congr_function _ _ _ (funext fun raw2 => ?_)
      rw [hProdWeightAt ((raw2.1, (raw1, raw2.2)), point), hResDenote point raw1 raw2 direction]
      simp only [Dual.Core.binary, Dual.Core.Body.mul, phrase_eval, Var.get, BinaryOp.eval,
        Dual.Core.widenValue_eval_val, zip, ty_walk, zipAlgebra, zipLane]
      refine Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
      dsimp only [Staging.productTangent, Carrier.Stock.Real.realLift]
      rfl }

theorem bind_isPointMass {context : Ctx} {first ty : Ty}
    {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {firstTracked : Tracked first} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {firstFree : SumFree first} {resultFree : SumFree ty}
    {source : Inference.ADEV.Code.Generated environment firstType .point}
    {continuation : Inference.ADEV.Code.Generated (FirstOrderContext.cons firstType environment) result .point}
    (s1 : CodeSplit tracked firstTracked ctxFree firstFree source)
    (s2 : CodeSplit (context := first :: context) (⟨firstTracked, tracked⟩ : TrackedCtx (first :: context))
      resultTracked (.product firstFree ctxFree) resultFree continuation)
    (pm1 : s1.IsPointMass) (pm2 : s2.IsPointMass) :
    (CodeSplit.bind s1 s2).IsPointMass := fun point => by
  obtain ⟨raw1, h1⟩ := pm1 point
  obtain ⟨raw2, h2⟩ := pm2 (raw1.1, point)
  let raw1FO : FirstOrder (Ty.product first s1.tape) := .product firstType s1.tapeType
  let raw1Total : (Ty.product first s1.tape).total = true := raw1FO.total
  let raw2Total : (Ty.product ty s2.tape).total = true := (FirstOrder.product result s2.tapeType).total
  let retBindPure : Pure (context := Ty.product ty s2.tape :: first :: Ty.product first s1.tape :: context)
      (.pair (.projectFirst (.var .head))
        (.pair (.var (.tail (.tail .head))) (.projectSecond (.var .head)))) :=
    pair_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw2Total _))
      (pair_pure_val (Inference.ADEV.Code.var_pure raw1Total _)
        (projectSecond_pure_val (Inference.ADEV.Code.var_pure raw2Total _)))
  let k2 := (s2.primalInterp.rename (Renaming.lift (Renaming.weaken (Ty.product first s1.tape)))
      (FirstOrderContext.cons firstType (FirstOrderContext.cons raw1FO environment))).bind
    (FirstOrderInterpretation.ret (o := FirstOrder.product result (FirstOrder.product raw1FO s2.tapeType)) retBindPure)
  let k1 : FirstOrderInterpretation (FirstOrderContext.cons raw1FO environment)
      (FirstOrder.product result (FirstOrder.product raw1FO s2.tapeType))
      (.bind (.ret (.projectFirst (.var .head)))
        (.bind (s2.primal.rename (Renaming.lift (Renaming.weaken (Ty.product first s1.tape))))
          (.ret (.pair (.projectFirst (.var .head))
            (.pair (.var (.tail (.tail .head))) (.projectSecond (.var .head))))))) :=
    (FirstOrderInterpretation.ret (e := FirstOrderContext.cons raw1FO environment) (o := firstType)
      (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total (.head : Var _ (Ty.product first s1.tape))))).bind k2
  dsimp only [CodeSplit.bind]
  refine ⟨((raw2.1, (raw1, raw2.2)) : (Ty.product ty (Ty.product (Ty.product first s1.tape) s2.tape)).denote base), ?_⟩
  erw [FirstOrderInterpretation.kernel_bind_apply raw1FO (s1.primalInterp.bind k1) k1 point,
    h1, Measure.dirac_bind, Kernel.precomp_apply]
  erw [FirstOrderInterpretation.kernel_ret_bind firstType
      (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total _)) k1 k2,
    Inference.ADEV.Rules.bind_return_apply (.product result s2.tapeType) _ retBindPure k2,
    FirstOrderInterpretation.kernel_rename_apply _ s2.primalInterp]
  have hSkip : Renaming.eval base (Renaming.lift (Renaming.weaken (Ty.product first s1.tape)))
      ((Phrase.projectFirst (.var .head)).eval base
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure raw1Total _)) (raw1, point), raw1, point) =
      (raw1.1, point) := by
    rw [Renaming.eval_lift, Renaming.eval_weaken]
    simp only [phrase_eval, Var.get]
  rw [hSkip, h2, Measure.map_dirac]
  refine congrArg (Measure.dirac _) ?_
  simp only [phrase_eval, Var.get]

theorem bind_isUnweighted {context : Ctx} {first ty : Ty}
    {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {firstTracked : Tracked first} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {firstFree : SumFree first} {resultFree : SumFree ty}
    {source : Inference.ADEV.Code.Generated environment firstType .point}
    {continuation : Inference.ADEV.Code.Generated (FirstOrderContext.cons firstType environment) result .point}
    (s1 : CodeSplit tracked firstTracked ctxFree firstFree source)
    (s2 : CodeSplit (context := first :: context) (⟨firstTracked, tracked⟩ : TrackedCtx (first :: context))
      resultTracked (.product firstFree ctxFree) resultFree continuation)
    (u1 : s1.IsUnweighted) (u2 : s2.IsUnweighted) :
    (CodeSplit.bind s1 s2).IsUnweighted where
  weight_one sample point := by
    let raw2Ty := Ty.product ty s2.tape
    let fullTy := Ty.product ty (Ty.product (Ty.product first s1.tape) s2.tape)
    let sample' : fullTy.denote base := sample
    let st : Env base (fullTy :: context) := (sample', point)
    have hMk1 : (TapeRead.head (context := context)
        (FirstOrder.product result (FirstOrder.product (FirstOrder.product firstType s1.tapeType) s2.tapeType)).total).second.first.at st =
        sample'.2.1 := by
      dsimp only [st]
      rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
    have hMkX : (TapeRead.head (context := fullTy :: context)
        (FirstOrder.product firstType s1.tapeType).total).first.at (sample'.2.1, st) =
        sample'.2.1.1 := by
      rw [TapeRead.first_at, TapeRead.head_at]
    have hMk2 : (Val.pair (.projectFirst (.var (.tail (.tail .head))))
        (.projectSecond (.projectSecond (.var (.tail (.tail .head))))) :
        Val (first :: Ty.product first s1.tape :: fullTy :: context) raw2Ty).eval base
        (pair_pure_val
          (projectFirst_pure_val (Inference.ADEV.Code.var_pure
            (FirstOrder.product result (FirstOrder.product (FirstOrder.product firstType s1.tapeType) s2.tapeType)).total _))
          (projectSecond_pure_val (projectSecond_pure_val (Inference.ADEV.Code.var_pure
            (FirstOrder.product result (FirstOrder.product (FirstOrder.product firstType s1.tapeType) s2.tapeType)).total _))))
        (sample'.2.1.1, sample'.2.1, st) =
        ((sample'.1, sample'.2.2) : raw2Ty.denote base) := by
      simp only [st, phrase_eval, Var.get]
    dsimp only [CodeSplit.bind]
    refine (congrArg Subtype.val (letIn_eval_of _ _ _ st (code := sample'.2.1) hMk1
      (letIn_eval_of _ _ _ _ (code := sample'.2.1.1) hMkX
        (letIn_eval_of (bound := raw2Ty) _ _ _ _ (code := ((sample'.1, sample'.2.2) : raw2Ty.denote base)) hMk2
          (binary_eval (.mul (d := .all) (e := .all) (r := .all) rfl) _ _ _ _))))).trans ?_
    change Dedekind.mul ((s1.weight.rename _).at _).val ((s2.weight.rename _).at _).val = base.rat 1
    rw [TapeRead.rename_at, TapeRead.rename_at]
    have h1 : ∀ e, (s1.weight.at e).val = base.rat 1 := fun e => u1.weight_one e.1 e.2
    have h2 : ∀ e, (s2.weight.at e).val = base.rat 1 := fun e => u2.weight_one e.1 e.2
    rw [h1, h2]
    have hOne : base.rat 1 = Dedekind.one := Dedekind.ofRat_one
    rw [hOne, Dedekind.mul_one]
  tangent_zero sample point dir := by
    have hZ1 : ∀ r d, (s1.residual.denote r d).2.val = Dedekind.zero :=
      fun r d => u1.tangent_zero r.1 r.2 d
    have hZ2 : ∀ r d, (s2.residual.denote r d).2.val = Dedekind.zero :=
      fun r d => u2.tangent_zero r.1 r.2 d
    dsimp only [CodeSplit.bind, Lin.denote, Fiber.add, Fiber.scale, Fiber.transport,
      Lane.add, Lane.scale, Carrier.Stock.Real.realLift]
    refine (Interface.congrBoth Dedekind.add
      (congrArg (Dedekind.mul _) (hZ1 _ _))
      (congrArg (Dedekind.mul _) (hZ2 _ _))).trans ?_
    rw [Dedekind.mul_zero, Dedekind.mul_zero, Dedekind.add_zero]

/-! ### Reparameterized draws (`gaussian`, `diagonalNormal`), score (`categorical`), and `normalize` -/

/-- Unzip a reparameterized Gaussian draw `Distributions.Normal.generated`. -/
@[trust_claim] noncomputable def gaussian {context : Ctx}
    (environment : FirstOrderContext context)
    (substitution : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context)
    (measurable : MeasurableSubstitution
      RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment environment substitution)
    (dualEvidence : ValueEvidence (Dual.Core.dual_firstOrderContext environment)
      (Dual.Core.dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder)
      (Dual.Core.dualValue (substitution .head)))
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked RePPL.Distributions.Normal.Polar.Proposal.parameterType)
      (substitution .head) (measurable.pure .head)) :
    CodeSplit tracked (trivial : Tracked (.real .all)) ctxFree (.real .all)
      (Inference.ADEV.Distributions.Normal.generated environment substitution dualEvidence) :=
  let paramTy := RePPL.Distributions.Normal.Polar.Proposal.parameterType
  let argTape := Ty.product paramTy argSplit.saved
  let fullTy := Ty.product (.real .all) argTape
  let argTapeFO : FirstOrder argTape := argSplit.tapeType
  let argTapeTotal : argTape.total = true := argSplit.tape_total
  let fullTotal : fullTy.total = true := Bool.and_eq_true_iff.mpr ⟨rfl, argTapeTotal⟩
  let drawSubst : Substitution [paramTy] (argTape :: context) :=
    fun v =>
      match v with
      | .head => Phrase.projectFirst (.var .head)
      | .tail v => nomatch v
  let drawSubstPure : ∀ {t} (v : Var [paramTy] t), Pure (drawSubst v) := fun v =>
    match v with
    | .head => projectFirst_pure_val (Inference.ADEV.Code.var_pure argTapeTotal _)
    | .tail v => nomatch v
  let drawCode : Code (argTape :: context) .prob (.real .all) :=
    RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst drawSubst
  let drawInterp : FirstOrderInterpretation (FirstOrderContext.cons argTapeFO environment)
      (.real .all) drawCode :=
    RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
      (FirstOrderContext.cons argTapeFO environment) drawSubst
      (fun v => Meaning.Safe.of_pure (drawSubstPure v) _)
  let gPrimal : Code context .prob fullTy :=
    .bind (.ret argSplit.primalAndTape)
      (.bind drawCode (.ret (.pair (.var .head) (.var (.tail .head)))))
  let gPrimalInterp : FirstOrderInterpretation environment (.product (.real .all) argTapeFO) gPrimal :=
    (FirstOrderInterpretation.ret (o := argTapeFO) argSplit.primalAndTape_pure).bind
      (drawInterp.bind
        (FirstOrderInterpretation.ret
          (pair_pure_val rfl (Inference.ADEV.Code.var_pure argTapeTotal _))))
  let headFull : TapeRead (fullTy :: context) fullTy := TapeRead.head fullTotal
  let drawRead : TapeRead (fullTy :: context) (.real .all) := headFull.first
  let argRead : TapeRead (fullTy :: context) argTape := headFull.second
  let meanRead : TapeRead (fullTy :: context) (.real .all) := argRead.first.first
  let varRead : TapeRead (fullTy :: context) (.real .positive) := argRead.first.second
  let varSlope : TapeRead (fullTy :: context) (.real .all) :=
    ⟨Phrase.binary (.div (d := .all) (e := .positive) (r := .all) rfl)
        (Phrase.binary .sub drawRead.value meanRead.value)
        (Phrase.binary (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
          (Phrase.rat .positive ⟨2, by decide⟩) varRead.value),
      by
        simp only [Syntax.Core.Pure, Phrase.admitted, drawRead.pure, meanRead.pure, varRead.pure,
          Bool.and_true]⟩
  let gRes : Lin (fullTy :: context) (ctxTy context) (fun r => Env.toTy r.2)
      (.product (.real .all) (.real .all))
      (fun r => (r.1.1, (⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩ : TapeRead (fullTy :: context) (.real .all)).at r)) :=
    .pair
      (.compose
        (.unpair
          (.transport (.real .all))
          (.compose
            (.transport (.real .all))
            (.compose (.scale varSlope)
              (.leaf (.real (domain := .positive)) (.real (domain := .all))
                (sourcePoint := fun (r : Env base (fullTy :: context)) =>
                  ((substitution .head).eval base (measurable.pure .head) r.2).2)
                (targetPoint := fun (r : Env base (fullTy :: context)) =>
                  Carrier.Stock.Real.realLift (((substitution .head).eval base (measurable.pure .head) r.2).2).val)))))
        (argSplit.residual
          (fun (r : Env base (fullTy :: context)) => r.2)
          (TapeSubst.root fullTy context)
          argRead))
      .zero
  let gReads : gRes.Reads := by
    dsimp only [gRes, Lin.Reads, Lin.Every]
    exact ⟨freeEnds ctxFree (.product (.real .all) (.real .all)),
      ⟨freeEnds ctxFree (.real .all),
        ⟨freeEnds (.product (.real .all) (.real .positive)) (.real .all),
          freeEnds (.real .all) (.real .all),
          freeEnds (.real .positive) (.real .all),
          freeEnds (.real .all) (.real .all),
          freeEnds (.real .positive) (.real .all),
          freeEnds (.real .all) (.real .all),
          freeEnds (.real .positive) (.real .all)⟩,
        argSplit.reads _ _ _⟩,
      freeEnds ctxFree (.real .all)⟩
  { tape := argTape
    tapeType := argTapeFO
    primal := gPrimal
    primalInterp := gPrimalInterp
    weight := ⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩
    residual := gRes
    reads := gReads
    reconstructs := fun point direction => by
      have hStage := (Inference.ADEV.Distributions.Normal.Split.gaussianStaging
        environment substitution measurable dualEvidence argSplit.toValueStaging).reconstructs
        point direction
      refine hStage.trans ?_
      have hPrimalLaw :
          gPrimalInterp.kernel point =
          (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.kernel
            ((substitution .head).eval base (measurable.pure .head) point, ())).map
            (fun draw => (draw, argSplit.primalAndTape.eval base argSplit.primalAndTape_pure point))
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)) := by
        erw [FirstOrderInterpretation.kernel_ret_bind argTapeFO argSplit.primalAndTape_pure _
            (drawInterp.bind (FirstOrderInterpretation.ret
              (pair_pure_val rfl (Inference.ADEV.Code.var_pure argTapeTotal _)))),
          Inference.ADEV.Rules.bind_return_apply (.real .all) _
            (pair_pure_val rfl (Inference.ADEV.Code.var_pure argTapeTotal _)) _,
          FirstOrderInterpretation.kernel_subst_apply drawInterp
            RePPL.Distributions.Normal.Polar.Reading.gaussianReading drawSubstPure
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
      dsimp only [Inference.ADEV.Distributions.Normal.Split.gaussianStaging,
        Staging.reparameterized, Inference.ADEV.Distributions.Normal.Split.primalLaw]
      rw [Kernel.precomp_apply]
      change ((RePPL.Distributions.Normal.Polar.Reading.gaussianReading.kernel.precomp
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
        exact Prod.ext (congrArg (fun p => p.1.2) hEq) (congrArg (fun p => p.2.2) hEq)
      have hDraw : drawRead.at st = draw := by
        dsimp only [drawRead, headFull, st]
        rw [TapeRead.first_at, TapeRead.head_at]
      have hMean : meanRead.at st = ((substitution .head).eval base (measurable.pure .head) point).1 := by
        rw [TapeRead.first_at, TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
        exact congrArg Prod.fst (argSplit.primal_eq point)
      have hVar : varRead.at st = ((substitution .head).eval base (measurable.pure .head) point).2 := by
        rw [TapeRead.second_at, TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
        exact congrArg Prod.snd (argSplit.primal_eq point)
      have hSlope : (varSlope.at st).val =
          Dedekind.div (Dedekind.sub draw.val ((substitution .head).eval base (measurable.pure .head) point).1.val)
            (Dedekind.mul (selection.ofRat 2) ((substitution .head).eval base (measurable.pure .head) point).2.val) := by
        simp only [varSlope, TapeRead.at, phrase_eval, BinaryOp.eval, LiteralForm.denote]
        change Dedekind.div (Dedekind.sub (drawRead.at st).val (meanRead.at st).val)
            (Dedekind.mul (base.rat 2) (varRead.at st).val) = _
        rw [hDraw, hMean, hVar]
        rfl
      have h2vPos : Dedekind.lt Dedekind.zero
          (Dedekind.mul (selection.ofRat 2) ((substitution .head).eval base (measurable.pure .head) point).2.val) :=
        base.mul_mem (d := .positive) (e := .positive) (r := .positive) rfl
          (base.rat_mem (d := .positive) (by decide : (2 : Rat) > 0))
          ((substitution .head).eval base (measurable.pure .head) point).2.property
      have h2vNe : Dedekind.mul (selection.ofRat 2)
          ((substitution .head).eval base (measurable.pure .head) point).2.val ≠ Dedekind.zero :=
        fun h => Dedekind.lt_irrefl _ (h ▸ h2vPos)
      simp only [Inference.ADEV.Distributions.Normal.Split.drawPrimal,
        Inference.ADEV.Distributions.Normal.Split.drawSlope, ValueSplit.toValueStaging,
        TapeRead.at, phrase_eval, LiteralForm.denote,
        zip, ty_walk, zipAlgebra, zipLane]
      refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
      · change Dedekind.add
            (argSplit.rootResidual.denote (argVal, point) direction).1.val
            (Dedekind.div
              (Dedekind.mul (Dedekind.sub draw.val ((substitution .head).eval base (measurable.pure .head) point).1.val)
                (argSplit.rootResidual.denote (argVal, point) direction).2.val)
              (Dedekind.mul (selection.ofRat 2) ((substitution .head).eval base (measurable.pure .head) point).2.val)) =
          (gRes.denote st direction).1.val
        dsimp only [gRes, Lin.denote, Fiber.add, Fiber.scale, Fiber.transport, Fiber.ofReal,
          Fiber.toReal, Lane.add, Lane.scale, Lane.ofReal, Lane.toReal, Carrier.Stock.Real.realLift]
        rw [hArgEq, hSlope]
        exact congrArg (Dedekind.add _) (by
          have hDiv : ∀ (a b c : base.real), c ≠ Dedekind.zero →
              Dedekind.div (Dedekind.mul a b) c = Dedekind.mul (Dedekind.div a c) b := by
            intro a b c hc; real_grind
          exact hDiv _ _ _ h2vNe)
      · dsimp only [gRes, Lin.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]
        exact Dedekind.ofRat_zero }

theorem gaussian_isUnweighted {context : Ctx}
    (environment : FirstOrderContext context)
    (substitution : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context)
    (measurable : MeasurableSubstitution
      RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment environment substitution)
    (dualEvidence : ValueEvidence (Dual.Core.dual_firstOrderContext environment)
      (Dual.Core.dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder)
      (Dual.Core.dualValue (substitution .head)))
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked RePPL.Distributions.Normal.Polar.Proposal.parameterType)
      (substitution .head) (measurable.pure .head)) :
    (CodeSplit.gaussian environment substitution measurable dualEvidence (ctxFree := ctxFree) argSplit).IsUnweighted where
  weight_one _ _ := by
    simp only [CodeSplit.gaussian, TapeRead.at, phrase_eval]
    rfl
  tangent_zero _ _ _ := by
    dsimp only [CodeSplit.gaussian, Lin.denote, Fiber.zero, Lane.zero, Carrier.Stock.Real.realLift]

/-- Unzip a score-function categorical draw `Code.Generated.categoricalScore`. -/
@[trust_claim] noncomputable def categorical {context : Ctx} {count : Nat} [NeZero count]
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    {weights : Val context (.tensor [count] (.real .nonneg))} {weightsPure : Pure weights}
    (weightsSplit : ValueSplit tracked (trivial : Tracked (.tensor [count] (.real .nonneg)))
      weights weightsPure) :
    CodeSplit tracked (trivial : Tracked (.index [count])) ctxFree (.index [count])
      (Inference.ADEV.Code.Generated.categoricalScore (environment := environment)
        weights weightsPure) :=
  let wTenTy := Ty.tensor [count] (.real .nonneg)
  let wTape := Ty.product wTenTy weightsSplit.saved
  let tapeTy := Ty.product (.real .nonneg) wTape
  let fullTy := Ty.product (.index [count]) tapeTy
  let tapeFO : FirstOrder tapeTy := .product (.real .nonneg) weightsSplit.tapeType
  let wTapeTotal : wTape.total = true := weightsSplit.tape_total
  let tapeTotal : tapeTy.total = true := Bool.and_eq_true_iff.mpr ⟨rfl, wTapeTotal⟩
  let fullTotal : fullTy.total = true := Bool.and_eq_true_iff.mpr ⟨rfl, tapeTotal⟩
  let drawVal : Val (tapeTy :: context) wTenTy :=
    .projectFirst (.projectSecond (.var .head))
  let drawValPure : Pure drawVal :=
    projectFirst_pure_val (projectSecond_pure_val (Inference.ADEV.Code.var_pure tapeTotal _))
  let catCallInterp : FirstOrderInterpretation (FirstOrderContext.cons tapeFO environment)
      (.index [count]) (RePPL.Distributions.Categorical.Code.code count drawVal) :=
    RePPL.Distributions.Categorical.Call.callInterpretation count
      ⟨drawValPure, Evidence.valueMeasurable _ _ drawVal drawValPure⟩
  let prepVal : Val context tapeTy :=
    Linear.Phrase.letIn weightsSplit.primalAndTape
      (.pair (.reduce .sum (.real .nonneg rfl) (.projectFirst (.var .head))) (.var .head))
  let prepPure : Pure prepVal :=
    letIn_pure_val weightsSplit.primalAndTape_pure
      (pair_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure wTapeTotal _))
        (Inference.ADEV.Code.var_pure wTapeTotal _))
  let catPrimal : Code context .prob fullTy :=
    .bind (.ret prepVal)
      (.bind (RePPL.Distributions.Categorical.Code.code count drawVal)
        (.ret (.pair (.var .head) (.var (.tail .head)))))
  let catPrimalInterp : FirstOrderInterpretation environment (.product (.index [count]) tapeFO) catPrimal :=
    (FirstOrderInterpretation.ret (o := tapeFO) prepPure).bind
      (catCallInterp.bind
        (FirstOrderInterpretation.ret (o := .product (.index [count]) tapeFO)
          (pair_pure_val rfl (Inference.ADEV.Code.var_pure tapeTotal _))))
  let headFull : TapeRead (fullTy :: context) fullTy := TapeRead.head fullTotal
  let laneRead : TapeRead (fullTy :: context) (.index [count]) := headFull.first
  let totalRead : TapeRead (fullTy :: context) (.real .nonneg) := headFull.second.first
  let wTapeRead : TapeRead (fullTy :: context) wTape := headFull.second.second
  let wAtLane : TapeRead (fullTy :: context) (.real .all) :=
    ⟨widenRealToAll (.tensorIndex wTapeRead.first.value laneRead.value),
      widenRealToAll_pure (Bool.and_eq_true_iff.mpr ⟨wTapeRead.first.pure, laneRead.pure⟩)⟩
  let invW : TapeRead (fullTy :: context) (.real .all) := safeInvRead wAtLane
  let totalAll : TapeRead (fullTy :: context) (.real .all) :=
    ⟨widenRealToAll totalRead.value, widenRealToAll_pure totalRead.pure⟩
  let negInvZ : TapeRead (fullTy :: context) (.real .all) :=
    ⟨.unary .neg (safeInvVal totalAll.value), safeInvVal_pure totalAll.pure⟩
  let scoreLin : Lin (fullTy :: context) wTenTy
      (fun (r : Env base (fullTy :: context)) => weights.eval base weightsPure r.2) (.real .all)
      (fun (r : Env base (fullTy :: context)) =>
        (⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩ : TapeRead (fullTy :: context) (.real .all)).at r) :=
    .add
      (.compose (.transport (.real .all))
        (.compose (.scale invW)
          (.compose
            (.leaf (.real (domain := .nonneg)) (.real (domain := .all))
              (sourcePoint := fun (r : Env base (fullTy :: context)) =>
                weights.eval base weightsPure r.2 (laneRead.at r))
              (targetPoint := fun (r : Env base (fullTy :: context)) =>
                Carrier.Stock.Real.realLift (weights.eval base weightsPure r.2 (laneRead.at r)).val))
            (.lane laneRead))))
      (.compose (.transport (.real .all))
        (.compose (.scale negInvZ)
          (.compose
            (.leaf (.real (domain := .nonneg)) (.real (domain := .all))
              (sourcePoint := fun (r : Env base (fullTy :: context)) => totalRead.at r)
              (targetPoint := fun (r : Env base (fullTy :: context)) =>
                Carrier.Stock.Real.realLift (totalRead.at r).val))
            (.sum (total := fun (r : Env base (fullTy :: context)) => totalRead.at r) (.real .nonneg)))))
  let catRes : Lin (fullTy :: context) (ctxTy context) (fun r => Env.toTy r.2)
      (.product (.index [count]) (.real .all))
      (fun r => (r.1.1, (⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩ : TapeRead (fullTy :: context) (.real .all)).at r)) :=
    .pair .zero
      (.compose scoreLin
        (weightsSplit.residual
          (fun (r : Env base (fullTy :: context)) => r.2)
          (TapeSubst.root fullTy context)
          wTapeRead))
  let catReads : catRes.Reads := by
    dsimp only [catRes, scoreLin, Lin.Reads, Lin.Every]
    exact ⟨freeEnds ctxFree (.product (.index [count]) (.real .all)),
      freeEnds ctxFree (.index [count]),
      ⟨freeEnds ctxFree (.real .all),
        ⟨freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
          ⟨freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
            freeEnds (.real .nonneg) (.real .all),
            freeEnds (.tensor [count] (.real .nonneg)) (.real .nonneg)⟩,
          ⟨freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.tensor [count] (.real .nonneg)) (.real .all),
            freeEnds (.real .nonneg) (.real .all),
            freeEnds (.tensor [count] (.real .nonneg)) (.real .nonneg)⟩⟩,
        weightsSplit.reads _ _ _⟩⟩
  { tape := tapeTy
    tapeType := tapeFO
    primal := catPrimal
    primalInterp := catPrimalInterp
    weight := ⟨Phrase.rat .all ⟨1, rfl⟩, rfl⟩
    residual := catRes
    reads := catReads
    reconstructs := fun point direction => by
      let wStaging := weightsSplit.toValueStaging
      have hTotalPure : Pure (Phrase.reduce .sum (.real .nonneg rfl) weights) := weightsPure
      let zStaging := Inference.ADEV.Distributions.Categorical.Split.ValueStaging.sum
        (weights := weights) (totalPure := hTotalPure)
        (totalDualPure := Dual.Core.dualValue_pure hTotalPure) wStaging
      have hStage := (Inference.ADEV.Distributions.Categorical.Split.categoricalScoreStaging
        (environment := environment) weights weightsPure wStaging zStaging).reconstructs
        point direction
      refine hStage.trans ?_
      have hPrepEval : prepVal.eval base prepPure point =
          (base.reduce .sum (.real .nonneg rfl) (weights.eval base weightsPure point),
            weightsSplit.primalAndTape.eval base weightsSplit.primalAndTape_pure point) := by
        refine letIn_eval_of _ _ prepPure point
          (code := weightsSplit.primalAndTape.eval base weightsSplit.primalAndTape_pure point) rfl ?_
        simp only [phrase_eval, Var.get]
        exact Prod.ext (congrArg (base.reduce .sum (.real .nonneg rfl)) (weightsSplit.primal_eq point)) rfl
      have hPrimalLaw :
          catPrimalInterp.kernel point =
          ((RePPL.Distributions.Categorical.Call.callInterpretation (environment := environment) count
              ⟨weightsPure, Evidence.valueMeasurable environment (.tensor [count] (.real .nonneg))
                weights weightsPure⟩).kernel point).map
            (fun lane => (lane, prepVal.eval base prepPure point))
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)) := by
        erw [FirstOrderInterpretation.kernel_ret_bind tapeFO prepPure _
            (catCallInterp.bind (FirstOrderInterpretation.ret
              (pair_pure_val rfl (Inference.ADEV.Code.var_pure tapeTotal _)))),
          Inference.ADEV.Rules.bind_return_apply (.index [count]) _
            (pair_pure_val rfl (Inference.ADEV.Code.var_pure tapeTotal _)) _,
          RePPL.Distributions.Categorical.Law.code_reading (environment := FirstOrderContext.cons tapeFO environment)
            drawValPure catCallInterp (prepVal.eval base prepPure point, point),
          RePPL.Distributions.Categorical.Law.code_reading (environment := environment)
            weightsPure _ point]
        have hDrawEq : drawVal.eval base drawValPure (prepVal.eval base prepPure point, point) =
            weights.eval base weightsPure point := by
          simp only [drawVal, phrase_eval, Var.get]
          exact weightsSplit.primal_eq point
        rw [hDrawEq]
        refine Measure.map_congr_function _ _ _ (funext fun lane => ?_)
        simp only [phrase_eval, Var.get]
      rw [hPrimalLaw]
      refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
      dsimp only [Inference.ADEV.Distributions.Categorical.Split.categoricalScoreStaging]
      refine Measure.map_congr_function _ _ _ (funext fun lane => ?_)
      let prep := prepVal.eval base prepPure point
      let st : Env base (fullTy :: context) := ((lane, prep), point)
      have hWRes :
          (weightsSplit.residual (fun (r : Env base (fullTy :: context)) => r.2)
            (TapeSubst.root fullTy context) wTapeRead).denote st direction =
          weightsSplit.rootResidual.denote
            (weightsSplit.primalAndTape.eval base weightsSplit.primalAndTape_pure point, point) direction := by
        have h1 := weightsSplit.dual_eq (fun (r : Env base (fullTy :: context)) => r.2)
          (TapeSubst.root fullTy context) wTapeRead st direction
          (TapeSubst.root_agrees fullTy context st)
          (by rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at]; exact congrArg Prod.snd hPrepEval)
        have h2 := weightsSplit.dual_root point direction
        have hEq := h1.symm.trans h2
        funext i
        have hi := congrFun hEq i
        simp only [zip, ty_walk, zipAlgebra, zipLane] at hi
        exact congrArg Prod.snd hi
      have hLane : laneRead.at st = lane := by
        dsimp only [laneRead, headFull, st]
        rw [TapeRead.first_at, TapeRead.head_at]
      have hWAt : (wAtLane.at st).val = (weights.eval base weightsPure point lane).val := by
        refine (widenRealToAll_eval_val (.tensorIndex wTapeRead.first.value laneRead.value)
          (Bool.and_eq_true_iff.mpr ⟨wTapeRead.first.pure, laneRead.pure⟩) wAtLane.pure st).trans ?_
        simp only [phrase_eval]
        change (wTapeRead.first.at st (laneRead.at st)).val = _
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at]
        have hSnd : prep.2 = weightsSplit.primalAndTape.eval base weightsSplit.primalAndTape_pure point :=
          congrArg Prod.snd hPrepEval
        change ((prep.2.1 (laneRead.at st)).val) = _
        rw [hSnd, weightsSplit.primal_eq point, hLane]
      have hZAt : (totalAll.at st).val =
          (base.reduce .sum (.real .nonneg rfl) (weights.eval base weightsPure point)).val := by
        refine (widenRealToAll_eval_val totalRead.value totalRead.pure totalAll.pure st).trans ?_
        change (totalRead.at st).val = _
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
        exact congrArg Subtype.val (congrArg Prod.fst hPrepEval)
      let wRoot := weightsSplit.rootResidual.denote
        (weightsSplit.primalAndTape.eval base weightsSplit.primalAndTape_pure point, point) direction
      have hSumVal :
          (laneSum (.real .nonneg) (totalRead.at st) wRoot).val =
          (base.reduceAt .sum .all rfl wRoot).val := by
        refine Eq.trans ?_ (TensorAdjoint.reduceAt_all_eq_fold _).symm
        have aux : ∀ (xs : List (Shape.Index [count])),
            (xs.foldr (fun idx s =>
              Fiber.add (Fiber.transport (.real .nonneg) (totalRead.at st) (wRoot idx)) s)
              (Fiber.zero (.real .nonneg) (totalRead.at st))).val =
            xs.foldr (fun idx s => Dedekind.add (wRoot idx).val s)
              Dedekind.zero := by
          intro xs
          induction xs with
          | nil => rfl
          | cons i rest ih => exact congrArg (Dedekind.add _) ih
        exact aux (Shape.enumerate [count])
      simp only [Inference.ADEV.Distributions.Categorical.Split.laneSlope,
        TapeRead.at, phrase_eval, LiteralForm.denote,
        zip, ty_walk, zipAlgebra, zipLane]
      refine Prod.ext rfl (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
      dsimp only [wStaging, zStaging,
        Inference.ADEV.Distributions.Categorical.Split.ValueStaging.sum,
        ValueSplit.toValueStaging, Carrier.Stock.Real.realLift]
      change Dedekind.sub
          (Dedekind.div (wRoot lane).val (weights.eval base weightsPure point lane).val)
          (Dedekind.div (base.reduceAt .sum .all rfl wRoot).val
            (base.reduce .sum (.real .nonneg rfl) (weights.eval base weightsPure point)).val) =
        (catRes.denote st direction).2.val
      dsimp only [catRes, scoreLin, Lin.denote, Fiber.add, Fiber.scale, Fiber.transport,
        Fiber.ofReal, Fiber.toReal, Lane.add, Lane.scale, Lane.ofReal, Lane.toReal,
        Carrier.Stock.Real.realLift]
      have hLaneEval :
          ((Lin.lane (element := .real .nonneg)
              (point := fun (r : Env base (fullTy :: context)) => weights.eval base weightsPure r.2)
              laneRead).denote st
            ((weightsSplit.residual (fun (r : Env base (fullTy :: context)) => r.2)
              (TapeSubst.root fullTy context) wTapeRead).denote st direction)).val =
          (wRoot lane).val :=
        (congrArg (fun x =>
          ((Lin.lane (element := .real .nonneg)
              (point := fun (r : Env base (fullTy :: context)) => weights.eval base weightsPure r.2)
              laneRead).denote st x).val) hWRes).trans
          (congrArg (fun i => (wRoot i).val) hLane)
      have hSumEval :
          ((Lin.sum (point := fun (r : Env base (fullTy :: context)) => weights.eval base weightsPure r.2)
            (total := fun (r : Env base (fullTy :: context)) => totalRead.at r)
            (.real .nonneg)).denote st
            ((weightsSplit.residual (fun (r : Env base (fullTy :: context)) => r.2)
              (TapeSubst.root fullTy context) wTapeRead).denote st direction)).val =
          (base.reduceAt .sum .all rfl wRoot).val :=
        (congrArg (fun x =>
          ((Lin.sum (point := fun (r : Env base (fullTy :: context)) => weights.eval base weightsPure r.2)
            (total := fun (r : Env base (fullTy :: context)) => totalRead.at r)
            (.real .nonneg)).denote st x).val) hWRes).trans hSumVal
      have hTerm1 :
          Dedekind.mul (invW.at st).val (wRoot lane).val =
          Dedekind.div (wRoot lane).val (weights.eval base weightsPure point lane).val := by
        have hM := safeInvVal_mul_eq_div wAtLane.value wAtLane.pure st (wRoot lane).val
        rw [show (wAtLane.value.eval base wAtLane.pure st).val = (weights.eval base weightsPure point lane).val from hWAt] at hM
        exact hM
      have hTerm2 :
          Dedekind.mul (negInvZ.at st).val (base.reduceAt .sum .all rfl wRoot).val =
          Dedekind.neg
            (Dedekind.div (base.reduceAt .sum .all rfl wRoot).val
              (base.reduce .sum (.real .nonneg rfl) (weights.eval base weightsPure point)).val) := by
        have hM := safeInvVal_mul_eq_div totalAll.value totalAll.pure st
          (base.reduceAt .sum .all rfl wRoot).val
        rw [show (totalAll.value.eval base totalAll.pure st).val =
          (base.reduce .sum (.real .nonneg rfl) (weights.eval base weightsPure point)).val from hZAt] at hM
        have hNegZ : (negInvZ.at st).val =
            Dedekind.neg ((safeInvVal totalAll.value).eval base (safeInvVal_pure totalAll.pure) st).val := by
          simp only [negInvZ, TapeRead.at, phrase_eval, UnaryOp.eval]
          rfl
        rw [hNegZ, Dedekind.neg_mul, hM]
      exact (Dedekind.sub_eq_add_neg _ _).trans
        (Interface.congrBoth Dedekind.add
          (hTerm1.symm.trans (congrArg (Dedekind.mul _) hLaneEval.symm))
          (hTerm2.symm.trans (congrArg (Dedekind.mul _) hSumEval.symm))) }

/-- Unzip a `generated.normalize` call from a `CodeSplit` of the source and a
`ValueSplit` of the real mass `mass`. -/
@[trust_claim] noncomputable def normalize {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {generated : Inference.ADEV.Code.Generated environment result}
    (split : CodeSplit tracked resultTracked ctxFree resultFree generated)
    {mass : Val context (.real .all)} {massPure : Pure mass}
    (massSplit : ValueSplit tracked (trivial : Tracked (.real .all)) mass massPure) :
    CodeSplit tracked resultTracked ctxFree resultFree
      (generated.normalize (Dual.Core.dualValue mass) (Dual.Core.dualValue_pure massPure)) :=
  let mTape := Ty.product (.real .all) massSplit.saved
  let rawTy := Ty.product ty split.tape
  let tapeTy := Ty.product mTape split.tape
  let fullTy := Ty.product ty tapeTy
  let tapeFO : FirstOrder tapeTy := .product massSplit.tapeType split.tapeType
  let rawFO : FirstOrder rawTy := .product result split.tapeType
  let mTapeTotal : mTape.total = true := massSplit.tape_total
  let rawTotal : rawTy.total = true := rawFO.total
  let fullTotal : fullTy.total = true := (FirstOrder.product result tapeFO).total
  let nPrimal : Code context .prob fullTy :=
    .bind (.ret massSplit.primalAndTape)
      (.bind (split.primal.rename (Renaming.weaken mTape))
        (.ret (.pair (.projectFirst (.var .head))
          (.pair (.var (.tail .head)) (.projectSecond (.var .head))))))
  let retNormPure : Pure (context := rawTy :: mTape :: context)
      (.pair (.projectFirst (.var .head))
        (.pair (.var (.tail .head)) (.projectSecond (.var .head)))) :=
    pair_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure rawTotal _))
      (pair_pure_val (Inference.ADEV.Code.var_pure mTapeTotal _)
        (projectSecond_pure_val (Inference.ADEV.Code.var_pure rawTotal _)))
  let nPrimalInterp : FirstOrderInterpretation environment (.product result tapeFO) nPrimal :=
    (FirstOrderInterpretation.ret (o := massSplit.tapeType) massSplit.primalAndTape_pure).bind
      ((split.primalInterp.rename (Renaming.weaken mTape)
          (FirstOrderContext.cons massSplit.tapeType environment)).bind
        (FirstOrderInterpretation.ret retNormPure))
  let headFull : TapeRead (fullTy :: context) fullTy := TapeRead.head fullTotal
  let mkRaw : TapeRead (fullTy :: context) rawTy :=
    ⟨.pair (.projectFirst headFull.value) (.projectSecond (.projectSecond headFull.value)),
      pair_pure_val (projectFirst_pure_val headFull.pure)
        (projectSecond_pure_val (projectSecond_pure_val headFull.pure))⟩
  let rCtx := rawTy :: fullTy :: context
  let renSrc : Renaming (rawTy :: context) rCtx := Renaming.lift (Renaming.weaken fullTy)
  let rawW : TapeRead rCtx (.real .all) := split.weight.rename renSrc
  let mTapeR : TapeRead rCtx mTape :=
    (TapeRead.head (context := context) fullTotal).second.first.rename (Renaming.weaken rawTy)
  let mRead : TapeRead rCtx (.real .all) := mTapeR.first
  let invM : TapeRead rCtx (.real .all) := safeInvRead mRead
  let negWOverM2 : TapeRead rCtx (.real .all) :=
    ⟨.unary .neg
        (.binary (.mul (d := .all) (e := .all) (r := .all) rfl)
          (.binary (.mul (d := .all) (e := .all) (r := .all) rfl) rawW.value invM.value)
          invM.value),
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rawW.pure, invM.pure⟩, invM.pure⟩⟩
  let normWeight : TapeRead (fullTy :: context) (.real .all) :=
    ⟨Linear.Phrase.letIn mkRaw.value
        (.binary (.mul (d := .all) (e := .all) (r := .all) rfl) rawW.value invM.value),
      letIn_pure_val mkRaw.pure (Bool.and_eq_true_iff.mpr ⟨rawW.pure, invM.pure⟩)⟩
  let nInner : Lin rCtx (ctxTy context) (fun (e : Env base rCtx) => Env.toTy e.2.2)
      (.product ty (.real .all)) (fun (e : Env base rCtx) => (e.2.1.1, normWeight.at e.2)) :=
    .compose
      (.pair
        (.compose (.transport resultFree) (.compose .fst .fst))
        (.add
          (.compose (.transport (.real .all)) (.compose (.scale invM) (.compose .snd .fst)))
          (.compose (.transport (.real .all)) (.compose (.scale negWOverM2) .snd))))
      (.pair
        (.compose (.rebind renSrc split.residual) (.transport ctxFree))
        (massSplit.residual
          (fun (e : Env base rCtx) => e.2.2)
          ((TapeSubst.root fullTy context).weaken rawTy)
          mTapeR))
  let nRes : Lin (fullTy :: context) (ctxTy context) (fun r => Env.toTy r.2)
      (.product ty (.real .all)) (fun r => (r.1.1, normWeight.at r)) :=
    .withLocal (source := ctxTy context) (target := .product ty (.real .all))
      (sourcePoint := fun (e : Env base rCtx) => Env.toTy e.2.2)
      (targetPoint := fun (e : Env base rCtx) => (e.2.1.1, normWeight.at e.2))
      mkRaw nInner
  let nReads : nRes.Reads := by
    dsimp only [nRes, nInner, Lin.Reads, Lin.Every]
    exact ⟨freeEnds ctxFree (.product resultFree (.real .all)),
      freeEnds ctxFree (.product resultFree (.real .all)),
      ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.product resultFree (.real .all)),
        ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) resultFree,
          freeEnds resultFree resultFree,
          freeEnds (.product (.product resultFree (.real .all)) (.real .all)) resultFree,
          freeEnds (.product resultFree (.real .all)) resultFree,
          freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.product resultFree (.real .all))⟩,
        ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
          ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.product resultFree (.real .all)) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.product resultFree (.real .all))⟩,
          ⟨freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.product resultFree (.real .all)) (.real .all)) (.real .all)⟩⟩⟩,
      freeEnds ctxFree (.product (.product resultFree (.real .all)) (.real .all)),
      ⟨freeEnds ctxFree (.product resultFree (.real .all)),
        ⟨freeEnds ctxFree (.product resultFree (.real .all)), split.reads⟩,
        freeEnds ctxFree ctxFree⟩,
      massSplit.reads _ _ _⟩
  { tape := tapeTy
    tapeType := tapeFO
    primal := nPrimal
    primalInterp := nPrimalInterp
    weight := normWeight
    residual := nRes
    reads := nReads
    reconstructs := fun point direction => by
      have hStage := (Staging.normalize split.toStaging (Dual.Core.dualValue_pure massPure)
        massSplit.toValueStaging.jet).reconstructs point direction
      refine hStage.trans ?_
      let mVal := massSplit.primalAndTape.eval base massSplit.primalAndTape_pure point
      have hPrimalLaw :
          nPrimalInterp.kernel point =
          (split.primalInterp.kernel point).map
            (fun raw => (raw.1, (mVal, raw.2)))
            (Space.pair_measurable (Space.first_measurable _ _)
              (Space.pair_measurable (MeasurableMap.constant _ _ mVal) (Space.second_measurable _ _))) := by
        erw [FirstOrderInterpretation.kernel_ret_bind massSplit.tapeType massSplit.primalAndTape_pure _
            ((split.primalInterp.rename (Renaming.weaken mTape)
                (FirstOrderContext.cons massSplit.tapeType environment)).bind
              (FirstOrderInterpretation.ret retNormPure)),
          Inference.ADEV.Rules.bind_return_apply rawFO _ retNormPure _,
          FirstOrderInterpretation.kernel_rename_apply _ split.primalInterp,
          Renaming.eval_weaken]
        refine Measure.map_congr_function _ _ _ (funext fun raw => ?_)
        simp only [phrase_eval, Var.get]
        rfl
      rw [hPrimalLaw]
      refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
      dsimp only [Staging.normalize, CodeSplit.toStaging, ValueSplit.toValueStaging, ValueStaging.jet]
      refine Measure.map_congr_function _ _ _ (funext fun raw => ?_)
      let st : Env base (fullTy :: context) := ((raw.1, (mVal, raw.2)), point)
      let e : Env base rCtx := (raw, st)
      have hRen : Renaming.eval base renSrc e = (raw, point) := by
        rw [Renaming.eval_lift, Renaming.eval_weaken]
      have hMkRaw : mkRaw.at st = raw := by
        dsimp only [mkRaw, headFull, TapeRead.at, TapeRead.head, st]
        simp only [phrase_eval, Var.get]
        exact Prod.ext rfl rfl
      have hRawW : rawW.at e = split.weight.at (raw, point) :=
        (TapeRead.rename_at split.weight renSrc e).trans (congrArg split.weight.at hRen)
      have hMTape : mTapeR.at e = mVal := by
        rw [TapeRead.rename_at, Renaming.eval_weaken, TapeRead.first_at, TapeRead.second_at, TapeRead.head_at]
      have hMVal : mRead.at e = mass.eval base massPure point := by
        rw [TapeRead.first_at, hMTape]
        exact massSplit.primal_eq point
      have hMVal' : (mRead.value.eval base mRead.pure e).val = (mass.eval base massPure point).val :=
        congrArg Subtype.val hMVal
      have hWeight : (normWeight.at st).val =
          Dedekind.div (split.weight.at (raw, point)).val (mass.eval base massPure point).val := by
        refine (congrArg Subtype.val (letIn_eval_of _ _ normWeight.pure st (code := raw) hMkRaw
          (binary_eval (.mul (d := .all) (e := .all) (r := .all) rfl) rawW.value invM.value _ e))).trans ?_
        change Dedekind.mul (rawW.at e).val ((safeInvVal mRead.value).eval base _ e).val = _
        rw [Dedekind.mul_comm, safeInvVal_mul_eq_div mRead.value mRead.pure e, hRawW, hMVal']
      have hMassRes :
          (massSplit.residual (fun (x : Env base rCtx) => x.2.2) ((TapeSubst.root fullTy context).weaken rawTy) mTapeR).denote e direction =
          massSplit.rootResidual.denote (mVal, point) direction := by
        have h1 := massSplit.dual_eq (fun (x : Env base rCtx) => x.2.2) ((TapeSubst.root fullTy context).weaken rawTy)
          mTapeR e direction (TapeSubst.weaken_agrees rawTy _ (TapeSubst.root_agrees fullTy context st) raw) hMTape
        have h2 := massSplit.dual_root point direction
        have hEq := h1.symm.trans h2
        simp only [zip, ty_walk, zipAlgebra, zipLane] at hEq
        exact congrArg Prod.snd hEq
      have hSrcRes :
          split.residual.denote (Renaming.eval base renSrc e)
            (Fiber.transport ctxFree (Env.toTy (Renaming.eval base renSrc e).2) direction) =
          Fiber.transport (.product resultFree (.real .all)) _
            (split.residual.denote (raw, point) direction) := by
        generalize hR : Renaming.eval base renSrc e = r at hRen ⊢
        subst hRen
        rw [Fiber.transport_self, Fiber.transport_self]
      have hQuot :
          Dedekind.add
            (Dedekind.mul (invM.at e).val (split.residual.denote (raw, point) direction).2.val)
            (Dedekind.mul (negWOverM2.at e).val (massSplit.rootResidual.denote (mVal, point) direction).val) =
          Staging.quotientTangent (split.weight.at (raw, point)).val
            (split.residual.denote (raw, point) direction).2.val
            (mass.eval base massPure point).val
            (massSplit.rootResidual.denote (mVal, point) direction).val := by
        have hT1 : Dedekind.mul (invM.at e).val (split.residual.denote (raw, point) direction).2.val =
            Dedekind.div (split.residual.denote (raw, point) direction).2.val (mass.eval base massPure point).val := by
          have h := safeInvVal_mul_eq_div mRead.value mRead.pure e (split.residual.denote (raw, point) direction).2.val
          rw [hMVal'] at h
          exact h
        have hNegVal : (negWOverM2.at e).val =
            Dedekind.neg (Dedekind.mul (Dedekind.mul (rawW.at e).val (invM.at e).val) (invM.at e).val) := by
          simp only [negWOverM2, TapeRead.at, phrase_eval, UnaryOp.eval, BinaryOp.eval]
          rfl
        by_cases hZero : (mass.eval base massPure point).val = Dedekind.zero
        · have hInv0 : (invM.at e).val = Dedekind.zero :=
            safeInvVal_zero mRead.value mRead.pure e (hMVal'.trans hZero)
          have hNeg0 : (negWOverM2.at e).val = Dedekind.zero := by
            rw [hNegVal, hInv0, Dedekind.mul_zero, Dedekind.neg_zero]
          rw [hInv0, hNeg0, Dedekind.zero_mul, Dedekind.zero_mul, Dedekind.add_zero]
          simp only [Staging.quotientTangent, hZero, Dedekind.mul_zero, Dedekind.div_zero]
        · have hInvNz : (invM.at e).val = Dedekind.div (base.rat 1) (mass.eval base massPure point).val := by
            have h := safeInvVal_nonzero mRead.value mRead.pure e (fun hz => hZero (hMVal'.symm.trans hz))
            rw [hMVal'] at h
            exact h
          have hNegNz : (negWOverM2.at e).val =
              Dedekind.neg (Dedekind.mul (Dedekind.mul (split.weight.at (raw, point)).val
                (Dedekind.div (base.rat 1) (mass.eval base massPure point).val))
                (Dedekind.div (base.rat 1) (mass.eval base massPure point).val)) := by
            rw [hNegVal, hRawW, hInvNz]
          rw [hT1, hNegNz]
          unfold Staging.quotientTangent
          have hAlg : ∀ (w dw M dM : base.real), M ≠ Dedekind.zero →
              Dedekind.add (Dedekind.div dw M)
                (Dedekind.mul (Dedekind.neg (Dedekind.mul (Dedekind.mul w (Dedekind.div (base.rat 1) M))
                  (Dedekind.div (base.rat 1) M))) dM) =
              Dedekind.div (Dedekind.sub (Dedekind.mul dw M) (Dedekind.mul w dM)) (Dedekind.mul M M) := by
            intro w dw M dM hM
            have h1 : base.rat 1 = Dedekind.one := Dedekind.ofRat_one
            rw [h1]
            real_grind
          exact hAlg _ _ _ _ hZero
      have hLoc : nRes.denote st direction = nInner.denote e direction := by
        dsimp only [nRes, Lin.denote, e]
        generalize hM : mkRaw.at st = m at hMkRaw ⊢
        subst hMkRaw
        rfl
      have hInnerDenote : nInner.denote e direction =
          (Fiber.transport resultFree raw.1
              (Fiber.transport resultFree (Renaming.eval base renSrc e).1.1
                (split.residual.denote (raw, point) direction).1),
            Carrier.Stock.Real.realLift
              (Staging.quotientTangent (split.weight.at (raw, point)).val
                (split.residual.denote (raw, point) direction).2.val
                (mass.eval base massPure point).val
                (massSplit.rootResidual.denote (mVal, point) direction).val)) := by
        dsimp only [nInner, Lin.denote]
        rw [hSrcRes, hMassRes]
        refine Prod.ext rfl (Subtype.ext ?_)
        dsimp only [Fiber.add, Fiber.scale, Fiber.transport, Lane.add, Lane.scale,
          Carrier.Stock.Real.realLift]
        exact hQuot
      have hTrFst :
          Fiber.transport resultFree raw.1
            (Fiber.transport resultFree (Renaming.eval base renSrc e).1.1
              (split.residual.denote (raw, point) direction).1) =
          (split.residual.denote (raw, point) direction).1 := by
        generalize hR : Renaming.eval base renSrc e = r at hRen ⊢
        subst hRen
        rw [Fiber.transport_self, Fiber.transport_self]
      change zip resultTracked.weighted
          (raw.1, Carrier.Stock.Real.realLift
            (Dedekind.div (split.weight.at (raw, point)).val (mass.eval base massPure point).val))
          ((split.residual.denote (raw, point) direction).1,
            Carrier.Stock.Real.realLift
              (Staging.quotientTangent (split.weight.at (raw, point)).val
                (split.residual.denote (raw, point) direction).2.val
                (mass.eval base massPure point).val
                (massSplit.rootResidual.denote (mVal, point) direction).val)) =
        zip resultTracked.weighted (raw.1, normWeight.at st) (nRes.denote st direction)
      rw [hLoc, hInnerDenote, hTrFst]
      exact Prod.ext rfl (Prod.ext (Subtype.ext hWeight.symm) rfl) }

/-! ### Connecting `CodeSplit` to `StagedExhibit` and `StagedAnswer` -/

/-- Build a `StagedExhibit` directly from an unweighted `CodeSplit` without
adding any wrapper around `primal` or `tape`, preserving `tape = .unit` and
single-use interior intermediates under `recompute`. -/
noncomputable def toUnweightedStagedExhibit {ty : Ty}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    {generated : Inference.ADEV.Code.Generated euclidean.parameter_context (.real .all)}
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) generated) :
    StagedExhibit ty :=
  let res : Lin [.product (.real .all) split.tape, ty] ty (fun recorded => recorded.2.1)
      (.real .all) (fun recorded => recorded.1.1) :=
    .compose
      (middle := .product (.real .all) (.real .all))
      (middlePoint := fun (recorded : Env base [.product (.real .all) split.tape, ty]) =>
        (recorded.1.1, split.weight.at recorded))
      .fst
      (.compose
        (middle := ctxTy [ty])
        (middlePoint := fun (recorded : Env base [.product (.real .all) split.tape, ty]) =>
          Env.toTy recorded.2)
        split.residual
        (.injectFirst (left := ty) (right := .unit)
          (point := fun (recorded : Env base [.product (.real .all) split.tape, ty]) =>
            Env.toTy recorded.2)))
  { tape := split.tape
    tapeType := split.tapeType
    primal := split.primal
    residual := res
    reads := by
      dsimp only [res, Lin.Reads, Lin.Every]
      exact ⟨freeEnds euclidean.reals.sumFree (.real .all),
        freeEnds (.product (.real .all) (.real .all)) (.real .all),
        freeEnds euclidean.reals.sumFree (.product (.real .all) (.real .all)),
        split.reads,
        freeEnds euclidean.reals.sumFree (.product euclidean.reals.sumFree .unit)⟩ }

/-- Build a `StagedAnswer` from an unweighted `CodeSplit` of a sound ADEV build. -/
@[trust_claim] noncomputable def toUnweightedStagedAnswer {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated)
    (unweighted : split.IsUnweighted) :
    StagedAnswer euclidean valid program :=
  let exhibit := split.toUnweightedStagedExhibit euclidean
  let law : Inference.ADEV.Requests.Directional.DirectionalLaw euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
      (Inference.ADEV.Sound.foldJet euclidean valid built) :=
    ⟨Inference.ADEV.Sound.foldExpectation euclidean built,
      fun point =>
        (Inference.ADEV.Sound.built_line euclidean built point.val point.val
          (neighborhood point point.val)).1,
      fun point =>
        ⟨rfl, neighborhood point,
          fun direction =>
            (Inference.ADEV.Sound.built_line euclidean built point.val direction
              (neighborhood point direction)).2.1⟩⟩
  stagedAnswer euclidean valid built.interpretation law exhibit split.primalInterp
    (exhibit.stagedEstimates_family split.primalInterp fun point direction => by
      have hEst := Staging.lineEstimates euclidean built split.toStaging
        point.val direction (neighborhood point direction)
      have hOne : base.rat 1 = Dedekind.one := Dedekind.ofRat_one
      refine hEst.congr (fun sample => ?_) (fun sample => ?_)
      · dsimp only [Staging.stagedReadout, CodeSplit.toStaging]
        rw [unweighted.weight_one sample (point.val, ()), hOne, Dedekind.mul_one]
      · dsimp only [Staging.stagedReadout, CodeSplit.toStaging, exhibit, toUnweightedStagedExhibit,
          Lin.denote, Fiber.toReal, Lane.toReal, Staging.lineDirection]
        rw [unweighted.weight_one sample (point.val, ()),
          unweighted.tangent_zero sample (point.val, ()) (euclidean.toFiber point.val direction, ()),
          hOne, Dedekind.mul_one, Dedekind.mul_zero, Dedekind.add_zero]
        rfl)

/-- Build a general `StagedExhibit` from any (possibly weighted) `CodeSplit`,
multiplying the primal readout by the taped weight and differentiating via the
product rule. -/
noncomputable def toStagedExhibit {ty : Ty}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    {generated : Inference.ADEV.Code.Generated euclidean.parameter_context (.real .all)}
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) generated) :
    StagedExhibit ty :=
  let rawTy := Ty.product (.real .all) split.tape
  let fullTy := Ty.product (.real .all) rawTy
  let rawTotal : rawTy.total = true := (FirstOrder.product (.real .all) split.tapeType).total
  let fullTotal : fullTy.total = true := Bool.and_eq_true_iff.mpr ⟨rfl, rawTotal⟩
  let retWeighted : Val [rawTy, ty] fullTy :=
    .pair
      (.binary (.mul (d := .all) (e := .all) (r := .all) rfl)
        (.projectFirst (.var .head)) split.weight.value)
      (.var .head)
  let mkRaw : TapeRead [fullTy, ty] rawTy := (TapeRead.head fullTotal).second
  let renRaw : Renaming [rawTy, ty] [rawTy, fullTy, ty] := Renaming.lift (Renaming.weaken fullTy)
  let wRead : TapeRead [rawTy, fullTy, ty] (.real .all) := split.weight.rename renRaw
  let xRead : TapeRead [rawTy, fullTy, ty] (.real .all) := (TapeRead.head rawTotal).first
  { tape := rawTy
    tapeType := .product (.real .all) split.tapeType
    primal := .bind split.primal (.ret retWeighted)
    residual :=
      .withLocal (sourcePoint := fun e => e.2.2.1) (targetPoint := fun e => e.2.1.1) mkRaw
        (.compose
          (.add
            (.compose (.transport (.real .all)) (.compose (.scale wRead) .fst))
            (.compose (.transport (.real .all)) (.compose (.scale xRead) .snd)))
          (.compose
            (.rebind renRaw split.residual)
            (.injectFirst (point := fun e => Env.toTy (Renaming.eval base renRaw e).2))))
    reads := by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds euclidean.reals.sumFree (.real .all),
        freeEnds euclidean.reals.sumFree (.real .all),
        ⟨freeEnds (.product (.real .all) (.real .all)) (.real .all),
          ⟨freeEnds (.product (.real .all) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.real .all) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.real .all) (.real .all)) (.real .all)⟩,
          ⟨freeEnds (.product (.real .all) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.real .all) (.real .all)) (.real .all),
            freeEnds (.real .all) (.real .all),
            freeEnds (.product (.real .all) (.real .all)) (.real .all)⟩⟩,
        freeEnds euclidean.reals.sumFree (.product (.real .all) (.real .all)),
        ⟨freeEnds (.product euclidean.reals.sumFree .unit) (.product (.real .all) (.real .all)),
          split.reads⟩,
        freeEnds euclidean.reals.sumFree (.product euclidean.reals.sumFree .unit)⟩ }

/-- First-order interpretation of `toStagedExhibit.primal`. -/
theorem toStagedExhibit_primalInterp {ty : Ty}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    {generated : Inference.ADEV.Code.Generated euclidean.parameter_context (.real .all)}
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) generated) :
    FirstOrderInterpretation euclidean.parameter_context
      (FirstOrder.product (.real .all) (split.toStagedExhibit euclidean).tapeType)
      (split.toStagedExhibit euclidean).primal :=
  let rawTotal : (Ty.product (.real .all) split.tape).total = true :=
    (FirstOrder.product (.real .all) split.tapeType).total
  split.primalInterp.bind
    (FirstOrderInterpretation.ret
      (pair_pure_val
        (Bool.and_eq_true_iff.mpr
          ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure rawTotal _), split.weight.pure⟩)
        (Inference.ADEV.Code.var_pure rawTotal _)))

theorem toStagedExhibit_pointMass {ty : Ty}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    {generated : Inference.ADEV.Code.Generated euclidean.parameter_context (.real .all)}
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) generated)
    (pm : split.IsPointMass)
    (primal : FirstOrderInterpretation euclidean.parameter_context
      (FirstOrder.product (.real .all) (split.toStagedExhibit euclidean).tapeType)
      (split.toStagedExhibit euclidean).primal)
    (point : Env base [ty]) :
    ∃ sample, primal.kernel point = Measure.dirac _ sample := by
  obtain ⟨raw, hRaw⟩ := pm point
  have hSame : primal.kernel = (split.toStagedExhibit_primalInterp euclidean).kernel := rfl
  rw [hSame]
  let rawTotal : (Ty.product (.real .all) split.tape).total = true :=
    (FirstOrder.product (.real .all) split.tapeType).total
  let retPure : Pure
      (Val.pair
        (.binary (.mul (d := .all) (e := .all) (r := .all) rfl)
          (.projectFirst (.var .head)) split.weight.value)
        (.var .head) : Val [.product (.real .all) split.tape, ty] _) :=
    pair_pure_val
      (Bool.and_eq_true_iff.mpr
        ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure rawTotal _), split.weight.pure⟩)
      (Inference.ADEV.Code.var_pure rawTotal _)
  dsimp only [toStagedExhibit_primalInterp, toStagedExhibit]
  erw [Inference.ADEV.Rules.bind_return_apply (.product (.real .all) split.tapeType) _ retPure _,
    hRaw, Measure.map_dirac]
  exact ⟨_, rfl⟩

/-- Build a `StagedAnswer` from any (possibly weighted) `CodeSplit` of a sound
ADEV build. -/
@[trust_claim] noncomputable def toStagedAnswer {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated) :
    StagedAnswer euclidean valid program :=
  let exhibit := split.toStagedExhibit euclidean
  let primalInterp := split.toStagedExhibit_primalInterp euclidean
  let law : Inference.ADEV.Requests.Directional.DirectionalLaw euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid))
      (Inference.ADEV.Sound.foldJet euclidean valid built) :=
    ⟨Inference.ADEV.Sound.foldExpectation euclidean built,
      fun point =>
        (Inference.ADEV.Sound.built_line euclidean built point.val point.val
          (neighborhood point point.val)).1,
      fun point =>
        ⟨rfl, neighborhood point,
          fun direction =>
            (Inference.ADEV.Sound.built_line euclidean built point.val direction
              (neighborhood point direction)).2.1⟩⟩
  stagedAnswer euclidean valid built.interpretation law exhibit primalInterp
    (exhibit.stagedEstimates_family primalInterp fun point direction => by
      have hEst := Staging.lineEstimates euclidean built split.toStaging
        point.val direction (neighborhood point direction)
      let rawTy := Ty.product (.real .all) split.tape
      let rawTotal : rawTy.total = true := (FirstOrder.product (.real .all) split.tapeType).total
      let retWeighted : Val [rawTy, ty] (.product (.real .all) rawTy) :=
        .pair
          (.binary (.mul (d := .all) (e := .all) (r := .all) rfl)
            (.projectFirst (.var .head)) split.weight.value)
          (.var .head)
      let retPure : Pure retWeighted :=
        pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure rawTotal _), split.weight.pure⟩)
          (Inference.ADEV.Code.var_pure rawTotal _)
      have hKer :
          primalInterp.kernel (point.val, ()) =
          (split.primalInterp.kernel (point.val, ())).map
            (fun raw => retWeighted.eval base retPure (raw, point.val, ()))
            (MeasurableMap.comp
              (Evidence.valueMeasurable
                (FirstOrderContext.cons (.product (.real .all) split.tapeType) euclidean.parameter_context)
                (.product (.real .all) (.product (.real .all) split.tapeType))
                retWeighted retPure)
              (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ (point.val, ())))) :=
        Inference.ADEV.Rules.bind_return_apply (.product (.real .all) split.tapeType) retWeighted retPure
          primalInterp (point.val, ())
      rw [hKer]
      refine (Estimates.map_iff _ _ _
        (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _))
        (by
          have hResMeas : MeasurableMap (FirstOrder.product (.real .all) exhibit.tapeType).space
              (fiberTy_firstOrder (.real .all)).space
              (fun sample => Fiber.encode (exhibit.residual.denote (sample, point.val, ())
                (euclidean.toFiber point.val direction))) :=
            lin_denote_encode_measurable euclidean.parameter_context
              (.product (.real .all) exhibit.tapeType)
              exhibit.residual exhibit.reads (point.val, ()) (euclidean.toFiber point.val direction)
          intro set hSet
          exact MeasurableMap.comp (real_inclusion_measurable .all) hResMeas hSet)).mpr ?_
      refine hEst.congr (fun raw => ?_) (fun raw => ?_)
      · simp only [retWeighted, Staging.stagedReadout, CodeSplit.toStaging, phrase_eval, Var.get,
          BinaryOp.eval, TapeRead.at]
        rfl
      · let raw' : rawTy.denote base := raw
        dsimp only [Staging.stagedReadout, CodeSplit.toStaging, exhibit, toStagedExhibit,
          Lin.denote, Fiber.toReal, Lane.toReal, Fiber.add, Fiber.scale, Fiber.transport,
          Lane.add, Lane.scale, Staging.lineDirection, Carrier.Stock.Real.realLift]
        let st : Env base [.product (.real .all) rawTy, ty] :=
          (retWeighted.eval base retPure (raw', (point.val, ())), (point.val, ()))
        let mkRaw : TapeRead [.product (.real .all) rawTy, ty] rawTy :=
          (TapeRead.head (ty := .product (.real .all) rawTy) (context := [ty])
            (Bool.and_eq_true_iff.mpr ⟨rfl, rawTotal⟩ : (Ty.product (.real .all) rawTy).total = true)).second
        have hMkRaw : mkRaw.at st = raw' := by
          dsimp only [mkRaw, st, TapeRead.second, TapeRead.head, TapeRead.at]
          simp only [retWeighted, phrase_eval, Var.get]
        change Dedekind.add
            (Dedekind.mul
              (split.residual.denote (raw', (point.val, ())) (euclidean.toFiber point.val direction, ())).1.val
              (split.weight.at (raw', (point.val, ()))).val)
            (Dedekind.mul raw'.1.val
              (split.residual.denote (raw', (point.val, ())) (euclidean.toFiber point.val direction, ())).2.val) =
          Dedekind.add
            (Dedekind.mul
              ((split.weight.rename (Renaming.lift (Renaming.weaken (Ty.product (.real .all) rawTy)))).at
                (mkRaw.at st, st)).val
              (split.residual.denote
                (Renaming.eval base (Renaming.lift (Renaming.weaken (Ty.product (.real .all) rawTy)))
                  (mkRaw.at st, st))
                (euclidean.toFiber point.val direction, ())).1.val)
            (Dedekind.mul
              ((TapeRead.head (ty := rawTy) (context := [.product (.real .all) rawTy, ty]) rawTotal).first.at
                (mkRaw.at st, st)).val
              (split.residual.denote
                (Renaming.eval base (Renaming.lift (Renaming.weaken (Ty.product (.real .all) rawTy)))
                  (mkRaw.at st, st))
                (euclidean.toFiber point.val direction, ())).2.val)
        rw [hMkRaw, TapeRead.rename_at, TapeRead.first_at, TapeRead.head_at]
        exact congrArg (fun t => Dedekind.add t _) (Dedekind.mul_comm _ _))

end CodeSplit

end RePPL.Inference.ADEV.Reverse.Unzip
