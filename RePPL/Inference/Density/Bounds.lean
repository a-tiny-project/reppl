module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Inference.Core.Bounds
public import RePPL.Inference.Exact.Forms.Bounds
public import RePPL.Inference.Exact.Encoded.LawHelpers
public import RePPL.Inference.Density.Condition
public import RePPL.Inference.Density.Log
public import RePPL.Inference.Density.Kernel
public import Probability.Measure.Divergence.Jeffreys
public import Probability.Measure.Kernel.Product
public import Probability.Analysis.Exponential
public import Probability.Analysis.Logarithm.Basic
public import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Bounds

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Plan (familyView familyView_meaning)
open RePPL.Inference.Exact.Forms.MonteCarlo
open RePPL.Inference.Exact.Forms.Bounds
open RePPL.Inference.Density.Condition
open RePPL.Inference.Density.Log
open RePPL.Inference.Density.Kernel
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Analysis (exp exp_positive exp_add exp_zero exp_log log_exp)
open Probability.Analysis.Logarithm (logIntegral log_mul log_inverse)
open Probability.QuasiBorel hiding Space
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Space
open RePPL.Ch.Meaning.Space.Types (space)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_eq lawMeasure_embed
  lawMeasure_ofMeasure ofAtomicEnvironmentHom ofAtomicEnvironment_measurable
  toAtomic_measurable ofAtomic_measurable)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section DensityBridge

variable {α : Type} {source : Space α} {context : Ctx} {grade : Grade} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {reference : Kernel source result.space}

/-- Decode an atomic `Unit ⊕ ℝ` extended log-density value into an `ENNReal`
density: `inl () ↦ 0` and `inr r ↦ exp(r)`. -/
@[trust_claim] noncomputable def expLogAtom : (Ty.sum .unit (.real .all)).denote base → ENNReal
  | .inl () => ENNReal.zero
  | .inr r => ENNReal.ofReal (exp r.val)

/-- Bridge any QBS `densityWith` answer on a first-order type (for any grade
`prob` or `sfin`) to a first-order `Measure.withDensity` identity. -/
@[trust_claim] theorem firstOrder_law_of_densityWith
    (referenceFinite : ∀ a, Measure.SFinite (reference a))
    {delivery : Core.Request.Interface
      (Hom (Probability.QuasiBorel.Space.product (space ty)
        (Probability.QuasiBorel.Space.ofMeasurable borel source)) SFinite.weightSpace)}
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (Density.Law.densityWith delivery (Exact.Encoded.lawEncoding measurable)
        (lawReference result reference referenceFinite))
      program)
    (reading : FirstOrderInterpretation environment result program) (parameter : α) :
    reading.kernel (encode parameter) =
      (reference parameter).withDensity
        (fun value => Hom.apply answer.witness
          (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter)) := by
  obtain ⟨_, denotes⟩ := (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
  have sat := answer.satisfaction parameter
  rw [denotes] at sat
  rw [FirstOrderInterpretation.kernel_apply, ← lawMeasure_embed]
  have eqLaw : Ch.Meaning.Space.Monad.Laws.embed grade (space ty)
      (Ch.Meaning.Safe.Meaning.meaning program reading.safe
        (ofAtomicEnvironmentHom environment (encode parameter))) =
      SFinite.weight (Density.Law.sectionWeight answer.witness parameter)
        (lawReference result reference referenceFinite parameter) := sat
  rw [eqLaw]
  have lawRefEq : (lawReference result reference referenceFinite parameter).val.map
      (Ch.Meaning.Space.Comparison.toAtomic result) (toAtomic_measurable result) =
      reference parameter := by
    have h : lawMeasure .sfin result
        (lawReference result reference referenceFinite parameter) = reference parameter :=
      lawMeasure_ofMeasure result (reference parameter) (referenceFinite parameter)
    rw [lawMeasure_eq] at h
    exact h
  have densEq : (fun input => Hom.apply answer.witness (input, parameter)) =
      (fun input => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic result
          (Ch.Meaning.Space.Comparison.toAtomic result input), parameter)) := by
    funext input
    rw [Ch.Meaning.Space.Comparison.ofAtomic_toAtomic result input]
  have densMeas : ENNRealMeasurable result.space
      (fun value => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter)) :=
    (SFinite.weight_measurable
        (Density.Law.sectionWeight answer.witness parameter)).comp
      (ofAtomic_measurable result)
  rw [lawMeasure_eq]
  change (SFinite.weight (Density.Law.sectionWeight answer.witness parameter)
      (lawReference result reference referenceFinite parameter)).val.map
      (Ch.Meaning.Space.Comparison.toAtomic result) (toAtomic_measurable result) = _
  rw [SFinite.weight_val]
  change ((lawReference result reference referenceFinite parameter).val.withDensity
      (fun input => Hom.apply answer.witness (input, parameter))).map
      (Ch.Meaning.Space.Comparison.toAtomic result) (toAtomic_measurable result) = _
  rw [densEq]
  exact (Measure.map_withDensity _ _ (toAtomic_measurable result) densMeas).trans
    (congrArg (fun m => m.withDensity
      (fun value => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter))) lawRefEq)

/-- A `PositiveLogDensityAnswer` evaluates on first-order carrier points to the
exact strictly positive `ENNReal` density `exp(exhibit)` against `reference`. -/
@[trust_claim] theorem posLog_witness_eq_exp
    (referenceFinite : ∀ a, Measure.SFinite (reference a))
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) ty
        (lawReference result reference referenceFinite))
      program)
    (parameter : α) (value : ty.denote base) :
    Hom.apply answer.witness (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter) =
      ENNReal.ofReal (exp (answer.exhibit.value.eval base answer.exhibit.executable
        (value, encode parameter)).val) := by
  rw [← answer.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic result value),
    expPos_apply]
  let exh : RealScalar (ty :: context) := answer.exhibit
  have rawEq : (Ch.Meaning.Space.Comparison.ofAtomic result value,
      Exact.Encoded.lawEncoding measurable parameter) =
      ofAtomicEnvironmentHom (FirstOrderContext.cons result environment)
        (value, encode parameter) := rfl
  change ENNReal.ofReal (exp (exh.eval (Ch.Meaning.Space.Comparison.ofAtomic result value,
      Exact.Encoded.lawEncoding measurable parameter)).val) = _
  rw [rawEq, Density.Log.Distributions.realScalar_eval_ofAtomic
    (FirstOrderContext.cons result environment) exh (value, encode parameter)]

/-- A `PositiveLogDensityAnswer` certifies `Measure.IsDensity` for the
first-order kernel of `program` with density `z ↦ exp(exhibit(z, encode a))`. -/
@[trust_claim] theorem posLog_isDensity
    (referenceFinite : ∀ a, Measure.SFinite (reference a))
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding measurable) ty
        (lawReference result reference referenceFinite))
      program)
    (reading : FirstOrderInterpretation environment result program) (parameter : α) :
    Measure.IsDensity (reading.kernel (encode parameter)) (reference parameter)
      (fun value => ENNReal.ofReal (exp (answer.exhibit.value.eval base answer.exhibit.executable
        (value, encode parameter)).val)) := by
  have eqW := firstOrder_law_of_densityWith referenceFinite answer reading parameter
  have eqFn : (fun value => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter)) =
      fun value => ENNReal.ofReal (exp (answer.exhibit.value.eval base answer.exhibit.executable
        (value, encode parameter)).val) :=
    funext fun value => posLog_witness_eq_exp referenceFinite answer parameter value
  exact eqW.trans (congrArg (reference parameter).withDensity eqFn)

/-- Every pure `RealScalar` exhibit produces an `ENNRealMeasurable` exponential
density across its entire first-order context. -/
@[trust_claim] theorem realScalar_exp_measurable {ctx : Ctx}
    (envFo : FirstOrderContext ctx) (scalar : RealScalar ctx) :
    ENNRealMeasurable envFo.space
      (fun ρ => ENNReal.ofReal (exp (scalar.value.eval base scalar.executable ρ).val)) := by
  have qbsMeas : ENNRealMeasurable envFo.space
      (fun ρ => expPos (scalar.eval (ofAtomicEnvironmentHom envFo ρ))) :=
    (SFinite.weight_measurable (Hom.comp expPos scalar.eval)).comp
      (ofAtomicEnvironment_measurable envFo)
  have eqFn : (fun ρ => ENNReal.ofReal (exp (scalar.value.eval base scalar.executable ρ).val)) =
      fun ρ => expPos (scalar.eval (ofAtomicEnvironmentHom envFo ρ)) := by
    funext ρ
    rw [expPos_apply, Density.Log.Distributions.realScalar_eval_ofAtomic envFo scalar ρ]
  rw [eqFn]
  exact qbsMeas

/-- Every pure `LogScalar` exhibit is automatically `ValueMeasurable` across
its entire first-order context. -/
@[trust_claim] theorem logScalar_valueMeasurable {ctx : Ctx}
    (envFo : FirstOrderContext ctx) (scalar : LogScalar ctx) :
    ValueMeasurable envFo (.sum .unit (.real .all)) scalar.value scalar.executable := by
  have qbsMeas : MeasurableMap envFo.space (FirstOrder.sum .unit (.real .all)).space
      (fun ρ => Ch.Meaning.Space.Comparison.toAtomic (.sum .unit (.real .all))
        (scalar.eval (ofAtomicEnvironmentHom envFo ρ))) :=
    MeasurableMap.comp (toAtomic_measurable (.sum .unit (.real .all)))
      (MeasurableMap.comp scalar.eval.toMeasurable (ofAtomicEnvironment_measurable envFo))
  have eqFn : (fun ρ => scalar.value.eval base scalar.executable ρ) =
      fun ρ => Ch.Meaning.Space.Comparison.toAtomic (.sum .unit (.real .all))
        (scalar.eval (ofAtomicEnvironmentHom envFo ρ)) := by
    funext ρ
    exact (Density.Log.Distributions.logScalar_eval_ofAtomic envFo scalar ρ).symm
  intro set hSet
  have preEq : Set.preimage (scalar.value.eval base scalar.executable) set =
      Set.preimage (fun ρ => Ch.Meaning.Space.Comparison.toAtomic (.sum .unit (.real .all))
        (scalar.eval (ofAtomicEnvironmentHom envFo ρ))) set :=
    congrArg (fun f => Set.preimage f set) eqFn
  rw [preEq]
  exact qbsMeas hSet

/-- Every pure `LogScalar` exhibit produces an `ENNRealMeasurable` density
`expLogAtom (scalar.eval ρ)` across its entire first-order context. -/
@[trust_claim] theorem logScalar_expLogAtom_measurable {ctx : Ctx}
    (envFo : FirstOrderContext ctx) (scalar : LogScalar ctx) :
    ENNRealMeasurable envFo.space
      (fun ρ => expLogAtom (scalar.value.eval base scalar.executable ρ)) := by
  have qbsMeas : ENNRealMeasurable envFo.space
      (fun ρ => expLog (scalar.eval (ofAtomicEnvironmentHom envFo ρ))) :=
    (SFinite.weight_measurable (Hom.comp expLog scalar.eval)).comp
      (ofAtomicEnvironment_measurable envFo)
  have eqFn : (fun ρ => expLogAtom (scalar.value.eval base scalar.executable ρ)) =
      fun ρ => expLog (scalar.eval (ofAtomicEnvironmentHom envFo ρ)) := by
    funext ρ
    rw [← Density.Log.Distributions.logScalar_eval_ofAtomic envFo scalar ρ]
    cases h : scalar.eval (ofAtomicEnvironmentHom envFo ρ) with
    | inl u => cases u; rfl
    | inr r =>
        change ENNReal.ofReal (exp r.val) = expLog (.inr r)
        rw [expLog_inr, expPos_apply]
  rw [eqFn]
  exact qbsMeas

/-- A general extended `LogDensityAnswer` evaluates on first-order carrier
points to `expLogAtom (exhibit(z, encode a))`. -/
@[trust_claim] theorem extLog_witness_eq_expLogAtom
    (referenceFinite : ∀ a, Measure.SFinite (reference a))
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) ty
        (lawReference result reference referenceFinite))
      program)
    (parameter : α) (value : ty.denote base) :
    Hom.apply answer.witness (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter) =
      expLogAtom (answer.exhibit.value.eval base answer.exhibit.executable
        (value, encode parameter)) := by
  rw [← answer.realization parameter (Ch.Meaning.Space.Comparison.ofAtomic result value)]
  let exh : LogScalar (ty :: context) := answer.exhibit
  have rawEq : (Ch.Meaning.Space.Comparison.ofAtomic result value,
      Exact.Encoded.lawEncoding measurable parameter) =
      ofAtomicEnvironmentHom (FirstOrderContext.cons result environment)
        (value, encode parameter) := rfl
  have atomicEq : Ch.Meaning.Space.Comparison.toAtomic (.sum .unit (.real .all))
      (exh.eval (Ch.Meaning.Space.Comparison.ofAtomic result value,
        Exact.Encoded.lawEncoding measurable parameter)) =
      exh.value.eval base exh.executable (value, encode parameter) := by
    rw [rawEq]
    exact Density.Log.Distributions.logScalar_eval_ofAtomic
      (FirstOrderContext.cons result environment) exh (value, encode parameter)
  change expLog (exh.eval (Ch.Meaning.Space.Comparison.ofAtomic result value,
      Exact.Encoded.lawEncoding measurable parameter)) = _
  rw [← atomicEq]
  cases h : exh.eval (Ch.Meaning.Space.Comparison.ofAtomic result value,
      Exact.Encoded.lawEncoding measurable parameter) with
  | inl u => cases u; rfl
  | inr r =>
      change expLog (.inr r) = ENNReal.ofReal (exp r.val)
      rw [expLog_inr, expPos_apply]

/-- A general extended `LogDensityAnswer` certifies `Measure.IsDensity` for the
first-order kernel of `program` with density `z ↦ expLogAtom (exhibit(z, encode a))`. -/
@[trust_claim] theorem extLog_isDensity
    (referenceFinite : ∀ a, Measure.SFinite (reference a))
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding measurable) ty
        (lawReference result reference referenceFinite))
      program)
    (reading : FirstOrderInterpretation environment result program) (parameter : α) :
    Measure.IsDensity (reading.kernel (encode parameter)) (reference parameter)
      (fun value => expLogAtom (answer.exhibit.value.eval base answer.exhibit.executable
        (value, encode parameter))) := by
  have eqW := firstOrder_law_of_densityWith referenceFinite answer reading parameter
  have eqFn : (fun value => Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic result value, parameter)) =
      fun value => expLogAtom (answer.exhibit.value.eval base answer.exhibit.executable
        (value, encode parameter)) :=
    funext fun value => extLog_witness_eq_expLogAtom referenceFinite answer parameter value
  exact eqW.trans (congrArg (reference parameter).withDensity eqFn)

end DensityBridge

section ExecutableSDOS

variable {context : Ctx} {Z X : Ty}

/-- Renaming pulling a value in `Z :: X :: context` into
`Z :: Z :: X :: (Z × X) :: context` at the first latent `z` (`.head`). -/
def sdosRenZ : Renaming (Z :: X :: context) (Z :: Z :: X :: (.product Z X) :: context) :=
  Renaming.lift (Renaming.skip Z (Renaming.lift (Renaming.weaken (.product Z X))))

/-- Renaming pulling a value in `Z :: X :: context` into
`Z :: Z :: X :: (Z × X) :: context` at the second latent `z'` (`.tail .head`). -/
def sdosRenZ' : Renaming (Z :: X :: context) (Z :: Z :: X :: (.product Z X) :: context) :=
  Renaming.skip Z (Renaming.lift (Renaming.lift (Renaming.weaken (.product Z X))))

private theorem renTail4_eval {a b c d : Ty} {ctx : Ctx}
    (va : a.denote base) (vb : b.denote base) (vc : c.denote base) (vd : d.denote base)
    (env : Env base ctx) :
    Renaming.eval base (fun {t} (v : Var ctx t) => Var.tail (Var.tail (Var.tail (Var.tail v))))
      (va, vb, vc, vd, env) = env := by
  induction ctx with
  | nil => rfl
  | cons hd tl ih =>
      rcases env with ⟨v, rest⟩
      exact Prod.ext rfl (ih rest)

@[trust_claim] theorem sdosRenZ_eval (z z' : Z.denote base) (x : X.denote base)
    (p : (Ty.product Z X).denote base) (env : Env base context) :
    sdosRenZ.eval base (z, z', x, p, env) = (z, x, env) :=
  Prod.ext rfl (Prod.ext rfl (renTail4_eval z z' x p env))

@[trust_claim] theorem sdosRenZ'_eval (z z' : Z.denote base) (x : X.denote base)
    (p : (Ty.product Z X).denote base) (env : Env base context) :
    sdosRenZ'.eval base (z, z', x, p, env) = (z', x, env) :=
  Prod.ext rfl (Prod.ext rfl (renTail4_eval z z' x p env))

/-- Pure log-density difference `logSlice - logProp` for strictly positive
real log-densities. -/
@[trust_claim] def sdosPosDiffVal
    (logSlice logProp : Val (Z :: X :: context) (.real .all)) :
    Val (Z :: X :: context) (.real .all) := ch% logSlice - logProp

/-- Executable single-draw log-space SDOS program for strictly positive
`RealScalar` log-densities: draws `(z, x) ← joint`, draws `z' ← proposal x`,
and returns `(logSlice(z, x) - logProp(z, x)) - (logSlice(z', x) - logProp(z', x))`.
Because `logSlice` is an unnormalized conditioned slice density `log p̃(z, x)`,
the unknown observation normalizer `log Z(x)` cancels identically at every draw. -/
@[trust_claim] def sdosPosDraw
    (joint : Code context .prob (.product Z X))
    (proposal : Code (X :: context) .prob Z)
    (logSlice logProp : Val (Z :: X :: context) (.real .all)) :
    Code context .prob (.real .all) :=
  let difference := sdosPosDiffVal logSlice logProp
  ch% do
    let sample ← joint
    let observed ← pure sample.2
    let proposed ← proposal observed
    let actual ← pure sample.1
    return difference observed actual - difference observed proposed

/-- Pure subtraction in `Unit ⊕ ℝ`, returning `inl ()` if either operand is
`inl ()` (zero density / missing support) and `inr (a - b)` when both are finite. -/
@[trust_claim] def sdosExtSubVal {ctx : Ctx}
    (left right : Val ctx (.sum .unit (.real .all))) :
    Val ctx (.sum .unit (.real .all)) :=
  ch% match left with
    | none => none
    | some x =>
      match right with
      | none => none
      | some y => some (x - y)

@[trust_claim] theorem sdosExtSubVal_pure {ctx : Ctx}
    {left right : Val ctx (.sum .unit (.real .all))}
    (hLeft : Core.Pure left) (hRight : Core.Pure right) :
    Core.Pure (sdosExtSubVal left right) := by
  have hRightW : Core.Pure (right.weaken (.real .all)) :=
    (Phrase.admitted_rename _ _).trans hRight
  simp [sdosExtSubVal, Core.Pure, Phrase.admitted, hLeft, hRightW, total_reads]

/-- Semantic counterpart of `sdosExtSubVal` on `Unit ⊕ Carrier`. -/
def subExtCarrier : Unit ⊕ Carrier → Unit ⊕ Carrier → Unit ⊕ Carrier
  | .inl (), _ => .inl ()
  | .inr _, .inl () => .inl ()
  | .inr a, .inr b => .inr (Dedekind.sub a b)

@[trust_claim] theorem sdosExtSubVal_eval {ctx : Ctx}
    {left right : Val ctx (.sum .unit (.real .all))}
    (hLeft : Core.Pure left) (hRight : Core.Pure right) (env : Env base ctx) :
    extSumToCarrier ((sdosExtSubVal left right).eval base (sdosExtSubVal_pure hLeft hRight) env) =
      subExtCarrier (extSumToCarrier (left.eval base hLeft env))
        (extSumToCarrier (right.eval base hRight env)) := by
  unfold sdosExtSubVal
  simp only [phrase_eval]
  cases hL : left.eval base hLeft env with
  | inl u => cases u; rfl
  | inr a =>
      dsimp only
      have rwEq : (right.weaken (.real .all)).eval base ((Phrase.admitted_rename _ _).trans hRight)
          (a, env) = right.eval base hRight env := by
        unfold Phrase.weaken
        rw [Phrase.eval_rename]
        exact congrArg (right.eval base hRight) (Renaming.eval_weaken base a env)
      rw [rwEq]
      cases hR : right.eval base hRight env with
      | inl u => cases u; rfl
      | inr b =>
          dsimp only
          simp only [phrase_eval, Var.get, extSumToCarrier, subExtCarrier]
          rfl

/-- Executable single-draw extended `Unit ⊕ ℝ` SDOS program for general
`LogScalar` log-densities: returns `inl ()` (`+∞`) whenever any of the four
log-density evaluations hits `inl ()` (zero density / support mismatch), and
otherwise returns `inr ((logSlice(z, x) - logProp(z, x)) - (logSlice(z', x) - logProp(z', x)))`. -/
@[trust_claim] def sdosExtDraw
    (joint : Code context .prob (.product Z X))
    (proposal : Code (X :: context) .prob Z)
    (logSlice logProp : Val (Z :: X :: context) (.sum .unit (.real .all))) :
    Code context .prob (.sum .unit (.real .all)) :=
  let difference := sdosExtSubVal logSlice logProp
  ch% do
    let sample ← joint
    let observed ← pure sample.2
    let proposed ← proposal observed
    let actual ← pure sample.1
    return sdosExtSubVal (difference observed actual) (difference observed proposed)

/-- First-order interpretation of `sdosPosDraw`. -/
@[trust_claim] theorem sdosPosDraw_firstOrder
    {environment : FirstOrderContext context} (zType : FirstOrder Z) (xType : FirstOrder X)
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    {logSlice logProp : Val (Z :: X :: context) (.real .all)}
    (hSlice : Core.Pure logSlice) (hProp : Core.Pure logProp) :
    FirstOrderInterpretation environment (.real .all)
      (sdosPosDraw joint proposal logSlice logProp) := by
  let ctxP := FirstOrderContext.cons (.product zType xType) environment
  let ctxX := FirstOrderContext.cons xType ctxP
  let ctxZ' := FirstOrderContext.cons zType ctxX
  let ctxZ := FirstOrderContext.cons zType ctxZ'
  let hPropRen : FirstOrderInterpretation ctxX zType
      (proposal.rename (Renaming.lift (Renaming.weaken (.product Z X)))) :=
    propM.rename (Renaming.lift (Renaming.weaken (.product Z X))) ctxX
  have hDiffPure : Core.Pure (sdosPosDiffVal logSlice logProp) := by
    simp [sdosPosDiffVal, Core.Pure, Phrase.admitted, hSlice, hProp]
  have hRetPure : Core.Pure (.binary .sub
      ((sdosPosDiffVal logSlice logProp).rename sdosRenZ)
      ((sdosPosDiffVal logSlice logProp).rename sdosRenZ')) := by
    have h1 : Core.Pure ((sdosPosDiffVal logSlice logProp).rename sdosRenZ) :=
      (Phrase.admitted_rename _ _).trans hDiffPure
    have h2 : Core.Pure ((sdosPosDiffVal logSlice logProp).rename sdosRenZ') :=
      (Phrase.admitted_rename _ _).trans hDiffPure
    simp [Core.Pure, Phrase.admitted, h1, h2]
  have hProjXPure : Core.Pure (.projectSecond (.var .head) : Val (.product Z X :: context) X) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  have hProjZPure : Core.Pure (.projectFirst (.var (.tail (.tail .head))) :
      Val (Z :: X :: .product Z X :: context) Z) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  let hRetX : FirstOrderInterpretation ctxP xType (.ret (.projectSecond (.var .head))) :=
    FirstOrderInterpretation.ret (e := ctxP) (o := xType) hProjXPure
  let hRetZ : FirstOrderInterpretation ctxZ' zType (.ret (.projectFirst (.var (.tail (.tail .head))))) :=
    FirstOrderInterpretation.ret (e := ctxZ') (o := zType) hProjZPure
  let hRetVal : FirstOrderInterpretation ctxZ (.real .all)
      (.ret (.binary .sub
        ((sdosPosDiffVal logSlice logProp).rename sdosRenZ)
        ((sdosPosDiffVal logSlice logProp).rename sdosRenZ'))) :=
    FirstOrderInterpretation.ret hRetPure
  exact jointM.bind (hRetX.bind (hPropRen.bind (hRetZ.bind hRetVal)))

/-- First-order interpretation of `sdosExtDraw`. -/
@[trust_claim] theorem sdosExtDraw_firstOrder
    {environment : FirstOrderContext context} (zType : FirstOrder Z) (xType : FirstOrder X)
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    {logSlice logProp : Val (Z :: X :: context) (.sum .unit (.real .all))}
    (hSlice : Core.Pure logSlice) (hProp : Core.Pure logProp) :
    FirstOrderInterpretation environment (.sum .unit (.real .all))
      (sdosExtDraw joint proposal logSlice logProp) := by
  let ctxP := FirstOrderContext.cons (.product zType xType) environment
  let ctxX := FirstOrderContext.cons xType ctxP
  let ctxZ' := FirstOrderContext.cons zType ctxX
  let ctxZ := FirstOrderContext.cons zType ctxZ'
  let hPropRen : FirstOrderInterpretation ctxX zType
      (proposal.rename (Renaming.lift (Renaming.weaken (.product Z X)))) :=
    propM.rename (Renaming.lift (Renaming.weaken (.product Z X))) ctxX
  have hDiffPure := sdosExtSubVal_pure hSlice hProp
  have h1 : Core.Pure ((sdosExtSubVal logSlice logProp).rename sdosRenZ) :=
    (Phrase.admitted_rename (sdosExtSubVal logSlice logProp) sdosRenZ).trans hDiffPure
  have h2 : Core.Pure ((sdosExtSubVal logSlice logProp).rename sdosRenZ') :=
    (Phrase.admitted_rename (sdosExtSubVal logSlice logProp) sdosRenZ').trans hDiffPure
  have hRetPure := sdosExtSubVal_pure h1 h2
  have hProjXPure : Core.Pure (.projectSecond (.var .head) : Val (.product Z X :: context) X) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  have hProjZPure : Core.Pure (.projectFirst (.var (.tail (.tail .head))) :
      Val (Z :: X :: .product Z X :: context) Z) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  let hRetX : FirstOrderInterpretation ctxP xType (.ret (.projectSecond (.var .head))) :=
    FirstOrderInterpretation.ret (e := ctxP) (o := xType) hProjXPure
  let hRetZ : FirstOrderInterpretation ctxZ' zType (.ret (.projectFirst (.var (.tail (.tail .head))))) :=
    FirstOrderInterpretation.ret (e := ctxZ') (o := zType) hProjZPure
  let hRetVal : FirstOrderInterpretation ctxZ (.sum .unit (.real .all))
      (.ret (sdosExtSubVal
        ((sdosExtSubVal logSlice logProp).rename sdosRenZ)
        ((sdosExtSubVal logSlice logProp).rename sdosRenZ'))) :=
    FirstOrderInterpretation.ret hRetPure
  exact jointM.bind (hRetX.bind (hPropRen.bind (hRetZ.bind hRetVal)))

/-- Kernel delivery of `sdosPosDraw`: equals the pushforward of the coupled
prior-predictive + proposal semiproduct `joint ⋉ proposal` by the log-ratio
difference `(logSlice(z, x) - logProp(z, x)) - (logSlice(z', x) - logProp(z', x))`. -/
@[trust_claim] theorem sdosPosDraw_delivers
    {environment : FirstOrderContext context} {zType : FirstOrder Z} {xType : FirstOrder X}
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    {logSlice logProp : Val (Z :: X :: context) (.real .all)}
    (hSlice : Core.Pure logSlice) (hProp : Core.Pure logProp)
    (env : Env base context)
    (measMap : MeasurableMap
      (Space.product (Space.product zType.space xType.space) zType.space)
      (FirstOrder.real .all).space
      (fun draw : (Z.denote base × X.denote base) × Z.denote base =>
        (⟨Dedekind.sub
          (Dedekind.sub (logSlice.eval base hSlice (draw.1.1, draw.1.2, env)).val
            (logProp.eval base hProp (draw.1.1, draw.1.2, env)).val)
          (Dedekind.sub (logSlice.eval base hSlice (draw.2, draw.1.2, env)).val
            (logProp.eval base hProp (draw.2, draw.1.2, env)).val),
          trivial⟩ : base.Refined .all))) :
    (sdosPosDraw_firstOrder zType xType jointM propM hSlice hProp).kernel env =
      ((jointM.kernel env).semiproduct
        (propM.kernel.precomp (fun p : Z.denote base × X.denote base => (p.2, env))
          (Space.pair_measurable (Space.second_measurable zType.space xType.space)
            (MeasurableMap.constant _ environment.space env)))
        (Kernel.IsSFinite.ofMarkov fun p => propM.kernel_isProbability (p.2, env))).map
        (fun draw : (Z.denote base × X.denote base) × Z.denote base =>
          (⟨Dedekind.sub
            (Dedekind.sub (logSlice.eval base hSlice (draw.1.1, draw.1.2, env)).val
              (logProp.eval base hProp (draw.1.1, draw.1.2, env)).val)
            (Dedekind.sub (logSlice.eval base hSlice (draw.2, draw.1.2, env)).val
              (logProp.eval base hProp (draw.2, draw.1.2, env)).val),
            trivial⟩ : base.Refined .all))
        measMap := by
  let ctxP := FirstOrderContext.cons (.product zType xType) environment
  let ctxX := FirstOrderContext.cons xType ctxP
  let ctxZ' := FirstOrderContext.cons zType ctxX
  let ctxZ := FirstOrderContext.cons zType ctxZ'
  let hPropRen : FirstOrderInterpretation ctxX zType
      (proposal.rename (Renaming.lift (Renaming.weaken (.product Z X)))) :=
    propM.rename (Renaming.lift (Renaming.weaken (.product Z X))) ctxX
  have hDiffPure : Core.Pure (sdosPosDiffVal logSlice logProp) := by
    simp [sdosPosDiffVal, Core.Pure, Phrase.admitted, hSlice, hProp]
  have hRetPure : Core.Pure (.binary .sub
      ((sdosPosDiffVal logSlice logProp).rename sdosRenZ)
      ((sdosPosDiffVal logSlice logProp).rename sdosRenZ')) := by
    have h1 : Core.Pure ((sdosPosDiffVal logSlice logProp).rename sdosRenZ) :=
      (Phrase.admitted_rename _ _).trans hDiffPure
    have h2 : Core.Pure ((sdosPosDiffVal logSlice logProp).rename sdosRenZ') :=
      (Phrase.admitted_rename _ _).trans hDiffPure
    simp [Core.Pure, Phrase.admitted, h1, h2]
  have hProjXPure : Core.Pure (.projectSecond (.var .head) : Val (.product Z X :: context) X) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  have hProjZPure : Core.Pure (.projectFirst (.var (.tail (.tail .head))) :
      Val (Z :: X :: .product Z X :: context) Z) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  let hRetX : FirstOrderInterpretation ctxP xType (.ret (.projectSecond (.var .head))) :=
    FirstOrderInterpretation.ret (e := ctxP) (o := xType) hProjXPure
  let hRetZ : FirstOrderInterpretation ctxZ' zType (.ret (.projectFirst (.var (.tail (.tail .head))))) :=
    FirstOrderInterpretation.ret (e := ctxZ') (o := zType) hProjZPure
  let hRetVal : FirstOrderInterpretation ctxZ (.real .all)
      (.ret (.binary .sub
        ((sdosPosDiffVal logSlice logProp).rename sdosRenZ)
        ((sdosPosDiffVal logSlice logProp).rename sdosRenZ'))) :=
    FirstOrderInterpretation.ret hRetPure
  let scoreFn : (Z.denote base × X.denote base) × Z.denote base → base.Refined .all :=
    fun draw => ⟨Dedekind.sub
      (Dedekind.sub (logSlice.eval base hSlice (draw.1.1, draw.1.2, env)).val
        (logProp.eval base hProp (draw.1.1, draw.1.2, env)).val)
      (Dedekind.sub (logSlice.eval base hSlice (draw.2, draw.1.2, env)).val
        (logProp.eval base hProp (draw.2, draw.1.2, env)).val), trivial⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply _ _ measMap hE, Measure.semiproduct_apply _ _ _ (measMap hE)]
  change (jointM.bind (hRetX.bind (hPropRen.bind (hRetZ.bind hRetVal)))).kernel env E = _
  rw [FirstOrderInterpretation.kernel_bind jointM (hRetX.bind (hPropRen.bind (hRetZ.bind hRetVal))) env,
    Measure.bind_apply _ _ hE]
  apply lintegral_congr
  intro p
  rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind hRetX (hPropRen.bind (hRetZ.bind hRetVal)) (p, env),
    FirstOrderInterpretation.kernel_ret_eval hProjXPure hRetX (p, env),
    Measure.dirac_bind _ _]
  have xEval : (Phrase.projectSecond (.var .head) : Val (.product Z X :: context) X).eval
      base hProjXPure (p, env) = p.2 := by simp only [phrase_eval, Var.get]
  rw [Kernel.precomp_apply, xEval, FirstOrderInterpretation.kernel_bind hPropRen (hRetZ.bind hRetVal) (p.2, p, env),
    FirstOrderInterpretation.kernel_rename_apply hPropRen propM (p.2, p, env),
    Renaming.eval_lift, Renaming.eval_weaken, Measure.bind_apply _ _ hE]
  have hStep : lintegral (propM.kernel (p.2, env)) (fun z' =>
        ((hRetZ.bind hRetVal).kernel.precomp (fun v => (v, p.2, p, env))
          (Space.pair_measurable (MeasurableMap.identity zType.space)
            (MeasurableMap.constant zType.space ctxX.space (p.2, p, env))) z') E) =
      lintegral (propM.kernel (p.2, env))
        (ennrealIndicator (Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E))
          (fun _ => ENNReal.one)) := by
    apply lintegral_congr
    intro z'
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind hRetZ hRetVal (z', p.2, p, env),
      FirstOrderInterpretation.kernel_ret_eval hProjZPure hRetZ (z', p.2, p, env),
      Measure.dirac_bind _ _]
    have zEval : (Phrase.projectFirst (.var (.tail (.tail .head))) :
        Val (Z :: X :: .product Z X :: context) Z).eval base hProjZPure (z', p.2, p, env) = p.1 := by
      simp only [phrase_eval, Var.get]
    rw [Kernel.precomp_apply, zEval,
      FirstOrderInterpretation.kernel_ret_eval hRetPure hRetVal (p.1, z', p.2, p, env)]
    have valEq : (Phrase.binary .sub
        ((sdosPosDiffVal logSlice logProp).rename sdosRenZ)
        ((sdosPosDiffVal logSlice logProp).rename sdosRenZ')).eval base hRetPure
          (p.1, z', p.2, p, env) = scoreFn (p, z') := by
      apply Subtype.ext
      simp only [phrase_eval, BinaryOp.eval]
      rw [Phrase.eval_rename, Phrase.eval_rename]
      dsimp only [JDen.comap]
      rw [sdosRenZ_eval, sdosRenZ'_eval]
      unfold sdosPosDiffVal scoreFn
      simp only [phrase_eval, BinaryOp.eval]
      rfl
    rw [valEq]
    classical
    by_cases hm : E (scoreFn (p, z'))
    · rw [Measure.dirac_apply_of_mem _ _ hE hm]
      unfold ennrealIndicator
      exact (ite_eq_left (show Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E) z' from hm)).symm
    · rw [Measure.dirac_apply_of_not_mem _ _ hE hm]
      unfold ennrealIndicator
      exact (ite_eq_right (show ¬ Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E) z' from hm)).symm
  refine hStep.trans ?_
  have preMeas : zType.space.Measurable
      (Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E)) :=
    (Space.pair_measurable (MeasurableMap.constant zType.space _ p)
      (MeasurableMap.identity zType.space)) (measMap hE)
  rw [lintegral_indicator _ _ preMeas, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.one_mul, Kernel.precomp_apply]

/-- Measurability of `extSumToCarrier` from `(Unit ⊕ ℝ).space` to `Unit ⊕ Carrier`. -/
@[trust_claim] theorem extSumToCarrier_measurable :
    MeasurableMap (FirstOrder.sum .unit (.real .all)).space
      (Space.sum (Space.discrete Unit) borel) extSumToCarrier := fun {_} hE => by
  have ⟨hL, hR⟩ := (Space.sum_measurable_iff (Space.discrete Unit) borel _).mp hE
  exact (Space.sum_measurable_iff (Space.discrete Unit) (realSpace .all) _).mpr
    ⟨hL, (Space.comap_measurable_iff Subtype.val borel _).mpr ⟨_, hR, rfl⟩⟩

/-- Kernel delivery of `sdosExtDraw`: equals the pushforward of `joint ⋉ proposal`
by the extended `Unit ⊕ ℝ` log-ratio difference (propagating `inl ()` on zero
density / support mismatch). -/
@[trust_claim] theorem sdosExtDraw_delivers
    {environment : FirstOrderContext context} {zType : FirstOrder Z} {xType : FirstOrder X}
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    {logSlice logProp : Val (Z :: X :: context) (.sum .unit (.real .all))}
    (hSlice : Core.Pure logSlice) (hProp : Core.Pure logProp)
    (env : Env base context)
    (measMap : MeasurableMap
      (Space.product (Space.product zType.space xType.space) zType.space)
      (Space.sum (Space.discrete Unit) borel)
      (fun draw : (Z.denote base × X.denote base) × Z.denote base =>
        subExtCarrier
          (subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (draw.1.1, draw.1.2, env)))
            (extSumToCarrier (logProp.eval base hProp (draw.1.1, draw.1.2, env))))
          (subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (draw.2, draw.1.2, env)))
            (extSumToCarrier (logProp.eval base hProp (draw.2, draw.1.2, env)))))) :
    ((sdosExtDraw_firstOrder zType xType jointM propM hSlice hProp).kernel env).map
        extSumToCarrier extSumToCarrier_measurable =
      ((jointM.kernel env).semiproduct
        (propM.kernel.precomp (fun p : Z.denote base × X.denote base => (p.2, env))
          (Space.pair_measurable (Space.second_measurable zType.space xType.space)
            (MeasurableMap.constant _ environment.space env)))
        (Kernel.IsSFinite.ofMarkov fun p => propM.kernel_isProbability (p.2, env))).map
        (fun draw : (Z.denote base × X.denote base) × Z.denote base =>
          subExtCarrier
            (subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (draw.1.1, draw.1.2, env)))
              (extSumToCarrier (logProp.eval base hProp (draw.1.1, draw.1.2, env))))
            (subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (draw.2, draw.1.2, env)))
              (extSumToCarrier (logProp.eval base hProp (draw.2, draw.1.2, env)))))
        measMap := by
  let ctxP := FirstOrderContext.cons (.product zType xType) environment
  let ctxX := FirstOrderContext.cons xType ctxP
  let ctxZ' := FirstOrderContext.cons zType ctxX
  let ctxZ := FirstOrderContext.cons zType ctxZ'
  let hPropRen : FirstOrderInterpretation ctxX zType
      (proposal.rename (Renaming.lift (Renaming.weaken (.product Z X)))) :=
    propM.rename (Renaming.lift (Renaming.weaken (.product Z X))) ctxX
  have hDiffPure := sdosExtSubVal_pure hSlice hProp
  have h1 : Core.Pure ((sdosExtSubVal logSlice logProp).rename sdosRenZ) :=
    (Phrase.admitted_rename (sdosExtSubVal logSlice logProp) sdosRenZ).trans hDiffPure
  have h2 : Core.Pure ((sdosExtSubVal logSlice logProp).rename sdosRenZ') :=
    (Phrase.admitted_rename (sdosExtSubVal logSlice logProp) sdosRenZ').trans hDiffPure
  have hRetPure := sdosExtSubVal_pure h1 h2
  have hProjXPure : Core.Pure (.projectSecond (.var .head) : Val (.product Z X :: context) X) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  have hProjZPure : Core.Pure (.projectFirst (.var (.tail (.tail .head))) :
      Val (Z :: X :: .product Z X :: context) Z) := by
    simp [Core.Pure, Phrase.admitted, zType.total, xType.total, (FirstOrder.product zType xType).total]
  let hRetX : FirstOrderInterpretation ctxP xType (.ret (.projectSecond (.var .head))) :=
    FirstOrderInterpretation.ret (e := ctxP) (o := xType) hProjXPure
  let hRetZ : FirstOrderInterpretation ctxZ' zType (.ret (.projectFirst (.var (.tail (.tail .head))))) :=
    FirstOrderInterpretation.ret (e := ctxZ') (o := zType) hProjZPure
  let hRetVal : FirstOrderInterpretation ctxZ (.sum .unit (.real .all))
      (.ret (sdosExtSubVal
        ((sdosExtSubVal logSlice logProp).rename sdosRenZ)
        ((sdosExtSubVal logSlice logProp).rename sdosRenZ'))) :=
    FirstOrderInterpretation.ret hRetPure
  let scoreFn : (Z.denote base × X.denote base) × Z.denote base → Unit ⊕ Carrier :=
    fun draw => subExtCarrier
      (subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (draw.1.1, draw.1.2, env)))
        (extSumToCarrier (logProp.eval base hProp (draw.1.1, draw.1.2, env))))
      (subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (draw.2, draw.1.2, env)))
        (extSumToCarrier (logProp.eval base hProp (draw.2, draw.1.2, env))))
  apply Measure.ext
  intro E hE
  have hE1 := extSumToCarrier_measurable hE
  rw [Measure.map_apply _ _ extSumToCarrier_measurable hE, Measure.map_apply _ _ measMap hE,
    Measure.semiproduct_apply _ _ _ (measMap hE)]
  change (jointM.bind (hRetX.bind (hPropRen.bind (hRetZ.bind hRetVal)))).kernel env
    (Set.preimage extSumToCarrier E) = _
  rw [FirstOrderInterpretation.kernel_bind jointM (hRetX.bind (hPropRen.bind (hRetZ.bind hRetVal))) env,
    Measure.bind_apply _ _ hE1]
  apply lintegral_congr
  intro p
  rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind hRetX (hPropRen.bind (hRetZ.bind hRetVal)) (p, env),
    FirstOrderInterpretation.kernel_ret_eval hProjXPure hRetX (p, env),
    Measure.dirac_bind _ _]
  have xEval : (Phrase.projectSecond (.var .head) : Val (.product Z X :: context) X).eval
      base hProjXPure (p, env) = p.2 := by simp only [phrase_eval, Var.get]
  rw [Kernel.precomp_apply, xEval, FirstOrderInterpretation.kernel_bind hPropRen (hRetZ.bind hRetVal) (p.2, p, env),
    FirstOrderInterpretation.kernel_rename_apply hPropRen propM (p.2, p, env),
    Renaming.eval_lift, Renaming.eval_weaken, Measure.bind_apply _ _ hE1]
  have hStep : lintegral (propM.kernel (p.2, env)) (fun z' =>
        ((hRetZ.bind hRetVal).kernel.precomp (fun v => (v, p.2, p, env))
          (Space.pair_measurable (MeasurableMap.identity zType.space)
            (MeasurableMap.constant zType.space ctxX.space (p.2, p, env))) z')
          (Set.preimage extSumToCarrier E)) =
      lintegral (propM.kernel (p.2, env))
        (ennrealIndicator (Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E))
          (fun _ => ENNReal.one)) := by
    apply lintegral_congr
    intro z'
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind hRetZ hRetVal (z', p.2, p, env),
      FirstOrderInterpretation.kernel_ret_eval hProjZPure hRetZ (z', p.2, p, env),
      Measure.dirac_bind _ _]
    have zEval : (Phrase.projectFirst (.var (.tail (.tail .head))) :
        Val (Z :: X :: .product Z X :: context) Z).eval base hProjZPure (z', p.2, p, env) = p.1 := by
      simp only [phrase_eval, Var.get]
    rw [Kernel.precomp_apply, zEval,
      FirstOrderInterpretation.kernel_ret_eval hRetPure hRetVal (p.1, z', p.2, p, env)]
    have valEq : extSumToCarrier ((sdosExtSubVal
        ((sdosExtSubVal logSlice logProp).rename sdosRenZ)
        ((sdosExtSubVal logSlice logProp).rename sdosRenZ')).eval base hRetPure
          (p.1, z', p.2, p, env)) = scoreFn (p, z') := by
      rw [sdosExtSubVal_eval h1 h2]
      have eq1 : extSumToCarrier (((sdosExtSubVal logSlice logProp).rename sdosRenZ).eval
          base h1 (p.1, z', p.2, p, env)) =
          subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (p.1, p.2, env)))
            (extSumToCarrier (logProp.eval base hProp (p.1, p.2, env))) := by
        rw [Phrase.eval_rename]
        dsimp only [JDen.comap]
        rw [sdosRenZ_eval]
        exact sdosExtSubVal_eval hSlice hProp (p.1, p.2, env)
      have eq2 : extSumToCarrier (((sdosExtSubVal logSlice logProp).rename sdosRenZ').eval
          base h2 (p.1, z', p.2, p, env)) =
          subExtCarrier (extSumToCarrier (logSlice.eval base hSlice (z', p.2, env)))
            (extSumToCarrier (logProp.eval base hProp (z', p.2, env))) := by
        rw [Phrase.eval_rename]
        dsimp only [JDen.comap]
        rw [sdosRenZ'_eval]
        exact sdosExtSubVal_eval hSlice hProp (z', p.2, env)
      rw [eq1, eq2]
    classical
    by_cases hm : E (scoreFn (p, z'))
    · have hm' : Set.preimage extSumToCarrier E ((sdosExtSubVal
          ((sdosExtSubVal logSlice logProp).rename sdosRenZ)
          ((sdosExtSubVal logSlice logProp).rename sdosRenZ')).eval base hRetPure
            (p.1, z', p.2, p, env)) := by
        change E _
        rwa [valEq]
      rw [Measure.dirac_apply_of_mem _ _ hE1 hm']
      unfold ennrealIndicator
      exact (ite_eq_left (show Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E) z' from hm)).symm
    · have hm' : ¬ Set.preimage extSumToCarrier E ((sdosExtSubVal
          ((sdosExtSubVal logSlice logProp).rename sdosRenZ)
          ((sdosExtSubVal logSlice logProp).rename sdosRenZ')).eval base hRetPure
            (p.1, z', p.2, p, env)) := by
        change ¬ E _
        rwa [valEq]
      rw [Measure.dirac_apply_of_not_mem _ _ hE1 hm']
      unfold ennrealIndicator
      exact (ite_eq_right (show ¬ Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E) z' from hm)).symm
  refine hStep.trans ?_
  have preMeas : zType.space.Measurable
      (Set.preimage (fun z' => (p, z')) (Set.preimage scoreFn E)) :=
    (Space.pair_measurable (MeasurableMap.constant zType.space _ p)
      (MeasurableMap.identity zType.space)) (measMap hE)
  rw [lintegral_indicator _ _ preMeas, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.one_mul, Kernel.precomp_apply]

end ExecutableSDOS

section DisintegrationJeffreys

private theorem hasRealIntegral_comap_of_map_eq {α β : Type} {spA : Space α} {spB : Space β}
    {μ : Measure spA} {ν : Measure spB} {proj : α → β} (hProj : MeasurableMap spA spB proj)
    (mapEq : μ.map proj hProj = ν) {f : β → Carrier} {v : Carrier}
    (intF : HasRealIntegral ν f v) :
    HasRealIntegral μ (fun a => f (proj a)) v := by
  obtain ⟨fMeas, posM, negM, hPos, hNeg, hVal⟩ := hasRealIntegral_iff_parts.mp intF
  have fCompMeas : MeasurableMap spA borel (fun a => f (proj a)) := MeasurableMap.comp fMeas hProj
  have posMeas : ENNRealMeasurable spB (fun b => ENNReal.ofReal (f b)) :=
    (ENNRealMeasurable.of_measurableMap (ofReal_measurable.comp fMeas).measurableMap)
  have negMeas : ENNRealMeasurable spB (fun b => ENNReal.ofReal (Dedekind.neg (f b))) :=
    (ENNRealMeasurable.of_measurableMap
      (ofReal_measurable.comp (MeasurableMap.comp neg_measurable fMeas)).measurableMap)
  refine hasRealIntegral_iff_parts.mpr ⟨fCompMeas, posM, negM, ?_, ?_, hVal⟩
  · rw [← lintegral_map μ proj hProj posMeas, mapEq]
    exact hPos
  · rw [← lintegral_map μ proj hProj negMeas, mapEq]
    exact hNeg

private theorem coupled_draw_proj_left {α β : Type} {spZ : Space α} {spX : Space β}
    (joint : Measure (Space.product spZ spX))
    (prop : Kernel spX spZ) (propProb : ∀ x, Measure.IsProbability (prop x)) :
    (joint.semiproduct (prop.precomp Prod.snd (Space.second_measurable spZ spX))
        (Kernel.IsSFinite.ofMarkov fun p => propProb p.2)).map
        (fun draw : (α × β) × α => (draw.1.2, draw.1.1))
        (Space.pair_measurable
          (MeasurableMap.comp (Space.second_measurable spZ spX) (Space.first_measurable _ spZ))
          (MeasurableMap.comp (Space.first_measurable spZ spX) (Space.first_measurable _ spZ))) =
      joint.map Prod.swap (Space.swap_measurable spZ spX) := by
  have projM : MeasurableMap (Space.product (Space.product spZ spX) spZ) (Space.product spX spZ)
      (fun draw : (α × β) × α => (draw.1.2, draw.1.1)) :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable spZ spX) (Space.first_measurable _ spZ))
      (MeasurableMap.comp (Space.first_measurable spZ spX) (Space.first_measurable _ spZ))
  apply Measure.ext
  intro E hE
  have hSwap : (joint.map Prod.swap (Space.swap_measurable spZ spX)) E =
      joint (Set.preimage Prod.swap E) :=
    Measure.map_apply _ _ (Space.swap_measurable spZ spX) hE
  rw [Measure.map_apply _ _ projM hE, hSwap,
    Measure.semiproduct_apply _ _ _ (projM hE)]
  have eqInd : (fun p : α × β => (prop p.2) (Set.preimage (fun z' => (p, z'))
        (Set.preimage (fun draw : (α × β) × α => (draw.1.2, draw.1.1)) E))) =
      ennrealIndicator (Set.preimage Prod.swap E) (fun _ => ENNReal.one) := by
    funext p
    classical
    by_cases hm : E (p.2, p.1)
    · have preUniv : Set.preimage (fun z' : α => (p, z'))
          (Set.preimage (fun draw : (α × β) × α => (draw.1.2, draw.1.1)) E) = Set.univ :=
        Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hm⟩
      rw [preUniv, (propProb p.2).univ_eq_one]
      unfold ennrealIndicator
      exact (ite_eq_left (show Set.preimage Prod.swap E p from hm)).symm
    · have preEmpty : Set.preimage (fun z' : α => (p, z'))
          (Set.preimage (fun draw : (α × β) × α => (draw.1.2, draw.1.1)) E) = Set.empty :=
        Set.ext fun _ => ⟨fun h => False.elim (hm h), False.elim⟩
      rw [preEmpty, (prop p.2).empty_apply]
      unfold ennrealIndicator
      exact (ite_eq_right (show ¬ Set.preimage Prod.swap E p from hm)).symm
  have swapPreMeas : (Space.product spZ spX).Measurable (Set.preimage Prod.swap E) :=
    Space.swap_measurable spZ spX hE
  change lintegral joint (fun p => (prop p.2) _) = _
  rw [eqInd, lintegral_indicator joint (Set.preimage Prod.swap E) swapPreMeas,
    lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]

private theorem coupled_draw_proj_right {α β : Type} {spZ : Space α} {spX : Space β}
    (joint : Measure (Space.product spZ spX))
    (prop : Kernel spX spZ) (propProb : ∀ x, Measure.IsProbability (prop x)) :
    (joint.semiproduct (prop.precomp Prod.snd (Space.second_measurable spZ spX))
        (Kernel.IsSFinite.ofMarkov fun p => propProb p.2)).map
        (fun draw : (α × β) × α => (draw.1.2, draw.2))
        (Space.pair_measurable
          (MeasurableMap.comp (Space.second_measurable spZ spX) (Space.first_measurable _ spZ))
          (Space.second_measurable _ spZ)) =
      (Measure.secondMarginal joint).semiproduct prop (Kernel.IsSFinite.ofMarkov propProb) := by
  have projM : MeasurableMap (Space.product (Space.product spZ spX) spZ) (Space.product spX spZ)
      (fun draw : (α × β) × α => (draw.1.2, draw.2)) :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable spZ spX) (Space.first_measurable _ spZ))
      (Space.second_measurable _ spZ)
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply _ _ projM hE,
    Measure.semiproduct_apply _ _ _ (projM hE),
    Measure.semiproduct_apply _ _ _ hE, Measure.secondMarginal]
  have secMeas : ENNRealMeasurable spX (fun x => prop x (Set.preimage (fun z' => (x, z')) E)) := by
    have attachEq : (fun x => prop x (Set.preimage (fun z' => (x, z')) E)) =
        fun x => (Kernel.attach prop (Kernel.IsSFinite.ofMarkov propProb) x) E := by
      funext x
      rw [Kernel.attach_apply, Measure.map_apply _ _ (Kernel.pair_left_measurable x) hE]
    rw [attachEq]
    exact (Kernel.attach prop (Kernel.IsSFinite.ofMarkov propProb)).measurable hE
  have hMap := lintegral_map joint Prod.snd (Space.second_measurable spZ spX) secMeas
  change lintegral joint _ = lintegral (joint.map Prod.snd (Space.second_measurable spZ spX)) _
  rw [hMap]
  rfl

/-- Normalized posterior kernel from a conditioned slice `slice`, defaulting to
`prop` off the normalizable set (which is `secondMarginal`-null under
`ConditionsKernel`). Requires no fallback point and guarantees mutual
absolute continuity off the normalizable set. -/
@[trust_claim] noncomputable def normalizedSliceOrProp {α β γ : Type}
    {source : Space α} {latent : Space β} {obs : Space γ}
    (slice : Kernel (Space.product source obs) latent) (a : α)
    (prop : Kernel obs latent) : Kernel obs latent :=
  let fiber : Kernel obs latent := slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)
  let massMeas : ENNRealMeasurable obs (fun x => fiber x Set.univ) := fiber.measurable latent.univ
  let normSet : Set γ := fun x => Measure.IsNormalizable (fiber x)
  have normMeas : obs.Measurable normSet := by
    have eqSet : normSet = Set.inter
        (Set.complement fun x => fiber x Set.univ = ENNReal.top)
        (Set.complement fun x => fiber x Set.univ = ENNReal.zero) := by
      funext x
      apply propext
      constructor
      · intro h
        exact ⟨ENNReal.finite_iff_ne_top.mp h.finite.univ_finite, h.nonzero⟩
      · intro h
        exact ⟨⟨ENNReal.finite_iff_ne_top.mpr h.1⟩, h.2⟩
    rw [eqSet]
    exact obs.inter
      (obs.complement (massMeas.eq_set (ENNRealMeasurable.constant obs ENNReal.top)))
      (obs.complement (massMeas.eq_set (ENNRealMeasurable.constant obs ENNReal.zero)))
  let rescaled : Kernel obs latent :=
    { toFun := fun x => Measure.smul (ENNReal.densityRatio ENNReal.one (fiber x Set.univ)) (fiber x)
      measurable := fun {region} regionMeas => by
        have step : (fun x => Measure.smul (ENNReal.densityRatio ENNReal.one (fiber x Set.univ))
            (fiber x) region) = fun x =>
            ENNReal.mul (ENNReal.densityRatio ENNReal.one (fiber x Set.univ)) (fiber x region) := by
          funext x
          exact Measure.smul_apply_measurable _ _ regionMeas
        rw [step]
        exact (ENNRealMeasurable.densityRatio (ENNRealMeasurable.constant obs ENNReal.one)
          massMeas).mul (fiber.measurable regionMeas) }
  Kernel.piecewise normSet normMeas rescaled prop

@[trust_claim] theorem normalizedSliceOrProp_of_normalizable {α β γ : Type}
    {source : Space α} {latent : Space β} {obs : Space γ}
    (slice : Kernel (Space.product source obs) latent) (a : α)
    (prop : Kernel obs latent) (x : γ) (ready : Measure.IsNormalizable (slice (a, x))) :
    normalizedSliceOrProp slice a prop x = Measure.normalize (slice (a, x)) ready := by
  unfold normalizedSliceOrProp
  rw [Kernel.piecewise_apply_of_mem _ _ _ _ x ready]
  rcases ENNReal.exists_finite_of_finite ready.finite.univ_finite with ⟨m, total⟩
  have nonzero : m ≠ NNReal.zero := fun z => ready.nonzero (total.trans (congrArg ENNReal.finite z))
  have inv : ENNReal.mul (slice (a, x) Set.univ) (ENNReal.finite (NNReal.div NNReal.one m)) =
      ENNReal.one := by
    rw [total]
    change ENNReal.finite (NNReal.mul m (NNReal.div NNReal.one m)) = ENNReal.one
    rw [NNReal.mul_div_cancel NNReal.one nonzero]
    rfl
  have ratio := ENNReal.densityRatio_mul_of_finite ready.finite.univ_finite ready.nonzero
    (ENNReal.finite (NNReal.div NNReal.one m))
  rw [inv] at ratio
  change Measure.smul (ENNReal.densityRatio ENNReal.one (slice (a, x) Set.univ)) (slice (a, x)) = _
  rw [ratio, Measure.normalize_eq_of_total_eq _ ready total]

@[trust_claim] theorem normalizedSliceOrProp_of_not_normalizable {α β γ : Type}
    {source : Space α} {latent : Space β} {obs : Space γ}
    (slice : Kernel (Space.product source obs) latent) (a : α)
    (prop : Kernel obs latent) (x : γ) (notReady : ¬ Measure.IsNormalizable (slice (a, x))) :
    normalizedSliceOrProp slice a prop x = prop x := by
  unfold normalizedSliceOrProp
  exact Kernel.piecewise_apply_of_not_mem _ _ _ _ x notReady

@[trust_claim] theorem normalizedSliceOrProp_isProbability {α β γ : Type}
    {source : Space α} {latent : Space β} {obs : Space γ}
    (slice : Kernel (Space.product source obs) latent) (a : α)
    (prop : Kernel obs latent) (propProb : ∀ x, Measure.IsProbability (prop x)) (x : γ) :
    Measure.IsProbability (normalizedSliceOrProp slice a prop x) := by
  classical
  by_cases ready : Measure.IsNormalizable (slice (a, x))
  · rw [normalizedSliceOrProp_of_normalizable slice a prop x ready]
    exact Measure.normalize_isProbability _ ready
  · rw [normalizedSliceOrProp_of_not_normalizable slice a prop x ready]
    exact propProb x

/-- Under `ConditionsKernel`, `normalizedSliceOrProp` reconstructs the swapped
joint measure as `secondMarginal (joint a) ⋉ normalizedSliceOrProp`, with no
fallback point required. -/
@[trust_claim] theorem normalizedSliceOrProp_disintegration {α β γ : Type}
    {source : Space α} {latent : Space β} {obs : Space γ}
    {joint : Kernel source (Space.product latent obs)}
    {obsRef : Kernel source obs}
    {slice : Kernel (Space.product source obs) latent}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : ConditionsKernel joint obsRef slice sliceFinite) (a : α)
    (jointFinite : Measure.IsFinite (joint a))
    (prop : Kernel obs latent) (propProb : ∀ x, Measure.IsProbability (prop x)) :
    (joint a).map Prod.swap (Space.swap_measurable latent obs) =
      (Measure.secondMarginal (joint a)).semiproduct (normalizedSliceOrProp slice a prop)
        (Kernel.IsSFinite.ofMarkov (normalizedSliceOrProp_isProbability slice a prop propProb)) := by
  let postK := normalizedSliceOrProp slice a prop
  have postProb := normalizedSliceOrProp_isProbability slice a prop propProb
  apply Measure.ext
  intro E hE
  have hMap : ((joint a).map Prod.swap (Space.swap_measurable latent obs)) E =
      (joint a) (Set.preimage Prod.swap E) := Measure.map_apply _ _ _ hE
  have hRev : Measure.reverseSemiproduct (obsRef a)
        (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a))
        (sliceFinite.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a))
        (Set.preimage Prod.swap E) =
      lintegral (obsRef a) (fun x =>
        (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a) x)
          (Set.preimage (fun z => (z, x)) (Set.preimage Prod.swap E))) :=
    Measure.reverseSemiproduct_apply _ _ _ (Space.swap_measurable latent obs hE)
  rw [hMap, Measure.semiproduct_apply _ _ _ hE, cond.secondMarginal_eq a, cond a, hRev]
  have sectMeas : ENNRealMeasurable obs (fun x => postK x (Set.preimage (fun z => (x, z)) E)) := by
    have attachEq : (fun x => postK x (Set.preimage (fun z => (x, z)) E)) =
        fun x => (Kernel.attach postK (Kernel.IsSFinite.ofMarkov postProb) x) E := by
      funext x
      rw [Kernel.attach_apply, Measure.map_apply _ _ (Kernel.pair_left_measurable x) hE]
    rw [attachEq]
    exact (Kernel.attach postK (Kernel.IsSFinite.ofMarkov postProb)).measurable hE
  have massMeas : ENNRealMeasurable obs (fun x => slice (a, x) Set.univ) :=
    (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)).measurable latent.univ
  rw [lintegral_withDensity (obsRef a) massMeas sectMeas]
  apply lintegral_congr_ae
  refine (cond.obsRef_ae_mass_finite a jointFinite).mono fun x fin => ?_
  dsimp only
  classical
  by_cases hZero : slice (a, x) Set.univ = ENNReal.zero
  · rw [hZero, ENNReal.zero_mul, Kernel.precomp_apply]
    have leZero := (slice (a, x)).mono
      (show Set.Subset (Set.preimage (fun z => (z, x)) (Set.preimage Prod.swap E)) Set.univ
        from fun _ _ => trivial)
    exact ENNReal.eq_zero_of_le_zero (hZero ▸ leZero)
  · have ready : Measure.IsNormalizable (slice (a, x)) := ⟨⟨fin⟩, hZero⟩
    change slice (a, x) (Set.preimage (fun z => (x, z)) E) = _
    rw [normalizedSliceOrProp_of_normalizable slice a prop x ready]
    have secMeas : latent.Measurable (Set.preimage (fun z => (x, z)) E) :=
      (Space.pair_measurable (MeasurableMap.constant latent obs x)
        (MeasurableMap.identity latent)) hE
    rw [← Measure.smul_apply_measurable _ _ secMeas, Measure.smul_normalize (slice (a, x)) ready]

/-- Fiberwise exact SDOS cancellation for strictly positive `RealScalar`
log-densities on any normalizable slice fiber `x`: cancels `log Z(x)`
algebraically via `jeffreys_eq_sdos_expectation` without requiring `log Z(x)`
to be integrable across observations `x`. -/
@[trust_claim] theorem sdos_fiber_posLog_exact
    {β : Type} {latSp : Space β}
    {sliceM propM refM : Measure latSp}
    (ready : Measure.IsNormalizable sliceM)
    (propProb : Measure.IsProbability propM)
    {sLog qLog : β → Carrier}
    (sMeas : ENNRealMeasurable latSp (fun z => ENNReal.ofReal (exp (sLog z))))
    (qMeas : ENNRealMeasurable latSp (fun z => ENNReal.ofReal (exp (qLog z))))
    (hSlice : Measure.IsDensity sliceM refM (fun z => ENNReal.ofReal (exp (sLog z))))
    (hProp : Measure.IsDensity propM refM (fun z => ENNReal.ofReal (exp (qLog z))))
    {e₁ e₂ : Carrier}
    (int₁ : HasRealIntegral (Measure.normalize sliceM ready)
      (fun z => Dedekind.sub (sLog z) (qLog z)) e₁)
    (int₂ : HasRealIntegral propM
      (fun z => Dedekind.sub (sLog z) (qLog z)) e₂) :
    Divergence.jeffreys (Measure.normalize sliceM ready) propM =
      ENNReal.ofReal (Dedekind.sub e₁ e₂) ∧ Dedekind.le zero (Dedekind.sub e₁ e₂) := by
  rcases ENNReal.exists_finite_of_finite ready.finite.univ_finite with ⟨Z, hZ⟩
  have ZNeZero : Z ≠ NNReal.zero := fun h0 => ready.nonzero (hZ.trans (congrArg ENNReal.finite h0))
  have ZPos : Dedekind.lt zero Z.toReal := (NNReal.zero_lt_iff_ne_zero Z).mpr ZNeZero
  let pNorm : β → ENNReal := fun z =>
    ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one Z)) (ENNReal.ofReal (exp (sLog z)))
  have pNormMeas : ENNRealMeasurable latSp pNorm :=
    (ENNRealMeasurable.constant latSp _).mul sMeas
  have hpNorm : Measure.IsDensity (Measure.normalize sliceM ready) refM pNorm := by
    rw [Measure.normalize_eq_of_total_eq sliceM ready hZ, hSlice.eq_withDensity,
      Measure.smul_withDensity refM _ sMeas]
    rfl
  have pPosEvery : ∀ z, pNorm z ≠ ENNReal.zero := by
    intro z h0
    have expPosZ : ENNReal.ofReal (exp (sLog z)) ≠ ENNReal.zero := by
      intro he
      have toR := congrArg ENNReal.toReal he
      rw [ENNReal.toReal_ofReal (exp_positive (sLog z)).1, ENNReal.toReal_zero] at toR
      exact Dedekind.lt_irrefl zero (toR ▸ exp_positive (sLog z))
    have invPos : ENNReal.finite (NNReal.div NNReal.one Z) ≠ ENNReal.zero := by
      intro hi
      have hDiv := ENNReal.finite_injective hi
      have h1 := NNReal.mul_div_cancel NNReal.one ZNeZero
      rw [hDiv, NNReal.mul_zero] at h1
      exact NNReal.one_ne_zero h1.symm
    rcases ENNReal.mul_eq_zero_iff.mp h0 with hL | hR
    · exact invPos hL
    · exact expPosZ hR
  have qPosEvery : ∀ z, ENNReal.ofReal (exp (qLog z)) ≠ ENNReal.zero := by
    intro z h0
    have toR := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_ofReal (exp_positive (qLog z)).1, ENNReal.toReal_zero] at toR
    exact Dedekind.lt_irrefl zero (toR ▸ exp_positive (qLog z))
  have hAC1 : Measure.AbsolutelyContinuous (Measure.normalize sliceM ready) propM := by
    intro E hE hQ0
    rw [hProp.eq_withDensity] at hQ0
    have hAE := (Measure.withDensity_apply_eq_zero_iff qMeas hE).mp hQ0
    rw [hpNorm.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff pNormMeas hE).mpr
    have leM : ENNReal.le (refM (Set.inter E (fun z => pNorm z ≠ ENNReal.zero)))
        (refM (Set.inter E (fun z => ENNReal.ofReal (exp (qLog z)) ≠ ENNReal.zero))) :=
      refM.mono fun z ⟨hm, _⟩ => ⟨hm, qPosEvery z⟩
    rw [hAE] at leM
    exact ENNReal.eq_zero_of_le_zero leM
  have hAC2 : Measure.AbsolutelyContinuous propM (Measure.normalize sliceM ready) := by
    intro E hE hP0
    rw [hpNorm.eq_withDensity] at hP0
    have hAE := (Measure.withDensity_apply_eq_zero_iff pNormMeas hE).mp hP0
    rw [hProp.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff qMeas hE).mpr
    have leM : ENNReal.le (refM (Set.inter E (fun z => ENNReal.ofReal (exp (qLog z)) ≠ ENNReal.zero)))
        (refM (Set.inter E (fun z => pNorm z ≠ ENNReal.zero))) :=
      refM.mono fun z ⟨hm, _⟩ => ⟨hm, pPosEvery z⟩
    rw [hAE] at leM
    exact ENNReal.eq_zero_of_le_zero leM
  have logEq : ∀ z, Dedekind.sub (Dedekind.add (logRatioReal (pNorm z)) (logIntegral Z.toReal))
      (logRatioReal (ENNReal.ofReal (exp (qLog z)))) = Dedekind.sub (sLog z) (qLog z) := by
    intro z
    have hqLog : logRatioReal (ENNReal.ofReal (exp (qLog z))) = qLog z := by
      unfold logRatioReal
      rw [ENNReal.toReal_ofReal (exp_positive (qLog z)).1, log_exp]
    have hpLog : logRatioReal (pNorm z) = Dedekind.sub (sLog z) (logIntegral Z.toReal) := by
      unfold logRatioReal pNorm
      have invNonneg : Dedekind.le zero (NNReal.div NNReal.one Z).toReal := (NNReal.div NNReal.one Z).property
      have mulEq : ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one Z)) (ENNReal.ofReal (exp (sLog z))) =
          ENNReal.ofReal (Dedekind.mul (NNReal.div NNReal.one Z).toReal (exp (sLog z))) := by
        have hFin : ENNReal.finite (NNReal.div NNReal.one Z) =
            ENNReal.ofReal (NNReal.div NNReal.one Z).toReal :=
          (ENNReal.ofReal_of_nonnegative invNonneg).symm
        rw [hFin, ofReal_mul invNonneg (exp_positive (sLog z)).1]
      rw [mulEq, ENNReal.toReal_ofReal (Dedekind.mul_nonnegative invNonneg (exp_positive (sLog z)).1)]
      have divEq : (NNReal.div NNReal.one Z).toReal = Dedekind.inverse Z.toReal := by
        have h1 : Dedekind.mul Z.toReal (NNReal.div NNReal.one Z).toReal = one := by
          rw [← NNReal.toReal_mul, NNReal.mul_div_cancel NNReal.one ZNeZero, NNReal.toReal_one]
        have zNe : Z.toReal ≠ zero := fun h0 => Dedekind.lt_irrefl zero (h0 ▸ ZPos)
        calc
          (NNReal.div NNReal.one Z).toReal
              = Dedekind.mul one (NNReal.div NNReal.one Z).toReal := (Dedekind.one_mul _).symm
          _ = Dedekind.mul (Dedekind.mul (Dedekind.inverse Z.toReal) Z.toReal)
                (NNReal.div NNReal.one Z).toReal := by
              rw [Dedekind.mul_comm (Dedekind.inverse Z.toReal) Z.toReal,
                Dedekind.mul_inverse_cancel zNe]
          _ = Dedekind.mul (Dedekind.inverse Z.toReal)
                (Dedekind.mul Z.toReal (NNReal.div NNReal.one Z).toReal) :=
              Dedekind.mul_assoc _ _ _
          _ = Dedekind.inverse Z.toReal := by rw [h1, Dedekind.mul_one]
      rw [divEq]
      have invPos : Dedekind.lt zero (Dedekind.inverse Z.toReal) := by
        rw [← divEq]
        exact (NNReal.zero_lt_iff_ne_zero _).mpr fun hi => by
          have h1 := NNReal.mul_div_cancel NNReal.one ZNeZero
          rw [hi, NNReal.mul_zero] at h1
          exact NNReal.one_ne_zero h1.symm
      rw [log_mul _ _ invPos (exp_positive (sLog z)), log_inverse Z.toReal ZPos, log_exp]
      real_grind
    rw [hpLog, hqLog]
    real_grind
  exact jeffreys_eq_sdos_expectation (Measure.normalize_isProbability sliceM ready) propProb
    pNormMeas qMeas hpNorm hProp hAC1 hAC2 (logIntegral Z.toReal) e₁ e₂
    (int₁.congr fun z => (logEq z).symm) (int₂.congr fun z => (logEq z).symm)

private theorem measure_ac_of_common_density {α : Type} {sp : Space α}
    {μ ν base : Measure sp} {p q : α → ENNReal}
    (pMeas : ENNRealMeasurable sp p) (qMeas : ENNRealMeasurable sp q)
    (hp : Measure.IsDensity μ base p) (hq : Measure.IsDensity ν base q)
    (qPosAE : μ.AE (fun z => q z ≠ ENNReal.zero)) :
    Measure.AbsolutelyContinuous μ ν := by
  intro E hE hν0
  rw [hq.eq_withDensity] at hν0
  have hBase := (Measure.withDensity_apply_eq_zero_iff qMeas hE).mp hν0
  have qZeroMeas : sp.Measurable (fun z => q z = ENNReal.zero) :=
    qMeas.eq_set (ENNRealMeasurable.constant sp ENNReal.zero)
  have hSplit : μ E = ENNReal.add (μ (Set.inter E (Set.complement fun z => q z = ENNReal.zero)))
      (μ (Set.inter E (fun z => q z = ENNReal.zero))) := by
    have part := Measure.union_disjoint μ
      (sp.inter hE (sp.complement qZeroMeas)) (sp.inter hE qZeroMeas)
      (fun z h1 h2 => h1.2 h2.2)
    have eqU : Set.union (Set.inter E (Set.complement fun z => q z = ENNReal.zero))
        (Set.inter E (fun z => q z = ENNReal.zero)) = E := by
      apply Set.ext
      intro z
      constructor
      · intro h; rcases h with h1 | h2; exact h1.1; exact h2.1
      · intro hE'
        classical
        by_cases hq0 : q z = ENNReal.zero
        · exact Or.inr ⟨hE', hq0⟩
        · exact Or.inl ⟨hE', hq0⟩
    rw [eqU] at part
    exact part
  have hPart1 : μ (Set.inter E (Set.complement fun z => q z = ENNReal.zero)) = ENNReal.zero := by
    rw [hp.eq_withDensity]
    apply (Measure.withDensity_apply_eq_zero_iff pMeas (sp.inter hE (sp.complement qZeroMeas))).mpr
    have leB : ENNReal.le
        (base (Set.inter (Set.inter E (Set.complement fun z => q z = ENNReal.zero))
          (fun z => p z ≠ ENNReal.zero)))
        (base (Set.inter E (fun z => q z ≠ ENNReal.zero))) :=
      base.mono fun z ⟨⟨he, hqne⟩, _⟩ => ⟨he, hqne⟩
    rw [hBase] at leB
    exact ENNReal.eq_zero_of_le_zero leB
  have hPart2 : μ (Set.inter E (fun z => q z = ENNReal.zero)) = ENNReal.zero := by
    have nullQ : μ (fun z => q z = ENNReal.zero) = ENNReal.zero := by
      have eqC : (fun z => q z = ENNReal.zero) = Set.complement (fun z => q z ≠ ENNReal.zero) :=
        Set.ext fun z => ⟨fun h hne => hne h, fun h => Classical.not_not.mp h⟩
      rw [eqC]
      exact qPosAE
    have leM : ENNReal.le (μ (Set.inter E (fun z => q z = ENNReal.zero)))
        (μ (fun z => q z = ENNReal.zero)) :=
      μ.mono (fun _ h => h.2)
    rw [nullQ] at leM
    exact ENNReal.eq_zero_of_le_zero leM
  rw [hSplit, hPart1, hPart2, ENNReal.add_zero]

/-- Core joint Jeffreys identity via `ConditionsKernel` disintegration and
common-base log-densities: cancels the observation-dependent normalizer
`log Z(x)` across the two directions of `jointJeffreysAgainst`, equating
`jointJeffreysAgainst joint prop` to `ENNReal.ofReal (eP - eQ)`. -/
@[trust_claim] theorem jointJeffreys_eq_sdos_of_disintegration
    {α β γ : Type} {source : Space α} {latSp : Space β} {obsSp : Space γ}
    {joint : Kernel source (Space.product latSp obsSp)}
    {obsRef : Kernel source obsSp}
    {slice : Kernel (Space.product source obsSp) latSp}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : ConditionsKernel joint obsRef slice sliceFinite)
    (a : α) (jointProb : Measure.IsProbability (joint a))
    (prop : Kernel obsSp latSp) (propProb : ∀ x, Measure.IsProbability (prop x))
    (latRef : Kernel obsSp latSp) (latRefFinite : Kernel.IsSFinite latRef)
    {sDens qDens : γ → β → ENNReal}
    (sMeas : ENNRealMeasurable (Space.product obsSp latSp) (fun p => sDens p.1 p.2))
    (qMeas : ENNRealMeasurable (Space.product obsSp latSp) (fun p => qDens p.1 p.2))
    (hSliceDens : ∀ x, Measure.IsDensity (slice (a, x)) (latRef x) (sDens x))
    (hPropDens : ∀ x, Measure.IsDensity (prop x) (latRef x) (qDens x))
    (sPosAE_Q : ((Measure.secondMarginal (joint a)).semiproduct prop
      (Kernel.IsSFinite.ofMarkov propProb)).AE (fun p => sDens p.1 p.2 ≠ ENNReal.zero))
    (qPosAE_P : ((joint a).map Prod.swap (Space.swap_measurable latSp obsSp)).AE
      (fun p => qDens p.1 p.2 ≠ ENNReal.zero))
    (sFinAE_P : ((joint a).map Prod.swap (Space.swap_measurable latSp obsSp)).AE
      (fun p => ENNReal.Finite (sDens p.1 p.2)))
    (sFinAE_Q : ((Measure.secondMarginal (joint a)).semiproduct prop
      (Kernel.IsSFinite.ofMarkov propProb)).AE (fun p => ENNReal.Finite (sDens p.1 p.2)))
    {eP eQ eLogZ : Carrier}
    (intP : HasRealIntegral ((joint a).map Prod.swap (Space.swap_measurable latSp obsSp))
      (fun p => Dedekind.sub (logRatioReal (sDens p.1 p.2)) (logRatioReal (qDens p.1 p.2))) eP)
    (intQ : HasRealIntegral ((Measure.secondMarginal (joint a)).semiproduct prop
        (Kernel.IsSFinite.ofMarkov propProb))
      (fun p => Dedekind.sub (logRatioReal (sDens p.1 p.2)) (logRatioReal (qDens p.1 p.2))) eQ)
    (intLogZ : HasRealIntegral (Measure.secondMarginal (joint a))
      (fun x => logRatioReal (slice (a, x) Set.univ)) eLogZ) :
    jointJeffreysAgainst (joint a) prop (Kernel.IsSFinite.ofMarkov propProb) =
        ENNReal.ofReal (Dedekind.sub eP eQ) ∧
      Dedekind.le zero (Dedekind.sub eP eQ) := by
  let margA := Measure.secondMarginal (joint a)
  let postK := normalizedSliceOrProp slice a prop
  have postProb := normalizedSliceOrProp_isProbability slice a prop propProb
  have margProb : Measure.IsProbability margA := by
    refine ⟨?_⟩
    rw [Measure.secondMarginal_apply _ obsSp.univ, Set.preimage_univ, jointProb.univ_eq_one]
  let P_joint := (joint a).map Prod.swap (Space.swap_measurable latSp obsSp)
  let Q_joint := margA.semiproduct prop (Kernel.IsSFinite.ofMarkov propProb)
  have pJointEq : P_joint = margA.semiproduct postK (Kernel.IsSFinite.ofMarkov postProb) :=
    normalizedSliceOrProp_disintegration cond a jointProb.to_finite prop propProb
  have pJointProb : Measure.IsProbability P_joint := by
    refine ⟨?_⟩
    have hMap : P_joint Set.univ = (joint a) (Set.preimage Prod.swap Set.univ) :=
      Measure.map_apply _ _ (Space.swap_measurable latSp obsSp) (Space.product obsSp latSp).univ
    rw [hMap, Set.preimage_univ, jointProb.univ_eq_one]
  have qJointProb : Measure.IsProbability Q_joint := by
    refine ⟨?_⟩
    rw [Measure.semiproduct_apply _ _ _ (Space.product obsSp latSp).univ]
    have oneFn : (fun x => prop x (Set.preimage (fun z => (x, z)) Set.univ)) = fun _ => ENNReal.one :=
      funext fun x => (propProb x).univ_eq_one
    rw [oneFn, lintegral_const, margProb.univ_eq_one, ENNReal.one_mul]
  let baseJoint := margA.semiproduct latRef latRefFinite
  let massFn : γ → ENNReal := fun x => slice (a, x) Set.univ
  have massMeas : ENNRealMeasurable obsSp massFn :=
    (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)).measurable latSp.univ
  let normSet : Set γ := fun x => Measure.IsNormalizable (slice (a, x))
  have normMeas : obsSp.Measurable normSet := by
    have eqSet : normSet = Set.inter
        (Set.complement fun x => massFn x = ENNReal.top)
        (Set.complement fun x => massFn x = ENNReal.zero) := by
      funext x
      apply propext
      constructor
      · intro h; exact ⟨ENNReal.finite_iff_ne_top.mp h.finite.univ_finite, h.nonzero⟩
      · intro h; exact ⟨⟨ENNReal.finite_iff_ne_top.mpr h.1⟩, h.2⟩
    rw [eqSet]
    exact obsSp.inter
      (obsSp.complement (massMeas.eq_set (ENNRealMeasurable.constant obsSp ENNReal.top)))
      (obsSp.complement (massMeas.eq_set (ENNRealMeasurable.constant obsSp ENNReal.zero)))
  let pJointDens : γ → β → ENNReal := fun x z =>
    ennrealPiecewise (Set.preimage Prod.fst normSet)
      (fun p => ENNReal.mul (ENNReal.densityRatio ENNReal.one (massFn p.1)) (sDens p.1 p.2))
      (fun p => qDens p.1 p.2) (x, z)
  have pJointDensMeas : ENNRealMeasurable (Space.product obsSp latSp)
      (fun p => pJointDens p.1 p.2) :=
    ENNRealMeasurable.piecewise ((Space.first_measurable obsSp latSp) normMeas)
      (((ENNRealMeasurable.densityRatio (ENNRealMeasurable.constant obsSp ENNReal.one)
          massMeas).comp (Space.first_measurable obsSp latSp)).mul sMeas)
      qMeas
  have postKIsDens : ∀ x, postK x = (latRef x).withDensity (pJointDens x) := by
    intro x
    classical
    by_cases ready : Measure.IsNormalizable (slice (a, x))
    · have hNorm := normalizedSliceOrProp_of_normalizable slice a prop x ready
      rcases ENNReal.exists_finite_of_finite ready.finite.univ_finite with ⟨m, hm⟩
      have mNe : m ≠ NNReal.zero := fun h0 => ready.nonzero (hm.trans (congrArg ENNReal.finite h0))
      have invEq : ENNReal.densityRatio ENNReal.one (massFn x) =
          ENNReal.finite (NNReal.div NNReal.one m) := by
        have invMul : ENNReal.mul (massFn x) (ENNReal.finite (NNReal.div NNReal.one m)) = ENNReal.one := by
          change ENNReal.mul (slice (a, x) Set.univ) _ = _
          rw [hm]
          change ENNReal.finite (NNReal.mul m (NNReal.div NNReal.one m)) = ENNReal.one
          rw [NNReal.mul_div_cancel NNReal.one mNe]
          rfl
        have hRat := ENNReal.densityRatio_mul_of_finite ready.finite.univ_finite ready.nonzero
          (ENNReal.finite (NNReal.div NNReal.one m))
        rwa [invMul] at hRat
      have sSliceMeas : ENNRealMeasurable latSp (sDens x) :=
        sMeas.comp (Kernel.pair_left_measurable x)
      have eqFn : pJointDens x = fun z =>
          ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one m)) (sDens x z) := by
        funext z
        unfold pJointDens ennrealPiecewise
        rw [ite_eq_left (show Set.preimage Prod.fst normSet (x, z) from ready)]
        dsimp only
        rw [invEq]
      rw [hNorm, Measure.normalize_eq_of_total_eq _ ready hm, (hSliceDens x).eq_withDensity,
        Measure.smul_withDensity (latRef x) _ sSliceMeas, eqFn]
    · have hNot := normalizedSliceOrProp_of_not_normalizable slice a prop x ready
      have eqFn : pJointDens x = qDens x := by
        funext z
        unfold pJointDens ennrealPiecewise
        exact ite_eq_right (show ¬ Set.preimage Prod.fst normSet (x, z) from ready)
      rw [hNot, (hPropDens x).eq_withDensity, eqFn]
  have hPJointDens : Measure.IsDensity P_joint baseJoint (fun p => pJointDens p.1 p.2) := by
    have step := Measure.semiproduct_withDensity margA latRef latRefFinite
      (ENNRealMeasurable.constant obsSp ENNReal.one) pJointDensMeas
    have margOne : margA.withDensity (fun _ => ENNReal.one) = margA := by
      apply Measure.ext
      intro E hE
      rw [Measure.withDensity_apply _ _ hE, lintegral_const, ENNReal.one_mul,
        Measure.restrict_apply_univ]
    have oneMul : (fun p : γ × β => ENNReal.mul ENNReal.one (pJointDens p.1 p.2)) =
        fun p => pJointDens p.1 p.2 := funext fun p => ENNReal.one_mul _
    rw [margOne, oneMul] at step
    rw [pJointEq]
    change margA.semiproduct postK (Kernel.IsSFinite.ofMarkov postProb) = _
    have spCongr : margA.semiproduct postK (Kernel.IsSFinite.ofMarkov postProb) =
        margA.semiproduct (latRef.withDensity latRefFinite pJointDens pJointDensMeas)
          (Kernel.IsSFinite.withDensity latRefFinite pJointDens pJointDensMeas) := by
      apply Measure.ext
      intro E hE
      rw [Measure.semiproduct_apply _ _ _ hE, Measure.semiproduct_apply _ _ _ hE]
      apply lintegral_congr
      intro x
      rw [postKIsDens x]
      rfl
    exact spCongr.trans step
  have hQJointDens : Measure.IsDensity Q_joint baseJoint (fun p => qDens p.1 p.2) := by
    have step := Measure.semiproduct_withDensity margA latRef latRefFinite
      (ENNRealMeasurable.constant obsSp ENNReal.one) qMeas
    have margOne : margA.withDensity (fun _ => ENNReal.one) = margA := by
      apply Measure.ext
      intro E hE
      rw [Measure.withDensity_apply _ _ hE, lintegral_const, ENNReal.one_mul,
        Measure.restrict_apply_univ]
    have oneMul : (fun p : γ × β => ENNReal.mul ENNReal.one (qDens p.1 p.2)) =
        fun p => qDens p.1 p.2 := funext fun p => ENNReal.one_mul _
    rw [margOne, oneMul] at step
    have spCongr : Q_joint =
        margA.semiproduct (latRef.withDensity latRefFinite qDens qMeas)
          (Kernel.IsSFinite.withDensity latRefFinite qDens qMeas) := by
      apply Measure.ext
      intro E hE
      rw [Measure.semiproduct_apply _ _ _ hE, Measure.semiproduct_apply _ _ _ hE]
      apply lintegral_congr
      intro x
      rw [(hPropDens x).eq_withDensity]
      rfl
    exact spCongr.trans step
  have fstP : P_joint.map Prod.fst (Space.first_measurable obsSp latSp) = margA := by
    apply Measure.ext
    intro E hE
    have hMap1 : (P_joint.map Prod.fst (Space.first_measurable obsSp latSp)) E =
        P_joint (Set.preimage Prod.fst E) :=
      Measure.map_apply _ _ (Space.first_measurable obsSp latSp) hE
    have hMap2 : P_joint (Set.preimage Prod.fst E) =
        (joint a) (Set.preimage Prod.swap (Set.preimage Prod.fst E)) :=
      Measure.map_apply _ _ (Space.swap_measurable latSp obsSp)
        ((Space.first_measurable obsSp latSp) hE)
    rw [hMap1, hMap2, Measure.secondMarginal_apply _ hE]
    rfl
  have fstQ : Q_joint.map Prod.fst (Space.first_measurable obsSp latSp) = margA := by
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply _ _ (Space.first_measurable obsSp latSp) hE,
      Measure.semiproduct_apply _ _ _ ((Space.first_measurable obsSp latSp) hE)]
    have eqInd : (fun x : γ => prop x (Set.preimage (fun z => (x, z)) (Set.preimage Prod.fst E))) =
        ennrealIndicator E (fun _ => ENNReal.one) := by
      funext x
      classical
      by_cases hm : E x
      · have preU : Set.preimage (fun z : β => (x, z)) (Set.preimage Prod.fst E) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hm⟩
        rw [preU, (propProb x).univ_eq_one, ennrealIndicator_of_mem hm]
      · have preE : Set.preimage (fun z : β => (x, z)) (Set.preimage Prod.fst E) = Set.empty :=
          Set.ext fun _ => ⟨fun h => False.elim (hm h), False.elim⟩
        rw [preE, (prop x).empty_apply, ennrealIndicator_of_not_mem hm]
    rw [eqInd, lintegral_indicator margA E hE, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.one_mul]
  have normAE_marg : margA.AE normSet := cond.ae_normalizable a jointProb.to_finite
  have normAE_P : P_joint.AE (fun p => normSet p.1) :=
    (Measure.ae_map_iff Prod.fst (Space.first_measurable obsSp latSp) normMeas).mp
      (by rw [fstP]; exact normAE_marg)
  have normAE_Q : Q_joint.AE (fun p => normSet p.1) :=
    (Measure.ae_map_iff Prod.fst (Space.first_measurable obsSp latSp) normMeas).mp
      (by rw [fstQ]; exact normAE_marg)
  have pPosAE_Q : Q_joint.AE (fun p => pJointDens p.1 p.2 ≠ ENNReal.zero) :=
    (normAE_Q.and sPosAE_Q).mono fun p ⟨ready, hs⟩ => by
      unfold pJointDens ennrealPiecewise
      rw [ite_eq_left (show Set.preimage Prod.fst normSet p from ready)]
      dsimp only
      rcases ENNReal.exists_finite_of_finite ready.finite.univ_finite with ⟨m, hm⟩
      have mNe : m ≠ NNReal.zero := fun h0 => ready.nonzero (hm.trans (congrArg ENNReal.finite h0))
      have invEq : ENNReal.densityRatio ENNReal.one (massFn p.1) =
          ENNReal.finite (NNReal.div NNReal.one m) := by
        have invMul : ENNReal.mul (massFn p.1) (ENNReal.finite (NNReal.div NNReal.one m)) = ENNReal.one := by
          change ENNReal.mul (slice (a, p.1) Set.univ) _ = _
          rw [hm]
          change ENNReal.finite (NNReal.mul m (NNReal.div NNReal.one m)) = ENNReal.one
          rw [NNReal.mul_div_cancel NNReal.one mNe]
          rfl
        have hRat := ENNReal.densityRatio_mul_of_finite ready.finite.univ_finite ready.nonzero
          (ENNReal.finite (NNReal.div NNReal.one m))
        rwa [invMul] at hRat
      rw [invEq]
      intro h0
      rcases ENNReal.mul_eq_zero_iff.mp h0 with hL | hR
      · have hDiv := ENNReal.finite_injective hL
        have h1 := NNReal.mul_div_cancel NNReal.one mNe
        rw [hDiv, NNReal.mul_zero] at h1
        exact NNReal.one_ne_zero h1.symm
      · exact hs hR
  have hAC1 : Measure.AbsolutelyContinuous P_joint Q_joint :=
    measure_ac_of_common_density pJointDensMeas qMeas hPJointDens hQJointDens qPosAE_P
  have hAC2 : Measure.AbsolutelyContinuous Q_joint P_joint :=
    measure_ac_of_common_density qMeas pJointDensMeas hQJointDens hPJointDens pPosAE_Q
  have sPosAE_P : P_joint.AE (fun p => sDens p.1 p.2 ≠ ENNReal.zero) := by
    have pPosP : P_joint.AE (fun p => pJointDens p.1 p.2 ≠ ENNReal.zero) := by
      have vanP : (Space.product obsSp latSp).Measurable (fun p => pJointDens p.1 p.2 = ENNReal.zero) :=
        pJointDensMeas.eq_set (ENNRealMeasurable.constant _ ENNReal.zero)
      have nullP : P_joint (fun p => pJointDens p.1 p.2 = ENNReal.zero) = ENNReal.zero := by
        rw [hPJointDens.eq_withDensity]
        apply (Measure.withDensity_apply_eq_zero_iff pJointDensMeas vanP).mpr
        have emptyEq : Set.inter (fun p : γ × β => pJointDens p.1 p.2 = ENNReal.zero)
            (fun p => pJointDens p.1 p.2 ≠ ENNReal.zero) = Set.empty :=
          Set.ext fun _ => ⟨fun h => h.2 h.1, False.elim⟩
        rw [emptyEq]
        exact baseJoint.empty_apply
      exact Measure.NullSet.mono nullP fun _ h => Classical.not_not.mp h
    exact (normAE_P.and pPosP).mono fun p ⟨ready, hp⟩ hs0 => by
      apply hp
      unfold pJointDens ennrealPiecewise
      rw [ite_eq_left (show Set.preimage Prod.fst normSet p from ready)]
      dsimp only
      rw [hs0, ENNReal.mul_zero]
  have logShiftPoint : ∀ p : γ × β, normSet p.1 → sDens p.1 p.2 ≠ ENNReal.zero →
      ENNReal.Finite (sDens p.1 p.2) →
      logRatioReal (pJointDens p.1 p.2) =
        Dedekind.sub (logRatioReal (sDens p.1 p.2)) (logRatioReal (massFn p.1)) := by
    intro p ready hsNe hsFin
    rcases ENNReal.exists_finite_of_finite ready.finite.univ_finite with ⟨m, hm⟩
    rcases ENNReal.exists_finite_of_finite hsFin with ⟨sVal, hsVal⟩
    have mNe : m ≠ NNReal.zero := fun h0 => ready.nonzero (hm.trans (congrArg ENNReal.finite h0))
    have sNe : sVal ≠ NNReal.zero := fun h0 => hsNe (hsVal.trans (congrArg ENNReal.finite h0))
    have mPos : Dedekind.lt zero m.toReal := (NNReal.zero_lt_iff_ne_zero m).mpr mNe
    have sPos : Dedekind.lt zero sVal.toReal := (NNReal.zero_lt_iff_ne_zero sVal).mpr sNe
    have invEq : ENNReal.densityRatio ENNReal.one (massFn p.1) =
        ENNReal.finite (NNReal.div NNReal.one m) := by
      have invMul : ENNReal.mul (massFn p.1) (ENNReal.finite (NNReal.div NNReal.one m)) = ENNReal.one := by
        change ENNReal.mul (slice (a, p.1) Set.univ) _ = _
        rw [hm]
        change ENNReal.finite (NNReal.mul m (NNReal.div NNReal.one m)) = ENNReal.one
        rw [NNReal.mul_div_cancel NNReal.one mNe]
        rfl
      have hRat := ENNReal.densityRatio_mul_of_finite ready.finite.univ_finite ready.nonzero
        (ENNReal.finite (NNReal.div NNReal.one m))
      rwa [invMul] at hRat
    have divEq : (NNReal.div NNReal.one m).toReal = Dedekind.inverse m.toReal := by
      have h1 : Dedekind.mul m.toReal (NNReal.div NNReal.one m).toReal = one := by
        rw [← NNReal.toReal_mul, NNReal.mul_div_cancel NNReal.one mNe, NNReal.toReal_one]
      have mRealNe : m.toReal ≠ zero := fun h0 => Dedekind.lt_irrefl zero (h0 ▸ mPos)
      calc
        (NNReal.div NNReal.one m).toReal
            = Dedekind.mul one (NNReal.div NNReal.one m).toReal := (Dedekind.one_mul _).symm
        _ = Dedekind.mul (Dedekind.mul (Dedekind.inverse m.toReal) m.toReal)
              (NNReal.div NNReal.one m).toReal := by
            rw [Dedekind.mul_comm (Dedekind.inverse m.toReal) m.toReal,
              Dedekind.mul_inverse_cancel mRealNe]
        _ = Dedekind.mul (Dedekind.inverse m.toReal)
              (Dedekind.mul m.toReal (NNReal.div NNReal.one m).toReal) := Dedekind.mul_assoc _ _ _
        _ = Dedekind.inverse m.toReal := by rw [h1, Dedekind.mul_one]
    have invPos : Dedekind.lt zero (Dedekind.inverse m.toReal) := by
      rw [← divEq]
      exact (NNReal.zero_lt_iff_ne_zero _).mpr fun hi => by
        have h1 := NNReal.mul_div_cancel NNReal.one mNe
        rw [hi, NNReal.mul_zero] at h1
        exact NNReal.one_ne_zero h1.symm
    unfold logRatioReal pJointDens ennrealPiecewise
    rw [ite_eq_left (show Set.preimage Prod.fst normSet p from ready)]
    dsimp only
    rw [invEq, hsVal]
    change logIntegral (ENNReal.finite (NNReal.mul (NNReal.div NNReal.one m) sVal)).toReal =
      Dedekind.sub (logIntegral (ENNReal.finite sVal).toReal) (logIntegral (slice (a, p.1) Set.univ).toReal)
    rw [hm, ENNReal.toReal_finite, ENNReal.toReal_finite, ENNReal.toReal_finite,
      NNReal.toReal_mul, divEq, log_mul _ _ invPos sPos, log_inverse m.toReal mPos]
    real_grind
  have intLogZ_P : HasRealIntegral P_joint (fun p => logRatioReal (massFn p.1)) eLogZ :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable obsSp latSp) fstP intLogZ
  have intLogZ_Q : HasRealIntegral Q_joint (fun p => logRatioReal (massFn p.1)) eLogZ :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable obsSp latSp) fstQ intLogZ
  have diffMeas : MeasurableMap (Space.product obsSp latSp) borel
      (fun p => Dedekind.sub (logRatioReal (pJointDens p.1 p.2)) (logRatioReal (qDens p.1 p.2))) :=
    MeasurableMap.comp sub_measurable
      (Space.pair_measurable (logRatioReal_comp_measurable pJointDensMeas)
        (logRatioReal_comp_measurable qMeas))
  have revDiffMeas : MeasurableMap (Space.product obsSp latSp) borel
      (fun p => Dedekind.sub (logRatioReal (qDens p.1 p.2)) (logRatioReal (pJointDens p.1 p.2))) :=
    MeasurableMap.comp sub_measurable
      (Space.pair_measurable (logRatioReal_comp_measurable qMeas)
        (logRatioReal_comp_measurable pJointDensMeas))
  have fwdInt : HasRealIntegral P_joint
      (fun p => Dedekind.sub (logRatioReal (pJointDens p.1 p.2)) (logRatioReal (qDens p.1 p.2)))
      (Dedekind.sub eP eLogZ) := by
    refine (intP.sub intLogZ_P).congr_ae diffMeas ?_
    exact ((normAE_P.and sPosAE_P).and sFinAE_P).mono fun p ⟨⟨ready, hsNe⟩, hsFin⟩ => by
      rw [logShiftPoint p ready hsNe hsFin]
      real_grind
  have revInt : HasRealIntegral Q_joint
      (fun p => Dedekind.sub (logRatioReal (qDens p.1 p.2)) (logRatioReal (pJointDens p.1 p.2)))
      (Dedekind.sub eLogZ eQ) := by
    refine (intLogZ_Q.sub intQ).congr_ae revDiffMeas ?_
    exact ((normAE_Q.and sPosAE_Q).and sFinAE_Q).mono fun p ⟨⟨ready, hsNe⟩, hsFin⟩ => by
      rw [logShiftPoint p ready hsNe hsFin]
      real_grind
  have ⟨kl1Eq, kl1Nonneg⟩ := kl_eq_ofReal_common_base pJointProb qJointProb
    pJointDensMeas qMeas hPJointDens hQJointDens hAC1 fwdInt
  have ⟨kl2Eq, kl2Nonneg⟩ := kl_eq_ofReal_common_base qJointProb pJointProb
    qMeas pJointDensMeas hQJointDens hPJointDens hAC2 revInt
  have cancelSum : Dedekind.add (Dedekind.sub eP eLogZ) (Dedekind.sub eLogZ eQ) =
      Dedekind.sub eP eQ := by real_grind
  refine ⟨?_, ?_⟩
  · unfold jointJeffreysAgainst Divergence.jeffreys
    change ENNReal.add (Divergence.kl P_joint Q_joint) (Divergence.kl Q_joint P_joint) = _
    rw [kl1Eq, kl2Eq, ← ENNReal.ofReal_add kl1Nonneg kl2Nonneg, cancelSum]
  · rw [← cancelSum]
    exact Dedekind.add_nonnegative kl1Nonneg kl2Nonneg

/-- Measurability of the extended environment encoding `(a, x) ↦ (x, encode a)`
into `FirstOrderContext.cons xType environment`. -/
@[trust_claim] theorem extendedEncode_measurable {α : Type} {source : Space α} {context : Ctx}
    {X : Ty} {environment : FirstOrderContext context} (xType : FirstOrder X)
    {encode : α → Env base context} (encMeas : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source xType.space)
      (FirstOrderContext.cons xType environment).space
      (fun pair : α × X.denote base => (pair.2, encode pair.1)) :=
  Space.pair_measurable (Space.second_measurable source xType.space)
    (MeasurableMap.comp encMeas (Space.first_measurable source xType.space))

/-- `jeffreysViaDisintegration` (strictly positive `RealScalar` path): given a
`ConditionsAnswer` disintegrating `joint : context ⊢ Prob (Z × X)` into
`obsRef` and `slice := cond.exhibit`, together with `PositiveLogDensityAnswer`s
for `slice` and `proposal` against a common s-finite reference kernel
`latentRef`, the executable log-space λCh program `sdosPosDraw` is **exact**
(unbiased, and therefore both `lowerBoundEReal` and `upperBoundEReal` /
`sandwichEReal`) for `jointJeffreysAgainst joint proposal`, cancelling
`log Z(x)` identically without ever computing `Z(x)`. -/
@[trust_claim] theorem jeffreysViaDisintegration_pos
    {α : Type} {source : Space α} {context : Ctx} {Z X : Ty}
    {environment : FirstOrderContext context}
    (zType : FirstOrder Z) (xType : FirstOrder X)
    {encode : α → Env base context}
    (encMeas : MeasurableMap source environment.space encode)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {latentRef : Kernel (Space.product source xType.space) zType.space}
    (latentRefSFinite : Kernel.IsSFinite latentRef)
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (cond : Core.Law.LawAnswer
      (conditionsAt (Exact.Encoded.lawEncoding encMeas) Z X
        (lawReference xType obsRef obsRefFinite))
      joint)
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (sliceM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType cond.exhibit)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    (sliceLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      cond.exhibit)
    (propLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      proposal)
    (integrable : ∀ a : α,
      ∃ eP eQ eLogZ : Carrier,
        HasRealIntegral ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space))
          (fun p => Dedekind.sub
            (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val
            (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val)
          eP ∧
        HasRealIntegral
          ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
            (propM.kernel.precomp (fun x => (x, encode a))
              (Space.pair_measurable (MeasurableMap.identity xType.space)
                (MeasurableMap.constant xType.space environment.space (encode a))))
            (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))
          (fun p => Dedekind.sub
            (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val
            (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val)
          eQ ∧
        HasRealIntegral (Measure.secondMarginal (jointM.kernel (encode a)))
          (fun x => logRatioReal (sliceM.kernel (x, encode a) Set.univ)) eLogZ) :
    let drawI := sdosPosDraw_firstOrder zType xType jointM propM sliceLog.exhibit.executable propLog.exhibit.executable
    let est : RealBoundEstimator source (FirstOrder.real .all).space :=
      ⟨drawI.kernel.precomp encode encMeas, fun _ r => r.val⟩
    let target : α → EReal := fun a => EReal.ofENNReal
      (jointJeffreysAgainst (jointM.kernel (encode a))
        (propM.kernel.precomp (fun x => (x, encode a))
          (Space.pair_measurable (MeasurableMap.identity xType.space)
            (MeasurableMap.constant xType.space environment.space (encode a))))
        (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))
    upperBoundEReal target est ∧ lowerBoundEReal target est ∧ sandwichEReal target (est, est) := by
  intro drawI est target
  have ck := ConditionsAnswer.toConditionsKernel zType xType encMeas obsRefFinite cond jointM sliceM
  let extFo := FirstOrderContext.cons zType (FirstOrderContext.cons xType environment)
  have hExact : ∀ a : α, ∃ v : Carrier,
      HasRealIntegral (est.draws a) (est.estimate a) v ∧ target a = EReal.ofReal v := by
    intro a
    obtain ⟨eP, eQ, eLogZ, intP, intQ, intLogZ⟩ := integrable a
    let propAtA : Kernel xType.space zType.space :=
      propM.kernel.precomp (fun x => (x, encode a))
        (Space.pair_measurable (MeasurableMap.identity xType.space)
          (MeasurableMap.constant xType.space environment.space (encode a)))
    have propProbA : ∀ x, Measure.IsProbability (propAtA x) := fun x =>
      propM.kernel_isProbability (x, encode a)
    let latRefA : Kernel xType.space zType.space :=
      latentRef.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)
    let sDens : X.denote base → Z.denote base → ENNReal := fun x z =>
      ENNReal.ofReal (exp (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (z, x, encode a)).val)
    let qDens : X.denote base → Z.denote base → ENNReal := fun x z =>
      ENNReal.ofReal (exp (propLog.exhibit.value.eval base propLog.exhibit.executable (z, x, encode a)).val)
    let xzToEnv : X.denote base × Z.denote base → Env base (Z :: X :: context) :=
      fun p => (p.2, p.1, encode a)
    have xzToEnvM : MeasurableMap (Space.product xType.space zType.space) extFo.space xzToEnv :=
      Space.pair_measurable (Space.second_measurable xType.space zType.space)
        (Space.pair_measurable (Space.first_measurable xType.space zType.space)
          (MeasurableMap.constant _ environment.space (encode a)))
    have sJointMeas : ENNRealMeasurable (Space.product xType.space zType.space) (fun p => sDens p.1 p.2) :=
      (realScalar_exp_measurable extFo sliceLog.exhibit).comp xzToEnvM
    have qJointMeas : ENNRealMeasurable (Space.product xType.space zType.space) (fun p => qDens p.1 p.2) :=
      (realScalar_exp_measurable extFo propLog.exhibit).comp xzToEnvM
    have sLogEq : ∀ p : X.denote base × Z.denote base,
        logRatioReal (sDens p.1 p.2) =
          (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val := by
      intro p
      unfold logRatioReal sDens
      rw [ENNReal.toReal_ofReal (exp_positive _).1, log_exp]
    have qLogEq : ∀ p : X.denote base × Z.denote base,
        logRatioReal (qDens p.1 p.2) =
          (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val := by
      intro p
      unfold logRatioReal qDens
      rw [ENNReal.toReal_ofReal (exp_positive _).1, log_exp]
    have sPosEvery : ∀ p : X.denote base × Z.denote base, sDens p.1 p.2 ≠ ENNReal.zero := by
      intro p h0
      have toR := congrArg ENNReal.toReal h0
      unfold sDens at toR
      rw [ENNReal.toReal_ofReal (exp_positive _).1, ENNReal.toReal_zero] at toR
      exact Dedekind.lt_irrefl zero (toR ▸ exp_positive _)
    have qPosEvery : ∀ p : X.denote base × Z.denote base, qDens p.1 p.2 ≠ ENNReal.zero := by
      intro p h0
      have toR := congrArg ENNReal.toReal h0
      unfold qDens at toR
      rw [ENNReal.toReal_ofReal (exp_positive _).1, ENNReal.toReal_zero] at toR
      exact Dedekind.lt_irrefl zero (toR ▸ exp_positive _)
    have ⟨jEq, jNonneg⟩ := jointJeffreys_eq_sdos_of_disintegration ck a
      (jointM.kernel_isProbability (encode a)) propAtA propProbA latRefA
      (latentRefSFinite.precomp _ _) sJointMeas qJointMeas
      (fun x => posLog_isDensity (fun p => latentRefSFinite.measure p) sliceLog sliceM (a, x))
      (fun x => posLog_isDensity (fun p => latentRefSFinite.measure p) propLog propM (a, x))
      (Measure.ae_of_forall sPosEvery)
      (Measure.ae_of_forall qPosEvery)
      (Measure.ae_of_forall fun p => ENNReal.ofReal_finite _)
      (Measure.ae_of_forall fun p => ENNReal.ofReal_finite _)
      (intP.congr fun p => by rw [sLogEq p, qLogEq p])
      (intQ.congr fun p => by rw [sLogEq p, qLogEq p])
      intLogZ
    have sLogMeas : MeasurableMap (Space.product xType.space zType.space) borel
        (fun p : X.denote base × Z.denote base =>
          (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val) := by
      have eqFn : (fun p : X.denote base × Z.denote base =>
            (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val) =
          fun p => logRatioReal (sDens p.1 p.2) := funext fun p => (sLogEq p).symm
      intro S hS
      have preEq : Set.preimage (fun p : X.denote base × Z.denote base =>
            (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val) S =
          Set.preimage (fun p : X.denote base × Z.denote base => logRatioReal (sDens p.1 p.2)) S :=
        congrArg (fun f => Set.preimage f S) eqFn
      rw [preEq]
      exact logRatioReal_comp_measurable sJointMeas hS
    have qLogMeas : MeasurableMap (Space.product xType.space zType.space) borel
        (fun p : X.denote base × Z.denote base =>
          (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val) := by
      have eqFn : (fun p : X.denote base × Z.denote base =>
            (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val) =
          fun p => logRatioReal (qDens p.1 p.2) := funext fun p => (qLogEq p).symm
      intro S hS
      have preEq : Set.preimage (fun p : X.denote base × Z.denote base =>
            (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val) S =
          Set.preimage (fun p : X.denote base × Z.denote base => logRatioReal (qDens p.1 p.2)) S :=
        congrArg (fun f => Set.preimage f S) eqFn
      rw [preEq]
      exact logRatioReal_comp_measurable qJointMeas hS
    let diffFnXZ : X.denote base × Z.denote base → Carrier := fun p =>
      Dedekind.sub
        (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val
        (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val
    have diffMeasXZ : MeasurableMap (Space.product xType.space zType.space) borel diffFnXZ :=
      MeasurableMap.comp sub_measurable (Space.pair_measurable sLogMeas qLogMeas)
    let projL : (Z.denote base × X.denote base) × Z.denote base → X.denote base × Z.denote base :=
      fun draw => (draw.1.2, draw.1.1)
    let projR : (Z.denote base × X.denote base) × Z.denote base → X.denote base × Z.denote base :=
      fun draw => (draw.1.2, draw.2)
    have projLMeas : MeasurableMap
        (Space.product (Space.product zType.space xType.space) zType.space)
        (Space.product xType.space zType.space) projL :=
      Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable zType.space xType.space)
          (Space.first_measurable _ zType.space))
        (MeasurableMap.comp (Space.first_measurable zType.space xType.space)
          (Space.first_measurable _ zType.space))
    have projRMeas : MeasurableMap
        (Space.product (Space.product zType.space xType.space) zType.space)
        (Space.product xType.space zType.space) projR :=
      Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable zType.space xType.space)
          (Space.first_measurable _ zType.space))
        (Space.second_measurable _ zType.space)
    have scoreMeas : MeasurableMap
        (Space.product (Space.product zType.space xType.space) zType.space)
        (FirstOrder.real .all).space
        (fun draw : (Z.denote base × X.denote base) × Z.denote base =>
          (⟨Dedekind.sub
            (Dedekind.sub
              (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (draw.1.1, draw.1.2, encode a)).val
              (propLog.exhibit.value.eval base propLog.exhibit.executable (draw.1.1, draw.1.2, encode a)).val)
            (Dedekind.sub
              (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (draw.2, draw.1.2, encode a)).val
              (propLog.exhibit.value.eval base propLog.exhibit.executable (draw.2, draw.1.2, encode a)).val),
            trivial⟩ : base.Refined .all)) := by
      intro E hE
      obtain ⟨T, hT, hEq⟩ := (Space.comap_measurable_iff Subtype.val borel E).mp hE
      have preEq : Set.preimage
          (fun draw : (Z.denote base × X.denote base) × Z.denote base =>
            (⟨Dedekind.sub
              (Dedekind.sub
                (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (draw.1.1, draw.1.2, encode a)).val
                (propLog.exhibit.value.eval base propLog.exhibit.executable (draw.1.1, draw.1.2, encode a)).val)
              (Dedekind.sub
                (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (draw.2, draw.1.2, encode a)).val
                (propLog.exhibit.value.eval base propLog.exhibit.executable (draw.2, draw.1.2, encode a)).val),
              trivial⟩ : base.Refined .all)) E =
          Set.preimage (fun draw => Dedekind.sub (diffFnXZ (projL draw)) (diffFnXZ (projR draw))) T := by
        rw [hEq]; rfl
      rw [preEq]
      exact (MeasurableMap.comp sub_measurable
        (Space.pair_measurable (MeasurableMap.comp diffMeasXZ projLMeas)
          (MeasurableMap.comp diffMeasXZ projRMeas))) hT
    have intL := hasRealIntegral_comap_of_map_eq projLMeas
      (coupled_draw_proj_left (jointM.kernel (encode a)) propAtA propProbA) intP
    have intR := hasRealIntegral_comap_of_map_eq projRMeas
      (coupled_draw_proj_right (jointM.kernel (encode a)) propAtA propProbA) intQ
    have intDiff := intL.sub intR
    have deliv := sdosPosDraw_delivers jointM propM sliceLog.exhibit.executable
      propLog.exhibit.executable (encode a) scoreMeas
    have intEst : HasRealIntegral (est.draws a) (est.estimate a) (Dedekind.sub eP eQ) := by
      change HasRealIntegral (drawI.kernel (encode a)) (fun r => r.val) (Dedekind.sub eP eQ)
      rw [deliv]
      exact HasRealIntegral.map scoreMeas (Space.comap_map Subtype.val borel) intDiff
    refine ⟨Dedekind.sub eP eQ, intEst, ?_⟩
    change EReal.ofENNReal (jointJeffreysAgainst ((jointM.kernel.precomp encode encMeas) a)
        propAtA (Kernel.IsSFinite.ofMarkov propProbA)) = EReal.ofReal (Dedekind.sub eP eQ)
    rw [jEq, ereal_ofENNReal_ofReal jNonneg]
  have hUpper : upperBoundEReal target est := fun a => by
    obtain ⟨v, hi, hEq⟩ := hExact a
    exact ⟨v, hi, by rw [hEq]; exact EReal.le_refl _⟩
  have hLower : lowerBoundEReal target est := fun a => by
    obtain ⟨v, hi, hEq⟩ := hExact a
    exact ⟨v, hi, by rw [hEq]; exact EReal.le_refl _⟩
  exact ⟨hUpper, hLower, ⟨hLower, hUpper⟩⟩

/-- Certified `Core.Law.LawAnswer` delivering the single-draw log-space
`sdosPosDraw` as an `UpperBoundEReal` (and via `jeffreysViaDisintegration_pos`,
exact unbiased estimator) on `expectedJeffreysRequest`, cancelling `log Z(x)`
identically via `ConditionsAnswer` + `PositiveLogDensityAnswer`. -/
@[trust_claim] noncomputable def jeffreysViaDisintegration_pos_answer
    {α : Type} {source : Space α} {context : Ctx} {Z X : Ty}
    {environment : FirstOrderContext context}
    (zType : FirstOrder Z) (xType : FirstOrder X)
    {encode : α → Env base context}
    (encMeas : MeasurableMap source environment.space encode)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {latentRef : Kernel (Space.product source xType.space) zType.space}
    (latentRefSFinite : Kernel.IsSFinite latentRef)
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (cond : Core.Law.LawAnswer
      (conditionsAt (Exact.Encoded.lawEncoding encMeas) Z X
        (lawReference xType obsRef obsRefFinite))
      joint)
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (sliceM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType cond.exhibit)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    (sliceLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      cond.exhibit)
    (propLog : Core.Law.LawAnswer
      (positiveLogDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      proposal)
    (integrable : ∀ a : α,
      ∃ eP eQ eLogZ : Carrier,
        HasRealIntegral ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space))
          (fun p => Dedekind.sub
            (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val
            (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val)
          eP ∧
        HasRealIntegral
          ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
            (propM.kernel.precomp (fun x => (x, encode a))
              (Space.pair_measurable (MeasurableMap.identity xType.space)
                (MeasurableMap.constant xType.space environment.space (encode a))))
            (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))
          (fun p => Dedekind.sub
            (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a)).val
            (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a)).val)
          eQ ∧
        HasRealIntegral (Measure.secondMarginal (jointM.kernel (encode a)))
          (fun x => logRatioReal (sliceM.kernel (x, encode a) Set.univ)) eLogZ) :
    Core.Law.LawAnswer
      ((UpperBoundEReal[churchRealBoundFamily source environment (.real .all) encode encMeas]
        (expectedJeffreysRequest
          ({ Exhibit := α → EReal, realizes := Eq })
          (fun a => propM.kernel.precomp (fun x => (x, encode a))
            (Space.pair_measurable (MeasurableMap.identity xType.space)
              (MeasurableMap.constant xType.space environment.space (encode a))))
          (fun a => Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))).pullback
        (familyView source environment (.product zType xType) encode encMeas))
      joint where
  exhibit :=
    { draws := sdosPosDraw joint proposal sliceLog.exhibit.value propLog.exhibit.value
      estimate :=
        { value := .var .head
          evidence := ⟨rfl, ValueMeasurable.var
            (FirstOrderContext.cons (.real .all) environment) .head⟩ } }
  holds := by
    let drawI := sdosPosDraw_firstOrder zType xType jointM propM sliceLog.exhibit.executable propLog.exhibit.executable
    refine ⟨_, ⟨drawI.kernel.precomp encode encMeas, fun _ r => r.val⟩,
      ⟨jointM.safe, rfl⟩, ?_,
      ⟨⟨drawI, Kernel.ext fun _ => rfl⟩,
        fun _ _ => by
          change ((Val.var .head : Val (.real .all :: context) (.real .all)).eval base rfl _).val = _
          simp only [phrase_eval, Var.get]⟩⟩
    rw [Core.Request.pullback_sat, familyView_meaning source environment (.product zType xType) encode encMeas jointM]
    refine ⟨fun a => EReal.ofENNReal
        (jointJeffreysAgainst (jointM.kernel (encode a))
          (propM.kernel.precomp (fun x => (x, encode a))
            (Space.pair_measurable (MeasurableMap.identity xType.space)
              (MeasurableMap.constant xType.space environment.space (encode a))))
          (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a))),
      fun _ => rfl,
      (jeffreysViaDisintegration_pos zType xType encMeas obsRefFinite latentRefSFinite
        cond jointM sliceM propM sliceLog propLog integrable).1⟩

/-- `jeffreysViaDisintegration` (general extended `Unit ⊕ ℝ` `LogDensityAnswer`
path): unconditionally certifies `sdosExtDraw` as an `upperBoundExt` on
`jointJeffreysAgainst` without support-agreement premises. Whenever zero-density
/ support mismatch occurs with positive probability under `joint ⋉ proposal`,
`sdosExtDraw` emits `inl ()` with positive probability (`upperExtendedIntegral = +∞`,
never clipping to `0`); whenever all four log-density evaluations are finite a.e.,
it reduces to the exact normalizer-cancelling SDOS expectation. -/
@[trust_claim] theorem jeffreysViaDisintegration_ext
    {α : Type} {source : Space α} {context : Ctx} {Z X : Ty}
    {environment : FirstOrderContext context}
    (zType : FirstOrder Z) (xType : FirstOrder X)
    {encode : α → Env base context}
    (encMeas : MeasurableMap source environment.space encode)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {latentRef : Kernel (Space.product source xType.space) zType.space}
    (latentRefSFinite : Kernel.IsSFinite latentRef)
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (cond : Core.Law.LawAnswer
      (conditionsAt (Exact.Encoded.lawEncoding encMeas) Z X
        (lawReference xType obsRef obsRefFinite))
      joint)
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (sliceM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType cond.exhibit)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    (sliceLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      cond.exhibit)
    (propLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      proposal)
    (integrableWhenSupported : ∀ a : α,
      ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space)).AE
        (fun p => expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero ∧
          expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero) →
      ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
        (propM.kernel.precomp (fun x => (x, encode a))
          (Space.pair_measurable (MeasurableMap.identity xType.space)
            (MeasurableMap.constant xType.space environment.space (encode a))))
        (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a))).AE
        (fun p => expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero ∧
          expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero) →
      ∃ eP eQ eLogZ : Carrier,
        HasRealIntegral ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space))
          (fun p => Dedekind.sub
            (logRatioReal (expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
              (p.2, p.1, encode a))))
            (logRatioReal (expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
              (p.2, p.1, encode a)))))
          eP ∧
        HasRealIntegral
          ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
            (propM.kernel.precomp (fun x => (x, encode a))
              (Space.pair_measurable (MeasurableMap.identity xType.space)
                (MeasurableMap.constant xType.space environment.space (encode a))))
            (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))
          (fun p => Dedekind.sub
            (logRatioReal (expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
              (p.2, p.1, encode a))))
            (logRatioReal (expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
              (p.2, p.1, encode a)))))
          eQ ∧
        HasRealIntegral (Measure.secondMarginal (jointM.kernel (encode a)))
          (fun x => logRatioReal (sliceM.kernel (x, encode a) Set.univ)) eLogZ) :
    let drawI := sdosExtDraw_firstOrder zType xType jointM propM sliceLog.exhibit.executable propLog.exhibit.executable
    upperBoundExt
      (fun a => EReal.ofENNReal
        (jointJeffreysAgainst (jointM.kernel (encode a))
          (propM.kernel.precomp (fun x => (x, encode a))
            (Space.pair_measurable (MeasurableMap.identity xType.space)
              (MeasurableMap.constant xType.space environment.space (encode a))))
          (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a))))
      ⟨drawI.kernel.precomp encode encMeas, fun _ v => extSumToCarrier v⟩ := by
  intro drawI a
  have ck := ConditionsAnswer.toConditionsKernel zType xType encMeas obsRefFinite cond jointM sliceM
  let extFo := FirstOrderContext.cons zType (FirstOrderContext.cons xType environment)
  have sliceMeas : ValueMeasurable extFo (.sum .unit (.real .all))
      sliceLog.exhibit.value sliceLog.exhibit.executable :=
    logScalar_valueMeasurable extFo sliceLog.exhibit
  have propMeas : ValueMeasurable extFo (.sum .unit (.real .all))
      propLog.exhibit.value propLog.exhibit.executable :=
    logScalar_valueMeasurable extFo propLog.exhibit
  let propAtA : Kernel xType.space zType.space :=
    propM.kernel.precomp (fun x => (x, encode a))
      (Space.pair_measurable (MeasurableMap.identity xType.space)
        (MeasurableMap.constant xType.space environment.space (encode a)))
  have propProbA : ∀ x, Measure.IsProbability (propAtA x) := fun x =>
    propM.kernel_isProbability (x, encode a)
  let drawSp := Space.product (Space.product zType.space xType.space) zType.space
  let drawM := (jointM.kernel (encode a)).semiproduct
    (propM.kernel.precomp (fun p : Z.denote base × X.denote base => (p.2, encode a))
      (Space.pair_measurable (Space.second_measurable zType.space xType.space)
        (MeasurableMap.constant _ environment.space (encode a))))
    (Kernel.IsSFinite.ofMarkov fun p => propM.kernel_isProbability (p.2, encode a))
  have subExtMeas : MeasurableMap
      (Space.product (Space.sum (Space.discrete Unit) borel) (Space.sum (Space.discrete Unit) borel))
      (Space.sum (Space.discrete Unit) borel) (fun p => subExtCarrier p.1 p.2) := by
    intro E hE
    have ⟨_, hR⟩ := (Space.sum_measurable_iff (Space.discrete Unit) borel E).mp hE
    let spSum := Space.sum (Space.discrete Unit) borel
    let inlSet : Set (Unit ⊕ Carrier) := fun v => v = .inl ()
    have inlM : spSum.Measurable inlSet := by
      refine (Space.sum_measurable_iff (Space.discrete Unit) borel inlSet).mpr ⟨trivial, ?_⟩
      have eqEmpty : Set.preimage Sum.inr inlSet = Set.empty :=
        Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
      rw [eqEmpty]
      exact borel.empty
    let payloadS : Unit ⊕ Carrier → Carrier := sumPayload
    have payM : MeasurableMap spSum borel payloadS := fun {S} hS => by
      refine (Space.sum_measurable_iff (Space.discrete Unit) borel _).mpr ⟨trivial, ?_⟩
      exact hS
    let bothInr : Set ((Unit ⊕ Carrier) × (Unit ⊕ Carrier)) :=
      Set.inter (Set.preimage Prod.fst (Set.complement inlSet))
        (Set.preimage Prod.snd (Set.complement inlSet))
    have bothInrM : (Space.product spSum spSum).Measurable bothInr :=
      (Space.product spSum spSum).inter
        (Space.first_measurable spSum spSum (spSum.complement inlM))
        (Space.second_measurable spSum spSum (spSum.complement inlM))
    have inrBranchM : (Space.product spSum spSum).Measurable
        (Set.inter bothInr (Set.preimage
          (fun p : (Unit ⊕ Carrier) × (Unit ⊕ Carrier) => Dedekind.sub (payloadS p.1) (payloadS p.2))
          (Set.preimage Sum.inr E))) :=
      (Space.product spSum spSum).inter bothInrM
        ((MeasurableMap.comp sub_measurable
          (Space.pair_measurable (MeasurableMap.comp payM (Space.first_measurable spSum spSum))
            (MeasurableMap.comp payM (Space.second_measurable spSum spSum)))) hR)
    classical
    by_cases hU : E (.inl ())
    · have eqPre : Set.preimage (fun p : (Unit ⊕ Carrier) × (Unit ⊕ Carrier) => subExtCarrier p.1 p.2) E =
          Set.union (Set.complement bothInr)
            (Set.inter bothInr (Set.preimage
              (fun p => Dedekind.sub (payloadS p.1) (payloadS p.2)) (Set.preimage Sum.inr E))) := by
        apply Set.ext
        intro ⟨u, v⟩
        cases u with
        | inl x =>
            cases x
            refine ⟨fun _ => Or.inl fun h => h.1 rfl, fun _ => hU⟩
        | inr a' =>
            cases v with
            | inl y =>
                cases y
                refine ⟨fun _ => Or.inl fun h => h.2 rfl, fun _ => hU⟩
            | inr b' =>
                constructor
                · intro h; exact Or.inr ⟨⟨fun c => (by cases c), fun c => (by cases c)⟩, h⟩
                · intro h
                  rcases h with hNot | ⟨_, hIn⟩
                  · exact False.elim (hNot ⟨fun c => (by cases c), fun c => (by cases c)⟩)
                  · exact hIn
      rw [eqPre]
      exact (Space.product spSum spSum).union ((Space.product spSum spSum).complement bothInrM) inrBranchM
    · have eqPre : Set.preimage (fun p : (Unit ⊕ Carrier) × (Unit ⊕ Carrier) => subExtCarrier p.1 p.2) E =
          Set.inter bothInr (Set.preimage
            (fun p => Dedekind.sub (payloadS p.1) (payloadS p.2)) (Set.preimage Sum.inr E)) := by
        apply Set.ext
        intro ⟨u, v⟩
        cases u with
        | inl x =>
            cases x
            exact ⟨fun h => False.elim (hU h), fun h => False.elim (h.1.1 rfl)⟩
        | inr a' =>
            cases v with
            | inl y =>
                cases y
                exact ⟨fun h => False.elim (hU h), fun h => False.elim (h.1.2 rfl)⟩
            | inr b' =>
                exact ⟨fun h => ⟨⟨fun c => (by cases c), fun c => (by cases c)⟩, h⟩, fun h => h.2⟩
      rw [eqPre]
      exact inrBranchM
  let xzToEnv : X.denote base × Z.denote base → Env base (Z :: X :: context) :=
    fun p => (p.2, p.1, encode a)
  have xzToEnvM : MeasurableMap (Space.product xType.space zType.space) extFo.space xzToEnv :=
    Space.pair_measurable (Space.second_measurable xType.space zType.space)
      (Space.pair_measurable (Space.first_measurable xType.space zType.space)
        (MeasurableMap.constant _ environment.space (encode a)))
  let sliceExtAt : X.denote base × Z.denote base → Unit ⊕ Carrier := fun p =>
    extSumToCarrier (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a))
  let propExtAt : X.denote base × Z.denote base → Unit ⊕ Carrier := fun p =>
    extSumToCarrier (propLog.exhibit.value.eval base propLog.exhibit.executable (p.2, p.1, encode a))
  have sliceExtM : MeasurableMap (Space.product xType.space zType.space)
      (Space.sum (Space.discrete Unit) borel) sliceExtAt :=
    MeasurableMap.comp extSumToCarrier_measurable (MeasurableMap.comp sliceMeas xzToEnvM)
  have propExtM : MeasurableMap (Space.product xType.space zType.space)
      (Space.sum (Space.discrete Unit) borel) propExtAt :=
    MeasurableMap.comp extSumToCarrier_measurable (MeasurableMap.comp propMeas xzToEnvM)
  let diffExtXZ : X.denote base × Z.denote base → Unit ⊕ Carrier := fun p =>
    subExtCarrier (sliceExtAt p) (propExtAt p)
  have diffExtXZM : MeasurableMap (Space.product xType.space zType.space)
      (Space.sum (Space.discrete Unit) borel) diffExtXZ :=
    MeasurableMap.comp subExtMeas (Space.pair_measurable sliceExtM propExtM)
  let projL : (Z.denote base × X.denote base) × Z.denote base → X.denote base × Z.denote base :=
    fun draw => (draw.1.2, draw.1.1)
  let projR : (Z.denote base × X.denote base) × Z.denote base → X.denote base × Z.denote base :=
    fun draw => (draw.1.2, draw.2)
  have projLMeas : MeasurableMap drawSp (Space.product xType.space zType.space) projL :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable zType.space xType.space)
        (Space.first_measurable _ zType.space))
      (MeasurableMap.comp (Space.first_measurable zType.space xType.space)
        (Space.first_measurable _ zType.space))
  have projRMeas : MeasurableMap drawSp (Space.product xType.space zType.space) projR :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable zType.space xType.space)
        (Space.first_measurable _ zType.space))
      (Space.second_measurable _ zType.space)
  let scoreExt : (Z.denote base × X.denote base) × Z.denote base → Unit ⊕ Carrier := fun draw =>
    subExtCarrier (diffExtXZ (projL draw)) (diffExtXZ (projR draw))
  have scoreExtM : MeasurableMap drawSp (Space.sum (Space.discrete Unit) borel) scoreExt :=
    MeasurableMap.comp subExtMeas
      (Space.pair_measurable (MeasurableMap.comp diffExtXZM projLMeas)
        (MeasurableMap.comp diffExtXZM projRMeas))
  have deliv := sdosExtDraw_delivers jointM propM sliceLog.exhibit.executable
    propLog.exhibit.executable (encode a) scoreExtM
  have inlMeasC : (Space.sum (Space.discrete Unit) borel).Measurable (fun v : Unit ⊕ Carrier => v = .inl ()) := by
    refine (Space.sum_measurable_iff (Space.discrete Unit) borel _).mpr ⟨trivial, ?_⟩
    have eqEmpty : Set.preimage Sum.inr (fun v : Unit ⊕ Carrier => v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    rw [eqEmpty]
    exact borel.empty
  classical
  by_cases hPosInl : (drawI.kernel (encode a)) (fun v => extSumToCarrier v = .inl ()) ≠ ENNReal.zero
  · refine ⟨EReal.top, upperExtendedIntegral_top_of_pos_inl hPosInl, ?_⟩
    dsimp only [EReal.le]
    cases EReal.ofENNReal _ <;> exact True.intro
  · have hZeroInl : (drawI.kernel (encode a)) (fun v => extSumToCarrier v = .inl ()) = ENNReal.zero :=
      Classical.not_not.mp hPosInl
    have drawInlZero : drawM (fun draw => scoreExt draw = .inl ()) = ENNReal.zero := by
      have eqM := congrArg (fun m => m (fun v : Unit ⊕ Carrier => v = .inl ())) deliv
      rw [Measure.map_apply _ _ extSumToCarrier_measurable inlMeasC,
        Measure.map_apply _ _ scoreExtM inlMeasC] at eqM
      exact eqM.symm.trans hZeroInl
    have drawNotInlAE : drawM.AE (fun draw => scoreExt draw ≠ .inl ()) :=
      Measure.NullSet.mono drawInlZero fun _ h => Classical.not_not.mp h
    have atomNeZeroIff : ∀ v : (Ty.sum .unit (.real .all)).denote base,
        extSumToCarrier v ≠ .inl () ↔ expLogAtom v ≠ ENNReal.zero := by
      intro v
      cases v with
      | inl u => cases u; exact ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
      | inr r =>
          refine ⟨fun _ h0 => ?_, fun _ h => by cases h⟩
          have toR := congrArg ENNReal.toReal h0
          unfold expLogAtom at toR
          rw [ENNReal.toReal_ofReal (exp_positive r.val).1, ENNReal.toReal_zero] at toR
          exact Dedekind.lt_irrefl zero (toR ▸ exp_positive r.val)
    have atomInrLog : ∀ v : (Ty.sum .unit (.real .all)).denote base,
        extSumToCarrier v ≠ .inl () →
        sumPayload (extSumToCarrier v) = logRatioReal (expLogAtom v) := by
      intro v hv
      cases v with
      | inl u => cases u; exact False.elim (hv rfl)
      | inr r =>
          unfold extSumToCarrier sumPayload logRatioReal expLogAtom
          rw [ENNReal.toReal_ofReal (exp_positive r.val).1, log_exp]
    have subNotInl : ∀ a' b' : Unit ⊕ Carrier,
        subExtCarrier a' b' ≠ .inl () → a' ≠ .inl () ∧ b' ≠ .inl () := by
      intro a' b' h
      cases a' with
      | inl u => cases u; exact False.elim (h rfl)
      | inr x =>
          cases b' with
          | inl u => cases u; exact False.elim (h rfl)
          | inr y => exact ⟨fun c => (by cases c), fun c => (by cases c)⟩
    have projLAE : ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space)).AE
        (fun p => expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero ∧
          expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero) := by
      have goodSetM : (Space.product xType.space zType.space).Measurable
          (fun p => sliceExtAt p ≠ .inl () ∧ propExtAt p ≠ .inl ()) :=
        (Space.product xType.space zType.space).inter
          (sliceExtM ((Space.sum (Space.discrete Unit) borel).complement inlMeasC))
          (propExtM ((Space.sum (Space.discrete Unit) borel).complement inlMeasC))
      have hAE : ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space)).AE
          (fun p => sliceExtAt p ≠ .inl () ∧ propExtAt p ≠ .inl ()) := by
        rw [← coupled_draw_proj_left (jointM.kernel (encode a)) propAtA propProbA]
        refine (Measure.ae_map_iff projL projLMeas goodSetM).mpr ?_
        exact drawNotInlAE.mono fun draw h => subNotInl _ _ (subNotInl _ _ h).1
      exact hAE.mono fun p ⟨h1, h2⟩ => ⟨(atomNeZeroIff _).mp h1, (atomNeZeroIff _).mp h2⟩
    have projRAE : ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
        propAtA (Kernel.IsSFinite.ofMarkov propProbA)).AE
        (fun p => expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero ∧
          expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero) := by
      have goodSetM : (Space.product xType.space zType.space).Measurable
          (fun p => sliceExtAt p ≠ .inl () ∧ propExtAt p ≠ .inl ()) :=
        (Space.product xType.space zType.space).inter
          (sliceExtM ((Space.sum (Space.discrete Unit) borel).complement inlMeasC))
          (propExtM ((Space.sum (Space.discrete Unit) borel).complement inlMeasC))
      have hAE : ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
          propAtA (Kernel.IsSFinite.ofMarkov propProbA)).AE
          (fun p => sliceExtAt p ≠ .inl () ∧ propExtAt p ≠ .inl ()) := by
        rw [← coupled_draw_proj_right (jointM.kernel (encode a)) propAtA propProbA]
        refine (Measure.ae_map_iff projR projRMeas goodSetM).mpr ?_
        exact drawNotInlAE.mono fun draw h => subNotInl _ _ (subNotInl _ _ h).2
      exact hAE.mono fun p ⟨h1, h2⟩ => ⟨(atomNeZeroIff _).mp h1, (atomNeZeroIff _).mp h2⟩
    obtain ⟨eP, eQ, eLogZ, intP, intQ, intLogZ⟩ := integrableWhenSupported a projLAE projRAE
    let latRefA : Kernel xType.space zType.space :=
      latentRef.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)
    let sDens : X.denote base → Z.denote base → ENNReal := fun x z =>
      expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (z, x, encode a))
    let qDens : X.denote base → Z.denote base → ENNReal := fun x z =>
      expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable (z, x, encode a))
    have sJointMeas : ENNRealMeasurable (Space.product xType.space zType.space) (fun p => sDens p.1 p.2) :=
      (logScalar_expLogAtom_measurable extFo sliceLog.exhibit).comp xzToEnvM
    have qJointMeas : ENNRealMeasurable (Space.product xType.space zType.space) (fun p => qDens p.1 p.2) :=
      (logScalar_expLogAtom_measurable extFo propLog.exhibit).comp xzToEnvM
    have sFinEvery : ∀ p : X.denote base × Z.denote base, ENNReal.Finite (sDens p.1 p.2) := by
      intro p
      unfold sDens expLogAtom
      cases sliceLog.exhibit.value.eval base sliceLog.exhibit.executable (p.2, p.1, encode a) with
      | inl _ => exact trivial
      | inr r => exact ENNReal.ofReal_finite _
    have ⟨jEq, jNonneg⟩ := jointJeffreys_eq_sdos_of_disintegration ck a
      (jointM.kernel_isProbability (encode a)) propAtA propProbA latRefA
      (latentRefSFinite.precomp _ _) sJointMeas qJointMeas
      (fun x => extLog_isDensity (fun p => latentRefSFinite.measure p) sliceLog sliceM (a, x))
      (fun x => extLog_isDensity (fun p => latentRefSFinite.measure p) propLog propM (a, x))
      (projRAE.mono fun _ h => h.1)
      (projLAE.mono fun _ h => h.2)
      (Measure.ae_of_forall sFinEvery)
      (Measure.ae_of_forall sFinEvery)
      intP intQ intLogZ
    have intL := hasRealIntegral_comap_of_map_eq projLMeas
      (coupled_draw_proj_left (jointM.kernel (encode a)) propAtA propProbA) intP
    have intR := hasRealIntegral_comap_of_map_eq projRMeas
      (coupled_draw_proj_right (jointM.kernel (encode a)) propAtA propProbA) intQ
    have intDiff := intL.sub intR
    have payM : MeasurableMap (Space.sum (Space.discrete Unit) borel) borel sumPayload := fun {S} hS =>
      (Space.sum_measurable_iff (Space.discrete Unit) borel _).mpr ⟨trivial, hS⟩
    have aeScorePay : drawM.AEEq
        (fun draw => Dedekind.sub
          (Dedekind.sub (logRatioReal (sDens draw.1.2 draw.1.1)) (logRatioReal (qDens draw.1.2 draw.1.1)))
          (Dedekind.sub (logRatioReal (sDens draw.1.2 draw.2)) (logRatioReal (qDens draw.1.2 draw.2))))
        (fun draw => sumPayload (scoreExt draw)) := by
      exact drawNotInlAE.mono fun draw hNot => by
        have ⟨hL, hR⟩ := subNotInl _ _ hNot
        have ⟨hLs, hLq⟩ := subNotInl _ _ hL
        have ⟨hRs, hRq⟩ := subNotInl _ _ hR
        have eq1 := atomInrLog _ hLs
        have eq2 := atomInrLog _ hLq
        have eq3 := atomInrLog _ hRs
        have eq4 := atomInrLog _ hRq
        dsimp only [scoreExt, diffExtXZ, projL, projR] at *
        cases hs1 : sliceExtAt (draw.1.2, draw.1.1) with
        | inl u => cases u; exact False.elim (hLs hs1)
        | inr a1 =>
            cases hq1 : propExtAt (draw.1.2, draw.1.1) with
            | inl u => cases u; exact False.elim (hLq hq1)
            | inr b1 =>
                cases hs2 : sliceExtAt (draw.1.2, draw.2) with
                | inl u => cases u; exact False.elim (hRs hs2)
                | inr a2 =>
                    cases hq2 : propExtAt (draw.1.2, draw.2) with
                    | inl u => cases u; exact False.elim (hRq hq2)
                    | inr b2 =>
                        change sumPayload (sliceExtAt (draw.1.2, draw.1.1)) =
                          logRatioReal (sDens draw.1.2 draw.1.1) at eq1
                        change sumPayload (propExtAt (draw.1.2, draw.1.1)) =
                          logRatioReal (qDens draw.1.2 draw.1.1) at eq2
                        change sumPayload (sliceExtAt (draw.1.2, draw.2)) =
                          logRatioReal (sDens draw.1.2 draw.2) at eq3
                        change sumPayload (propExtAt (draw.1.2, draw.2)) =
                          logRatioReal (qDens draw.1.2 draw.2) at eq4
                        rw [hs1] at eq1; rw [hq1] at eq2; rw [hs2] at eq3; rw [hq2] at eq4
                        change Dedekind.sub (Dedekind.sub (logRatioReal (sDens draw.1.2 draw.1.1))
                            (logRatioReal (qDens draw.1.2 draw.1.1)))
                          (Dedekind.sub (logRatioReal (sDens draw.1.2 draw.2))
                            (logRatioReal (qDens draw.1.2 draw.2))) =
                          Dedekind.sub (Dedekind.sub a1 b1) (Dedekind.sub a2 b2)
                        rw [← eq1, ← eq2, ← eq3, ← eq4]
                        rfl
    have intPayDraw : HasRealIntegral drawM (fun draw => sumPayload (scoreExt draw)) (Dedekind.sub eP eQ) :=
      intDiff.congr_ae (MeasurableMap.comp payM scoreExtM) aeScorePay
    have intPayMap : HasRealIntegral (drawM.map scoreExt scoreExtM) sumPayload (Dedekind.sub eP eQ) :=
      HasRealIntegral.map scoreExtM payM intPayDraw
    have intPayEst : HasRealIntegral (drawI.kernel (encode a))
        (fun v => sumPayload (extSumToCarrier v)) (Dedekind.sub eP eQ) := by
      rw [← deliv] at intPayMap
      exact hasRealIntegral_comap_of_map_eq extSumToCarrier_measurable rfl intPayMap
    refine ⟨EReal.ofReal (Dedekind.sub eP eQ), Or.inr ⟨?_, Dedekind.sub eP eQ, intPayEst, rfl⟩, ?_⟩
    · exact Measure.NullSet.mono hZeroInl fun _ h => Classical.not_not.mp h
    · change EReal.le (EReal.ofENNReal (jointJeffreysAgainst
          ((jointM.kernel.precomp encode encMeas) a) propAtA
          (Kernel.IsSFinite.ofMarkov propProbA)))
        (EReal.ofReal (Dedekind.sub eP eQ))
      rw [jEq, ereal_ofENNReal_ofReal jNonneg]
      exact Dedekind.le_refl _

/-- Certified `Core.Law.LawAnswer` delivering the single-draw extended
`Unit ⊕ ℝ` `sdosExtDraw` as an `UpperBoundExt` on `expectedJeffreysRequest`
via `ConditionsAnswer` + `LogDensityAnswer`. -/
@[trust_claim] noncomputable def jeffreysViaDisintegration_ext_answer
    {α : Type} {source : Space α} {context : Ctx} {Z X : Ty}
    {environment : FirstOrderContext context}
    (zType : FirstOrder Z) (xType : FirstOrder X)
    {encode : α → Env base context}
    (encMeas : MeasurableMap source environment.space encode)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {latentRef : Kernel (Space.product source xType.space) zType.space}
    (latentRefSFinite : Kernel.IsSFinite latentRef)
    {joint : Code context .prob (.product Z X)}
    {proposal : Code (X :: context) .prob Z}
    (cond : Core.Law.LawAnswer
      (conditionsAt (Exact.Encoded.lawEncoding encMeas) Z X
        (lawReference xType obsRef obsRefFinite))
      joint)
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (sliceM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType cond.exhibit)
    (propM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType proposal)
    (sliceLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      cond.exhibit)
    (propLog : Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding (extendedEncode_measurable xType encMeas))
        Z (lawReference zType latentRef (fun p => latentRefSFinite.measure p)))
      proposal)
    (integrableWhenSupported : ∀ a : α,
      ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space)).AE
        (fun p => expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero ∧
          expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero) →
      ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
        (propM.kernel.precomp (fun x => (x, encode a))
          (Space.pair_measurable (MeasurableMap.identity xType.space)
            (MeasurableMap.constant xType.space environment.space (encode a))))
        (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a))).AE
        (fun p => expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero ∧
          expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
            (p.2, p.1, encode a)) ≠ ENNReal.zero) →
      ∃ eP eQ eLogZ : Carrier,
        HasRealIntegral ((jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space))
          (fun p => Dedekind.sub
            (logRatioReal (expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
              (p.2, p.1, encode a))))
            (logRatioReal (expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
              (p.2, p.1, encode a)))))
          eP ∧
        HasRealIntegral
          ((Measure.secondMarginal (jointM.kernel (encode a))).semiproduct
            (propM.kernel.precomp (fun x => (x, encode a))
              (Space.pair_measurable (MeasurableMap.identity xType.space)
                (MeasurableMap.constant xType.space environment.space (encode a))))
            (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))
          (fun p => Dedekind.sub
            (logRatioReal (expLogAtom (sliceLog.exhibit.value.eval base sliceLog.exhibit.executable
              (p.2, p.1, encode a))))
            (logRatioReal (expLogAtom (propLog.exhibit.value.eval base propLog.exhibit.executable
              (p.2, p.1, encode a)))))
          eQ ∧
        HasRealIntegral (Measure.secondMarginal (jointM.kernel (encode a)))
          (fun x => logRatioReal (sliceM.kernel (x, encode a) Set.univ)) eLogZ) :
    Core.Law.LawAnswer
      ((UpperBoundExt[churchExtBoundFamily source environment (.sum .unit (.real .all)) encode encMeas]
        (expectedJeffreysRequest
          ({ Exhibit := α → EReal, realizes := Eq })
          (fun a => propM.kernel.precomp (fun x => (x, encode a))
            (Space.pair_measurable (MeasurableMap.identity xType.space)
              (MeasurableMap.constant xType.space environment.space (encode a))))
          (fun a => Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a)))).pullback
        (familyView source environment (.product zType xType) encode encMeas))
      joint where
  exhibit :=
    { draws := sdosExtDraw joint proposal sliceLog.exhibit.value propLog.exhibit.value
      estimate :=
        { value := .var .head
          evidence := ⟨rfl, ValueMeasurable.var
            (FirstOrderContext.cons (.sum .unit (.real .all)) environment) .head⟩ } }
  holds := by
    let drawI := sdosExtDraw_firstOrder zType xType jointM propM sliceLog.exhibit.executable propLog.exhibit.executable
    refine ⟨_, ⟨drawI.kernel.precomp encode encMeas, fun _ v => extSumToCarrier v⟩,
      ⟨jointM.safe, rfl⟩, ?_,
      ⟨⟨drawI, Kernel.ext fun _ => rfl⟩,
        fun _ _ => by
          change extSumToCarrier
            ((Val.var .head : Val (.sum .unit (.real .all) :: context) (.sum .unit (.real .all))).eval
              base rfl _) = _
          simp only [phrase_eval, Var.get]⟩⟩
    rw [Core.Request.pullback_sat, familyView_meaning source environment (.product zType xType) encode encMeas jointM]
    refine ⟨fun a => EReal.ofENNReal
        (jointJeffreysAgainst (jointM.kernel (encode a))
          (propM.kernel.precomp (fun x => (x, encode a))
            (Space.pair_measurable (MeasurableMap.identity xType.space)
              (MeasurableMap.constant xType.space environment.space (encode a))))
          (Kernel.IsSFinite.ofMarkov fun x => propM.kernel_isProbability (x, encode a))),
      fun _ => rfl,
      jeffreysViaDisintegration_ext zType xType encMeas obsRefFinite latentRefSFinite
        cond jointM sliceM propM sliceLog propLog integrableWhenSupported⟩

end DisintegrationJeffreys

end RePPL.Inference.Density.Bounds
