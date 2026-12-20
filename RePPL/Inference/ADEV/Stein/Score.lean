module

public import RePPL.Inference.ADEV.Reverse.Request
public import RePPL.Inference.ADEV.Reverse.Staged
public import RePPL.Inference.ADEV.Stein.Estimator
public import RePPL.Inference.Density.Log
public import Probability.Analysis.Logarithm.Basic
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis
open Probability.Analysis.Logarithm
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Derivative.Continuous
open Probability.Inference.Stein
open RePPL.Ch
open RePPL.Ch.Syntax.Binding
open RePPL.Ch.Syntax.Core
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base
open RePPL.Ch.Meaning.Safe.FirstOrder
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Reverse
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Request
open RePPL.Inference.ADEV.Reverse.Staged

/-- Moving along `Request.axis euclidean i` from `euclidean.unflatten z` updates
only coordinate `i` of `z` by `+ step`. -/
@[trust_claim] theorem euclidean_line_axis {ty : Ty}
    (euclidean : Euclidean ty) (z : FiniteVector.carrier euclidean.dimension)
    (i : Fin euclidean.dimension) (step : Carrier) :
    euclidean.line (euclidean.unflatten z) (Request.axis euclidean i) step =
      euclidean.unflatten (updateCoord z i (add (z i) step)) := by
  have hFlat : euclidean.flatten (euclidean.line (euclidean.unflatten z) (Request.axis euclidean i) step) =
      updateCoord z i (add (z i) step) := by
    rw [euclidean.flatten_line, euclidean.flatten_unflatten]
    unfold Request.axis
    rw [euclidean.flatten_unflatten]
    funext j
    show add (z j) (mul step (if j = i then one else zero)) = updateCoord z i (add (z i) step) j
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, mul_one, updateCoord_self]
    · rw [ite_eq_right hji, mul_zero, add_zero, updateCoord_ne z hji]
  calc
    euclidean.line (euclidean.unflatten z) (Request.axis euclidean i) step
        = euclidean.unflatten (euclidean.flatten (euclidean.line (euclidean.unflatten z) (Request.axis euclidean i) step)) :=
          (euclidean.unflatten_flatten _).symm
    _ = euclidean.unflatten (updateCoord z i (add (z i) step)) := congrArg euclidean.unflatten hFlat

/-- A directional derivative along `Request.axis euclidean i` is literally a
`Stein.HasPartialDerivative` along coordinate `i` on `Fin euclidean.dimension → Carrier`. -/
@[trust_claim] theorem hasPartialDerivative_of_directional {ty : Ty}
    (euclidean : Euclidean ty) {f : ty.denote base → Carrier}
    {z : FiniteVector.carrier euclidean.dimension} {i : Fin euclidean.dimension} {deriv : Carrier}
    (hDir : HasDirectionalDerivative f
      (euclidean.line (euclidean.unflatten z) (Request.axis euclidean i)) deriv) :
    HasPartialDerivative (fun w => f (euclidean.unflatten w)) z i deriv := by
  have eqLine : (fun step => f (euclidean.line (euclidean.unflatten z) (Request.axis euclidean i) step)) =
      fun step => f (euclidean.unflatten (updateCoord z i (add (z i) step))) :=
    funext fun step => congrArg f (euclidean_line_axis euclidean z i step)
  unfold HasDirectionalDerivative at hDir
  rw [eqLine] at hDir
  intro ε hε
  obtain ⟨δ, δPos, close⟩ := hDir ε hε
  refine ⟨δ, δPos, fun d dNe hd => ?_⟩
  have step := close d dNe hd
  unfold secant at step ⊢
  dsimp only at step ⊢
  rw [zero_add, add_zero, updateCoord_id] at step
  rwa [updateCoord_id]

/-- Read the coordinate vector `Fin euclidean.dimension → Carrier` from a pure
λCh score value `scoreVal : Val [ty] (fiberTy ty)`. -/
noncomputable def scoreCoordsOfVal {ty : Ty} (euclidean : Euclidean ty)
    {scoreVal : Val [ty] (fiberTy ty)} (scorePure : Pure scoreVal)
    (z : FiniteVector.carrier euclidean.dimension) : FiniteVector.carrier euclidean.dimension :=
  euclidean.chart (euclidean.unflatten z)
    (Fiber.ofCode euclidean.reals.sumFree (scoreVal.eval base scorePure (euclidean.unflatten z, ())))

/-- Extract a pure λCh score `Val [ty] (fiberTy ty)` from a `StagedExhibit`
whose primal returns a pure value `primalVal : Val [ty] (ℝ × tape)`. -/
noncomputable def scoreValOfStaged {ty : Ty} (exhibit : StagedExhibit ty)
    (primalVal : Val [ty] (.product (.real .all) exhibit.tape)) :
    Val [ty] (fiberTy ty) :=
  exhibit.covectorCode.instantiate primalVal

@[trust_claim] theorem scoreValOfStaged_pure {ty : Ty} (exhibit : StagedExhibit ty)
    {primalVal : Val [ty] (.product (.real .all) exhibit.tape)} (primalPure : Pure primalVal) :
    Pure (scoreValOfStaged exhibit primalVal) :=
  Phrase.admitted_subst _ (Substitution.Admits.single fun _ => primalPure) exhibit.covectorCode_pure

/-- Evaluating `scoreValOfStaged` matches the `StagedExhibit` transpose covector
evaluated at `(primalVal(point), point)`. -/
@[trust_claim] theorem scoreValOfStaged_eval {ty : Ty} (exhibit : StagedExhibit ty)
    {primalVal : Val [ty] (.product (.real .all) exhibit.tape)} (primalPure : Pure primalVal)
    (point : ty.denote base) :
    (scoreValOfStaged exhibit primalVal).eval base (scoreValOfStaged_pure exhibit primalPure) (point, ()) =
      Fiber.encode (exhibit.residual.transpose.denote
        (primalVal.eval base primalPure (point, ()), point, ())
        (Linear.Fiber.ofReal .real one)) := by
  have agrees : Substitution.Agrees base
      (Substitution.single (context := [ty]) (bound := .product (.real .all) exhibit.tape) primalVal)
      (primalVal.eval base primalPure (point, ()), point, ()) (point, ()) := by
    intro _ v _
    cases v with
    | head => rfl
    | tail w =>
        cases w with
        | head =>
            change ((Val.var .head : Val [ty] ty).eval base _ (point, ())) = point
            simp [phrase_eval, Var.get]
        | tail e => exact nomatch e
  exact (Phrase.eval_subst base exhibit.covectorCode _ _ _ agrees
    exhibit.covectorCode_pure (scoreValOfStaged_pure exhibit primalPure)).trans
    (exhibit.covectorCode_eval (primalVal.eval base primalPure (point, ()), point, ()))

/-- Certified score extraction from an `ADEV/Reverse` `LineUnbiasedGradientAnswer`
on `Code.ret logVal` whenever its exhibit returns `Code.ret (.pair logVal scoreVal)`
(or any deterministic pure score matching the delivered covector).
Every coordinate of `scoreCoordsOfVal` is an exact `Stein.HasPartialDerivative`
of `logVal`. -/
@[trust_claim] theorem scoreVal_hasPartialDerivative_of_lineAnswer {ty : Ty}
    (euclidean : Euclidean ty)
    {logVal : Val [ty] (.real .all)} (logPure : Pure logVal)
    {scoreVal : Val [ty] (fiberTy ty)} (scorePure : Pure scoreVal)
    (answer : LineUnbiasedGradientAnswer euclidean (fun _ => True) (Code.ret logVal))
    (agrees : ∀ (point : Subtype fun _ : ty.denote base => True),
      answer.witness point =
        Measure.dirac (covectorResult_firstOrder ty).space
          (logVal.eval base logPure (point.val, ()),
           scoreVal.eval base scorePure (point.val, ())))
    (z : FiniteVector.carrier euclidean.dimension) (i : Fin euclidean.dimension) :
    HasPartialDerivative
      (fun w => (logVal.eval base logPure (euclidean.unflatten w, ())).val)
      z i (scoreCoordsOfVal euclidean scorePure z i) := by
  obtain ⟨jet, law, delivers⟩ := (RePPL.Inference.Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction
  let logInterp : FirstOrderInterpretation euclidean.parameter_context (.real .all) (Code.ret logVal) :=
    FirstOrderInterpretation.ret logPure
  rw [Exact.Plan.law_target_reading answer logInterp] at law
  have logMean : ∀ point : { p : ty.denote base // True },
      HasRealIntegral
        ((logInterp.kernel.precomp (encodeParameter (ty := ty) (fun _ => True))
            (encodeParameter_measurable euclidean (fun _ => True))) point)
        (fun sample => sample.val)
        ((logVal.eval base logPure (point.val, ())).val) := by
    intro point
    rw [Kernel.precomp_apply]
    erw [FirstOrderInterpretation.kernel_ret_eval logPure logInterp (point.val, ())]
    exact hasRealIntegral_dirac _ _ (Ch.Carrier.Scalar.real_inclusion_measurable .all)
  let pt : { p : ty.denote base // True } := ⟨euclidean.unflatten z, trivial⟩
  have hDir := law.hasDirectionalDerivative
    (fun p => (logVal.eval base logPure (p, ())).val) logMean pt (Request.axis euclidean i)
  obtain ⟨_, grad, coords, pairs⟩ := delivers pt
  have hPairAxis := pairs (Request.axis euclidean i)
  rw [← Request.chart_axis euclidean pt.val grad i] at hPairAxis
  have hCoord := coords i
  rw [agrees pt] at hCoord
  have hDirac := hasRealIntegral_dirac (covectorResult_firstOrder ty).space
    (logVal.eval base logPure (pt.val, ()), scoreVal.eval base scorePure (pt.val, ()))
    (Request.delivered_measurable euclidean pt.val i)
  have hEqCoord : euclidean.chart pt.val grad i = scoreCoordsOfVal euclidean scorePure z i :=
    hCoord.unique hDirac
  rw [← hPairAxis, hEqCoord] at hDir
  exact hasPartialDerivative_of_directional euclidean hDir

/-- Certified score extraction directly from a deterministic `StagedAnswer` on
`Code.ret logVal` whose primal is `Code.ret primalVal`: `scoreValOfStaged` is a
pure λCh score whose coordinates are exact `Stein.HasPartialDerivative`s of `logVal`. -/
@[trust_claim] theorem scoreValOfStaged_hasPartialDerivative {ty : Ty}
    (euclidean : Euclidean ty)
    {logVal : Val [ty] (.real .all)} (logPure : Pure logVal)
    (staged : StagedAnswer euclidean (fun _ => True) (Code.ret logVal))
    {primalVal : Val [ty] (.product (.real .all) staged.exhibit.tape)}
    (primalPure : Pure primalVal)
    (primalEq : staged.exhibit.primal = Code.ret primalVal)
    (primalFirst : ∀ point : ty.denote base,
      (primalVal.eval base primalPure (point, ())).1 = logVal.eval base logPure (point, ()))
    (z : FiniteVector.carrier euclidean.dimension) (i : Fin euclidean.dimension) :
    HasPartialDerivative
      (fun w => (logVal.eval base logPure (euclidean.unflatten w, ())).val)
      z i (scoreCoordsOfVal euclidean (scoreValOfStaged_pure staged.exhibit primalPure) z i) := by
  let lineAns := gradientOfStaged staged
  refine scoreVal_hasPartialDerivative_of_lineAnswer euclidean logPure
    (scoreValOfStaged_pure staged.exhibit primalPure) lineAns (fun point => ?_) z i
  obtain ⟨primalInterp, _⟩ := staged.realization
  obtain ⟨revInterp, hRev⟩ := lineAns.realization
  have hWit : lineAns.witness point = (staged.transposeProgram_interpretation).kernel (point.val, ()) := by
    have hCongr := FirstOrderInterpretation.kernel_congr revInterp
      staged.transposeProgram_interpretation (rfl : lineAns.exhibit = staged.exhibit.transposeProgram)
    have h1 := hRev point
    rw [hCongr] at h1
    exact h1.symm
  have hEqLaw := staged.transposeProgram_equal primalInterp point
  rw [hWit, hEqLaw]
  have hPrimalRet : primalInterp.kernel (point.val, ()) =
      Measure.dirac (Syntax.FirstOrder.product (.real .all) staged.exhibit.tapeType).space
        (primalVal.eval base primalPure (point.val, ())) := by
    have hRet : FirstOrderInterpretation euclidean.parameter_context
        (Syntax.FirstOrder.product (.real .all) staged.exhibit.tapeType) (Code.ret primalVal) :=
      FirstOrderInterpretation.ret primalPure
    have hCongr := FirstOrderInterpretation.kernel_congr primalInterp hRet primalEq
    rw [hCongr]
    exact FirstOrderInterpretation.kernel_ret_eval primalPure hRet (point.val, ())
  show ((primalInterp.kernel (point.val, ())).map
    (transposeMap (staged.exhibit.family primalInterp) point)
    (staged.transpose_measurable primalInterp point)) = _
  refine (congrArg (fun measure => Measure.map measure _ _) hPrimalRet).trans
    ((Measure.map_dirac _ _ _).trans ?_)
  apply congrArg (Measure.dirac _)
  apply Prod.ext
  · exact primalFirst point.val
  · exact (scoreValOfStaged_eval staged.exhibit primalPure point.val).symm

/-- Unnormalized density score bridge: whenever `logVal` evaluates to `log p̃`
(for ANY positive unnormalized density `p̃` — with zero normalizing constant `Z`
required!), a score extracted via `ADEV/Reverse` satisfies
`HasPartialDerivative (fun w => logIntegral (pTilde w)) z i (scoreCoord z i)`. -/
@[trust_claim] theorem scoreCoords_hasPartialDerivative_of_log_eq {ty : Ty}
    (euclidean : Euclidean ty)
    {logVal : Val [ty] (.real .all)} (logPure : Pure logVal)
    {scoreVal : Val [ty] (fiberTy ty)} (scorePure : Pure scoreVal)
    {pTilde : FiniteVector.carrier euclidean.dimension → Carrier}
    (logEq : ∀ w, (logVal.eval base logPure (euclidean.unflatten w, ())).val = logIntegral (pTilde w))
    (hDiff : ∀ z i, HasPartialDerivative
      (fun w => (logVal.eval base logPure (euclidean.unflatten w, ())).val)
      z i (scoreCoordsOfVal euclidean scorePure z i))
    (z : FiniteVector.carrier euclidean.dimension) (i : Fin euclidean.dimension) :
    HasPartialDerivative (fun w => logIntegral (pTilde w)) z i
      (scoreCoordsOfVal euclidean scorePure z i) := by
  have eqF : (fun w : Fin euclidean.dimension → Carrier =>
        (logVal.eval base logPure (euclidean.unflatten w, ())).val) =
      fun w => logIntegral (pTilde w) := funext logEq
  have hd := hDiff z i
  rwa [eqF] at hd

/-- Raw evaluation of a closed `PositiveLogDensity` exhibit (`Val [ty] ℝ`) at
any Euclidean point `euclidean.unflatten w` equals the exact logarithm of the
unnormalized density witness at that point (requiring zero normalizing constant `Z`). -/
@[trust_claim] theorem positiveLogDensity_eval_eq_log {ty : Ty} {grade : Grade}
    {X : RePPL.Inference.Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment [])}
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space ty)}
    {target : Code [] grade ty}
    (euclidean : Euclidean ty)
    (answer : RePPL.Inference.Core.Law.LawAnswer
      (RePPL.Inference.Density.Log.positiveLogDensityAt encode ty reference) target)
    (x : X.Carrier) (w : FiniteVector.carrier euclidean.dimension) :
    (answer.exhibit.value.eval base answer.exhibit.executable (euclidean.unflatten w, ())).val =
      logIntegral (Probability.QuasiBorel.Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic euclidean.firstOrder (euclidean.unflatten w), x)).toReal := by
  have hAt := RePPL.Inference.Density.Log.Distributions.realScalar_eval_ofAtomic
    euclidean.parameter_context answer.exhibit (euclidean.unflatten w, ())
  have hEnc : encode x = () := rfl
  have hEnv : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom euclidean.parameter_context
      (euclidean.unflatten w, ()) =
      (Ch.Meaning.Space.Comparison.ofAtomic euclidean.firstOrder (euclidean.unflatten w), encode x) := by
    rw [hEnc]; rfl
  rw [← hAt, hEnv]
  exact RePPL.Inference.Density.Log.pos_eval_eq_log answer x _

/-- End-to-end `PositiveLogDensity` + `ADEV/Reverse` score extraction bridge:
given any closed `PositiveLogDensity` answer (`RePPL.Inference.Density.Log`) for an
unnormalized target program `target : Code [] grade ty` and a deterministic
`ADEV/Reverse` `StagedAnswer` differentiating `answer.exhibit.value`, the extracted
pure λCh score `scoreValOfStaged` satisfies `Stein.HasPartialDerivative` for
`log p̃` of the exact semantic unnormalized density witness (with strict positivity
everywhere and zero normalizing constant `Z`). -/
@[trust_claim] theorem scoreValOfStaged_hasPartialDerivative_of_positiveLogDensity {ty : Ty}
    {grade : Grade} {X : RePPL.Inference.Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment [])}
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space ty)}
    {target : Code [] grade ty}
    (euclidean : Euclidean ty)
    (answer : RePPL.Inference.Core.Law.LawAnswer
      (RePPL.Inference.Density.Log.positiveLogDensityAt encode ty reference) target)
    (staged : StagedAnswer euclidean (fun _ => True) (Code.ret answer.exhibit.value))
    {primalVal : Val [ty] (.product (.real .all) staged.exhibit.tape)}
    (primalPure : Pure primalVal)
    (primalEq : staged.exhibit.primal = Code.ret primalVal)
    (primalFirst : ∀ point : ty.denote base,
      (primalVal.eval base primalPure (point, ())).1 =
        answer.exhibit.value.eval base answer.exhibit.executable (point, ()))
    (x : X.Carrier) (z : FiniteVector.carrier euclidean.dimension) (i : Fin euclidean.dimension) :
    HasPartialDerivative
      (fun w => logIntegral (Probability.QuasiBorel.Hom.apply answer.witness
        (Ch.Meaning.Space.Comparison.ofAtomic euclidean.firstOrder (euclidean.unflatten w), x)).toReal)
      z i (scoreCoordsOfVal euclidean (scoreValOfStaged_pure staged.exhibit primalPure) z i) := by
  have hDiff := scoreValOfStaged_hasPartialDerivative euclidean answer.exhibit.executable
    staged primalPure primalEq primalFirst
  exact scoreCoords_hasPartialDerivative_of_log_eq euclidean answer.exhibit.executable
    (scoreValOfStaged_pure staged.exhibit primalPure)
    (positiveLogDensity_eval_eq_log euclidean answer x) hDiff z i

end RePPL.Inference.ADEV.Stein
