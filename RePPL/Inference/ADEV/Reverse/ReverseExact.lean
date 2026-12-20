module

public import RePPL.Inference.ADEV.Reverse.Unzip
meta import Trust.Claim

@[expose] public section

/-! Exact reverse-mode gradient delivery (`adevReverse_exact`) on draw-free
regular programs via `Unzip` and `Staged.exactGradientOfStaged`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Staging
open RePPL.Inference.ADEV.Reverse.Staged
open RePPL.Inference.ADEV.Reverse.Unzip

/-- Exact reverse-mode gradient answer for an unweighted point-mass `CodeSplit`
of a sound regular ADEV build. Preserves the split's primal program and tape
verbatim (including `tape = .unit` under `recompute`). -/
@[trust_claim] noncomputable def adevReverse_exact_unweighted {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : Request.Regular euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated)
    (unweighted : split.IsUnweighted)
    (pointMass : split.IsPointMass) :
    Request.GradientAnswer euclidean valid program :=
  exactGradientOfStaged
    (split.toUnweightedStagedAnswer euclidean valid built neighborhood unweighted)
    built.interpretation regular
    fun primal point => by
      have hSame : primal.kernel = split.primalInterp.kernel := rfl
      rw [hSame]
      exact pointMass (point.val, ())

/-- Exact reverse-mode gradient answer for any point-mass `CodeSplit` (including
draw-free programs containing `score` or `normalize`) of a sound regular ADEV
build. -/
@[trust_claim] noncomputable def adevReverse_exact {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : Request.Regular euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated)
    (pointMass : split.IsPointMass) :
    Request.GradientAnswer euclidean valid program :=
  exactGradientOfStaged
    (split.toStagedAnswer euclidean valid built neighborhood)
    built.interpretation regular
    fun primal point =>
      split.toStagedExhibit_pointMass euclidean pointMass primal (point.val, ())

/-- Exact reverse-mode gradient answer for a pure return `Phrase.ret value`
directly from a `ValueSplit` of `value`, preserving `recompute` checkpoint
boundaries verbatim (`tape = valueSplit.saved`). -/
@[trust_claim] noncomputable def adevReverse_exact_ret {ty : Ty}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (value : Val [ty] (.real .all)) (pure : Pure value)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all)
      (Phrase.ret value : Code [ty] .prob (ty% ℝ))
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (generatedEq : built.generated =
      Inference.ADEV.Code.Generated.ret (environment := euclidean.parameter_context)
        (result := .real .all) value pure)
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : Request.Regular euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (valueSplit : ValueSplit euclidean.trackedCtx (trivial : Tracked (.real .all)) value pure) :
    Request.GradientAnswer euclidean valid (Phrase.ret value : Code [ty] .prob (ty% ℝ)) := by
  rcases built with ⟨interp, gen, sound⟩
  dsimp only at generatedEq
  subst generatedEq
  exact adevReverse_exact_unweighted euclidean valid ⟨interp, _, sound⟩ neighborhood regular
    (CodeSplit.ret (environment := euclidean.parameter_context)
      (result := .real .all) (ctxFree := .product euclidean.reals.sumFree .unit) valueSplit)
    (CodeSplit.ret_isUnweighted valueSplit)
    (CodeSplit.ret_isPointMass valueSplit)

end RePPL.Inference.ADEV.Reverse
