module
public import RePPL.Api
import RePPL.Inference.Density.Template
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.MCMC.Reading
public import RePPL.Inference.MCMC.Invariant.Flux
public import RePPL.Inference.Density.Law
public import Probability.Inference.Involutive.Law
public import RePPL.Ch.Meaning.FirstOrder.Measure
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Exact.Encoded.Law

public import RePPL.Inference.MCMC.Invariant.Kernel
public import RePPL.Inference.Weighted.Estimators.Importance
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.MCMC.Chain
public import RePPL.Inference.Exact.Presentation
public import Probability.Inference.Involutive
public import Probability.Measure.Kernel.Product.Density
meta import RePPL.Inference.Weighted.Estimators.Importance
meta import Probability.Measure.Kernel.Product.Density
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! The involutive template: one accept/reject step from an auxiliary draw and
an involution.

One step from a state `x` draws `v` from the auxiliary kernel `q x`, reads the
forward flux `F(x, v) = q(v ∣ x) · w(x)`, maps the pair through the involution
`(y, v') = φ(x, v)`, reads the reverse flux `F(y, v')`, draws a Uniform `u`,
and moves to `y` when `u · F(x, v) < F(y, v')`. Here `w` is the target's
density against `ν` and `q(v ∣ x)` the auxiliary density against `μ`.

The parameters are the auxiliary kernel, the involution over the state and the
auxiliary value, and the two references. The premises are the two densities
and the auxiliary kernel's meaning. The obligations are the references'
s-finiteness, the involution's purity and measurability, that it is an
involution, and that it preserves `ν ⊗ μ`. The model is read only by its law.

`involutiveAt` is the rule at the law, at any context, grade, state type,
auxiliary type and encoding. Its premises are density codes at the law for the
model against `ν` and for the auxiliary kernel against `μ`, and its
obligations are that the involution's meaning at each encoded environment is an
involution and preserves `ν ⊗ μ`. The step's law section is Probability's
`SFinite.involutiveStep` (`body_sectionLaw`), Metropolis–Hastings on the
extended space with the involution as a deterministic proposal, and
`SFinite.involutive_invariant` gives invariance. No first-order reading of any
code is used.

The template's contract is `involutiveLaw`: `involutiveAt` with the encoded
density codes read at the law (`codeToLaw`, the auxiliary's reindexed along
`atomicExtension`) and the first-order obligations carried there. The one
standard Borel fact it reads is the comparison between first-order values and
their atoms: a first-order involution is an involution at the law
(`involutes_of_firstOrder`), and preserving `ν ⊗ μ` as measures preserves the
product of their laws (`product_ofMeasure`, `preserves_of_firstOrder`).
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Involutive

open Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Weighting

/-- The involution's map on a state and an auxiliary value at an environment. -/
noncomputable def involutionMap {context : Ctx} {state auxiliary : Ty}
    (involution : (context, state, auxiliary) ⊢ state × auxiliary) (pure : Pure involution)
    (input : Env base context) (point : state.denote base × auxiliary.denote base) :
    state.denote base × auxiliary.denote base :=
  involution.eval base pure (point.2, (point.1, input))

/-- At every environment the involution's map is measurable. -/
theorem involutionMap_measurable {context : Ctx} {state auxiliary : Ty}
    {environment : FirstOrderContext context} {stateType : FirstOrder state}
    {auxiliaryType : FirstOrder auxiliary}
    {involution : (context, state, auxiliary) ⊢ state × auxiliary} {pure : Pure involution}
    (measurable : ValueMeasurable
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType environment))
      (FirstOrder.product stateType auxiliaryType) involution pure)
    (input : Env base context) :
    MeasurableMap (Space.product stateType.space auxiliaryType.space)
      (Space.product stateType.space auxiliaryType.space) (involutionMap involution pure input) :=
  MeasurableMap.comp measurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _) (MeasurableMap.constant _ _ input)))

/-- Involutive MCMC rule (`InvariantSampler model`): draws an auxiliary variate
`v` from `auxiliary`, applies a measure-preserving involution
`involution(x, v) = (x', v')`, and accepts `x'` with Metropolis-Hastings
probability computed from the ratio of target and auxiliary densities, leaving
`model`'s unnormalized `Measure` law invariant.

Takes parameters `auxiliary : X ⊢ Prob V`, `involution : X, V ⊢ X × V`, and
references `reference`, `auxiliaryReference`; requires subrequests
`Density model reference`, `Density auxiliary auxiliaryReference`, and
`Interpreted auxiliary`, plus proof obligations that `involution` is pure,
measurable, self-inverse (`involution ∘ involution = id`), and preserves the
product reference measure.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule involutive (auxiliary := ...) (involution := ...)`, discharging the
involution and measure-preservation cases in the script. -/
algorithm involutive {X V} {model : X} : MCMC.Request.InvariantSampler model where
  parameters (auxiliary : X ⊢ Prob V) (involution : X, V ⊢ X × V)
              {reference : Measure X} {auxiliaryReference : Measure V}
  premises (targetDensity : Exact.Requests.Density model reference)
              (auxiliaryDensity : Exact.Requests.Density auxiliary auxiliaryReference)
              (auxiliaryMeaning : Core.Interpreted auxiliary)
  obligations [referenceFinite : Weighted.Answer.SFiniteReference reference]
              [auxiliaryFinite : Weighted.Answer.SFiniteReference auxiliaryReference]
              (involutionPure : Pure involution)
              (involutionMeasurable : ValueMeasurable
                (FirstOrderContext.cons ⌊V⌋ (FirstOrderContext.cons ⌊X⌋ environment))
                (FirstOrder.product ⌊X⌋ ⌊V⌋) involution involutionPure)
              (involutive : ∀ input point, involutionMap involution involutionPure input
                (involutionMap involution involutionPure input point) = point)
              (preserves : ∀ parameter,
                (Measure.prod (reference parameter) (auxiliaryReference parameter)
                  (auxiliaryFinite.finite parameter)).map
                  (involutionMap involution involutionPure (encoding.encode parameter))
                  (involutionMap_measurable (environment := environment)
                    involutionMeasurable (encoding.encode parameter)) =
                Measure.prod (reference parameter) (auxiliaryReference parameter)
                  (auxiliaryFinite.finite parameter))
  body ch% x ⊢ do
                let v ← auxiliary x
                let forward ← do
                  let wx ← targetDensity x
                  let qxv ← auxiliaryDensity x v
                  return qxv * wx
                let z := involution x v
                let y := z.1
                let w := z.2
                let reverse ← do
                  let wy ← targetDensity y
                  let qyw ← auxiliaryDensity y w
                  return qyw * wy
                let u ← uniform
                return if toReal u * toReal forward < toReal reverse then y else x

end RePPL.Inference.MCMC.Involutive

namespace RePPL.Ch

/-- The reverse flux reads the target's density at the image state. -/
def Syntax.Binding.Renaming.involutiveReverseTarget {context : Core.Ctx}
    {state auxiliary : Type.Ty} :
    Renaming (state :: context)
      (auxiliary ::
        state ::
        .product state auxiliary ::
        (.real .nonneg) ::
        auxiliary ::
        state ::
        context) :=
  Renaming.skip auxiliary
    (Renaming.lift (Renaming.skip (.product state auxiliary)
      (Renaming.skip (.real .nonneg) (Renaming.skip auxiliary (Renaming.weaken state)))))

/-- The reverse flux reads the auxiliary density at the image pair. -/
def Syntax.Binding.Renaming.involutiveReverseAuxiliary {context : Core.Ctx}
    {state auxiliary : Type.Ty} :
    Renaming (auxiliary :: state :: context)
      ((.real .nonneg) ::
        auxiliary ::
        state ::
        .product state auxiliary ::
        (.real .nonneg) ::
        auxiliary ::
        state ::
        context) :=
  Renaming.skip (.real .nonneg)
    (Renaming.lift (Renaming.lift (Renaming.skip (.product state auxiliary)
      (Renaming.skip (.real .nonneg) (Renaming.skip auxiliary (Renaming.weaken state))))))

/-- Move to the image state when `u · F(x, v) < F(y, w)`, and otherwise stay.
The context holds `u`, the reverse flux, `w`, `y`, the image pair, the forward
flux, `v` and `x`, in that order. -/
def Syntax.Core.Code.involutiveMove {context : Ctx} {state auxiliary : Type.Ty} :
    Val
      ((.real .unitInterval) ::
        (.real .nonneg) ::
        auxiliary ::
        state ::
        .product state auxiliary ::
        (.real .nonneg) ::
        auxiliary ::
        state ::
        context)
      state :=
  ch% original, auxiliary, forward, image, proposed, reverseAuxiliary, reverse, draw ⊢
    if toReal draw * toReal forward < toReal reverse then proposed else original

/-- The template body draws the auxiliary value, reads the forward flux, maps
the pair, reads the reverse flux at the image, and moves on a Uniform draw. -/
theorem Syntax.Core.Code.involutiveStep_eq {context : Ctx} {state auxiliary : Type.Ty}
    (auxiliaryCode : (context, state) ⊢ Prob auxiliary)
    (involution : Val (auxiliary :: state :: context) (.product state auxiliary))
    (targetDensity : (context, state) ⊢ Prob ℝ≥0)
    (auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)) :
    RePPL.Inference.MCMC.Involutive.involutive.body auxiliaryCode involution targetDensity
        auxiliaryDensity =
      .bind auxiliaryCode
        (.bind
          (.bind (targetDensity.weaken auxiliary)
            (.bind (auxiliaryDensity.weaken (.real .nonneg))
              (.ret (.mul rfl (.var .head) (.var (.tail .head))))))
          (.bind (.ret (involution.weaken (.real .nonneg)))
            (.bind (.ret (Val.fst (.var .head)))
              (.bind (.ret (Val.snd (.var (.tail .head))))
                (.bind
                  (.bind (targetDensity.rename Binding.Renaming.involutiveReverseTarget)
                    (.bind (auxiliaryDensity.rename Binding.Renaming.involutiveReverseAuxiliary)
                      (.ret (.mul rfl (.var .head) (.var (.tail .head))))))
                  (.bind Uniform (.ret Code.involutiveMove))))))) :=
  rfl

end RePPL.Ch

namespace RePPL.Inference.MCMC.Involutive

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Weighting

/-! ### The step at the law -/

section Reading

open Probability Probability.QuasiBorel
open Probability.Real.Construction
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Ch.Meaning.Safe.Meaning (meaning bind_embed_everywhere)
open MCMC.Invariant.Law (sectionLaw)
open RePPL.Inference.MCMC.Reading (product_law bind_ret_law)
open Probability.Real (NNReal ENNReal)

variable {context : Ctx} {state auxiliary : Ty}

/-- The involution at an environment, as a map of a state and an auxiliary
value. -/
noncomputable def involutionAt
    {involution : Val (auxiliary :: state :: context) (.product state auxiliary)}
    (safe : Ch.Meaning.Safe involution Measure.Set.univ) (input : (environment context).Carrier) :
    Hom (QuasiBorel.Space.product (space state) (space auxiliary))
      (QuasiBorel.Space.product (space state) (space auxiliary)) :=
  Hom.comp (meaning involution safe)
    (QuasiBorel.Space.pair (QuasiBorel.Space.second (space state) (space auxiliary))
      (QuasiBorel.Space.pair (QuasiBorel.Space.first (space state) (space auxiliary))
        (Hom.constant _ (environment context) input)))

/-- The extended density: the auxiliary density at a pair times the target's
at its state. -/
noncomputable def extendedDensity (target : Hom (space state) SFinite.weightSpace)
    (density : Hom (QuasiBorel.Space.product (space state) (space auxiliary)) SFinite.weightSpace) :
    Hom (QuasiBorel.Space.product (space state) (space auxiliary)) SFinite.weightSpace :=
  Hom.comp SFinite.weightMul
    (QuasiBorel.Space.pair density
      (Hom.comp target (QuasiBorel.Space.first (space state) (space auxiliary))))

/-- The involutive step's acceptance: the Metropolis acceptance of the extended
density at a pair against its image. -/
noncomputable def acceptance (target : Hom (space state) SFinite.weightSpace)
    (density : Hom (QuasiBorel.Space.product (space state) (space auxiliary)) SFinite.weightSpace) :
    Hom (QuasiBorel.Space.product (QuasiBorel.Space.product (space state) (space auxiliary))
        (QuasiBorel.Space.product (space state) (space auxiliary))) SFinite.weightSpace :=
  SFinite.hastingsAccept (Hom.comp (extendedDensity target density) (QuasiBorel.Space.first _ _))

/-- The forward flux: the target's density at the state times the auxiliary
density at the draw. -/
def forwardFlux (targetDensity : (context, state) ⊢ Prob ℝ≥0)
    (auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)) :
    Code (auxiliary :: state :: context) .prob (.real .nonneg) :=
  ch% auxiliaryDraw ⊢ do
    let target ← targetDensity
    let extra ← auxiliaryDensity
    return extra * target

/-- The reverse flux, read at the image. -/
def reverseFlux (targetDensity : (context, state) ⊢ Prob ℝ≥0)
    (auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)) :
    Code (auxiliary :: state :: .product state auxiliary :: (.real .nonneg) :: auxiliary :: state ::
      context) .prob (.real .nonneg) :=
  let targetAtImage := targetDensity.rename Syntax.Binding.Renaming.involutiveReverseTarget
  let auxiliaryAtImage := auxiliaryDensity.rename Syntax.Binding.Renaming.involutiveReverseAuxiliary
  ch% do
    let target ← targetAtImage
    let extra ← auxiliaryAtImage
    return extra * target

/-- The step after the image's components: the reverse flux, then the move on
a Uniform draw. -/
def afterImage (targetDensity : (context, state) ⊢ Prob ℝ≥0)
    (auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)) :
    Code (auxiliary :: state :: .product state auxiliary :: (.real .nonneg) :: auxiliary :: state ::
      context) .prob state :=
  ch% do
    let reverse ← reverseFlux targetDensity auxiliaryDensity
    let uniform ← Uniform
    return Code.involutiveMove

/-- The step after the draw: the forward flux, the image and its components,
then `afterImage`. -/
def afterDraw (involution : Val (auxiliary :: state :: context) (.product state auxiliary))
    (targetDensity : (context, state) ⊢ Prob ℝ≥0)
    (auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)) :
    Code (auxiliary :: state :: context) .prob state :=
  ch% do
    let forward ← forwardFlux targetDensity auxiliaryDensity
    let image ← pure involution
    let candidate ← pure image.1
    let auxiliary ← pure image.2
    afterImage targetDensity auxiliaryDensity

theorem moveSafe : Ch.Meaning.Safe (Code.involutiveMove (context := context) (state := state)
    (auxiliary := auxiliary)) Measure.Set.univ :=
  Safe.ite (Safe.binary _ (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.unary _ (Safe.var _)))
    (Safe.unary _ (Safe.var _))) (Safe.var _) (Safe.var _)

open Classical in
/-- The move at a draw, both fluxes, the image and the current state. -/
theorem move_apply (draw : (space (.real .unitInterval)).Carrier) (reverse forward : NNReal)
    (imageAuxiliary : (space auxiliary).Carrier) (image : (space state).Carrier)
    (pair : (space (.product state auxiliary)).Carrier) (drawn : (space auxiliary).Carrier)
    (current : (space state).Carrier) (input : (environment context).Carrier) :
    meaning (Code.involutiveMove (context := context) (state := state) (auxiliary := auxiliary))
        moveSafe (draw, reverse, imageAuxiliary, image, pair, forward, drawn, current, input) =
      if Dedekind.lt (Dedekind.mul draw.val (NNReal.toReal forward)) (NNReal.toReal reverse) then
        image
      else current := by
  unfold Code.involutiveMove
  rw [Ch.Meaning.Safe.Values.ite_apply _ _ _ moveSafe
      (Safe.binary _ (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.unary _ (Safe.var _)))
        (Safe.unary _ (Safe.var _))) (Safe.var _) (Safe.var _),
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _
      (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.unary _ (Safe.var _)))
      (Safe.unary _ (Safe.var _)),
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _ (Safe.unary _ (Safe.var _))
      (Safe.unary _ (Safe.var _)),
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _),
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _),
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _), Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
  rw [Bool.cond_eq_ite]
  congr 1
  change (Measure.boolIndicator (fun value => Dedekind.lt value _) _ = true) = _
  simp only [Measure.boolIndicator, decide_eq_true_eq]
  rfl

/-- The step is safe everywhere when its holes are. -/
theorem body_safe {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    {involution : Val (auxiliary :: state :: context) (.product state auxiliary)}
    {targetDensity : (context, state) ⊢ Prob ℝ≥0}
    {auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)}
    (auxiliarySafe : Ch.Meaning.Safe auxiliaryCode Measure.Set.univ)
    (involutionSafe : Ch.Meaning.Safe involution Measure.Set.univ)
    (targetSafe : Ch.Meaning.Safe targetDensity Measure.Set.univ)
    (densitySafe : Ch.Meaning.Safe auxiliaryDensity Measure.Set.univ) :
    Ch.Meaning.Safe (involutive.body auxiliaryCode involution targetDensity auxiliaryDensity)
      Measure.Set.univ :=
  Safe.bind auxiliarySafe
    (Safe.bind
      (Safe.bind (Safe.rename _ _ targetSafe)
        (Safe.bind (Safe.rename _ _ densitySafe)
          (Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _)))))
      (Safe.bind (Safe.ret (Safe.rename _ _ involutionSafe))
        (Safe.bind (Safe.ret (Safe.projectFirst (Safe.var _)))
          (Safe.bind (Safe.ret (Safe.projectSecond (Safe.var _)))
            (Safe.bind
              (Safe.bind (Safe.rename _ _ targetSafe)
                (Safe.bind (Safe.rename _ _ densitySafe)
                  (Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _)))))
              (Safe.bind (Safe.prim _ Safe.argsNil) (Safe.ret moveSafe)))))))

/-- LAW READING. At an environment where both density codes are Dirac laws,
the involutive step's law section is `SFinite.involutiveStep` of the auxiliary
code's law section, the involution there, and the Metropolis acceptance of the
extended density of the weights they are Dirac at. It holds at any context,
state type and auxiliary type. -/
theorem body_sectionLaw {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    {involution : Val (auxiliary :: state :: context) (.product state auxiliary)}
    {targetDensity : (context, state) ⊢ Prob ℝ≥0}
    {auxiliaryDensity : Code (auxiliary :: state :: context) .prob (.real .nonneg)}
    (auxiliarySafe : Ch.Meaning.Safe auxiliaryCode Measure.Set.univ)
    (involutionSafe : Ch.Meaning.Safe involution Measure.Set.univ)
    (targetSafe : Ch.Meaning.Safe targetDensity Measure.Set.univ)
    (densitySafe : Ch.Meaning.Safe auxiliaryDensity Measure.Set.univ)
    (stepSafe : Ch.Meaning.Safe (involutive.body auxiliaryCode involution targetDensity
      auxiliaryDensity) Measure.Set.univ)
    (input : (environment context).Carrier)
    (target : Hom (space state) SFinite.weightSpace)
    (density : Hom (QuasiBorel.Space.product (space state) (space auxiliary)) SFinite.weightSpace)
    (targets : ∀ point, ∃ weight : NNReal,
      meaning targetDensity targetSafe (point, input) =
          Laws.unit .prob (space (.real .nonneg)) weight ∧
        ENNReal.finite weight = target point)
    (draws : ∀ point drawn, ∃ weight : NNReal,
      meaning auxiliaryDensity densitySafe (drawn, point, input) =
          Laws.unit .prob (space (.real .nonneg)) weight ∧
        ENNReal.finite weight = density (point, drawn)) :
    sectionLaw (Hom.comp (Laws.embed .prob (space state))
        (meaning (involutive.body auxiliaryCode involution targetDensity auxiliaryDensity)
          stepSafe)) input =
      SFinite.involutiveStep
        (sectionLaw (Hom.comp (Laws.embed .prob (space auxiliary))
          (meaning auxiliaryCode auxiliarySafe)) input)
        (involutionAt involutionSafe input) (acceptance target density) := by
  have forwardSafe : Ch.Meaning.Safe (forwardFlux (auxiliary := auxiliary) targetDensity
      auxiliaryDensity) Measure.Set.univ :=
    Safe.bind (Safe.rename _ _ targetSafe)
      (Safe.bind (Safe.rename _ _ densitySafe) (Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _))))
  have reverseSafe : Ch.Meaning.Safe (reverseFlux (auxiliary := auxiliary) targetDensity
      auxiliaryDensity) Measure.Set.univ :=
    Safe.bind (Safe.rename _ _ targetSafe)
      (Safe.bind (Safe.rename _ _ densitySafe) (Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _))))
  have drawSafe : Ch.Meaning.Safe (Phrase.bind (Uniform : Code ((.real .nonneg) :: auxiliary ::
      state :: .product state auxiliary :: (.real .nonneg) :: auxiliary :: state ::
      context) .prob _) (Phrase.ret Code.involutiveMove)) Measure.Set.univ :=
    Safe.bind (Safe.prim _ Safe.argsNil) (Safe.ret moveSafe)
  have imageSafe : Ch.Meaning.Safe (afterImage targetDensity auxiliaryDensity) Measure.Set.univ :=
    Safe.bind reverseSafe drawSafe
  have secondSafe : Ch.Meaning.Safe (Phrase.bind
      (Phrase.ret (Val.snd (.var (.tail .head) : Val (state :: .product state auxiliary ::
        (.real .nonneg) :: auxiliary :: state :: context) _)))
      (afterImage targetDensity auxiliaryDensity)) Measure.Set.univ :=
    Safe.bind (Safe.ret (Safe.projectSecond (Safe.var _))) imageSafe
  have firstSafe : Ch.Meaning.Safe (Phrase.bind
      (Phrase.ret (Val.fst (.var .head : Val (.product state auxiliary ::
        (.real .nonneg) :: auxiliary :: state :: context) _)))
      (Phrase.bind
        (Phrase.ret (Val.snd (.var (.tail .head) : Val (state :: .product state auxiliary ::
          (.real .nonneg) :: auxiliary :: state :: context) _)))
        (afterImage targetDensity auxiliaryDensity))) Measure.Set.univ :=
    Safe.bind (Safe.ret (Safe.projectFirst (Safe.var _))) secondSafe
  have involutedSafe : Ch.Meaning.Safe (Phrase.bind (Phrase.ret (involution.weaken (.real .nonneg)))
      (Phrase.bind
        (Phrase.ret (Val.fst (.var .head : Val (.product state auxiliary ::
          (.real .nonneg) :: auxiliary :: state :: context) _)))
        (Phrase.bind
          (Phrase.ret (Val.snd (.var (.tail .head) : Val (state :: .product state auxiliary ::
            (.real .nonneg) :: auxiliary :: state :: context) _)))
          (afterImage targetDensity auxiliaryDensity)))) Measure.Set.univ :=
    Safe.bind (Safe.ret (Safe.rename _ _ involutionSafe)) firstSafe
  have afterSafe : Ch.Meaning.Safe (afterDraw involution targetDensity auxiliaryDensity)
      Measure.Set.univ :=
    Safe.bind forwardSafe involutedSafe
  apply Hom.ext
  intro point
  change Laws.embed .prob (space state)
    (meaning (Phrase.bind auxiliaryCode (afterDraw involution targetDensity auxiliaryDensity))
      stepSafe (point, input)) = _
  erw [bind_embed_everywhere _ _ stepSafe auxiliarySafe afterSafe]
  rw [SFinite.involutiveStep_apply]
  change _ = SFinite.map _ (SFinite.bind (SFinite.map
    (QuasiBorel.Space.pairLeft (space state) (space auxiliary) point) _) _)
  rw [SFinite.bind_map, SFinite.map_bind]
  refine SFinite.bind_congr rfl fun drawn => ?_
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro set setMeasurable
  obtain ⟨outer, outerAt, outerIs⟩ := targets point
  obtain ⟨inner, innerAt, innerIs⟩ := draws point drawn
  let image := meaning involution involutionSafe (drawn, point, input)
  obtain ⟨backOuter, backOuterAt, backOuterIs⟩ := targets image.1
  obtain ⟨backInner, backInnerAt, backInnerIs⟩ := draws image.1 image.2
  have forward : Laws.embed .prob (space (.real .nonneg))
      (meaning (forwardFlux targetDensity auxiliaryDensity) forwardSafe (drawn, point, input)) =
        SFinite.pure _ (NNReal.mul inner outer) :=
    product_law (Safe.rename _ _ targetSafe) (Safe.rename _ _ densitySafe) forwardSafe _ outer inner
      ((Ch.Meaning.Safe.Meaning.weaken _ targetSafe _ drawn (point, input)).trans outerAt)
      ((Ch.Meaning.Safe.Meaning.weaken (bound := .real .nonneg) _ densitySafe _ outer
        (drawn, point, input)).trans innerAt)
  have backward : Laws.embed .prob (space (.real .nonneg))
      (meaning (reverseFlux targetDensity auxiliaryDensity) reverseSafe
        (image.2, image.1, image, NNReal.mul inner outer, drawn, point, input)) =
        SFinite.pure _ (NNReal.mul backInner backOuter) :=
    product_law (Safe.rename _ _ targetSafe) (Safe.rename _ _ densitySafe) reverseSafe _
      backOuter backInner
      ((Ch.Meaning.Safe.Meaning.rename_at _ targetSafe
        Syntax.Binding.Renaming.involutiveReverseTarget (Safe.rename _ _ targetSafe) _
        (image.1, input) fun boundVar => by rcases boundVar with _ | _ <;> rfl).trans backOuterAt)
      ((Ch.Meaning.Safe.Meaning.rename_at _ densitySafe
        Syntax.Binding.Renaming.involutiveReverseAuxiliary (Safe.rename _ _ densitySafe) _
        (image.2, image.1, input) fun boundVar => by rcases boundVar with _ | _ | _ <;> rfl).trans
        backInnerAt)
  change (Laws.embed .prob (space state) (meaning _ afterSafe (drawn, point, input))).val set = _
  erw [bind_embed_everywhere _ _ afterSafe forwardSafe involutedSafe, forward, SFinite.pure_bind]
  change (Laws.embed .prob (space state)
    (meaning _ involutedSafe (NNReal.mul inner outer, drawn, point, input))).val set = _
  erw [bind_ret_law (Safe.rename _ _ involutionSafe) firstSafe involutedSafe,
    Ch.Meaning.Safe.Meaning.weaken _ involutionSafe]
  erw [bind_ret_law (Safe.projectFirst (Safe.var _)) secondSafe firstSafe]
  erw [bind_ret_law (Safe.projectSecond (Safe.var _)) imageSafe secondSafe]
  erw [Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Ch.Meaning.Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
  change (Laws.embed .prob (space state) (meaning _ imageSafe
    (image.2, image.1, image, NNReal.mul inner outer, drawn, point, input))).val set = _
  erw [bind_embed_everywhere _ _ imageSafe reverseSafe drawSafe, backward, SFinite.pure_bind]
  erw [bind_embed_everywhere _ _ drawSafe (Safe.prim _ Safe.argsNil) (Safe.ret moveSafe)]
  have drawn' : SFinite.bind
      (Laws.embed .prob (space (.real .unitInterval))
        (meaning (Uniform : Code ((.real .nonneg) :: auxiliary :: state ::
            .product state auxiliary :: (.real .nonneg) :: auxiliary :: state :: context) .prob
            (.real .unitInterval))
          (Safe.prim _ Safe.argsNil)
          (NNReal.mul backInner backOuter, image.2, image.1, image, NNReal.mul inner outer, drawn,
            point, input)))
      (Hom.comp (Laws.embed .prob (space state))
        (Hom.comp (meaning (Phrase.ret Code.involutiveMove) (Safe.ret moveSafe))
          (QuasiBorel.Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval))
              (environment ((.real .nonneg) :: auxiliary :: state ::
                .product state auxiliary :: (.real .nonneg) :: auxiliary :: state :: context))
              (NNReal.mul backInner backOuter, image.2, image.1, image, NNReal.mul inner outer,
                drawn, point, input))))) =
      SFinite.map
        (Hom.comp (meaning Code.involutiveMove moveSafe)
          (QuasiBorel.Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval))
              (environment ((.real .nonneg) :: auxiliary :: state ::
                .product state auxiliary :: (.real .nonneg) :: auxiliary :: state :: context))
              (NNReal.mul backInner backOuter, image.2, image.1, image, NNReal.mul inner outer,
                drawn, point, input))))
        (SFinite.ofProbability Space.Primitive.uniformLaw) :=
    SFinite.bind_congr
      (by
        show Laws.embed .prob (space (.real .unitInterval))
          (meaning (context := (.real .nonneg) :: auxiliary :: state ::
              .product state auxiliary :: (.real .nonneg) :: auxiliary :: state :: context)
            (Phrase.prim Prim.uniform Phrase.argsNil) (Safe.prim _ Safe.argsNil)
            (NNReal.mul backInner backOuter, image.2, image.1, image, NNReal.mul inner outer,
              drawn, point, input)) = _
        rw [Ch.Meaning.Safe.Rules.prim_apply _ _ _ Safe.argsNil]
        rfl)
      fun draw =>
        (congrArg (Laws.embed .prob (space state))
          (Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ moveSafe _)).trans
          (Ch.Meaning.Space.Laws.embed_unit .prob _)
  refine (congrArg (fun law : SFinite.Law (space state) => law.val set) drawn').trans ?_
  have forwardIs : Hom.comp (extendedDensity target density)
      (QuasiBorel.Space.first (QuasiBorel.Space.product (space state) (space auxiliary))
        (QuasiBorel.Space.product (space state) (space auxiliary)))
      (((point, drawn) : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier),
        involutionAt involutionSafe input (point, drawn)) =
      ENNReal.finite (NNReal.mul inner outer) := by
    rw [← ENNReal.finite_mul_finite, innerIs, outerIs]
    rfl
  have backwardIs : Hom.comp (extendedDensity target density)
      (QuasiBorel.Space.first (QuasiBorel.Space.product (space state) (space auxiliary))
        (QuasiBorel.Space.product (space state) (space auxiliary)))
      (involutionAt involutionSafe input (point, drawn),
        ((point, drawn) : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier)) =
      ENNReal.finite (NNReal.mul backInner backOuter) := by
    rw [← ENNReal.finite_mul_finite, backInnerIs, backOuterIs]
    rfl
  have accepts : acceptance target density
      (((point, drawn) : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier),
        involutionAt involutionSafe input (point, drawn)) =
      Probability.Inference.metropolisAccept
        (fun value : (space (.real .all)).Carrier => value.val)
        (Space.Operations.unaryValue (UnaryOp.widen (d := .nonneg) (e := .all) (by decide))
            (NNReal.mul inner outer),
          Space.Operations.unaryValue (UnaryOp.widen (d := .nonneg) (e := .all) (by decide))
            (NNReal.mul backInner backOuter)) := by
    unfold acceptance SFinite.hastingsAccept Probability.Inference.involutiveAccept
      Probability.Inference.metropolisAccept
    dsimp only [Hom.apply] at forwardIs backwardIs ⊢
    rw [forwardIs, backwardIs]
    rfl
  change _ = (SFinite.map (QuasiBorel.Space.first (space state) (space auxiliary))
    (SFinite.metropolisHastings (SFinite.deterministic (involutionAt involutionSafe input))
      (acceptance target density) (point, drawn))).val set
  conv =>
    rhs
    rw [SFinite.map_val, Measure.Measure.map_apply _ _ _ @setMeasurable,
      SFinite.metropolisHastings_deterministic_val _ _ _
        ((QuasiBorel.Space.first (space state) (space auxiliary)).toMeasurable @setMeasurable)]
  rw [accepts]
  exact MCMC.Invariant.Flux.uniformMove_apply _ image.1 point _ _
    (fun draw => by
      show meaning (Code.involutiveMove (context := context) (state := state)
        (auxiliary := auxiliary)) moveSafe
        (draw, NNReal.mul backInner backOuter, image.2, image.1, image, NNReal.mul inner outer,
          drawn, point, input) = _
      rw [move_apply]
      rfl)
    @setMeasurable

end Reading

/-! ### The rule at the law -/

section At

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Ch.Meaning.Safe.Meaning (meaning)
open MCMC.Invariant.Law (sectionLaw invariantAt)
open Density.Law (densityCodeAt sectionWeight)
open Weighted.Law (extendEncoding)
open RePPL.Inference.MCMC.Reading (codeExhibit_safe)
open Probability.Real (NNReal ENNReal)

variable {context : Ctx} {state auxiliary : Ty} {grade : Grade} {X : Core.Law.QSpace}

/-- An auxiliary density over a draw beside a state and a parameter, read at
one parameter as a weight of the state and the draw. -/
noncomputable def drawWeight
    (density : Hom (QuasiBorel.Space.product (space auxiliary)
      (QuasiBorel.Space.product (space state) X)) SFinite.weightSpace)
    (x : X.Carrier) :
    Hom (QuasiBorel.Space.product (space state) (space auxiliary)) SFinite.weightSpace :=
  Hom.comp density
    (QuasiBorel.Space.pair (QuasiBorel.Space.second (space state) (space auxiliary))
      (QuasiBorel.Space.pair (QuasiBorel.Space.first (space state) (space auxiliary))
        (Hom.constant _ X x)))

/-- THE INVOLUTIVE RULE AT THE LAW. A density code for the model against `ν`,
a density code for the auxiliary kernel against `μ`, and an involution of the
state beside the auxiliary value that, at every encoded environment, is an
involution and preserves `ν ⊗ μ`, answer invariance with the involutive step.
It holds at any context, grade, state type, auxiliary type and encoding. -/
@[macro_inline, trust_claim] def involutiveAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space state)}
    {auxiliaryReference : X.Carrier → SFinite.Law (space auxiliary)}
    {drawReference : (QuasiBorel.Space.product (space state) X).Carrier →
      SFinite.Law (space auxiliary)}
    {model : Code context grade state} {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    (involution : Val (auxiliary :: state :: context) (.product state auxiliary))
    (targetDensity : Core.Law.LawAnswer (densityCodeAt encode state reference) model)
    (sameReference : ∀ point, drawReference point = auxiliaryReference point.2)
    (auxiliaryDensity : Core.Law.LawAnswer
      (densityCodeAt (extendEncoding state encode) auxiliary drawReference) auxiliaryCode)
    (auxiliarySafe : Ch.Meaning.Safe auxiliaryCode Measure.Set.univ)
    (involutionSafe : Ch.Meaning.Safe involution Measure.Set.univ)
    (involutes : ∀ x point, involutionAt involutionSafe (encode x)
      (involutionAt involutionSafe (encode x) point) = point)
    (preserves : ∀ x, SFinite.map (involutionAt involutionSafe (encode x))
        (SFinite.product (space state) (space auxiliary) (reference x, auxiliaryReference x)) =
      SFinite.product (space state) (space auxiliary) (reference x, auxiliaryReference x)) :
    Core.Law.LawAnswer (invariantAt encode state) model where
  exhibit := involutive.body auxiliaryCode involution targetDensity.exhibit auxiliaryDensity.exhibit
  holds := by
    have stepSafe := body_safe auxiliarySafe involutionSafe (codeExhibit_safe targetDensity)
      (codeExhibit_safe auxiliaryDensity)
    obtain ⟨_, targetRealized⟩ := targetDensity.realization
    obtain ⟨_, drawRealized⟩ := auxiliaryDensity.realization
    obtain ⟨_, auxiliaryTarget⟩ :=
      (Core.Law.sem_churchLaw_iff _ _).mp auxiliaryDensity.denotation
    refine ⟨targetDensity.target, _, targetDensity.denotation, fun x => ?_, ⟨stepSafe, rfl⟩⟩
    rw [body_sectionLaw auxiliarySafe involutionSafe (codeExhibit_safe targetDensity)
      (codeExhibit_safe auxiliaryDensity) stepSafe (encode x)
      (sectionWeight targetDensity.witness x) (drawWeight auxiliaryDensity.witness x)
      (fun point => targetRealized x point) (fun point drawn => drawRealized (point, x) drawn),
      Density.Law.target_eq targetDensity x]
    have weighs : ∀ pair : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier,
        ∃ weight : NNReal, extendedDensity (sectionWeight targetDensity.witness x)
          (drawWeight auxiliaryDensity.witness x) pair = ENNReal.finite weight := by
      intro pair
      obtain ⟨outer, _, outerIs⟩ := targetRealized x pair.1
      obtain ⟨inner, _, innerIs⟩ := drawRealized (pair.1, x) pair.2
      refine ⟨NNReal.mul inner outer, ?_⟩
      rw [← ENNReal.finite_mul_finite, innerIs, outerIs]
      rfl
    refine SFinite.involutive_invariant _ _ _ _
      (SFinite.product (space state) (space auxiliary) (reference x, auxiliaryReference x))
      (extendedDensity (sectionWeight targetDensity.witness x)
        (drawWeight auxiliaryDensity.witness x))
      ?_ (involutes x) (preserves x) (fun pair => ?_)
      (fun point => SFinite.ofProbability_probability _)
      (fun pair => by
        unfold acceptance SFinite.hastingsAccept
        dsimp only [Hom.apply]
        exact Probability.Inference.involutiveAccept_le_one _ _ _)
    · refine SFinite.extended_density (reference x) (auxiliaryReference x) _ _ _ fun point => ?_
      change Laws.embed .prob (space auxiliary)
          (meaning auxiliaryCode auxiliarySafe (point, encode x)) = _
      rw [← sameReference (point, x)]
      have drawn := Density.Law.target_eq auxiliaryDensity (point, x)
      rw [auxiliaryTarget] at drawn
      exact drawn
    · exact SFinite.hastingsAccept_balanced
        (Hom.comp (extendedDensity (sectionWeight targetDensity.witness x)
            (drawWeight auxiliaryDensity.witness x))
          (QuasiBorel.Space.first (QuasiBorel.Space.product (space state) (space auxiliary))
            (QuasiBorel.Space.product (space state) (space auxiliary)))) (fun pair => by
        obtain ⟨weight, is⟩ := weighs pair.1
        change ENNReal.ofReal (ENNReal.toReal (extendedDensity (sectionWeight targetDensity.witness x)
            (drawWeight auxiliaryDensity.witness x) pair.1)) =
          extendedDensity (sectionWeight targetDensity.witness x)
            (drawWeight auxiliaryDensity.witness x) pair.1
        rw [is]
        exact ENNReal.ofReal_toReal_finite _) pair
        (involutionAt involutionSafe (encode x) pair)

end At

/-! ### From the first-order obligations to the law -/

section Bridge

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Space.Types
open Ch.Meaning.Space.Comparison (toAtomic ofAtomic)

variable {context : Ctx} {state auxiliary : Ty} {environment : FirstOrderContext context}
  {stateType : FirstOrder state} {auxiliaryType : FirstOrder auxiliary}
  {involution : Val (auxiliary :: state :: context) (.product state auxiliary)}

/-- The involution's law-level map, carried to the first-order carriers, is
its first-order map at the environment carried there. -/
theorem involutionAt_toAtomic (pure : Pure involution)
    (safe : Ch.Meaning.Safe involution Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (point : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier) :
    toAtomic (FirstOrder.product stateType auxiliaryType) (involutionAt safe input point) =
      involutionMap involution pure
        (Ch.Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
        (toAtomic stateType point.1, toAtomic auxiliaryType point.2) :=
  Ch.Meaning.Safe.FirstOrder.toAtomic_meaning
    (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType environment))
    (FirstOrder.product stateType auxiliaryType) involution pure safe (point.2, point.1, input)

/-- An involution at the law where the involution, carried to the first-order
carriers, is a first-order involution `map`. The context is arbitrary; only the
state and the auxiliary value are first-order. -/
theorem involutes_of_conjugate (stateType : FirstOrder state) (auxiliaryType : FirstOrder auxiliary)
    (safe : Ch.Meaning.Safe involution Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (map : state.denote base × auxiliary.denote base → state.denote base × auxiliary.denote base)
    (conjugate : ∀ point, toAtomic (FirstOrder.product stateType auxiliaryType)
      (involutionAt safe input point) = map (toAtomic stateType point.1, toAtomic auxiliaryType point.2))
    (involutive : ∀ point, map (map point) = point)
    (point : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier) :
    involutionAt safe input (involutionAt safe input point) = point := by
  refine (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic
    (FirstOrder.product stateType auxiliaryType) _).symm.trans ?_
  refine Eq.trans ?_ (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic
    (FirstOrder.product stateType auxiliaryType) point)
  congr 1
  rw [conjugate]
  change map (toAtomic (FirstOrder.product stateType auxiliaryType)
      (involutionAt safe input point)) = _
  rw [conjugate, involutive]
  rfl

/-- A first-order involution is an involution at the law. -/
theorem involutes_of_firstOrder (evidence : FirstOrderContext context)
    (stateType : FirstOrder state) (auxiliaryType : FirstOrder auxiliary) (pure : Pure involution)
    (safe : Ch.Meaning.Safe involution Measure.Set.univ)
    (involutive : ∀ input point, involutionMap involution pure input
      (involutionMap involution pure input point) = point)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (point : (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier) :
    involutionAt safe input (involutionAt safe input point) = point :=
  involutes_of_conjugate stateType auxiliaryType safe input _
    (involutionAt_toAtomic (environment := evidence) pure safe input) (involutive _) point

/-- The product of two measures' laws is the law of their product measure. -/
theorem product_ofMeasure (stateType : FirstOrder state) (auxiliaryType : FirstOrder auxiliary)
    (first : Measure.Measure stateType.space) (second : Measure.Measure auxiliaryType.space)
    (firstFinite : Measure.Measure.SFinite first) (secondFinite : Measure.Measure.SFinite second) :
    SFinite.product (space state) (space auxiliary)
        (Ch.Meaning.FirstOrder.Values.ofMeasure stateType first firstFinite,
          Ch.Meaning.FirstOrder.Values.ofMeasure auxiliaryType second secondFinite) =
      Ch.Meaning.FirstOrder.Values.ofMeasure (FirstOrder.product stateType auxiliaryType)
        (Measure.Measure.prod first second secondFinite)
        (Measure.Measure.SFinite.prod firstFinite secondFinite) := by
  apply SFinite.Law.ext
  rw [SFinite.product_apply, SFinite.bind_val]
  change (first.map (ofAtomic stateType) (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable
      stateType)).bind _ =
    (first.bind (Measure.Kernel.attach (Measure.Kernel.const _ second) _)).map
      (ofAtomic (FirstOrder.product stateType auxiliaryType))
      (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable _)
  rw [Measure.Measure.bind_map, Measure.Measure.map_bind]
  congr 1
  apply Measure.Kernel.ext
  intro value
  change (SFinite.strength (space state) (space auxiliary)
      (ofAtomic stateType value,
        Ch.Meaning.FirstOrder.Values.ofMeasure auxiliaryType second secondFinite)).val =
    (second.map (fun drawn => (value, drawn)) _).map
      (ofAtomic (FirstOrder.product stateType auxiliaryType)) _
  rw [SFinite.strength_val]
  change (second.map (ofAtomic auxiliaryType) (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable
      auxiliaryType)).map _ _ = _
  rw [Measure.Measure.map_comp, Measure.Measure.map_comp]
  rfl

/-- A map at the law that, carried to the first-order carriers, is a measurable
`map` preserving the product of two measures preserves the product of their
laws. The context is arbitrary; only the state and the auxiliary value are
first-order. -/
theorem preserves_of_conjugate (stateType : FirstOrder state) (auxiliaryType : FirstOrder auxiliary)
    (safe : Ch.Meaning.Safe involution Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (map : state.denote base × auxiliary.denote base → state.denote base × auxiliary.denote base)
    (mapMeasurable : MeasurableMap (Measure.Space.product stateType.space auxiliaryType.space)
      (Measure.Space.product stateType.space auxiliaryType.space) map)
    (conjugate : ∀ point, toAtomic (FirstOrder.product stateType auxiliaryType)
      (involutionAt safe input point) = map (toAtomic stateType point.1, toAtomic auxiliaryType point.2))
    (first : Measure.Measure stateType.space) (second : Measure.Measure auxiliaryType.space)
    (firstFinite : Measure.Measure.SFinite first) (secondFinite : Measure.Measure.SFinite second)
    (preserves : (Measure.Measure.prod first second secondFinite).map map mapMeasurable =
      Measure.Measure.prod first second secondFinite) :
    SFinite.map (involutionAt safe input)
        (SFinite.product (space state) (space auxiliary)
          (Ch.Meaning.FirstOrder.Values.ofMeasure stateType first firstFinite,
            Ch.Meaning.FirstOrder.Values.ofMeasure auxiliaryType second secondFinite)) =
      SFinite.product (space state) (space auxiliary)
        (Ch.Meaning.FirstOrder.Values.ofMeasure stateType first firstFinite,
          Ch.Meaning.FirstOrder.Values.ofMeasure auxiliaryType second secondFinite) := by
  rw [product_ofMeasure]
  have commutes : (fun pair => involutionAt safe input
        (ofAtomic (FirstOrder.product stateType auxiliaryType) pair)) =
      fun pair => ofAtomic (FirstOrder.product stateType auxiliaryType) (map pair) :=
    funext fun pair => by
      refine (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic
        (FirstOrder.product stateType auxiliaryType) _).symm.trans ?_
      rw [conjugate]
      congr 2
      exact Ch.Meaning.Space.Comparison.toAtomic_ofAtomic
        (FirstOrder.product stateType auxiliaryType) pair
  apply SFinite.Law.ext
  rw [SFinite.map_val]
  change ((Measure.Measure.prod first second secondFinite).map
      (ofAtomic (FirstOrder.product stateType auxiliaryType))
      (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable _)).map _ _ =
    (Measure.Measure.prod first second secondFinite).map
      (ofAtomic (FirstOrder.product stateType auxiliaryType))
      (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable _)
  have mapped : ∀ {first' second' : state.denote base × auxiliary.denote base →
        (QuasiBorel.Space.product (space state) (space auxiliary)).Carrier}
      (same : first' = second')
      (firstMeasurable : MeasurableMap (Measure.Space.product stateType.space auxiliaryType.space)
        (QuasiBorel.Space.product (space state) (space auxiliary)).toMeasurable first')
      (secondMeasurable : MeasurableMap (Measure.Space.product stateType.space auxiliaryType.space)
        (QuasiBorel.Space.product (space state) (space auxiliary)).toMeasurable second'),
      (Measure.Measure.prod first second secondFinite).map first' firstMeasurable =
        (Measure.Measure.prod first second secondFinite).map second' secondMeasurable := by
    intro _ _ same _ _
    subst same
    rfl
  rw [Measure.Measure.map_comp]
  have atomicMeasurable : MeasurableMap (Measure.Space.product stateType.space auxiliaryType.space)
      (QuasiBorel.Space.product (space state) (space auxiliary)).toMeasurable
      (ofAtomic (FirstOrder.product stateType auxiliaryType)) :=
    Ch.Meaning.FirstOrder.Values.ofAtomic_measurable (FirstOrder.product stateType auxiliaryType)
  refine (mapped commutes _ (MeasurableMap.comp @atomicMeasurable @mapMeasurable)).trans ?_
  rw [← Measure.Measure.map_comp _ _ _ @mapMeasurable @atomicMeasurable, preserves]

/-- A first-order involution that preserves the product of two measures
preserves the product of their laws. -/
theorem preserves_of_firstOrder (evidence : FirstOrderContext context)
    (stateType : FirstOrder state) (auxiliaryType : FirstOrder auxiliary) (pure : Pure involution)
    (safe : Ch.Meaning.Safe involution Measure.Set.univ)
    (measurable : ValueMeasurable
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType evidence))
      (FirstOrder.product stateType auxiliaryType) involution pure)
    (first : Measure.Measure stateType.space) (second : Measure.Measure auxiliaryType.space)
    (firstFinite : Measure.Measure.SFinite first) (secondFinite : Measure.Measure.SFinite second)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (preserves : (Measure.Measure.prod first second secondFinite).map
        (involutionMap involution pure
          (Ch.Meaning.FirstOrder.Values.toAtomicEnvironment evidence input))
        (involutionMap_measurable (environment := evidence) measurable _) =
      Measure.Measure.prod first second secondFinite) :
    SFinite.map (involutionAt safe input)
        (SFinite.product (space state) (space auxiliary)
          (Ch.Meaning.FirstOrder.Values.ofMeasure stateType first firstFinite,
            Ch.Meaning.FirstOrder.Values.ofMeasure auxiliaryType second secondFinite)) =
      SFinite.product (space state) (space auxiliary)
        (Ch.Meaning.FirstOrder.Values.ofMeasure stateType first firstFinite,
          Ch.Meaning.FirstOrder.Values.ofMeasure auxiliaryType second secondFinite) :=
  preserves_of_conjugate stateType auxiliaryType safe input _
    (involutionMap_measurable (environment := evidence) measurable _)
    (involutionAt_toAtomic (environment := evidence) pure safe input) first second firstFinite
    secondFinite preserves

end Bridge

/-! ### The encoded rule -/

section Encoded

open Probability Probability.QuasiBorel
open Density.Kernel (codeToLaw)
open Density.Law (codeReindex)
open Exact.Encoded (lawEncoding atomicExtension lawEncoding_extend)

variable {α : Type} {source : Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {encoding : Exact.Encoded.Encoding source environment}
  {grade : Grade} {state auxiliary : Ty} {stateType : FirstOrder state}
  {auxiliaryType : FirstOrder auxiliary}

/-- The involutive rule from the encoded density answers `derive` delivers and
the first-order obligations on the involution: `involutiveAt` with both
density codes read at the law, the involution's obligations carried to the
law (`involutes_of_firstOrder`, `preserves_of_firstOrder`). -/
@[macro_inline, trust_claim] noncomputable def involutiveLaw
    {model : Code context grade state} {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    {reference : Kernel source stateType.space}
    {auxiliaryReference : Kernel source auxiliaryType.space}
    [referenceFinite : Weighted.Answer.SFiniteReference reference]
    [auxiliaryFinite : Weighted.Answer.SFiniteReference auxiliaryReference]
    (involution : Val (auxiliary :: state :: context) (.product state auxiliary))
    (targetDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment stateType grade
      model reference encoding)
    (auxiliaryDensity : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source stateType.space) (FirstOrderContext.cons stateType environment)
      auxiliaryType .prob auxiliaryCode
      (auxiliaryReference.precomp (fun pair => pair.1) (Space.first_measurable source stateType.space))
      (Exact.Encoded.Encoding.extend stateType (inner := encoding)))
    (auxiliaryMeaning : Ch.Meaning.Safe auxiliaryCode Measure.Set.univ)
    (involutionPure : Pure involution)
    (involutionMeasurable : ValueMeasurable
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType environment))
      (FirstOrder.product stateType auxiliaryType) involution involutionPure)
    (involutive : ∀ input point, involutionMap involution involutionPure input
      (involutionMap involution involutionPure input point) = point)
    (preserves : ∀ parameter,
      (Measure.prod (reference parameter) (auxiliaryReference parameter)
        (auxiliaryFinite.finite parameter)).map
        (involutionMap involution involutionPure (encoding.encode parameter))
        (involutionMap_measurable (environment := environment) involutionMeasurable
          (encoding.encode parameter)) =
      Measure.prod (reference parameter) (auxiliaryReference parameter)
        (auxiliaryFinite.finite parameter)) :
    Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt (lawEncoding encoding.measurable) state) model :=
  involutiveAt involution (codeToLaw targetDensity referenceFinite.finite) (fun _ => rfl)
    (codeReindex (atomicExtension stateType)
      (encode' := Weighted.Law.extendEncoding state (lawEncoding encoding.measurable))
      (lawEncoding_extend stateType encoding)
      (codeToLaw auxiliaryDensity fun point => auxiliaryFinite.finite point.1))
    auxiliaryMeaning (Ch.Meaning.Safe.of_pure involutionPure (region := Measure.Set.univ))
    (fun _ point => involutes_of_firstOrder environment stateType auxiliaryType involutionPure _
      involutive _ point)
    (fun parameter => preserves_of_firstOrder environment stateType auxiliaryType involutionPure _
      involutionMeasurable _ _ _ _ _ (by
        rw [show Ch.Meaning.FirstOrder.Values.toAtomicEnvironment environment
            (lawEncoding encoding.measurable parameter) = encoding.encode parameter from
          Ch.Meaning.FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment environment _]
        exact preserves parameter))

end Encoded

/-! ### The contract -/

/-- The involutive contract: the rule at the law (`involutiveLaw`), its density
codes read through `codeToLaw` and the involution's first-order obligations
carried to the law. -/
contract involutive by
  exact involutiveLaw involution targetDensity auxiliaryDensity auxiliaryMeaning involutionPure
    involutionMeasurable involutive preserves |>.holds

attribute [api rules] involutive

end RePPL.Inference.MCMC.Involutive
