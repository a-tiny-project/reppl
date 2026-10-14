import RePPL.Ag.Templates.Importance
import RePPL.Ag.Templates.Requests
import RePPL.Ag.Continuous.MCMC
import RePPL.Ag.Continuous.Presentation
import Problib.Inference.Involutive
import Problib.Measure.Kernel.Product.Density

/-! The involutive template: one accept/reject step from an auxiliary draw and
an involution.

One step from a state `x` draws `v` from the auxiliary kernel `q x`, reads the
forward flux `F(x, v) = q(v ∣ x) · w(x)`, maps the pair through the involution
`(y, v') = φ(x, v)`, reads the reverse flux `F(y, v')`, draws a Uniform `u`,
and moves to `y` when `u · F(x, v) < F(y, v')`. Here `w` is the target's
density against `ν` and `q(v ∣ x)` the auxiliary density against `μ`.

The parameters are the auxiliary kernel, the involution over the state and the
auxiliary value, and the two references. The premises are the two densities.
The obligations are the references' s-finiteness, the involution's purity and
measurability, that it is an involution, and that it preserves `ν ⊗ μ`. The
contract is Problib's `involutive_invariant_of_reference`, lifted once.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure
open Ch Ch.Semantics RePPL.Ag.Continuous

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
      (Space.product stateType.space auxiliaryType.space)
      (involutionMap involution pure input) :=
  MeasurableMap.comp measurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _) (MeasurableMap.constant _ _ input)))

/-- The involutive template. -/
template involutive {X V} {model : X} : InvariantSampler model where
  parameters  (auxiliary : X ⊢ Prob V) (involution : X, V ⊢ X × V)
              {reference : Measure X} {auxiliaryReference : Measure V}
  premises    (targetDensity : Density model reference)
              (auxiliaryDensity : Density auxiliary auxiliaryReference)
              (modelMeaning : Interpreted model)
              (auxiliaryMeaning : Interpreted auxiliary)
  obligations [referenceFinite : SFiniteReference reference]
              [auxiliaryFinite : SFiniteReference auxiliaryReference]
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
  body        ch% x ⊢ do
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

end RePPL.Ag.Templates

namespace RePPL.Ch

/-- The reverse flux reads the target's density at the image state. -/
def Renaming.involutiveReverseTarget {context : Ctx} {state auxiliary : Ty} :
    Renaming (state :: context)
      (auxiliary :: state :: .product state auxiliary :: .nnreal :: auxiliary :: state ::
        context) :=
  Renaming.skip auxiliary (Renaming.lift (Renaming.skip (.product state auxiliary)
    (Renaming.skip .nnreal (Renaming.skip auxiliary (Renaming.weaken state)))))

/-- The reverse flux reads the auxiliary density at the image pair. -/
def Renaming.involutiveReverseAuxiliary {context : Ctx} {state auxiliary : Ty} :
    Renaming (auxiliary :: state :: context)
      (.nnreal :: auxiliary :: state :: .product state auxiliary :: .nnreal :: auxiliary ::
        state :: context) :=
  Renaming.skip .nnreal (Renaming.lift (Renaming.lift (Renaming.skip (.product state auxiliary)
    (Renaming.skip .nnreal (Renaming.skip auxiliary (Renaming.weaken state))))))

/-- Move to the image state when `u · F(x, v) < F(y, w)`, and otherwise stay.
The context holds `u`, the reverse flux, `w`, `y`, the image pair, the forward
flux, `v` and `x`, in that order. -/
def Code.involutiveMove {context : Ctx} {state auxiliary : Ty} :
    Val (.unitInterval :: .nnreal :: auxiliary :: state :: .product state auxiliary ::
      .nnreal :: auxiliary :: state :: context) state :=
  .ite (.realLt
      (.realMul (.intervalToReal (.var .head))
        (.nnrealToReal (.var (.tail (.tail (.tail (.tail (.tail .head))))))))
      (.nnrealToReal (.var (.tail .head))))
    (.var (.tail (.tail (.tail .head))))
    (.var (.tail (.tail (.tail (.tail (.tail (.tail (.tail .head))))))))

/-- The template body draws the auxiliary value, reads the forward flux, maps
the pair, reads the reverse flux at the image, and moves on a Uniform draw. -/
theorem Code.involutiveStep_eq {context : Ctx} {state auxiliary : Ty}
    (auxiliaryCode : (context, state) ⊢ Prob auxiliary)
    (involution : Val (auxiliary :: state :: context) (.product state auxiliary))
    (targetDensity : (context, state) ⊢ Prob ℝ≥0)
    (auxiliaryDensity : Code (auxiliary :: state :: context) .prob .nnreal) :
    RePPL.Ag.Templates.involutive.body auxiliaryCode involution targetDensity auxiliaryDensity =
      .bind auxiliaryCode
        (.bind (.bind (targetDensity.weaken auxiliary)
            (.bind (auxiliaryDensity.weaken .nnreal)
              (.ret (.nnrealMul (.var .head) (.var (.tail .head))))))
          (.bind (.ret (involution.weaken .nnreal))
            (.bind (.ret (Val.fst (.var .head)))
              (.bind (.ret (Val.snd (.var (.tail .head))))
                (.bind (.bind (targetDensity.rename Renaming.involutiveReverseTarget)
                    (.bind (auxiliaryDensity.rename Renaming.involutiveReverseAuxiliary)
                      (.ret (.nnrealMul (.var .head) (.var (.tail .head))))))
                  (.bind Uniform (.ret Code.involutiveMove))))))) :=
  rfl

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction Problib.Inference
open Problib.Measure.Real (Carrier uniform01 UnitInterval unitBorel borel unitInclusion
  unitInclusion_measurable uniform01_univ uniform01_isProbability measurable_lt measurable_mul)
open RePPL.Ag.Continuous (dirac_bind_apply map_congr_fun)
open RePPL.Ag.Templates (involutionMap involutionMap_measurable)

open Classical in
/-- The move-or-stay value at a Uniform draw, both fluxes, the image and the
current pair. -/
theorem involutiveMove_eval {context : Ctx} {state auxiliary : Ty}
    (pure : Pure (Code.involutiveMove (context := context) (state := state)
      (auxiliary := auxiliary)))
    (draw : (ty% 𝕀).denote base) (reverse forward : NNReal) (image : state.denote base)
    (imageAuxiliary : auxiliary.denote base)
    (pair : state.denote base × auxiliary.denote base) (drawn : auxiliary.denote base)
    (current : state.denote base) (input : Env base context) :
    Code.involutiveMove.eval base pure
        (draw, (reverse, (imageAuxiliary, (image, (pair, (forward, (drawn, (current, input)))))))) =
      if Dedekind.lt (Dedekind.mul draw.val forward.toReal) reverse.toReal
      then image else current := by
  unfold Code.involutiveMove
  simp only [Phrase.eval]
  split
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) _ = true at test
    simp only [boolIndicator, decide_eq_true_eq] at test
    exact (ite_eq_left test).symm
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) _ = false at test
    simp only [boolIndicator, decide_eq_false_iff_not] at test
    exact (ite_eq_right test).symm

theorem Code.involutiveMove_pure {context : Ctx} {state auxiliary : Ty}
    (total : state.total = true) :
    Pure (Code.involutiveMove (context := context) (state := state) (auxiliary := auxiliary)) := by
  change Phrase.admitted _ = true
  simp_all [Code.involutiveMove, Phrase.admitted, Ty.total]

/-- The move-or-stay value is measurable in the draws and the environment. -/
theorem involutiveMove_measurable {context : Ctx} {state auxiliary : Ty}
    (environment : FirstOrderContext context) (stateType : FirstOrder state)
    (auxiliaryType : FirstOrder auxiliary) :
    ValueMeasurable
      (FirstOrderContext.cons .unitInterval (FirstOrderContext.cons .nnreal
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType
          (FirstOrderContext.cons (FirstOrder.product stateType auxiliaryType)
            (FirstOrderContext.cons .nnreal (FirstOrderContext.cons auxiliaryType
              (FirstOrderContext.cons stateType environment))))))))
      stateType Code.involutiveMove (Code.involutiveMove_pure stateType.total) := by
  intro set
  exact ValueMeasurable.ite
    (ValueMeasurable.realLt
      (ValueMeasurable.realMul
        (ValueMeasurable.intervalToReal (ValueMeasurable.var _ .head))
        (ValueMeasurable.nnrealToReal
          (ValueMeasurable.var _ (.tail (.tail (.tail (.tail (.tail .head))))))))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.var _ (.tail .head))))
    (ValueMeasurable.var _ (.tail (.tail (.tail .head))))
    (ValueMeasurable.var _ (.tail (.tail (.tail (.tail (.tail (.tail (.tail .head))))))))

/-- The reverse flux reads the target at the image state. -/
theorem involutiveReverseTarget_eval {context : Ctx} {state auxiliary : Ty}
    (imageAuxiliary : auxiliary.denote base) (image : state.denote base)
    (pair : state.denote base × auxiliary.denote base) (forward : NNReal)
    (drawn : auxiliary.denote base) (current : state.denote base) (input : Env base context) :
    Renaming.eval base (Renaming.involutiveReverseTarget (context := context) (state := state)
        (auxiliary := auxiliary))
        (imageAuxiliary, (image, (pair, (forward, (drawn, (current, input)))))) =
      ((image, input) : Env base (state :: context)) := by
  simp [Renaming.involutiveReverseTarget]

/-- The reverse flux reads the auxiliary density at the image pair. -/
theorem involutiveReverseAuxiliary_eval {context : Ctx} {state auxiliary : Ty}
    (target : NNReal) (imageAuxiliary : auxiliary.denote base) (image : state.denote base)
    (pair : state.denote base × auxiliary.denote base) (forward : NNReal)
    (drawn : auxiliary.denote base) (current : state.denote base) (input : Env base context) :
    Renaming.eval base (Renaming.involutiveReverseAuxiliary (context := context) (state := state)
        (auxiliary := auxiliary))
        (target, (imageAuxiliary, (image, (pair, (forward, (drawn, (current, input))))))) =
      ((imageAuxiliary, (image, input)) : Env base (auxiliary :: state :: context)) := by
  simp [Renaming.involutiveReverseAuxiliary]

/-- The flux `q(v ∣ x) · w(x)` read from the two densities' weights. -/
noncomputable def involutiveFluxValue {β γ : Type} (targetWeight : β → NNReal)
    (auxiliaryWeight : β × γ → NNReal) (pair : β × γ) : Carrier :=
  (NNReal.mul (auxiliaryWeight pair) (targetWeight pair.1)).toReal

namespace Interpretation

variable {context : Ctx} {state auxiliary : Ty} (environment : FirstOrderContext context)
  (stateType : FirstOrder state) (auxiliaryType : FirstOrder auxiliary)

/-- The auxiliary kernel as a kernel from states, at a fixed environment. -/
noncomputable def auxiliarySection {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    (auxiliaryInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) auxiliaryType auxiliaryCode)
    (input : Env base context) : Kernel stateType.space auxiliaryType.space :=
  auxiliaryInterpretation.meaning.kernel.precomp _
    (atEnvironment_measurable environment stateType input)

noncomputable def auxiliarySectionFinite {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    (auxiliaryInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) auxiliaryType auxiliaryCode)
    (input : Env base context) :
    Kernel.IsSFinite (auxiliarySection environment stateType auxiliaryType
      auxiliaryInterpretation input) :=
  auxiliaryInterpretation.meaning.sfinite.precomp _
    (atEnvironment_measurable environment stateType input)

/-- Interpret the forward flux from the two density codes. -/
noncomputable def involutiveFlux
    {targetDensity : (context, state) ⊢ Prob ℝ≥0}
    {auxiliaryDensity : Code (auxiliary :: state :: context) .prob .nnreal}
    (targetInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) .nnreal targetDensity)
    (auxiliaryDensityInterpretation :
      Interpretation (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons stateType environment)) .nnreal auxiliaryDensity) :
    Interpretation (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons stateType environment)) .nnreal
      (.bind (targetDensity.weaken auxiliary) (.bind (auxiliaryDensity.weaken .nnreal)
        (.ret (.nnrealMul (.var .head) (.var (.tail .head)))))) :=
  (targetInterpretation.rename _ (Renaming.weaken auxiliary)).bind
    ((auxiliaryDensityInterpretation.rename _ (Renaming.weaken .nnreal)).bind
      (ret _ (ValueMeasurable.nnrealMul (ValueMeasurable.var _ .head)
        (ValueMeasurable.var _ (.tail .head)))))

/-- Interpret the reverse flux, read at the image pair. -/
noncomputable def involutiveReverse
    {targetDensity : (context, state) ⊢ Prob ℝ≥0}
    {auxiliaryDensity : Code (auxiliary :: state :: context) .prob .nnreal}
    (targetInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) .nnreal targetDensity)
    (auxiliaryDensityInterpretation :
      Interpretation (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons stateType environment)) .nnreal auxiliaryDensity) :
    Interpretation (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType
        (FirstOrderContext.cons (FirstOrder.product stateType auxiliaryType)
          (FirstOrderContext.cons .nnreal (FirstOrderContext.cons auxiliaryType
            (FirstOrderContext.cons stateType environment)))))) .nnreal
      (.bind (targetDensity.rename Renaming.involutiveReverseTarget)
        (.bind (auxiliaryDensity.rename Renaming.involutiveReverseAuxiliary)
          (.ret (.nnrealMul (.var .head) (.var (.tail .head)))))) :=
  (targetInterpretation.rename _ Renaming.involutiveReverseTarget).bind
    ((auxiliaryDensityInterpretation.rename _ Renaming.involutiveReverseAuxiliary).bind
      (ret _ (ValueMeasurable.nnrealMul (ValueMeasurable.var _ .head)
        (ValueMeasurable.var _ (.tail .head)))))

/-- Interpret one involutive step from its auxiliary kernel, its involution and
its two density codes. -/
noncomputable def involutiveStep
    {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    {involution : Val (auxiliary :: state :: context) (.product state auxiliary)}
    {targetDensity : (context, state) ⊢ Prob ℝ≥0}
    {auxiliaryDensity : Code (auxiliary :: state :: context) .prob .nnreal}
    (auxiliaryInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) auxiliaryType auxiliaryCode)
    {involutionPure : Pure involution}
    (involutionMeasurable : ValueMeasurable
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType environment))
      (FirstOrder.product stateType auxiliaryType) involution involutionPure)
    (targetInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) .nnreal targetDensity)
    (auxiliaryDensityInterpretation :
      Interpretation (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons stateType environment)) .nnreal auxiliaryDensity) :
    Interpretation (FirstOrderContext.cons stateType environment) stateType
      (RePPL.Ag.Templates.involutive.body auxiliaryCode involution targetDensity
        auxiliaryDensity) :=
  auxiliaryInterpretation.bind
    ((involutiveFlux environment stateType auxiliaryType targetInterpretation
        auxiliaryDensityInterpretation).bind
      ((ret _ (involutionMeasurable.rename _ (Renaming.weaken .nnreal))).bind
        ((ret _ (ValueMeasurable.fst (leftType := stateType) (rightType := auxiliaryType)
            (ValueMeasurable.var _ .head))).bind
          ((ret _ (ValueMeasurable.snd (leftType := stateType) (rightType := auxiliaryType)
              (ValueMeasurable.var _ (.tail .head)))).bind
            ((involutiveReverse environment stateType auxiliaryType targetInterpretation
                auxiliaryDensityInterpretation).bind
              ((uniform _).bind (ret Code.involutiveMove
                (involutiveMove_measurable environment stateType auxiliaryType))))))))

variable {environment stateType auxiliaryType}

/-- The step's law at a state is Problib's involutive kernel for the auxiliary
kernel's section and the involution's map, with the strict acceptance of the
flux: the Uniform mass of the event the program tests. -/
theorem involutiveStep_law
    {auxiliaryCode : (context, state) ⊢ Prob auxiliary}
    {involution : Val (auxiliary :: state :: context) (.product state auxiliary)}
    {targetDensity : (context, state) ⊢ Prob ℝ≥0}
    {auxiliaryDensity : Code (auxiliary :: state :: context) .prob .nnreal}
    (auxiliaryInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) auxiliaryType auxiliaryCode)
    {involutionPure : Pure involution}
    (involutionMeasurable : ValueMeasurable
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons stateType environment))
      (FirstOrder.product stateType auxiliaryType) involution involutionPure)
    (targetInterpretation :
      Interpretation (FirstOrderContext.cons stateType environment) .nnreal targetDensity)
    (auxiliaryDensityInterpretation :
      Interpretation (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons stateType environment)) .nnreal auxiliaryDensity)
    {input : Env base context} {targetWeight : state.denote base → NNReal}
    {auxiliaryWeight : state.denote base × auxiliary.denote base → NNReal}
    (targetLaw : ∀ current, ⟦targetInterpretation⟧ (current, input) =
      Measure.dirac weightSpace (targetWeight current))
    (auxiliaryLaw : ∀ current drawn,
      ⟦auxiliaryDensityInterpretation⟧ (drawn, (current, input)) =
        Measure.dirac weightSpace (auxiliaryWeight (current, drawn)))
    (fluxMeasurable : MeasurableMap (Space.product stateType.space auxiliaryType.space) borel
      (involutiveFluxValue targetWeight auxiliaryWeight))
    (current : state.denote base) :
    ⟦involutiveStep environment stateType auxiliaryType auxiliaryInterpretation
        involutionMeasurable targetInterpretation auxiliaryDensityInterpretation⟧
        (current, input) =
      involutiveKernel
        (auxiliarySection environment stateType auxiliaryType auxiliaryInterpretation input)
        (auxiliarySectionFinite environment stateType auxiliaryType auxiliaryInterpretation input)
        (involutionMap involution involutionPure input)
        (involutionMap_measurable (environment := environment) involutionMeasurable input)
        (involutiveAccept (involutionMap involution involutionPure input)
          (involutiveFluxValue targetWeight auxiliaryWeight))
        (involutiveAccept_measurable _ (involutionMap_measurable (environment := environment) involutionMeasurable input)
          fluxMeasurable)
        current := by
  classical
  unfold involutiveKernel
  rw [Kernel.comp_apply, Kernel.attach_apply, Measure.bind_map]
  refine (Meaning.bind_apply _ _ _).trans ?_
  congr 1
  apply Kernel.ext
  intro drawn
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  let forward := NNReal.mul (auxiliaryWeight (current, drawn)) (targetWeight current)
  have forwardLaw : ⟦involutiveFlux environment stateType auxiliaryType targetInterpretation
      auxiliaryDensityInterpretation⟧ (drawn, (current, input)) =
        Measure.dirac weightSpace forward := by
    refine (dirac_bind_apply (targetInterpretation.rename _ (Renaming.weaken auxiliary)) _
      (value := targetWeight current) ?_).trans ?_
    · exact (Interpretation.rename_apply _ _ _ _).trans
        ((congrArg targetInterpretation.meaning.kernel
          (Renaming.eval_weaken base (context := state :: context) (bound := auxiliary) drawn
            (current, input))).trans (targetLaw current))
    · refine (dirac_bind_apply
        (auxiliaryDensityInterpretation.rename _ (Renaming.weaken .nnreal)) _
        (value := auxiliaryWeight (current, drawn)) ?_).trans rfl
      exact (Interpretation.rename_apply _ _ _ _).trans
        ((congrArg auxiliaryDensityInterpretation.meaning.kernel
          (Renaming.eval_weaken base (context := auxiliary :: state :: context) (bound := .nnreal)
            (targetWeight current) (drawn, (current, input)))).trans
            (auxiliaryLaw current drawn))
  refine (dirac_bind_apply _ _ forwardLaw).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  let image := involutionMap involution involutionPure input (current, drawn)
  have imaged : (involution.rename (Renaming.weaken .nnreal)).eval base
      ((involution.admitted_rename _).trans involutionPure)
      (forward, (drawn, (current, input))) = image := by
    rw [Phrase.eval_rename]
    exact congrArg (involution.eval base involutionPure)
      (Renaming.eval_weaken base (context := auxiliary :: state :: context) (bound := .nnreal)
        forward (drawn, (current, input)))
  have reverseLaw : ∀ pair : state.denote base × auxiliary.denote base,
      ⟦involutiveReverse environment stateType auxiliaryType targetInterpretation
        auxiliaryDensityInterpretation⟧ (pair.2, (pair.1, (pair, (forward,
          (drawn, (current, input)))))) =
        Measure.dirac weightSpace (NNReal.mul (auxiliaryWeight pair) (targetWeight pair.1)) := by
    intro pair
    refine (dirac_bind_apply
      (targetInterpretation.rename _ Renaming.involutiveReverseTarget) _
      (value := targetWeight pair.1) ?_).trans ?_
    · exact (Interpretation.rename_apply _ _ _ _).trans
        ((congrArg targetInterpretation.meaning.kernel
          (involutiveReverseTarget_eval pair.2 pair.1 pair forward drawn current input)).trans
          (targetLaw pair.1))
    · refine (dirac_bind_apply
        (auxiliaryDensityInterpretation.rename _ Renaming.involutiveReverseAuxiliary) _
        (value := auxiliaryWeight pair) ?_).trans rfl
      exact (Interpretation.rename_apply _ _ _ _).trans
        ((congrArg auxiliaryDensityInterpretation.meaning.kernel
          (involutiveReverseAuxiliary_eval _ pair.2 pair.1 pair forward drawn current
            input)).trans (auxiliaryLaw pair.1 pair.2))
  refine (dirac_bind_apply _ _ (reverseLaw _)).trans ?_
  refine (Interpretation.bind_ret_apply (Interpretation.uniform _) Code.involutiveMove
    (involutiveMove_measurable environment stateType auxiliaryType) _).trans ?_
  have eventMeasurable : unitBorel.Measurable (fun draw : UnitInterval =>
      Dedekind.lt (Dedekind.mul draw.val
        (involutiveFluxValue targetWeight auxiliaryWeight (current, drawn)))
        (involutiveFluxValue targetWeight auxiliaryWeight image)) :=
    measurable_lt (measurable_mul unitInclusion_measurable (MeasurableMap.constant _ _ _))
      (MeasurableMap.constant _ _ _)
  rw [moveOrStayTo_uniform _
      (MeasurableMap.comp (Space.first_measurable _ _)
        (involutionMap_measurable (environment := environment) involutionMeasurable input))
      _ _ (current, drawn) eventMeasurable rfl
      (MeasurableMap.ite eventMeasurable (MeasurableMap.constant _ _ _)
        (MeasurableMap.constant _ _ _))]
  apply map_congr_fun _ _ _ _ rfl
  intro draw
  refine (involutiveMove_eval _ draw _ _ _ _ _ _ _ _).trans ?_
  rw [imaged]
  rfl

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

/-! ### The contract -/

-- The auxiliary density is read through this environment map in the contract proof.
attribute [local implicit_reducible] densityEncode

/-- The involutive contract: at every parameter the step's section is
Problib's involutive kernel for the auxiliary kernel's section and the
involution's map, and the extended target has the flux as its density against
`ν ⊗ μ`, which the map preserves. Problib's
`involutive_invariant_of_reference` makes the model's measure invariant. -/
contract involutive by
  obtain ⟨targetWeight, ⟨targetInterpretation, targetLaw⟩, targetAgreement⟩ :=
    targetDensity.realization
  obtain ⟨auxiliaryWeight, ⟨auxiliaryDensityInterpretation, auxiliaryLaw⟩, auxiliaryAgreement⟩ :=
    auxiliaryDensity.realization
  let modelInterpretation := chosen modelMeaning
  let auxiliaryInterpretation := chosen auxiliaryMeaning
  have targetSatisfied := (Request.pullback_sat _ _ _ _).mp targetDensity.satisfaction
  rw [law_target targetDensity modelInterpretation] at targetSatisfied
  obtain ⟨targetMeasurable, targetIsDensity⟩ := targetSatisfied
  have auxiliarySatisfied := (Request.pullback_sat _ _ _ _).mp auxiliaryDensity.satisfaction
  rw [law_target auxiliaryDensity auxiliaryInterpretation] at auxiliarySatisfied
  obtain ⟨auxiliaryMeasurable, auxiliaryIsDensity⟩ := auxiliarySatisfied
  let step := Interpretation.involutiveStep environment ⌊X⌋ ⌊V⌋ auxiliaryInterpretation
    involutionMeasurable targetInterpretation auxiliaryDensityInterpretation
  refine law_holds_of modelInterpretation
    ⟨fun parameter => sectionAt ⟦step⟧ (encoding.encode parameter),
      ⟨fun parameter point => ?_, fun parameter => ?_⟩, ⟨step, fun _ => rfl⟩⟩
  · rw [sectionAt_apply]
    exact step.probability _
  · let targetAt := fun state => targetWeight (parameter, state)
    let auxiliaryAt := fun pair : X.denote base × V.denote base =>
      auxiliaryWeight ((parameter, pair.1), pair.2)
    let auxiliaryDensityAt := fun pair : X.denote base × V.denote base =>
      auxiliaryDensity.witness (parameter, pair.1) pair.2
    have lift : MeasurableMap (Space.product ⌊X⌋.space ⌊V⌋.space)
        (Space.product (Space.product source ⌊X⌋.space) ⌊V⌋.space)
        (fun pair => ((parameter, pair.1), pair.2)) :=
      Space.pair_measurable
        (Space.pair_measurable (MeasurableMap.constant _ source parameter)
          (Space.first_measurable _ _))
        (Space.second_measurable _ _)
    have auxiliaryDensityMeasurable :
        ENNRealMeasurable (Space.product ⌊X⌋.space ⌊V⌋.space) auxiliaryDensityAt :=
      ENNRealMeasurable.comp
        (map := fun pair : (α × X.denote base) × V.denote base =>
          auxiliaryDensity.witness pair.1 pair.2)
        (before := fun pair : X.denote base × V.denote base => ((parameter, pair.1), pair.2))
        auxiliaryMeasurable lift
    have targetDensityMeasurable := Kernel.jointly_measurable_slice targetMeasurable parameter
    have product : ∀ pair : X.denote base × V.denote base,
        ENNReal.finite (NNReal.mul (auxiliaryAt pair) (targetAt pair.1)) =
          ENNReal.mul (auxiliaryDensityAt pair) (targetDensity.witness parameter pair.1) := by
      intro pair
      rw [← ENNReal.finite_mul_finite]
      change ENNReal.mul (ENNReal.finite (auxiliaryWeight ((parameter, pair.1), pair.2)))
          (ENNReal.finite (targetWeight (parameter, pair.1))) = _
      rw [auxiliaryAgreement (parameter, pair.1) pair.2, targetAgreement parameter pair.1]
    have fluxMeasurable : MeasurableMap (Space.product ⌊X⌋.space ⌊V⌋.space) borel
        (involutiveFluxValue targetAt auxiliaryAt) :=
      MeasurableMap.comp nnrealToReal_measurable (nnreal_measurable (by
        rw [show (fun pair : X.denote base × V.denote base =>
            ENNReal.finite (NNReal.mul (auxiliaryAt pair) (targetAt pair.1))) =
          fun pair => ENNReal.mul (auxiliaryDensityAt pair)
            (targetDensity.witness parameter pair.1) from funext product]
        exact auxiliaryDensityMeasurable.mul
          (targetDensityMeasurable.comp (Space.first_measurable _ _))))
    have mapMeasurable : MeasurableMap (Space.product ⌊X⌋.space ⌊V⌋.space)
        (Space.product ⌊X⌋.space ⌊V⌋.space)
        (involutionMap involution involutionPure (encoding.encode parameter)) :=
      involutionMap_measurable (environment := environment) involutionMeasurable
        (encoding.encode parameter)
    have sectionLaw : sectionAt ⟦step⟧ (encoding.encode parameter) =
        involutiveKernel
          (Interpretation.auxiliarySection environment ⌊X⌋ ⌊V⌋ auxiliaryInterpretation
            (encoding.encode parameter))
          (Interpretation.auxiliarySectionFinite environment ⌊X⌋ ⌊V⌋ auxiliaryInterpretation
            (encoding.encode parameter))
          (involutionMap involution involutionPure (encoding.encode parameter)) mapMeasurable
          (involutiveAccept _ (involutiveFluxValue targetAt auxiliaryAt))
          (involutiveAccept_measurable _ mapMeasurable fluxMeasurable) := by
      apply Kernel.ext
      intro state
      rw [sectionAt_apply]
      exact Interpretation.involutiveStep_law auxiliaryInterpretation involutionMeasurable
        targetInterpretation auxiliaryDensityInterpretation (input := encoding.encode parameter)
        (targetWeight := targetAt) (auxiliaryWeight := auxiliaryAt)
        (fun state => targetLaw (parameter, state))
        (fun state drawn => auxiliaryLaw ((parameter, state), drawn)) fluxMeasurable state
    have represents : ∀ state,
        Interpretation.auxiliarySection environment ⌊X⌋ ⌊V⌋ auxiliaryInterpretation
            (encoding.encode parameter) state =
          (auxiliaryReference parameter).withDensity
            (fun drawn => auxiliaryDensityAt (state, drawn)) := by
      intro state
      have atState := auxiliaryIsDensity (parameter, state)
      rw [Kernel.precomp_apply, Kernel.precomp_apply] at atState
      exact (Kernel.precomp_apply _ _ _ _).trans atState
    show KernelInvariant _ (sectionAt ⟦step⟧ (encoding.encode parameter))
    rw [sectionLaw, targetIsDensity parameter]
    refine involutive_invariant_of_reference _ _ _
      (fun state => by
        rw [Interpretation.auxiliarySection, Kernel.precomp_apply]
        exact auxiliaryInterpretation.probability _)
      _ mapMeasurable (involutive (encoding.encode parameter)) _ (preserves parameter)
        fluxMeasurable ?_
    rw [Measure.semiproduct_withDensity_prod (reference parameter) targetDensityMeasurable
      (auxiliaryReference parameter) (auxiliaryFinite.finite parameter) _ _
      auxiliaryDensityMeasurable represents]
    congr 1
    funext pair
    exact ((ENNReal.ofReal_toReal_finite _).trans (product pair)).symm

end RePPL.Ag.Templates
