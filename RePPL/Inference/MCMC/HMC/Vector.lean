module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.MCMC.HMC
public import RePPL.Inference.Density.Densities.Vmap
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! # HMC on a vector position

`hmcVector` is the HMC template on a position in `ℝ^[n]`, Church's tensor of
shape `[n]`. It is `hmcAt` with leapfrog written entrywise: each substep
tabulates its new half of the phase point, one index at a time. The force is a
Church value from the position to `ℝ^[n]`, bound once per half kick and read at
each index.

The reference is `vectorVolume n`, Lebesgue measure on `n` coordinates carried
to the tensor space. Church indexes a tensor of shape `[n]` by `Fin n × Unit`,
not by `Fin n`, so the volume is Probability's `InvariantVolume.pi n` transported
along that reindexing. Leapfrog's reversibility and volume preservation are
Probability's, read at the global meaning through `LeapfrogAt` at every
environment of any context (`vectorLeapfrogAt`, `hmcVectorAt`).

| role       | name              | what fills it                                            |
|------------|-------------------|----------------------------------------------------------|
| parameter  | `stepSize`        | pure Church value `ε` over the context                   |
| parameter  | `count`           | the number of leapfrog steps                             |
| parameter  | `force`           | pure Church value `g(x) : ℝ^[n]` with the position at its head |
| parameter  | `momentum`        | Church program for the momentum law on `ℝ^[n]`           |
| premise    | `targetDensity`   | the target's density against `vectorVolume n`, as code   |
| premise    | `momentumDensity` | the momentum's density against `vectorVolume n`, as code |
| contract   | `hmcVector`       | `hmcVectorAt`, read at the encoding                      |
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.HMC.Vector

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Probability.Measure (InvariantVolume)
open RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open Probability.Real.Construction
open Probability.QuasiBorel (Hom)
open Ch.Meaning.Space.Comparison (toAtomic ofAtomic)

/-! ### Leapfrog, entrywise -/

section VectorCode

variable {context : Ctx} {dimension : Nat}

/-- A vector of `dimension` reals. -/
abbrev Vec (dimension : Nat) : Ty := .tensor [dimension] (.real .all)

/-- The phase point of a vector position. -/
abbrev Phase (dimension : Nat) : Ty := .product (Vec dimension) (Vec dimension)

variable (stepSize : context ⊢ ℝ) (force : Val (Vec dimension :: context) (Vec dimension))

/-- The kicked momentum `p + (ε/2)·g(x)`, entrywise. The force is computed
once and read at every index. -/
def vectorKickCode : Val (Phase dimension :: context) (Vec dimension) :=
  let momentum : Val (.index [dimension] :: Vec dimension :: Phase dimension :: context)
      (Vec dimension) := (phaseMomentumCode.weaken (Vec dimension)).weaken (.index [dimension])
  let half : Val (.index [dimension] :: Vec dimension :: Phase dimension :: context) (.real .all) :=
    (((halfStepCode stepSize).weaken (Phase dimension)).weaken (Vec dimension)).weaken
      (.index [dimension])
  let pushed : Val (.index [dimension] :: Vec dimension :: Phase dimension :: context)
      (Vec dimension) := .var (.tail .head)
  let index : Val (.index [dimension] :: Vec dimension :: Phase dimension :: context)
      (.index [dimension]) := .var .head
  let entry : Val (.index [dimension] :: Vec dimension :: Phase dimension :: context) (.real .all) :=
    ch% momentum[index] + half * pushed[index]
  letCode (forceAtCode force) (.tabulate entry) (fun boundVar => boundVar)

/-- The drifted position `x + ε·p`, entrywise. -/
def vectorDriftCode : Val (Phase dimension :: context) (Vec dimension) :=
  let position : Val (.index [dimension] :: Phase dimension :: context) (Vec dimension) :=
    phasePositionCode.weaken (.index [dimension])
  let momentum : Val (.index [dimension] :: Phase dimension :: context) (Vec dimension) :=
    phaseMomentumCode.weaken (.index [dimension])
  let step : Val (.index [dimension] :: Phase dimension :: context) (.real .all) :=
    (stepSize.weaken (Phase dimension)).weaken (.index [dimension])
  let index : Val (.index [dimension] :: Phase dimension :: context) (.index [dimension]) :=
    .var .head
  let entry : Val (.index [dimension] :: Phase dimension :: context) (.real .all) :=
    ch% position[index] + step * momentum[index]
  .tabulate entry

/-- The flipped momentum `-p`, entrywise. -/
def vectorFlipCode : Val (Phase dimension :: context) (Vec dimension) :=
  let momentum : Val (.index [dimension] :: Phase dimension :: context) (Vec dimension) :=
    phaseMomentumCode.weaken (.index [dimension])
  let index : Val (.index [dimension] :: Phase dimension :: context) (.index [dimension]) :=
    .var .head
  let entry : Val (.index [dimension] :: Phase dimension :: context) (.real .all) :=
    ch% -momentum[index]
  .tabulate entry

/-- The vector trajectory: `count` entrywise leapfrog steps, then the flip. -/
def vectorTrajectoryCode (count : Nat) :
    Val (Vec dimension :: Vec dimension :: context) (Phase dimension) :=
  trajectoryCode (vectorKickCode stepSize force) (vectorDriftCode stepSize) vectorFlipCode count

end VectorCode

section VectorPurity

variable {context : Ctx} {dimension : Nat} {stepSize : context ⊢ ℝ}
  {force : Val (Vec dimension :: context) (Vec dimension)}

theorem vecTotal : (Vec dimension).total = true := (vector dimension).total

theorem vectorKickCode_pure (stepPure : Pure stepSize) (forcePure : Pure force) :
    Pure (vectorKickCode stepSize force) := by
  have half := halfStepCode_pure stepPure
  have momentum := phaseMomentumCode_pure (context := context) (vecTotal (dimension := dimension))
  have position := phasePositionCode_pure (context := context) (vecTotal (dimension := dimension))
  simp only [Ch.Syntax.Core.Pure] at half momentum position forcePure ⊢
  simp only [vectorKickCode, forceAtCode, letCode, Phrase.weaken, Phrase.admitted,
    Phrase.admitted_rename, half, momentum, position, forcePure, vecTotal, Bool.and_self,
    Bool.and_true, Bool.true_and]
  rfl

theorem vectorDriftCode_pure (stepPure : Pure stepSize) :
    Pure (vectorDriftCode (dimension := dimension) stepSize) := by
  have momentum := phaseMomentumCode_pure (context := context) (vecTotal (dimension := dimension))
  have position := phasePositionCode_pure (context := context) (vecTotal (dimension := dimension))
  simp only [Ch.Syntax.Core.Pure] at stepPure momentum position ⊢
  simp only [vectorDriftCode, Phrase.weaken, Phrase.admitted, Phrase.admitted_rename, stepPure,
    momentum, position, Bool.and_self, Bool.true_and]
  rfl

theorem vectorFlipCode_pure : Pure (vectorFlipCode (context := context) (dimension := dimension)) := by
  have momentum := phaseMomentumCode_pure (context := context) (vecTotal (dimension := dimension))
  simp only [Ch.Syntax.Core.Pure] at momentum ⊢
  simp only [vectorFlipCode, Phrase.weaken, Phrase.admitted, Phrase.admitted_rename, momentum,
    Bool.true_and]
  rfl

theorem vectorTrajectoryCode_pure (stepPure : Pure stepSize) (forcePure : Pure force) (count : Nat) :
    Pure (vectorTrajectoryCode stepSize force count) :=
  trajectoryCode_pure vecTotal (vectorKickCode_pure stepPure forcePure)
    (vectorDriftCode_pure stepPure) vectorFlipCode_pure count

end VectorPurity

section VectorLaw

open Ch.Meaning (Safe)
open Ch.Meaning.Safe.Meaning (meaning)
open Ch.Meaning.Space.Types (space)

variable {context : Ctx} {dimension : Nat} {stepSize : context ⊢ ℝ}
  {force : Val (Vec dimension :: context) (Vec dimension)}

/-- A vector's atomic reading is its entries. -/
theorem toAtomic_vector_apply (value : (space (Vec dimension)).Carrier)
    (index : Shape.Index [dimension]) :
    toAtomic (vector dimension) value index = value index :=
  rfl

/-- `letCode` with no renaming reads its body at the value and the same environment. -/
theorem letCode_id_apply {bound result : Ty} (value : context ⊢ bound)
    (body : (context, bound) ⊢ result) (safe : Safe (letCode value body fun boundVar => boundVar) Set.univ)
    (valueSafe : Safe value Set.univ) (bodySafe : Safe body Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    meaning (letCode value body fun boundVar => boundVar) safe input =
      meaning body bodySafe (meaning value valueSafe input, input) :=
  letCode_apply value body _ safe valueSafe bodySafe input input fun _ => rfl

/-- The entrywise substeps read as leapfrog's on `vectorVolume n` at every
environment of any context, with the impulse `x ↦ (ε/2)·g(x)` and the velocity
`p ↦ ε·p`. The impulse is measurable because the force's global meaning is a
morphism out of the standard Borel space of vectors. -/
theorem vectorLeapfrogAt (stepPure : Pure stepSize) (forcePure : Pure force)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    LeapfrogAt (vector dimension) (vectorVolume dimension)
      (Safe.of_pure (vectorKickCode_pure stepPure forcePure) _)
      (Safe.of_pure (vectorDriftCode_pure stepPure) _) (Safe.of_pure vectorFlipCode_pure _) input := by
  have stepSafe : Safe stepSize Set.univ := Safe.of_pure stepPure _
  have forceSafe : Safe force Set.univ := Safe.of_pure forcePure _
  have halfSafe : Safe (halfStepCode stepSize) Set.univ := Safe.of_pure (halfStepCode_pure stepPure) _
  let half := (meaning (halfStepCode stepSize) halfSafe input).val
  let step := (meaning stepSize stepSafe input).val
  let forceHom : Hom (Ch.Meaning.Space.Types.atomic (vector dimension))
      (Ch.Meaning.Space.Types.atomic (vector dimension)) :=
    Hom.comp (toAtomic (vector dimension))
      (Hom.comp (meaning force forceSafe)
        (Probability.QuasiBorel.Space.pair (ofAtomic (vector dimension))
          (Hom.constant _ _ input)))
  have forceMeasurable : MeasurableMap (vector dimension).space (vector dimension).space forceHom :=
    Probability.QuasiBorel.Hom.measurable_of_standardBorel_real (vector dimension).standardBorel
      forceHom
  refine ⟨fun position index =>
      Carrier.Stock.Real.realLift (Dedekind.mul half (forceHom position index).val),
    fun momentum index => Carrier.Stock.Real.realLift (Dedekind.mul step (momentum index).val),
    Space.pi_measurable fun index =>
      MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
        (measurable_mul (MeasurableMap.constant _ _ _)
          (MeasurableMap.comp (Carrier.Stock.Real.refinedInclusion .all).measurable
            (MeasurableMap.comp
              (Space.coordinate_measurable
                (fun _ : Shape.Index [dimension] => (FirstOrder.real .all).space) index)
              forceMeasurable))),
    Space.pi_measurable fun index =>
      MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
        (MeasurableMap.comp (scale_measurable _)
          (MeasurableMap.comp (Carrier.Stock.Real.refinedInclusion .all).measurable
            (Space.coordinate_measurable
              (fun _ : Shape.Index [dimension] => (FirstOrder.real .all).space) index))),
    fun momentum => funext fun index =>
      congrArg Carrier.Stock.Real.realLift (scale_odd _ (momentum index).val),
    fun point => funext fun index => ?_, fun point => funext fun index => ?_,
    fun point => funext fun index => ?_⟩
  · rw [toAtomic_vector_apply]
    show meaning (_ : Val (Phase dimension :: context) (Vec dimension)) _ (point, input) index = _
    unfold vectorKickCode
    simp (disch := safe) only [letCode_id_apply, meaning_simps]
    simp only [← Probability.QuasiBorel.Hom.apply.eq_1]
    have momentumSafe : Safe ((phaseMomentumCode (context := context) (ty := Vec dimension)).weaken
        (Vec dimension)) Set.univ := Safe.rename _ _ phaseMomentumCode_safe
    have halfOnce : Safe ((halfStepCode stepSize).weaken (Phase dimension)) Set.univ :=
      Safe.rename _ _ halfSafe
    have halfTwice : Safe (((halfStepCode stepSize).weaken (Phase dimension)).weaken (Vec dimension))
        Set.univ := Safe.rename _ _ halfOnce
    erw [Ch.Meaning.Safe.Meaning.weaken _ momentumSafe, Ch.Meaning.Safe.Meaning.weaken _ phaseMomentumCode_safe,
      phaseMomentumCode_apply phaseMomentumCode_safe, Ch.Meaning.Safe.Meaning.weaken _ halfTwice, Ch.Meaning.Safe.Meaning.weaken _ halfOnce,
      Ch.Meaning.Safe.Meaning.weaken _ halfSafe, forceAtCode_apply forceSafe (forceAtCode_safe forceSafe)]
    rfl
  · rw [toAtomic_vector_apply]
    show meaning (_ : Val (Phase dimension :: context) (Vec dimension)) _ (point, input) index = _
    unfold vectorDriftCode
    simp (disch := safe) only [meaning_simps]
    simp only [← Probability.QuasiBorel.Hom.apply.eq_1]
    erw [Ch.Meaning.Safe.Meaning.weaken _ phasePositionCode_safe, phasePositionCode_apply phasePositionCode_safe,
      Ch.Meaning.Safe.Meaning.weaken _ (show Safe (stepSize.weaken (Phase dimension)) Set.univ from Safe.rename _ _ stepSafe),
      Ch.Meaning.Safe.Meaning.weaken _ stepSafe, Ch.Meaning.Safe.Meaning.weaken _ phaseMomentumCode_safe,
      phaseMomentumCode_apply phaseMomentumCode_safe]
    rfl
  · rw [toAtomic_vector_apply]
    show meaning (_ : Val (Phase dimension :: context) (Vec dimension)) _ (point, input) index = _
    unfold vectorFlipCode
    simp (disch := safe) only [meaning_simps]
    simp only [← Probability.QuasiBorel.Hom.apply.eq_1]
    erw [Ch.Meaning.Safe.Meaning.weaken _ phaseMomentumCode_safe, phaseMomentumCode_apply phaseMomentumCode_safe]
    rfl

end VectorLaw

section VectorRule

open Ch.Meaning (Safe)
open MCMC.Invariant.Law (invariantAt)
open Density.Law (densityCodeAt)

variable {context : Ctx} {X : Core.Law.QSpace}

/-- `vectorVolume n` as a law, the reference of both densities. -/
noncomputable abbrev vectorReference (dimension : Nat) :
    Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space (Vec dimension)) :=
  Ch.Meaning.FirstOrder.Values.ofMeasure (vector dimension) (vectorVolume dimension).measure
    (vectorVolume dimension).finite

/-- HMC on a position in `ℝ^[n]` at the law: `hmcAt` with `count` entrywise
leapfrog steps and the flip, whose reversibility is `vectorLeapfrogAt`. It holds
at any context and any encoding; the force asks nothing beyond purity. -/
@[macro_inline, trust_claim] noncomputable def hmcVectorAt (dimension : Nat)
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)} {grade : Grade}
    {target : Code context grade (Vec dimension)} (momentum : context ⊢ Prob (Vec dimension))
    (stepSize : context ⊢ ℝ) (count : Nat) (force : Val (Vec dimension :: context) (Vec dimension))
    (stepPure : Pure stepSize) (forcePure : Pure force)
    (targetDensity : Core.Law.LawAnswer
      (densityCodeAt encode (Vec dimension) fun _ => vectorReference dimension) target)
    (momentumDensity : Core.Law.LawAnswer
      (densityCodeAt encode (Vec dimension) fun _ => vectorReference dimension) momentum)
    (momentumSafe : Safe momentum Set.univ) :
    Core.Law.LawAnswer (invariantAt encode (Vec dimension)) target :=
  hmcAt momentum (vectorTrajectoryCode stepSize force count)
    (fun _ => Safe.of_pure (vectorTrajectoryCode_pure stepPure forcePure count) _)
    (leapfrog_reversibleAt (vector dimension) (vectorVolume dimension)
      (vectorKickCode_pure stepPure forcePure) (vectorDriftCode_pure stepPure) vectorFlipCode_pure
      (vectorLeapfrogAt stepPure forcePure) count encode _)
    targetDensity momentumDensity momentumSafe

end VectorRule

/-- Vector Hamiltonian Monte Carlo rule (`InvariantSampler target` on `ℝ^[n]`):
runs `count` symplectic leapfrog steps of size `stepSize` with pure vector
force `force : ℝ^[n] → ℝ^[n]` and auxiliary `momentum : ⊢ Prob ℝ^[n]`, followed
by a Metropolis accept/reject step preserving `target`'s unnormalized law.

Takes explicit `dimension`, `momentum`, `stepSize`, `count`, and `force` (only
purity of `stepSize` and `force` is needed for invariance), plus subrequest
premises `Density target` and `Density momentum` against `vectorVolume dimension`
and `Safe momentum Set.univ`.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule hmcVector (dimension := n) (momentum := ...) (stepSize := ...) (count := m) (force := ...)`. -/
@[api rules, macro_inline] noncomputable def hmcVector {context : Ctx} {α : Type} {source : Space α}
    {environment : FirstOrderContext context} {encoding : Encoding source environment}
    {grade : Grade} (dimension : Nat) {target : Code context grade (Vec dimension)}
    (momentum : context ⊢ Prob (Vec dimension)) (stepSize : context ⊢ ℝ) (count : Nat)
    (force : Val (Vec dimension :: context) (Vec dimension))
    (stepPure : Pure stepSize) (forcePure : Pure force)
    (targetDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment (vector dimension) grade
      target (Kernel.const source (vectorVolume dimension).measure) encoding)
    (momentumDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment (vector dimension) .prob
      momentum (Kernel.const source (vectorVolume dimension).measure) encoding)
    (momentumMeaning : Meaning.Safe momentum Set.univ) :
    MCMC.Request.Encoded.InvariantAnswer source environment target encoding :=
  hmcVectorAt dimension momentum stepSize count force stepPure forcePure
    (Density.Kernel.codeToLaw targetDensity fun _ => (vectorVolume dimension).finite)
    (Density.Kernel.codeToLaw momentumDensity fun _ => (vectorVolume dimension).finite)
    momentumMeaning

end RePPL.Inference.MCMC.HMC.Vector
