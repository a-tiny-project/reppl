import RePPL.Ag.Templates.HMC
import RePPL.Ag.Continuous.Vmap

/-! # HMC on a vector position

`hmcVector` is the HMC template on a position in `ℝ^[n]`, Church's tensor of
shape `[n]`. It is `hmcWith` with leapfrog written entrywise: each substep
tabulates its new half of the phase point, one index at a time. The force is a
Church value from the position to `ℝ^[n]`, bound once per half kick and read at
each index.

The reference is `vectorVolume n`, Lebesgue measure on `n` coordinates carried
to the tensor space. Church indexes a tensor of shape `[n]` by `Fin n × Unit`,
not by `Fin n`, so the volume is Problib's `InvariantVolume.pi n` transported
along that reindexing. Leapfrog's reversibility and volume preservation are
Problib's, read through `LeapfrogReading`.

| role       | name              | what fills it                                            |
|------------|-------------------|----------------------------------------------------------|
| parameter  | `stepSize`        | Church value `ε` over the context                        |
| parameter  | `count`           | the number of leapfrog steps                             |
| parameter  | `force`           | Church value `g(x) : ℝ^[n]` with the position at its head |
| parameter  | `momentum`        | Church program for the momentum law on `ℝ^[n]`           |
| premise    | `targetDensity`   | the target's density against `vectorVolume n`, as code   |
| premise    | `momentumDensity` | the momentum's density against `vectorVolume n`, as code |
| obligation | `stepSizeMeasurable`, `forceMeasurable` | value evidence for the two values  |
| contract   | `hmcVector`       | `involutive` at the momentum and `leapfrogIntegrator`    |
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates.HMC

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Problib.Measure (InvariantVolume)
open RePPL.Ag.Continuous
open Ch Ch.Semantics
open Problib.Real.Construction

variable {context : Ctx} {environment : FirstOrderContext context}

/-- Every variable in place. -/
def keep : Renaming context context := fun boundVar => boundVar

@[simp] theorem keep_eval (input : Env base context) :
    Renaming.eval base (keep (context := context)) input = input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  rfl

/-! ### Leapfrog, entrywise -/

section VectorPosition

variable {dimension : Nat} (stepSize : ChurchValue environment .real)
  (force : ChurchValue (FirstOrderContext.cons (vector dimension) environment) (vector dimension))

/-- The force at the position, bound at the head above the phase point. -/
def forceHead :
    ChurchValue (FirstOrderContext.cons (vector dimension)
      (phaseEnvironment (vector dimension) environment)) (vector dimension) :=
  ⟨.var .head, ⟨_, ValueMeasurable.var _ _⟩⟩

/-- The phase point with the force above it. -/
abbrev kickEnvironment (dimension : Nat) (environment : FirstOrderContext context) :=
  FirstOrderContext.cons (vector dimension) (phaseEnvironment (vector dimension) environment)

/-- The kicked momentum `p + (ε/2)·g(x)`, entrywise. The force is computed
once and read at every index. -/
def vectorKicked :
    ChurchValue (phaseEnvironment (vector dimension) environment) (vector dimension) :=
  letIn (environment := phaseEnvironment (vector dimension) environment)
    (letIn (environment := environment) (phasePosition (vector dimension) environment) force
      (Renaming.weaken _))
    (tabulateValue (valueAdd
      (indexValue (((phaseMomentum (vector dimension) environment).weaken
        (vector dimension)).weaken (.index [dimension])) (indexHead (kickEnvironment dimension environment)))
      (valueMul ((((halfOf stepSize).weaken (.product (vector dimension) (vector dimension))).weaken
          (vector dimension)).weaken (.index [dimension]))
        (indexValue ((forceHead (environment := environment)).weaken (.index [dimension]))
          (indexHead (kickEnvironment dimension environment))))))
    keep

/-- The drifted position `x + ε·p`, entrywise. -/
def vectorDrifted :
    ChurchValue (phaseEnvironment (vector dimension) environment) (vector dimension) :=
  tabulateValue (valueAdd
    (indexValue ((phasePosition (vector dimension) environment).weaken (.index [dimension]))
      (indexHead (phaseEnvironment (vector dimension) environment)))
    (valueMul ((stepSize.weaken (.product (vector dimension) (vector dimension))).weaken
        (.index [dimension]))
      (indexValue ((phaseMomentum (vector dimension) environment).weaken (.index [dimension]))
        (indexHead (phaseEnvironment (vector dimension) environment)))))

/-- The flipped momentum `-p`, entrywise. -/
def vectorFlipped (dimension : Nat) (environment : FirstOrderContext context) :
    ChurchValue (phaseEnvironment (vector dimension) environment) (vector dimension) :=
  tabulateValue (valueNeg
    (indexValue ((phaseMomentum (vector dimension) environment).weaken (.index [dimension]))
      (indexHead (phaseEnvironment (vector dimension) environment))))

/-- The impulse of a half kick at one environment: `x ↦ (ε/2)·g(x)`. -/
noncomputable def vectorImpulseAt (input : Env base context)
    (position : Shape.Index [dimension] → Carrier) : Shape.Index [dimension] → Carrier :=
  fun index => Dedekind.mul ((halfOf stepSize).eval input) (force.eval (position, input) index)

/-- The velocity of a drift at one environment: `p ↦ ε·p`. -/
noncomputable def vectorVelocityAt (input : Env base context)
    (momentum : Shape.Index [dimension] → Carrier) : Shape.Index [dimension] → Carrier :=
  fun index => Dedekind.mul (stepSize.eval input) (momentum index)

theorem vectorImpulseAt_measurable (input : Env base context) :
    MeasurableMap (vector dimension).space (vector dimension).space
      (vectorImpulseAt stepSize force input) :=
  Space.pi_measurable fun index =>
    measurable_mul (MeasurableMap.constant _ _ _)
      (MeasurableMap.comp
        (Space.coordinate_measurable (fun _ : Shape.Index [dimension] => borel) index)
        (MeasurableMap.comp force.evidence.measurable
          (section_pair_measurable (environment := environment) (vector dimension).space input)))

theorem vectorVelocityAt_measurable (input : Env base context) :
    MeasurableMap (vector dimension).space (vector dimension).space
      (vectorVelocityAt (dimension := dimension) stepSize input) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp (scale_measurable _)
      (Space.coordinate_measurable (fun _ : Shape.Index [dimension] => borel) index)

/-- The entrywise substeps are leapfrog's on `vectorVolume n`, with the
impulse `(ε/2)·g` and the velocity `p ↦ ε·p`. -/
theorem vectorReading :
    LeapfrogReading (environment := environment) (vector dimension) (vectorVolume dimension)
      (vectorKicked (environment := environment) stepSize force)
      (vectorDrifted (environment := environment) (dimension := dimension) stepSize)
      (vectorFlipped dimension environment) :=
  fun input =>
  ⟨vectorImpulseAt stepSize force input, vectorVelocityAt stepSize input,
    vectorImpulseAt_measurable stepSize force input, vectorVelocityAt_measurable stepSize input,
    fun momentum => funext fun index => scale_odd _ (momentum (index.1, ())),
    fun point => by
      unfold vectorKicked
      simp only [letIn_eval, keep_eval, tabulateValue_eval, valueAdd_eval, valueMul_eval,
        indexValue_eval, ChurchValue.weaken_eval, indexHead_eval, Renaming.eval_weaken,
        phaseMomentum_eval, phasePosition_eval]
      rfl,
    fun point => by
      unfold vectorDrifted
      simp only [tabulateValue_eval, valueAdd_eval, valueMul_eval, indexValue_eval,
        ChurchValue.weaken_eval, indexHead_eval, phaseMomentum_eval, phasePosition_eval]
      rfl,
    fun point => by
      unfold vectorFlipped
      simp only [tabulateValue_eval, valueNeg_eval, indexValue_eval, ChurchValue.weaken_eval,
        indexHead_eval, phaseMomentum_eval]
      rfl⟩

/-- The vector trajectory: `count` entrywise leapfrog steps, then the flip. -/
def vectorTrajectory (count : Nat) :
    ChurchValue (moveEnvironment (vector dimension) environment)
      (.product (vector dimension) (vector dimension)) :=
  trajectoryValue (environment := environment) (vector dimension)
    (vectorKicked (environment := environment) stepSize force)
    (vectorDrifted (environment := environment) (dimension := dimension) stepSize)
    (vectorFlipped dimension environment) count

end VectorPosition

/-- The HMC template on a position in `ℝ^[n]`.

Parameters: the momentum program, the step size `ε`, the force `g` from the
position to `ℝ^[n]`, and the step count. Premises: the densities of the target
and of the momentum against `vectorVolume n`, as Church code. Obligations:
value evidence for `ε` and `g`.

It is `hmcWith` with `count` entrywise leapfrog steps and the flip as the
trajectory, whose reversibility is `vectorReading`. As in `hmc`, the force is
an advisory hole. -/
noncomputable def hmcVector {α : Type} {source : Space α} {encoding : Encoding source environment}
    {grade : Grade}
    (dimension : Nat) {target : Code context grade (.tensor [dimension] .real)}
    (momentum : context ⊢ Prob (Ty.tensor [dimension] .real))
    (stepSize : context ⊢ ℝ) (count : Nat)
    (force : (context, Ty.tensor [dimension] .real) ⊢ Ty.tensor [dimension] .real)
    (stepSizeMeasurable : ValueEvidence environment .real stepSize)
    (forceMeasurable : ValueEvidence (FirstOrderContext.cons (vector dimension) environment)
      (vector dimension) force)
    (targetDensity : Encoded.ChurchDensityCodeAnswer source environment (vector dimension) grade
      target (Kernel.const source (vectorVolume dimension).measure) encoding)
    (momentumDensity : Encoded.ChurchDensityCodeAnswer source environment (vector dimension) .prob
      momentum (Kernel.const source (vectorVolume dimension).measure) encoding)
    (targetMeaning : Nonempty (Interpretation environment (vector dimension) target))
    (momentumMeaning : Nonempty (Interpretation environment (vector dimension) momentum)) :
    Encoded.ChurchInvariantAnswer source environment (vector dimension) target encoding :=
  hmcWith (vectorVolume dimension).measure (vectorVolume dimension).finite momentum
    (vectorTrajectory (environment := environment) ⟨stepSize, stepSizeMeasurable⟩
      ⟨force, forceMeasurable⟩ count)
    (trajectoryValue_reversible (environment := environment) (vector dimension)
      (vectorVolume dimension)
      (vectorReading ⟨stepSize, stepSizeMeasurable⟩ ⟨force, forceMeasurable⟩) count)
    targetDensity momentumDensity targetMeaning momentumMeaning

end RePPL.Ag.Templates.HMC
