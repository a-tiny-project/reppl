module
import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Affine
public import RePPL.Distributions.Normal.Polar.Standard
public import RePPL.Ch.Meaning.Retry.WithinKernel
public import RePPL.Ch.Meaning.Retry.Rule
public import RePPL.Ch.Meaning.Retry.Law
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Family.Kernel

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- Runtime parameters are `(mean, variance)`, with a positive variance. The
successful payload is an independent Normal pair, and the finish reads its
first coordinate through the variance's root. The root of a positive real is a
value, so the finish is total. -/
ch def affinePoint (parameters : Proposal.parameterType) (point : Proposal.pointType) ⊢ Prob ℝ := do
  return parameters.1 + toReal (sqrt parameters.2) * point.1

theorem affineEnvironment : FirstOrderContext [Proposal.pointType, Proposal.parameterType] :=
  ⟨Proposal.pointOrder, Proposal.parameterOrder, True.intro⟩

/-- `mean + toReal (sqrt variance) * point.1`, the parameters below the point. -/
ch def affineValue (parameters : Proposal.parameterType) (point : Proposal.pointType) ⊢ ℝ :=
  parameters.1 + toReal (sqrt parameters.2) * point.1

@[trust_claim] theorem affineValue_measurable :
    ValueMeasurable affineEnvironment (.real .all) affineValue rfl :=
  ValueMeasurable.binary (.add rfl)
    (ValueMeasurable.fst (leftType := .real .all) (rightType := .real .positive)
      (ValueMeasurable.var affineEnvironment (.tail .head)))
    (ValueMeasurable.binary (.mul rfl)
      (ValueMeasurable.unary (.widen rfl)
        (ValueMeasurable.unary (.sqrt rfl)
          (ValueMeasurable.snd (leftType := .real .all) (rightType := .real .positive)
            (ValueMeasurable.var affineEnvironment (.tail .head)))))
      (ValueMeasurable.fst (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var affineEnvironment .head)))

/-- Insert the tagged outcome between the successful point and the captured parameters. -/
def affineParameters :
    Renaming [Proposal.pointType, Proposal.parameterType]
      [Proposal.pointType, .sum .unit Proposal.pointType, Proposal.parameterType]
  | _, .head => .head
  | _, .tail .head => .tail (.tail .head)

theorem outcomeEnvironment :
    FirstOrderContext [.sum .unit Proposal.pointType, Proposal.parameterType] :=
  ⟨.sum .unit Proposal.pointOrder, Proposal.parameterOrder, True.intro⟩

theorem successEnvironment :
    FirstOrderContext [Proposal.pointType, .sum .unit Proposal.pointType, Proposal.parameterType] :=
  ⟨Proposal.pointOrder, .sum .unit Proposal.pointOrder, Proposal.parameterOrder, True.intro⟩

/-- The affine call with the tagged outcome still in scope. -/
ch def affineCall (parameters : Proposal.parameterType) (outcome : Option Proposal.pointType)
    (point : Proposal.pointType) ⊢ Prob ℝ := affinePoint parameters point

/-- Finishes one polar rejection batch: skips the analytic transform on
exhaustion, and maps an accepted unit-disk point using the original runtime
parameters. -/
ch def finish (parameters : Proposal.parameterType) (outcome : Option Proposal.pointType) ⊢ Prob (Option ℝ) :=
  match outcome with
  | inl exhausted => pure (inl () : Option ℝ)
  | inr point => do
      let draw ← affineCall
      return inr draw

theorem parameterEnvironment : FirstOrderContext [Proposal.parameterType] :=
  ⟨Proposal.parameterOrder, True.intro⟩

def closedParameters : Renaming [] [Proposal.parameterType] :=
  Renaming.weaken Proposal.parameterType

section Bounded

variable (count : Nat)

/-- A Uniform-only Normal-family source with runtime mean/variance and explicit finite-budget exhaustion. -/
ch def sample (parameters : Proposal.parameterType) ⊢ Prob (Option ℝ) := do
  let outcome ← Polar.sample count
  finish

end Bounded

noncomputable def pointMap (parameters : Normal.Typed) (point : Carrier × Carrier) : Carrier :=
  Affine.affine (Normal.decode parameters).val point.1

@[trust_claim] theorem pointMap_measurable (parameters : Normal.Typed) :
    MeasurableMap (Space.product borel borel) borel (pointMap parameters) :=
  MeasurableMap.comp (Affine.affine_measurable (Normal.decode parameters).val)
    (Space.first_measurable borel borel)

noncomputable def outcomeMap (parameters : Normal.Typed) :
    Unit ⊕ (Carrier × Carrier) → Unit ⊕ Carrier :=
  Sum.map id (pointMap parameters)

@[trust_claim] theorem outcomeMap_measurable (parameters : Normal.Typed) :
    MeasurableMap (Space.sum (Space.discrete Unit) (Space.product borel borel))
      (Space.sum (Space.discrete Unit) borel) (outcomeMap parameters) :=
  MeasurableMap.sum_map (MeasurableMap.identity _) (pointMap_measurable parameters)

noncomputable def refinedPointMap (parameters : Normal.Typed)
    (point : Proposal.pointType.denote base) : base.Refined .all :=
  Carrier.Stock.Real.realLift (pointMap parameters (pointValue point))

theorem refinedPointMap_measurable (parameters : Normal.Typed) :
    MeasurableMap Proposal.pointOrder.space (realSpace .all) (refinedPointMap parameters) :=
  MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
    (MeasurableMap.comp (pointMap_measurable parameters) pointValue_measurable)

noncomputable def refinedOutcomeMap (parameters : Normal.Typed) :
    (.sum .unit Proposal.pointType : Ty).denote base → (.sum .unit (.real .all) : Ty).denote base :=
  Sum.map id (refinedPointMap parameters)

theorem refinedOutcomeMap_measurable (parameters : Normal.Typed) :
    MeasurableMap
      (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space
      (.sum .unit (.real .all) : FirstOrder (.sum .unit (.real .all))).space
      (refinedOutcomeMap parameters) :=
  MeasurableMap.sum_map (MeasurableMap.identity _) (refinedPointMap_measurable parameters)

private theorem mapped_failure (parameters : Normal.Typed)
    (measure : Measure (Space.sum (Space.discrete Unit) Proposal.pointOrder.space)) :
    (measure.map (refinedOutcomeMap parameters) (refinedOutcomeMap_measurable parameters))
        (Sum.elim Set.univ (fun _ => False)) = measure (Sum.elim Set.univ (fun _ => False)) := by
  erw [Measure.map_apply _ _ _ (show
    (Space.sum (Space.discrete Unit) (realSpace .all)).Measurable (Sum.elim Set.univ (fun _ => False)) from
      ⟨(Space.discrete Unit).univ, (realSpace .all).empty⟩)]
  apply congrArg measure
  funext outcome
  cases outcome <;> rfl

private theorem mapped_success (parameters : Normal.Typed)
    (measure : Measure (Space.sum (Space.discrete Unit) Proposal.pointOrder.space)) :
    (measure.map (refinedOutcomeMap parameters) (refinedOutcomeMap_measurable parameters)).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) (realSpace .all)) =
      (measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) Proposal.pointOrder.space)).map
        (refinedPointMap parameters) (refinedPointMap_measurable parameters) := by
  apply Measure.ext
  intro region measurable
  erw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit) (realSpace .all)).image_measurable region measurable),
    Measure.map_apply _ _ _ measurable,
    Measure.comap_apply _ _ (refinedPointMap_measurable parameters measurable)]
  apply congrArg measure
  apply Set.ext
  intro outcome
  cases outcome with
  | inl value => simp [Set.preimage, Set.image, refinedOutcomeMap]
  | inr point => simp [Set.preimage, Set.image, refinedOutcomeMap]

/-- The exact law of the family's deterministic standardization, on its positive-variance domain. -/
@[trust_claim] theorem standardPair_affine (parameters : Normal.Parameters) :
    Standard.standardPair.map (pointMap (Normal.encode parameters))
        (pointMap_measurable (Normal.encode parameters)) = Normal.kernel parameters := by
  have combined := Measure.map_comp Standard.standardPair Prod.fst (Affine.affine parameters.val)
    (Space.first_measurable borel borel) (Affine.affine_measurable parameters.val)
  exact combined.symm.trans
    ((congrArg
        (fun measure : Measure borel =>
          measure.map (Affine.affine parameters.val) (Affine.affine_measurable parameters.val))
        Standard.standardPair_first).trans
      (Affine.affine_law parameters))

theorem lifted_standardPair_affine (parameters : Normal.Parameters) :
    (Standard.standardPair.map Proposal.pointLift Proposal.pointLift_measurable).map
        (refinedPointMap (Normal.encode parameters))
        (refinedPointMap_measurable (Normal.encode parameters)) =
      (Normal.kernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  rw [Measure.map_comp]
  exact (Measure.map_comp Standard.standardPair (pointMap (Normal.encode parameters))
      Carrier.Stock.Real.realLift (pointMap_measurable (Normal.encode parameters))
      Carrier.Stock.Real.realLift_measurable).symm.trans
    (congrArg
      (fun measure : Measure borel =>
        measure.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
      (standardPair_affine parameters))

/-! ### The unbounded Gaussian sampler

`sample count` retries the raw disk proposal, reports exhaustion at its source
budget, and transforms an accepted point afterward. `gaussian` retries a
distinct attempt that transforms inside its accept arm. At every positive
source budget, the bounded sample's value, conditioned on success, has the
same ideal Gaussian law as `gaussian`. The promoted unbounded retry has
fixed syntax size, independent of how many attempts it may take.
-/

/-- The density supremum bound the registry consumes: the Normal density never
exceeds the reciprocal of `sqrt(2*pi*variance)`, uniformly in mean and value. -/
@[trust_claim] theorem gaussian_density_bound (parameters : Normal.Parameters) (value : Carrier) :
    NNReal.le (Normal.density parameters value)
      (NNReal.ofReal
        (inverse (Probability.Analysis.Gaussian.normalizer parameters.val.2).toReal)) :=
  Probability.Analysis.Gaussian.density_bound parameters.val.2 parameters.property parameters.val.1
    value

/-! ### The sampler on the new core

The new attempt runs one polar attempt, whose transform sits in its accept
arm, and carries an accepted pair through the same affine finish. The sampler
retries it and promotes the retry, which has mass one wherever the attempt
accepts with positive probability (`promote_retry_safe`). -/

/-- One attempt of the runtime family on the new core: a polar attempt carried
through the affine finish, still reporting rejection explicitly. -/
@[trust_claim] ch def attempt (parameters : Proposal.parameterType) ⊢ Prob (Option ℝ) := do
  let outcome ← Polar.attempt
  finish

/-- Draws a continuous Gaussian (Normal) random variable parameterized by
`(mean, variance) : ℝ × ℝ>0`, using exact Marsaglia polar rejection sampling
until an accepted sample is produced.

Promotes `retry attempt` to `Prob ℝ` (`gaussian_safe`), with exact Normal law
across all real means and positive variances. -/
@[trust_claim] ch def gaussian (parameters : Proposal.parameterType) ⊢ Prob ℝ :=
  promote (retry attempt)

/-- The promoted retry has a fixed source frame, independent of any execution
budget or the number of rejections it encounters. -/
@[trust_claim] theorem gaussian_size : gaussian.size = attempt.size + 13 := by
  change (Code.stateLoop .unit (attempt.weaken .unit)).size = attempt.size + 13
  rw [Code.stateLoop_size]
  simp only [Phrase.weaken, Phrase.size_rename, Phrase.size]
  omega

section FinishSafety

open Meaning (Safe)

/-! ### The law side

A reading of the family source reads the polar source with the parameters
captured, then maps an accepted pair through the affine finish and keeps
exhaustion. So its accepted part is the polar accepted part mapped by
`pointMap`, its exhaustion mass is the polar source's, and conditioned on
success at a positive budget it draws the Normal kernel. -/

/-- The affine finish is safe everywhere: positive square root and the
arithmetic value operations are total at its typed parameters. -/
theorem affinePoint_safe : Safe affinePoint Probability.Measure.Set.univ := by
  unfold affinePoint; safe

/-- The accept arm of the finish, the affine image tagged as accepted. -/
theorem accepted_safe :
    Safe
      (.bind (affinePoint.rename affineParameters) (.ret (.inr (.var .head))) : Code
        [Proposal.pointType, .sum .unit Proposal.pointType, Proposal.parameterType] .prob
        (.sum .unit (.real .all)))
      Probability.Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ (Safe.rename affinePoint affineParameters affinePoint_safe) (by safe)

/-- The finish is safe everywhere: both arms are. -/
theorem finish_safe : Safe finish Probability.Measure.Set.univ := by
  unfold finish
  exact Safe.sumCases (Safe.var _)
    (by safe) (Safe.safe_restrict _ (fun _ _ => trivial) accepted_safe)

/-- One attempt of the family is safe everywhere: the polar attempt is, under
the closed renaming, and so is the finish. -/
theorem attempt_safe : Safe attempt Probability.Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ (Safe.rename Polar.attempt closedParameters Polar.attempt_safe)
    (Safe.safe_restrict _ (fun _ _ => trivial) finish_safe)

end FinishSafety

section Law

open Meaning (Safe)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- Every reading of the affine finish is the Dirac law at the affine image of
the first coordinate, at the parameters it captures. -/
@[trust_claim] theorem affinePoint_kernel
    (f : FirstOrderInterpretation affineEnvironment (.real .all) affinePoint)
    (parameters : Normal.Typed) (point : Proposal.pointType.denote base) :
    f.kernel (point, (parameters, ())) =
      Measure.dirac (realSpace .all) (refinedPointMap parameters point) :=
  (FirstOrderInterpretation.kernel_ret_eval
      (by exact rfl) f _).trans (congrArg (Measure.dirac (realSpace .all))
        (by simp only [phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval] <;> rfl))

/-- Every new-core reading of the finish skips the affine arm on rejection and
reads the runtime parameters on acceptance. -/
@[trust_claim] theorem finish_kernel
    (f : FirstOrderInterpretation outcomeEnvironment (.sum .unit (.real .all)) finish)
    (parameters : Normal.Typed) (outcome : (.sum .unit Proposal.pointType : Ty).denote base) :
    f.kernel (outcome, (parameters, ())) =
      Measure.dirac (Space.sum (Space.discrete Unit) (realSpace .all))
        (refinedOutcomeMap parameters outcome) := by
  let succeeded : FirstOrderInterpretation successEnvironment (.sum .unit (.real .all))
      (.bind (affinePoint.rename affineParameters) (.ret (.inr (.var .head)))) :=
    ⟨Safe.Meaning.bind_safe _ _ (Safe.rename affinePoint affineParameters affinePoint_safe)
        (by safe)⟩
  refine (FirstOrderInterpretation.kernel_sumCases_apply .unit Proposal.pointOrder f
      (FirstOrderInterpretation.ret rfl) succeeded
      (by exact rfl) (outcome, (parameters, ()))).trans
    ?_
  simp only [phrase_eval, Var.get]
  cases outcome with
  | inl value =>
      cases value
      refine (FirstOrderInterpretation.kernel_ret_eval (by exact rfl) _ _).trans ?_
      simp only [phrase_eval] <;> rfl
  | inr point =>
      let affine : FirstOrderInterpretation affineEnvironment (.real .all) affinePoint :=
        ⟨affinePoint_safe⟩
      change succeeded.kernel (point, (Sum.inr point, (parameters, ()))) = _
      refine (FirstOrderInterpretation.kernel_bind_ret
          (Γ := [Proposal.pointType, .sum .unit Proposal.pointType, Proposal.parameterType])
          (.real .all) (pure := by exact rfl) (i := succeeded)
          (k := FirstOrderInterpretation.ret rfl) (ρ := (point, (Sum.inr point, (parameters, ()))))
          (measurable := by
            simp only [phrase_eval, Var.get]
            exact MeasurableMap.inr (Space.discrete Unit) (realSpace .all))).trans ?_
      erw [FirstOrderInterpretation.kernel_rename_apply _ affine]
      erw [FirstOrderInterpretation.kernel_ret_eval (by exact rfl) affine]
      refine (Measure.map_dirac _ _ _).trans ?_
      simp only [phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval] <;> rfl

/-- The family source is safe at every budget. Its deterministic finish
preserves the bounded source's explicit exhaustion result. -/
@[trust_claim] theorem sample_safe (count : Nat) : Safe (sample count) Set.univ :=
  Safe.Meaning.bind_safe _ _
    (Safe.rename (Polar.sample count) closedParameters (Polar.sample_safe count)) finish_safe

/-- Every reading of the parameterized source maps every reading of the polar
source without changing its random draws. -/
@[trust_claim] theorem sample_kernel {count : Nat}
    (f : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all)) (sample count))
    (p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample count))
    (parameters : Normal.Typed) :
    f.kernel (parameters, ()) =
      (p.kernel ()).map (refinedOutcomeMap parameters)
        (refinedOutcomeMap_measurable parameters) := by
  refine (FirstOrderInterpretation.kernel_bind_apply (.sum .unit Proposal.pointOrder) f
      ⟨finish_safe⟩ (parameters, ())).trans
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply _ p]
  refine Eq.trans ?_
    (Measure.bind_deterministic _ (refinedOutcomeMap parameters)
      (refinedOutcomeMap_measurable parameters))
  refine congrArg (Measure.bind _) (Kernel.ext fun outcome => ?_)
  rw [Kernel.precomp_apply, finish_kernel]
  rfl

/-- A zero source budget reports exhaustion at every runtime parameter. -/
@[trust_claim] theorem sample_zero
    (f : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all)) (sample 0))
    (parameters : Normal.Typed) :
    f.kernel (parameters, ()) =
      Measure.dirac (Space.sum (Space.discrete Unit) (realSpace .all)) (Sum.inl ()) := by
  let p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample 0) := ⟨Polar.sample_safe 0⟩
  rw [sample_kernel f p, Polar.sample_zero p]
  exact Measure.map_dirac _ _ _

/-- Every reading of the family source accepts the polar source's accepted
part, mapped by `pointMap`. -/
@[trust_claim] theorem sample_acceptedLaw {count : Nat}
    (f : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all)) (sample count))
    (p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample count))
    (parameters : Normal.Typed) :
    Kernel.accepted f.kernel (parameters, ()) =
      (Kernel.accepted p.kernel ()).map (refinedPointMap parameters)
        (refinedPointMap_measurable parameters) := by
  unfold Kernel.accepted
  rw [Kernel.comap_apply, Kernel.comap_apply, sample_kernel f p]
  exact mapped_success parameters _

/-- Every reading of the family source exhausts with the polar source's mass:
the affine finish keeps the failure tag. -/
@[trust_claim] theorem sample_exhaustedLaw {count : Nat}
    (f : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all)) (sample count))
    (p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample count))
    (parameters : Normal.Typed) :
    f.kernel (parameters, ()) (Sum.elim Set.univ (fun _ => False)) =
      p.kernel () (Sum.elim Set.univ (fun _ => False)) := by
  rw [sample_kernel f p]
  exact mapped_failure parameters _

/-- At a positive budget every reading's accepted part is normalizable, at
every runtime parameter tuple. -/
@[trust_claim] theorem sample_lawNormalizable {count : Nat}
    (f : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      (sample (count + 1)))
    (parameters : Normal.Typed) :
    Measure.IsNormalizable (Kernel.accepted f.kernel (parameters, ())) := by
  let p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample (count + 1)) := ⟨Polar.sample_safe _⟩
  rw [sample_acceptedLaw f p]
  exact (Polar.sample_lawNormalizable p).map (refinedPointMap parameters)
    (refinedPointMap_measurable parameters)

/-- Conditioned on success at a positive budget, every reading of the family
source draws the Normal kernel at every valid parameter. -/
@[trust_claim] theorem sample_normalLaw {count : Nat}
    (f : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      (sample (count + 1)))
    (parameters : Normal.Parameters) :
    Measure.normalize (Kernel.accepted f.kernel (Normal.encode parameters, ()))
        (sample_lawNormalizable f _) =
      (Normal.kernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  let p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample (count + 1)) := ⟨Polar.sample_safe _⟩
  have defined := Polar.sample_lawNormalizable p
  exact (Measure.normalize_congr (sample_acceptedLaw f p (Normal.encode parameters)) _
      (defined.map (refinedPointMap (Normal.encode parameters))
        (refinedPointMap_measurable (Normal.encode parameters)))).trans
    ((Measure.normalize_map _ defined (refinedPointMap (Normal.encode parameters))
        (refinedPointMap_measurable (Normal.encode parameters))).trans
      ((congrArg
          (fun measure : Measure Proposal.pointOrder.space =>
            measure.map (refinedPointMap (Normal.encode parameters))
              (refinedPointMap_measurable (Normal.encode parameters)))
          (Standard.sample_lawStandardPair p)).trans
        (lifted_standardPair_affine parameters)))

/-- The accept decision reads only the Uniform draws. At every reading of one
attempt, accepted mass is the polar source's at every runtime parameter tuple,
because the affine finish is total and mass preserving. -/
@[trust_claim] theorem sample_one_acceptance_lawParameterFree
    (a : FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all)) (sample 1))
    (p : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Polar.sample 1))
    (parameters : Normal.Typed) :
    Kernel.accepted a.kernel (parameters, ()) Set.univ = Kernel.accepted p.kernel () Set.univ := by
  have mapped := congrArg (fun measure : Measure (realSpace .all) => measure Set.univ)
    (sample_acceptedLaw a p parameters)
  rw [Measure.map_apply _ _ _ (realSpace .all).univ] at mapped
  exact mapped

end Law

section FamilyLaw

open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (denoteOn)

/-! ### The sampler's safety on the new core

The affine finish is total and keeps the failure tag, so one attempt accepts
the polar attempt's accepted part mapped by `pointMap`, at every parameter
tuple (`attempt_acceptedMass`). That part has the proposal law's positive
mass of the disk, so the attempt accepts with positive probability everywhere
(`attempt_lawAccepts`), and the promoted retry is safe
(`gaussian_safe`). -/

/-- Every new-core reading of one attempt maps the polar attempt's reading
without changing its draws. -/
theorem attempt_kernel
    (f : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt)
    (p : Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) Polar.attempt)
    (parameters : Normal.Typed) :
    f.kernel (parameters, ()) =
      (p.kernel ()).map (refinedOutcomeMap parameters)
        (refinedOutcomeMap_measurable parameters) := by
  let finished : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.sum .unit Proposal.pointOrder) parameterEnvironment)
      (.sum .unit (.real .all)) finish := ⟨finish_safe⟩
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply
      (.sum .unit Proposal.pointOrder) f finished (parameters, ())).trans
    ?_
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply _ p]
  refine Eq.trans ?_
    (Measure.bind_deterministic _ (refinedOutcomeMap parameters)
      (refinedOutcomeMap_measurable parameters))
  refine congrArg (Measure.bind _) (Kernel.ext fun outcome => ?_)
  rw [Kernel.precomp_apply]
  exact finish_kernel finished parameters outcome

/-- Every new-core reading of one attempt accepts the proposal law's mass of
the disk, at every parameter tuple. -/
@[trust_claim] theorem attempt_acceptedMass
    (f : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt)
    (parameters : Normal.Typed) :
    Kernel.accepted f.kernel (parameters, ()) Set.univ = Proposal.proposalLaw Proposal.disk := by
  let p : Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) Polar.attempt := ⟨Polar.attempt_safe⟩
  have accepted : Kernel.accepted f.kernel (parameters, ()) =
      (Kernel.accepted p.kernel ()).map (refinedPointMap parameters)
        (refinedPointMap_measurable parameters) := by
    unfold Kernel.accepted
    rw [Kernel.comap_apply, Kernel.comap_apply, attempt_kernel f p]
    exact mapped_success parameters _
  rw [accepted, Measure.map_apply _ _ _ (realSpace .all).univ]
  exact Polar.attempt_acceptedMass p

/-- Every safe first-order reading accepts at every typed parameter tuple. -/
@[trust_claim] theorem attempt_lawAccepts
    (a : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt) : Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := .real .all) a := by
  intro input
  rcases input with ⟨parameters, rest⟩
  cases rest
  rw [attempt_acceptedMass a]
  exact Acceptance.proposalLaw_disk_positive

/-- The Gaussian sampler on the new core is safe everywhere: its attempt is,
and accepts with positive probability at every parameter tuple. -/
@[trust_claim, safe_rule] theorem gaussian_safe : Safe gaussian Probability.Measure.Set.univ :=
  (Safe.FirstOrder.FirstOrderInterpretation.promote_retry (o := .real .all) ⟨attempt_safe⟩
    (attempt_lawAccepts _)).safe

/-- Every safe reading of the family attempt accepts the transformed disk
proposal, followed by the affine map at its runtime parameters. -/
@[trust_claim] theorem attempt_acceptedLaw
    (f : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt)
    (parameters : Normal.Typed) :
    Kernel.accepted f.kernel (parameters, ()) =
      (((Proposal.proposalLaw.restrict Proposal.disk).map transformPoint
            transformPoint_measurable).map
          Proposal.pointLift Proposal.pointLift_measurable).map
        (refinedPointMap parameters) (refinedPointMap_measurable parameters) := by
  let p : Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) Polar.attempt := ⟨Polar.attempt_safe⟩
  unfold Kernel.accepted
  rw [Kernel.comap_apply, attempt_kernel f p]
  refine (mapped_success parameters _).trans ?_
  exact congrArg
    (fun measure : Measure Proposal.pointOrder.space =>
      measure.map (refinedPointMap parameters) (refinedPointMap_measurable parameters))
    (Polar.attempt_acceptedLaw p)

/-- The accepted family attempt has finite positive mass at every runtime
parameter tuple. Both deterministic maps preserve the disk proposal's mass. -/
@[trust_claim] theorem attempt_lawNormalizable
    (f : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt)
    (parameters : Normal.Typed) :
    Measure.IsNormalizable (Kernel.accepted f.kernel (parameters, ())) := by
  rw [attempt_acceptedLaw f parameters]
  exact ((Acceptance.proposalDisk_normalizable.map transformPoint transformPoint_measurable).map
      Proposal.pointLift Proposal.pointLift_measurable).map
    (refinedPointMap parameters) (refinedPointMap_measurable parameters)

/-- Normalizing the accepted family attempt gives the exact Normal kernel,
through the polar transform and the same affine map as the sampler. -/
@[trust_claim] theorem attempt_normalLaw
    (f : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt)
    (parameters : Normal.Parameters) :
    Measure.normalize (Kernel.accepted f.kernel (Normal.encode parameters, ()))
        (attempt_lawNormalizable f _) =
      (Normal.kernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  have transformed :=
    Acceptance.proposalDisk_normalizable.map transformPoint transformPoint_measurable
  have lifted := transformed.map Proposal.pointLift Proposal.pointLift_measurable
  have polar : Measure.normalize
        (((Proposal.proposalLaw.restrict Proposal.disk).map transformPoint
            transformPoint_measurable).map
          Proposal.pointLift Proposal.pointLift_measurable)
        lifted = Standard.standardPair.map Proposal.pointLift Proposal.pointLift_measurable :=
    (Measure.normalize_map _ transformed Proposal.pointLift Proposal.pointLift_measurable).trans
      (congrArg
        (fun measure : Measure (Space.product borel borel) =>
          measure.map Proposal.pointLift Proposal.pointLift_measurable)
        ((Measure.normalize_map _ Acceptance.proposalDisk_normalizable transformPoint
            transformPoint_measurable).trans
          Standard.limitingLaw_eq_standardPair))
  exact (Measure.normalize_congr (attempt_acceptedLaw f (Normal.encode parameters)) _
      (lifted.map (refinedPointMap (Normal.encode parameters))
        (refinedPointMap_measurable (Normal.encode parameters)))).trans
    ((Measure.normalize_map _ lifted (refinedPointMap (Normal.encode parameters))
        (refinedPointMap_measurable (Normal.encode parameters))).trans
      ((congrArg
          (fun measure : Measure Proposal.pointOrder.space =>
            measure.map (refinedPointMap (Normal.encode parameters))
              (refinedPointMap_measurable (Normal.encode parameters)))
          polar).trans
        (lifted_standardPair_affine parameters)))

/-- Every safe reading of the promoted retry draws the Normal kernel. Its
held safety and the attempt's pointwise positive acceptance are independent
obligations of the retry law. -/
@[trust_claim] theorem gaussian_kernel
    (g : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.real .all) gaussian)
    (parameters : Normal.Parameters) :
    g.kernel (Normal.encode parameters, ()) =
      (Normal.kernel parameters).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  let a : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.sum .unit (.real .all))
      attempt := ⟨attempt_safe⟩
  have positive : ENNReal.lt ENNReal.zero
      (Kernel.accepted a.kernel (Normal.encode parameters, ()) Set.univ) := by
    rw [attempt_acceptedMass a]
    exact Acceptance.proposalLaw_disk_positive
  exact (Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_normalize g a
      (Normal.encode parameters, ()) positive).trans
    (attempt_normalLaw a parameters)

/-- At a typed parameter tuple, the sampler draws the Normal kernel at the
parameter it reads as. -/
@[trust_claim] theorem gaussian_kernel_at
    (g : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.real .all) gaussian)
    (argument : Normal.Typed) :
    g.kernel (argument, ()) =
      (Normal.kernel (Normal.decode argument)).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable :=
  gaussian_kernel g (Normal.decode argument)

/-- A call draws the Normal kernel at its argument. Purity supplies the raw
evaluation, while the argument's actual safety supplies the substitution. -/
@[trust_claim] theorem gaussian_call_kernel {context : Ctx}
    {environment : FirstOrderContext context} {argument : context ⊢ Proposal.parameterType}
    (pure : Pure argument) (argumentSafe : Safe argument Probability.Measure.Set.univ)
    (g : Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (gaussian.subst (RePPL.Ch.Syntax.Binding.Assignment.cons argument
        RePPL.Ch.Syntax.Binding.Assignment.nil).substitution))
    (input : Env base context) :
    g.kernel input =
      (Normal.kernel (Normal.decode (argument.eval base pure input))).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let source : Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment (.real .all)
      gaussian := ⟨gaussian_safe⟩
  have imagesPure : ∀ {ty : Ty} (boundVar : Var [Proposal.parameterType] ty),
      Pure
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar) := by
    intro _ boundVar
    cases boundVar with
    | head => exact pure
    | tail impossible => nomatch impossible
  have imagesSafe : ∀ {ty : Ty} (boundVar : Var [Proposal.parameterType] ty),
      Safe
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
        Probability.Measure.Set.univ := by
    intro _ boundVar
    cases boundVar with
    | head => exact argumentSafe
    | tail impossible => nomatch impossible
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply g source imagesPure imagesSafe]
  exact gaussian_kernel_at source (argument.eval base pure input)

end FamilyLaw

end RePPL.Distributions.Normal.Polar.Family.Kernel
