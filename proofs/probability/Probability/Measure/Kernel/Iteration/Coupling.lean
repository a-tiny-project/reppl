module

public import Probability.Measure.Kernel.Subtract
public import Probability.Measure.Kernel.Product.Parallel
public import Probability.Measure.Kernel.Iteration.SmallSet
public import Probability.Measure.Kernel.Piecewise
public import Probability.Measure.Kernel.Sum
public import Probability.Measure.Kernel.Scale
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Kernel.Iteration.Termination
public import Probability.Measure.Kernel.Iteration.Minorization
public import Probability.Measure.Kernel.FoldList
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.Kernel.Product.Transport
import Probability.Measure.Integral.Lebesgue.Measure
meta import Trust.Claim

set_option autoImplicit false

/-!
# The small-set coupling

A one-step minorization on `region` splits each fiber there into a shared part,
`weight` times the reference law, and a residual. Two copies of the chain then
run on the pair space. When both copies stand in `region` at the same time,
they couple with probability `weight` by moving together to one draw from the
reference law. Otherwise they move by the normalized product of residuals, and
pairs outside `region × region` move independently. A coupled state moves by
the kernel itself. Each coordinate of the pair chain is a copy of the original
chain, and the mass still uncoupled bounds the total variation between them.
-/

namespace Probability.Measure.Kernel

open Probability.Real

universe u v
variable {α : Type u} {space : Space α}
  {kernel : Kernel space space} {region : Set α}
  {weight : NNReal} {reference : Giry.Law space}

/-- The mass shared by all fibers inside the region. -/
@[expose] public noncomputable def minorant (region : Set α)
    (measurable : space.Measurable region) (weight : NNReal)
    (reference : Giry.Law space) : Kernel space space :=
  piecewise region measurable
    (Kernel.const space (Measure.smul (ENNReal.finite weight) reference.val))
    (Kernel.zero space space)

public theorem minorant_apply_of_mem (measurable : space.Measurable region)
    (weight : NNReal) (reference : Giry.Law space) {input : α}
    (member : region input) :
    minorant region measurable weight reference input =
      Measure.smul (ENNReal.finite weight) reference.val := by
  rw [minorant, piecewise_apply_of_mem _ _ _ _ _ member, Kernel.const_apply]

public theorem minorant_apply_of_not_mem (measurable : space.Measurable region)
    (weight : NNReal) (reference : Giry.Law space) {input : α}
    (outside : ¬ region input) :
    minorant region measurable weight reference input = Measure.zero space := by
  rw [minorant, piecewise_apply_of_not_mem _ _ _ _ _ outside, Kernel.zero_apply]

public theorem minorant_isFinite (measurable : space.Measurable region)
    (weight : NNReal) (reference : Giry.Law space) (input : α) :
    Measure.IsFinite (minorant region measurable weight reference input) := by
  by_cases member : region input
  · rw [minorant_apply_of_mem measurable weight reference member]
    exact Measure.IsFinite.smul _ True.intro reference.property.to_finite
  · rw [minorant_apply_of_not_mem measurable weight reference member]
    exact Measure.IsFinite.zero space

public theorem minorant_le (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    Kernel.le (minorant region measurable weight reference) kernel := by
  intro input event eventMeasurable
  by_cases member : region input
  · rw [minorant_apply_of_mem measurable weight reference member]
    have lower := minor.lower input member event eventMeasurable
    rw [iterate_one] at lower
    exact lower
  · rw [minorant_apply_of_not_mem measurable weight reference member,
      Measure.zero_apply]
    exact ENNReal.zero_le _

/-- The fibers with the shared mass removed inside the region. Outside the
region they are the original fibers. -/
@[expose] public noncomputable def residual
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) : Kernel space space :=
  Kernel.subtract (minorant_isFinite measurable weight reference)
    (minorant_le minor measurable)

public theorem residual_add_minorant
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    Kernel.add (residual minor measurable)
      (minorant region measurable weight reference) = kernel :=
  Kernel.subtract_add _ _

public theorem residual_le (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    Kernel.le (residual minor measurable) kernel :=
  Kernel.subtract_le _ _

public theorem residual_isFinite
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (input : α) :
    Measure.IsFinite (residual minor measurable input) :=
  (minor.markov input).to_finite.of_le
    (residual_le minor measurable input Set.univ space.univ)

public theorem residual_apply_of_not_mem
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {input : α}
    (outside : ¬ region input) :
    residual minor measurable input = kernel input := by
  have fiber := congrArg (fun current => current input)
    (residual_add_minorant minor measurable)
  simp only [Kernel.add_apply,
    minorant_apply_of_not_mem measurable weight reference outside,
    Measure.add_zero] at fiber
  exact fiber

public theorem residual_mass
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {input : α}
    (member : region input) :
    residual minor measurable input Set.univ =
      ENNReal.sub ENNReal.one (ENNReal.finite weight) := by
  rw [residual, Kernel.subtract_apply _ _ input space.univ,
    minorant_apply_of_mem measurable weight reference member,
    Measure.smul_apply_measurable _ _ space.univ,
    reference.property.univ_eq_one, ENNReal.mul_one,
    (minor.markov input).univ_eq_one]

public theorem residual_add_minorant_apply
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (input : α) {event : Set α}
    (eventMeasurable : space.Measurable event) :
    kernel input event =
      ENNReal.add (residual minor measurable input event)
        (minorant region measurable weight reference input event) := by
  calc
    kernel input event =
        Kernel.add (residual minor measurable)
          (minorant region measurable weight reference) input event := by
      rw [residual_add_minorant minor measurable]
    _ = ENNReal.add (residual minor measurable input event)
          (minorant region measurable weight reference input event) := by
      rw [Kernel.add_apply, Measure.add_apply_measurable _ _ eventMeasurable]

/-- At full weight nothing is left once the shared mass is removed. -/
public theorem residual_eq_zero
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (full : weight = NNReal.one)
    {input : α} (member : region input) :
    residual minor measurable input = Measure.zero space := by
  apply (Measure.eq_zero_iff_univ_eq_zero _).mpr
  rw [residual_mass minor measurable member, full]
  exact ENNReal.sub_self ENNReal.one

/-- Uncoupled pairs sit on the left summand and coupled states on the right. -/
public abbrev couplingSpace (space : Space α) : Space (Sum (α × α) α) :=
  Space.sum (Space.product space space) space

@[expose] public def couplingFirst : Sum (α × α) α → α :=
  Sum.elim Prod.fst (fun value => value)

@[expose] public def couplingSecond : Sum (α × α) α → α :=
  Sum.elim Prod.snd (fun value => value)

@[expose] public def uncoupledStates : Set (Sum (α × α) α) :=
  fun state => ∃ pair, state = Sum.inl pair

public theorem couplingFirst_measurable (space : Space α) :
    MeasurableMap (couplingSpace space) space couplingFirst :=
  MeasurableMap.sum_elim (Space.first_measurable space space)
    (MeasurableMap.identity space)

public theorem couplingSecond_measurable (space : Space α) :
    MeasurableMap (couplingSpace space) space couplingSecond :=
  MeasurableMap.sum_elim (Space.second_measurable space space)
    (MeasurableMap.identity space)

public theorem uncoupledStates_measurable (space : Space α) :
    (couplingSpace space).Measurable uncoupledStates := by
  have left : Set.preimage Sum.inl (uncoupledStates (α := α)) = Set.univ := by
    apply Set.ext
    intro pair
    exact ⟨fun _ => True.intro, fun _ => ⟨pair, rfl⟩⟩
  have right : Set.preimage Sum.inr (uncoupledStates (α := α)) = Set.empty := by
    apply Set.ext
    intro value
    constructor
    · rintro ⟨pair, equal⟩
      cases equal
    · exact False.elim
  refine (Space.sum_measurable_iff _ _ _).mpr ⟨?_, ?_⟩
  · rw [left]
    exact (Space.product space space).univ
  · rw [right]
    exact space.empty

/-- The normalizing factor of the residual product after a failed trial. At
full weight the residual product is zero, so this value never multiplies
positive mass. -/
@[expose] public noncomputable def failureScale (weight : NNReal) : ENNReal :=
  ENNReal.finite (NNReal.div NNReal.one (NNReal.sub NNReal.one weight))

/-- Normalizing one residual mass away. The value must vanish at full weight. -/
public theorem failureScale_cancel {weight : NNReal}
    (atMostOne : NNReal.le weight NNReal.one) (value : ENNReal)
    (vanishes : weight = NNReal.one → value = ENNReal.zero) :
    ENNReal.mul (failureScale weight)
        (ENNReal.mul (ENNReal.sub ENNReal.one (ENNReal.finite weight)) value) =
      value := by
  by_cases full : weight = NNReal.one
  · rw [vanishes full, ENNReal.mul_zero, ENNReal.mul_zero]
  · have nonzero : NNReal.sub NNReal.one weight ≠ NNReal.zero := by
      intro zero
      exact full (NNReal.le_antisymm atMostOne (NNReal.sub_eq_zero_iff_le.mp zero))
    rw [← ENNReal.mul_assoc]
    change ENNReal.mul
      (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.sub NNReal.one weight)))
        (ENNReal.finite (NNReal.sub NNReal.one weight))) value = value
    rw [ENNReal.finite_mul_finite, NNReal.div_mul_cancel _ nonzero]
    exact ENNReal.one_mul value

/-- The coupling trial: from `region × region`, both coordinates coupling
at one draw from the reference law, or moving by the normalized residual
product. -/
@[expose] public noncomputable def couplingTrial
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    Kernel (Space.product space space) (couplingSpace space) :=
  Kernel.add
    (Kernel.const (Space.product space space)
      ((Measure.smul (ENNReal.finite weight) reference.val).map Sum.inr
        (MeasurableMap.inr (Space.product space space) space)))
    ((Kernel.smul (failureScale weight)
      (parallel (residual minor measurable) (residual minor measurable)
        (residual_isFinite minor measurable)
        (residual_isFinite minor measurable))).map
      Sum.inl (MeasurableMap.inl (Space.product space space) space))

/-- Two copies of the chain, trying to couple whenever both stand in the
region. -/
@[expose] public noncomputable def couplingKernel
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    Kernel (couplingSpace space) (couplingSpace space) :=
  Kernel.copair
    (piecewise (Set.product region region)
      (Space.product_set_measurable space space measurable measurable)
      (couplingTrial minor measurable)
      ((parallel kernel kernel (fun input => (minor.markov input).to_finite)
          (fun input => (minor.markov input).to_finite)).map
        Sum.inl (MeasurableMap.inl (Space.product space space) space)))
    (kernel.map Sum.inr (MeasurableMap.inr (Space.product space space) space))

public theorem couplingKernel_inr
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (value : α) :
    couplingKernel minor measurable (Sum.inr value) =
      (kernel value).map Sum.inr
        (MeasurableMap.inr (Space.product space space) space) := by
  rw [couplingKernel, copair_inr, Kernel.map_apply]

public theorem couplingKernel_inl_of_mem
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {pair : α × α}
    (member : Set.product region region pair) :
    couplingKernel minor measurable (Sum.inl pair) =
      couplingTrial minor measurable pair := by
  rw [couplingKernel, copair_inl, piecewise_apply_of_mem _ _ _ _ _ member]

public theorem couplingKernel_inl_of_not_mem
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {pair : α × α}
    (outside : ¬ Set.product region region pair) :
    couplingKernel minor measurable (Sum.inl pair) =
      (parallel kernel kernel (fun input => (minor.markov input).to_finite)
          (fun input => (minor.markov input).to_finite) pair).map
        Sum.inl (MeasurableMap.inl (Space.product space space) space) := by
  rw [couplingKernel, copair_inl, piecewise_apply_of_not_mem _ _ _ _ _ outside,
    Kernel.map_apply]

/-- The trial evaluated on a measurable set of coupling states. -/
private theorem couplingTrial_apply
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (pair : α × α)
    {event : Set (Sum (α × α) α)}
    (eventMeasurable : (couplingSpace space).Measurable event) :
    couplingTrial minor measurable pair event =
      ENNReal.add
        (ENNReal.mul (ENNReal.finite weight)
          (reference.val (Set.preimage Sum.inr event)))
        (ENNReal.mul (failureScale weight)
          (parallel (residual minor measurable) (residual minor measurable)
            (residual_isFinite minor measurable)
            (residual_isFinite minor measurable) pair
            (Set.preimage Sum.inl event))) := by
  have inrMeasurable := MeasurableMap.inr (Space.product space space) space
    eventMeasurable
  have inlMeasurable := MeasurableMap.inl (Space.product space space) space
    eventMeasurable
  rw [couplingTrial, Kernel.add_apply,
    Measure.add_apply_measurable _ _ eventMeasurable, Kernel.const_apply,
    Kernel.map_apply _ _ (MeasurableMap.inl (Space.product space space) space),
    Measure.map_apply _ _ (MeasurableMap.inr (Space.product space space) space)
      eventMeasurable,
    Measure.map_apply _ _ (MeasurableMap.inl (Space.product space space) space)
      eventMeasurable,
    Measure.smul_apply_measurable _ _ inrMeasurable, Kernel.smul_apply,
    Measure.smul_apply_measurable _ _ inlMeasurable]

public theorem couplingKernel_isProbability
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (state : Sum (α × α) α) :
    Measure.IsProbability (couplingKernel minor measurable state) := by
  constructor
  cases state with
  | inr value =>
      rw [couplingKernel_inr, Measure.map_apply _ _ _ (couplingSpace space).univ]
      exact (minor.markov value).univ_eq_one
  | inl pair =>
      by_cases member : Set.product region region pair
      · rw [couplingKernel_inl_of_mem minor measurable member,
          couplingTrial_apply minor measurable pair (couplingSpace space).univ]
        have residualMass : parallel (residual minor measurable)
            (residual minor measurable) (residual_isFinite minor measurable)
            (residual_isFinite minor measurable) pair
            (Set.preimage (Sum.inl (β := α)) (Set.univ : Set (Sum (α × α) α))) =
            ENNReal.mul (ENNReal.sub ENNReal.one (ENNReal.finite weight))
              (ENNReal.sub ENNReal.one (ENNReal.finite weight)) := by
          have marginal := congrArg (fun measure => measure Set.univ)
            (parallel_map_fst (residual minor measurable)
              (residual minor measurable) (residual_isFinite minor measurable)
              (residual_isFinite minor measurable) pair)
          rw [Measure.map_apply _ _ _ space.univ,
            Measure.smul_apply_measurable _ _ space.univ,
            residual_mass minor measurable member.1,
            residual_mass minor measurable member.2] at marginal
          exact marginal
        change ENNReal.add
            (ENNReal.mul (ENNReal.finite weight) (reference.val Set.univ))
            (ENNReal.mul (failureScale weight)
              (parallel (residual minor measurable) (residual minor measurable)
                (residual_isFinite minor measurable)
                (residual_isFinite minor measurable) pair
                (Set.preimage (Sum.inl (β := α))
                  (Set.univ : Set (Sum (α × α) α))))) = ENNReal.one
        rw [residualMass,
          failureScale_cancel minor.weightAtMostOne _ (fun full => by
            rw [full]
            exact ENNReal.sub_self ENNReal.one),
          reference.property.univ_eq_one, ENNReal.mul_one, ENNReal.add_comm]
        exact ENNReal.sub_add_cancel minor.weightAtMostOne
      · rw [couplingKernel_inl_of_not_mem minor measurable member,
          Measure.map_apply _ _ _ (couplingSpace space).univ]
        have marginal := congrArg (fun measure => measure Set.univ)
          (parallel_map_fst kernel kernel
            (fun input => (minor.markov input).to_finite)
            (fun input => (minor.markov input).to_finite) pair)
        rw [Measure.map_apply _ _ _ space.univ,
          Measure.smul_apply_measurable _ _ space.univ,
          (minor.markov pair.1).univ_eq_one,
          (minor.markov pair.2).univ_eq_one, ENNReal.mul_one] at marginal
        exact marginal

/-- On a measurable event, the first coordinate's step from a trial pair is
the shared mass plus the first residual. -/
private theorem couplingTrial_first
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {pair : α × α}
    (member : Set.product region region pair) {event : Set α}
    (eventMeasurable : space.Measurable event) :
    couplingTrial minor measurable pair (Set.preimage couplingFirst event) =
      kernel pair.1 event := by
  rw [couplingTrial_apply minor measurable pair
    (couplingFirst_measurable space eventMeasurable)]
  have marginal := congrArg (fun measure => measure event)
    (parallel_map_fst (residual minor measurable) (residual minor measurable)
      (residual_isFinite minor measurable) (residual_isFinite minor measurable)
      pair)
  rw [Measure.map_apply _ _ _ eventMeasurable,
    Measure.smul_apply_measurable _ _ eventMeasurable,
    residual_mass minor measurable member.2] at marginal
  change ENNReal.add
      (ENNReal.mul (ENNReal.finite weight) (reference.val event))
      (ENNReal.mul (failureScale weight)
        (parallel (residual minor measurable) (residual minor measurable)
          (residual_isFinite minor measurable)
          (residual_isFinite minor measurable) pair
          (Set.preimage Prod.fst event))) = kernel pair.1 event
  rw [marginal, failureScale_cancel minor.weightAtMostOne _ (fun full => by
    rw [residual_eq_zero minor measurable full member.1, Measure.zero_apply])]
  have fiber := residual_add_minorant_apply minor measurable pair.1 eventMeasurable
  rw [minorant_apply_of_mem measurable weight reference member.1,
    Measure.smul_apply_measurable _ _ eventMeasurable] at fiber
  rw [ENNReal.add_comm]
  exact fiber.symm

private theorem couplingTrial_second
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {pair : α × α}
    (member : Set.product region region pair) {event : Set α}
    (eventMeasurable : space.Measurable event) :
    couplingTrial minor measurable pair (Set.preimage couplingSecond event) =
      kernel pair.2 event := by
  rw [couplingTrial_apply minor measurable pair
    (couplingSecond_measurable space eventMeasurable)]
  have marginal := congrArg (fun measure => measure event)
    (parallel_map_snd (residual minor measurable) (residual minor measurable)
      (residual_isFinite minor measurable) (residual_isFinite minor measurable)
      pair)
  rw [Measure.map_apply _ _ _ eventMeasurable,
    Measure.smul_apply_measurable _ _ eventMeasurable,
    residual_mass minor measurable member.1] at marginal
  change ENNReal.add
      (ENNReal.mul (ENNReal.finite weight) (reference.val event))
      (ENNReal.mul (failureScale weight)
        (parallel (residual minor measurable) (residual minor measurable)
          (residual_isFinite minor measurable)
          (residual_isFinite minor measurable) pair
          (Set.preimage Prod.snd event))) = kernel pair.2 event
  rw [marginal, failureScale_cancel minor.weightAtMostOne _ (fun full => by
    rw [residual_eq_zero minor measurable full member.2, Measure.zero_apply])]
  have fiber := residual_add_minorant_apply minor measurable pair.2 eventMeasurable
  rw [minorant_apply_of_mem measurable weight reference member.2,
    Measure.smul_apply_measurable _ _ eventMeasurable] at fiber
  rw [ENNReal.add_comm]
  exact fiber.symm

/-- The first coordinate of the coupling moves as the chain. -/
public theorem couplingKernel_first
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    (couplingKernel minor measurable).comp
        (Kernel.deterministic couplingFirst (couplingFirst_measurable space)) =
      (Kernel.deterministic couplingFirst (couplingFirst_measurable space)).comp
        kernel := by
  apply Kernel.ext_measurable
  intro state event eventMeasurable
  rw [comp_deterministic, Kernel.map_apply,
    Measure.map_apply _ _ _ eventMeasurable, deterministic_comp_apply]
  cases state with
  | inr value =>
      rw [couplingKernel_inr, Measure.map_apply _ _ _
        (couplingFirst_measurable space eventMeasurable)]
      rfl
  | inl pair =>
      by_cases member : Set.product region region pair
      · rw [couplingKernel_inl_of_mem minor measurable member]
        exact couplingTrial_first minor measurable member eventMeasurable
      · rw [couplingKernel_inl_of_not_mem minor measurable member,
          Measure.map_apply _ _ _
            (couplingFirst_measurable space eventMeasurable)]
        have marginal := congrArg (fun measure => measure event)
          (parallel_map_fst kernel kernel
            (fun input => (minor.markov input).to_finite)
            (fun input => (minor.markov input).to_finite) pair)
        rw [Measure.map_apply _ _ _ eventMeasurable,
          Measure.smul_apply_measurable _ _ eventMeasurable,
          (minor.markov pair.2).univ_eq_one, ENNReal.one_mul] at marginal
        exact marginal

/-- The second coordinate of the coupling moves as the chain. -/
public theorem couplingKernel_second
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    (couplingKernel minor measurable).comp
        (Kernel.deterministic couplingSecond (couplingSecond_measurable space)) =
      (Kernel.deterministic couplingSecond (couplingSecond_measurable space)).comp
        kernel := by
  apply Kernel.ext_measurable
  intro state event eventMeasurable
  rw [comp_deterministic, Kernel.map_apply,
    Measure.map_apply _ _ _ eventMeasurable, deterministic_comp_apply]
  cases state with
  | inr value =>
      rw [couplingKernel_inr, Measure.map_apply _ _ _
        (couplingSecond_measurable space eventMeasurable)]
      rfl
  | inl pair =>
      by_cases member : Set.product region region pair
      · rw [couplingKernel_inl_of_mem minor measurable member]
        exact couplingTrial_second minor measurable member eventMeasurable
      · rw [couplingKernel_inl_of_not_mem minor measurable member,
          Measure.map_apply _ _ _
            (couplingSecond_measurable space eventMeasurable)]
        have marginal := congrArg (fun measure => measure event)
          (parallel_map_snd kernel kernel
            (fun input => (minor.markov input).to_finite)
            (fun input => (minor.markov input).to_finite) pair)
        rw [Measure.map_apply _ _ _ eventMeasurable,
          Measure.smul_apply_measurable _ _ eventMeasurable,
          (minor.markov pair.1).univ_eq_one, ENNReal.one_mul] at marginal
        exact marginal

private theorem deterministic_identity_comp {β : Type u} {target : Space β}
    (next : Kernel space target) :
    (Kernel.deterministic (fun value => value) (MeasurableMap.identity space)).comp
      next = next := by
  apply Kernel.ext
  intro input
  rw [deterministic_comp_apply]

private theorem comp_deterministic_identity {β : Type u} {source : Space β}
    (first : Kernel source space) :
    first.comp
      (Kernel.deterministic (fun value => value) (MeasurableMap.identity space)) =
      first := by
  rw [comp_deterministic]
  apply Kernel.ext
  intro input
  rw [Kernel.map_apply, Measure.map_id]

private theorem iterate_marginal
    (coupled : Kernel (couplingSpace space) (couplingSpace space))
    (projection : Sum (α × α) α → α)
    (projectionMeasurable : MeasurableMap (couplingSpace space) space projection)
    (step : coupled.comp (Kernel.deterministic projection projectionMeasurable) =
      (Kernel.deterministic projection projectionMeasurable).comp kernel)
    (count : Nat) :
    (iterate coupled count).comp
        (Kernel.deterministic projection projectionMeasurable) =
      (Kernel.deterministic projection projectionMeasurable).comp
        (iterate kernel count) := by
  induction count with
  | zero =>
      rw [iterate_zero, iterate_zero, deterministic_identity_comp,
        comp_deterministic_identity]
  | succ count induction =>
      rw [iterate_succ, iterate_succ, comp_assoc, induction, ← comp_assoc, step,
        comp_assoc]

/-- Each coordinate of the iterated coupling is the iterated chain. -/
public theorem small_set_coupling_marginals
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (count : Nat) :
    (iterate (couplingKernel minor measurable) count).comp
        (Kernel.deterministic couplingFirst (couplingFirst_measurable space)) =
      (Kernel.deterministic couplingFirst (couplingFirst_measurable space)).comp
        (iterate kernel count) ∧
    (iterate (couplingKernel minor measurable) count).comp
        (Kernel.deterministic couplingSecond (couplingSecond_measurable space)) =
      (Kernel.deterministic couplingSecond (couplingSecond_measurable space)).comp
        (iterate kernel count) :=
  ⟨iterate_marginal _ _ _ (couplingKernel_first minor measurable) count,
    iterate_marginal _ _ _ (couplingKernel_second minor measurable) count⟩

/-- Once coupled, the two copies stay coupled. -/
public theorem coupled_absorbing
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (count : Nat) (value : α) :
    iterate (couplingKernel minor measurable) count (Sum.inr value)
      uncoupledStates = ENNReal.zero := by
  induction count generalizing value with
  | zero =>
      rw [iterate_zero, Kernel.deterministic_apply,
        Measure.dirac_apply _ _ (uncoupledStates_measurable space)]
      apply ite_eq_right
      rintro ⟨pair, equal⟩
      cases equal
  | succ count induction =>
      rw [iterate_succ, comp_apply_measurable _ _ _
          (uncoupledStates_measurable space),
        couplingKernel_inr,
        lintegral_map _ _ _
          ((iterate (couplingKernel minor measurable) count).measurable
            (uncoupledStates_measurable space))]
      rw [lintegral_congr _ (fun other => induction other)]
      exact lintegral_zero _

/-- The uncoupled mass bounds the total variation between the two coordinates. -/
public theorem coupling_totalVariation_le
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (count : Nat)
    (state : Sum (α × α) α) :
    ENNReal.le
      (Giry.Law.totalVariation
        ⟨iterate kernel count (couplingFirst state),
          iterate_isProbability kernel minor.markov count (couplingFirst state)⟩
        ⟨iterate kernel count (couplingSecond state),
          iterate_isProbability kernel minor.markov count (couplingSecond state)⟩)
      (iterate (couplingKernel minor measurable) count state uncoupledStates) := by
  have marginals := small_set_coupling_marginals minor measurable count
  let coupled := iterate (couplingKernel minor measurable) count state
  have coordinate : ∀ (projection : Sum (α × α) α → α)
      (projectionMeasurable : MeasurableMap (couplingSpace space) space projection),
      (iterate (couplingKernel minor measurable) count).comp
          (Kernel.deterministic projection projectionMeasurable) =
        (Kernel.deterministic projection projectionMeasurable).comp
          (iterate kernel count) →
      ∀ event, space.Measurable event →
        iterate kernel count (projection state) event =
          coupled (Set.preimage projection event) := by
    intro projection projectionMeasurable equal event eventMeasurable
    have evaluated := congrArg (fun current => current state event) equal
    rw [comp_deterministic, Kernel.map_apply,
      Measure.map_apply _ _ _ eventMeasurable,
      deterministic_comp_apply] at evaluated
    exact evaluated.symm
  have oneSided : ∀ (event : Set α), space.Measurable event →
      ∀ (leftProjection rightProjection : Sum (α × α) α → α),
      (∀ value, leftProjection (Sum.inr value) = rightProjection (Sum.inr value)) →
      ENNReal.le
        (ENNReal.sub (coupled (Set.preimage leftProjection event))
          (coupled (Set.preimage rightProjection event)))
        (coupled uncoupledStates) := by
    intro event _ leftProjection rightProjection agree
    apply ENNReal.sub_le_iff_le_add.mpr
    apply ENNReal.le_trans (coupled.mono (right := Set.union uncoupledStates
      (Set.preimage rightProjection event)) ?_)
      (coupled.union_le _ _)
    intro target member
    cases target with
    | inl pair => exact Or.inl ⟨pair, rfl⟩
    | inr value =>
        apply Or.inr
        change event (rightProjection (Sum.inr value))
        rw [← agree value]
        exact member
  unfold Giry.Law.totalVariation
  apply ENNReal.supremum_le
  rintro distance ⟨event, eventMeasurable, rfl⟩
  change ENNReal.le
    (ENNReal.max
      (ENNReal.sub (iterate kernel count (couplingFirst state) event)
        (iterate kernel count (couplingSecond state) event))
      (ENNReal.sub (iterate kernel count (couplingSecond state) event)
        (iterate kernel count (couplingFirst state) event)))
    (coupled uncoupledStates)
  rw [coordinate couplingFirst (couplingFirst_measurable space) marginals.1 event
      eventMeasurable,
    coordinate couplingSecond (couplingSecond_measurable space) marginals.2 event
      eventMeasurable]
  exact ENNReal.max_le
    (oneSided event eventMeasurable couplingFirst couplingSecond (fun _ => rfl))
    (oneSided event eventMeasurable couplingSecond couplingFirst (fun _ => rfl))

/-- The pair chain with the coupled mass removed. A trial pair keeps the
normalized residual product, and every other pair moves independently. -/
@[expose] public noncomputable def uncoupledKernel
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) :
    Kernel (Space.product space space) (Space.product space space) :=
  piecewise (Set.product region region)
    (Space.product_set_measurable space space measurable measurable)
    (Kernel.smul (failureScale weight)
      (parallel (residual minor measurable) (residual minor measurable)
        (residual_isFinite minor measurable) (residual_isFinite minor measurable)))
    (parallel kernel kernel (fun input => (minor.markov input).to_finite)
      (fun input => (minor.markov input).to_finite))

/-- The mass still uncoupled after `count` steps from a pair. -/
@[expose] public noncomputable def uncoupledMass
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (count : Nat) (pair : α × α) : ENNReal :=
  iterate (uncoupledKernel minor measurable) count pair Set.univ

public theorem uncoupledKernel_apply_of_mem
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {pair : α × α}
    (member : Set.product region region pair) :
    uncoupledKernel minor measurable pair =
      Measure.smul (failureScale weight)
        (parallel (residual minor measurable) (residual minor measurable)
          (residual_isFinite minor measurable)
          (residual_isFinite minor measurable) pair) := by
  rw [uncoupledKernel, piecewise_apply_of_mem _ _ _ _ _ member, Kernel.smul_apply]

public theorem uncoupledKernel_apply_of_not_mem
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {pair : α × α}
    (outside : ¬ Set.product region region pair) :
    uncoupledKernel minor measurable pair =
      parallel kernel kernel (fun input => (minor.markov input).to_finite)
        (fun input => (minor.markov input).to_finite) pair := by
  rw [uncoupledKernel, piecewise_apply_of_not_mem _ _ _ _ _ outside]

/-- A failed trial keeps mass `1 − ε`. -/
public theorem uncoupledKernel_region_mass
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (pair : α × α)
    (member : Set.product region region pair) :
    uncoupledKernel minor measurable pair Set.univ =
      ENNReal.sub ENNReal.one (ENNReal.finite weight) := by
  rw [uncoupledKernel_apply_of_mem minor measurable member,
    Measure.smul_apply_measurable _ _ (Space.product space space).univ,
    parallel_apply_univ, residual_mass minor measurable member.1,
    residual_mass minor measurable member.2,
    failureScale_cancel minor.weightAtMostOne _ (fun full => by
      rw [full]
      exact ENNReal.sub_self ENNReal.one)]

public theorem uncoupledKernel_le_one
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (pair : α × α) :
    ENNReal.le (uncoupledKernel minor measurable pair Set.univ) ENNReal.one := by
  by_cases member : Set.product region region pair
  · rw [uncoupledKernel_region_mass minor measurable pair member]
    exact ENNReal.sub_le_self _ _
  · rw [uncoupledKernel_apply_of_not_mem minor measurable member,
      parallel_apply_univ, (minor.markov pair.1).univ_eq_one,
      (minor.markov pair.2).univ_eq_one, ENNReal.mul_one]
    exact ENNReal.le_refl _

public theorem uncoupledMass_antitone
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) {first second : Nat}
    (included : first ≤ second) (pair : α × α) :
    ENNReal.le (uncoupledMass minor measurable second pair)
      (uncoupledMass minor measurable first pair) :=
  iterate_mass_antitone _ (uncoupledKernel_le_one minor measurable) included pair

/-- The uncoupled coupling mass is the mass of the uncoupled pair chain. -/
public theorem iterate_couplingKernel_inl
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (count : Nat) (pair : α × α) :
    iterate (couplingKernel minor measurable) count (Sum.inl pair)
      uncoupledStates = uncoupledMass minor measurable count pair := by
  induction count generalizing pair with
  | zero =>
      rw [iterate_zero, Kernel.deterministic_apply,
        Measure.dirac_apply _ _ (uncoupledStates_measurable space),
        ite_eq_left ⟨pair, rfl⟩, uncoupledMass, iterate_zero,
        Kernel.deterministic_apply, Measure.dirac_apply_univ]
  | succ count induction =>
      let continuation := fun state =>
        iterate (couplingKernel minor measurable) count state uncoupledStates
      have continuationMeasurable : ENNRealMeasurable (couplingSpace space)
          continuation :=
        (iterate (couplingKernel minor measurable) count).measurable
          (uncoupledStates_measurable space)
      have onPairs : ∀ other, continuation (Sum.inl other) =
          uncoupledMass minor measurable count other := induction
      have onCoupled : ∀ value, continuation (Sum.inr value) = ENNReal.zero :=
        coupled_absorbing minor measurable count
      rw [iterate_succ, comp_apply_measurable _ _ _
          (uncoupledStates_measurable space), uncoupledMass, iterate_succ,
        comp_apply_measurable _ _ _ (Space.product space space).univ]
      change lintegral (couplingKernel minor measurable (Sum.inl pair)) continuation =
        lintegral (uncoupledKernel minor measurable pair)
          (uncoupledMass minor measurable count)
      by_cases member : Set.product region region pair
      · rw [couplingKernel_inl_of_mem minor measurable member, couplingTrial,
          Kernel.add_apply, lintegral_add_measure, Kernel.const_apply,
          lintegral_map _ _ (MeasurableMap.inr (Space.product space space) space)
            continuationMeasurable,
          Kernel.map_apply _ _ (MeasurableMap.inl (Space.product space space) space),
          lintegral_map _ _ (MeasurableMap.inl (Space.product space space) space)
            continuationMeasurable,
          Kernel.smul_apply, uncoupledKernel_apply_of_mem minor measurable member,
          lintegral_congr _ onCoupled, lintegral_zero, ENNReal.zero_add]
        exact lintegral_congr _ onPairs
      · rw [couplingKernel_inl_of_not_mem minor measurable member,
          lintegral_map _ _ _ continuationMeasurable,
          uncoupledKernel_apply_of_not_mem minor measurable member]
        exact lintegral_congr _ onPairs

/-- No mass is coupled before the first step. -/
public theorem uncoupledMass_zero
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (pair : α × α) :
    uncoupledMass minor measurable 0 pair = ENNReal.one := by
  rw [uncoupledMass, iterate_zero, Kernel.deterministic_apply,
    Measure.dirac_apply_univ]

/-- A set the independent pair chain misses is missed by the uncoupled chain,
including at full weight. -/
public theorem uncoupledKernel_null_of_parallel_null
    (minor : MinorizationOn kernel region 1 weight reference)
    (measurable : space.Measurable region) (pair : α × α)
    {event : Set (α × α)}
    (eventMeasurable : (Space.product space space).Measurable event)
    (zero : parallel kernel kernel (fun input => (minor.markov input).to_finite)
      (fun input => (minor.markov input).to_finite) pair event = ENNReal.zero) :
    uncoupledKernel minor measurable pair event = ENNReal.zero := by
  by_cases member : Set.product region region pair
  · rw [uncoupledKernel_apply_of_mem minor measurable member,
      Measure.smul_apply_measurable _ _ eventMeasurable]
    have below := parallel_le_parallel (residual_isFinite minor measurable)
      (residual_isFinite minor measurable)
      (fun input => (minor.markov input).to_finite)
      (fun input => (minor.markov input).to_finite)
      (residual_le minor measurable) (residual_le minor measurable)
      pair event eventMeasurable
    rw [zero] at below
    rw [ENNReal.eq_zero_of_le_zero below, ENNReal.mul_zero]
  · rw [uncoupledKernel_apply_of_not_mem minor measurable member]
    exact zero

/-- The diagonal subset `{(x, y) | x = y}` of the product space. -/
@[expose] public def diagonalSet {α : Type u} : Set (α × α) :=
  fun pair => pair.1 = pair.2

/-- The off-diagonal disagreement subset `{(x, y) | x ≠ y}` of the product space. -/
@[expose] public def offDiagonal {α : Type u} : Set (α × α) :=
  fun pair => pair.1 ≠ pair.2

/-- The diagonal embedding `x ↦ (x, x)`. -/
@[expose] public def diagMap (_space : Space α) : α → α × α :=
  fun value => (value, value)

@[trust_claim] public theorem diagMap_measurable (space : Space α) :
    MeasurableMap space (Space.product space space) (diagMap space) :=
  Space.pair_measurable (MeasurableMap.identity space) (MeasurableMap.identity space)

@[trust_claim] public theorem offDiagonal_eq_compl {α : Type u} :
    offDiagonal (α := α) = Set.complement (diagonalSet (α := α)) :=
  rfl

@[trust_claim] public theorem offDiagonal_measurable_of_diagonal
    (diagMeas : (Space.product space space).Measurable (diagonalSet (α := α))) :
    (Space.product space space).Measurable (offDiagonal (α := α)) :=
  (Space.product space space).complement diagMeas

/-- A joint measure on `space × space` whose coordinate marginals are `left` and
`right`. -/
public structure IsMeasureCoupling (left right : Measure space)
    (joint : Measure (Space.product space space)) : Prop where
  first : joint.map Prod.fst (Space.first_measurable space space) = left
  second : joint.map Prod.snd (Space.second_measurable space space) = right

@[trust_claim] public theorem IsMeasureCoupling.isProbability
    {left right : Measure space} {joint : Measure (Space.product space space)}
    (coupling : IsMeasureCoupling left right joint)
    (leftProb : Measure.IsProbability left) :
    Measure.IsProbability joint := by
  refine ⟨?_⟩
  have mass := congrArg (fun m => m Set.univ) coupling.first
  rw [Measure.map_apply _ _ (Space.first_measurable space space) space.univ] at mass
  exact mass.trans leftProb.univ_eq_one

@[trust_claim] public theorem IsMeasureCoupling.prod
    {left right : Measure space}
    (leftProb : Measure.IsProbability left)
    (rightProb : Measure.IsProbability right) :
    IsMeasureCoupling left right
      (Measure.prod left right (Measure.SFinite.ofFinite rightProb.to_finite)) where
  first := by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ (Space.first_measurable space space) eventMeasurable,
      Measure.prod_apply left right _ (Space.first_measurable space space eventMeasurable)]
    have sliceEq : (fun x : α => right (Set.preimage (fun y => (x, y)) (Set.preimage Prod.fst event))) =
        ennrealIndicator event (fun _ => ENNReal.one) := by
      funext x
      by_cases hx : event x
      · have preUniv : Set.preimage (fun y : α => (x, y)) (Set.preimage Prod.fst event) = Set.univ := by
          apply Set.ext
          intro y
          exact ⟨fun _ => trivial, fun _ => hx⟩
        rw [preUniv, rightProb.univ_eq_one, ennrealIndicator_of_mem hx]
      · have preEmpty : Set.preimage (fun y : α => (x, y)) (Set.preimage Prod.fst event) = Set.empty := by
          apply Set.ext
          intro y
          exact ⟨fun h => hx h, False.elim⟩
        rw [preEmpty, right.empty_apply, ennrealIndicator_of_not_mem hx]
    rw [sliceEq, ← apply_eq_lintegral_indicator left eventMeasurable]
  second := by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ (Space.second_measurable space space) eventMeasurable,
      Measure.prod_apply left right _ (Space.second_measurable space space eventMeasurable)]
    change lintegral left (fun _ => right event) = right event
    rw [lintegral_const, leftProb.univ_eq_one, ENNReal.mul_one]

@[trust_claim] public theorem IsMeasureCoupling.diag (measure : Measure space) :
    IsMeasureCoupling measure measure (measure.map (diagMap space) (diagMap_measurable space)) where
  first := by
    rw [Measure.map_comp]
    exact Measure.map_id measure
  second := by
    rw [Measure.map_comp]
    exact Measure.map_id measure

@[trust_claim] public theorem IsMeasureCoupling.symm
    {left right : Measure space} {joint : Measure (Space.product space space)}
    (coupling : IsMeasureCoupling left right joint) :
    IsMeasureCoupling right left
      (joint.map (fun pair => (pair.2, pair.1)) (Space.swap_measurable space space)) where
  first := by
    rw [Measure.map_comp]
    exact coupling.second
  second := by
    rw [Measure.map_comp]
    exact coupling.first

@[trust_claim] public theorem IsMeasureCoupling.reverseSemiproduct
    (base : Measure space) (step : Kernel space space)
    (stepMarkov : ∀ input, Measure.IsProbability (step input)) :
    IsMeasureCoupling (base.bind step) base
      (Measure.reverseSemiproduct base step (Kernel.IsSFinite.ofMarkov stepMarkov)) where
  first := by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ (Space.first_measurable space space) eventMeasurable,
      Measure.reverseSemiproduct_apply base step _ (Space.first_measurable space space eventMeasurable),
      Measure.bind_apply base step eventMeasurable]
    exact lintegral_congr base fun _ => rfl
  second := by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ (Space.second_measurable space space) eventMeasurable,
      Measure.reverseSemiproduct_apply base step _ (Space.second_measurable space space eventMeasurable)]
    have sliceEq : (fun second : α =>
        step second (Set.preimage (fun first => (first, second)) (Set.preimage Prod.snd event))) =
        ennrealIndicator event (fun _ => ENNReal.one) := by
      funext second
      by_cases hMem : event second
      · have preUniv : Set.preimage (fun first : α => (first, second)) (Set.preimage Prod.snd event) =
            Set.univ := by
          apply Set.ext
          intro first
          exact ⟨fun _ => trivial, fun _ => hMem⟩
        rw [preUniv, (stepMarkov second).univ_eq_one, ennrealIndicator_of_mem hMem]
      · have preEmpty : Set.preimage (fun first : α => (first, second)) (Set.preimage Prod.snd event) =
            Set.empty := by
          apply Set.ext
          intro first
          exact ⟨fun h => hMem h, False.elim⟩
        rw [preEmpty, (step second).empty_apply, ennrealIndicator_of_not_mem hMem]
    rw [sliceEq, ← apply_eq_lintegral_indicator base eventMeasurable]

/-- Fundamental coupling inequality against any superset of the off-diagonal
disagreement set; requires no measurability assumption on the set. -/
@[trust_claim] public theorem totalVariation_le_disagree_of_superset
    (left right : Giry.Law space)
    {joint : Measure (Space.product space space)}
    (coupling : IsMeasureCoupling left.val right.val joint)
    {disagree : Set (α × α)}
    (covers : ∀ pair : α × α, pair.1 ≠ pair.2 → disagree pair) :
    ENNReal.le (Giry.Law.totalVariation left right) (joint disagree) := by
  have oneSided : ∀ (event : Set α), space.Measurable event →
      ENNReal.le
        (ENNReal.sub (left.val event) (right.val event))
        (joint disagree) ∧
      ENNReal.le
        (ENNReal.sub (right.val event) (left.val event))
        (joint disagree) := by
    intro event eventMeasurable
    have leftEq : left.val event = joint (Set.preimage Prod.fst event) := by
      have h := congrArg (fun m => m event) coupling.first.symm
      rwa [Measure.map_apply _ _ (Space.first_measurable space space) eventMeasurable] at h
    have rightEq : right.val event = joint (Set.preimage Prod.snd event) := by
      have h := congrArg (fun m => m event) coupling.second.symm
      rwa [Measure.map_apply _ _ (Space.second_measurable space space) eventMeasurable] at h
    rw [leftEq, rightEq]
    constructor
    · apply ENNReal.sub_le_iff_le_add.mpr
      refine ENNReal.le_trans (joint.mono (right := Set.union disagree (Set.preimage Prod.snd event)) ?_)
        (joint.union_le _ _)
      intro pair hfst
      by_cases hEq : pair.1 = pair.2
      · exact Or.inr (show event pair.2 from hEq ▸ hfst)
      · exact Or.inl (covers pair hEq)
    · apply ENNReal.sub_le_iff_le_add.mpr
      refine ENNReal.le_trans (joint.mono (right := Set.union disagree (Set.preimage Prod.fst event)) ?_)
        (joint.union_le _ _)
      intro pair hsnd
      by_cases hEq : pair.1 = pair.2
      · exact Or.inr (show event pair.1 from hEq.symm ▸ hsnd)
      · exact Or.inl (covers pair hEq)
  unfold Giry.Law.totalVariation
  apply ENNReal.supremum_le
  rintro distance ⟨event, eventMeasurable, rfl⟩
  have bounds := oneSided event eventMeasurable
  exact ENNReal.max_le bounds.1 bounds.2

/-- Fundamental coupling inequality: the total variation between two probability
laws is bounded above by the off-diagonal probability under any coupling. -/
@[trust_claim] public theorem totalVariation_le_disagree
    (left right : Giry.Law space)
    {joint : Measure (Space.product space space)}
    (coupling : IsMeasureCoupling left.val right.val joint) :
    ENNReal.le (Giry.Law.totalVariation left right) (joint offDiagonal) :=
  totalVariation_le_disagree_of_superset left right coupling (fun _ hNe => hNe)

/-- A Markov coupling of two transition kernels `left` and `right` on `space × space`:
the first marginal from `(x, y)` is `left x` and the second marginal is `right y`. -/
public structure IsCoupling (left right : Kernel space space)
    (coupled : Kernel (Space.product space space) (Space.product space space)) : Prop where
  first : ∀ pair : α × α, (coupled pair).map Prod.fst (Space.first_measurable space space) = left pair.1
  second : ∀ pair : α × α, (coupled pair).map Prod.snd (Space.second_measurable space space) = right pair.2

@[trust_claim] public theorem IsCoupling.markov
    {left right : Kernel space space}
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling left right coupled)
    (leftMarkov : ∀ input, Measure.IsProbability (left input))
    (pair : α × α) :
    Measure.IsProbability (coupled pair) :=
  IsMeasureCoupling.isProbability ⟨coupling.first pair, coupling.second pair⟩ (leftMarkov pair.1)

@[trust_claim] public theorem IsCoupling.isMeasureCoupling_bind
    {μ ν : Measure space} {γ : Measure (Space.product space space)}
    {left right : Kernel space space}
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (init : IsMeasureCoupling μ ν γ)
    (step : IsCoupling left right coupled) :
    IsMeasureCoupling (μ.bind left) (ν.bind right) (γ.bind coupled) where
  first := by
    rw [Measure.map_bind γ coupled Prod.fst (Space.first_measurable space space)]
    have kernelEq : coupled.map Prod.fst (Space.first_measurable space space) =
        left.precomp Prod.fst (Space.first_measurable space space) := by
      apply Kernel.ext
      intro pair
      rw [Kernel.map_apply, Kernel.precomp_apply]
      exact step.first pair
    rw [kernelEq, ← Measure.bind_map γ Prod.fst (Space.first_measurable space space) left, init.first]
  second := by
    rw [Measure.map_bind γ coupled Prod.snd (Space.second_measurable space space)]
    have kernelEq : coupled.map Prod.snd (Space.second_measurable space space) =
        right.precomp Prod.snd (Space.second_measurable space space) := by
      apply Kernel.ext
      intro pair
      rw [Kernel.map_apply, Kernel.precomp_apply]
      exact step.second pair
    rw [kernelEq, ← Measure.bind_map γ Prod.snd (Space.second_measurable space space) right, init.second]

/-- Sequential composition of Markov couplings is a coupling of the composed kernels. -/
@[trust_claim] public theorem comp_isCoupling
    {left₁ right₁ left₂ right₂ : Kernel space space}
    {coupled₁ coupled₂ : Kernel (Space.product space space) (Space.product space space)}
    (first : IsCoupling left₁ right₁ coupled₁)
    (second : IsCoupling left₂ right₂ coupled₂) :
    IsCoupling (left₁.comp left₂) (right₁.comp right₂) (coupled₁.comp coupled₂) where
  first := fun pair => by
    rw [Kernel.comp_apply, Kernel.comp_apply]
    exact (second.isMeasureCoupling_bind ⟨first.first pair, first.second pair⟩).first
  second := fun pair => by
    rw [Kernel.comp_apply, Kernel.comp_apply]
    exact (second.isMeasureCoupling_bind ⟨first.first pair, first.second pair⟩).second

/-- The identity kernel on pairs faithfully couples the identity kernel with itself. -/
@[trust_claim] public theorem stay_isCoupling (space : Space α) :
    IsCoupling
      (Kernel.deterministic (fun value => value) (MeasurableMap.identity space))
      (Kernel.deterministic (fun value => value) (MeasurableMap.identity space))
      (Kernel.deterministic (fun pair => pair) (MeasurableMap.identity (Space.product space space))) where
  first := fun pair => by
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac Prod.fst (Space.first_measurable space space) pair]
  second := fun pair => by
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac Prod.snd (Space.second_measurable space space) pair]

/-- Iterating a Markov coupling `n` times couples the `n`-step iterates. -/
@[trust_claim] public theorem iterate_isCoupling
    {left right : Kernel space space}
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling left right coupled) (count : Nat) :
    IsCoupling (iterate left count) (iterate right count) (iterate coupled count) := by
  induction count with
  | zero => exact stay_isCoupling space
  | succ count ih =>
      rw [iterate_succ, iterate_succ, iterate_succ]
      exact comp_isCoupling coupling ih

@[trust_claim] public theorem IsCoupling.isMeasureCoupling_iterate
    {μ ν : Measure space} {γ : Measure (Space.product space space)}
    {left right : Kernel space space}
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (init : IsMeasureCoupling μ ν γ)
    (step : IsCoupling left right coupled) (count : Nat) :
    IsMeasureCoupling (μ.bind (iterate left count)) (ν.bind (iterate right count))
      (γ.bind (iterate coupled count)) :=
  (iterate_isCoupling step count).isMeasureCoupling_bind init

/-- A convex mixture of couplings couples the corresponding mixtures of marginals. -/
@[trust_claim] public theorem mixture_isCoupling (weight : NNReal)
    {left₁ right₁ left₂ right₂ : Kernel space space}
    {coupled₁ coupled₂ : Kernel (Space.product space space) (Space.product space space)}
    (first : IsCoupling left₁ right₁ coupled₁)
    (second : IsCoupling left₂ right₂ coupled₂) :
    IsCoupling (Kernel.mixture weight left₁ left₂) (Kernel.mixture weight right₁ right₂)
      (Kernel.mixture weight coupled₁ coupled₂) where
  first := fun pair => by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ (Space.first_measurable space space) eventMeasurable,
      Kernel.mixture, Kernel.mixture, Kernel.add_apply, Kernel.add_apply,
      Measure.add_apply_measurable _ _ (Space.first_measurable space space eventMeasurable),
      Measure.add_apply_measurable _ _ eventMeasurable,
      Kernel.smul_apply, Kernel.smul_apply, Kernel.smul_apply, Kernel.smul_apply,
      Measure.smul_apply_measurable _ _ (Space.first_measurable space space eventMeasurable),
      Measure.smul_apply_measurable _ _ (Space.first_measurable space space eventMeasurable),
      Measure.smul_apply_measurable _ _ eventMeasurable,
      Measure.smul_apply_measurable _ _ eventMeasurable]
    have h₁ := congrArg (fun m => m event) (first.first pair)
    have h₂ := congrArg (fun m => m event) (second.first pair)
    rw [Measure.map_apply _ _ (Space.first_measurable space space) eventMeasurable] at h₁ h₂
    rw [h₁, h₂]
  second := fun pair => by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ (Space.second_measurable space space) eventMeasurable,
      Kernel.mixture, Kernel.mixture, Kernel.add_apply, Kernel.add_apply,
      Measure.add_apply_measurable _ _ (Space.second_measurable space space eventMeasurable),
      Measure.add_apply_measurable _ _ eventMeasurable,
      Kernel.smul_apply, Kernel.smul_apply, Kernel.smul_apply, Kernel.smul_apply,
      Measure.smul_apply_measurable _ _ (Space.second_measurable space space eventMeasurable),
      Measure.smul_apply_measurable _ _ (Space.second_measurable space space eventMeasurable),
      Measure.smul_apply_measurable _ _ eventMeasurable,
      Measure.smul_apply_measurable _ _ eventMeasurable]
    have h₁ := congrArg (fun m => m event) (first.second pair)
    have h₂ := congrArg (fun m => m event) (second.second pair)
    rw [Measure.map_apply _ _ (Space.second_measurable space space) eventMeasurable] at h₁ h₂
    rw [h₁, h₂]

/-- Shared independent refresh couples `Kernel.const space μ` with itself in one step. -/
@[trust_claim] public theorem refresh_isCoupling (measure : Measure space) :
    IsCoupling (Kernel.const space measure) (Kernel.const space measure)
      (Kernel.const (Space.product space space) (measure.map (diagMap space) (diagMap_measurable space))) where
  first := fun _ => (IsMeasureCoupling.diag measure).first
  second := fun _ => (IsMeasureCoupling.diag measure).second

/-- Independent parallel product of Markov kernels is a coupling. -/
@[trust_claim] public theorem parallel_isCoupling
    {left right : Kernel space space}
    (leftMarkov : ∀ input, Measure.IsProbability (left input))
    (rightMarkov : ∀ input, Measure.IsProbability (right input)) :
    IsCoupling left right
      (parallel left right (fun x => (leftMarkov x).to_finite) (fun y => (rightMarkov y).to_finite)) where
  first := fun pair => by
    rw [parallel_map_fst, (rightMarkov pair.2).univ_eq_one, Measure.one_smul]
  second := fun pair => by
    rw [parallel_map_snd, (leftMarkov pair.1).univ_eq_one, Measure.one_smul]

/-- Faithfulness of a pair kernel: starting on the diagonal `(x, x)`, the next
pair is concentrated on the diagonal (equals the diagonal pushforward of its
first marginal). Works on any measurable space without assuming a measurable
diagonal. -/
public def IsFaithful
    (coupled : Kernel (Space.product space space) (Space.product space space)) : Prop :=
  ∀ input : α,
    coupled (input, input) =
      ((coupled (input, input)).map Prod.fst (Space.first_measurable space space)).map
        (diagMap space) (diagMap_measurable space)

@[trust_claim] public theorem isFaithful_iff_of_coupling
    {step : Kernel space space}
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled) :
    IsFaithful coupled ↔
      ∀ input : α, coupled (input, input) =
        (step input).map (diagMap space) (diagMap_measurable space) := by
  constructor
  · intro faithful input
    have h := faithful input
    rw [coupling.first (input, input)] at h
    exact h
  · intro h input
    rw [coupling.first (input, input)]
    exact h input

@[trust_claim] public theorem stay_isFaithful (space : Space α) :
    IsFaithful (Kernel.deterministic (fun pair => pair) (MeasurableMap.identity (Space.product space space))) := by
  intro input
  rw [Kernel.deterministic_apply,
    Measure.map_dirac Prod.fst (Space.first_measurable space space) (input, input),
    Measure.map_dirac (diagMap space) (diagMap_measurable space) input]
  rfl

@[trust_claim] public theorem refresh_isFaithful (measure : Measure space) :
    IsFaithful (Kernel.const (Space.product space space)
      (measure.map (diagMap space) (diagMap_measurable space))) := by
  intro input
  rw [Kernel.const_apply, (IsMeasureCoupling.diag measure).first]

/-- Sequential composition preserves faithfulness. -/
@[trust_claim] public theorem comp_isFaithful
    {coupled₁ coupled₂ : Kernel (Space.product space space) (Space.product space space)}
    (first : IsFaithful coupled₁) (second : IsFaithful coupled₂) :
    IsFaithful (coupled₁.comp coupled₂) := by
  intro input
  let firstDiag : Kernel space space :=
    (coupled₁.precomp (diagMap space) (diagMap_measurable space)).map
      Prod.fst (Space.first_measurable space space)
  let secondDiag : Kernel space space :=
    (coupled₂.precomp (diagMap space) (diagMap_measurable space)).map
      Prod.fst (Space.first_measurable space space)
  have step1 : coupled₁ (input, input) =
      (firstDiag input).map (diagMap space) (diagMap_measurable space) :=
    first input
  have precompEq : coupled₂.precomp (diagMap space) (diagMap_measurable space) =
      secondDiag.map (diagMap space) (diagMap_measurable space) := by
    apply Kernel.ext
    intro y
    rw [Kernel.precomp_apply, Kernel.map_apply]
    exact second y
  have compDiag : (coupled₁.comp coupled₂) (input, input) =
      ((firstDiag input).bind secondDiag).map (diagMap space) (diagMap_measurable space) := by
    rw [Kernel.comp_apply, step1,
      Measure.bind_map _ (diagMap space) (diagMap_measurable space) coupled₂,
      precompEq,
      ← Measure.map_bind (firstDiag input) secondDiag (diagMap space) (diagMap_measurable space)]
  rw [compDiag, Measure.map_comp]
  exact congrArg (fun m => m.map (diagMap space) (diagMap_measurable space))
    (Measure.map_id _).symm

/-- Convex mixtures preserve faithfulness. -/
@[trust_claim] public theorem mixture_isFaithful (weight : NNReal)
    {coupled₁ coupled₂ : Kernel (Space.product space space) (Space.product space space)}
    (first : IsFaithful coupled₁) (second : IsFaithful coupled₂) :
    IsFaithful (Kernel.mixture weight coupled₁ coupled₂) := by
  intro input
  apply Measure.ext
  intro event eventMeasurable
  have diagPre := diagMap_measurable space eventMeasurable
  have fstPre := Space.first_measurable space space diagPre
  rw [Measure.map_apply _ _ (diagMap_measurable space) eventMeasurable,
    Measure.map_apply _ _ (Space.first_measurable space space) diagPre,
    Kernel.mixture, Kernel.add_apply,
    Measure.add_apply_measurable _ _ eventMeasurable,
    Measure.add_apply_measurable _ _ fstPre,
    Kernel.smul_apply, Kernel.smul_apply,
    Measure.smul_apply_measurable _ _ eventMeasurable,
    Measure.smul_apply_measurable _ _ eventMeasurable,
    Measure.smul_apply_measurable _ _ fstPre,
    Measure.smul_apply_measurable _ _ fstPre]
  have h₁ := congrArg (fun m => m event) (first input)
  have h₂ := congrArg (fun m => m event) (second input)
  rw [Measure.map_apply _ _ (diagMap_measurable space) eventMeasurable,
    Measure.map_apply _ _ (Space.first_measurable space space) diagPre] at h₁ h₂
  rw [h₁, h₂]

/-- Every finite iterate of a faithful coupling is faithful. -/
@[trust_claim] public theorem iterate_isFaithful
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (faithful : IsFaithful coupled) (count : Nat) :
    IsFaithful (iterate coupled count) := by
  induction count with
  | zero => exact stay_isFaithful space
  | succ count ih =>
      rw [iterate_succ]
      exact comp_isFaithful faithful ih

/-- Starting on the diagonal, a faithful coupling assigns zero mass to the
off-diagonal disagreement set (when measurable). -/
@[trust_claim] public theorem IsFaithful.offDiagonal_eq_zero
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (faithful : IsFaithful coupled)
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (input : α) :
    coupled (input, input) offDiagonal = ENNReal.zero := by
  rw [faithful input, Measure.map_apply _ _ (diagMap_measurable space) offMeas]
  have emptyPre : Set.preimage (diagMap space) (offDiagonal (α := α)) = Set.empty := by
    apply Set.ext
    intro y
    exact ⟨fun h => h rfl, False.elim⟩
  rw [emptyPre]
  exact Measure.empty_apply _

/-- One step of a faithful Markov coupling cannot increase the off-diagonal mass. -/
@[trust_claim] public theorem IsFaithful.bind_offDiagonal_le
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (faithful : IsFaithful coupled)
    (markov : ∀ pair, Measure.IsProbability (coupled pair))
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (joint : Measure (Space.product space space)) :
    ENNReal.le ((joint.bind coupled) offDiagonal) (joint offDiagonal) := by
  rw [Measure.bind_apply joint coupled offMeas, apply_eq_lintegral_indicator joint offMeas]
  apply lintegral_mono
  intro pair
  by_cases hEq : pair.1 = pair.2
  · cases pair with
    | mk x y =>
        dsimp only at hEq
        subst hEq
        rw [faithful.offDiagonal_eq_zero offMeas x]
        exact ENNReal.zero_le _
  · have hNe : offDiagonal pair := hEq
    rw [ennrealIndicator_of_mem hNe]
    have leUniv := (coupled pair).mono (left := offDiagonal) (right := Set.univ) (fun _ _ => trivial)
    rw [(markov pair).univ_eq_one] at leUniv
    exact leUniv

/-- Under a faithful Markov coupling, the disagreement probability along the
iterated trajectory is non-increasing in time. -/
@[trust_claim] public theorem IsFaithful.iterate_offDiagonal_antitone
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (faithful : IsFaithful coupled)
    (markov : ∀ pair, Measure.IsProbability (coupled pair))
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (joint : Measure (Space.product space space))
    {first second : Nat} (leCount : first ≤ second) :
    ENNReal.le
      ((joint.bind (iterate coupled second)) offDiagonal)
      ((joint.bind (iterate coupled first)) offDiagonal) := by
  have hDiff : second = first + (second - first) := (Nat.add_sub_of_le leCount).symm
  rw [hDiff]
  induction (second - first) with
  | zero =>
      rw [Nat.add_zero]
      exact ENNReal.le_refl _
  | succ k ih =>
      rw [← Nat.add_assoc, iterate_succ_right, ← Measure.bind_assoc]
      exact ENNReal.le_trans
        (faithful.bind_offDiagonal_le markov offMeas (joint.bind (iterate coupled (first + k))))
        ih

section CommonRandomNumbers

/-- Single-chain transition kernel induced by an auxiliary noise kernel
`auxKernel : space ⇝ auxSpace` and a deterministic measurable update
`update : α → β → α`. -/
@[expose] public noncomputable def noiseStepKernel {β : Type v} {auxSpace : Space β}
    (auxKernel : Kernel space auxSpace)
    (auxSFin : Kernel.IsSFinite auxKernel)
    (update : α → β → α)
    (updateMeas : MeasurableMap (Space.product space auxSpace) space (fun p => update p.1 p.2)) :
    Kernel space space where
  toFun := fun input =>
    (auxKernel input).map (fun noise => update input noise)
      (MeasurableMap.comp updateMeas (Kernel.pair_left_measurable input))
  measurable := by
    intro event eventMeasurable
    have jointMeas := updateMeas eventMeasurable
    have eqFun : (fun input : α =>
        ((auxKernel input).map (fun noise => update input noise)
          (MeasurableMap.comp updateMeas (Kernel.pair_left_measurable input))) event) =
        (fun input : α =>
          auxKernel input (Set.preimage (fun noise => (input, noise))
            (Set.preimage (fun p => update p.1 p.2) event))) := by
      funext input
      rw [Measure.map_apply _ _ _ eventMeasurable]
      rfl
    rw [eqFun]
    exact Kernel.section_apply_measurable auxKernel auxSFin jointMeas

/-- Common-random-number coupled transition kernel: draws `(w₁, w₂) ~ auxCoupled (x, y)`
and moves to `(update x w₁, update y w₂)`. -/
@[expose] public noncomputable def coupledNoiseKernel {β : Type v} {auxSpace : Space β}
    (auxCoupled : Kernel (Space.product space space) (Space.product auxSpace auxSpace))
    (auxSFin : Kernel.IsSFinite auxCoupled)
    (update : α → β → α)
    (updateMeas : MeasurableMap (Space.product space auxSpace) space (fun p => update p.1 p.2)) :
    Kernel (Space.product space space) (Space.product space space) :=
  let stepMap : (α × α) × (β × β) → α × α :=
    fun draw => (update draw.1.1 draw.2.1, update draw.1.2 draw.2.2)
  let stepMeas : MeasurableMap
      (Space.product (Space.product space space) (Space.product auxSpace auxSpace))
      (Space.product space space) stepMap :=
    Space.pair_measurable
      (MeasurableMap.comp updateMeas
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable space space) (Space.first_measurable _ _))
          (MeasurableMap.comp (Space.first_measurable auxSpace auxSpace) (Space.second_measurable _ _))))
      (MeasurableMap.comp updateMeas
        (Space.pair_measurable
          (MeasurableMap.comp (Space.second_measurable space space) (Space.first_measurable _ _))
          (MeasurableMap.comp (Space.second_measurable auxSpace auxSpace) (Space.second_measurable _ _))))
  { toFun := fun pair =>
      (auxCoupled pair).map (fun noise => (update pair.1 noise.1, update pair.2 noise.2))
        (MeasurableMap.comp stepMeas (Kernel.pair_left_measurable pair))
    measurable := by
      intro event eventMeasurable
      have jointMeas := stepMeas eventMeasurable
      have eqFun : (fun pair : α × α =>
          ((auxCoupled pair).map (fun noise => (update pair.1 noise.1, update pair.2 noise.2))
            (MeasurableMap.comp stepMeas (Kernel.pair_left_measurable pair))) event) =
          (fun pair : α × α =>
            auxCoupled pair (Set.preimage (fun noise => (pair, noise))
              (Set.preimage stepMap event))) := by
        funext pair
        rw [Measure.map_apply _ _ _ eventMeasurable]
        rfl
      rw [eqFun]
      exact Kernel.section_apply_measurable auxCoupled auxSFin jointMeas }

/-- A coupled auxiliary noise kernel yields a coupling of the corresponding
deterministic-update transition kernels. -/
@[trust_claim] public theorem coupledNoiseKernel_isCoupling {β : Type v} {auxSpace : Space β}
    {aux₁ aux₂ : Kernel space auxSpace}
    (aux₁SFin : Kernel.IsSFinite aux₁) (aux₂SFin : Kernel.IsSFinite aux₂)
    {auxCoupled : Kernel (Space.product space space) (Space.product auxSpace auxSpace)}
    (auxSFin : Kernel.IsSFinite auxCoupled)
    (auxFirst : ∀ pair, (auxCoupled pair).map Prod.fst (Space.first_measurable auxSpace auxSpace) = aux₁ pair.1)
    (auxSecond : ∀ pair, (auxCoupled pair).map Prod.snd (Space.second_measurable auxSpace auxSpace) = aux₂ pair.2)
    (update : α → β → α)
    (updateMeas : MeasurableMap (Space.product space auxSpace) space (fun p => update p.1 p.2)) :
    IsCoupling
      (noiseStepKernel aux₁ aux₁SFin update updateMeas)
      (noiseStepKernel aux₂ aux₂SFin update updateMeas)
      (coupledNoiseKernel auxCoupled auxSFin update updateMeas) where
  first := fun pair => by
    apply Measure.ext
    intro event eventMeasurable
    have uMeas : MeasurableMap auxSpace space (fun w => update pair.1 w) :=
      MeasurableMap.comp updateMeas (Kernel.pair_left_measurable pair.1)
    have stepPairMeas : MeasurableMap (Space.product auxSpace auxSpace) (Space.product space space)
        (fun noise => (update pair.1 noise.1, update pair.2 noise.2)) :=
      Space.pair_measurable
        (MeasurableMap.comp updateMeas
          (Space.pair_measurable (MeasurableMap.constant _ _ pair.1) (Space.first_measurable auxSpace auxSpace)))
        (MeasurableMap.comp updateMeas
          (Space.pair_measurable (MeasurableMap.constant _ _ pair.2) (Space.second_measurable auxSpace auxSpace)))
    have h1 := congrArg (fun m => m (Set.preimage (fun w => update pair.1 w) event)) (auxFirst pair)
    rw [Measure.map_apply _ _ (Space.first_measurable auxSpace auxSpace) (uMeas eventMeasurable)] at h1
    change ((auxCoupled pair).map (fun noise => (update pair.1 noise.1, update pair.2 noise.2)) stepPairMeas).map
      Prod.fst (Space.first_measurable space space) event =
      (aux₁ pair.1).map (fun w => update pair.1 w) uMeas event
    rw [Measure.map_apply _ _ (Space.first_measurable space space) eventMeasurable,
      Measure.map_apply _ _ stepPairMeas (Space.first_measurable space space eventMeasurable),
      Measure.map_apply _ _ uMeas eventMeasurable]
    exact h1
  second := fun pair => by
    apply Measure.ext
    intro event eventMeasurable
    have uMeas : MeasurableMap auxSpace space (fun w => update pair.2 w) :=
      MeasurableMap.comp updateMeas (Kernel.pair_left_measurable pair.2)
    have stepPairMeas : MeasurableMap (Space.product auxSpace auxSpace) (Space.product space space)
        (fun noise => (update pair.1 noise.1, update pair.2 noise.2)) :=
      Space.pair_measurable
        (MeasurableMap.comp updateMeas
          (Space.pair_measurable (MeasurableMap.constant _ _ pair.1) (Space.first_measurable auxSpace auxSpace)))
        (MeasurableMap.comp updateMeas
          (Space.pair_measurable (MeasurableMap.constant _ _ pair.2) (Space.second_measurable auxSpace auxSpace)))
    have h2 := congrArg (fun m => m (Set.preimage (fun w => update pair.2 w) event)) (auxSecond pair)
    rw [Measure.map_apply _ _ (Space.second_measurable auxSpace auxSpace) (uMeas eventMeasurable)] at h2
    change ((auxCoupled pair).map (fun noise => (update pair.1 noise.1, update pair.2 noise.2)) stepPairMeas).map
      Prod.snd (Space.second_measurable space space) event =
      (aux₂ pair.2).map (fun w => update pair.2 w) uMeas event
    rw [Measure.map_apply _ _ (Space.second_measurable space space) eventMeasurable,
      Measure.map_apply _ _ stepPairMeas (Space.second_measurable space space eventMeasurable),
      Measure.map_apply _ _ uMeas eventMeasurable]
    exact h2

/-- If the coupled auxiliary noise kernel draws identical noise on the diagonal,
the resulting coupled transition kernel is faithful. -/
@[trust_claim] public theorem coupledNoiseKernel_isFaithful {β : Type v} {auxSpace : Space β}
    {auxCoupled : Kernel (Space.product space space) (Space.product auxSpace auxSpace)}
    (auxSFin : Kernel.IsSFinite auxCoupled)
    (auxDiag : ∀ input : α, auxCoupled (input, input) =
      ((auxCoupled (input, input)).map Prod.fst (Space.first_measurable auxSpace auxSpace)).map
        (diagMap auxSpace) (diagMap_measurable auxSpace))
    (update : α → β → α)
    (updateMeas : MeasurableMap (Space.product space auxSpace) space (fun p => update p.1 p.2)) :
    IsFaithful (coupledNoiseKernel auxCoupled auxSFin update updateMeas) := by
  intro input
  apply Measure.ext
  intro event eventMeasurable
  change ((auxCoupled (input, input)).map (fun noise => (update input noise.1, update input noise.2)) _) event =
    ((((auxCoupled (input, input)).map (fun noise => (update input noise.1, update input noise.2)) _).map
      Prod.fst (Space.first_measurable space space)).map (diagMap space) (diagMap_measurable space)) event
  have stepDiagMeas : MeasurableMap (Space.product auxSpace auxSpace) (Space.product space space)
      (fun noise => (update input noise.1, update input noise.2)) :=
    Space.pair_measurable
      (MeasurableMap.comp updateMeas
        (Space.pair_measurable (MeasurableMap.constant _ _ input) (Space.first_measurable auxSpace auxSpace)))
      (MeasurableMap.comp updateMeas
        (Space.pair_measurable (MeasurableMap.constant _ _ input) (Space.second_measurable auxSpace auxSpace)))
  have diagPre := diagMap_measurable space eventMeasurable
  have fstPre := Space.first_measurable space space diagPre
  rw [Measure.map_apply _ _ stepDiagMeas eventMeasurable,
    Measure.map_apply _ _ (diagMap_measurable space) eventMeasurable,
    Measure.map_apply _ _ (Space.first_measurable space space) diagPre,
    Measure.map_apply _ _ stepDiagMeas fstPre]
  have hDiag := congrArg (fun m => m (Set.preimage (fun noise => (update input noise.1, update input noise.2)) event))
    (auxDiag input)
  rw [Measure.map_apply _ _ (diagMap_measurable auxSpace) (stepDiagMeas eventMeasurable),
    Measure.map_apply _ _ (Space.first_measurable auxSpace auxSpace)
      (diagMap_measurable auxSpace (stepDiagMeas eventMeasurable))] at hDiag
  exact hDiag

/-- Folding a list of Markov couplings couples the folded marginal kernels. -/
@[trust_claim] public theorem foldList_isCoupling {ι : Type v}
    (left right : ι → Kernel space space)
    (coupled : ι → Kernel (Space.product space space) (Space.product space space))
    (step : ∀ idx, IsCoupling (left idx) (right idx) (coupled idx))
    (items : List ι) :
    IsCoupling (foldList left items) (foldList right items) (foldList coupled items) := by
  induction items with
  | nil => exact stay_isCoupling space
  | cons head tail ih =>
      rw [foldList_cons, foldList_cons, foldList_cons]
      exact comp_isCoupling (step head) ih

/-- Folding a list of faithful couplings preserves faithfulness. -/
@[trust_claim] public theorem foldList_isFaithful {ι : Type v}
    (coupled : ι → Kernel (Space.product space space) (Space.product space space))
    (step : ∀ idx, IsFaithful (coupled idx))
    (items : List ι) :
    IsFaithful (foldList coupled items) := by
  induction items with
  | nil => exact stay_isFaithful space
  | cons head tail ih =>
      rw [foldList_cons]
      exact comp_isFaithful (step head) ih

/-- Single-chain first-coordinate update kernel on `spaceA × spaceB`: redraws
the first coordinate from `coordKernel (a, b)` and keeps `b` unchanged. -/
@[expose] public noncomputable def firstCoordStepKernel {β : Type v} {spaceB : Space β}
    (coordKernel : Kernel (Space.product space spaceB) space)
    (coordSFin : Kernel.IsSFinite coordKernel) :
    Kernel (Space.product space spaceB) (Space.product space spaceB) :=
  noiseStepKernel coordKernel coordSFin (fun state nextA => (nextA, state.2))
    (Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp (Space.second_measurable space spaceB) (Space.first_measurable _ _)))

/-- Coupled first-coordinate update kernel on `(spaceA × spaceB)²`: draws
`(a₁', a₂') ~ coupledCoord ((a₁, b₁), (a₂, b₂))` and moves to
`((a₁', b₁), (a₂', b₂))`. -/
@[expose] public noncomputable def coupledFirstCoordKernel {β : Type v} {spaceB : Space β}
    (coupledCoord : Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product space space))
    (coupledSFin : Kernel.IsSFinite coupledCoord) :
    Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product (Space.product space spaceB) (Space.product space spaceB)) :=
  coupledNoiseKernel coupledCoord coupledSFin (fun state nextA => (nextA, state.2))
    (Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp (Space.second_measurable space spaceB) (Space.first_measurable _ _)))

/-- A coupled first-coordinate update lifts to a Markov coupling on the product
state space. -/
@[trust_claim] public theorem coupledFirstCoordKernel_isCoupling {β : Type v} {spaceB : Space β}
    {coord₁ coord₂ : Kernel (Space.product space spaceB) space}
    (coord₁SFin : Kernel.IsSFinite coord₁) (coord₂SFin : Kernel.IsSFinite coord₂)
    {coupledCoord : Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product space space)}
    (coupledSFin : Kernel.IsSFinite coupledCoord)
    (firstMarg : ∀ pair,
      (coupledCoord pair).map Prod.fst (Space.first_measurable space space) = coord₁ pair.1)
    (secondMarg : ∀ pair,
      (coupledCoord pair).map Prod.snd (Space.second_measurable space space) = coord₂ pair.2) :
    IsCoupling
      (firstCoordStepKernel coord₁ coord₁SFin)
      (firstCoordStepKernel coord₂ coord₂SFin)
      (coupledFirstCoordKernel coupledCoord coupledSFin) :=
  coupledNoiseKernel_isCoupling coord₁SFin coord₂SFin coupledSFin firstMarg secondMarg
    (fun state nextA => (nextA, state.2))
    (Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp (Space.second_measurable space spaceB) (Space.first_measurable _ _)))

/-- A diagonal-preserving first-coordinate update lifts to a faithful coupling
on the product state space. -/
@[trust_claim] public theorem coupledFirstCoordKernel_isFaithful {β : Type v} {spaceB : Space β}
    {coupledCoord : Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product space space)}
    (coupledSFin : Kernel.IsSFinite coupledCoord)
    (diagPres : ∀ state,
      coupledCoord (state, state) =
        ((coupledCoord (state, state)).map Prod.fst (Space.first_measurable space space)).map
          (diagMap space) (diagMap_measurable space)) :
    IsFaithful (coupledFirstCoordKernel coupledCoord coupledSFin) :=
  coupledNoiseKernel_isFaithful coupledSFin diagPres
    (fun state nextA => (nextA, state.2))
    (Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp (Space.second_measurable space spaceB) (Space.first_measurable _ _)))

/-- Single-chain second-coordinate update kernel on `spaceA × spaceB`: keeps `a`
unchanged and redraws the second coordinate from `coordKernel (a, b)`. -/
@[expose] public noncomputable def secondCoordStepKernel {β : Type v} {spaceB : Space β}
    (coordKernel : Kernel (Space.product space spaceB) spaceB)
    (coordSFin : Kernel.IsSFinite coordKernel) :
    Kernel (Space.product space spaceB) (Space.product space spaceB) :=
  noiseStepKernel coordKernel coordSFin (fun state nextB => (state.1, nextB))
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable space spaceB) (Space.first_measurable _ _))
      (Space.second_measurable _ _))

/-- Coupled second-coordinate update kernel on `(spaceA × spaceB)²`: draws
`(b₁', b₂') ~ coupledCoord ((a₁, b₁), (a₂, b₂))` and moves to
`((a₁, b₁'), (a₂, b₂'))`. -/
@[expose] public noncomputable def coupledSecondCoordKernel {β : Type v} {spaceB : Space β}
    (coupledCoord : Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product spaceB spaceB))
    (coupledSFin : Kernel.IsSFinite coupledCoord) :
    Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product (Space.product space spaceB) (Space.product space spaceB)) :=
  coupledNoiseKernel coupledCoord coupledSFin (fun state nextB => (state.1, nextB))
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable space spaceB) (Space.first_measurable _ _))
      (Space.second_measurable _ _))

/-- A coupled second-coordinate update lifts to a Markov coupling on the product
state space. -/
@[trust_claim] public theorem coupledSecondCoordKernel_isCoupling {β : Type v} {spaceB : Space β}
    {coord₁ coord₂ : Kernel (Space.product space spaceB) spaceB}
    (coord₁SFin : Kernel.IsSFinite coord₁) (coord₂SFin : Kernel.IsSFinite coord₂)
    {coupledCoord : Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product spaceB spaceB)}
    (coupledSFin : Kernel.IsSFinite coupledCoord)
    (firstMarg : ∀ pair,
      (coupledCoord pair).map Prod.fst (Space.first_measurable spaceB spaceB) = coord₁ pair.1)
    (secondMarg : ∀ pair,
      (coupledCoord pair).map Prod.snd (Space.second_measurable spaceB spaceB) = coord₂ pair.2) :
    IsCoupling
      (secondCoordStepKernel coord₁ coord₁SFin)
      (secondCoordStepKernel coord₂ coord₂SFin)
      (coupledSecondCoordKernel coupledCoord coupledSFin) :=
  coupledNoiseKernel_isCoupling coord₁SFin coord₂SFin coupledSFin firstMarg secondMarg
    (fun state nextB => (state.1, nextB))
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable space spaceB) (Space.first_measurable _ _))
      (Space.second_measurable _ _))

/-- A diagonal-preserving second-coordinate update lifts to a faithful coupling
on the product state space. -/
@[trust_claim] public theorem coupledSecondCoordKernel_isFaithful {β : Type v} {spaceB : Space β}
    {coupledCoord : Kernel
      (Space.product (Space.product space spaceB) (Space.product space spaceB))
      (Space.product spaceB spaceB)}
    (coupledSFin : Kernel.IsSFinite coupledCoord)
    (diagPres : ∀ state,
      coupledCoord (state, state) =
        ((coupledCoord (state, state)).map Prod.fst (Space.first_measurable spaceB spaceB)).map
          (diagMap spaceB) (diagMap_measurable spaceB)) :
    IsFaithful (coupledSecondCoordKernel coupledCoord coupledSFin) :=
  coupledNoiseKernel_isFaithful coupledSFin diagPres
    (fun state nextB => (state.1, nextB))
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable space spaceB) (Space.first_measurable _ _))
      (Space.second_measurable _ _))

end CommonRandomNumbers

/-- Independent `L`-lag initialization: draws `X_L ~ iterateLaw P μ₀ L` and
`Y_0 ~ μ₀` independently. -/
@[expose] public noncomputable def lLagInitIndep (step : Kernel space space)
    (markov : ∀ input, Measure.IsProbability (step input))
    (start : Giry.Law space) (lag : Nat) : Measure (Space.product space space) :=
  Measure.prod (iterateLaw step markov start lag).val start.val
    (Measure.SFinite.ofFinite start.property.to_finite)

@[trust_claim] public theorem lLagInitIndep_isMeasureCoupling (step : Kernel space space)
    (markov : ∀ input, Measure.IsProbability (step input))
    (start : Giry.Law space) (lag : Nat) :
    IsMeasureCoupling (iterateLaw step markov start lag).val start.val
      (lLagInitIndep step markov start lag) :=
  IsMeasureCoupling.prod (iterateLaw step markov start lag).property start.property

/-- Shared-chain `L`-lag initialization: draws `Y_0 ~ μ₀` and advances
`X_L ~ iterate step lag Y_0`, returning `(X_L, Y_0)`. -/
@[expose] public noncomputable def lLagInitShared (step : Kernel space space)
    (markov : ∀ input, Measure.IsProbability (step input))
    (start : Giry.Law space) (lag : Nat) : Measure (Space.product space space) :=
  Measure.reverseSemiproduct start.val (iterate step lag)
    (Kernel.IsSFinite.ofMarkov (iterate_isProbability step markov lag))

@[trust_claim] public theorem lLagInitShared_isMeasureCoupling (step : Kernel space space)
    (markov : ∀ input, Measure.IsProbability (step input))
    (start : Giry.Law space) (lag : Nat) :
    IsMeasureCoupling (iterateLaw step markov start lag).val start.val
      (lLagInitShared step markov start lag) :=
  IsMeasureCoupling.reverseSemiproduct start.val (iterate step lag)
    (iterate_isProbability step markov lag)

/-- Single-step `L`-lag total-variation bound: at any coupling time `n`, the TV
distance between `μ₀ P^{n + L}` and `μ₀ P^n` is at most the off-diagonal mass
of the `n`-step coupled pair. -/
@[trust_claim] public theorem lLag_step_totalVariation_le
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (start : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (stepCount : Nat) :
    ENNReal.le
      (Giry.Law.totalVariation
        (iterateLaw step markov start stepCount)
        (iterateLaw step markov start (stepCount + lag)))
      ((init.bind (iterate coupled stepCount)) offDiagonal) := by
  have pairCoup := coupling.isMeasureCoupling_iterate initCoupling stepCount
  have leftEq : (iterateLaw step markov start lag).val.bind (iterate step stepCount) =
      (iterateLaw step markov start (stepCount + lag)).val := by
    have h := congrArg Subtype.val (iterateLaw_add step markov start lag stepCount)
    rw [Nat.add_comm lag stepCount] at h
    exact h.symm
  have rightEq : start.val.bind (iterate step stepCount) =
      (iterateLaw step markov start stepCount).val := rfl
  rw [leftEq, rightEq] at pairCoup
  rw [Giry.Law.totalVariation_symm]
  exact totalVariation_le_disagree
    (iterateLaw step markov start (stepCount + lag))
    (iterateLaw step markov start stepCount)
    pairCoup

/-- Finite-horizon Biswas–Jacob–Vanetti `L`-lag total-variation bound: for any
burn-in `t`, lag `L`, and finite window count `M`, the TV distance from `μ₀ P^t`
to `π` is bounded above by the `M`-window sum of coupled disagreement
probabilities plus the residual TV distance at time `t + M * L`. -/
@[trust_claim] public theorem lLag_totalVariation_finite_le
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (start target : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (burn windows : Nat) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step markov start burn) target)
      (ENNReal.add
        (ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)
          windows)
        (Giry.Law.totalVariation (iterateLaw step markov start (burn + windows * lag)) target)) := by
  induction windows with
  | zero =>
      rw [ENNReal.partialSum, ENNReal.zero_add, Nat.zero_mul, Nat.add_zero]
      exact ENNReal.le_refl _
  | succ k ih =>
      have tri := Giry.Law.totalVariation_triangle
        (iterateLaw step markov start (burn + k * lag))
        (iterateLaw step markov start (burn + (k + 1) * lag))
        target
      have stepBound : ENNReal.le
          (Giry.Law.totalVariation
            (iterateLaw step markov start (burn + k * lag))
            (iterateLaw step markov start (burn + (k + 1) * lag)))
          ((init.bind (iterate coupled (burn + k * lag))) offDiagonal) := by
        have hIdx : burn + (k + 1) * lag = (burn + k * lag) + lag := by
          rw [Nat.succ_mul, Nat.add_assoc]
        rw [hIdx]
        exact lLag_step_totalVariation_le markov coupling start lag initCoupling (burn + k * lag)
      have tailStep := ENNReal.le_trans tri (ENNReal.add_le_add_right stepBound _)
      have combined := ENNReal.le_trans ih (ENNReal.add_le_add_left tailStep _)
      rw [← ENNReal.add_assoc] at combined
      exact combined

private theorem coupling_toReal_add_finite {left right : ENNReal}
    (leftFinite : ENNReal.Finite left) (rightFinite : ENNReal.Finite right) :
    ENNReal.toReal (ENNReal.add left right) =
      Probability.Real.Construction.Dedekind.add
        (ENNReal.toReal left) (ENNReal.toReal right) := by
  rcases ENNReal.exists_finite_of_finite leftFinite with ⟨leftValue, rfl⟩
  rcases ENNReal.exists_finite_of_finite rightFinite with ⟨rightValue, rfl⟩
  exact NNReal.toReal_add leftValue rightValue

/-- Biswas, Jacob & Vanetti (2019) `L`-lag total-variation upper bound: when the
iterated law converges to `π` in total variation along `t + M * L`, the TV
distance from `μ₀ P^t` to `π` is bounded above by the series of coupled
disagreement probabilities `∑_{k ≥ 0} P(X_{t + (k + 1) L} ≠ Y_{t + k L})`. -/
@[trust_claim] public theorem lLag_totalVariation_tsum_le
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (start target : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (burn : Nat)
    (converges : Probability.Analysis.Real.ConvergesTo
      (fun windows => ENNReal.toReal
        (Giry.Law.totalVariation (iterateLaw step markov start (burn + windows * lag)) target))
      Probability.Real.Construction.Dedekind.zero) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step markov start burn) target)
      (ENNReal.tsum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)) := by
  cases hSeries : ENNReal.tsum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal) with
  | top => exact ENNReal.le_top _
  | finite val =>
      have seriesFinite : ENNReal.Finite (ENNReal.finite val) := True.intro
      have distFinite : ENNReal.Finite
          (Giry.Law.totalVariation (iterateLaw step markov start burn) target) :=
        ENNReal.finite_of_le (Giry.Law.totalVariation_le_one _ _) True.intro
      have realLe : Probability.Real.Construction.Dedekind.le
          (ENNReal.toReal (Giry.Law.totalVariation (iterateLaw step markov start burn) target))
          (ENNReal.toReal (ENNReal.finite val)) := by
        apply Probability.Analysis.Real.le_of_forall_lt_add
        intro eps epsPos
        rcases converges eps epsPos with ⟨M, hM⟩
        have tailClose := hM M (Nat.le_refl M)
        rw [Probability.Real.Construction.Dedekind.sub_zero,
          Probability.Analysis.Real.abs_of_nonnegative (ENNReal.toReal_nonnegative _)] at tailClose
        have finBound := lLag_totalVariation_finite_le markov coupling start target lag
          initCoupling burn M
        have partLe : ENNReal.le
            (ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal) M)
            (ENNReal.finite val) := by
          rw [← hSeries]
          exact ENNReal.le_iSup
            (ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)) M
        have boundENN := ENNReal.le_trans finBound (ENNReal.add_le_add_right partLe _)
        have tailFinite : ENNReal.Finite
            (Giry.Law.totalVariation (iterateLaw step markov start (burn + M * lag)) target) :=
          ENNReal.finite_of_le (Giry.Law.totalVariation_le_one _ _) True.intro
        have realBound := (ENNReal.toReal_le_toReal_iff distFinite
          (ENNReal.add_finite seriesFinite tailFinite)).mpr boundENN
        rw [coupling_toReal_add_finite seriesFinite tailFinite] at realBound
        exact Probability.Real.Construction.Dedekind.lt_of_le_of_lt realBound
          (Probability.Real.Construction.Dedekind.add_lt_add_left _ tailClose)
      exact (ENNReal.toReal_le_toReal_iff distFinite seriesFinite).mp realLe

/-- If a faithful coupling meets almost surely by window `M` (`P(X_{t+(M+1)L} ≠ Y_{t+ML}) = 0`)
and the chain converges to `π` along `t + k * L`, the `L`-lag TV upper bound
truncates with zero residual at finite horizon `M`. -/
@[trust_claim] public theorem lLag_totalVariation_finite_exact_of_meeting
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (faithful : IsFaithful coupled)
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (start target : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (burn windows : Nat)
    (metByWindows : (init.bind (iterate coupled (burn + windows * lag))) offDiagonal = ENNReal.zero)
    (converges : Probability.Analysis.Real.ConvergesTo
      (fun m => ENNReal.toReal
        (Giry.Law.totalVariation (iterateLaw step markov start (burn + m * lag)) target))
      Probability.Real.Construction.Dedekind.zero) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step markov start burn) target)
      (ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)
        windows) := by
  have tsumBound := lLag_totalVariation_tsum_le markov coupling start target lag initCoupling burn converges
  have tsumEq : ENNReal.tsum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal) =
      ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)
        windows := by
    let term : Nat → ENNReal := fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal
    have vanish : ∀ k, windows ≤ k → term k = ENNReal.zero := by
      intro k hk
      have timeLe : burn + windows * lag ≤ burn + k * lag :=
        Nat.add_le_add_left (Nat.mul_le_mul_right lag hk) burn
      have anti := faithful.iterate_offDiagonal_antitone (coupling.markov markov) offMeas init timeLe
      rw [metByWindows] at anti
      exact ENNReal.eq_zero_of_le_zero anti
    apply ENNReal.le_antisymm
    · apply ENNReal.iSup_le
      intro m
      by_cases hle : m ≤ windows
      · exact ENNReal.partialSum_monotone term hle
      · have hgt : windows ≤ m := by omega
        have hDiff : m = windows + (m - windows) := (Nat.add_sub_of_le hgt).symm
        rw [hDiff]
        induction (m - windows) with
        | zero =>
            rw [Nat.add_zero]
            exact ENNReal.le_refl _
        | succ d ih =>
            have hZero : (init.bind (iterate coupled (burn + (windows + d) * lag))) offDiagonal =
                ENNReal.zero := vanish (windows + d) (Nat.le_add_right windows d)
            rw [← Nat.add_assoc, ENNReal.partialSum, hZero, ENNReal.add_zero]
            exact ih
    · exact ENNReal.le_iSup (ENNReal.partialSum term) windows
  rwa [tsumEq] at tsumBound

/-- Explicit finite-horizon `L`-lag bound combining `M`-window coupled
disagreements with a global block minorization residual bound. -/
@[trust_claim] public theorem lLag_totalVariation_finite_le_of_minorization
    {step : Kernel space space} {steps : Nat} {minorWeight : NNReal} {minorRef : Giry.Law space}
    (minor : Minorization step steps minorWeight minorRef)
    (target : Giry.Law space)
    (invariant : target.val.bind step = target.val)
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (start : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step minor.markov start lag).val start.val init)
    (burn windows : Nat) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step minor.markov start burn) target)
      (ENNReal.add
        (ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)
          windows)
        (ENNReal.mul
          (ENNReal.pow (ENNReal.sub ENNReal.one (ENNReal.finite minorWeight))
            ((burn + windows * lag) / steps))
          (Giry.Law.totalVariation start target))) :=
  ENNReal.le_trans
    (lLag_totalVariation_finite_le minor.markov coupling start target lag initCoupling burn windows)
    (ENNReal.add_le_add_left
      (minorization_contraction minor target start invariant (burn + windows * lag)) _)

/-- Count of lag checkpoints `k ∈ {0, ..., windows - 1}` occurring strictly
before coupling meeting time `meeting` (`burn + k * lag < meeting`). -/
@[expose] public def bjvWindowCount (burn lag windows meeting : Nat) : Nat :=
  match windows with
  | 0 => 0
  | k + 1 => bjvWindowCount burn lag k meeting + if burn + k * lag < meeting then 1 else 0

/-- Exact stopping-time ceiling identity (Biswas–Jacob–Vanetti Eq. 5): the
number of lag checkpoints before meeting time `meeting` equals
`min windows ⌈max(0, meeting - burn) / lag⌉`. -/
@[trust_claim] public theorem bjvWindowCount_eq_min_ceil (burn lag windows meeting : Nat)
    (lagPos : 0 < lag) :
    bjvWindowCount burn lag windows meeting =
      min windows (if meeting ≤ burn then 0 else (meeting - burn + lag - 1) / lag) := by
  let q := if meeting ≤ burn then 0 else (meeting - burn + lag - 1) / lag
  have iffLt : ∀ k : Nat, burn + k * lag < meeting ↔ k < q := by
    intro k
    dsimp only [q]
    by_cases hle : meeting ≤ burn
    · simp only [hle, ↓reduceIte]
      omega
    · simp only [hle, ↓reduceIte]
      constructor
      · intro hlt
        have hmul : (k + 1) * lag ≤ meeting - burn + lag - 1 := by
          rw [Nat.succ_mul]
          omega
        have hdiv : k + 1 ≤ (meeting - burn + lag - 1) / lag :=
          (Nat.le_div_iff_mul_le lagPos).mpr hmul
        omega
      · intro hlt
        have hdiv : k + 1 ≤ (meeting - burn + lag - 1) / lag := by omega
        have hmul : (k + 1) * lag ≤ meeting - burn + lag - 1 :=
          (Nat.le_div_iff_mul_le lagPos).mp hdiv
        rw [Nat.succ_mul] at hmul
        omega
  induction windows with
  | zero =>
      simp [bjvWindowCount]
  | succ k ih =>
      rw [bjvWindowCount, ih]
      by_cases hk : burn + k * lag < meeting
      · have hkq : k < q := (iffLt k).mp hk
        simp only [hk, ↓reduceIte]
        change min k q + 1 = min (k + 1) q
        rw [Nat.min_eq_left (Nat.le_of_lt hkq), Nat.min_eq_left hkq]
      · have hkq : ¬ k < q := fun h => hk ((iffLt k).mpr h)
        have hqk : q ≤ k := Nat.le_of_not_lt hkq
        simp only [hk, ↓reduceIte, Nat.add_zero]
        change min k q = min (k + 1) q
        rw [Nat.min_eq_right hqk, Nat.min_eq_right (Nat.le_trans hqk (Nat.le_succ k))]

/-- Expectation of a finite `M`-window checkpoint disagreement sum under any
trajectory measure whose time-`t + k * L` marginal equals the `t + k * L`-step
coupled law. -/
@[trust_claim] public theorem lintegral_bjvWindowIndicators
    {Ω : Type v} {trajSpace : Space Ω}
    (trajMeasure : Measure trajSpace)
    (init : Measure (Space.product space space))
    (coupled : Kernel (Space.product space space) (Space.product space space))
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (burn lag windows : Nat)
    (evalAt : Nat → Ω → α × α)
    (evalMeas : ∀ k, k < windows → MeasurableMap trajSpace (Space.product space space) (evalAt k))
    (marginals : ∀ k (hk : k < windows),
      trajMeasure.map (evalAt k) (evalMeas k hk) = init.bind (iterate coupled (burn + k * lag))) :
    lintegral trajMeasure (fun ω =>
        ENNReal.partialSum (fun k =>
          ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt k ω)) windows) =
      ENNReal.partialSum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)
        windows := by
  induction windows with
  | zero =>
      exact lintegral_zero trajMeasure
  | succ m ih =>
      have indMeas : ∀ k, k < m + 1 → ENNRealMeasurable trajSpace
          (fun ω => ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt k ω)) := fun k hk =>
        ENNRealMeasurable.comp (before := evalAt k)
          (ENNRealMeasurable.indicator offMeas (ENNRealMeasurable.constant _ ENNReal.one))
          (evalMeas k hk)
      have sumMeas : ∀ n, n ≤ m + 1 → ENNRealMeasurable trajSpace
          (fun ω => ENNReal.partialSum (fun k =>
            ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt k ω)) n) := by
        intro n hn
        induction n with
        | zero => exact ENNRealMeasurable.constant trajSpace ENNReal.zero
        | succ r rih =>
            exact ENNRealMeasurable.add (rih (by omega)) (indMeas r (by omega))
      have stepEval : lintegral trajMeasure
          (fun ω => ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt m ω)) =
          (init.bind (iterate coupled (burn + m * lag))) offDiagonal := by
        rw [← lintegral_map trajMeasure (evalAt m) (evalMeas m (Nat.lt_succ_self m))
            (ENNRealMeasurable.indicator offMeas (ENNRealMeasurable.constant _ ENNReal.one)),
          marginals m (Nat.lt_succ_self m),
          ← apply_eq_lintegral_indicator _ offMeas]
      rw [ENNReal.partialSum]
      change lintegral trajMeasure (fun ω => ENNReal.add
          (ENNReal.partialSum (fun k => ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt k ω)) m)
          (ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt m ω))) = _
      rw [lintegral_add trajMeasure (sumMeas m (Nat.le_succ m)) (indMeas m (Nat.lt_succ_self m)),
        ih (fun k hk => evalMeas k (Nat.lt_succ_of_lt hk))
           (fun k hk => marginals k (Nat.lt_succ_of_lt hk)),
        stepEval]

/-- Trajectory-expectation form of the finite-horizon Biswas–Jacob–Vanetti `L`-lag
total-variation bound: bounds `TV(μ₀ P^t, π)` directly by the trajectory
expectation of the `M`-window checkpoint disagreement indicator sum plus the
residual TV at time `t + M * L`. -/
@[trust_claim] public theorem lLag_totalVariation_le_trajectory_expectation
    {Ω : Type v} {trajSpace : Space Ω}
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (start target : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (trajMeasure : Measure trajSpace)
    (burn windows : Nat)
    (evalAt : Nat → Ω → α × α)
    (evalMeas : ∀ k, k < windows → MeasurableMap trajSpace (Space.product space space) (evalAt k))
    (marginals : ∀ k (hk : k < windows),
      trajMeasure.map (evalAt k) (evalMeas k hk) = init.bind (iterate coupled (burn + k * lag))) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step markov start burn) target)
      (ENNReal.add
        (lintegral trajMeasure (fun ω =>
          ENNReal.partialSum (fun k =>
            ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt k ω)) windows))
        (Giry.Law.totalVariation (iterateLaw step markov start (burn + windows * lag)) target)) := by
  rw [lintegral_bjvWindowIndicators trajMeasure init coupled offMeas burn lag windows
    evalAt evalMeas marginals]
  exact lLag_totalVariation_finite_le markov coupling start target lag initCoupling burn windows

/-- Embed a natural number into `ENNReal` by repeated addition of `1`. -/
@[expose] public noncomputable def natToENNReal : Nat → ENNReal
  | 0 => ENNReal.zero
  | count + 1 => ENNReal.add (natToENNReal count) ENNReal.one

@[trust_claim] public theorem natToENNReal_mono {first second : Nat} (hle : first ≤ second) :
    ENNReal.le (natToENNReal first) (natToENNReal second) := by
  have hDiff : second = first + (second - first) := (Nat.add_sub_of_le hle).symm
  rw [hDiff]
  induction (second - first) with
  | zero =>
      rw [Nat.add_zero]
      exact ENNReal.le_refl _
  | succ k ih =>
      rw [← Nat.add_assoc, natToENNReal]
      exact ENNReal.le_trans ih (ENNReal.le_self_add _ _)

/-- Exact Biswas–Jacob–Vanetti (2019, Eq. 5) stopping-time upper bound
`max(0, ⌈(τ - lag - burn) / lag⌉)` in `X`-chain meeting time `τ` (where
`X_τ = Y_{τ - lag}`). -/
@[expose] public def bjvMeetingBound (burn lag tau : Nat) : Nat :=
  if tau ≤ burn + lag then 0 else (tau - burn - 1) / lag

/-- Connection between finite-window checkpoint counts and `bjvMeetingBound`
when `tau = pairMeeting + lag`. -/
@[trust_claim] public theorem bjvWindowCount_eq_min_bjvMeetingBound
    (burn lag windows pairMeeting : Nat) (lagPos : 0 < lag) :
    bjvWindowCount burn lag windows pairMeeting =
      min windows (bjvMeetingBound burn lag (pairMeeting + lag)) := by
  rw [bjvWindowCount_eq_min_ceil burn lag windows pairMeeting lagPos, bjvMeetingBound]
  by_cases hle : pairMeeting ≤ burn
  · have hle' : pairMeeting + lag ≤ burn + lag := Nat.add_le_add_right hle lag
    simp only [hle, hle', ↓reduceIte]
  · have hgt : ¬ (pairMeeting + lag ≤ burn + lag) := by omega
    simp only [hle, hgt, ↓reduceIte]
    have hSub : pairMeeting - burn + lag - 1 = pairMeeting + lag - burn - 1 := by omega
    rw [hSub]

/-- Exact series identity: summing `1_{burn + (k + 1) * lag < tau}` over all
`k : Nat` yields `natToENNReal (bjvMeetingBound burn lag tau)`. -/
@[trust_claim] public theorem tsum_bjvMeetingIndicators (burn lag tau : Nat) (lagPos : 0 < lag) :
    ENNReal.tsum (fun k => if burn + (k + 1) * lag < tau then ENNReal.one else ENNReal.zero) =
      natToENNReal (bjvMeetingBound burn lag tau) := by
  let q := bjvMeetingBound burn lag tau
  have iffLt : ∀ k : Nat, burn + (k + 1) * lag < tau ↔ k < q := by
    intro k
    dsimp only [q, bjvMeetingBound]
    by_cases hle : tau ≤ burn + lag
    · simp only [hle, ↓reduceIte]
      have hMul : lag ≤ (k + 1) * lag := Nat.le_mul_of_pos_left lag (Nat.succ_pos k)
      omega
    · simp only [hle, ↓reduceIte]
      constructor
      · intro hlt
        have hmul : (k + 1) * lag ≤ tau - burn - 1 := by omega
        have hdiv : k + 1 ≤ (tau - burn - 1) / lag := (Nat.le_div_iff_mul_le lagPos).mpr hmul
        omega
      · intro hlt
        have hdiv : k + 1 ≤ (tau - burn - 1) / lag := by omega
        have hmul : (k + 1) * lag ≤ tau - burn - 1 := (Nat.le_div_iff_mul_le lagPos).mp hdiv
        omega
  have partialEq : ∀ n : Nat,
      ENNReal.partialSum (fun k => if burn + (k + 1) * lag < tau then ENNReal.one else ENNReal.zero) n =
        natToENNReal (min n q) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
        rw [ENNReal.partialSum, ih]
        by_cases hmq : m < q
        · have hcond : burn + (m + 1) * lag < tau := (iffLt m).mpr hmq
          simp only [hcond, ↓reduceIte]
          rw [Nat.min_eq_left (Nat.le_of_lt hmq), Nat.min_eq_left hmq]
          rfl
        · have hcond : ¬ (burn + (m + 1) * lag < tau) := fun hc => hmq ((iffLt m).mp hc)
          have hqm : q ≤ m := Nat.le_of_not_lt hmq
          simp only [hcond, ↓reduceIte, ENNReal.add_zero]
          rw [Nat.min_eq_right hqm, Nat.min_eq_right (Nat.le_trans hqm (Nat.le_succ m))]
  apply ENNReal.le_antisymm
  · apply ENNReal.iSup_le
    intro n
    rw [partialEq n]
    exact natToENNReal_mono (Nat.min_le_right n q)
  · have h := ENNReal.le_iSup
      (ENNReal.partialSum (fun k => if burn + (k + 1) * lag < tau then ENNReal.one else ENNReal.zero)) q
    rw [partialEq q, Nat.min_self] at h
    exact h

/-- By monotone convergence (`lintegral_tsum`), the trajectory expectation of
`max(0, ⌈(τ - lag - burn) / lag⌉)` equals the infinite series of lag
disagreement probabilities `∑_{k ≥ 0} P(X_{burn + (k + 1) * lag} ≠ Y_{burn + k * lag})`. -/
@[trust_claim] public theorem lintegral_bjvMeetingBound
    {Ω : Type v} {trajSpace : Space Ω}
    (trajMeasure : Measure trajSpace)
    (init : Measure (Space.product space space))
    (coupled : Kernel (Space.product space space) (Space.product space space))
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (burn lag : Nat) (lagPos : 0 < lag)
    (evalAt : Nat → Ω → α × α)
    (evalMeas : ∀ k, MeasurableMap trajSpace (Space.product space space) (evalAt k))
    (marginals : ∀ k,
      trajMeasure.map (evalAt k) (evalMeas k) = init.bind (iterate coupled (burn + k * lag)))
    (meetingTime : Ω → Nat)
    (faithfulTime : ∀ k ω, offDiagonal (evalAt k ω) ↔ burn + (k + 1) * lag < meetingTime ω) :
    lintegral trajMeasure (fun ω => natToENNReal (bjvMeetingBound burn lag (meetingTime ω))) =
      ENNReal.tsum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal) := by
  let ind : Nat → Ω → ENNReal := fun k ω =>
    ennrealIndicator offDiagonal (fun _ => ENNReal.one) (evalAt k ω)
  have indMeas : ∀ k, ENNRealMeasurable trajSpace (ind k) := fun k =>
    ENNRealMeasurable.comp (before := evalAt k)
      (ENNRealMeasurable.indicator offMeas (ENNRealMeasurable.constant _ ENNReal.one))
      (evalMeas k)
  have pointwise : ∀ ω : Ω,
      natToENNReal (bjvMeetingBound burn lag (meetingTime ω)) =
        ENNReal.tsum (fun k => ind k ω) := by
    intro ω
    rw [← tsum_bjvMeetingIndicators burn lag (meetingTime ω) lagPos]
    apply ENNReal.tsum_congr
    intro k
    dsimp only [ind]
    by_cases hOff : offDiagonal (evalAt k ω)
    · have hLt : burn + (k + 1) * lag < meetingTime ω := (faithfulTime k ω).mp hOff
      rw [ennrealIndicator_of_mem hOff]
      simp only [hLt, ↓reduceIte]
    · have hNotLt : ¬ (burn + (k + 1) * lag < meetingTime ω) :=
        fun h => hOff ((faithfulTime k ω).mpr h)
      rw [ennrealIndicator_of_not_mem hOff]
      simp only [hNotLt, ↓reduceIte]
  rw [lintegral_congr trajMeasure pointwise, lintegral_tsum trajMeasure ind indMeas]
  apply ENNReal.tsum_congr
  intro k
  dsimp only [ind]
  rw [← lintegral_map trajMeasure (evalAt k) (evalMeas k)
      (ENNRealMeasurable.indicator offMeas (ENNRealMeasurable.constant _ ENNReal.one)),
    marginals k, ← apply_eq_lintegral_indicator _ offMeas]

/-- Canonical Biswas, Jacob & Vanetti (2019) `L`-lag total-variation upper
bound: `TV(iterateLaw step markov start burn, target) ≤ ∑_{k ≥ 0} P(X_{burn + (k+1)L} ≠ Y_{burn + kL})`. -/
@[trust_claim] public theorem lLag_totalVariation_le
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (start target : Giry.Law space) (lag : Nat)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (burn : Nat)
    (converges : Probability.Analysis.Real.ConvergesTo
      (fun windows => ENNReal.toReal
        (Giry.Law.totalVariation (iterateLaw step markov start (burn + windows * lag)) target))
      Probability.Real.Construction.Dedekind.zero) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step markov start burn) target)
      (ENNReal.tsum (fun k => (init.bind (iterate coupled (burn + k * lag))) offDiagonal)) :=
  lLag_totalVariation_tsum_le markov coupling start target lag initCoupling burn converges

/-- Stopping-time expectation form of the Biswas, Jacob & Vanetti (2019) `L`-lag
total-variation upper bound: `TV(μ₀ P^t, π) ≤ E[max(0, ⌈(τ - L - t) / L⌉)]`. -/
@[trust_claim] public theorem lLag_totalVariation_le_meetingTime
    {Ω : Type v} {trajSpace : Space Ω}
    {step : Kernel space space}
    (markov : ∀ input, Measure.IsProbability (step input))
    {coupled : Kernel (Space.product space space) (Space.product space space)}
    (coupling : IsCoupling step step coupled)
    (offMeas : (Space.product space space).Measurable (offDiagonal (α := α)))
    (start target : Giry.Law space) (lag : Nat) (lagPos : 0 < lag)
    {init : Measure (Space.product space space)}
    (initCoupling : IsMeasureCoupling (iterateLaw step markov start lag).val start.val init)
    (trajMeasure : Measure trajSpace)
    (burn : Nat)
    (evalAt : Nat → Ω → α × α)
    (evalMeas : ∀ k, MeasurableMap trajSpace (Space.product space space) (evalAt k))
    (marginals : ∀ k,
      trajMeasure.map (evalAt k) (evalMeas k) = init.bind (iterate coupled (burn + k * lag)))
    (meetingTime : Ω → Nat)
    (faithfulTime : ∀ k ω, offDiagonal (evalAt k ω) ↔ burn + (k + 1) * lag < meetingTime ω)
    (converges : Probability.Analysis.Real.ConvergesTo
      (fun windows => ENNReal.toReal
        (Giry.Law.totalVariation (iterateLaw step markov start (burn + windows * lag)) target))
      Probability.Real.Construction.Dedekind.zero) :
    ENNReal.le
      (Giry.Law.totalVariation (iterateLaw step markov start burn) target)
      (lintegral trajMeasure (fun ω => natToENNReal (bjvMeetingBound burn lag (meetingTime ω)))) := by
  rw [lintegral_bjvMeetingBound trajMeasure init coupled offMeas burn lag lagPos
    evalAt evalMeas marginals meetingTime faithfulTime]
  exact lLag_totalVariation_le markov coupling start target lag initCoupling burn converges

end Probability.Measure.Kernel
