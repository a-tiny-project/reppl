module

import RePPL.Inference.Weighted.Factor
public import Probability.Inference.Representable
public import RePPL.Inference.SMC
public import RePPL.Inference.MCMC.Invariant.Law
public import RePPL.Inference.SMC.Population.Target
meta import Trust.Claim
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! # Transport with an explicit action

`Request.preserve r s ι action` asks for a mover, delivered through `ι`, whose
action sends every witness of `r` at one target to a witness of `s` at another.
It quantifies over the mathematical witnesses, not over exhibits, so a mover is
judged by what it does to every witness at once. `Request.pointwise` asks a
request at every point of a family.

The laws are logical and add no probability:

| law | theorem |
|---|---|
| a unit mover keeps every witness | `sat_preserve_identity` |
| movers compose under an action law | `sat_preserve_comp` |
| pulling both targets back pulls the transport back | `sat_preserve_pullback` |
| a square of guarantees transports qualifications | `sat_preserve_qualify` |
| commuting decoders transport graph qualifications | `sat_preserve_graph` |

A first-order step invariant is a transport of invariant populations along
binding (`stepInvariant_iff_preserve`), and `step_invariant_comp` is the
composition law at binding (`stepInvariant_comp_preserve`). A Markov kernel
leaves a target invariant exactly when it carries every properly weighted
representation of the target to one, under an existing properly weighted
representation (`kernelInvariant_iff_preserves`).

A move at the law (`Population.Target.moveAt`) is a pointwise transport of
properly weighted population laws along binding, stated as an equality of
requests (`moveAt_eq_preserve`), so decomposition reads a move as the transport
it is satisfied as. Invariance read through proper weighting has no such equality, for two
reasons. The converse of `kernelInvariant_iff_preserves` needs a properly weighted
representation of the target at every parameter. And `invariantRequest`
delivers a parameter-indexed kernel, while the transport's witness is a
`Mover`, a kernel with its s-finite presentation, so a program form needs
`Request.pointwise` and a qualification through the map that forgets the
presentation.

Invariance read through the exact law is an equality of requests
(`invariantRequest_eq_preserve_exact`). Binding carries the exact law at the
target to itself at every parameter, and a qualification keeps the kernel and
asks that it be Markov (`markovFamily`). The movers there are raw kernels, and
the exact law needs no representation.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.SMC.Preserve

universe u

open Probability.Measure Probability.Inference

/-! ### Moves -/

section Move

variable {α β γ : Type} {ι κ ν : Type}

/-- A step is invariant from one target to the next exactly when binding it
transports invariant populations. -/
@[trust_claim] theorem stepInvariant_iff_preserve (inLanes : Lanes ι) (outLanes : Lanes κ)
    {space : Space α} {result : Space β}
    (inPopulations : Core.Request.Interface (Measure (populationSpace ι space)))
    (outPopulations : Core.Request.Interface (Measure (populationSpace κ result)))
    (steps : Core.Request.Interface (Kernel (populationSpace ι space) (populationSpace κ result)))
    (source : Measure space) (target : Measure result)
    (step : Kernel (populationSpace ι space) (populationSpace κ result)) :
    StepInvariant inLanes outLanes source target step ↔
      Core.Request.Sat
        (Core.Request.preserve (SMC.populationRequest inLanes space inPopulations)
          (SMC.populationRequest outLanes result outPopulations) steps SMC.bindAction)
        (source, target) step :=
  Iff.rfl

/-- `step_invariant_comp` is the composition law at binding. -/
@[trust_claim] theorem stepInvariant_comp_preserve {first : Lanes ι} {second : Lanes κ}
    {third : Lanes ν} {space : Space α} {middle : Space β} {result : Space γ}
    {source : Measure space} {between : Measure middle} {target : Measure result}
    {firstStep : Kernel (populationSpace ι space) (populationSpace κ middle)}
    {secondStep : Kernel (populationSpace κ middle) (populationSpace ν result)}
    (firstInvariant : StepInvariant first second source between firstStep)
    (secondInvariant : StepInvariant second third between target secondStep) :
    StepInvariant first third source target (firstStep.comp secondStep) :=
  Core.Algebra.sat_preserve_comp (firstInterface := ⟨PUnit, fun _ _ => True⟩)
    (secondInterface := ⟨PUnit, fun _ _ => True⟩) (combinedInterface := ⟨PUnit, fun _ _ => True⟩)
    (first := SMC.populationRequest first space ⟨PUnit, fun _ _ => True⟩)
    (second := SMC.populationRequest second middle ⟨PUnit, fun _ _ => True⟩)
    (third := SMC.populationRequest third result ⟨PUnit, fun _ _ => True⟩)
    (firstAction := SMC.bindAction) (secondAction := SMC.bindAction)
    (combinedAction := SMC.bindAction) Kernel.comp
    (fun firstMover secondMover population =>
      (Measure.bind_assoc population firstMover secondMover).symm)
    firstInvariant secondInvariant

end Move

/-! ### Invariance as transport of the exact law -/

section ExactLaw

variable {α β γ : Type} {space : Space β} {result : Space γ}

/-- Binding a step carries the exact law at one measure to the exact law at
another exactly when it binds the first to the second. The interfaces do not
enter. -/
@[trust_claim] theorem sat_preserve_exact_iff (laws : Core.Request.Interface (Measure space))
    (results : Core.Request.Interface (Measure result))
    (steps : Core.Request.Interface (Kernel space result)) (initial : Measure space)
    (final : Measure result) (step : Kernel space result) :
    Core.Request.Sat
        (Core.Request.preserve (Core.Algebra.exactLawRequest laws)
          (Core.Algebra.exactLawRequest results) steps SMC.bindAction)
        (initial, final) step ↔ initial.bind step = final :=
  ⟨fun preserves => preserves initial rfl, fun binds witness exact => by
    subst exact
    exact binds⟩

/-- A kernel leaves a measure invariant exactly when binding it carries the
exact law at the measure to itself. Unlike `kernelInvariant_iff_preserves`, it
needs no representation of the measure and no Markov premise. -/
@[trust_claim] theorem kernelInvariant_iff_preserve_exact
    (laws : Core.Request.Interface (Measure space))
    (steps : Core.Request.Interface (Kernel space space)) (target : Measure space)
    (kernel : Kernel space space) :
    KernelInvariant target kernel ↔
      Core.Request.Sat
        (Core.Request.preserve (Core.Algebra.exactLawRequest laws)
          (Core.Algebra.exactLawRequest laws) steps SMC.bindAction)
        (target, target) kernel :=
  (sat_preserve_exact_iff laws laws steps target target kernel).symm

/-- Keep a family of kernels, and require each kernel in it to be Markov. Named
so that a request qualified through it has a stable head. -/
def markovFamily : Core.Guarantee (α → Kernel space space) (α → Kernel space space) :=
  fun exact candidate =>
    candidate = exact ∧ ∀ parameter point, Measure.IsProbability (candidate parameter point)

variable {source : Space α}

/-- The invariance request is the exact law carried to itself by binding, at
every parameter, qualified by Markovness. No interface but the kernel's
delivery enters. -/
@[trust_claim] theorem sat_invariant_iff_preserve_exact
    (delivery : Core.Request.Interface (α → Kernel space space))
    (laws : Core.Request.Interface (Measure space))
    (steps : Core.Request.Interface (Kernel space space)) (target : Kernel source space)
    (kernel : α → Kernel space space) :
    Core.Request.Sat (MCMC.Request.invariantRequest source delivery) target kernel ↔
      Core.Request.Sat
        (Core.Guarantee.qualify
          ((Core.Request.pointwise
              (Core.Request.preserve (Core.Algebra.exactLawRequest laws)
                (Core.Algebra.exactLawRequest laws) steps SMC.bindAction)
              delivery).pullback
            fun target => SMC.kernelsAt (target, target))
          delivery markovFamily)
        target kernel :=
  ⟨fun ⟨markov, invariant⟩ =>
      ⟨kernel,
        fun parameter =>
          (kernelInvariant_iff_preserve_exact laws steps _ _).mp (invariant parameter),
        rfl, markov⟩,
    fun ⟨_, preserves, same, markov⟩ =>
      ⟨markov, fun parameter => by
        subst same
        exact (kernelInvariant_iff_preserve_exact laws steps _ _).mpr (preserves parameter)⟩⟩

/-- The invariance request, as the transport it is satisfied as. -/
@[trust_claim] theorem invariantRequest_eq_preserve_exact
    (delivery : Core.Request.Interface (α → Kernel space space))
    (laws : Core.Request.Interface (Measure space))
    (steps : Core.Request.Interface (Kernel space space)) :
    MCMC.Request.invariantRequest source delivery =
      Core.Guarantee.qualify
        ((Core.Request.pointwise
            (Core.Request.preserve (Core.Algebra.exactLawRequest laws)
              (Core.Algebra.exactLawRequest laws) steps SMC.bindAction)
            delivery).pullback
          fun target => SMC.kernelsAt (target, target))
        delivery markovFamily :=
  Core.Request.eq_of_sat_iff (sat_invariant_iff_preserve_exact delivery laws steps)

end ExactLaw

/-! ### Invariance as preserved proper weighting -/

section Invariance

variable {α : Type} {space : Space α}

/-- Properly weighted representations of a target, delivered through
`interface`. -/
@[implicit_reducible] def weightedRequest
    (interface : Core.Request.Interface (Measure (Space.product space nonnegativeBorel))) :
    Core.Request (Measure space) :=
  Core.Request.request interface ProperlyWeighted

/-- A Markov kernel with its s-finite presentation, which moving a weighted draw
needs. -/
abbrev Mover (space : Space α) : Type := Σ move : Kernel space space, Kernel.IsSFinite move

/-- A mover acts on weighted draws by moving the value and keeping the weight. -/
@[implicit_reducible] noncomputable def keepAction (mover : Mover space)
    (weighted : Measure (Space.product space nonnegativeBorel)) :
    Measure (Space.product space nonnegativeBorel) :=
  weighted.bind (keepWeight mover.1 mover.2)

/-- Under an existing properly weighted representation, a Markov kernel leaves
the target invariant exactly when moving the value and keeping the weight
carries every properly weighted representation of the target to one. The
existence premise is used only in the converse. -/
@[trust_claim] theorem kernelInvariant_iff_preserves {target : Measure space} (mover : Mover space)
    (markov : ∀ input, Measure.IsProbability (mover.1 input))
    (represented : ∃ weighted, ProperlyWeighted target weighted)
    (representations : Core.Request.Interface (Measure (Space.product space nonnegativeBorel)))
    (movers : Core.Request.Interface (Mover space)) :
    KernelInvariant target mover.1 ↔
      Core.Request.Sat
        (Core.Request.preserve (weightedRequest representations) (weightedRequest representations)
          movers keepAction)
        (target, target) mover := by
  constructor
  · exact fun invariant weighted properlyWeighted =>
      weighted_rejuvenate markov mover.2 invariant properlyWeighted
  · intro preserves
    obtain ⟨weighted, properlyWeighted⟩ := represented
    have bound :=
      weighted_bind (unitWeight_markov markov) (unitWeightFinite mover.2) properlyWeighted
    rw [barycenterKernel_unitWeight] at bound
    exact bound.change.symm.trans (preserves weighted properlyWeighted).change

/-- On an inhabited space, a Markov kernel leaves an s-finite target invariant
exactly when it carries every properly weighted representation of the target to
one. The target may have infinite mass. -/
@[trust_claim, decompose_reading MCMC.Request.invariantRequest]
theorem kernelInvariant_iff_preserves_of_sfinite {target : Measure space} (point : α)
    (sfinite : Measure.SFinite target) (mover : Mover space)
    (markov : ∀ input, Measure.IsProbability (mover.1 input))
    (representations : Core.Request.Interface (Measure (Space.product space nonnegativeBorel)))
    (movers : Core.Request.Interface (Mover space)) :
    KernelInvariant target mover.1 ↔
      Core.Request.Sat
        (Core.Request.preserve (weightedRequest representations) (weightedRequest representations)
          movers keepAction)
        (target, target) mover :=
  kernelInvariant_iff_preserves mover markov (exists_properlyWeighted_of_sfinite point sfinite)
    representations movers

end Invariance

/-! ### Invariance at the law -/

section LawInvariance

open Probability.QuasiBorel Ch.Meaning.Space.Types

variable {context : Ch.Syntax.Core.Ctx} {X : Core.Law.QSpace} {current : Ch.Syntax.Type.Ty}

/-- Binding a step after a law. -/
noncomputable def bindLaw (step : Hom (space current) (SFinite.object (space current)))
    (law : SFinite.Law (space current)) : SFinite.Law (space current) :=
  SFinite.bind law step

/-- A kernel law's sections at the environments an encoding reaches. -/
noncomputable def sectionsAt (encode : Hom X (environment context))
    (kernel : Core.Law.LawFamily (environment (current :: context)) (space current))
    (parameter : X.Carrier) : Hom (space current) (SFinite.object (space current)) :=
  MCMC.Invariant.Law.sectionLaw kernel (encode parameter)

/-- A target law, as the pair of laws a step carries it between, at every
environment an encoding reaches. -/
noncomputable def lawsAt (encode : Hom X (environment context))
    (target : Core.Law.LawFamily (environment context) (space current))
    (parameter : X.Carrier) : SFinite.Law (space current) × SFinite.Law (space current) :=
  (target (encode parameter), target (encode parameter))

/-- Invariance at the law is the exact law carried to itself by binding, at
every environment an encoding reaches, read on the kernel's sections. -/
@[trust_claim] theorem sat_invariantAt_iff_preserve_exact (encode : Hom X (environment context))
    (laws : Core.Request.Interface (SFinite.Law (space current)))
    (steps : Core.Request.Interface (Hom (space current) (SFinite.object (space current))))
    (sections : Core.Request.Interface
      (X.Carrier → Hom (space current) (SFinite.object (space current))))
    (target : Core.Law.LawFamily (environment context) (space current))
    (kernel : Core.Law.LawFamily (environment (current :: context)) (space current)) :
    Core.Request.Sat (MCMC.Invariant.Law.invariantAt encode current) target kernel ↔
      Core.Request.Sat
        (Core.Guarantee.qualify
          ((Core.Request.pointwise
              (Core.Request.preserve (Core.Algebra.exactLawRequest laws)
                (Core.Algebra.exactLawRequest laws) steps bindLaw)
              sections).pullback
            (lawsAt encode))
          (Exact.Law.lawInterface (current :: context) current)
          (Core.Guarantee.graph (sectionsAt encode)))
        target kernel := by
  refine Iff.trans ?_ (Core.Algebra.sat_qualify_graph _ _ _ _ _).symm
  exact ⟨fun invariant parameter witness exact => by
      subst exact
      exact invariant parameter,
    fun preserves parameter => preserves parameter _ rfl⟩

/-- The law invariance request, as the transport it is satisfied as. -/
@[trust_claim, decompose_reading] theorem invariantAt_eq_preserve_exact
    (encode : Hom X (environment context))
    (laws : Core.Request.Interface (SFinite.Law (space current)))
    (steps : Core.Request.Interface (Hom (space current) (SFinite.object (space current))))
    (sections : Core.Request.Interface
      (X.Carrier → Hom (space current) (SFinite.object (space current)))) :
    MCMC.Invariant.Law.invariantAt encode current =
      Core.Guarantee.qualify
        ((Core.Request.pointwise
            (Core.Request.preserve (Core.Algebra.exactLawRequest laws)
              (Core.Algebra.exactLawRequest laws) steps bindLaw)
            sections).pullback
          (lawsAt encode))
        (Exact.Law.lawInterface (current :: context) current)
        (Core.Guarantee.graph (sectionsAt encode)) :=
  Core.Request.eq_of_sat_iff (sat_invariantAt_iff_preserve_exact encode laws steps sections)

end LawInvariance

section LawMove

open Probability.QuasiBorel Ch.Meaning.Space.Types
open SMC.Population.Law (laneEmpirical)
open SMC.Forms.Population (populationTy)

variable {context : Ch.Syntax.Core.Ctx} {X : Core.Law.QSpace} {current next : Ch.Syntax.Type.Ty}

/-- Population laws properly weighted for a target law: their lane-empirical
barycenter is the target. -/
@[implicit_reducible] noncomputable def weightedLawRequest (count : Nat) [NeZero count]
    (result : Ch.Syntax.Type.Ty)
    (populations : Core.Request.Interface (SFinite.Law (space (populationTy count result)))) :
    Core.Request (SFinite.Law (space result)) :=
  Core.Request.request populations fun target population =>
    SFinite.bind population (laneEmpirical count result) = target

/-- A population step acts on a population law by binding. -/
noncomputable def bindPopulation {count size : Nat}
    (step : Hom (space (populationTy count current)) (SFinite.object (space (populationTy size next))))
    (population : SFinite.Law (space (populationTy count current))) :
    SFinite.Law (space (populationTy size next)) :=
  SFinite.bind population step

/-- A population kernel's sections at the environments an encoding reaches. -/
noncomputable def stepSectionsAt {count size : Nat} (encode : Hom X (environment context))
    (kernel : Core.Law.LawFamily (environment (populationTy count current :: context))
      (space (populationTy size next)))
    (parameter : X.Carrier) :
    Hom (space (populationTy count current)) (SFinite.object (space (populationTy size next))) :=
  MCMC.Invariant.Law.sectionLaw kernel (encode parameter)

/-- A pair of target laws at every environment an encoding reaches. -/
noncomputable def targetsAt (encode : Hom X (environment context))
    (targets : Core.Law.LawFamily (environment context) (space current) ×
      Core.Law.LawFamily (environment context) (space next))
    (parameter : X.Carrier) : SFinite.Law (space current) × SFinite.Law (space next) :=
  (targets.1 (encode parameter), targets.2 (encode parameter))

/-- A move at the law is the pointwise transport of properly weighted
population laws along binding, at every environment an encoding reaches, read
on the population kernel's sections. -/
@[trust_claim] theorem sat_moveAt_iff_preserve (encode : Hom X (environment context))
    (count size : Nat) [NeZero count] [NeZero size]
    (currentPopulations :
      Core.Request.Interface (SFinite.Law (space (populationTy count current))))
    (nextPopulations : Core.Request.Interface (SFinite.Law (space (populationTy size next))))
    (steps : Core.Request.Interface (Hom (space (populationTy count current))
      (SFinite.object (space (populationTy size next)))))
    (sections : Core.Request.Interface (X.Carrier → Hom (space (populationTy count current))
      (SFinite.object (space (populationTy size next)))))
    (targets : Core.Law.LawFamily (environment context) (space current) ×
      Core.Law.LawFamily (environment context) (space next))
    (kernel : Core.Law.LawFamily (environment (populationTy count current :: context))
      (space (populationTy size next))) :
    Core.Request.Sat (SMC.Population.Target.moveAt encode current next count size)
        targets kernel ↔
      Core.Request.Sat
        (Core.Guarantee.qualify
          ((Core.Request.pointwise
              (Core.Request.preserve (weightedLawRequest count current currentPopulations)
                (weightedLawRequest size next nextPopulations) steps bindPopulation)
              sections).pullback
            (targetsAt encode))
          (Exact.Law.lawInterface (populationTy count current :: context)
            (populationTy size next))
          (Core.Guarantee.graph (stepSectionsAt encode)))
        targets kernel := by
  refine Iff.trans ?_ (Core.Algebra.sat_qualify_graph _ _ _ _ _).symm
  exact Iff.rfl

/-- The move request at the law, as the transport it is satisfied as. -/
@[trust_claim, decompose_reading] theorem moveAt_eq_preserve
    (encode : Hom X (environment context)) (count size : Nat) [NeZero count] [NeZero size]
    (currentPopulations :
      Core.Request.Interface (SFinite.Law (space (populationTy count current))))
    (nextPopulations : Core.Request.Interface (SFinite.Law (space (populationTy size next))))
    (steps : Core.Request.Interface (Hom (space (populationTy count current))
      (SFinite.object (space (populationTy size next)))))
    (sections : Core.Request.Interface (X.Carrier → Hom (space (populationTy count current))
      (SFinite.object (space (populationTy size next))))) :
    SMC.Population.Target.moveAt encode current next count size =
      Core.Guarantee.qualify
        ((Core.Request.pointwise
            (Core.Request.preserve (weightedLawRequest count current currentPopulations)
              (weightedLawRequest size next nextPopulations) steps bindPopulation)
            sections).pullback
          (targetsAt encode))
        (Exact.Law.lawInterface (populationTy count current :: context)
          (populationTy size next))
        (Core.Guarantee.graph (stepSectionsAt encode)) :=
  Core.Request.eq_of_sat_iff
    (sat_moveAt_iff_preserve encode count size currentPopulations nextPopulations steps sections)

end LawMove

end RePPL.Inference.SMC.Preserve
