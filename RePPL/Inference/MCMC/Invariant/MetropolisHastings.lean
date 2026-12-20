module

public import RePPL.Inference.MCMC.Invariant.AcceptReject
public import RePPL.Inference.MCMC.Invariant.Kernel
public import RePPL.Inference.Density.Law
public import Probability.Inference.MetropolisHastings.Law
meta import Trust.Claim

@[expose] public section

/-!
# Metropolis–Hastings at the law, and its kernel reading

`metropolisHastingsAt` is the accept-reject request whose stay carries the
mass the acceptance rejects (`SFinite.rejectedMass`): the request names a
proposal and an acceptance and nothing else. It is stated on the general
meaning, at any context and any current type.

The request's symmetry premise follows from densities of the target and of
the proposal against one reference law (`Density.Law.densityAt`), with an
acceptance that balances their flux density (`symmetric_of_densities`).

On a first-order current type the measure kernel
`Probability.Inference.mhKernel` reads the same step. A step whose kernel
section is that kernel, for the proposal's section and an acceptance on the
carrier, has the law reading the request asks for
(`sectionLaw_metropolisHastings`), with the acceptance carried to the
generated space's pairs (`atomicWeight`). First-order evidence enters there
alone: the measure kernel needs a measurable space to live on.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.MetropolisHastings

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Kernel (sectionAt_toAtomic)

/-- Request a Metropolis–Hastings kernel with a symmetric accepted flux at
the environments an encoding reaches. -/
noncomputable def metropolisHastingsAt {context : Ctx} {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) (current : Ty)
    (proposal : Core.Law.LawFamily (environment (current :: context)) (space current))
    (accept : X.Carrier → Hom (Space.product (space current) (space current)) SFinite.weightSpace) :
    Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  AcceptReject.acceptRejectAt encode current proposal accept fun x =>
    SFinite.rejectedMass (sectionLaw proposal (encode x)) (accept x)

/-- A proposal's density over a successor and a state beside a parameter,
read at one parameter as a weight on pairs of a state and a successor. -/
noncomputable def pairWeight {current : Ty} {X : Core.Law.QSpace}
    (density : Hom (Space.product (space current) (Space.product (space current) X))
      SFinite.weightSpace)
    (x : X.Carrier) :
    Hom (Space.product (space current) (space current)) SFinite.weightSpace :=
  Hom.comp density
    (Space.pair (Space.second (space current) (space current))
      (Space.pair (Space.first (space current) (space current))
        (Hom.constant (Space.product (space current) (space current)) X x)))

/-- Densities of a target and of a proposal against one reference law, with
an acceptance that balances their flux density, make the accepted flux
symmetric: the premise `metropolisHastingsAt` asks, from two density
requests' facts at one parameter. The proposal's density is the one its
request delivers at the state-extended encoding. -/
@[trust_claim] theorem symmetric_of_densities {context : Ctx} {current : Ty} {X : Core.Law.QSpace}
    (reference target : SFinite.Law (space current))
    (proposal : Core.Law.LawFamily (environment (current :: context)) (space current))
    (targetDensity : Hom (Space.product (space current) X) SFinite.weightSpace)
    (proposalDensity : Hom (Space.product (space current) (Space.product (space current) X))
      SFinite.weightSpace)
    (encode : Hom X (environment context)) (x : X.Carrier)
    (accept : Hom (Space.product (space current) (space current)) SFinite.weightSpace)
    (targets : target =
      SFinite.weight (Density.Law.sectionWeight targetDensity x) reference)
    (proposes : ∀ value, proposal (value, encode x) =
      SFinite.weight (Density.Law.sectionWeight proposalDensity (value, x)) reference)
    (balanced : ∀ first second,
      Real.ENNReal.mul
          (SFinite.fluxDensity (Density.Law.sectionWeight targetDensity x)
            (pairWeight proposalDensity x) (first, second))
          (accept (first, second)) =
        Real.ENNReal.mul
          (SFinite.fluxDensity (Density.Law.sectionWeight targetDensity x)
            (pairWeight proposalDensity x) (second, first))
          (accept (second, first))) :
    SFinite.map (Space.swap (space current) (space current))
        (SFinite.weight accept (SFinite.joint target (sectionLaw proposal (encode x)))) =
      SFinite.weight accept (SFinite.joint target (sectionLaw proposal (encode x))) := by
  subst targets
  exact SFinite.symmetric_of_density reference _ (pairWeight proposalDensity x) _ accept
    (fun point => proposes point) balanced

variable {Γ : Ctx} {τ : Ty} {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}

/-- An acceptance on a first-order carrier, as a weight on pairs of the
generated space. -/
noncomputable def atomicWeight (o : Ch.Syntax.FirstOrder τ)
    (acceptance : τ.denote Ch.Carrier.Base.base × τ.denote Ch.Carrier.Base.base → Real.ENNReal)
    (acceptanceMeasurable :
      Measure.ENNRealMeasurable (Measure.Space.product o.space o.space) acceptance) :
    Hom (Space.product (space τ) (space τ)) SFinite.weightSpace where
  toFun := fun pair =>
    acceptance (Ch.Meaning.Space.Comparison.toAtomic o pair.1,
      Ch.Meaning.Space.Comparison.toAtomic o pair.2)
  map_random := by
    intro random accepted
    exact (acceptanceMeasurable.comp (Measure.Space.pair_measurable
      (Measure.MeasurableMap.comp (Ch.Meaning.FirstOrder.Values.toAtomic_measurable o)
        (Space.random_measurable accepted.1))
      (Measure.MeasurableMap.comp (Ch.Meaning.FirstOrder.Values.toAtomic_measurable o)
        (Space.random_measurable accepted.2)))).measurableMap

/-- A first-order step whose kernel section is the Metropolis–Hastings
kernel of a proposal's section reads, at the law, as Metropolis–Hastings of
the proposal's law section. -/
@[trust_claim] theorem sectionLaw_metropolisHastings {code proposalCode : Code (τ :: Γ) .prob τ}
    (step : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons o e) o code)
    (proposal : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons o e) o proposalCode)
    (raw : Env Ch.Carrier.Base.base Γ)
    (proposalFinite :
      Measure.Kernel.IsSFinite (Exact.Weighting.sectionAt proposal.kernel raw))
    (acceptance : τ.denote Ch.Carrier.Base.base × τ.denote Ch.Carrier.Base.base → Real.ENNReal)
    (acceptanceMeasurable :
      Measure.ENNRealMeasurable (Measure.Space.product o.space o.space) acceptance)
    (reading : Exact.Weighting.sectionAt step.kernel raw =
      Probability.Inference.mhKernel (Exact.Weighting.sectionAt proposal.kernel raw)
        proposalFinite acceptance acceptanceMeasurable) :
    sectionLaw (Hom.comp (Laws.embed .prob (space τ)) (meaning code step.safe))
        (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e raw) =
      SFinite.metropolisHastings
        (sectionLaw (Hom.comp (Laws.embed .prob (space τ)) (meaning proposalCode proposal.safe))
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e raw))
        (atomicWeight o acceptance acceptanceMeasurable) := by
  apply Hom.ext
  intro value
  apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin o
  rw [← sectionAt_toAtomic step raw value, reading,
    Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
  exact (SFinite.metropolisHastings_map _ _ _
    (Ch.Meaning.FirstOrder.Values.toAtomic_measurable o) _ proposalFinite acceptance
    acceptanceMeasurable value
    (by
      rw [sectionAt_toAtomic proposal raw value, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
      rfl)
    (fun _ => rfl)).symm

section AcceptOrStay

open Probability.Measure (ennrealIndicator ENNRealMeasurable)

/-- A kernel that moves from a state to a proposed successor with the
acceptance of the pair, and otherwise stays, bound after the proposal's law
at the state, is Metropolis–Hastings at the state. It is stated on any
quasi-Borel space: the step is read only through the mass it puts on each
measurable set. -/
theorem bind_acceptOrStay {S : Core.Law.QSpace} (proposal : Hom S (SFinite.object S))
    (accept : Hom (Space.product S S) SFinite.weightSpace) (point : S.Carrier)
    (step : Hom S (SFinite.object S))
    (moves : ∀ next {set : Measure.Set S.Carrier}, S.toMeasurable.Measurable set →
      (step next).val set =
        Real.ENNReal.add
          (Real.ENNReal.mul (accept (point, next))
            (ennrealIndicator set (fun _ => Real.ENNReal.one) next))
          (Real.ENNReal.mul (Real.ENNReal.sub Real.ENNReal.one (accept (point, next)))
            (ennrealIndicator set (fun _ => Real.ENNReal.one) point))) :
    SFinite.bind (proposal point) step = SFinite.metropolisHastings proposal accept point := by
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro set measurable
  have setMeasurable : S.toMeasurable.Measurable set := measurable
  have acceptMeasurable : ENNRealMeasurable S.toMeasurable (fun next => accept (point, next)) :=
    SFinite.weight_measurable (Hom.comp accept (Space.pairLeft S S point))
  have indicatorMeasurable : ENNRealMeasurable S.toMeasurable
      (ennrealIndicator set fun _ => Real.ENNReal.one) :=
    ENNRealMeasurable.indicator @setMeasurable (ENNRealMeasurable.constant _ Real.ENNReal.one)
  have rejectMeasurable : ENNRealMeasurable S.toMeasurable
      (fun next => Real.ENNReal.sub Real.ENNReal.one (accept (point, next))) :=
    ENNRealMeasurable.sub (ENNRealMeasurable.constant _ Real.ENNReal.one) acceptMeasurable
  rw [SFinite.bind_val, Measure.Measure.bind_apply _ _ @setMeasurable,
    Measure.apply_eq_lintegral_indicator _ @setMeasurable, SFinite.metropolisHastings,
    SFinite.lintegral_acceptReject _ _ _ _ indicatorMeasurable, SFinite.rejectedMass_apply]
  refine (Measure.lintegral_congr _ fun next => moves next @setMeasurable).trans ?_
  rw [Measure.lintegral_add _ (ENNRealMeasurable.mul acceptMeasurable indicatorMeasurable)
    (ENNRealMeasurable.mul rejectMeasurable (ENNRealMeasurable.constant _ _))]
  congr 1
  refine (Measure.lintegral_congr _ fun next => Real.ENNReal.mul_comm _ _).trans ?_
  rw [Measure.lintegral_smul _ _ rejectMeasurable, Real.ENNReal.mul_comm]

end AcceptOrStay

end RePPL.Inference.MCMC.Invariant.MetropolisHastings
