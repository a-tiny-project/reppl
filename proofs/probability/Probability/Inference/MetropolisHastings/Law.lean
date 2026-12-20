module

public import Probability.Inference.MetropolisHastings
public import Probability.Inference.Involutive
public import Probability.QuasiBorel.SFinite.Hastings
public import Probability.QuasiBorel.SFinite.Hastings.Density

set_option autoImplicit false

/-!
# The accept-reject law is the Metropolis–Hastings kernel

`SFinite.acceptReject` is the Hastings step on quasi-Borel laws and
`Inference.mhKernel` is the step on measures. `metropolisHastings` is the
accept-reject kernel whose stay carries the mass the acceptance rejects
(`rejectedMass`). It is a probability at a state where the proposal is one
and the acceptance is at most one (`metropolisHastings_isProbability`), so a
law with a symmetric accepted flux is invariant under it
(`metropolisHastings_invariant`), and densities against one reference law
give that symmetry (`metropolisHastings_invariant_of_density`).

The integral of a test against an accept-reject law holds on every
quasi-Borel space (`lintegral_acceptReject`). Read through a measurable map
into a measurable space, the law at a state is the measure kernel at the
state's reading, when the proposal and the acceptance read through the same
map (`acceptReject_map`, `metropolisHastings_map`). The measure kernel's own
premises, an s-finite proposal kernel and an acceptance measurable for the
product of two measurable spaces, are stated on the map's target, so a
first-order state space enters only as that target.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u

variable {space : Space.{0, u} realSource}

/-- An accepted move integrates a test against the proposal, weighted by the
acceptance. -/
theorem lintegral_move (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (point : space.Carrier)
    {test : space.Carrier → ENNReal} (testMeasurable : ENNRealMeasurable space.toMeasurable test) :
    lintegral (move proposal accept point).val test =
      lintegral (proposal point).val fun next =>
        ENNReal.mul (accept (point, next)) (test next) := by
  change lintegral (map (Space.second space space)
    (weight accept (strength space space (point, proposal point)))).val test = _
  rw [map_val, lintegral_map _ _ _ testMeasurable, weight_val,
    lintegral_withDensity _ (weight_measurable accept)
      (testMeasurable.comp (Space.second space space).toMeasurable),
    strength_val,
    lintegral_map _ _ _ (ENNRealMeasurable.mul (weight_measurable accept)
      (testMeasurable.comp (Space.second space space).toMeasurable))]
  rfl

/-- A stay integrates a test to its value at the state, times the weight. -/
theorem lintegral_stay (weight : Hom space weightSpace) (point : space.Carrier)
    {test : space.Carrier → ENNReal} (testMeasurable : ENNRealMeasurable space.toMeasurable test) :
    lintegral (stay weight point).val test = ENNReal.mul (weight point) (test point) := by
  change lintegral (weightedPoint space (weight point, point)).val test = _
  rw [weightedPoint_val, lintegral_smul_measure, lintegral_dirac _ _ testMeasurable]

/-- An accept-reject law integrates a test to the accepted part over the
proposal, plus the rejected weight at the state. -/
theorem lintegral_acceptReject (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (rejected : Hom space weightSpace)
    (point : space.Carrier) {test : space.Carrier → ENNReal}
    (testMeasurable : ENNRealMeasurable space.toMeasurable test) :
    lintegral (acceptReject proposal accept rejected point).val test =
      ENNReal.add
        (lintegral (proposal point).val fun next =>
          ENNReal.mul (accept (point, next)) (test next))
        (ENNReal.mul (rejected point) (test point)) := by
  change lintegral (Measure.sum fun index =>
    (acceptRejectTerms proposal accept rejected index point).val) test = _
  rw [lintegral_sum_measure, ← lintegral_move proposal accept point testMeasurable,
    ← lintegral_stay rejected point testMeasurable, ← ENNReal.tsum_pair]
  apply congrArg ENNReal.tsum
  funext index
  match index with
  | 0 => rfl
  | 1 => rfl
  | index + 2 =>
      change lintegral (zero space).val test = ENNReal.zero
      rw [zero_val, lintegral_zero_measure]

/-- The weight one leaves above a weight. -/
@[expose] noncomputable def complement : Hom weightSpace weightSpace where
  toFun := fun weight => ENNReal.sub ENNReal.one weight
  map_random := by
    intro random accepted
    exact (ENNRealMeasurable.sub (ENNRealMeasurable.constant _ ENNReal.one)
      (ENNRealMeasurable.of_measurableMap accepted)).measurableMap

/-- The mass a proposal's acceptance rejects at a state. -/
@[expose] noncomputable def rejectedMass (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) : Hom space weightSpace :=
  Hom.comp (mass space) (move proposal (Hom.comp complement accept))

/-- The rejected mass is the proposal's integral of the acceptance's
complement. -/
theorem rejectedMass_apply (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (point : space.Carrier) :
    rejectedMass proposal accept point =
      lintegral (proposal point).val fun next =>
        ENNReal.sub ENNReal.one (accept (point, next)) := by
  change (move proposal (Hom.comp complement accept) point).val Set.univ = _
  calc (move proposal (Hom.comp complement accept) point).val Set.univ
      = lintegral (move proposal (Hom.comp complement accept) point).val
          (fun _ => ENNReal.one) := by
        rw [lintegral_const, ENNReal.one_mul]
    _ = lintegral (proposal point).val fun next =>
          ENNReal.mul (ENNReal.sub ENNReal.one (accept (point, next))) ENNReal.one :=
        lintegral_move _ _ _ (ENNRealMeasurable.constant _ ENNReal.one)
    _ = _ := lintegral_congr _ fun next => ENNReal.mul_one _

/-- Metropolis–Hastings on quasi-Borel laws: propose, move with the
acceptance, and stay with the mass it rejects. -/
@[expose] noncomputable def metropolisHastings (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) : Hom space (object space) :=
  acceptReject proposal accept (rejectedMass proposal accept)

/-- The Metropolis acceptance of a flux on pairs of states: the uniform mass of
the event `u · F(x, y) < F(y, x)`, which is `involutiveAccept` at the swap. -/
@[expose] noncomputable def hastingsAccept (flux : Hom (Space.product space space) weightSpace) :
    Hom (Space.product space space) weightSpace where
  toFun := fun pair =>
    Probability.Inference.involutiveAccept (fun pair => (pair.2, pair.1))
      (fun pair => ENNReal.toReal (flux pair)) pair
  map_random := by
    intro random accepted
    exact ((Probability.Inference.metropolisAccept_measurable
      (weight := fun value : ENNReal => ENNReal.toReal value)
      Probability.Measure.Real.toReal_measurable).comp
        (Measure.Space.pair_measurable (flux.map_random accepted)
          (flux.map_random ((Space.swap space space).map_random accepted)))).measurableMap

/-- The Metropolis acceptance balances a finite flux: the accepted flow from one
state to another is the accepted flow back. -/
theorem hastingsAccept_balanced (flux : Hom (Space.product space space) weightSpace)
    (finite : ∀ pair, ENNReal.ofReal (ENNReal.toReal (flux pair)) = flux pair)
    (first second : space.Carrier) :
    ENNReal.mul (flux (first, second)) (hastingsAccept flux (first, second)) =
      ENNReal.mul (flux (second, first)) (hastingsAccept flux (second, first)) := by
  have balance := Probability.Inference.involutiveAccept_balanced
    (fun pair : space.Carrier × space.Carrier => (pair.2, pair.1)) (fun _ => rfl)
    (fun pair => ENNReal.toReal (flux pair)) (first, second)
  dsimp only at balance
  rw [finite, finite] at balance
  exact balance

/-- The Metropolis acceptance is one at a pair whose flux is at most the
reverse flux, when the reverse flux is positive. -/
theorem hastingsAccept_eq_one (flux : Hom (Space.product space space) weightSpace)
    (pair : (Space.product space space).Carrier)
    (below : Probability.Real.Construction.Dedekind.le (ENNReal.toReal (flux pair)) (ENNReal.toReal (flux (pair.2, pair.1))))
    (positive : Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
      (ENNReal.toReal (flux (pair.2, pair.1)))) :
    hastingsAccept flux pair = ENNReal.one := by
  unfold hastingsAccept Probability.Inference.involutiveAccept
  dsimp only [Hom.apply]
  exact Probability.Inference.metropolisAccept_eq_one
    (weight := fun pair => ENNReal.toReal (flux pair)) (pair := (pair, (pair.2, pair.1))) below
    positive

/-- An accept-reject law at a state, read through a measurable map, is the
Metropolis–Hastings kernel at the state's reading: the proposal and the
acceptance read through the same map, and the stay's weight is the mass the
acceptance rejects. -/
theorem acceptReject_map (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (rejected : Hom space weightSpace)
    {α : Type} {target : Measure.Space α} (read : space.Carrier → α)
    (readMeasurable : MeasurableMap space.toMeasurable target read)
    (kernel : Kernel target target) (kernelFinite : Kernel.IsSFinite kernel)
    (acceptance : α × α → ENNReal)
    (acceptanceMeasurable : ENNRealMeasurable (Measure.Space.product target target) acceptance)
    (point : space.Carrier)
    (proposes : kernel (read point) = (proposal point).val.map read readMeasurable)
    (accepts : ∀ next, accept (point, next) = acceptance (read point, read next))
    (rejects : rejected point =
      lintegral (proposal point).val fun next => ENNReal.sub ENNReal.one (accept (point, next))) :
    (acceptReject proposal accept rejected point).val.map read readMeasurable =
      Inference.mhKernel kernel kernelFinite acceptance acceptanceMeasurable (read point) := by
  apply Measure.ext
  intro region regionMeasurable
  have testMeasurable : ENNRealMeasurable target
      (ennrealIndicator region fun _ => ENNReal.one) :=
    ENNRealMeasurable.indicator @regionMeasurable (ENNRealMeasurable.constant _ _)
  have acceptAt : ENNRealMeasurable space.toMeasurable fun next => accept (point, next) :=
    weight_measurable (Hom.comp accept (Space.pairLeft space space point))
  have acceptanceAt : ENNRealMeasurable target fun proposed =>
      acceptance (read point, proposed) :=
    acceptanceMeasurable.comp (Measure.Space.pair_measurable
      (MeasurableMap.constant _ target (read point)) (MeasurableMap.identity target))
  rw [apply_eq_lintegral_indicator _ @regionMeasurable,
    apply_eq_lintegral_indicator _ @regionMeasurable,
    lintegral_map _ _ _ testMeasurable,
    lintegral_acceptReject _ _ _ _ (testMeasurable.comp readMeasurable),
    Inference.lintegral_mhKernel _ _ _ _ _ testMeasurable, proposes,
    lintegral_map _ _ _ (ENNRealMeasurable.add
      (ENNRealMeasurable.mul acceptanceAt testMeasurable)
      (ENNRealMeasurable.mul
        (ENNRealMeasurable.sub (ENNRealMeasurable.constant _ ENNReal.one) acceptanceAt)
        (ENNRealMeasurable.constant _ _))),
    rejects]
  simp only [← accepts]
  rw [lintegral_add _ (ENNRealMeasurable.mul acceptAt (testMeasurable.comp readMeasurable))
      (ENNRealMeasurable.mul
        (ENNRealMeasurable.sub (ENNRealMeasurable.constant _ ENNReal.one) acceptAt)
        (ENNRealMeasurable.constant _ _)),
    ENNReal.mul_comm (lintegral _ _),
    ← lintegral_smul _ _
      (ENNRealMeasurable.sub (ENNRealMeasurable.constant _ ENNReal.one) acceptAt)]
  apply congrArg
  apply lintegral_congr
  intro next
  exact ENNReal.mul_comm _ _

/-- Metropolis–Hastings on laws, read through a measurable map, is the
Metropolis–Hastings kernel at the state's reading. -/
theorem metropolisHastings_map (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace)
    {α : Type} {target : Measure.Space α} (read : space.Carrier → α)
    (readMeasurable : MeasurableMap space.toMeasurable target read)
    (kernel : Kernel target target) (kernelFinite : Kernel.IsSFinite kernel)
    (acceptance : α × α → ENNReal)
    (acceptanceMeasurable : ENNRealMeasurable (Measure.Space.product target target) acceptance)
    (point : space.Carrier)
    (proposes : kernel (read point) = (proposal point).val.map read readMeasurable)
    (accepts : ∀ next, accept (point, next) = acceptance (read point, read next)) :
    (metropolisHastings proposal accept point).val.map read readMeasurable =
      Inference.mhKernel kernel kernelFinite acceptance acceptanceMeasurable (read point) :=
  acceptReject_map proposal accept _ read readMeasurable kernel kernelFinite acceptance
    acceptanceMeasurable point proposes accepts (rejectedMass_apply proposal accept point)

/-- Metropolis–Hastings is a probability at a state where the proposal is one
and the acceptance is at most one. -/
theorem metropolisHastings_isProbability (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (point : space.Carrier)
    (markov : Measure.IsProbability (proposal point).val)
    (bounded : ∀ next, ENNReal.le (accept (point, next)) ENNReal.one) :
    Measure.IsProbability (metropolisHastings proposal accept point).val := by
  have acceptAt : ENNRealMeasurable space.toMeasurable fun next => accept (point, next) :=
    weight_measurable (Hom.comp accept (Space.pairLeft space space point))
  constructor
  calc (metropolisHastings proposal accept point).val Set.univ
      = lintegral (metropolisHastings proposal accept point).val (fun _ => ENNReal.one) := by
        rw [lintegral_const, ENNReal.one_mul]
    _ = ENNReal.add
          (lintegral (proposal point).val fun next =>
            ENNReal.mul (accept (point, next)) ENNReal.one)
          (ENNReal.mul (rejectedMass proposal accept point) ENNReal.one) :=
        lintegral_acceptReject _ _ _ _ (ENNRealMeasurable.constant _ ENNReal.one)
    _ = lintegral (proposal point).val (fun _ => ENNReal.one) := by
        rw [rejectedMass_apply, ENNReal.mul_one, ENNReal.add_comm,
          ← lintegral_add _
            (ENNRealMeasurable.sub (ENNRealMeasurable.constant _ ENNReal.one) acceptAt)
            (ENNRealMeasurable.mul acceptAt (ENNRealMeasurable.constant _ ENNReal.one))]
        apply lintegral_congr
        intro next
        rw [ENNReal.mul_one]
        exact ENNReal.sub_add_cancel (bounded next)
    _ = ENNReal.one := by
        rw [lintegral_const, ENNReal.one_mul]
        exact markov.univ_eq_one

/-- A law with a symmetric accepted flux is invariant under Metropolis–Hastings
with a Markov proposal and an acceptance at most one. -/
theorem metropolisHastings_invariant (law : Law space) (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace)
    (symmetric : map (Space.swap space space) (weight accept (joint law proposal)) =
      weight accept (joint law proposal))
    (markov : ∀ point, Measure.IsProbability (proposal point).val)
    (bounded : ∀ pair, ENNReal.le (accept pair) ENNReal.one) :
    bind law (metropolisHastings proposal accept) = law :=
  acceptReject_invariant law proposal accept _ symmetric fun point =>
    metropolisHastings_isProbability proposal accept point (markov point)
      fun next => bounded (point, next)

/-- A reference weighted by a target density is invariant under
Metropolis–Hastings whose proposal has a density against the reference and
whose acceptance balances the flux density. -/
theorem metropolisHastings_invariant_of_density (reference : Law space)
    (target : Hom space weightSpace) (density : Hom (Space.product space space) weightSpace)
    (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace)
    (represents : ∀ point, proposal point =
      weight (Hom.comp density (Space.pairLeft space space point)) reference)
    (balanced : ∀ first second,
      ENNReal.mul (fluxDensity target density (first, second)) (accept (first, second)) =
        ENNReal.mul (fluxDensity target density (second, first)) (accept (second, first)))
    (markov : ∀ point, Measure.IsProbability (proposal point).val)
    (bounded : ∀ pair, ENNReal.le (accept pair) ENNReal.one) :
    bind (weight target reference) (metropolisHastings proposal accept) =
      weight target reference :=
  metropolisHastings_invariant _ proposal accept
    (symmetric_of_density reference target density proposal accept represents balanced)
    markov bounded

end

end Probability.QuasiBorel.SFinite
