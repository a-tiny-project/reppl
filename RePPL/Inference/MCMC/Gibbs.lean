module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.MCMC.MH
public import RePPL.Inference.MCMC.Invariant.Kernel
public import Probability.Inference.Population.ConditionalBlock

@[expose] public section

/-! Shared specialization facts for an exact block refresh.

The reference is the supplied normalized sampler's own law at each
environment, not a fixed counting reference. A finite block with mass `z` is
`z` times that law, including a zero-mass fiber. Against this reference the
swap's two fluxes are the same constant. When that constant is positive,
the strict Uniform decision disappears at the kernel level; its endpoint
is null.

`refreshInvariant` delivers the draw from a sampler, whatever the state. Its
one algorithmic premise is that the target is its total mass times the
sampler's law; invariance is that premise (`SFinite.bind_const`). It does not
supply normalization: the caller states proportionality. A constant-flux swap
spine that leaves the target invariant gives it (`refresh_proportional`).
Both, and `normalizedDensity`, read the target and the sampler only by their
laws, at any encoding; no first-order reading of a program is used.

This prerequisite does not migrate the extended particle-Gibbs target or
replace its conditional-law contract.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Gibbs

open Probability.Measure Probability.Real Probability.Real.Construction Probability.Inference
open Probability.Measure.Real (Carrier borel)
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Inference.MCMC.Involutive RePPL.Ch.Carrier.Base RePPL.Inference.MCMC.MH RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting

variable {context : Ctx} {ty : Ty}

/-- A finite block's density against its supplied normalized sampler is its
mass. Zero mass needs no normalization and imposes no constraint on the
supplied Markov fallback. -/
theorem normalizedReference_density {β : Type} {space : Space β} {block sampler : Measure space}
    (mass : NNReal) (total : block Set.univ = ENNReal.finite mass)
    (normalized : ∀ nonzero : mass ≠ NNReal.zero,
      sampler = Measure.normalize block (Measure.IsNormalizable.of_finite_mass total nonzero)) :
    block = sampler.withDensity (fun _ => ENNReal.finite mass) := by
  rw [Measure.withDensity_const]
  exact (block_eq_smul_sampler mass total normalized).symm

private theorem constantSwapKernel_refresh {β : Type} (space : Space β)
    (auxiliary : Kernel space space) (finite : Kernel.IsSFinite auxiliary) (sampler : Measure space)
    (law : ∀ current, auxiliary current = sampler) (involution : β × β → β × β)
    (involutionMeasurable : MeasurableMap (Space.product space space) (Space.product space space)
      involution)
    (swap : ∀ point, involution point = Prod.swap point) (density : β × β → Carrier)
    (densityMeasurable : MeasurableMap (Space.product space space) borel density) (flux : Carrier)
    (constant : ∀ point, density point = flux) (positive : Dedekind.lt Dedekind.zero flux) :
    involutiveKernel auxiliary finite involution involutionMeasurable
        (involutiveAccept involution density)
        (involutiveAccept_measurable _ involutionMeasurable densityMeasurable) =
      Kernel.const space sampler := by
  apply Kernel.ext
  intro current
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro function functionMeasurable
  rw [lintegral_involutiveKernel _ _ _ _ _ _ current functionMeasurable, law current]
  apply lintegral_congr
  intro drawn
  have accepted : involutiveAccept involution density (current, drawn) = ENNReal.one := by
    apply metropolisAccept_eq_one
    · change Dedekind.le (density (current, drawn)) (density (involution (current, drawn)))
      rw [constant, constant]
      exact Dedekind.le_refl flux
    · change Dedekind.lt Dedekind.zero (density (involution (current, drawn)))
      rw [constant]
      exact positive
  simp only [accepted, swap, ENNReal.one_mul, ENNReal.sub_self, ENNReal.zero_mul, ENNReal.add_zero]
  rfl

/-- An independent draw with a positive constant swap flux always refreshes
at the kernel level. Its strict Uniform endpoint remains a null event. -/
theorem constantFluxKernel_refresh {β : Type} (space : Space β) (auxiliary : Kernel space space)
    (finite : Kernel.IsSFinite auxiliary) (sampler : Measure space)
    (law : ∀ current, auxiliary current = sampler) (flux : Carrier)
    (positive : Dedekind.lt Dedekind.zero flux) :
    involutiveKernel auxiliary finite Prod.swap (Space.swap_measurable space space)
        (involutiveAccept Prod.swap (fun _ => flux))
        (involutiveAccept_measurable _ (Space.swap_measurable space space)
          (MeasurableMap.constant _ borel flux)) = Kernel.const space sampler :=
  constantSwapKernel_refresh space auxiliary finite sampler law Prod.swap
    (Space.swap_measurable space space) (fun _ => rfl) (fun _ => flux)
    (MeasurableMap.constant _ borel flux) flux (fun _ => rfl) positive

/-- The realized strict Uniform step has the unconditional draw's law.
No equality of the accept/reject Boolean is asserted at the endpoint. -/
theorem positiveConstantFlux_refresh {β : Type} (space : Space β) (sampler : Measure space)
    (finite : Measure.SFinite sampler) (flux : Carrier)
    (positive : Dedekind.lt Dedekind.zero flux) :
    realizedInvolutiveStep (Kernel.const space sampler) (Kernel.IsSFinite.const space finite)
        Prod.swap (Space.swap_measurable space space) (fun _ => flux)
        (MeasurableMap.constant _ borel flux) = Kernel.const space sampler := by
  rw [involutive_step_law]
  exact constantFluxKernel_refresh space _ _ sampler (fun _ => rfl) flux positive

/-! ### Refresh at the law -/

section Law

open Probability.QuasiBorel
open Ch.Meaning.Space.Types (space)
open Ch.Meaning.Space.Monad
open Ch.Meaning.Safe.Meaning (meaning)
open MCMC.Invariant.Law (sectionLaw invariantAt)
open Density.Law (densityCodeAt sectionWeight)

variable {X : Core.Law.QSpace.{0}} {encode : Hom X (Ch.Meaning.Space.Types.environment context)}

/-- A sampler's law at each environment. -/
noncomputable def samplerLaw {sampler : context ⊢ Prob ty} (safe : Meaning.Safe sampler Set.univ) :
    Hom (Ch.Meaning.Space.Types.environment context) (SFinite.object (space ty)) :=
  Hom.comp (Laws.embed .prob (space ty)) (meaning sampler safe)

/-- A sampler beneath the state ignores the state: its section is the constant
sampler law. -/
theorem weakened_sectionLaw {sampler : context ⊢ Prob ty} (safe : Meaning.Safe sampler Set.univ)
    (weakened : Meaning.Safe (sampler.weaken ty) Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed .prob (space ty)) (meaning (sampler.weaken ty) weakened))
        input =
      Hom.constant (space ty) (SFinite.object (space ty)) (samplerLaw safe input) :=
  Hom.ext fun point =>
    congrArg (Laws.embed .prob (space ty)) (Ch.Meaning.Safe.Meaning.weaken sampler safe weakened
      point input)

/-- A mass beneath the state, returned, is the Dirac law at the mass. -/
theorem massCode_meaning (mass : Val context (.real .nonneg)) (massSafe : Meaning.Safe mass Set.univ)
    (safe : Meaning.Safe (.ret (mass.weaken ty) : (context, ty) ⊢ Prob ℝ≥0) Set.univ)
    (point : (space ty).Carrier) (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    meaning (.ret (mass.weaken ty) : (context, ty) ⊢ Prob ℝ≥0) safe (point, input) =
      Laws.unit .prob (space (.real .nonneg)) (meaning mass massSafe input) :=
  (Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ (Meaning.Safe.rename _ (Renaming.weaken ty) massSafe)
      _).trans
    (congrArg (Laws.unit .prob (space (.real .nonneg)))
      (Ch.Meaning.Safe.Meaning.weaken mass massSafe _ point input))

/-- The returned unit literal is the Dirac law at one. -/
theorem oneCode_meaning {scope : Ctx}
    (safe : Meaning.Safe (.ret (.rat .nonneg ⟨1, rfl⟩) : Code scope .prob (.real .nonneg)) Set.univ)
    (input : (Ch.Meaning.Space.Types.environment scope).Carrier) :
    meaning (.ret (.rat .nonneg ⟨1, rfl⟩) : Code scope .prob (.real .nonneg)) safe input =
      Laws.unit .prob (space (.real .nonneg)) NNReal.one :=
  (Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ (Meaning.Safe.literal _ _) _).trans
    (congrArg (Laws.unit .prob (space (.real .nonneg))) (by
      apply NNReal.ext
      rw [Ch.Meaning.Safe.Rules.literal_apply, NNReal.toReal_one]
      exact Dedekind.ofRat_one))

/-- At a positive mass the constant-flux swap spine over a sampler draws
afresh from the sampler, whatever the state: the acceptance is one at every
pair (`SFinite.hastingsAccept_eq_one`), so the step moves to the swap's image
(`SFinite.involutiveStep_accepted`), whose state is the draw. -/
theorem refreshStep_positive {sampler : context ⊢ Prob ty}
    (samplerSafe : Meaning.Safe sampler Set.univ) (mass : Val context (.real .nonneg))
    (massSafe : Meaning.Safe mass Set.univ) {program : (context, ty) ⊢ Prob ty}
    (code : program =
      involutive.body (sampler.weaken ty) Val.swap (.ret (mass.weaken ty))
        (.ret ((.rat .nonneg ⟨1, rfl⟩))))
    (stepSafe : Meaning.Safe program Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (nonzero : meaning mass massSafe input ≠ NNReal.zero) :
    sectionLaw (Hom.comp (Laws.embed .prob (space ty)) (meaning program stepSafe)) input =
      Hom.constant (space ty) (SFinite.object (space ty)) (samplerLaw samplerSafe input) := by
  subst code
  have weakSafe : Meaning.Safe (sampler.weaken ty) Set.univ :=
    Meaning.Safe.rename _ (Renaming.weaken ty) samplerSafe
  have swapSafe : Meaning.Safe (Val.swap (context := context) (ty := ty)) Set.univ := by
    unfold Val.swap
    safe
  have targetSafe : Meaning.Safe (.ret (mass.weaken ty) : (context, ty) ⊢ Prob ℝ≥0) Set.univ :=
    Meaning.Safe.ret (Meaning.Safe.rename _ (Renaming.weaken ty) massSafe)
  have oneSafe : Meaning.Safe
      (.ret (.rat .nonneg ⟨1, rfl⟩) : Code (ty :: ty :: context) .prob (.real .nonneg)) Set.univ :=
    by safe
  rw [body_sectionLaw weakSafe swapSafe targetSafe oneSafe stepSafe input
    (Hom.constant (space ty) SFinite.weightSpace (ENNReal.finite (meaning mass massSafe input)))
    (Hom.constant _ SFinite.weightSpace (ENNReal.finite NNReal.one))
    (fun point => ⟨meaning mass massSafe input, massCode_meaning mass massSafe targetSafe point input,
      rfl⟩)
    (fun _ _ => ⟨NNReal.one, oneCode_meaning oneSafe _, rfl⟩)]
  have positive : Dedekind.lt Dedekind.zero
      (ENNReal.toReal (ENNReal.mul (ENNReal.finite NNReal.one)
        (ENNReal.finite (meaning mass massSafe input)))) := by
    rw [ENNReal.finite_mul_finite, NNReal.one_mul, ENNReal.toReal_finite]
    simpa only [NNReal.lt, NNReal.le, NNReal.toReal_zero, Dedekind.lt] using
      (NNReal.zero_lt_iff_ne_zero _).mpr nonzero
  apply Hom.ext
  intro point
  have accepted : ∀ drawn, acceptance
      (Hom.constant (space ty) SFinite.weightSpace (ENNReal.finite (meaning mass massSafe input)))
      (Hom.constant _ SFinite.weightSpace (ENNReal.finite NNReal.one))
      ((point, drawn), involutionAt swapSafe input (point, drawn)) = ENNReal.one := fun _ =>
    SFinite.hastingsAccept_eq_one _ _ (Dedekind.le_refl _) positive
  rw [SFinite.involutiveStep_accepted _ _ _ point accepted,
    weakened_sectionLaw samplerSafe weakSafe input]
  have identity : Hom.comp (Space.first (space ty) (space ty))
      (Hom.comp (involutionAt swapSafe input) (Space.pairLeft (space ty) (space ty) point)) =
        Hom.identity (space ty) :=
    Hom.ext fun drawn => by
      change (meaning Val.swap swapSafe (drawn, point, input)).1 = drawn
      unfold Val.swap
      erw [Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Meaning.Safe.var _) (Meaning.Safe.var _),
        Ch.Meaning.Safe.Values.var_apply]
      rfl
  rw [identity, SFinite.map_id]
  rfl

/-- A target left invariant by the constant-flux swap spine over a sampler is
its total mass times the sampler's law. At a zero mass the target is null;
elsewhere the spine is the independent draw (`refreshStep_positive`) and
invariance under it is proportionality (`SFinite.bind_const`). -/
theorem refresh_proportional {grade : Grade} {target : Code context grade ty}
    (core : Core.Law.LawAnswer (invariantAt encode ty) target)
    {sampler : context ⊢ Prob ty} (samplerSafe : Meaning.Safe sampler Set.univ)
    (mass : Val context (.real .nonneg)) (massSafe : Meaning.Safe mass Set.univ)
    (total : ∀ x, SFinite.mass (space ty) (core.target (encode x)) =
      ENNReal.finite (meaning mass massSafe (encode x)))
    (code : core.exhibit =
      involutive.body (sampler.weaken ty) Val.swap (.ret (mass.weaken ty))
        (.ret ((.rat .nonneg ⟨1, rfl⟩))))
    (x : X.Carrier) :
    SFinite.scale (space ty)
        (SFinite.mass (space ty) (core.target (encode x)), samplerLaw samplerSafe (encode x)) =
      core.target (encode x) := by
  by_cases zero : meaning mass massSafe (encode x) = NNReal.zero
  · have null : (core.target (encode x)).val = Measure.zero _ :=
      (Measure.eq_zero_iff_univ_eq_zero _).mpr ((total x).trans (congrArg ENNReal.finite zero))
    apply SFinite.Law.ext
    rw [SFinite.scale_val, total x, zero, null]
    exact Measure.zero_smul _
  · obtain ⟨stepSafe, realizes⟩ := core.realization
    have invariant := core.satisfaction x
    change SFinite.bind (core.target (encode x)) (sectionLaw core.witness (encode x)) =
      core.target (encode x) at invariant
    rw [realizes, refreshStep_positive samplerSafe mass massSafe code stepSafe (encode x) zero,
      SFinite.bind_const] at invariant
    exact invariant

/-- Independent-refresh invariance rule (`InvariantSampler target`): draws
afresh from a normalized `Prob` program `sampler` ignoring the current state,
leaving `target`'s (possibly unnormalized) law invariant whenever `target` is
proportional to `sampler` with factor equal to `target`'s total mass at every
encoded environment.

Requires `denotation` of `target`, `samplerSafe : Safe sampler Set.univ`, and
the proportionality proof `proportional`. Operates at the law level with no
first-order carrier restriction.

Surface usage: foundation for exact Gibbs conditional updates and
`invariantRefresh`. Surface MCMC scripts usually build block updates via
`apply_rule invariantRefresh`, `apply_rule mh`, or `apply_rule sweepAt`. -/
@[api rules, macro_inline] def refreshInvariant {grade : Grade} {target : Code context grade ty}
    {prior : Core.Law.LawFamily (Ch.Meaning.Space.Types.environment context) (space ty)}
    (denotation : Core.Answer.Sem (Core.Law.churchLawSubject context grade ty) target prior)
    {sampler : context ⊢ Prob ty} (samplerSafe : Meaning.Safe sampler Set.univ)
    (proportional : ∀ x, SFinite.scale (space ty)
        (SFinite.mass (space ty) (prior (encode x)), samplerLaw samplerSafe (encode x)) =
      prior (encode x)) :
    Core.Law.LawAnswer (invariantAt encode ty) target where
  exhibit := sampler.weaken ty
  holds := ⟨prior,
    Hom.comp (Laws.embed .prob (space ty))
      (meaning (sampler.weaken ty) (Meaning.Safe.rename _ (Renaming.weaken ty) samplerSafe)),
    denotation, fun x => by
      change SFinite.bind (prior (encode x)) (sectionLaw _ (encode x)) = prior (encode x)
      rw [weakened_sectionLaw samplerSafe, SFinite.bind_const]
      exact proportional x,
    ⟨Meaning.Safe.rename _ (Renaming.weaken ty) samplerSafe, rfl⟩⟩

/-- A finite block has constant mass density against its supplied normalized
sampler's own law, at any encoding. A zero mass needs no normalization and
imposes no constraint on the sampler. -/
@[macro_inline] def normalizedDensity {grade : Grade} {target : Code context grade ty}
    {prior : Core.Law.LawFamily (Ch.Meaning.Space.Types.environment context) (space ty)}
    (denotation : Core.Answer.Sem (Core.Law.churchLawSubject context grade ty) target prior)
    {sampler : context ⊢ Prob ty} (samplerSafe : Meaning.Safe sampler Set.univ)
    (mass : Val context (.real .nonneg)) (massSafe : Meaning.Safe mass Set.univ)
    (total : ∀ x, (prior (encode x)).val Set.univ = ENNReal.finite (meaning mass massSafe (encode x)))
    (normalized : ∀ x, ∀ nonzero : meaning mass massSafe (encode x) ≠ NNReal.zero,
      (samplerLaw samplerSafe (encode x)).val =
        Measure.normalize (prior (encode x)).val
          (Measure.IsNormalizable.of_finite_mass (total x) nonzero)) :
    Core.Law.LawAnswer (densityCodeAt encode ty fun x => samplerLaw samplerSafe (encode x))
      target where
  exhibit := .ret (mass.weaken ty)
  holds := ⟨prior,
    Hom.comp SFinite.finiteWeight
      (Hom.comp (meaning mass massSafe) (Hom.comp encode (Space.second (space ty) X))),
    denotation,
    fun x => SFinite.Law.ext (by
      rw [SFinite.weight_val]
      exact normalizedReference_density _ (total x) (normalized x)),
    ⟨Meaning.Safe.ret (Meaning.Safe.rename _ (Renaming.weaken ty) massSafe), fun x value =>
      ⟨meaning mass massSafe (encode x), massCode_meaning mass massSafe _ value (encode x), rfl⟩⟩⟩

end Law

end RePPL.Inference.MCMC.Gibbs
