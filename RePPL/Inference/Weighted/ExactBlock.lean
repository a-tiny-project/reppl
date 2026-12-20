module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Measurable
public import RePPL.Inference.Exact.Blocks.Normalized
public import RePPL.Inference.Exact.Normalized.Law
public import Probability.Inference.FiniteBlock
public import RePPL.Inference.Weighted.Compose
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.Cells.BindRule
public import RePPL.Inference.Exact.Integral.Kernel
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Presentation
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.FirstOrder.Buildable
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public meta import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim
meta import RePPL.Inference.Core.Rules

@[expose] public section

/-! Exact finite blocks in an open context, as properly weighted samplers.

A hybrid algorithm fills a Monte Carlo hole with exact inference. The hole is
open: a PClean row's discrete choices depend on the entities drawn before it,
so the exact block's mass is a function of those earlier choices. This
template delivers, for a block in context `Γ`, Church code in `Γ` that draws
from the normalized block and returns its mass as the weight.

The template has two premises, each a request about the block itself:

- `block.mass`: a mass answer, the integral of the constant one. Its
  exhibit is a pure Church value in `Γ`, the block's mass as a function of
  the context.
- `block.sampler`: an answer to `normalizedRequest`. Its exhibit is
  probability code in `Γ` that equals the normalized block wherever the block
  is normalizable, and is some probability measure elsewhere.

The body pairs the sampler's draw with the mass value. Its contract is
Probability's `normalized_properlyWeighted`, applied at every parameter. The body
never reads the block's source, so any producer of the two premises serves:
exact enumeration, a knowledge-compiled circuit, or a conjugate formula.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.ExactBlock

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.FirstOrder.Buildable Ch.Carrier.Space Exact.Plan Exact.Requests Exact.Encoded Probability.Measure Probability.Real Probability.Inference
open RePPL.Inference.Weighted.Compose

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap parameters environment.space encode}
  {encoding : Encoding parameters environment}

/-- The template body: bind the mass once, draw from the sampler at that mass,
and return the draw with it.

`mass` is a nonnegative-real value expression in the original free-variable
context. `sampler` is probability code with one additional nonnegative-real variable holding the
evaluated mass. The output is the sampled value paired with that same mass.
This definition constructs syntax only: normalization and proper weighting
are proved by `exactBlock` from answers certifying its two inputs. -/
def blockCode {ty : Ty} (mass : context ⊢ ℝ≥0) (sampler : (context, ℝ≥0) ⊢ Prob ty) :
    context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let total := mass
    let outcome ← sampler
    return (outcome, total)

/-- The body read first-order from the mass value and the sampler's reading.

`ChurchValue` supplies a pure measurable mass expression. `samplerMeaning`
certifies a safe interpretation of the sampler on first-order data, including
the extra mass variable. These suffice to interpret `blockCode` as a kernel
from the original environments to pairs of an outcome and nonnegative weight.
No premise here says that the mass is a source program's total or that the
sampler draws from its normalization. -/
@[trust_claim] theorem blockCodeFirstOrder {ty : Ty} {result : FirstOrder ty}
    (mass : ChurchValue environment (.real .nonneg)) {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) environment) result sampler) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.product result (.real .nonneg))
      (blockCode mass.value sampler) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret mass.evidence.pure :
      Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (FirstOrder.real .nonneg)
        (.ret mass.value)).bind
    (samplerMeaning.bind (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩)))

/-- The body read from its sampler's reading has the sampler's law at the mass,
with the mass attached.

For any free-variable `input`, the output kernel is the sampler's kernel
at the evaluated mass and that input, with the same mass attached to every
outcome. `map` is the pushforward of a measure under this pairing function.
`mass` must be a pure measurable `ChurchValue`, and `samplerMeaning` must give
the sampler a safe first-order interpretation. This identifies the body law
before any hypothesis about normalization or weighting is imposed. -/
@[trust_claim] theorem blockCode_delivers {ty : Ty} {result : FirstOrder ty}
    (mass : ChurchValue environment (.real .nonneg)) {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) environment) result sampler)
    (input : Env base context) :
    (blockCodeFirstOrder mass samplerMeaning).kernel input =
      (samplerMeaning.kernel (mass.eval input, input)).map (fun value => (value, mass.eval input))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant result.space (FirstOrder.real .nonneg).space
            (mass.eval input))) := by
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply
      (FirstOrder.real .nonneg) (blockCodeFirstOrder mass samplerMeaning)
      (samplerMeaning.bind (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
        (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩)))
      input).trans
    ?_
  have massLaw := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
    mass.evidence.pure
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret mass.evidence.pure :
      Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (FirstOrder.real .nonneg)
        (.ret mass.value))
    input
  rw [massLaw, Measure.dirac_bind, Kernel.precomp_apply]
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret result
      (value := (.pair (.var .head) (.var (.tail .head)) : Val (ty :: (.real .nonneg) :: context)
        (.product ty (.real .nonneg))))
      (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩)
      (samplerMeaning.bind (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
        (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩)) :
        Meaning.Safe.FirstOrder.FirstOrderInterpretation
          (FirstOrderContext.cons (.real .nonneg) environment) (.product result (.real .nonneg))
          (.bind sampler (.ret (.pair (.var .head) (.var (.tail .head))))))
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
        (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩))
      (mass.eval input, input) (by
        simp only [phrase_eval, Var.get]
        exact Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant result.space (FirstOrder.real .nonneg).space
            (mass.eval input)))).trans ?_
  simp only [phrase_eval, Var.get]

/-- Bind a shared runtime preparation once before the mass and sampler.
The shared value can contain a table and its total, so both premises read the
same enumeration rather than independently rebuilding it. -/
def sharedBlockCode {bound ty : Ty} (shared : context ⊢ bound)
    (mass : Val (bound :: context) (.real .nonneg))
    (sampler : Code ((.real .nonneg) :: bound :: context) .prob ty) : context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let prepared := shared
    blockCode mass sampler

/-- The shared wrapper's interpretation follows from the ordinary block body. -/
theorem sharedBlockCodeFirstOrder {bound ty : Ty} {boundType : FirstOrder bound}
    {result : FirstOrder ty} (shared : ChurchValue environment boundType)
    (mass : ChurchValue (FirstOrderContext.cons boundType environment) (.real .nonneg))
    {sampler : Code ((.real .nonneg) :: bound :: context) .prob ty}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons boundType environment)) result
      sampler) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.product result (.real .nonneg))
      (sharedBlockCode shared.value mass.value sampler) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := boundType) shared.evidence.pure).bind
    (blockCodeFirstOrder mass samplerMeaning)

/-- The body sees the preparation's evaluated value once, alongside its input. -/
theorem sharedBlockCode_kernel {bound ty : Ty} {boundType : FirstOrder bound}
    {result : FirstOrder ty} (shared : ChurchValue environment boundType)
    (mass : ChurchValue (FirstOrderContext.cons boundType environment) (.real .nonneg))
    {sampler : Code ((.real .nonneg) :: bound :: context) .prob ty}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons boundType environment)) result
      sampler)
    (input : Env base context) :
    (sharedBlockCodeFirstOrder shared mass samplerMeaning).kernel input =
      (blockCodeFirstOrder mass samplerMeaning).kernel (shared.eval input, input) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_point boundType
    (sharedBlockCodeFirstOrder shared mass samplerMeaning)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret shared.evidence.pure)
    (blockCodeFirstOrder mass samplerMeaning)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval shared.evidence.pure _ input)

/-- Exact-block composition rule for `WeightedSampler block`: binds the block's
exact total mass `z` once, draws from the conditional normalized sampler at `z`,
and returns `(x, z)`. Because zero-mass inputs return weight zero, any `Prob`
fallback law at `z = 0` remains properly weighted for `block`'s unnormalized
`Measure` law.

Produces two subrequest obligations (a `Mass block` answer and a
`NormalizedSampler block` answer), plus a `FirstOrder ty` carrier witness
(inferred by default). Discharges proper weighting at every encoded parameter
without asking for separate safety evidence on `block`.

Surface usage inside `request s : WeightedSampler model := by`:
`apply_rule exactBlock` (or `apply_rule exactBlock (mass := ...) (sampler := ...)`). -/
@[api rules, explicit_cut] def exactBlock {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (mass : Exact.Encoded.MassAnswer parameters environment block encoding)
    (sampler : Encoded.NormalizedAnswer parameters environment block encoding)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment block
      encoding where
  exhibit := blockCode mass.exhibit.value sampler.exhibit
  holds := by
    refine (Weighted.Law.toLaw (e := environment) (o := result)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    let sampler := Law.toKernel result sampler
    let mass := Exact.Integral.Kernel.massToKernel (e := environment) result mass
    let blockMeaning := law_meaning mass
    let weakenedMeaning := law_meaning
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) sampler
    obtain ⟨samplerKernel, satisfies, samplerMeaning, samplerLaw⟩ := law_holds_target
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) sampler
    rw [law_target_reading
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) sampler weakenedMeaning] at satisfies
    subst samplerLaw
    refine law_view_of blockMeaning
      ⟨((blockCodeFirstOrder mass.exhibit samplerMeaning).kernel).precomp encoding.encode
          encoding.measurable,
        ?_, blockCodeFirstOrder mass.exhibit samplerMeaning, rfl⟩
    intro parameter
    let input := encoding.encode parameter
    let normalizer := mass.exhibit.eval input
    have weakened : weakenedMeaning.kernel (normalizer, input) = blockMeaning.kernel input := by
      refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply
          (contextMap := Renaming.weaken (.real .nonneg)) weakenedMeaning blockMeaning
          (normalizer, input)).trans
        ?_
      rw [Renaming.eval_weaken]
    have total : blockMeaning.kernel input Set.univ = ENNReal.finite normalizer := by
      have integral := mass.satisfaction parameter
      rw [law_target_reading_apply mass blockMeaning parameter, lintegral_const,
        ENNReal.one_mul] at integral
      exact integral.trans (mass.realization parameter).symm
    have conditional : ∀ nonzero : normalizer ≠ NNReal.zero,
        samplerMeaning.kernel (normalizer, input) =
          Measure.normalize (blockMeaning.kernel input)
            (Measure.IsNormalizable.of_finite_mass total nonzero) := by
      intro nonzero
      have law := satisfies (parameter, normalizer)
        ((congrArg (fun measure => measure Set.univ) weakened).trans total)
        (weakened ▸ Measure.IsNormalizable.of_finite_mass total nonzero)
      refine law.trans ?_
      exact Measure.normalize_congr weakened _ _
    change ProperlyWeighted (blockMeaning.kernel input)
      (((blockCodeFirstOrder mass.exhibit samplerMeaning).kernel) input)
    rw [blockCode_delivers mass.exhibit samplerMeaning input]
    exact normalized_properlyWeighted (samplerMeaning.kernel_isProbability (normalizer, input))
      normalizer total conditional

export RePPL.Inference.Weighted.Cells.BindRule (weightedBind)

/-- A properly weighted answer for a step, followed by a pure map of its value
in the step's context, answers the mapped bind. The exhibit is `weightedMap`,
the contract `weightedMap_properlyWeighted_at` (`Weighted/Compose.lean`),
and the map's measurability closes by computation when the map is buildable. A
chain of blocks returns only its last draw; this is how it returns a record of
every draw. -/
noncomputable def weightedMapAnswer {grade : Grade} {current result : Ty}
    {source : Code context grade current}
    (firstAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment source encoding)
    (mapping : (context, current) ⊢ result) (buildable : Buildable mapping := by rfl)
    (currentType : FirstOrder current := by first | assumption | first_order)
    (resultType : FirstOrder result := by first | assumption | first_order) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      (Code.bind source (Code.ret mapping)) encoding where
  exhibit := weightedMap firstAnswer.exhibit mapping
  holds := by
    refine (Weighted.Law.toLaw (e := environment) (o := resultType)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    let firstAnswer := Weighted.Law.toKernel currentType firstAnswer
    let delivered : ChurchValue (FirstOrderContext.cons currentType environment) resultType :=
      ⟨mapping,
        ⟨Buildable.pure resultType buildable,
          Meaning.Measurable.Evidence.valueMeasurable _ resultType mapping
            (Buildable.pure resultType buildable)⟩⟩
    obtain ⟨sourceMeaning, firstWeighted, firstSatisfies, firstMeaning, firstLaw⟩ :=
      law_view firstAnswer
    subst firstLaw
    let mapped : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment resultType
        (Code.bind source (Code.ret mapping)) :=
      sourceMeaning.bind
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret delivered.evidence.pure)
    have deliveredSafe : Meaning.Safe delivered.value Set.univ :=
      Meaning.Safe.of_pure delivered.evidence.pure _
    let reading :=
      weightedMapFirstOrder environment currentType resultType firstMeaning delivered deliveredSafe
    refine law_view_of mapped
      ⟨(reading.kernel).precomp encoding.encode encoding.measurable, fun parameter => ?_, reading,
        rfl⟩
    have twin := weightedMap_properlyWeighted_at environment currentType resultType delivered
      deliveredSafe firstMeaning (encoding.encode parameter)
      (sourceMeaning.kernel (encoding.encode parameter)) (firstSatisfies parameter)
    exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret currentType delivered.evidence.pure
      mapped (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret delivered.evidence.pure)
      (encoding.encode parameter) (mappingAt_measurable environment currentType resultType delivered
        (encoding.encode parameter))).symm ▸ twin

end RePPL.Inference.Exact.Blocks.ExactBlock

namespace RePPL.Inference.Exact.Blocks.ExactBlock

section LawQBS

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax
open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Inference.Weighted.Compose

/-- `blockCode` is safe everywhere at any QBS context and result type `ty`
(zero `FirstOrder` premises). -/
@[trust_claim] theorem blockCode_safe {ctx : Ctx} {ty : Ty} {mass : ctx ⊢ ℝ≥0}
    {sampler : (ctx, ℝ≥0) ⊢ Prob ty}
    (massSafe : Safe mass Set.univ) (samplerSafe : Safe sampler Set.univ) :
    Safe (blockCode mass sampler) Set.univ :=
  Safe.Meaning.bind_safe _ _ (Safe.ret massSafe)
    (Safe.Meaning.bind_safe _ _ samplerSafe
      (Safe.ret (Safe.pair (Safe.var .head) (Safe.var (.tail .head)))))

/-- In QBS semantics, `blockCode` draws from `sampler` at the evaluated `mass`
and pairs each outcome with `mass`, so reading through `weightedLane` scales
`sampler`'s law by `mass`. -/
@[trust_claim] theorem blockCode_weightedLane {ctx : Ctx} {ty : Ty} {mass : ctx ⊢ ℝ≥0}
    {sampler : (ctx, ℝ≥0) ⊢ Prob ty}
    (massSafe : Safe mass Set.univ) (samplerSafe : Safe sampler Set.univ)
    (safe : Safe (blockCode mass sampler) Set.univ)
    (input : (environment ctx).Carrier) :
    SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (Safe.Meaning.meaning (blockCode mass sampler) safe input))
        (SFinite.weightedLane (space ty)) =
      SFinite.scale (space ty)
        (ENNReal.finite (Safe.Meaning.meaning mass massSafe input),
          Laws.embed .prob (space ty)
            (Safe.Meaning.meaning sampler samplerSafe
              (Safe.Meaning.meaning mass massSafe input, input))) := by
  have pairSafe : Safe (Phrase.pair (Phrase.var .head) (Phrase.var (.tail .head)) :
      Val (ty :: (.real .nonneg) :: ctx) (.product ty (.real .nonneg))) Set.univ :=
    Safe.pair (Safe.var .head) (Safe.var (.tail .head))
  have innerSafe : Safe (.bind sampler (.ret (.pair (.var .head) (.var (.tail .head))))) Set.univ :=
    Safe.Meaning.bind_safe _ _ samplerSafe (Safe.ret pairSafe)
  unfold blockCode
  erw [Safe.Meaning.bind_embed_everywhere (.ret mass) _ safe (Safe.ret massSafe) innerSafe input,
    Safe.Rules.ret_everywhere_of mass (Safe.ret massSafe) massSafe input,
    Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  change SFinite.bind
      (Laws.embed .prob (space (.product ty (.real .nonneg)))
        (Safe.Meaning.meaning (.bind sampler (.ret (.pair (.var .head) (.var (.tail .head)))))
          innerSafe (Safe.Meaning.meaning mass massSafe input, input)))
      (SFinite.weightedLane (space ty)) = _
  erw [Safe.Meaning.bind_embed_everywhere sampler (.ret (.pair (.var .head) (.var (.tail .head))))
      innerSafe samplerSafe (Safe.ret pairSafe) (Safe.Meaning.meaning mass massSafe input, input),
    SFinite.bind_assoc]
  let total := Safe.Meaning.meaning mass massSafe input
  have hStep : Hom.comp (SFinite.extend (SFinite.weightedLane (space ty)))
        (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
          (Hom.comp (Safe.Meaning.meaning (.ret (.pair (.var .head) (.var (.tail .head))))
              (Safe.ret pairSafe))
            (QuasiBorel.Space.pair (Hom.identity (space ty))
              (Hom.constant (space ty) (environment (.real .nonneg :: ctx)) (total, input))))) =
      Hom.comp (SFinite.scale (space ty))
        (QuasiBorel.Space.pair (Hom.constant (space ty) SFinite.weightSpace (ENNReal.finite total))
          (SFinite.unit (space ty))) := by
    apply Hom.ext
    intro value
    change SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (Safe.Meaning.meaning (.ret (.pair (.var .head) (.var (.tail .head))))
            (Safe.ret pairSafe) (value, total, input)))
        (SFinite.weightedLane (space ty)) =
      SFinite.scale (space ty) (ENNReal.finite total, SFinite.pure (space ty) value)
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret pairSafe) pairSafe (value, total, input),
      Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind,
      Safe.Rules.pair_apply _ _ pairSafe (Safe.var .head) (Safe.var (.tail .head))
        (value, total, input),
      Safe.Values.var_apply (context := ty :: .real .nonneg :: ctx) .head (Safe.var .head)
        (value, total, input),
      Safe.Values.var_apply (context := ty :: .real .nonneg :: ctx) (.tail .head)
        (Safe.var (.tail .head)) (value, total, input)]
    rfl
  erw [hStep]
  exact (SFinite.weight_apply (Hom.constant (space ty) SFinite.weightSpace (ENNReal.finite total))
    _).symm.trans (SFinite.weight_const (ENNReal.finite total) _)

/-- Exact-block composition rule at arbitrary QBS encoding and arbitrary result
type `ty` (zero `FirstOrder` premises on context or result type). -/
@[macro_inline, trust_claim] def exactBlockAt {ctx : Ctx} {grade : Grade} {ty : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment ctx)}
    (block : Code ctx grade ty)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode block (fun _ => ENNReal.one))
    (sampler : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg))) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) block where
  exhibit := blockCode mass.exhibit.value sampler.exhibit
  holds := by
    obtain ⟨_, _, ⟨blockSafe, rfl⟩, massSat, massReal⟩ := mass.holds
    obtain ⟨_, _, ⟨weakSafe, rfl⟩, samplerSat, ⟨samplerSafe, rfl⟩⟩ := sampler.holds
    have exhibitSafe := blockCode_safe mass.exhibit.safe samplerSafe
    refine ⟨_, _, Core.Law.lawDenotation _ blockSafe, fun x => ?_, ⟨exhibitSafe, rfl⟩⟩
    let input := encode x
    let total := mass.exhibit.eval input
    show SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (Safe.Meaning.meaning (blockCode mass.exhibit.value sampler.exhibit) exhibitSafe input))
        (SFinite.weightedLane (space ty)) =
      Laws.embed grade (space ty) (Safe.Meaning.meaning block blockSafe input)
    rw [blockCode_weightedLane mass.exhibit.safe samplerSafe exhibitSafe input]
    have hMass : (Laws.embed grade (space ty)
          (Safe.Meaning.meaning block blockSafe input)).val Set.univ = ENNReal.finite total := by
      have hm := (massSat x).trans (massReal x).symm
      rw [lintegral_const, ENNReal.one_mul] at hm
      exact hm
    apply SFinite.Law.ext
    rw [SFinite.scale_val]
    change Measure.smul (ENNReal.finite total)
        ((Hom.comp (Laws.embed .prob (space ty))
          (Safe.Meaning.meaning sampler.exhibit samplerSafe) (total, encode x)).val) =
      (Laws.embed grade (space ty) (Safe.Meaning.meaning block blockSafe input)).val
    by_cases hZero : total = NNReal.zero
    · rw [hZero] at hMass ⊢
      apply Measure.ext
      intro s hs
      rw [Measure.smul_apply_measurable _ _ @hs]
      change ENNReal.mul ENNReal.zero _ = _
      rw [ENNReal.zero_mul]
      have hLe : ((Laws.embed grade (space ty)
          (Safe.Meaning.meaning block blockSafe input)).val s).le ENNReal.zero := by
        have hMono := (Laws.embed grade (space ty)
          (Safe.Meaning.meaning block blockSafe input)).val.mono (Set.subset_univ s)
        rw [hMass] at hMono
        exact hMono
      exact (ENNReal.eq_zero_of_le_zero hLe).symm
    · have ready : Measure.IsNormalizable
          (Laws.embed grade (space ty) (Safe.Meaning.meaning block blockSafe input)).val :=
        Measure.IsNormalizable.of_finite_mass hMass hZero
      have hWeak : (Hom.comp (Laws.embed grade (space ty))
            (Safe.Meaning.meaning (block.weaken (.real .nonneg)) weakSafe) (total, encode x)).val =
          (Laws.embed grade (space ty) (Safe.Meaning.meaning block blockSafe input)).val := by
        change (Laws.embed grade (space ty)
          (Safe.Meaning.meaning (block.weaken (.real .nonneg)) weakSafe (total, input))).val = _
        rw [Safe.Meaning.weaken (bound := .real .nonneg) block blockSafe weakSafe total input]
      have hNorm := (Exact.Normalized.Law.sat_normalizedAt_iff_normalize encode ty _ _).mp
        samplerSat x total
        ((congrArg (fun m => m Set.univ) hWeak).trans hMass) (hWeak ▸ ready)
      rw [hNorm, Measure.normalize_congr hWeak _ ready, ← hMass]
      exact Measure.smul_normalize _ ready

/-- Law-level weighted-map rule at arbitrary QBS encoding, intermediate type
`current`, and result type `result` (zero `FirstOrder` premises). -/
@[macro_inline, trust_claim] def weightedMapAt {ctx : Ctx} {grade : Grade} {current result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment ctx)}
    {source : Code ctx grade current}
    (firstAnswer : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode current) source)
    (mapping : (ctx, current) ⊢ result)
    (mappingSafe : Safe mapping Set.univ := by safe) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result)
      (Code.bind source (Code.ret mapping)) where
  exhibit := weightedMap firstAnswer.exhibit mapping
  holds := by
    obtain ⟨_, _, ⟨sourceSafe, rfl⟩, firstSat, ⟨samplerSafe, rfl⟩⟩ := firstAnswer.holds
    have mapValSafe := mapWeightedValue_safe mappingSafe
    have targetSafe : Safe (.bind source (.ret mapping)) Set.univ :=
      Safe.Meaning.bind_safe _ _ sourceSafe (Safe.ret mappingSafe)
    have exhibitSafe : Safe (weightedMap firstAnswer.exhibit mapping) Set.univ :=
      Safe.Meaning.bind_safe _ _ samplerSafe (Safe.ret mapValSafe)
    refine ⟨_, _, Core.Law.lawDenotation _ targetSafe, fun x => ?_, ⟨exhibitSafe, rfl⟩⟩
    let input := encode x
    show SFinite.bind
        (Laws.embed .prob (space (.product result (.real .nonneg)))
          (Safe.Meaning.meaning (weightedMap firstAnswer.exhibit mapping) exhibitSafe input))
        (SFinite.weightedLane (space result)) =
      Laws.embed (Grade.join grade .prob) (space result)
        (Safe.Meaning.meaning (.bind source (.ret mapping)) targetSafe input)
    unfold weightedMap
    erw [Safe.Meaning.bind_embed_everywhere firstAnswer.exhibit (.ret (mapWeightedValue mapping))
        exhibitSafe samplerSafe (Safe.ret mapValSafe) input,
      Safe.Meaning.bind_embed_everywhere source (.ret mapping) targetSafe sourceSafe
        (Safe.ret mappingSafe) input,
      SFinite.bind_assoc, ← firstSat x, SFinite.bind_assoc]
    refine congrArg (SFinite.bind _) (Hom.ext fun draw => ?_)
    change SFinite.bind
        (Laws.embed .prob (space (.product result (.real .nonneg)))
          (Safe.Meaning.meaning (.ret (mapWeightedValue mapping)) (Safe.ret mapValSafe)
            (draw, input)))
        (SFinite.weightedLane (space result)) =
      SFinite.bind (SFinite.weightedLane (space current) draw) _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret mapValSafe) mapValSafe (draw, input),
      Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    have hPair : Safe.Meaning.meaning (mapWeightedValue mapping) mapValSafe (draw, input) =
        (Safe.Meaning.meaning mapping mappingSafe (draw.1, input), draw.2) := by
      unfold mapWeightedValue
      rw [Safe.Rules.pair_apply _ _ mapValSafe
          (Safe.subst mapping Exact.Weighting.valueSubstitution
            Exact.Weighting.valueSubstitution_safe mappingSafe)
          (Safe.projectSecond (Safe.var .head)) (draw, input),
        Safe.Rules.projectSecond_apply _ _ (Safe.var .head) (draw, input),
        Safe.Values.var_apply (context := .product current (.real .nonneg) :: ctx) .head
          (Safe.var .head) (draw, input)]
      refine Prod.ext ?_ rfl
      refine Safe.Meaning.subst_at mapping mappingSafe Exact.Weighting.valueSubstitution
        Exact.Weighting.valueSubstitution_safe _
        (draw, input) (draw.1, input) ?_
      intro _ boundVar
      cases boundVar with
      | head =>
          change (Safe.Meaning.meaning
            (.projectFirst (.var (.head : Var (.product current (.real .nonneg) :: ctx)
              (.product current (.real .nonneg)))))
            (Safe.projectFirst (Safe.var .head))).apply (draw, input) = _
          rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) (draw, input),
            Safe.Values.var_apply (context := .product current (.real .nonneg) :: ctx) .head
              (Safe.var .head) (draw, input)]
          rfl
      | tail inner =>
          change (Safe.Meaning.meaning
            (.var (.tail inner : Var (.product current (.real .nonneg) :: ctx) _))
            (Safe.var (.tail inner))).apply (draw, input) = _
          exact Safe.Values.var_apply (context := .product current (.real .nonneg) :: ctx)
            (.tail inner) (Safe.var (.tail inner)) (draw, input)
    rw [hPair]
    change SFinite.scale (space result)
        (ENNReal.finite draw.2,
          SFinite.pure (space result) (Safe.Meaning.meaning mapping mappingSafe (draw.1, input))) =
      SFinite.bind (SFinite.scale (space current)
        (ENNReal.finite draw.2, SFinite.pure (space current) draw.1)) _
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    change SFinite.scale (space result)
        (ENNReal.finite draw.2,
          SFinite.pure (space result) (Safe.Meaning.meaning mapping mappingSafe (draw.1, input))) =
      SFinite.scale (space result)
        (ENNReal.finite draw.2,
          Laws.embed .prob (space result)
            (Safe.Meaning.meaning (.ret mapping) (Safe.ret mappingSafe) (draw.1, input)))
    rw [Safe.Rules.ret_everywhere_of mapping (Safe.ret mappingSafe) mappingSafe (draw.1, input),
      Ch.Meaning.Space.Laws.embed_unit]

end LawQBS

end RePPL.Inference.Exact.Blocks.ExactBlock
