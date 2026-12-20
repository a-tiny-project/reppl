module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.SMC.Forms.Block
public import RePPL.Inference.MCMC.MH
public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.SMC.Population.Block
public import RePPL.Inference.SMC.Population.Filter
public import RePPL.Inference.MCMC.Invariant.Kernel
public import Probability.Inference.ExtendedTarget
import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! Block moves on a target whose last step keeps part of the state.

SMC's targets grow one step at a time: target `t + 1` is target `t` followed by
step `t`. When the step keeps part of the previous state and draws a new block
beside it, the new target is the kept part's law followed by the block's step:

    Code.keepBlock keep blockStep : (context, current) ⊢ Measure (rest × block)

reads `keep` of the current state, draws the block from `blockStep` at the kept
part, and returns both. The target `.bind π (Code.keepBlock keep blockStep)` is
then `prior ⋉ fibers`, where `prior` is `π`'s law read at `keep` and `fibers`
is the block step at each kept value. A move of the block that keeps every
fiber is absorbed by the step from every state
(`Requests.Population.Block.keepBlock_absorbs`), so it keeps the whole target,
whatever `π` is.

* `blockInvariant` is that lift. Its premise is an invariant answer for the
  block step, indexed by the kept value. Its exhibit runs that answer's kernel
  at the block with the kept part fixed (`Code.blockMove`), so it never reads
  `π`, and one answer serves every prefix.
* `mhBlock` is Metropolis–Hastings on the block: `mh` at each fiber, then
  `blockInvariant`. It asks for the block step's density at every kept
  value, and never for a density of the whole prefix.
* `keepBlockWeighted` extends a population by the keep-block step, from a
  properly weighted sampler for the block step.
* `foldMBlockPopulation` is the lift in a loop. When a `foldM` step is the
  keep-block step under its row, the target reached after each row is the
  target before it followed by that step, so a move of the block that keeps
  every fiber keeps every reached target. It is the rule for such a loop,
  answered at the law (`Requests.Population.Block.blockAt`).

The design's tracking model is the case where the state is the last two
positions and `keep` reads the latest (`Val.snd`), so that every step has the
same state type. A state that grows is the case `keep := .var .head`.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Block

open Probability.Measure

section FirstOrderSteps

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ch.Syntax.Core.Ctx} {environment : Ch.Carrier.Space.FirstOrderContext context}
  {current rest block : Ch.Syntax.Type.Ty} {currentType : Ch.Syntax.FirstOrder current}
  {restType : Ch.Syntax.FirstOrder rest} {blockType : Ch.Syntax.FirstOrder block}

/-- The keep-block step's law from its pure kept value and block law. -/
@[trust_claim] theorem keepBlockFirstOrder {keep : (context, current) ⊢ rest}
    {blockStep : (context, rest) ⊢ Measure block} (pure : Ch.Syntax.Core.Pure keep)
    (blockReading : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons restType environment) blockType blockStep) :
    FirstOrderInterpretation (Ch.Carrier.Space.FirstOrderContext.cons currentType environment)
      (.product restType blockType) (Ch.Syntax.Core.Code.keepBlock keep blockStep) := by
  let pair : Ch.Meaning.Measurable.ValueEvidence
      (Ch.Carrier.Space.FirstOrderContext.cons blockType
        (Ch.Carrier.Space.FirstOrderContext.cons restType
          (Ch.Carrier.Space.FirstOrderContext.cons currentType environment)))
      (.product restType blockType) (.pair (.var (.tail .head)) (.var .head)) :=
    ⟨_,
      Ch.Meaning.Space.ValueMeasurable.pair (Ch.Meaning.Space.ValueMeasurable.var _ (.tail .head))
        (Ch.Meaning.Space.ValueMeasurable.var _ .head)⟩
  exact (FirstOrderInterpretation.ret (o := restType) pure).bind
    ((blockReading.rename Ch.Syntax.Binding.Renaming.keepUnder
        (Ch.Carrier.Space.FirstOrderContext.cons restType
          (Ch.Carrier.Space.FirstOrderContext.cons currentType environment))).bind
      (FirstOrderInterpretation.ret pair.pure))

/-- The keep-block sampler's returned triple is pure: the kept part with the
block, then the weight. -/
@[trust_claim] theorem Code.keepBlockTriple_pure (restType : Ch.Syntax.FirstOrder rest)
    (blockType : Ch.Syntax.FirstOrder block) :
    Ch.Syntax.Core.Pure
      (.pair (.pair (.var (.tail .head)) (Ch.Syntax.Core.Val.fst (.var .head))) (Ch.Syntax.Core.Val.snd (.var .head)) :
        (context, current, rest, block × ℝ≥0) ⊢ (rest × block) × ℝ≥0) := by
  change Ch.Syntax.Core.Phrase.admitted _ = true
  simp [Ch.Syntax.Core.Phrase.admitted, Ch.Syntax.Type.Ty.total, restType.total, blockType.total]

/-- The keep-block sampler read first-order from the kept part's purity and
the block sampler's reading. It asks no measurability of the kept part. -/
@[trust_claim] theorem keepBlockSamplerFirstOrder {keep : (context, current) ⊢ rest}
    {sampler : (context, rest) ⊢ Prob (block × ℝ≥0)} (pure : Ch.Syntax.Core.Pure keep)
    (samplerMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons restType environment)
      (.product blockType (.real .nonneg)) sampler) :
    FirstOrderInterpretation (Ch.Carrier.Space.FirstOrderContext.cons currentType environment)
      (.product (.product restType blockType) (.real .nonneg))
      (Ch.Syntax.Core.Code.keepBlockSampler keep sampler) :=
  (FirstOrderInterpretation.ret pure : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons currentType environment) restType (.ret keep)).bind
    ((samplerMeaning.rename Ch.Syntax.Binding.Renaming.keepUnder
        (Ch.Carrier.Space.FirstOrderContext.cons restType
          (Ch.Carrier.Space.FirstOrderContext.cons currentType environment))).bind
      (FirstOrderInterpretation.ret (Code.keepBlockTriple_pure restType blockType)))

/-- The keep-block sampler read from its block sampler's reading: at a state, a
weighted block drawn at the kept part, with its value paired with the kept part
and its weight kept. -/
@[trust_claim] theorem keepBlockSampler_delivers {keep : (context, current) ⊢ rest}
    {sampler : (context, rest) ⊢ Prob (block × ℝ≥0)} (pure : Ch.Syntax.Core.Pure keep)
    (samplerMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons restType environment)
      (.product blockType (.real .nonneg)) sampler)
    (state : current.denote Ch.Carrier.Base.base)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    (keepBlockSamplerFirstOrder (environment := environment) (currentType := currentType)
          (restType := restType) (blockType := blockType) pure samplerMeaning).kernel
        (state, input) =
      (samplerMeaning.kernel (keep.eval Ch.Carrier.Base.base pure (state, input), input)).map
        (fun draw => ((keep.eval Ch.Carrier.Base.base pure (state, input), draw.1), draw.2))
        (Space.pair_measurable
          (MeasurableMap.comp
            (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space)
              (keep.eval Ch.Carrier.Base.base pure (state, input)))
            (Space.first_measurable _ _))
          (Space.second_measurable _ _)) := by
  have body : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons restType
        (Ch.Carrier.Space.FirstOrderContext.cons currentType environment))
      (.product (.product restType blockType) (.real .nonneg))
      (.bind (sampler.rename Ch.Syntax.Binding.Renaming.keepUnder)
        (.ret (.pair (.pair (.var (.tail .head)) (Ch.Syntax.Core.Val.fst (.var .head)))
          (Ch.Syntax.Core.Val.snd (.var .head))))) :=
    (samplerMeaning.rename Ch.Syntax.Binding.Renaming.keepUnder
        (Ch.Carrier.Space.FirstOrderContext.cons restType
          (Ch.Carrier.Space.FirstOrderContext.cons currentType environment))).bind
      (FirstOrderInterpretation.ret (Code.keepBlockTriple_pure restType blockType))
  refine (FirstOrderInterpretation.kernel_bind_apply restType (keepBlockSamplerFirstOrder
      (environment := environment) (currentType := currentType) (restType := restType)
      (blockType := blockType) pure samplerMeaning) body (state, input)).trans
    ?_
  have kept := FirstOrderInterpretation.kernel_ret_eval pure
    (FirstOrderInterpretation.ret pure : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons currentType environment) restType (.ret keep))
    (state, input)
  rw [kept, Measure.dirac_bind, Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_ret (.product blockType (.real .nonneg))
      (Code.keepBlockTriple_pure restType blockType) body
      (FirstOrderInterpretation.ret (Code.keepBlockTriple_pure restType blockType))
      (keep.eval Ch.Carrier.Base.base pure (state, input), (state, input)) (by
        simp only [phrase_eval, Ch.Syntax.Core.Var.get]
        exact Space.pair_measurable
          (MeasurableMap.comp
            (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space) _)
            (Space.first_measurable _ _))
          (Space.second_measurable _ _))).trans ?_
  have read : Ch.Syntax.Binding.Renaming.eval Ch.Carrier.Base.base
        (Ch.Syntax.Binding.Renaming.keepUnder (current := current))
        ((keep.eval Ch.Carrier.Base.base pure (state, input), (state, input)) : Ch.Syntax.Core.Env
          Ch.Carrier.Base.base (rest :: current :: context)) =
      (keep.eval Ch.Carrier.Base.base pure (state, input), input) := by
    simp only [Ch.Syntax.Binding.Renaming.keepUnder, Ch.Syntax.Binding.Renaming.eval_lift,
      Ch.Syntax.Binding.Renaming.eval_weaken]
  exact (congrArg (fun law => Measure.map law _ _)
      ((FirstOrderInterpretation.kernel_rename_apply
          (samplerMeaning.rename Ch.Syntax.Binding.Renaming.keepUnder
            (Ch.Carrier.Space.FirstOrderContext.cons restType
              (Ch.Carrier.Space.FirstOrderContext.cons currentType environment)))
          samplerMeaning (keep.eval Ch.Carrier.Base.base pure (state, input), (state, input))).trans
        (congrArg (fun environment => samplerMeaning.kernel environment) read))).trans
    (Measure.map_congr_function _ _ _
      (funext fun point => by simp only [phrase_eval, Ch.Syntax.Core.Var.get] <;> rfl))

end FirstOrderSteps

end RePPL.Inference.SMC.Block

namespace RePPL.Ch

end RePPL.Ch

namespace RePPL.Inference.SMC.Block

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {current rest block : Ty} {restType : FirstOrder rest} {blockType : FirstOrder block}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

open Ch.Meaning.Rewrite in
@[trust_claim] theorem keepBlock_inline {target : Ctx}
    (keep : Val (current :: context) rest) (blockStep : Code (rest :: context) .sfin block)
    (rename : Renaming (current :: context) target) :
    LawRefines ((Code.keepBlock keep blockStep).rename rename)
      (@Phrase.bind target block (.product rest block) .sfin .sfin
        (blockStep.call (.tabulate (Substitution.push
          (fun i => .var (rename (.tail i))) (keep.rename rename))))
        (.lift (.ret (.pair ((keep.rename rename).weaken block) (.var .head))))) := by
  have same : (((blockStep.rename (Renaming.keepUnder (current := current))).rename
          (Renaming.lift rename)).instantiate (keep.rename rename)) =
      blockStep.call (.tabulate (Substitution.push
        (fun i => .var (rename (.tail i))) (keep.rename rename))) := by
    unfold Phrase.instantiate
    rw [Phrase.subst_rename, Phrase.subst_rename, Phrase.call_eq_subst,
      Assignment.substitution_tabulate]
    congr 1
    funext ty i
    cases i <;> rfl
  rw [← same]
  refine (ret_bind_lawRefines (LawRefines.refl _) _).trans ?_
  apply bind_lift_body_lawRefines

/-! ### The fiberwise lift -/

/-- The keep-block step's first-order law at a state: the block step's own law
at the kept part, paired with the kept part. It reads the step's law through
the bind, return and renaming readings, and names no interpreter witness for
the block step. -/
@[trust_claim] theorem keepBlock_kernel {context : Ctx} {current rest block : Ty}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    {restType : FirstOrder rest} {blockType : FirstOrder block} {keep : (context, current) ⊢ rest}
    {blockStep : (context, rest) ⊢ Measure block} (pure : Pure keep)
    (blockMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons restType environment) blockType blockStep)
    (step : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product restType blockType)
      (Code.keepBlock keep blockStep))
    (state : current.denote base) (input : Env base context) :
    step.kernel (state, input) =
      (blockMeaning.kernel (keep.eval base pure (state, input), input)).map
        (fun value => (keep.eval base pure (state, input), value))
        (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space) _) := by
  let pairEvidence : ValueEvidence
      (FirstOrderContext.cons blockType
        (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment)))
      (.product restType blockType) (.pair (.var (.tail .head)) (.var .head)) :=
    ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩
  have body : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))
      (.product restType blockType)
      (.bind (blockStep.rename Renaming.keepUnder)
        (.ret (.pair (.var (.tail .head)) (.var .head)))) :=
    (blockMeaning.rename Renaming.keepUnder
        (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))).bind
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret pairEvidence.pure)
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply restType step body
      (state, input)).trans
    ?_
  have kept := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval pure
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret pure :
      Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) restType (.ret keep))
    (state, input)
  rw [kept, Measure.dirac_bind, Kernel.precomp_apply]
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret blockType
      pairEvidence.pure body
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret pairEvidence.pure)
      (keep.eval base pure (state, input), (state, input)) (by
        simp only [phrase_eval, Var.get]
        exact Kernel.pair_left_measurable (source := restType.space) (target := blockType.space)
          _)).trans ?_
  have read : Renaming.eval base (Renaming.keepUnder (current := current))
        ((keep.eval base pure (state, input), (state, input)) : Env base
          (rest :: current :: context)) = (keep.eval base pure (state, input), input) := by
    simp only [Renaming.keepUnder, Renaming.eval_lift, Renaming.eval_weaken]
  exact (congrArg (fun law => Measure.map law _ _)
      ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply
          (blockMeaning.rename Renaming.keepUnder
            (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment)))
          blockMeaning (keep.eval base pure (state, input), (state, input))).trans
        (congrArg (fun environment => blockMeaning.kernel environment) read))).trans
    (Measure.map_congr_function _ _ _
      (funext fun point => by simp only [phrase_eval, Var.get] <;> rfl))

/-- `blockInvariantAt`: a move of the block that leaves every fiber's block step
invariant leaves the keep-block target invariant, at any encoding of any types. -/
@[macro_inline] def blockInvariantAt {X : Core.Law.QSpace.{0}}
    {encode : Probability.QuasiBorel.Hom X (Types.environment context)}
    {π : context ⊢ Measure current} {keep : (context, current) ⊢ rest}
    {blockStep : (context, rest) ⊢ Measure block}
    (fiber : Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt (Weighted.Law.extendEncoding rest encode)
        block)
      blockStep)
    (prefixSafe : Meaning.Safe π Set.univ)
    (keepSafe : Meaning.Safe keep Set.univ) :
    Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode (.product rest block))
      (.bind π (Code.keepBlock keep blockStep)) :=
  SMC.Population.Block.keptAt prefixSafe keepSafe fiber

/-- `blockInvariant`: a move of the block that leaves every fiber's block step
invariant leaves the keep-block target invariant. The premise is an invariant
answer for the block step, indexed by the parameter and the kept value. The
exhibit runs its kernel at the block with the kept part fixed, and does not
read `π`. The contract is `Requests.Population.Block.keptAt`: the keep-block
step absorbs the move from every state, so `π` is asked only to be safe. -/
@[macro_inline] def blockInvariant
    {π : context ⊢ Measure current} {keep : (context, current) ⊢ rest}
    {blockStep : (context, rest) ⊢ Measure block}
    (fiber : MCMC.Request.Encoded.InvariantAnswer (Space.product source restType.space)
      (FirstOrderContext.cons restType environment) blockStep
      (Encoding.extend restType (inner := encoding)))
    (prefixSafe : Meaning.Safe π Set.univ)
    (pure : Pure keep) :
    MCMC.Request.Encoded.InvariantAnswer source environment
      (.bind π (Code.keepBlock keep blockStep)) encoding :=
  blockInvariantAt
    (MCMC.Invariant.Bind.reencode fiber (Weighted.Law.extend_covers restType encoding))
    prefixSafe (Meaning.Safe.of_pure pure _)

/-- `mhBlockAt`: Metropolis–Hastings on the latest block at the law, with the
kept part fixed, at any encoding of any state, kept, and block types. -/
@[macro_inline] def mhBlockAt {X : Core.Law.QSpace.{0}}
    {encode : Probability.QuasiBorel.Hom X (Types.environment context)}
    {C K B : Ty} {π : context ⊢ Measure C} {keep : (context, C) ⊢ K}
    {blockStep : (context, K) ⊢ Measure B}
    (proposal : (context, K, B) ⊢ Prob B)
    {reference :
      (Probability.QuasiBorel.Space.product (Types.space K) X).Carrier →
        Probability.QuasiBorel.SFinite.Law (Types.space B)}
    (targetDensity : Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding K encode) B reference)
      blockStep)
    (proposalDensity : Core.Law.LawAnswer
      (Density.Law.densityAt
        (Weighted.Law.extendEncoding B (Weighted.Law.extendEncoding K encode))
        B (fun point => reference point.2))
      proposal)
    (targetSafe : Meaning.Safe (.bind π (Code.keepBlock keep blockStep)) Set.univ)
    (proposalSafe : Meaning.Safe proposal Set.univ)
    (keepSafe : Meaning.Safe keep Set.univ) :
    Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode (.product K B))
      (.bind π (Code.keepBlock keep blockStep)) :=
  blockInvariantAt (MCMC.MH.mhAt targetDensity proposalDensity proposalSafe)
    (Meaning.Safe.bind_source targetSafe) keepSafe

/-! ### Metropolis–Hastings on the block -/

/-- Blockwise Metropolis-Hastings rule (`InvariantSampler (π >>= keepBlock keep blockStep)`):
updates only the latest block `B` while holding the kept prefix `K` fixed,
without needing a density for the earlier prefix `π`. Applies `mh` fiberwise at
every kept value `k : K` and lifts it via `blockInvariant`.

Takes explicit `proposal : (context, K, B) ⊢ Prob B` and `reference`, produces
subrequests `Density blockStep reference`, `Density proposal reference`,
`Safe` on the full target and `proposal`, and `SFinite` on `reference` (while
inferring `FirstOrder K`, `FirstOrder B`, and `Pure keep` automatically).

Surface usage inside `request k : InvariantSampler model := by` (for example as
an SMC rejuvenation kernel): `apply_rule mhBlock (proposal := ...)`. -/
@[api rules, macro_inline] def mhBlock {C K B : Ty}
    {π : context ⊢ Measure C} {keep : (context, C) ⊢ K} {blockStep : (context, K) ⊢ Measure B}
    (proposal : (context, K, B) ⊢ Prob B)
    (KType : FirstOrder K := by first_order) (BType : FirstOrder B := by first_order)
    {reference : Kernel (Space.product source KType.space) BType.space}
    (targetDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source KType.space)
      (FirstOrderContext.cons KType environment) BType .sfin blockStep reference
      (Encoding.extend KType (inner := encoding)))
    (proposalDensity : Exact.Encoded.ChurchDensityCodeAnswer
      (Space.product (Space.product source KType.space) BType.space)
      (FirstOrderContext.cons BType (FirstOrderContext.cons KType environment)) BType .prob proposal
      (reference.precomp Prod.fst (Space.first_measurable _ _))
      (Encoding.extend BType (inner := Encoding.extend KType (inner := encoding))))
    (targetMeaning : Meaning.Safe (.bind π (Code.keepBlock keep blockStep)) Set.univ)
    (proposalMeaning : Meaning.Safe proposal Set.univ)
    (referenceFinite : ∀ parameter, Measure.SFinite (reference parameter))
    (keepPure : Pure keep := by rfl) :
    MCMC.Request.Encoded.InvariantAnswer source environment
      (.bind π (Code.keepBlock keep blockStep)) encoding :=
  blockInvariant (restType := KType)
    (MCMC.MH.mh proposal targetDensity proposalDensity proposalMeaning
      (referenceFinite := ⟨referenceFinite⟩))
    (Meaning.Safe.bind_source targetMeaning) keepPure

/-! ### Extension by the keep-block step -/

/-- Keep-block lifting rule for weighted transition steps
(`WeightedStepAnswer (Code.keepBlock keep blockStep)`): computes `k := keep x`,
draws a weighted block `(b, w)` from a weighted sampler for `blockStep` at `k`,
and returns `((k, b), w)` properly weighted for the extended keep-block step.

Requires a `WeightedStepAnswer` premise for `blockStep` at every kept value
`k`, `Pure keep` (discharged by `rfl`), and `FirstOrder block` (inferred
automatically).

Surface usage: applied automatically by `derive` and as a lift under
`apply_rule importance (proposal := ...)` when extending an SMC step through a
`keepBlock` target. -/
@[api rules, macro_inline] def keepBlockWeighted
    {currentType : FirstOrder current} {keep : (context, current) ⊢ rest}
    {blockStep : (context, rest) ⊢ Measure block}
    (sampler : Templates.Encoded.WeightedStepAnswer source environment restType
      blockStep encoding)
    (keepPure : Pure keep := by rfl)
    (blockType : FirstOrder block := by first | assumption | first_order) :
    Templates.Encoded.WeightedStepAnswer source environment currentType
      (Code.keepBlock keep blockStep) encoding where
  exhibit := Code.keepBlockSampler keep sampler.exhibit
  holds := by
    refine (Weighted.Law.toLaw
      (e := FirstOrderContext.cons currentType environment) (o := .product restType blockType)
      (encode := (Encoding.extend currentType (inner := encoding)).encode)
      (measurable := (Encoding.extend currentType (inner := encoding)).measurable) ⟨_, ?_⟩).holds
    obtain ⟨blockMeaning, _, properlyWeighted, ⟨samplerMeaning, samplerLaw⟩⟩ :=
      Weighted.Law.view blockType sampler
    subst samplerLaw
    let pure := keepPure
    let pairEvidence : ValueEvidence
        (FirstOrderContext.cons blockType
          (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment)))
        (.product restType blockType) (.pair (.var (.tail .head)) (.var .head)) :=
      ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩
    let step : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) (.product restType blockType)
        (Code.keepBlock keep blockStep) :=
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := restType) pure).bind
        ((blockMeaning.rename Renaming.keepUnder
            (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))).bind
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret pairEvidence.pure))
    let weighted := keepBlockSamplerFirstOrder (environment := environment)
      (currentType := currentType) (restType := restType) (blockType := blockType) pure
      samplerMeaning
    refine law_view_of step
      ⟨(weighted.kernel).precomp (Encoding.extend currentType (inner := encoding)).encode
          (Encoding.extend currentType (inner := encoding)).measurable,
        fun parameter => ?_, ⟨weighted, rfl⟩⟩
    obtain ⟨parameter, state⟩ := parameter
    have held :=
      properlyWeighted (parameter, keep.eval base pure (state, encoding.encode parameter))
    rw [Kernel.precomp_apply, Kernel.precomp_apply] at held
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    change ProperlyWeighted (step.kernel (state, encoding.encode parameter))
      ((weighted.kernel)
        (state, encoding.encode parameter))
    have twin := keepBlockSampler_delivers (environment := environment) (currentType := currentType)
      (restType := restType) (blockType := blockType) pure samplerMeaning state
      (encoding.encode parameter)
    have moved : (weighted.kernel) (state, encoding.encode parameter) =
        ((samplerMeaning.kernel)
            (keep.eval base pure (state, encoding.encode parameter), encoding.encode parameter)).map
          (fun draw => ((keep.eval base pure (state, encoding.encode parameter), draw.1), draw.2))
          (value_map_measurable (Kernel.pair_left_measurable (source := restType.space)
            (target := blockType.space) _)) := by
      have weightMap : ∀ {τ : Ty} (point : FirstOrder τ),
          MeasurableMap (Space.product point.space (realSpace .nonneg))
            (Space.product point.space nonnegativeBorel)
            (fun draw : τ.denote base × base.Refined .nonneg => (draw.1, draw.2)) := by
        intro τ point
        change MeasurableMap (Space.product point.space (realSpace .nonneg))
          (Space.product point.space nonnegativeBorel) (fun draw => draw)

        exact MeasurableMap.identity _
      change (weighted.kernel _).map _ (weightMap (.product restType blockType)) =
        ((samplerMeaning.kernel _).map _ (weightMap blockType)).map _ _
      rw [twin]
      erw [Measure.map_comp, Measure.map_comp]
      exact MeasurableMap.identity _
    rw [keepBlock_kernel (environment := environment) (currentType := currentType) pure blockMeaning
        step,
      moved]
    exact weighted_map (Kernel.pair_left_measurable _) held

attribute [decompose keepBlock weighted] keepBlockWeighted

/-! ### Block rejuvenation in a loop -/

section Rows

variable {row : Ty} {count : Nat} [NeZero count]

/-- Law-level block rejuvenation in a loop at any encoding without first-order
carrier restrictions. -/
@[macro_inline] def foldMBlockPopulationAt {X : Core.Law.QSpace.{0}}
    {encode : Probability.QuasiBorel.Hom X (Types.environment context)}
    {initial : Code context .sfin (Ty.product rest block)}
    {keep : Val (Ty.product rest block :: row :: context) rest}
    {blockStep : Code (rest :: row :: context) .sfin block} {rows : Val context (.list row)}
    (keepSafe : Meaning.Safe keep Set.univ)
    (rowsSafe : Meaning.Safe rows Set.univ)
    (first : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode (Ty.product rest block) count) initial)
    (extend : SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row encode)
      count count (Code.keepBlock keep blockStep))
    (fiber : Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt
        (Weighted.Law.extendEncoding rest
          (Weighted.Law.extendEncoding row encode))
        block)
      blockStep)
    (resampling : SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row encode) count count
      (Phrase.ret (.var .head) :
        Code (Ty.product rest block :: row :: context) .prob (Ty.product rest block)) :=
      SMC.Population.Resample.adaptive count) :
    Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode (Ty.product rest block) count)
      (Syntax.Core.Code.foldM initial ((Code.keepBlock keep blockStep).rename Laws.swap) rows) :=
  SMC.Population.Block.blockAt (SMC.Population.Block.target_safe first)
    keepSafe rowsSafe first (SMC.Population.Step.ready resampling extend) fiber

/-- A weighted population for a loop whose step keeps part of the state and
draws a block beside it, with the block moved after each row. At each row the
population is resampled (adaptively unless `resampling` is named), every lane
is reweighted by the step's weighted sampler, and every lane's block is moved
by the invariant answer's kernel with its kept part fixed. The premise is an
invariant answer for the block step in its own context, the kept part and the
row beneath the block, so one answer serves every row and no density of a
prefix is asked. The answer is `Requests.Population.Block.blockAt`: the
step absorbs the move, whatever the loop has reached. -/
@[macro_inline, trust_claim] def foldMBlockPopulation
    {initial : Code context .sfin (Ty.product rest block)}
    {keep : Val (Ty.product rest block :: row :: context) rest}
    {blockStep : Code (rest :: row :: context) .sfin block} {rows : Val context (.list row)}
    (rowType : FirstOrder row := by first_order)
    (rowsEvidence : ValueEvidence environment (.list rowType) rows)
    (first : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      initial encoding)
    (extend : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product (Space.product source rowType.space)
        (FirstOrder.product restType blockType).space)
      (FirstOrderContext.cons (.product restType blockType)
        (FirstOrderContext.cons rowType environment))
      (Code.keepBlock keep blockStep)
      (Encoding.extend (.product restType blockType)
        (inner := Encoding.extend rowType (inner := encoding))))
    (fiber : MCMC.Request.Encoded.InvariantAnswer
      (Space.product (Space.product source rowType.space) restType.space)
      (FirstOrderContext.cons restType (FirstOrderContext.cons rowType environment))
      blockStep (Encoding.extend restType (inner := Encoding.extend rowType (inner := encoding))))
    (resampling : SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row (lawEncoding encoding.measurable)) count count
      (Phrase.ret (.var .head) :
        Code (Ty.product rest block :: row :: context) .prob (Ty.product rest block)) :=
      SMC.Population.Resample.adaptive count)
    (keepPure : Pure keep := by rfl) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (Syntax.Core.Code.foldM initial ((Code.keepBlock keep blockStep).rename Laws.swap) rows)
      encoding :=
  foldMBlockPopulationAt (Meaning.Safe.of_pure keepPure _) (Meaning.Safe.of_pure rowsEvidence.pure _)
    first
    (SMC.Population.Bind.stepAt count
      (Weighted.Law.reencode extend
        (Weighted.Law.extend_covers₂ rowType (.product restType blockType) encoding)))
    (MCMC.Invariant.Bind.reencode fiber
      (Weighted.Law.extend_covers₂ rowType restType encoding))
    resampling

end Rows

end RePPL.Inference.SMC.Block
