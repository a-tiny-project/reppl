import RePPL.Ag.Templates.MH
import RePPL.Ag.Templates.SMC
import Problib.Inference.ExtendedTarget
import RePPL.Ag.Templates.Registry

/-! Block moves on a target whose last step keeps part of the state.

SMC's targets grow one step at a time: target `t + 1` is target `t` followed by
step `t`. When the step keeps part of the previous state and draws a new block
beside it, the new target is the kept part's law followed by the block's step:

    Code.keepBlock keep blockStep : (context, current) ⊢ Measure (rest × block)

reads `keep` of the current state, draws the block from `blockStep` at the kept
part, and returns both. The target `.bind π (Code.keepBlock keep blockStep)` is
then `prior ⋉ fibers`, where `prior` is `π`'s law read at `keep` and `fibers`
is the block step at each kept value. That is the target of Problib's
`fiberwise_invariant`. A move of the block that keeps every fiber keeps the
whole target, whatever `π` is.

* `blockInvariant` is that lift. Its premise is an invariant answer for the
  block step, indexed by the kept value. Its exhibit runs that answer's kernel
  at the block with the kept part fixed (`Code.blockMove`), so it never reads
  `π`, and one answer serves every prefix.
* `mhBlock` is Metropolis–Hastings on the block: `mh` at each fiber, then
  `blockInvariant`. It asks for the block step's density at every kept
  value, and never for a density of the whole prefix.
* `keepBlockWeighted` extends a population by the keep-block step, from a
  properly weighted sampler for the block step.

The design's tracking model is the case where the state is the last two
positions and `keep` reads the latest (`Val.snd`), so that every step has the
same state type. A state that grows is the case `keep := .var .head`.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- Read a phrase over the kept part beneath the state it was kept from. The
kept part stays at the head, and the state below it is skipped. -/
def Renaming.keepUnder {context : Ctx} {current rest : Ty} :
    Renaming (rest :: context) (rest :: current :: context) :=
  Renaming.lift (Renaming.weaken current)

/-- Read a phrase over the block and the kept part beneath the pair they were
read from. -/
def Renaming.blockUnder {context : Ctx} {rest block : Ty} :
    Renaming (block :: rest :: context) (block :: rest :: Ty.product rest block :: context) :=
  Renaming.lift (Renaming.lift (Renaming.weaken (Ty.product rest block)))

/-- A step that keeps part of the state: read `keep` of the current state, draw
the block from `blockStep` at the kept part, and return the kept part with the
block. -/
def Code.keepBlock {context : Ctx} {current rest block : Ty}
    (keep : (context, current) ⊢ rest) (blockStep : (context, rest) ⊢ Measure block) :
    (context, current) ⊢ Measure (rest × block) :=
  .bind (.ret keep)
    (.bind (blockStep.rename Renaming.keepUnder) (.ret (.pair (.var (.tail .head)) (.var .head))))

/-- A move of the block with the kept part fixed: read the kept part and the
block, run `move` at the block with the kept part beneath it, and return the
kept part with the moved block. -/
def Code.blockMove {context : Ctx} {rest block : Ty} (move : (context, rest, block) ⊢ Prob block) :
    (context, rest × block) ⊢ Prob (rest × block) :=
  .bind (.ret (Val.fst (.var .head)))
    (.bind (.ret (Val.snd (.var (.tail .head))))
      (.bind (move.rename Renaming.blockUnder)
        (.ret (.pair (.var (.tail (.tail .head))) (.var .head)))))

/-- A weighted sampler for the keep-block step: read `keep` of the current
state, draw a weighted block from `sampler` at the kept part, and return the
kept part with the block, keeping the weight. -/
def Code.keepBlockSampler {context : Ctx} {current rest block : Ty}
    (keep : (context, current) ⊢ rest) (sampler : (context, rest) ⊢ Prob (block × ℝ≥0)) :
    (context, current) ⊢ Prob ((rest × block) × ℝ≥0) :=
  .bind (.ret keep)
    (.bind (sampler.rename Renaming.keepUnder)
      (.ret (.pair (.pair (.var (.tail .head)) (Val.fst (.var .head))) (Val.snd (.var .head)))))

namespace Semantics

open Problib.Measure

namespace Interpretation

variable {context : Ctx} {environment : FirstOrderContext context}

/-- An interpretation of a bind holds one of its source and one of its
continuation, at the carrier the interpretation read. -/
theorem bind_parts {first ty : Ty} {left right : Grade} {result : FirstOrder ty}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (interpretation : Interpretation environment result (.bind source continuation)) :
    ∃ firstType : FirstOrder first, Nonempty (Interpretation environment firstType source) ∧
      Nonempty (Interpretation (FirstOrderContext.cons firstType environment) result
        continuation) := by
  obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
    continuationDerivation, _⟩ := interpretation.derivation
  exact ⟨firstType, ⟨⟨sourceMeaning, sourceDerivation⟩⟩,
    ⟨⟨continuationMeaning, continuationDerivation⟩⟩⟩

/-- An interpretation of a return holds its value's evidence. -/
theorem ret_evidence {ty : Ty} {result : FirstOrder ty} {value : context ⊢ ty}
    (interpretation : Interpretation environment result (.ret value)) :
    ∃ pure : Pure value, ValueMeasurable environment result value pure := by
  obtain ⟨pure, measurable, _⟩ := interpretation.derivation
  exact ⟨pure, measurable⟩

variable (environment) {current rest block : Ty} (currentType : FirstOrder current)
  (restType : FirstOrder rest) (blockType : FirstOrder block)

/-- Interpret the keep-block step from the kept part's evidence and the block
step's interpretation. -/
noncomputable def keepBlock {keep : (context, current) ⊢ rest}
    {blockStep : (context, rest) ⊢ Measure block} {pure : Pure keep}
    (keepMeasurable :
      ValueMeasurable (FirstOrderContext.cons currentType environment) restType keep pure)
    (blockInterpretation :
      Interpretation (FirstOrderContext.cons restType environment) blockType blockStep) :
    Interpretation (FirstOrderContext.cons currentType environment) (.product restType blockType)
      (Code.keepBlock keep blockStep) :=
  (ret keep keepMeasurable).bind
    ((blockInterpretation.rename _ Renaming.keepUnder).bind
      (ret _ (ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head))
        (ValueMeasurable.var _ .head))))

/-- Interpret the block move from the move's interpretation at the block, with
the kept part beneath it. -/
noncomputable def blockMove {move : (context, rest, block) ⊢ Prob block}
    (moveInterpretation : Interpretation
      (FirstOrderContext.cons blockType (FirstOrderContext.cons restType environment)) blockType
      move) :
    Interpretation (FirstOrderContext.cons (.product restType blockType) environment)
      (.product restType blockType) (Code.blockMove move) :=
  (ret _ (ValueMeasurable.fst (leftType := restType) (rightType := blockType)
      (ValueMeasurable.var _ .head))).bind
    ((ret _ (ValueMeasurable.snd (leftType := restType) (rightType := blockType)
        (ValueMeasurable.var _ (.tail .head)))).bind
      ((moveInterpretation.rename _ Renaming.blockUnder).bind
        (ret _ (ValueMeasurable.pair (ValueMeasurable.var _ (.tail (.tail .head)))
          (ValueMeasurable.var _ .head)))))

/-- Interpret the keep-block sampler from the kept part's evidence and the
block sampler's interpretation. -/
noncomputable def keepBlockSampler {keep : (context, current) ⊢ rest}
    {sampler : (context, rest) ⊢ Prob (block × ℝ≥0)} {pure : Pure keep}
    (keepMeasurable :
      ValueMeasurable (FirstOrderContext.cons currentType environment) restType keep pure)
    (samplerInterpretation : Interpretation (FirstOrderContext.cons restType environment)
      (.product blockType .nnreal) sampler) :
    Interpretation (FirstOrderContext.cons currentType environment)
      (.product (.product restType blockType) .nnreal) (Code.keepBlockSampler keep sampler) :=
  (ret keep keepMeasurable).bind
    ((samplerInterpretation.rename _ Renaming.keepUnder).bind
      (ret _ (ValueMeasurable.pair
        (ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head))
          (ValueMeasurable.fst (leftType := blockType) (rightType := .nnreal)
            (ValueMeasurable.var _ .head)))
        (ValueMeasurable.snd (leftType := blockType) (rightType := .nnreal)
          (ValueMeasurable.var _ .head)))))

variable {environment currentType restType blockType}

/-- The block move at a pair runs the move at the block, with the kept part
beneath it, and pairs the result with the kept part. -/
theorem blockMove_apply {move : (context, rest, block) ⊢ Prob block}
    (moveInterpretation : Interpretation
      (FirstOrderContext.cons blockType (FirstOrderContext.cons restType environment)) blockType
      move)
    (kept : rest.denote base) (value : block.denote base) (input : Env base context) :
    ⟦blockMove environment restType blockType moveInterpretation⟧ ((kept, value), input) =
      (⟦moveInterpretation⟧ (value, (kept, input))).map (fun moved => (kept, moved))
        (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space) _) := by
  unfold blockMove
  refine (RePPL.Ag.Continuous.dirac_bind_apply _ _ (by rfl)).trans ?_
  refine (RePPL.Ag.Continuous.dirac_bind_apply _ _ (by rfl)).trans ?_
  refine (bind_ret_apply (moveInterpretation.rename
      (FirstOrderContext.cons blockType (FirstOrderContext.cons restType
        (FirstOrderContext.cons (.product restType blockType) environment)))
      Renaming.blockUnder) _
    (ValueMeasurable.pair (ValueMeasurable.var _ (.tail (.tail .head)))
      (ValueMeasurable.var _ .head))
    _).trans ?_
  have read : Renaming.eval base (Renaming.blockUnder (rest := rest) (block := block))
      ((value, (kept, ((kept, value), input))) :
        Env base (block :: rest :: Ty.product rest block :: context)) = (value, (kept, input)) := by
    simp only [Renaming.blockUnder, Renaming.eval_lift, Renaming.eval_weaken] <;> rfl
  exact congrArg (fun environment => Measure.map (⟦moveInterpretation⟧ environment) _ _) read

/-- The keep-block sampler at a state draws a weighted block at the kept part
and pairs its value with the kept part, keeping its weight. -/
theorem keepBlockSampler_apply {keep : (context, current) ⊢ rest}
    {sampler : (context, rest) ⊢ Prob (block × ℝ≥0)} {pure : Pure keep}
    (keepMeasurable :
      ValueMeasurable (FirstOrderContext.cons currentType environment) restType keep pure)
    (samplerInterpretation : Interpretation (FirstOrderContext.cons restType environment)
      (.product blockType .nnreal) sampler)
    (state : current.denote base) (input : Env base context) :
    ⟦keepBlockSampler environment currentType restType blockType keepMeasurable
        samplerInterpretation⟧ (state, input) =
      (⟦samplerInterpretation⟧ (keep.eval base pure (state, input), input)).map
        (fun draw => ((keep.eval base pure (state, input), draw.1), draw.2))
        (Problib.Inference.value_map_measurable
          (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space) _)) := by
  unfold keepBlockSampler
  refine (RePPL.Ag.Continuous.dirac_bind_apply (ret keep keepMeasurable) _ (by rfl)).trans ?_
  refine (bind_ret_apply (samplerInterpretation.rename
      (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))
      Renaming.keepUnder) _
    (ValueMeasurable.pair
      (ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head))
        (ValueMeasurable.fst (leftType := blockType) (rightType := .nnreal)
          (ValueMeasurable.var _ .head)))
      (ValueMeasurable.snd (leftType := blockType) (rightType := .nnreal)
        (ValueMeasurable.var _ .head)))
    _).trans ?_
  have read : Renaming.eval base (Renaming.keepUnder (current := current))
      ((keep.eval base pure (state, input), (state, input)) : Env base (rest :: current :: context)) =
      (keep.eval base pure (state, input), input) := by
    simp only [Renaming.keepUnder, Renaming.eval_lift, Renaming.eval_weaken]
  exact congrArg (fun environment => Measure.map (⟦samplerInterpretation⟧ environment) _ _) read

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {current rest block : Ty} {restType : FirstOrder rest} {blockType : FirstOrder block}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-! ### The fiberwise lift -/

/-- The keep-block step's first-order law at a state: the block step's own law
at the kept part, paired with the kept part. It reads the step's law through
the bind, return and renaming readings, and names no interpreter witness for
the block step. -/
@[trust_claim] theorem keepBlock_kernel {context : Ctx} {current rest block : Ty}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    {restType : FirstOrder rest} {blockType : FirstOrder block}
    {keep : (context, current) ⊢ rest} {blockStep : (context, rest) ⊢ Measure block}
    (pure : Pure keep)
    (blockMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons restType environment) blockType blockStep)
    (step : HigherOrder.FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (.product restType blockType) (Code.keepBlock keep blockStep))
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
  refine (HigherOrder.FirstOrderInterpretation.kernel_bind_apply restType step
    (state, input)).trans ?_
  have kept := HigherOrder.FirstOrderInterpretation.kernel_ret_eval pure
    (⟨And.left step.interpretable⟩ : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) restType (.ret keep)) (state, input)
  rw [kept, Measure.dirac_bind, Kernel.precomp_apply]
  refine (HigherOrder.FirstOrderInterpretation.kernel_bind_ret blockType pairEvidence.pure
    (⟨And.right step.interpretable⟩ : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))
      (.product restType blockType)
      (.bind (blockStep.rename Renaming.keepUnder) (.ret (.pair (.var (.tail .head)) (.var .head)))))
    (keep.eval base pure (state, input), (state, input))
    (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space) _)).trans ?_
  have read : Renaming.eval base (Renaming.keepUnder (current := current))
      ((keep.eval base pure (state, input), (state, input)) : Env base (rest :: current :: context)) =
      (keep.eval base pure (state, input), input) := by
    simp only [Renaming.keepUnder, Renaming.eval_lift, Renaming.eval_weaken]
  exact congrArg (fun law => Measure.map law _ _)
    ((HigherOrder.FirstOrderInterpretation.kernel_rename_apply
      (⟨And.left (And.right step.interpretable)⟩ : HigherOrder.FirstOrderInterpretation
        (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))
        blockType (blockStep.rename Renaming.keepUnder)) blockMeaning
      (keep.eval base pure (state, input), (state, input))).trans
      (congrArg (fun environment => blockMeaning.kernel environment) read))

/-- `blockInvariant`: a move of the block that leaves every fiber's block step
invariant leaves the keep-block target invariant. The premise is an invariant
answer for the block step, indexed by the parameter and the kept value. The
exhibit runs its kernel at the block with the kept part fixed, and does not
read `π`. The contract is Problib's `fiberwise_invariant`: the target is `π`'s
law read at `keep`, followed by the block step. -/
@[macro_inline] def blockInvariant {π : context ⊢ Measure current}
    {keep : (context, current) ⊢ rest} {blockStep : (context, rest) ⊢ Measure block}
    (fiber : Encoded.ChurchInvariantAnswer (Space.product source restType.space)
      (FirstOrderContext.cons restType environment) blockType blockStep
        (Encoding.extend restType (inner := encoding)))
    (targetMeaning : Nonempty (Interpretation environment (.product restType blockType)
      (.bind π (Code.keepBlock keep blockStep)))) :
    Encoded.ChurchInvariantAnswer source environment (.product restType blockType)
      (.bind π (Code.keepBlock keep blockStep)) encoding where
  exhibit := Code.blockMove fiber.exhibit
  ledger := fiber.ledger
  holds := by
    obtain ⟨blockMeaning, fiberMove, ⟨_, fiberInvariant⟩, ⟨moveMeaning, moveLaw⟩⟩ :=
      law_view fiber
    obtain ⟨targetInterpretation⟩ := targetMeaning
    obtain ⟨prefixType, ⟨prefixMeaning⟩, ⟨stepMeaning⟩⟩ :=
      Interpretation.bind_parts targetInterpretation
    obtain ⟨_, ⟨keepMeaning⟩, _⟩ := Interpretation.bind_parts stepMeaning
    obtain ⟨pure, keepMeasurable⟩ := Interpretation.ret_evidence keepMeaning
    let target := prefixMeaning.bind stepMeaning
    have stepLaw : ∀ (state : current.denote base) (input : Env base context),
        ⟦stepMeaning⟧ (state, input) =
          (blockMeaning.kernel (keep.eval base pure (state, input), input)).map
            (fun value => (keep.eval base pure (state, input), value))
            (Kernel.pair_left_measurable (source := restType.space) (target := blockType.space)
              _) := fun state input =>
      (congrArg (fun kernel => Kernel.toFun kernel (state, input))
        (HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation stepMeaning)).symm.trans
        (keepBlock_kernel (environment := environment) (currentType := prefixType) pure blockMeaning
          (HigherOrder.FirstOrderInterpretation.ofInterpretation stepMeaning) state input)
    let move := Interpretation.blockMove environment restType blockType moveMeaning
    refine law_holds_of target
      ⟨fun parameter => sectionAt ⟦move⟧ (encoding.encode parameter),
        ⟨fun parameter point => ?_, fun parameter => ?_⟩, ⟨move, fun _ => rfl⟩⟩
    · rw [sectionAt_apply]
      exact move.probability _
    · let fibers : Kernel restType.space blockType.space :=
        sectionAt blockMeaning.kernel (encoding.encode parameter)
      have fibersFinite : Kernel.IsSFinite fibers :=
        sectionAtFinite blockMeaning.kernel_isSFinite (encoding.encode parameter)
      let keepAt := fun state : current.denote base => keep.eval base pure
        (state, encoding.encode parameter)
      have keepAtMeasurable : MeasurableMap prefixType.space restType.space keepAt :=
        MeasurableMap.comp keepMeasurable
          (section_pair_measurable prefixType.space (encoding.encode parameter))
      have atParameter : MeasurableMap (Space.product restType.space blockType.space)
          (FirstOrderContext.cons blockType (FirstOrderContext.cons restType environment)).space
          (fun pair => (pair.2, (pair.1, encoding.encode parameter))) :=
        Space.pair_measurable (Space.second_measurable _ _)
          (Space.pair_measurable (Space.first_measurable _ _)
            (MeasurableMap.constant _ _ (encoding.encode parameter)))
      let moveKernel : Kernel (Space.product restType.space blockType.space)
        blockType.space := ⟦moveMeaning⟧.precomp _ atParameter
      have moveKernelFinite : Kernel.IsSFinite moveKernel :=
        moveMeaning.meaning.sfinite.precomp _ atParameter
      have law : (⟦target⟧.precomp encoding.encode encoding.measurable) parameter =
          ((⟦prefixMeaning⟧ (encoding.encode parameter)).map keepAt
            keepAtMeasurable).semiproduct fibers fibersFinite := by
        rw [Kernel.precomp_apply]
        refine (Meaning.bind_apply prefixMeaning.meaning stepMeaning.meaning
          (encoding.encode parameter)).trans ?_
        rw [Measure.semiproduct, Measure.bind_map]
        refine congrArg (Measure.bind _) (Kernel.ext fun state => ?_)
        rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.attach_apply]
        exact stepLaw state (encoding.encode parameter)
      have moves : sectionAt ⟦move⟧ (encoding.encode parameter) = fiberwise moveKernel
        moveKernelFinite := by
        apply Kernel.ext
        intro pair
        rw [sectionAt_apply, fiberwise, Kernel.map_apply, Kernel.attach_apply, Measure.map_comp]
        exact Interpretation.blockMove_apply moveMeaning pair.1 pair.2 (encoding.encode parameter)
      show KernelInvariant ((⟦target⟧.precomp encoding.encode encoding.measurable) parameter)
        (sectionAt ⟦move⟧ (encoding.encode parameter))
      rw [law, moves]
      refine fiberwise_invariant _ fibers fibersFinite moveKernel moveKernelFinite fun kept => ?_
      have held := fiberInvariant (parameter, kept)
      rw [← moveLaw (parameter, kept)] at held
      exact held

/-- The keep-block target's interpretation, from the previous target's and the
step's. A refresh hole that holds only the previous target's interpretation
reaches `blockInvariant` and `mhBlock` through this. The pair's evidence is one
carrier, `stateType`, because a carrier nested in `.product` is a proof that
unification never assigns. -/
theorem keepBlockMeaning {currentType : FirstOrder current} {stateType : FirstOrder (Ty.product rest block)}
    {π : context ⊢ Measure current}
    {keep : (context, current) ⊢ rest} {blockStep : (context, rest) ⊢ Measure block}
    (prefixMeaning : Nonempty (Interpretation environment currentType π))
    (stepMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      stateType (Code.keepBlock keep blockStep))) :
    Nonempty (Interpretation environment stateType (.bind π (Code.keepBlock keep blockStep))) :=
  prefixMeaning.elim fun prefixInterpretation =>
    stepMeaning.elim fun stepInterpretation => ⟨prefixInterpretation.bind stepInterpretation⟩

/-- The keep-block step's interpretation, from the kept part's and the block
step's. `derive` answers one keep-block step itself, reading the block step
renamed inside `Code.keepBlock` as the call it equals. This lemma serves a
proof by induction over stages, where the step is not a goal `derive` sees.
Each context is one carrier, which unification reads off the premises. -/
theorem keepBlockStepMeaning {stateContext : FirstOrderContext (current :: context)}
    {restContext : FirstOrderContext (rest :: context)}
    {stateType : FirstOrder (Ty.product rest block)}
    {keep : (context, current) ⊢ rest} {blockStep : (context, rest) ⊢ Measure block}
    (keepMeaning : Nonempty (Interpretation stateContext restType (.ret keep)))
    (blockMeaning : Nonempty (Interpretation restContext blockType blockStep)) :
    Nonempty (Interpretation stateContext stateType (Code.keepBlock keep blockStep)) := by
  obtain ⟨keepInterpretation⟩ := keepMeaning
  obtain ⟨blockInterpretation⟩ := blockMeaning
  obtain ⟨_, keepMeasurable⟩ := Interpretation.ret_evidence keepInterpretation
  exact ⟨Interpretation.keepBlock stateContext.2 stateContext.1 restType blockType keepMeasurable
    blockInterpretation⟩

/-! ### Metropolis–Hastings on the block -/

/-- `mhBlock`: Metropolis–Hastings on the latest block, with the kept part
fixed. The parameters are the proposal, over the block with the kept part
beneath it, and one reference for the block. The premises are the block step's
density at every kept value and the proposal's density, both against that
reference, whose exhibits fill the Hastings step's holes, and the target's
interpretation. `referenceFinite` is the one obligation. The contract applies
`mh` at each fiber (the involutive template at the swap), then
`fiberwise_invariant` (`blockInvariant`). No density of `π` is asked. -/
template mhBlock {C K B} {π : ⊢ Measure C} {keep : C ⊢ K} {blockStep : K ⊢ Measure B} :
    InvariantSampler (Code.bind π (Code.keepBlock keep blockStep)) where
  parameters  (proposal : K, B ⊢ Prob B) {reference : K → Measure B}
  premises    (targetDensity : Density blockStep reference)
              (proposalDensity : Density proposal reference)
              (targetMeaning : Interpreted (Code.bind π (Code.keepBlock keep blockStep)))
              (blockMeaning : Interpreted blockStep)
              (proposalMeaning : Interpreted proposal)
  obligations (referenceFinite : ∀ parameter, Measure.SFinite (reference parameter))
  contract    from blockInvariant
                (mh proposal targetDensity proposalDensity blockMeaning proposalMeaning
                  (referenceFinite := ⟨referenceFinite⟩))
                targetMeaning

/-! ### Extension by the keep-block step -/

/-- `keepBlockWeighted`: a properly weighted sampler for the block step,
under the kept value, gives one for the keep-block step under the current
state. The sampler reads `keep`, draws a weighted block at the kept part, and
returns the pair with the weight (`Code.keepBlockSampler`). The contract is
Problib's `weighted_map`: mapping each draw's value and keeping its weight stays
properly weighted for the image. Registered, so the goal determines it, and
`cut_with importance (proposal := …)` at a keep-block step applies it as a
lift. -/
@[macro_inline, template Rank.weightedStep] def keepBlockWeighted {currentType : FirstOrder current}
    {keep : (context, current) ⊢ rest} {blockStep : (context, rest) ⊢ Measure block}
    (sampler : Encoded.ChurchWeightedStepAnswer source environment restType blockType
      blockStep encoding)
    (keepMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      restType (.ret keep))) :
    Encoded.ChurchWeightedStepAnswer source environment currentType (.product restType blockType)
      (Code.keepBlock keep blockStep) encoding where
  exhibit := Code.keepBlockSampler keep sampler.exhibit
  ledger := sampler.ledger
  holds := by
    obtain ⟨blockMeaning, _, properlyWeighted, ⟨samplerMeaning, samplerLaw⟩⟩ := law_view sampler
    subst samplerLaw
    obtain ⟨keepInterpretation⟩ := keepMeaning
    obtain ⟨pure, keepMeasurable⟩ := Interpretation.ret_evidence keepInterpretation
    let pairEvidence : ValueEvidence
        (FirstOrderContext.cons blockType
          (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment)))
        (.product restType blockType) (.pair (.var (.tail .head)) (.var .head)) :=
      ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩
    let step : HigherOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) (.product restType blockType)
        (Code.keepBlock keep blockStep) :=
      (HigherOrder.FirstOrderInterpretation.ofInterpretation keepInterpretation).bind
        ((blockMeaning.rename Renaming.keepUnder
          (FirstOrderContext.cons restType (FirstOrderContext.cons currentType environment))).bind
          ⟨show HigherOrder.Interpretable (Phrase.pair (.var (.tail .head)) (.var .head)) from
            HigherOrder.Interpretable.of_pure pairEvidence.pure⟩)
    let weighted := Interpretation.keepBlockSampler environment currentType restType blockType
      keepMeasurable samplerMeaning
    refine law_view_of step
      ⟨⟦weighted⟧.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable,
        fun parameter => ?_, ⟨weighted, rfl⟩⟩
    obtain ⟨parameter, state⟩ := parameter
    have held := properlyWeighted (parameter, keep.eval base pure (state, encoding.encode parameter))
    rw [Kernel.precomp_apply, Kernel.precomp_apply] at held
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    change ProperlyWeighted (step.kernel (state, encoding.encode parameter))
      (⟦weighted⟧ (state, encoding.encode parameter))
    rw [keepBlock_kernel (environment := environment) (currentType := currentType) pure
      blockMeaning step, Interpretation.keepBlockSampler_apply]
    exact weighted_map (Kernel.pair_left_measurable _) held

end RePPL.Ag.Templates
