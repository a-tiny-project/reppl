import RePPL.Ag.Templates.SMC
import RePPL.Ag.Templates.SMCP3
import RePPL.Ag.Templates.Registry
import Trust.Claim

/-! # Prefixes of a chain built by Lean recursion

A sequential model whose loop runs over data known when the model is written
is built in Lean: an initial program, then one Church `bind` of a step program
per input, in order. `chain initial step inputs` is that fold,

    inputs.foldl (fun program input => .bind program (step input)) initial

and a model written as this `foldl`, or as a definition that unfolds to it, is a
chain. The state type is the same at every step, so the step is a program of
the previous state that returns the next.

`prefixes initial step inputs t` is the chain over the first `t` inputs. It is
ordinary Church code, so a request can be asked of any prefix. Two theorems
hold for every chain, proved once here:

- `prefixes_succ`: target `t + 1` is target `t` followed by step `t`, the
  equation lane C's `extend` consumes, since it moves `π` to `.bind π step`.
- `prefixes_length`: the last target is the model, which closes the
  composition's obligation.

`prefixSMC` is sequential Monte Carlo over the prefixes. Its premises are a
properly weighted sampler for the initial program, one for the step at every
input, and an optional refresh. Its moves are lane C's `resample` then
`extend` at each prefix, then `rejuvenate` when a refresh is given,
composed by `MoveAnswer.andThen`, and its population is properly weighted for
the model. `liftWeighted` answers the first premise for an unscored initial
draw. `unitWeighted` answers the same request for any probability program from
its sampler, at unit weight, and is the fallback template for it at priority
500.

A loop over data known only when the program runs is not a chain. It waits on
the specification's `recur`, which threads a state through probabilistic
steps.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ag.Continuous
open Ch Ch.Semantics

/-- An answer about one source is an answer about any source equal to it. The
exhibit and ledger are unchanged. -/
@[macro_inline] def Answer.retarget {X : Type} {S : Subject X} {r : Request X}
    {first second : Src S} (same : first = second) (answer : Answer S r first) :
    Answer S r second where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := same ▸ answer.holds

variable {context : Ctx} {state : Ty} {input : Type}

/-! ### Chains and their prefixes -/

/-- The chain: `initial`, then one bind of `step x` for each input `x`, in
order. -/
def chain (initial : context ⊢ Measure state) (step : input → ((context, state) ⊢ Measure state))
    (inputs : List input) : context ⊢ Measure state :=
  inputs.foldl (fun program value => .bind program (step value)) initial

/-- The prefix targets: target `t` is the chain over the first `t` inputs. -/
def prefixes (initial : context ⊢ Measure state)
    (step : input → ((context, state) ⊢ Measure state)) (inputs : List input) (t : Nat) :
    context ⊢ Measure state :=
  chain initial step (inputs.take t)

/-- The chain over a list's attached elements, stepping by each element's
value, is the chain over the list. -/
theorem chain_attach (initial : context ⊢ Measure state)
    (step : input → ((context, state) ⊢ Measure state)) (inputs : List input) :
    chain initial (fun item : {value // value ∈ inputs} => step item.1) inputs.attach =
      chain initial step inputs := by
  unfold chain
  exact List.foldl_attach (l := inputs) (b := initial)
    (f := fun (program : context ⊢ Measure state) value => .bind program (step value))

section Theorems

variable (initial : context ⊢ Measure state) (step : input → ((context, state) ⊢ Measure state))
  (inputs : List input)

/-- The first target is the initial program. -/
theorem prefixes_zero : prefixes initial step inputs 0 = initial := rfl

/-- Target `t + 1` is target `t` followed by step `t`. -/
theorem prefixes_succ {t : Nat} (bound : t < inputs.length) :
    prefixes initial step inputs (t + 1) = .bind (prefixes initial step inputs t) (step inputs[t]) := by
  unfold prefixes chain
  rw [List.take_add_one, List.getElem?_eq_getElem bound, List.foldl_append]
  rfl

/-- The last target is the model. -/
theorem prefixes_length : prefixes initial step inputs inputs.length = chain initial step inputs := by
  unfold prefixes
  rw [List.take_length]

end Theorems

/-! ### Interpretations along a chain -/

variable {α : Type} {source : Space α} {environment : FirstOrderContext context}
  {stateType : FirstOrder state}

/-- Every prefix has an interpretation when the initial program and every step
have one. -/
theorem chain_interpreted {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)}
    (initialMeaning : Nonempty (Interpretation environment stateType initial))
    (stepMeaning : ∀ value, Nonempty
      (Interpretation (FirstOrderContext.cons stateType environment) stateType (step value)))
    (inputs : List input) :
    Nonempty (Interpretation environment stateType (chain initial step inputs)) := by
  induction inputs generalizing initial with
  | nil => exact initialMeaning
  | cons value rest ih =>
      obtain ⟨meaning⟩ := initialMeaning
      obtain ⟨next⟩ := stepMeaning value
      exact ih ⟨meaning.bind next⟩

/-- Every prefix has a law when the initial program and every step have one. -/
theorem chain_interpretable {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)}
    (initialMeaning : HigherOrder.FirstOrderInterpretation environment stateType initial)
    (stepMeaning : ∀ value, HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons stateType environment) stateType (step value))
    (inputs : List input) :
    HigherOrder.FirstOrderInterpretation environment stateType (chain initial step inputs) := by
  induction inputs generalizing initial with
  | nil => exact initialMeaning
  | cons value rest ih => exact ih (initialMeaning.bind (stepMeaning value))

/-! ### SMC over the prefixes -/

variable {encoding : Encoding source environment}
  {count : Nat} [NeZero count]

/-- Moves from target `start` through `extra + 1` more targets, composed in
order. -/
def spanMoves (targets : Nat → (context ⊢ Measure state)) (last : Nat)
    (move : ∀ t, t < last →
      Encoded.MoveAnswer source environment stateType stateType count (targets t)
        (targets (t + 1)) encoding) :
    (start extra : Nat) → start + extra < last →
      Encoded.MoveAnswer source environment stateType stateType count (targets start)
        (targets (start + extra + 1)) encoding
  | start, 0, bound => move start bound
  | start, extra + 1, bound =>
      (move start (by omega)).andThen
        (Answer.retarget (by exact Prod.ext rfl (congrArg targets (by omega)))
          (spanMoves targets last move (start + 1) extra (by omega)))

/-- `smcOver`: SMC along a family of targets with a move from each to the next.
The population is properly weighted for the last target. -/
@[macro_inline] def smcOver (targets : Nat → (context ⊢ Measure state)) (last : Nat)
    (positive : 0 < last)
    (initial : Encoded.ChurchWeightedSamplerAnswer source environment stateType (targets 0) encoding)
    (move : ∀ t, t < last →
      Encoded.MoveAnswer source environment stateType stateType count (targets t)
        (targets (t + 1)) encoding) :
    Encoded.ChurchWeightedPopulationAnswer source environment stateType count
      (targets last) encoding :=
  smc initial (Answer.retarget (by exact Prod.ext rfl (congrArg targets (by omega)))
    (spanMoves targets last move 0 (last - 1) (by omega)))

/-- The bootstrap move at a prefix: resample, then extend by the step's
properly weighted sampler, into the next prefix. The initial program's law is
the one premise about a source. Each step's law is read from its answer. -/
@[macro_inline] def prefixMove {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)} {inputs : List input}
    (initialMeaning : HigherOrder.FirstOrderInterpretation environment stateType initial)
    (extend : ∀ value, Encoded.ChurchWeightedStepAnswer source environment stateType stateType
      (step value) encoding)
    (t : Nat) (bound : t < inputs.length) :
    Encoded.MoveAnswer source environment stateType stateType count
      (prefixes initial step inputs t) (prefixes initial step inputs (t + 1)) encoding :=
  let meaning := chain_interpretable initialMeaning (fun value => law_meaning (extend value))
    (inputs.take t)
  Answer.retarget (by exact Prod.ext rfl (prefixes_succ initial step inputs bound).symm)
    ((resample meaning).andThen (Templates.extend meaning (extend inputs[t])))

/-! ### SMC over the prefixes, with an optional refresh -/

/-- Every prefix has an interpretation, built from the initial program's and
the steps'. -/
theorem prefix_interpreted {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)} {inputs : List input}
    (initialMeaning : Nonempty (Interpretation environment stateType initial))
    (stepMeaning : ∀ value, Nonempty (Interpretation
      (FirstOrderContext.cons stateType environment) stateType (step value)))
    (t : Nat) : Nonempty (Interpretation environment stateType (prefixes initial step inputs t)) :=
  chain_interpreted initialMeaning stepMeaning (inputs.take t)

/-- The refresh a chain's SMC runs after each extension: for every input and
every earlier target, a kernel that leaves the earlier target followed by the
step invariant, given that target's interpretation. An MCMC template on the
step's new block answers it once for every prefix. -/
abbrev PrefixRefresh (source : Space α) (environment : FirstOrderContext context)
    (stateType : FirstOrder state) (encoding : Encoding source environment)
    (step : input → ((context, state) ⊢ Measure state)) :=
  ∀ value (previous : context ⊢ Measure state),
    Nonempty (Interpretation environment stateType (.bind previous (step value))) →
      Encoded.ChurchInvariantAnswer source environment stateType
        (.bind previous (step value)) encoding

/-- A refresh for a chain with the evidence its kernels ask for: an
interpretation of every prefix after the first. `prefixSMC` asks for it only
with a refresh. -/
structure PrefixRefreshWith (source : Space α) (environment : FirstOrderContext context)
    (stateType : FirstOrder state) (encoding : Encoding source environment)
    (initial : context ⊢ Measure state) (step : input → ((context, state) ⊢ Measure state))
    (inputs : List input) where
  /-- The refresh at every input and earlier target. -/
  refresh : PrefixRefresh source environment stateType encoding step
  /-- The interpretation the refresh is given at each next prefix. -/
  nextMeaning : ∀ t, t < inputs.length →
    Nonempty (Interpretation environment stateType (prefixes initial step inputs (t + 1)))

/-- A refresh with its evidence built from the initial program's interpretation
and every step's, which `derive` can supply. -/
def PrefixRefreshWith.ofSteps {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)} {inputs : List input}
    (initialMeaning : Nonempty (Interpretation environment stateType initial))
    (stepMeaning : ∀ value, Nonempty (Interpretation
      (FirstOrderContext.cons stateType environment) stateType (step value)))
    (refresh : PrefixRefresh source environment stateType encoding step) :
    PrefixRefreshWith source environment stateType encoding initial step inputs where
  refresh := refresh
  nextMeaning := fun t _ => prefix_interpreted initialMeaning stepMeaning (t + 1)

/-- The refreshed move at a prefix: resample, extend into the next prefix, then
move every lane by a kernel that leaves the next prefix invariant. The kernel
is the `refresh` premise at the step's input and the earlier prefix. -/
@[macro_inline] def prefixRefreshMove {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)} {inputs : List input}
    (initialMeaning : HigherOrder.FirstOrderInterpretation environment stateType initial)
    (extend : ∀ value, Encoded.ChurchWeightedStepAnswer source environment stateType stateType
      (step value) encoding)
    (refresh : PrefixRefreshWith source environment stateType encoding initial step inputs)
    (t : Nat) (bound : t < inputs.length) :
    Encoded.MoveAnswer source environment stateType stateType count
      (prefixes initial step inputs t) (prefixes initial step inputs (t + 1)) encoding :=
  let next := prefixes_succ initial step inputs bound
  (prefixMove initialMeaning extend t bound).andThen
    (rejuvenate (Answer.retarget next.symm (refresh.refresh inputs[t]
      (prefixes initial step inputs t) (next ▸ refresh.nextMeaning t bound))))

/-- The move at a prefix: resample and extend, then the refresh when there is
one. -/
@[macro_inline] def smcMove {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)} {inputs : List input}
    (initialMeaning : HigherOrder.FirstOrderInterpretation environment stateType initial)
    (extend : ∀ value, Encoded.ChurchWeightedStepAnswer source environment stateType stateType
      (step value) encoding)
    (refresh : Option
      (PrefixRefreshWith source environment stateType encoding initial step inputs))
    (t : Nat) (bound : t < inputs.length) :
    Encoded.MoveAnswer source environment stateType stateType count
      (prefixes initial step inputs t) (prefixes initial step inputs (t + 1)) encoding :=
  match refresh with
  | none => prefixMove initialMeaning extend t bound
  | some refresh => prefixRefreshMove initialMeaning extend refresh t bound

/-- `prefixSMC`: sequential Monte Carlo over a chain's prefixes. The premises are a
properly weighted sampler for the initial program, one for the step at every
input, and an optional refresh. Each move resamples, extends to the next
prefix, and refreshes it when a refresh is given. The population is properly
weighted for the model by `prefixes_length`. -/
@[macro_inline] def prefixSMC {initial : context ⊢ Measure state}
    {step : input → ((context, state) ⊢ Measure state)} {inputs : List input}
    (first : Encoded.ChurchWeightedSamplerAnswer source environment stateType initial encoding)
    (extend : ∀ value, Encoded.ChurchWeightedStepAnswer source environment stateType stateType
      (step value) encoding)
    (refresh : OptionalHole
      (PrefixRefreshWith source environment stateType encoding initial step inputs) := none)
    (nonempty : 0 < inputs.length := by decide) :
    Encoded.ChurchWeightedPopulationAnswer source environment stateType count
      (chain initial step inputs) encoding :=
  Answer.retarget (prefixes_length initial step inputs)
    (smcOver (prefixes initial step inputs) inputs.length nonempty
      (Answer.retarget (prefixes_zero initial step inputs).symm first)
      (smcMove (law_meaning first) extend refresh))

/-! ### A score -/

/-- A score is properly weighted by itself: no draw, and the scored weight as
the returned weight. Through `weightedBindAnswer` it turns a scored
continuation into a weighted one. -/
@[macro_inline, template Rank.weightedStep] def scoreWeighted (weight : ChurchValue environment .nnreal) :
    Encoded.ChurchWeightedSamplerAnswer source environment FirstOrder.unit (.score weight.value)
      encoding where
  exhibit := weightedProgram (.ret .unit) (weight.weaken FirstOrder.unit).value
  ledger := .nil
  holds := by
    let delivered : Interpretation environment FirstOrder.unit (.ret .unit) :=
      Interpretation.ret _ (ValueMeasurable.unit environment)
    let density := weight.weaken FirstOrder.unit
    let scored : Interpretation environment FirstOrder.unit (.score weight.value) :=
      Interpretation.score weight.value weight.evidence.measurable
    refine law_holds_of scored
      ⟨⟦weightedInterpretation delivered density⟧.precomp encoding.encode encoding.measurable,
        fun parameter => ?_, ⟨weightedInterpretation delivered density, rfl⟩⟩
    change ProperlyWeighted (⟦scored⟧ (encoding.encode parameter))
      (⟦weightedInterpretation delivered density⟧ (encoding.encode parameter))
    rw [weighted_apply]
    refine importance_weighted (delivered.probability _)
      (density_value_measurable environment FirstOrder.unit density _) ?_
    rw [show (fun point => ENNReal.finite (density.eval (point, encoding.encode parameter))) =
        fun _ => ENNReal.finite (weight.eval (encoding.encode parameter)) from
      funext fun point => congrArg ENNReal.finite (weight.weaken_eval FirstOrder.unit point _)]
    change (Meaning.score weight.value weight.evidence.measurable).kernel _ =
      (Measure.dirac FirstOrder.unit.space ()).withDensity fun _ => ENNReal.finite
        (weight.value.eval base weight.evidence.pure (encoding.encode parameter))
    exact (Meaning.score_apply weight.value weight.evidence.measurable _).trans
      (Measure.withDensity_const _ _).symm

/-- The identity kernel leaves every target invariant: the refresh that
changes nothing. -/
@[macro_inline, explicit_cut] def stayInvariant {grade : Grade} {target : Code context grade state}
    (targetMeaning : Nonempty (Interpretation environment stateType target)) :
    Encoded.ChurchInvariantAnswer source environment stateType target encoding where
  exhibit := .ret (.var .head)
  ledger := .nil
  holds := by
    obtain ⟨meaning⟩ := targetMeaning
    let stay : Interpretation (FirstOrderContext.cons stateType environment) stateType
        (.ret (.var .head)) :=
      Interpretation.ret _ (ValueMeasurable.var (FirstOrderContext.cons stateType environment) .head)
    have staying : ∀ parameter, sectionAt ⟦stay⟧ (encoding.encode parameter) =
        Problib.Inference.stay stateType.space := by
      intro parameter
      apply Kernel.ext
      intro value
      rw [sectionAt_apply]
      rfl
    refine law_holds_of meaning
      ⟨fun parameter => sectionAt ⟦stay⟧ (encoding.encode parameter),
        ⟨fun parameter value => ?_, fun parameter => ?_⟩, ⟨stay, fun _ => rfl⟩⟩
    · rw [sectionAt_apply]
      exact stay.probability _
    · change KernelInvariant _ (sectionAt ⟦stay⟧ (encoding.encode parameter))
      rw [staying]
      exact Problib.Inference.identity_invariant _

/-! ### An unscored first target -/

/-- A sampler's draws at unit weight are properly weighted for the law the
sampler draws from: unit weights reweight nothing. `liftWeighted` and
`unitWeighted` read it at the encoded parameter. -/
@[trust_claim] theorem unitWeight_properlyWeighted {code : context ⊢ Prob state}
    (delivered : Interpretation environment stateType code) (input : Env base context) :
    ProperlyWeighted (⟦delivered⟧ input)
      (⟦weightedInterpretation delivered (unitDensity (result := stateType) environment)⟧
        input) := by
  rw [weighted_apply]
  refine importance_weighted (delivered.probability input)
    (density_value_measurable environment stateType (unitDensity environment) input) ?_
  have one : ENNReal.finite (base.nnrealLiteral 1) = ENNReal.one :=
    congrArg ENNReal.finite NNReal.ofRat_one
  change _ = Measure.withDensity _ (fun _ => ENNReal.finite (base.nnrealLiteral 1))
  rw [one, Measure.withDensity_one]

/-- An unscored draw is properly weighted with unit weight: the sampler's draw,
carrying weight one. Registered, so `derive` answers an unscored first target
by itself. -/
@[macro_inline, template Rank.weightedStep] def liftWeighted {program : context ⊢ Prob state}
    (sampler : Encoded.ChurchSampleAnswer source environment stateType program encoding) :
    Encoded.ChurchWeightedSamplerAnswer source environment stateType (.lift program) encoding where
  exhibit := weightedProgram sampler.exhibit (.nnrat 1)
  ledger := sampler.ledger
  holds := by
    obtain ⟨programMeaning, _, ⟨same, _⟩, ⟨delivered, deliveredLaw⟩⟩ := law_view sampler
    subst same
    let unit := unitDensity (result := stateType) environment
    let lifted : HigherOrder.FirstOrderInterpretation environment stateType (.lift program) :=
      ⟨programMeaning.interpretable⟩
    refine law_view_of lifted
      ⟨⟦weightedInterpretation delivered unit⟧.precomp encoding.encode encoding.measurable,
        fun parameter => ?_, ⟨weightedInterpretation delivered unit, rfl⟩⟩
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    have law := congrArg (fun kernel : Kernel source stateType.space => kernel parameter)
      deliveredLaw
    simp only [Kernel.precomp_apply] at law
    rw [HigherOrder.FirstOrderInterpretation.kernel_lift_apply lifted, ← law]
    exact unitWeight_properlyWeighted delivered (encoding.encode parameter)

/-- A probability program's exact sampler at unit weight is properly weighted
for the program: `liftWeighted` without the lift. It is the prior drawn as the
sampler of a marginal's density estimate (`estimateMarginal`). Registered at
500, below every other producer of properly weighted samplers, so it answers
only where none of them finishes. -/
@[macro_inline, template Rank.weightedUnit, trust_claim] def unitWeighted {program : context ⊢ Prob state}
    (sampler : Encoded.ChurchSampleAnswer source environment stateType program encoding) :
    Encoded.ChurchWeightedSamplerAnswer source environment stateType program encoding where
  exhibit := weightedProgram sampler.exhibit (.nnrat 1)
  ledger := sampler.ledger
  holds := by
    obtain ⟨programMeaning, _, ⟨same, _⟩, ⟨delivered, deliveredLaw⟩⟩ := law_view sampler
    subst same
    let unit := unitDensity (result := stateType) environment
    refine law_view_of programMeaning
      ⟨⟦weightedInterpretation delivered unit⟧.precomp encoding.encode encoding.measurable,
        fun parameter => ?_, ⟨weightedInterpretation delivered unit, rfl⟩⟩
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    have law := congrArg (fun kernel : Kernel source stateType.space => kernel parameter)
      deliveredLaw
    simp only [Kernel.precomp_apply] at law
    rw [← law]
    exact unitWeight_properlyWeighted delivered (encoding.encode parameter)

end RePPL.Ag.Templates
