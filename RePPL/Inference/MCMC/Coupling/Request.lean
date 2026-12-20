module

public import RePPL.Api
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.MCMC.Request
public import Probability.Measure.Kernel.Iteration.Coupling
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Coupling

open Probability.Real
open Probability.Measure
open Probability.Measure.Kernel
open Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools
open RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context}

section Shared

variable (source environment) (currentType : FirstOrder current) (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

/-- Pair-state Markov kernels delivered as a Church program over `current × current`:
the kernel at a parameter is the program's section at the encoded parameter. -/
@[implicit_reducible] def churchCoupledKernelFamily :
    Core.Request.Interface
      (α → Kernel (Space.product currentType.space currentType.space)
                  (Space.product currentType.space currentType.space)) where
  Exhibit := (context, current × current) ⊢ Prob (current × current)
  realizes program kernel :=
    ∃ interpretation : FirstOrderInterpretation
        (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
        (FirstOrder.product currentType currentType) program,
      ∀ parameter, sectionAt interpretation.kernel (encode parameter) = kernel parameter

/-- A faithful coupled invariant kernel: at every parameter, the realized pair
kernel is a faithful Markov coupling of a target-invariant Markov transition on
`space`. -/
@[implicit_reducible, trust_claim] def coupledInvariantRequest {β : Type} {space : Space β}
    (delivery : Core.Request.Interface
      (α → Kernel (Space.product space space) (Space.product space space))) :
    Core.Request (Kernel source space) :=
  Core.Request.request delivery fun target coupled =>
    ∃ marginal : α → Kernel space space,
      (∀ parameter point, Measure.IsProbability (marginal parameter point)) ∧
      (∀ parameter, KernelInvariant (target parameter) (marginal parameter)) ∧
      (∀ parameter, Kernel.IsCoupling (marginal parameter) (marginal parameter) (coupled parameter)) ∧
      (∀ parameter, Kernel.IsFaithful (coupled parameter))

/-- `CoupledInvariant p` asks for a program that takes two current states and
draws their successors together. At every parameter, each marginal follows the
same Markov transition, which leaves the law of `p` invariant.

The coupling must also be faithful. Starting from `(x, x)`, the pair has the
same law as drawing once from the transition at `x` and using the result
twice. -/
@[api requests]
def CoupledInvariant : Core.RequestMetadata.State.Algorithms.Command.RequestName := {}

/-- A Church pair-transition program realizing a faithful coupling of a
target-invariant Markov kernel. -/
abbrev ChurchCoupledInvariantAnswer {grade : Grade} (target : Code context grade current) :=
  Core.Law.LawAnswer
    ((coupledInvariantRequest source (churchCoupledKernelFamily environment currentType encode)).pullback
      (familyView source environment currentType encode measurable))
    target

end Shared

namespace Encoded

variable (source environment) (currentType : FirstOrder current)

/-- Encoded `ChurchCoupledInvariantAnswer` with inferred `Encoding`. -/
abbrev ChurchCoupledInvariantAnswer {grade : Grade} (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  MCMC.Coupling.ChurchCoupledInvariantAnswer source environment currentType encoding.encode
    encoding.measurable target

end Encoded

section Accessors

variable {currentType : FirstOrder current} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}
  {grade : Grade} {target : Code context grade current}

/-- The underlying target-invariant marginal transition kernel coupled by a
`ChurchCoupledInvariantAnswer`. -/
noncomputable def marginalKernel
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target) :
    α → Kernel currentType.space currentType.space :=
  Classical.choose answer.satisfaction

@[trust_claim] theorem marginal_markov
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α) (point : current.denote base) :
    Measure.IsProbability (marginalKernel answer parameter point) :=
  (Classical.choose_spec answer.satisfaction).1 parameter point

@[trust_claim] theorem marginal_invariant
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α) :
    KernelInvariant
      (familyView source environment currentType encode measurable answer.target parameter)
      (marginalKernel answer parameter) :=
  (Classical.choose_spec answer.satisfaction).2.1 parameter

@[trust_claim] theorem coupled_isCoupling
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α) :
    Kernel.IsCoupling (marginalKernel answer parameter) (marginalKernel answer parameter)
      (answer.witness parameter) :=
  (Classical.choose_spec answer.satisfaction).2.2.1 parameter

@[trust_claim] theorem coupled_isFaithful
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α) :
    Kernel.IsFaithful (answer.witness parameter) :=
  (Classical.choose_spec answer.satisfaction).2.2.2 parameter

@[trust_claim] theorem coupled_markov
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α) (pair : current.denote base × current.denote base) :
    Measure.IsProbability (answer.witness parameter pair) :=
  (coupled_isCoupling answer parameter).markov (marginal_markov answer parameter) pair

/-- Project a coupled transition exhibit `(context, τ × τ) ⊢ Prob (τ × τ)` down
to its first-coordinate marginal transition `(context, τ) ⊢ Prob τ` by running
on the diagonal `(x, x)` and taking `.1`. -/
def marginalExhibit (coupledCode : (context, current × current) ⊢ Prob (current × current)) :
    (context, current) ⊢ Prob current :=
  ch% point ⊢ do
    let pair ← pure (point, point)
    let next ← coupledCode pair
    return next.1

private theorem marginalExhibit_kernel_eq
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (wholeInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      currentType (marginalExhibit answer.exhibit))
    (parameter : α) :
    sectionAt wholeInterp.kernel (encode parameter) = marginalKernel answer parameter := by
  obtain ⟨interp, hRealize⟩ := answer.realization
  let pairType := FirstOrder.product currentType currentType
  let pairEnv := FirstOrderContext.cons pairType (FirstOrderContext.cons currentType environment)
  have diagPure : Pure (Val.pair (.var .head) (.var .head) :
      Val (current :: context) (.product current current)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, currentType.total]
  have fstPure : Pure (Val.fst (.var .head) :
      Val (.product current current :: .product current current :: current :: context) current) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, currentType.total, pairType.total]
  have fstSafe : Ch.Meaning.Safe (Val.fst (.var .head) :
      Val (.product current current :: .product current current :: current :: context) current) Set.univ :=
    Ch.Meaning.Safe.of_pure fstPure _
  have renamedInterp : FirstOrderInterpretation pairEnv pairType
      (answer.exhibit.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken current))) :=
    interp.rename _ pairEnv
  have innerInterp : FirstOrderInterpretation pairEnv currentType
      (Phrase.bind
        (answer.exhibit.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken current)))
        (Phrase.ret (Val.fst (.var .head)))) :=
    renamedInterp.bind ⟨Ch.Meaning.Safe.ret fstSafe⟩
  apply Kernel.ext
  intro x
  rw [sectionAt_apply]
  have step1 := FirstOrderInterpretation.kernel_ret_bind pairType
    diagPure wholeInterp innerInterp (x, encode parameter)
  refine step1.trans ?_
  have diagEval : (Val.pair (.var .head) (.var .head) :
      Val (current :: context) (.product current current)).eval base diagPure
      (x, encode parameter) = (x, x) := by
    simp only [Val.pair, phrase_eval, Var.get]
  rw [diagEval]
  have fstEq : (fun pair => (Val.fst (.var .head) :
      Val (.product current current :: .product current current :: current :: context) current).eval
      base fstPure (pair, ((x, x), (x, encode parameter)))) = Prod.fst := by
    funext pair
    simp only [Val.fst, phrase_eval, Var.get]
  have fstMeas : MeasurableMap pairType.space currentType.space
      (fun pair => (Val.fst (.var .head) :
        Val (.product current current :: .product current current :: current :: context) current).eval
        base fstPure (pair, ((x, x), (x, encode parameter)))) := by
    rw [fstEq]
    exact Space.first_measurable currentType.space currentType.space
  have step2 := FirstOrderInterpretation.kernel_bind_ret pairType fstPure innerInterp
    (⟨Ch.Meaning.Safe.ret fstSafe⟩ : FirstOrderInterpretation
      (FirstOrderContext.cons pairType pairEnv) currentType (Phrase.ret (Val.fst (.var .head))))
    ((x, x), (x, encode parameter)) fstMeas
  refine step2.trans ?_
  have mapEq : ((innerInterp.source (a := pairType)).kernel ((x, x), (x, encode parameter))).map
      (fun pair => (Val.fst (.var .head) :
        Val (.product current current :: .product current current :: current :: context) current).eval
        base fstPure (pair, ((x, x), (x, encode parameter)))) fstMeas =
      (renamedInterp.kernel ((x, x), (x, encode parameter))).map Prod.fst
        (Space.first_measurable currentType.space currentType.space) := by
    apply Measure.ext
    intro event eventMeasurable
    rw [Measure.map_apply _ _ fstMeas eventMeasurable,
      Measure.map_apply _ _ (Space.first_measurable currentType.space currentType.space) eventMeasurable,
      fstEq]
  rw [mapEq]
  have renEq : renamedInterp.kernel ((x, x), (x, encode parameter)) =
      interp.kernel ((x, x), encode parameter) := by
    rw [FirstOrderInterpretation.kernel_rename_apply renamedInterp interp,
      Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken]
  rw [renEq]
  have secEq : interp.kernel ((x, x), encode parameter) = answer.witness parameter (x, x) := by
    rw [← hRealize parameter, sectionAt_apply]
  rw [secEq]
  exact (coupled_isCoupling answer parameter).first (x, x)

/-- Any `ChurchCoupledInvariantAnswer` forgets its coupling to deliver a
certified `ChurchInvariantAnswer` for the same target. -/
@[macro_inline, trust_claim] def toInvariant
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target) :
    MCMC.Request.ChurchInvariantAnswer source environment currentType encode measurable target where
  exhibit := marginalExhibit answer.exhibit
  holds := by
    obtain ⟨interp, _⟩ := answer.realization
    let pairType := FirstOrder.product currentType currentType
    let pairEnv := FirstOrderContext.cons pairType (FirstOrderContext.cons currentType environment)
    have diagPure : Pure (Val.pair (.var .head) (.var .head) :
        Val (current :: context) (.product current current)) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total]
    have fstPure : Pure (Val.fst (.var .head) :
        Val (.product current current :: .product current current :: current :: context) current) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total, pairType.total]
    have diagSafe : Ch.Meaning.Safe (Val.pair (.var .head) (.var .head) :
        Val (current :: context) (.product current current)) Set.univ :=
      Ch.Meaning.Safe.of_pure diagPure _
    have fstSafe : Ch.Meaning.Safe (Val.fst (.var .head) :
        Val (.product current current :: .product current current :: current :: context) current) Set.univ :=
      Ch.Meaning.Safe.of_pure fstPure _
    have renamedInterp : FirstOrderInterpretation pairEnv pairType
        (answer.exhibit.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken current))) :=
      interp.rename _ pairEnv
    have innerInterp : FirstOrderInterpretation pairEnv currentType
        (Phrase.bind
          (answer.exhibit.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken current)))
          (Phrase.ret (Val.fst (.var .head)))) :=
      renamedInterp.bind ⟨Ch.Meaning.Safe.ret fstSafe⟩
    have diagInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
        pairType (Phrase.ret (Val.pair (.var .head) (.var .head))) :=
      ⟨Ch.Meaning.Safe.ret diagSafe⟩
    have wholeInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
        currentType (marginalExhibit answer.exhibit) :=
      diagInterp.bind innerInterp
    exact ⟨answer.target, marginalKernel answer, answer.denotation,
      ⟨marginal_markov answer, marginal_invariant answer⟩, wholeInterp,
      fun parameter => marginalExhibit_kernel_eq answer wholeInterp parameter⟩

/-- The viewed target law of a `ChurchCoupledInvariantAnswer` coincides at every
parameter with the kernel of any `FirstOrderInterpretation` of `target`. -/
@[trust_claim] theorem target_eq_kernel
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (parameter : α) :
    familyView source environment currentType encode measurable answer.target parameter =
      targetMeaning.kernel (encode parameter) := by
  have hDenEq := (Core.Law.churchLawSubject context grade current).functional answer.denotation
    (Core.Law.lawDenotation target targetMeaning.safe)
  rw [hDenEq, familyView_meaning source environment currentType encode measurable targetMeaning,
    Kernel.precomp_apply]

/-- The witness kernel of `toInvariant answer` coincides pointwise with the
coupled answer's underlying marginal transition kernel. -/
@[trust_claim] theorem toInvariant_witness_eq
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α) :
    (toInvariant answer).witness parameter = marginalKernel answer parameter := by
  obtain ⟨interp, hReal⟩ := (toInvariant answer).realization
  rw [← hReal parameter]
  exact marginalExhibit_kernel_eq answer interp parameter

/-- Finite-horizon Biswas–Jacob–Vanetti `L`-lag TV upper bound lifted to any
`ChurchCoupledInvariantAnswer` at a parameter where the target is a probability
measure. -/
@[trust_claim] theorem lLag_totalVariation_finite_le
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α)
    (targetProb : Measure.IsProbability
      (familyView source environment currentType encode measurable answer.target parameter))
    (start : Giry.Law currentType.space) (lag : Nat)
    {init : Measure (Space.product currentType.space currentType.space)}
    (initCoupling : Kernel.IsMeasureCoupling
      (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter) start lag).val
      start.val init)
    (burn windows : Nat) :
    ENNReal.le
      (Giry.Law.totalVariation
        (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter) start burn)
        ⟨familyView source environment currentType encode measurable answer.target parameter, targetProb⟩)
      (ENNReal.add
        (ENNReal.partialSum (fun k =>
          (init.bind (Kernel.iterate (answer.witness parameter) (burn + k * lag))) Kernel.offDiagonal)
          windows)
        (Giry.Law.totalVariation
          (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter)
            start (burn + windows * lag))
          ⟨familyView source environment currentType encode measurable answer.target parameter, targetProb⟩)) :=
  Kernel.lLag_totalVariation_finite_le (marginal_markov answer parameter)
    (coupled_isCoupling answer parameter) start ⟨_, targetProb⟩ lag initCoupling burn windows

/-- Infinite-series Biswas–Jacob–Vanetti `L`-lag TV upper bound lifted to any
`ChurchCoupledInvariantAnswer` under convergence along `burn + M * lag`. -/
@[trust_claim] theorem lLag_totalVariation_tsum_le
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α)
    (targetProb : Measure.IsProbability
      (familyView source environment currentType encode measurable answer.target parameter))
    (start : Giry.Law currentType.space) (lag : Nat)
    {init : Measure (Space.product currentType.space currentType.space)}
    (initCoupling : Kernel.IsMeasureCoupling
      (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter) start lag).val
      start.val init)
    (burn : Nat)
    (converges : Probability.Analysis.Real.ConvergesTo
      (fun m => ENNReal.toReal
        (Giry.Law.totalVariation
          (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter)
            start (burn + m * lag))
          ⟨familyView source environment currentType encode measurable answer.target parameter, targetProb⟩))
      Probability.Real.Construction.Dedekind.zero) :
    ENNReal.le
      (Giry.Law.totalVariation
        (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter) start burn)
        ⟨familyView source environment currentType encode measurable answer.target parameter, targetProb⟩)
      (ENNReal.tsum (fun k =>
        (init.bind (Kernel.iterate (answer.witness parameter) (burn + k * lag))) Kernel.offDiagonal)) :=
  Kernel.lLag_totalVariation_tsum_le (marginal_markov answer parameter)
    (coupled_isCoupling answer parameter) start ⟨_, targetProb⟩ lag initCoupling burn converges

/-- Exact finite-horizon truncation of the `L`-lag TV upper bound lifted to any
`ChurchCoupledInvariantAnswer` whose faithful coupling meets almost surely by
window `windows`. -/
@[trust_claim] theorem lLag_totalVariation_finite_exact_of_meeting
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (parameter : α)
    (targetProb : Measure.IsProbability
      (familyView source environment currentType encode measurable answer.target parameter))
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (Kernel.offDiagonal (α := current.denote base)))
    (start : Giry.Law currentType.space) (lag : Nat)
    {init : Measure (Space.product currentType.space currentType.space)}
    (initCoupling : Kernel.IsMeasureCoupling
      (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter) start lag).val
      start.val init)
    (burn windows : Nat)
    (metByWindows : (init.bind (Kernel.iterate (answer.witness parameter) (burn + windows * lag)))
      Kernel.offDiagonal = ENNReal.zero)
    (converges : Probability.Analysis.Real.ConvergesTo
      (fun m => ENNReal.toReal
        (Giry.Law.totalVariation
          (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter)
            start (burn + m * lag))
          ⟨familyView source environment currentType encode measurable answer.target parameter, targetProb⟩))
      Probability.Real.Construction.Dedekind.zero) :
    ENNReal.le
      (Giry.Law.totalVariation
        (Kernel.iterateLaw (marginalKernel answer parameter) (marginal_markov answer parameter) start burn)
        ⟨familyView source environment currentType encode measurable answer.target parameter, targetProb⟩)
      (ENNReal.partialSum (fun k =>
        (init.bind (Kernel.iterate (answer.witness parameter) (burn + k * lag))) Kernel.offDiagonal)
        windows) :=
  Kernel.lLag_totalVariation_finite_exact_of_meeting (marginal_markov answer parameter)
    (coupled_isCoupling answer parameter) (coupled_isFaithful answer parameter) offMeas
    start ⟨_, targetProb⟩ lag initCoupling burn windows metByWindows converges

end Accessors

request_reading {
  key := ``coupledInvariantRequest
  answer := ``Encoded.ChurchCoupledInvariantAnswer
  constant := ``CoupledInvariant
  programs := #[`target]
  explanation := "Faithful Markov coupling of a target-invariant transition kernel on pairs of states, yielding non-asymptotic total variation distance bounds from the meeting time."
  reading := {
    noun := "a faithful coupled Markov step for `{program}`"
    run := "each run advances two chains together so that once they meet they stay equal forever"
    returns := "a pair of next states `(x', y') : {value} × {value}`, given `(x, y)`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Each marginal of `{answer}` is a Markov step that leaves \
      ⟦`{program}` θ⟧ invariant, and the two chains stay fused once they coalesce. The \
      meeting time of the coupled chains bounds the total variation distance to the target \
      distribution after any number of steps." } }

end RePPL.Inference.MCMC.Coupling
