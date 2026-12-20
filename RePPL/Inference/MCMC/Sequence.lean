module
public import RePPL.Inference.MCMC.Then
public import RePPL.Api
meta import Trust.Claim

public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.MCMC.Invariant.Sweep
public import RePPL.Inference.MCMC.Invariant.Then
public import Probability.Inference.Invariance

@[expose] public section

set_option autoImplicit false

/-! # Invariant samplers in sequence

`InvariantSampler` answers compose. Two answers for one target give the answer
whose program runs the first and then the second on the value the first left
(`invariantThen`), and a first answer with a list of others gives their cycle
(`invariantCycle`). A caller hands the rule answers and nothing else. The
composite is stated at the law: its section is the first step's law bound
into the second's (`Requests.Invariant.Then.sectionLaw_thenProgram`), at any
types, so no first-order reading of either step is asked.

A scan is a cycle of its sites' answers. -/

namespace RePPL.Inference.MCMC.Sequence

open RePPL RePPL.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type

variable {context : Ctx} {current : Ty}

section Answers

open Probability.QuasiBorel
open RePPL.Inference.MCMC.Invariant.Law (invariantAt)

variable {X : Core.Law.QSpace.{0}} {encode : Hom X (Ch.Meaning.Space.Types.environment context)}

/-- Sequential composition rule for invariant transitions (`InvariantSampler target`):
runs `first` followed by `second` on the same target law, delivering a
normalized `Prob` transition that preserves `target`'s unnormalized `Measure`
law at every encoded environment.

Takes two `InvariantSampler target` (`invariantAt`) premises for the same
`target` and discharges invariance of their composition by associativity of
`SFinite.bind` with no extra obligations.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule invariantThen (first := ...) (second := ...)`, or compose lists of
kernels with `invariantCycle`. -/
@[api rules, macro_inline, trust_claim] def invariantThen {grade : Grade} {target : Code context grade current}
    (first second : Core.Law.LawAnswer (invariantAt encode current) target) :
    Core.Law.LawAnswer (invariantAt encode current) target where
  exhibit := MCMC.Then.thenProgram first.exhibit second.exhibit
  holds := by
    obtain ⟨firstSafe, firstLaw⟩ := first.realization
    obtain ⟨secondSafe, secondLaw⟩ := second.realization
    have safe := MCMC.Invariant.Then.thenProgram_safe firstSafe secondSafe
    refine ⟨first.target, _, first.denotation, fun parameter => ?_, ⟨safe, rfl⟩⟩
    have one := first.satisfaction parameter
    have two := second.satisfaction parameter
    rw [firstLaw] at one
    rw [secondLaw, second.target_of first.denotation] at two
    rw [MCMC.Invariant.Then.sectionLaw_thenProgram firstSafe secondSafe safe,
      ← Probability.QuasiBorel.SFinite.bind_assoc, one, two]

/-- Finite-cycle composition rule for invariant transitions
(`InvariantSampler target`): folds `invariantThen` over a nonempty sequence of
invariant kernels `first :: rest` for the same `target`, executing them in
order to form one target-invariant transition.

Takes a head `InvariantSampler target` answer and a list `rest` of additional
`InvariantSampler target` answers, adding no extra proof obligations.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule invariantCycle` or `exact invariantCycle k₁ [k₂, k₃]` for
deterministic-scan multi-block MCMC updates. -/
@[api rules, macro_inline, trust_claim] def invariantCycle {grade : Grade} {target : Code context grade current}
    (first : Core.Law.LawAnswer (invariantAt encode current) target)
    (rest : List (Core.Law.LawAnswer (invariantAt encode current) target)) :
    Core.Law.LawAnswer (invariantAt encode current) target :=
  rest.foldl invariantThen first

end Answers

end RePPL.Inference.MCMC.Sequence
