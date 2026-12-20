module

public import RePPL.Inference.MCMC.Invariant.Law
public import Probability.Measure.Kernel.Iteration.Ergodic
meta import Trust.Claim

@[expose] public section

/-!
# Minorization at the law

`minorizationAt` asks for an invariant kernel (`Invariant.Law.invariantAt`)
whose section at each environment an encoding reaches has a positive block
minorization, with the target a probability there. It is stated on the
general meaning, at any context and any current type: the section is a
measurable kernel on the current type's own measurable space
(`sectionKernel`), where the rate and the convergence theorems apply as they
stand. Nothing asks the current type to be first order.

An answer bounds the distance to the target from every initial law
(`minorization_rate`) and converges from every initial law
(`minorization_converges`). It is an invariance answer (`toInvariant`), and an
invariance answer with the two further facts is one (`ofInvariant`).
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Minorization.Law

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types
open MCMC.Invariant.Law (sectionLaw invariantAt)

variable {context : Ctx} {current : Ty}

/-- A kernel law's section at an environment, as a measurable kernel on the
current type's measurable space. -/
noncomputable def sectionKernel
    (kernel : Core.Law.LawFamily (environment (current :: context)) (space current))
    (input : (environment context).Carrier) :
    Kernel (space current).toMeasurable (space current).toMeasurable :=
  SFinite.toKernel (sectionLaw kernel input)

/-- Request an invariant kernel with a positive block minorization at the
environments an encoding reaches. -/
noncomputable def minorizationAt {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (current : Ty) (steps : Nat) (weight : NNReal) :
    Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  Core.Request.request (Exact.Law.lawInterface (current :: context) current)
    fun target kernel =>
      Core.Request.Sat (invariantAt encode current) target kernel ∧
        ∀ x, Measure.IsProbability (target (encode x)).val ∧
          ∃ reference : Giry.Law (space current).toMeasurable,
            Kernel.Minorization (sectionKernel kernel (encode x)) steps weight reference

variable {X : Core.Law.QSpace} {encode : Hom X (environment context)} {steps : Nat}
  {weight : NNReal} {grade : Grade} {program : Code context grade current}

/-- The target probability at a parameter. -/
noncomputable def minorizationTarget
    (answer : Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program)
    (x : X.Carrier) : Giry.Law (space current).toMeasurable :=
  ⟨(answer.target (encode x)).val, (answer.satisfaction.2 x).1⟩

/-- The delivered section is Markov. -/
@[trust_claim] theorem section_markov
    (answer : Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program)
    (x : X.Carrier) (input : (space current).Carrier) :
    Measure.IsProbability (sectionKernel answer.witness (encode x) input) := by
  obtain ⟨reference, minor⟩ := (answer.satisfaction.2 x).2
  exact minor.markov input

/-- The target's measure is invariant under the delivered section. -/
@[trust_claim] theorem section_invariant
    (answer : Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program)
    (x : X.Carrier) :
    (minorizationTarget answer x).val.bind (sectionKernel answer.witness (encode x)) =
      (minorizationTarget answer x).val :=
  congrArg (fun law : SFinite.Law (space current) => law.val) (answer.satisfaction.1 x)

/-- The rate is read at the delivered section for every initial law and
iteration count. -/
@[trust_claim] theorem minorization_rate
    (answer : Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program)
    (x : X.Carrier) (start : Giry.Law (space current).toMeasurable) (count : Nat) :
    ENNReal.le
      (Giry.Law.totalVariation
        (Kernel.iterateLaw (sectionKernel answer.witness (encode x)) (section_markov answer x)
          start count)
        (minorizationTarget answer x))
      (ENNReal.mul (ENNReal.pow (ENNReal.sub ENNReal.one (ENNReal.finite weight)) (count / steps))
        (Giry.Law.totalVariation start (minorizationTarget answer x))) := by
  obtain ⟨reference, minor⟩ := (answer.satisfaction.2 x).2
  exact Kernel.minorization_contraction minor (minorizationTarget answer x) start
    (section_invariant answer x) count

/-- A minorization answer converges from every initial probability law. -/
@[trust_claim] theorem minorization_converges
    (answer : Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program)
    (x : X.Carrier) :
    Kernel.ConvergesFromEveryLaw (sectionKernel answer.witness (encode x))
      (minorizationTarget answer x) := by
  obtain ⟨reference, minor⟩ := (answer.satisfaction.2 x).2
  exact Kernel.minorization_convergesFromEveryLaw minor (minorizationTarget answer x)
    (section_invariant answer x)

/-- A minorization answer is an invariance answer, with the same code. -/
@[macro_inline, trust_claim] def toInvariant
    (answer : Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program) :
    Core.Law.LawAnswer
      (invariantAt encode current) program where
  exhibit := answer.exhibit
  holds := ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction.1,
    answer.realization⟩

/-- An invariance answer whose target is a probability and whose delivered
section has a block minorization, at every parameter, is a minorization
answer with the same code. -/
@[macro_inline, trust_claim] def ofInvariant
    (answer : Core.Law.LawAnswer
      (invariantAt encode current) program)
    (certified : ∀ x, Measure.IsProbability (answer.target (encode x)).val ∧
      ∃ reference : Giry.Law (space current).toMeasurable,
        Kernel.Minorization (sectionKernel answer.witness (encode x)) steps weight reference) :
    Core.Law.LawAnswer
      (minorizationAt encode current steps weight) program where
  exhibit := answer.exhibit
  holds := ⟨answer.target, answer.witness, answer.denotation,
    ⟨answer.satisfaction, certified⟩, answer.realization⟩

end RePPL.Inference.MCMC.Minorization.Law
