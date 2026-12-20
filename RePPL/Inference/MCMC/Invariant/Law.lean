module

public import RePPL.Inference.Exact.Law
public import Probability.QuasiBorel.SFinite.Bind
public import RePPL.Inference.Core.RequestMetadata
public meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim

@[expose] public section

/-!
# Invariance at the law

`invariantAt` asks for probability code over one more variable, a kernel on
the current value, that leaves the target's law fixed at every environment an
encoding reaches: binding the kernel's section after the target returns the
target. It is stated on the general meaning, at any context and any current
type. The delivered code is probability code, so the kernel is Markov by its
grade and the request states no separate mass condition.

`InvariantSampler p` asks it at the subject's encoding: the metadata here
names the surface constant and the class form, which
`Templates/Requests.lean` declares.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Law

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types

/-- A kernel law over a head value and an environment, read at one environment
as a morphism of the head value. -/
noncomputable abbrev sectionLaw {context : Ctx} {current result : Ty}
    (kernel : Core.Law.LawFamily (environment (current :: context)) (space result))
    (input : (environment context).Carrier) : Hom (space current) (SFinite.object (space result)) :=
  Exact.Law.sectionLaw kernel input

/-- Request an invariant kernel at the environments an encoding reaches: at
every parameter `x`, probability code on the current value whose section at
`encode x`, bound after the target's law there, returns that law. -/
noncomputable def invariantAt {context : Ctx} {X : Core.Law.QSpace.{0}}
    (encode : Hom X (environment context)) (current : Ty) :
    Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  Core.Request.request (Exact.Law.lawInterface (current :: context) current)
    fun target kernel =>
      ∀ x, SFinite.bind (target (encode x)) (sectionLaw kernel (encode x)) = target (encode x)

request_metadata {
  key := ``invariantAt
  constant := `RePPL.Inference.MCMC.Request.InvariantSampler
  form := { answer := `RePPL.Inference.MCMC.Request.Encoded.InvariantAnswer
            programs := #[`target] }
  construction := .law
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.InvariantAnswer
  printHeads := #[`RePPL.Inference.MCMC.Request.Encoded.InvariantAnswer]
  explanation := "Church Markov step at every parameter whose section, bound after the target's law, returns that law, including an unnormalized target."
  reading := {
    noun := "a Markov step for `{program}`"
    run := "each run takes a value and returns a new value"
    returns := "a value `y : {value}`, given a value `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. `{answer}` leaves this measure invariant: starting from \
      ⟦`{program}` θ⟧ and taking one step gives ⟦`{program}` θ⟧ again. The measure may have \
      any total mass. Invariance gives no rate of convergence: the guarantee is silent on \
      how many steps bring a starting value close to the measure." } }

request_facts {
  key := ``invariantAt
  category := some .invariant }

/-- The kernel that returns its input leaves every target fixed. -/
@[macro_inline, trust_claim] def stayAt {context : Ctx} {current : Ty} {X : Core.Law.QSpace.{0}}
    {encode : Hom X (environment context)} {grade : Grade} {target : Code context grade current}
    (targetSafe : Ch.Meaning.Safe target Measure.Set.univ) :
    Core.Law.LawAnswer (invariantAt encode current) target where
  exhibit := Phrase.ret (.var .head)
  holds := by
    have staySafe : Ch.Meaning.Safe (Phrase.ret (.var .head) : Code (current :: context) .prob current)
        Measure.Set.univ := Ch.Meaning.Safe.ret (Ch.Meaning.Safe.var _)
    refine ⟨_, _, Core.Law.lawDenotation target targetSafe, fun x => ?_, ⟨staySafe, rfl⟩⟩
    have unit : sectionLaw (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .prob _)
        (Ch.Meaning.Safe.Meaning.meaning (Phrase.ret (.var .head)) staySafe)) (encode x) =
        SFinite.unit (space current) :=
      Hom.ext fun value =>
        ((congrArg (Ch.Meaning.Space.Monad.Laws.embed .prob (space current))
          (Ch.Meaning.Safe.Rules.ret_everywhere_of _ staySafe (Ch.Meaning.Safe.var _)
            ((value, encode x) : (environment (current :: context)).Carrier))).trans
          (Ch.Meaning.Space.Laws.embed_unit .prob _)).trans
          (congrArg (SFinite.pure (space current)) (Ch.Meaning.Safe.Values.var_apply _ _ _))
    exact unit ▸ SFinite.bind_unit _

end RePPL.Inference.MCMC.Invariant.Law
