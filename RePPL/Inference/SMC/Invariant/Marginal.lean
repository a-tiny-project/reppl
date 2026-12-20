module

public import RePPL.Inference.MCMC.Invariant.Law
public meta import RePPL.Inference.Core.Tactic.SiteFold
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim

@[expose] public section

/-!
# Marginal invariance at the law

`marginalInvariantAt` asks for probability code on a state that carries an
auxiliary value beside the current one, a kernel on `current × auxiliary`,
that leaves some law on such pairs fixed at every environment an encoding
reaches, with the target's law as that law's first marginal. A chain run on
the pairs and read at its first component then targets the target. This is
the contract of auxiliary-variable samplers, such as pseudo-marginal
Metropolis–Hastings, whose auxiliary is a weight estimate. It is stated on the
general meaning, at any context, current type and auxiliary type.

An invariant kernel for an extended program whose first marginal is the
target answers it, with the same code (`marginalAt`).
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Invariant.Marginal

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)

variable {context : Ctx} {current auxiliary : Ty} {X : Core.Law.QSpace}

/-- Request a kernel on pairs of a current value and an auxiliary value that
fixes, at every parameter, a law on pairs whose first marginal is the
target's law at the encoded environment. -/
noncomputable def marginalInvariantAt (encode : Hom X (environment context)) (current auxiliary : Ty) :
    Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  Core.Request.request
    (Exact.Law.lawInterface (.product current auxiliary :: context) (.product current auxiliary))
    fun target kernel =>
      ∀ x, ∃ extended : SFinite.Law (space (.product current auxiliary)),
        SFinite.bind extended (sectionLaw kernel (encode x)) = extended ∧
          SFinite.map (Space.first (space current) (space auxiliary)) extended = target (encode x)

request_facts {
  key := ``marginalInvariantAt
  category := some .invariant }

request_reading {
  key := ``marginalInvariantAt
  answer := ``marginalInvariantAt
  constant := ``marginalInvariantAt
  programs := #[`target]
  explanation := "Auxiliary-variable Markov transition kernel on state-auxiliary pairs leaving an extended law invariant whose first marginal equals the target measure at every parameter."
  reading := {
    noun := "an auxiliary-variable Markov step for `{program}`"
    run := "each run updates a state together with auxiliary variables while preserving the target as the first marginal"
    returns := "a state-auxiliary pair `(x', u')` whose first component targets `{value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. `{answer}` leaves an extended joint distribution over states \
      and auxiliary variables invariant whose first marginal equals ⟦`{program}` θ⟧. Reading \
      the first coordinate of the chain therefore targets ⟦`{program}` θ⟧." } }

/-- A kernel invariant for an extended program answers marginal invariance
for any target that is the extended program's first marginal at every
encoded environment, with the same code. -/
@[macro_inline, trust_claim] def marginalAt {encode : Hom X (environment context)}
    {grade extendedGrade : Grade} {target : Code context grade current}
    {extended : Code context extendedGrade (.product current auxiliary)}
    (invariant : Core.Law.LawAnswer (invariantAt encode (.product current auxiliary)) extended)
    (marginal : ∀ (targetSafe : Safe target Measure.Set.univ)
      (extendedSafe : Safe extended Measure.Set.univ) x,
      SFinite.map (Space.first (space current) (space auxiliary))
          (Laws.embed extendedGrade (space (.product current auxiliary))
            (meaning extended extendedSafe (encode x))) =
        Laws.embed grade (space current) (meaning target targetSafe (encode x)))
    (targetSafe : Safe target Measure.Set.univ := by derive) :
    Core.Law.LawAnswer (marginalInvariantAt encode current auxiliary) target where
  exhibit := invariant.exhibit
  holds := by
    obtain ⟨_, kernel, ⟨extendedSafe, rfl⟩, fixed, realizes⟩ := invariant.holds
    exact ⟨_, kernel, Core.Law.lawDenotation target targetSafe,
      fun x => ⟨_, fixed x, marginal targetSafe extendedSafe x⟩, realizes⟩

end RePPL.Inference.SMC.Invariant.Marginal
