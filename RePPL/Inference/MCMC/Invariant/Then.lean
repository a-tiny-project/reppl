module

public import RePPL.Inference.MCMC.Invariant.Law
public import RePPL.Inference.MCMC.Then
meta import Trust.Claim

@[expose] public section

/-!
# Composed steps at the law

`thenProgram first second` runs one kernel program and then another on the
value it returns. It is safe when both are (`thenProgram_safe`), and its
section at an environment is the Kleisli composite of their sections
(`sectionLaw_thenProgram`), at any context and any types: the law of the
first step, bound into the second.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Then

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Then (thenProgram)

variable {context : Ctx} {current middle final : Ty}
  {first : Code (current :: context) .prob middle} {second : Code (middle :: context) .prob final}

/-- Composed steps are safe everywhere when both steps are. -/
@[trust_claim] theorem thenProgram_safe (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    Safe (thenProgram first second) Measure.Set.univ :=
  Safe.bind firstSafe (Safe.rename second _ secondSafe)

/-- Composed steps at one environment compose their sections: the first
step's law, bound into the second step's section. -/
@[trust_claim] theorem sectionLaw_thenProgram (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ)
    (safe : Safe (thenProgram first second) Measure.Set.univ)
    (input : (environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed .prob (space final)) (meaning (thenProgram first second) safe))
        input =
      Hom.comp
        (SFinite.extend
          (sectionLaw (Hom.comp (Laws.embed .prob (space final)) (meaning second secondSafe)) input))
        (sectionLaw (Hom.comp (Laws.embed .prob (space middle)) (meaning first firstSafe)) input) := by
  refine Hom.ext fun value => ?_
  refine (bind_embed_everywhere first _ safe firstSafe (Safe.rename second _ secondSafe)
    (value, input)).trans ?_
  refine congrArg (SFinite.bind _) (Hom.ext fun arrived => ?_)
  exact congrArg (Laws.embed .prob (space final))
    (rename_at second secondSafe (Renaming.lift (Renaming.weaken current))
      (Safe.rename second _ secondSafe)
      ((arrived, value, input) : (environment (middle :: current :: context)).Carrier)
      ((arrived, input) : (environment (middle :: context)).Carrier)
      (Space.Renaming.renamed_agreement (Renaming.weaken current)
        ((value, input) : (environment (current :: context)).Carrier) input (fun _ => rfl)
        arrived))

end RePPL.Inference.MCMC.Invariant.Then
