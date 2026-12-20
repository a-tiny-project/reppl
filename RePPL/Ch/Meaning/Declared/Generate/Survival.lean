module

public import RePPL.Ch.Meaning.Declared.Generate.AttemptBounds
public import RePPL.Ch.Meaning.Declared.Generate.Termination
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Survival

open Probability Probability.QuasiBorel Meaning.Safe.Meaning Meaning.Space.Types SFinite
open Probability.Real (ENNReal)

noncomputable def noneMass {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (code : Syntax.Core.Code context .prob (.sum .unit result)) (safe : Safe code Measure.Set.univ)
    (input : (environment context).Carrier) : ENNReal :=
  mass (space .unit)
    (SFinite.bind (ofProbability (meaning code safe input))
      (keepFailure (space .unit) (space result)))

@[trust_claim] theorem noneMass_balance {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (code : Syntax.Core.Code context .prob (.sum .unit result)) (safe : Safe code Measure.Set.univ)
    (input : (environment context).Carrier) :
    ENNReal.add (noneMass code safe input)
        (mass (space result)
          (meaning (Surface.Derived.Declared.Attempt.accepted code) (AttemptSafe.accepted_safe safe)
            input)) = ENNReal.one := by
  unfold noneMass
  rw [AttemptLaw.accepted_apply code safe input]
  exact (failure_balance (ofProbability (meaning code safe input))).trans (ofProbability_univ _)

@[trust_claim] theorem noneMass_eq_deficit {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (code : Syntax.Core.Code context .prob (.sum .unit result)) (safe : Safe code Measure.Set.univ)
    (input : (environment context).Carrier) :
    noneMass code safe input =
      ENNReal.sub ENNReal.one
        (mass (space result)
          (meaning (Surface.Derived.Declared.Attempt.accepted code) (AttemptSafe.accepted_safe safe)
            input)) := by
  have cancellation := ENNReal.add_sub_cancel_right (left := noneMass code safe input)
    (right := mass (space result)
      (meaning (Surface.Derived.Declared.Attempt.accepted code) (AttemptSafe.accepted_safe safe)
        input))
    (ENNReal.finite_of_le (AttemptBounds.accepted_mass_le_one code safe input) True.intro)
  rw [noneMass_balance code safe input] at cancellation
  exact cancellation.symm

@[trust_claim] theorem attemptWithin_none_bound {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) (allowed : Nat → Prop)
    (closed : Termination.ClosedSorts (children := children) allowed)
    (normalized : ∀ sort,
      allowed sort →
        ∀ initial,
          Probability.Measure.Measure.IsProbability (Unfolding.readCoalgebra coalgebra.accepted
            (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) input sort initial).val)
    (factor : ENNReal)
    (expected : ∀ sort,
      allowed sort →
        ∀ initial,
          ENNReal.le
            (Termination.expectedChildren fields seed
              (Unfolding.readCoalgebra coalgebra.accepted
                (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) input)
              sort initial)
            factor)
    (fuel sort : Nat) (valid : allowed sort) (initial : Syntax.Core.Val context seed)
    (initialSafe : Safe initial Measure.Set.univ) :
    ENNReal.le
      (noneMass (Surface.Derived.Declared.Attempt.attemptWithin fuel coalgebra sort initial)
        (AttemptSafe.attemptWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe)
        input)
      (ENNReal.pow factor fuel) := by
  rw [noneMass_eq_deficit,
    AttemptCorrect.attemptWithin_correct fuel coalgebra coalgebraSafe sort initial initialSafe
      input]
  exact Termination.generateWithin_deficit fields seed coalgebra.accepted
    (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) input allowed closed
    (coalgebra.massBound coalgebraSafe input) normalized factor expected fuel sort valid initial
    initialSafe

end RePPL.Ch.Meaning.Declared.Generate.Survival
