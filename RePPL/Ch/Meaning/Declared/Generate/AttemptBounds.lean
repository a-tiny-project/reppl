module

public import RePPL.Ch.Meaning.Declared.Generate.AttemptCorrect
public import RePPL.Ch.Meaning.Declared.Generate.Exact
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.AttemptBounds

open Probability Probability.QuasiBorel Meaning.Safe.Meaning Meaning.Space.Types SFinite
open Probability.Real (ENNReal)

@[trust_claim] theorem accepted_mass_le_one {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (code : Syntax.Core.Code context .prob (.sum .unit result)) (safe : Safe code Measure.Set.univ)
    (input : (environment context).Carrier) :
    ENNReal.le
      (mass (space result)
        (meaning (Surface.Derived.Declared.Attempt.accepted code) (AttemptSafe.accepted_safe safe)
          input))
      ENNReal.one := by
  rw [AttemptLaw.accepted_apply code safe input]
  have bounded : MassBound (rejectFailure (space .unit) (unit (space result))) := by
    intro value
    cases value with
    | inl rejected =>
        change ENNReal.le (mass _ (zero _)) ENNReal.one
        rw [mass_zero]
        exact ENNReal.zero_le _
    | inr returned =>
        change ENNReal.le (mass _ (pure _ returned)) ENNReal.one
        rw [mass_pure]
        exact ENNReal.le_refl _
  have bound := bind_mass_le (ofProbability (meaning code safe input))
    (rejectFailure (space .unit) (unit (space result))) bounded
  exact ENNReal.le_trans bound ((ofProbability_univ _).symm ▸ ENNReal.le_refl _)

@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Attempt.AttemptCoalgebra.massBound
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context)
    (safe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ)
    (input : (environment context).Carrier) :
    ∀ sort,
      MassBound (Unfolding.readCoalgebra coalgebra.accepted
        (fun sort => AttemptSafe.accepted_safe (safe sort)) input sort) :=
  fun sort initial => accepted_mass_le_one (coalgebra sort) (safe sort) (initial, input)

@[trust_claim] theorem attemptWithin_mass_le_one {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (fuel : Nat) (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier) :
    ENNReal.le
      (mass _
        (meaning
          (Surface.Derived.Declared.Attempt.accepted
            (Surface.Derived.Declared.Attempt.attemptWithin fuel coalgebra sort initial))
          (AttemptSafe.accepted_safe
            (AttemptSafe.attemptWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe))
          input))
      ENNReal.one := by
  rw [AttemptCorrect.attemptWithin_correct fuel coalgebra coalgebraSafe sort initial initialSafe
      input]
  exact Bounds.generateWithin_mass_le_one fuel coalgebra.accepted
    (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) sort initial initialSafe input
    (coalgebra.massBound coalgebraSafe input)

@[trust_claim] theorem attemptWithin_exact {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (fuel : Nat) (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier) :
    AgreeOn (fun tree => Tree.depth tree ≤ fuel)
      (meaning
        (Surface.Derived.Declared.Attempt.accepted
          (Surface.Derived.Declared.Attempt.attemptWithin fuel coalgebra sort initial))
        (AttemptSafe.accepted_safe
          (AttemptSafe.attemptWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe))
        input)
      (Bounds.generate coalgebra.accepted
        (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) sort initial initialSafe
        input) := by
  rw [AttemptCorrect.attemptWithin_correct fuel coalgebra coalgebraSafe sort initial initialSafe
      input]
  exact Exact.generateWithin_exact fields seed fuel coalgebra.accepted
    (fun sort => AttemptSafe.accepted_safe (coalgebraSafe sort)) sort initial initialSafe input

end RePPL.Ch.Meaning.Declared.Generate.AttemptBounds
