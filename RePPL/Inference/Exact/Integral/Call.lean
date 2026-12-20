module

public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Ch.Meaning.Safe.Images.Lookup
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.Real Probability.QuasiBorel
open Law.Continuous.Law (IntegralAnswer)

variable {Γ Δ : Ctx} {X : Core.Law.QSpace} {encode : Hom X (environment Γ)}
  {g : Grade} {A : Ty} {model : Code Γ g A} {f : (space A).Carrier → ENNReal}

/-- Reuse an integral or mass at a call to its model. The expected type
supplies the call's arguments. The scalar reads those same arguments.

For example, in `integrateAfter (atCall byDecision)`, a block with one
Boolean input can use the same precomputed answer inside a caller with extra
real parameters. A restricted encoding only needs to reach the argument
values this call can pass. -/
@[api extending, macro_inline, trust_claim] def atCall (answer : IntegralAnswer encode model f)
    {args : Assignment Δ Γ}
    (pure : ∀ {t : Ty} (v : Var Γ t), Pure (args.get v) := by
      repeat' first
        | exact RePPL.Ch.Syntax.Binding.Assignment.pure_nil
        | refine RePPL.Ch.Syntax.Binding.Assignment.pure_cons (by rfl) ?_
      all_goals fail "supply a proof that the call arguments are pure")
    (covers : ∀ point, ∃ x, encode x =
        Safe.Images.argumentMap args.substitution (fun v => Safe.of_pure (pure v) _) point := by
      first
      | exact RePPL.Inference.Exact.Encoded.closed_covers _ _
      | exact fun point => ⟨_, rfl⟩
      | fail "supply a proof that the integral covers the arguments of this call") :
    IntegralAnswer (Hom.identity (environment Δ)) (model.call args) f :=
  IntegralAnswer.subst args.substitution (fun v _ => pure v)
    (fun v => Safe.of_pure (pure v) _) id
    (Safe.Images.argumentMap_lookup args.substitution (fun v => Safe.of_pure (pure v) _))
    (Integral.Law.reencode answer covers)

end RePPL.Inference.Exact
