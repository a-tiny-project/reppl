module

public import RePPL.Api
public import RePPL.Inference.Marginal.Frame.Law
public import RePPL.Inference.Marginal.Frame.Plain

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

variable {Γ : Ctx} {A : Ty} {g : Grade}

/-- Executable exhibit structure of a `Collapsed` marginalization answer:
bundles the residual λCh computation `residual : Code Γ grade result`
(retaining only unmarginalized variables and marginal scores), the exit
`Frame`, and the normalized `Prob` `readback : Code (result :: Γ) .prob A`
that samples deferred latents conditionally given the residual output.

As a plain data record, `Collapse` carries no semantic proof on its own. Its
correctness relative to a source law is certified separately by
`Collapse.Realizes`.

Exposed as `collapsed.exhibit` on any `Collapsed M` answer built by
`marginalize` and inspected via `#program`. -/
@[api marginalization]
structure Collapse (Γ : Ctx) (A : Ty) where
  /-- The residual computation’s grade. -/
  grade : Grade
  /-- The residual result type. -/
  result : Ty
  /-- The computation that remains after marginalization. -/
  residual : Code Γ grade result
  /-- The frame that reconstructs the source result and environment. -/
  after : Frame (result :: Γ) (A :: Γ)
  /-- The probabilistic reconstruction of a source result. -/
  readback : Code (result :: Γ) .prob A

namespace Collapse

def program (collapse : Collapse Γ A) := Code.bind collapse.residual collapse.readback

/-- Delivery-realization proposition for a `Collapse Γ A` exhibit against a
target `SFinite` law family `law`: certifies that `collapse.residual` and
`collapse.readback` are globally safe, that `collapse.readback` matches
`collapse.after.readback`, and that `Code.bind collapse.residual collapse.readback`
denotes `law` identically (which also implies equal total mass with `residual`).

Discharged automatically by `J.collapse` and stored inside `Collapsed M`'s
`Answer.realization` proof.

Internal realization predicate of the `Collapsed` request interface. Surface
users obtain it indirectly via `marginalize` and `Collapsed.realizes`. -/
@[api marginalization]
structure Realizes (collapse : Collapse Γ A)
    (law : Hom (environment Γ) (SFinite.object (space A))) : Prop where
  /-- The residual has a law at every input. -/
  residualSafe : Safe collapse.residual Measure.Set.univ
  /-- The readback has a probability law at every input. -/
  readbackSafe : Safe collapse.readback Measure.Set.univ
  /-- The readback is the one specified by the exit frame. -/
  reads : collapse.after.readback = collapse.readback
  /-- The residual followed by readback has the supplied law. -/
  law_eq : law = Marginal.law collapse.program (Safe.bind residualSafe readbackSafe)

namespace Realizes

variable {collapse : Collapse Γ A} {law : Hom (environment Γ) (SFinite.object (space A))}

theorem programSafe (realizes : collapse.Realizes law) : Safe collapse.program Measure.Set.univ :=
  Safe.bind realizes.residualSafe realizes.readbackSafe

theorem mass (realizes : collapse.Realizes law) (input : (environment Γ).Carrier) :
    SFinite.mass _ (law input) =
      SFinite.mass _ (Marginal.law collapse.residual realizes.residualSafe input) := by
  refine (congrArg (fun family : Hom (environment Γ) (SFinite.object (space A)) =>
    SFinite.mass _ (family input)) realizes.law_eq).trans ?_
  refine (congrArg (SFinite.mass _) (Marginal.law_bind collapse.residual collapse.readback
    realizes.programSafe realizes.residualSafe realizes.readbackSafe input)).trans ?_
  exact Marginal.mass_bind_of_belief (Marginal.concentrated_of_forall fun _ => trivial)
    fun _ _ => Marginal.law_mass _ _ _

end Realizes

end Collapse

theorem J.collapse {M : Code Γ g A} {grade : Grade} {result : Ty} {raw : Code Γ grade result}
    {after : Frame (result :: Γ) (A :: Γ)} {exhibit : Collapse Γ A}
    (derivation : J .refl .refl (Frame.same Γ) M raw after)
    (plain : Plain (Collapse.mk grade result raw after after.readback) exhibit) :
    ∃ sourceSafe : Safe M Measure.Set.univ, exhibit.Realizes (Marginal.law M sourceSafe) := by
  cases plain.eq
  obtain ⟨defined, marg⟩ := derivation.holds ⟨trivial, trivial⟩
  exact ⟨marg.sourceSafe, marg.residualSafe, Law.readback_safe after defined, rfl,
    Hom.ext fun input => Law.J.law derivation _ _ input⟩

end RePPL.Inference.Marginal.Frame
