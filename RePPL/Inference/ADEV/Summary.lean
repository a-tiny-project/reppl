module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Sound
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.Memo.Carrier
meta import Trust.Claim

@[expose] public section

/-! What `derive` fills the ADEV fold's cuts with.

The fold offers every node as a cut, and `derive` fills one of three ways. A
registered summary `… → Built environment result (f args) loss` is the whole
`Built` at a call of `f`. A registered rewrite `(i).kernel = (j).kernel`, holding on a domain
that contains the site's, moves the site to the rewrite's right side: the fold
builds that program, and soundness, which reads a source only through its kernel
and only in the loss's domain, transports back to the left. Otherwise
`derive` takes the rule's own premises.

`rewriteFill` is the second fill, stated at the fold's own premise so that the
site it leaves is again a fold site. The rewrite holds on a domain of inputs,
and the site asks it on its loss's domain, which must lie inside. A global
rewrite reaches it as one kernel equation or pointwise:
`RewriteForm.kernel_pointwise` turns the first into the second, and
`RewriteForm.pointwise_onDomain` reads the second as holding on every input.

The directional plan adds one premise to the fold's: every line through a
valid parameter stays valid for a while. `DirectionalNeighborhood.of_forall`
closes it when every parameter is valid, which is the only case `derive` decides.

A call of a named function elaborates to `f.call args`, and a function whose body
is itself a call makes a call through a call, `(g.call a₀).call a`. That site
is keyed by no function. `Phrase.call_call` makes it one call,
`g.call (a₀.subst a.substitution)`. `Assignment.subst_cons` and
`Assignment.subst_nil` push the composed substitution through it, so the site is
again a call of `g` at substituted arguments, the shape a summary on `g` names.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Summary

open Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ctx} {grade grade' : Grade} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {code : Code context grade ty} {code' : Code context grade' ty}
  {side : Side} {loss : Rules.Loss context result side}

/-- Build a program from a build of another whose kernel agrees with it on a
domain containing the loss's. The source is the rewrite's, and the generated
program and its soundness are the other's: soundness reads the source only near
the origin of a related curve that stays in the loss's domain. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Plan.Built.ofRewrite
    {source : FirstOrderInterpretation environment result code}
    {target : FirstOrderInterpretation environment result code'} {domain : Env base context → Prop}
    (within : ∀ input, loss.domain input → domain input)
    (same : ∀ input, domain input → (source).kernel input = (target).kernel input)
    (built : Plan.Built environment result code' loss) :
    Plan.Built environment result code loss where
  interpretation := source
  generated := built.generated
  sound := Rules.Sound.transport_on within (fun input inside => (same input inside).symm)
    built.sound

/-- The rewrite fill: a registered rewrite from `code` to `code'` that holds on
`domain`, the site's loss asked only inside that domain, then the fold's premise
at `code'`. The domain comes first from the rewrite, and the site's domain is
then checked against it. -/
@[trust_claim] noncomputable def rewriteFill {domain : Env base context → Prop}
    (source : FirstOrderInterpretation environment result code)
    (target : FirstOrderInterpretation environment result code')
    (same : ∀ input, domain input → (source).kernel input = (target).kernel input)
    (within : ∀ input, loss.domain input → domain input)
    (premise : (Plan.adevBuild code' environment result loss).Premise) :
    Plan.Built environment result code loss :=
  Plan.Built.ofRewrite within same
    ((Plan.adevBuild code' environment result loss).reconstruct premise)

/-! ### A bind of a returned value -/

/-- A bind of a returned value reads its continuation at the value: the return
is a Dirac mass, and binding a Dirac mass reads the continuation at its point.
Each program's kernel is unique, so the equation holds of every pair of
interpretations. -/
@[trust_claim] theorem bind_ret_kernel {first : Ty} {right : Grade} {firstType : FirstOrder first}
    {value : context ⊢ first} {continuation : Code (first :: context) right ty}
    (pure : Pure value)
    (continuationInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons firstType environment) result continuation)
    (source : FirstOrderInterpretation environment result (.bind (.ret value) continuation))
    (target : FirstOrderInterpretation environment result
      (continuation.subst (Binding.Substitution.single value)))
    (input : Env base context) : (source).kernel input = (target).kernel input := by
  have point := FirstOrderInterpretation.kernel_bind_point firstType source
    (FirstOrderInterpretation.ret pure) continuationInterpretation
    (FirstOrderInterpretation.kernel_ret_eval pure _ input)
  have substitutionPure : ∀ {ty : Ty} (boundVar : Var (first :: context) ty),
      Pure (Binding.Substitution.single value boundVar) :=
    (MeasurableSubstitution.single firstType (Evidence.valueMeasurable environment firstType value pure)).pure
  have substitution := FirstOrderInterpretation.kernel_subst_apply target continuationInterpretation
    substitutionPure (fun boundVar => Meaning.Safe.of_pure (substitutionPure boundVar) _) input
  rw [point, substitution, Binding.Substitution.eval_single]

/-- The bind-of-return fill: a bind whose source returns a value is built as
its continuation with the value substituted. The fold recurses on syntax, and
the substituted continuation is not a subterm, so `derive` takes this step at
the bind's cut. The site keeps the bind's interpretation, and soundness moves
back from the substituted program along `bind_ret_kernel`, which holds at every
input. -/
@[trust_claim] noncomputable def bindReturnFill {first : Ty} {right : Grade}
    (firstType : FirstOrder first) {value : context ⊢ first}
    {continuation : Code (first :: context) right ty}
    (pure : Pure value)
    (continuationInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons firstType environment) result continuation)
    (premise : (Plan.adevBuild (continuation.subst (Binding.Substitution.single value)) environment
      result loss).Premise) :
    Plan.Built environment result (.bind (.ret value) continuation) loss :=
  Plan.Built.ofRewrite
    (source := (FirstOrderInterpretation.ret (e := environment) (o := firstType) (value := value)
        pure).bind
      continuationInterpretation)
    (target := continuationInterpretation.subst environment _ fun boundVar =>
      Meaning.Safe.of_pure
        ((MeasurableSubstitution.single firstType (Evidence.valueMeasurable environment firstType value pure)).pure
          boundVar) _)
    (domain := fun _ => True) (fun _ _ => trivial)
    (fun input _ => bind_ret_kernel (firstType := firstType) pure continuationInterpretation _ _ input)
    ((Plan.adevBuild (continuation.subst (Binding.Substitution.single value)) environment result
        loss).reconstruct
      premise)

/-- The fill generates the substituted continuation's program. -/
@[trust_claim] theorem bindReturnFill_generated {first : Ty} {right : Grade}
    (firstType : FirstOrder first) {value : context ⊢ first}
    {continuation : Code (first :: context) right ty}
    (pure : Pure value)
    (continuationInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons firstType environment) result continuation)
    (premise : (Plan.adevBuild (continuation.subst (Binding.Substitution.single value)) environment
      result loss).Premise) :
    (bindReturnFill firstType pure continuationInterpretation premise).generated =
      ((Plan.adevBuild (continuation.subst (Binding.Substitution.single value)) environment result
          loss).reconstruct
        premise).generated :=
  rfl

/-! ### A library call with a row -/

/-- A let of a library call reads its continuation at the call's value, as a
let of a returned value reads it at that value. So when a value `row` agrees
with the call at every input, the two lets have one kernel. -/
@[trust_claim] theorem call_ret_kernel {right : Grade}
    {function : Val context (.arrow (.real .all) (.real .all))} {argument row : context ⊢ ℝ}
    {continuation : Code (.real .all :: context) right ty} (functionPure : Pure function)
    (argumentPure : Pure argument) (rowPure : Pure row)
    (agrees : ∀ input,
      function.eval base functionPure input (argument.eval base argumentPure input) =
        row.eval base rowPure input)
    (continuationInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .all) environment) result continuation)
    (source : FirstOrderInterpretation environment result
      (.bind (.ret (.app function argument)) continuation))
    (target : FirstOrderInterpretation environment result (.bind (.ret row) continuation))
    (input : Env base context) : (source).kernel input = (target).kernel input := by
  have applicationPure : Pure (Phrase.app function argument) :=
    Bool.and_eq_true_iff.mpr ⟨functionPure, argumentPure⟩
  rw [FirstOrderInterpretation.kernel_ret_bind (.real .all) applicationPure source
      continuationInterpretation,
    FirstOrderInterpretation.kernel_ret_bind (.real .all) rowPure target
      continuationInterpretation]
  simp only [phrase_eval]
  rw [agrees]

/-- The exponential's row: the positive exponential of the argument, read as
a real, agrees with the library call at every input. -/
@[trust_claim] theorem expRow_agrees {argument : context ⊢ ℝ} (argumentPure : Pure argument)
    (rowPure : Pure (.widen (d := .positive) (e := .all) rfl (.exp argument) : context ⊢ ℝ))
    (input : Env base context) :
    (⟨Probability.Analysis.exp (argument.eval base argumentPure input).val, trivial⟩ : base.Refined
        .all) =
      (.widen (d := .positive) (e := .all) rfl (.exp argument) : context ⊢ ℝ).eval base rowPure
        input := by
  simp only [phrase_eval, UnaryOp.eval, base]

/-- π's row: the positive π, read as a real, agrees with the library call at
every input. -/
@[trust_claim] theorem piRow_agrees {argument : context ⊢ ℝ} (argumentPure : Pure argument)
    (rowPure : Pure (.widen (d := .positive) (e := .all) rfl .pi : context ⊢ ℝ))
    (input : Env base context) :
    (⟨(fun _ : selection.Carrier => Probability.Analysis.pi)
          (argument.eval base argumentPure input).val,
        trivial⟩ : base.Refined .all) =
      (.widen (d := .positive) (e := .all) rfl .pi : context ⊢ ℝ).eval base rowPure input := by
  simp only [phrase_eval, UnaryOp.eval, NullaryOp.eval, base]

/-- The library-call fill: a let of a library call is built as a let of a row
that agrees with the call, and the fold continues there. The row is a returned
value, so the let is then a bind of a returned value, which `bindReturnFill`
substitutes. The site keeps the call's interpretation, and soundness moves back
along `call_ret_kernel`, which holds at every input. -/
@[trust_claim] noncomputable def callReturnFill {right : Grade}
    {function : Val context (.arrow (.real .all) (.real .all))} {argument row : context ⊢ ℝ}
    {continuation : Code (.real .all :: context) right ty} (functionPure : Pure function)
    (argumentPure : Pure argument) (rowPure : Pure row)
    (agrees : ∀ input,
      function.eval base functionPure input (argument.eval base argumentPure input) =
        row.eval base rowPure input)
    (continuationInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .all) environment) result continuation)
    (premise : (Plan.adevBuild (.bind (.ret row) continuation) environment result loss).Premise) :
    Plan.Built environment result (.bind (.ret (.app function argument)) continuation) loss :=
  Plan.Built.ofRewrite
    (source := (FirstOrderInterpretation.ret (e := environment) (o := .real .all)
        (value := .app function argument)
        (show Pure (.app function argument)
          from Bool.and_eq_true_iff.mpr ⟨functionPure, argumentPure⟩)).bind
      continuationInterpretation)
    (target := (FirstOrderInterpretation.ret (e := environment) (o := .real .all) (value := row)
        rowPure).bind
      continuationInterpretation)
    (domain := fun _ => True) (fun _ _ => trivial)
    (fun input _ =>
      call_ret_kernel functionPure argumentPure rowPure agrees continuationInterpretation _ _ input)
    ((Plan.adevBuild (.bind (.ret row) continuation) environment result loss).reconstruct premise)

end RePPL.Inference.ADEV.Summary
