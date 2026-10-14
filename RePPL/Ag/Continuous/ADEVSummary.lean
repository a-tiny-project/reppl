import RePPL.Ag.Continuous.ADEV.Sound
import RePPL.Ch.Surface
import RePPL.Ch.Semantics.Memo
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! What `derive` fills the ADEV fold's cuts with.

The fold offers every node as a cut, and `derive` fills one of three ways. A
registered summary `… → Built environment result (f args) loss` is the whole
`Built` at a call of `f`. A registered rewrite `⟦i⟧ = ⟦j⟧`, holding on a domain
that contains the site's, moves the site to the rewrite's right side: the fold
builds that program, and soundness, which reads a source only through its kernel
and only in the loss's domain, transports back to the left. Otherwise
`derive` takes the rule's own premises.

`rewriteFill` is the second fill, stated at the fold's own premise so that the
site it leaves is again a fold site. The rewrite holds on a domain of inputs,
and the site asks it on its loss's domain, which must lie inside. A global
rewrite reaches it as one kernel equation or pointwise: `pointwise` turns the
first into the second, and `globally` reads the second as holding on every
input.

The directional plan adds one premise to the fold's: every line through a
valid parameter stays valid for a while. `neighborhood_of_forall` closes it
when every parameter is valid, which is the only case `derive` decides.

A call of a named function elaborates to `f.subst σ`, and a function whose body
is itself a call makes a call through a call, `(g.subst σ₀).subst σ`. That site
is keyed by no function. `Phrase.subst_comp` makes it one call,
`g.subst (σ₀.comp σ)`. A call's substitution is `comp (lift τ) (single b)`,
with `τ` the earlier parameters' call down to `Surface.closedSubstitution`.
`call_form_comp` and `closed_comp` push the composed substitution through it, so
the site is again a call of `g` at substituted arguments, the shape a summary on
`g` names.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics

variable {context : Ctx} {grade grade' : Grade} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {code : Code context grade ty} {code' : Code context grade' ty}
  {side : Side} {loss : Loss context result side}

/-- A kernel equation read at every environment. -/
@[trust_claim] theorem pointwise {source : Interpretation environment result code}
    {target : Interpretation environment result code'} (same : ⟦source⟧ = ⟦target⟧) :
    ∀ input, ⟦source⟧ input = ⟦target⟧ input :=
  fun _ => same ▸ rfl

/-- Build a program from a build of another whose kernel agrees with it on a
domain containing the loss's. The source is the rewrite's, and the generated
program and its soundness are the other's: soundness reads the source only near
the origin of a related curve that stays in the loss's domain. -/
@[trust_claim] noncomputable def Built.ofRewrite {source : Interpretation environment result code}
    {target : Interpretation environment result code'} {domain : Env base context → Prop}
    (within : ∀ input, loss.domain input → domain input)
    (same : ∀ input, domain input → ⟦source⟧ input = ⟦target⟧ input)
    (built : Built environment result code' loss) : Built environment result code loss where
  interpretation := source
  generated := built.generated
  sound := Sound.transport_on within
    (fun input inside => by
      rw [same input inside]
      exact congrArg (·.toFun input) (Interpretation.unique built.interpretation target))
    built.sound

/-- A rewrite that holds at every input holds on the domain of every input. -/
@[trust_claim] theorem globally {source : Interpretation environment result code}
    {target : Interpretation environment result code'}
    (same : ∀ input, ⟦source⟧ input = ⟦target⟧ input) :
    ∀ input, (fun _ => True) input → ⟦source⟧ input = ⟦target⟧ input :=
  fun input _ => same input

/-- The rewrite fill: a registered rewrite from `code` to `code'` that holds on
`domain`, the site's loss asked only inside that domain, then the fold's premise
at `code'`. The domain comes first from the rewrite, and the site's domain is
then checked against it. -/
@[trust_claim] noncomputable def rewriteFill {domain : Env base context → Prop}
    (source : Interpretation environment result code)
    (target : Interpretation environment result code')
    (same : ∀ input, domain input → ⟦source⟧ input = ⟦target⟧ input)
    (within : ∀ input, loss.domain input → domain input)
    (premise : (adevBuild code' environment result loss).Premise) :
    Built environment result code loss :=
  Built.ofRewrite within same ((adevBuild code' environment result loss).reconstruct premise)

/-! ### A bind of a returned value -/

/-- A bind of a returned value reads its continuation at the value: the return
is a Dirac mass, and binding a Dirac mass reads the continuation at its point.
Each program's kernel is unique, so the equation holds of every pair of
interpretations. -/
@[trust_claim] theorem bind_ret_kernel {first : Ty} {right : Grade} {firstType : FirstOrder first}
    {value : context ⊢ first} {continuation : Code (first :: context) right ty}
    (evidence : ValueEvidence environment firstType value)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (source : Interpretation environment result (.bind (.ret value) continuation))
    (target : Interpretation environment result
      (continuation.subst (Ch.Substitution.single value)))
    (input : Env base context) : ⟦source⟧ input = ⟦target⟧ input := by
  show source.meaning.kernel input = target.meaning.kernel input
  rw [Interpretation.unique source
      (.bind (.ret value evidence.measurable) continuationInterpretation),
    Interpretation.unique target (continuationInterpretation.subst environment _
      (MeasurableSubstitution.single firstType evidence.measurable))]
  show ((Meaning.ret value evidence.measurable).bind _).kernel input = _
  rw [Meaning.ret_bind_apply, Interpretation.subst_apply, Ch.Substitution.eval_single]

/-- The bind-of-return fill: a bind whose source returns a value is built as
its continuation with the value substituted. The fold recurses on syntax, and
the substituted continuation is not a subterm, so `derive` takes this step at
the bind's cut. The site keeps the bind's interpretation, and soundness moves
back from the substituted program along `bind_ret_kernel`, which holds at every
input. -/
@[trust_claim] noncomputable def bindReturnFill {first : Ty} {right : Grade} (firstType : FirstOrder first)
    {value : context ⊢ first} {continuation : Code (first :: context) right ty}
    (evidence : ValueEvidence environment firstType value)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (premise : (adevBuild (continuation.subst (Ch.Substitution.single value))
      environment result loss).Premise) :
    Built environment result (.bind (.ret value) continuation) loss :=
  Built.ofRewrite (source := .bind (.ret value evidence.measurable) continuationInterpretation)
    (target := continuationInterpretation.subst environment _
      (MeasurableSubstitution.single firstType evidence.measurable))
    (domain := fun _ => True) (fun _ _ => trivial)
    (fun input _ => bind_ret_kernel evidence continuationInterpretation _ _ input)
    ((adevBuild (continuation.subst (Ch.Substitution.single value)) environment result
      loss).reconstruct premise)

/-- The fill generates the substituted continuation's program. -/
@[trust_claim] theorem bindReturnFill_generated {first : Ty} {right : Grade} (firstType : FirstOrder first)
    {value : context ⊢ first} {continuation : Code (first :: context) right ty}
    (evidence : ValueEvidence environment firstType value)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (premise : (adevBuild (continuation.subst (Ch.Substitution.single value))
      environment result loss).Premise) :
    (bindReturnFill firstType evidence continuationInterpretation premise).generated =
      ((adevBuild (continuation.subst (Ch.Substitution.single value)) environment result
        loss).reconstruct premise).generated :=
  rfl

/-! ### A library call with a row -/

/-- A let of a library call reads its continuation at the call's value, as a
let of a returned value reads it at that value. So when a value `row` agrees
with the call at every input, the two lets have one kernel. -/
@[trust_claim] theorem call_ret_kernel {right : Grade} {function : RealFunction} {argument row : context ⊢ ℝ}
    {continuation : Code (.real :: context) right ty}
    (evidence : ValueEvidence environment .real argument)
    (rowEvidence : ValueEvidence environment .real row)
    (agrees : ∀ input, realFunction function (argument.eval base evidence.pure input) =
      row.eval base rowEvidence.pure input)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons .real environment) result continuation)
    (source : Interpretation environment result (.bind (.realFn function argument) continuation))
    (target : Interpretation environment result (.bind (.ret row) continuation))
    (input : Env base context) : ⟦source⟧ input = ⟦target⟧ input := by
  show source.meaning.kernel input = target.meaning.kernel input
  rw [Interpretation.unique source
      ((Interpretation.realFn function argument evidence.measurable).bind
        continuationInterpretation),
    Interpretation.unique target
      ((Interpretation.ret row rowEvidence.measurable).bind continuationInterpretation),
    Interpretation.realFn_bind_apply]
  show _ = ((Meaning.ret row rowEvidence.measurable).bind _).kernel input
  rw [Meaning.ret_bind_apply, agrees]

/-- The library-call fill: a let of a library call is built as a let of a row
that agrees with the call, and the fold continues there. The row is a returned
value, so the let is then a bind of a returned value, which `bindReturnFill`
substitutes. The site keeps the call's interpretation, and soundness moves back
along `call_ret_kernel`, which holds at every input. -/
@[trust_claim] noncomputable def callReturnFill {right : Grade} {function : RealFunction}
    {argument row : context ⊢ ℝ} {continuation : Code (.real :: context) right ty}
    (evidence : ValueEvidence environment .real argument)
    (rowEvidence : ValueEvidence environment .real row)
    (agrees : ∀ input, realFunction function (argument.eval base evidence.pure input) =
      row.eval base rowEvidence.pure input)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons .real environment) result continuation)
    (premise : (adevBuild (.bind (.ret row) continuation) environment result loss).Premise) :
    Built environment result (.bind (.realFn function argument) continuation) loss :=
  Built.ofRewrite
    (source := (Interpretation.realFn function argument evidence.measurable).bind
      continuationInterpretation)
    (target := (Interpretation.ret row rowEvidence.measurable).bind continuationInterpretation)
    (domain := fun _ => True) (fun _ _ => trivial)
    (fun input _ => call_ret_kernel evidence rowEvidence agrees continuationInterpretation _ _
      input)
    ((adevBuild (.bind (.ret row) continuation) environment result loss).reconstruct premise)

/-- Every line through a valid parameter stays valid when every parameter is. -/
@[trust_claim] theorem neighborhood_of_forall {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
    (everywhere : ∀ point, valid point) :
    ∀ point : { point // valid point }, DirectionalNeighborhood euclidean valid point.val :=
  fun _ _ => ⟨one, one_positive, fun _ _ => everywhere _⟩

/-! ### A call through a call -/

/-- A call's substitution followed by another is a call at the substituted
argument, whose earlier parameters are followed the same way. -/
@[trust_claim] theorem call_form_comp {source middle target : Ctx} {bound : Ty}
    (rest : Substitution source middle) (argument : middle ⊢ bound)
    (after : Substitution middle target) :
    @Substitution.comp (bound :: source) middle target
        (Substitution.comp (Substitution.lift rest) (Substitution.single argument)) after =
      @Substitution.comp (bound :: source) (bound :: target) target
        (Substitution.lift (Substitution.comp rest after))
        (Substitution.single (argument.subst after)) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      have kept := Phrase.subst_single_rename (rest boundVar) argument
      have moved := Phrase.subst_single_rename ((rest boundVar).subst after) (argument.subst after)
      exact (congrArg (fun phrase => Phrase.subst phrase after) kept).trans moved.symm

/-- A closed call has no free parameters, so a substitution after it changes
nothing. -/
@[trust_claim] theorem closed_comp {middle target : Ctx} (after : Substitution middle target) :
    @Substitution.comp [] middle target Surface.closedSubstitution after =
      @Surface.closedSubstitution target := by
  funext ty boundVar
  cases boundVar

end RePPL.Ag.Continuous.ADEV
