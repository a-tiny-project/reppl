module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Plan.At
public import RePPL.Ch.Syntax.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Summary.At

open Probability Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Inference.ADEV.Plan

variable {context : Ctx} {grade grade' : Grade} {ty : Ty}
  {code : Code context grade ty} {code' : Code context grade' ty}
  {side : Side} {loss : Rules.LossAt context ty side}

/-- Law-level rewrite fill transporting a built target across a kernel equality
on a domain covering the loss's domain. -/
@[trust_claim] noncomputable def rewriteFillAt {domain : (environment context).Carrier → Prop}
    (safe : Safe code Measure.Set.univ)
    (built : BuiltAt code' loss)
    (same : ∀ input, domain input →
      Code.kernelAt code safe input = Code.kernelAt code' built.safe input)
    (within : ∀ input, loss.domain input → domain input) :
    BuiltAt code loss :=
  BuiltAt.ofRewrite within built same

/-- Binding a pure value of arbitrary type `first` (including higher-order
closures) has the same law kernel as substituting the value directly into the
continuation. -/
@[trust_claim] theorem bind_ret_kernelAt {first : Ty} {right : Grade}
    {value : context ⊢ first} {continuation : Code (first :: context) right ty}
    (pure : Pure value)
    (continuationSafe : Safe continuation Measure.Set.univ)
    (sourceSafe : Safe (.bind (.ret value) continuation) Measure.Set.univ)
    (targetSafe : Safe (continuation.subst (Substitution.single value)) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Code.kernelAt (.bind (.ret value) continuation) sourceSafe input =
      Code.kernelAt (continuation.subst (Substitution.single value)) targetSafe input := by
  have valueSafe := Safe.of_pure pure Measure.Set.univ
  rw [Code.kernelAt_ret_bind value continuation sourceSafe valueSafe continuationSafe input]
  change (Space.Monad.Laws.embed right (space ty)
      (Safe.Meaning.meaning continuation continuationSafe
        (Safe.Meaning.meaning value valueSafe input, input))).val =
    (Space.Monad.Laws.embed right (space ty)
      (Safe.Meaning.meaning (continuation.subst (Substitution.single value)) targetSafe input)).val
  congr 2
  symm
  refine Safe.Meaning.subst_at continuation continuationSafe (Substitution.single value)
    (fun {_} boundVar => by
      cases boundVar with
      | head => exact valueSafe
      | tail inner => exact Safe.var inner)
    targetSafe input (Safe.Meaning.meaning value valueSafe input, input) ?_
  intro _ boundVar
  cases boundVar with
  | head => rfl
  | tail inner => exact Safe.Values.var_apply inner _ _

/-- Law-level bind-of-return fill: builds `.bind (.ret value) continuation` from
a build of the substituted continuation, with zero `FirstOrder` premise on the
bound type `first` or surrounding `context`. -/
@[trust_claim] noncomputable def bindReturnFillAt {first : Ty} {right : Grade}
    {value : context ⊢ first} {continuation : Code (first :: context) right ty}
    (pure : Pure value)
    (continuationSafe : Safe continuation Measure.Set.univ)
    (built : BuiltAt (continuation.subst (Substitution.single value)) loss) :
    BuiltAt (.bind (.ret value) continuation) loss :=
  BuiltAt.ofRewrite
    (safe := Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.of_pure pure Measure.Set.univ))
      continuationSafe)
    (domain := fun _ => True)
    (fun _ _ => trivial)
    built
    (fun input _ => bind_ret_kernelAt pure continuationSafe _ built.safe input)

/-- Binding a real function application whose meaning agrees everywhere with a
pure row shares its law kernel with binding the row, at any QBS context. -/
@[trust_claim] theorem call_ret_kernelAt {right : Grade}
    {function : Val context (.arrow (.real .all) (.real .all))}
    {argument row : context ⊢ ℝ}
    {continuation : Code (.real .all :: context) right ty}
    (functionPure : Pure function) (argumentPure : Pure argument) (rowPure : Pure row)
    (agrees : ∀ input,
      Safe.Meaning.meaning function (Safe.of_pure functionPure Measure.Set.univ) input
          (Safe.Meaning.meaning argument (Safe.of_pure argumentPure Measure.Set.univ) input) =
        Safe.Meaning.meaning row (Safe.of_pure rowPure Measure.Set.univ) input)
    (continuationSafe : Safe continuation Measure.Set.univ)
    (sourceSafe : Safe (.bind (.ret (.app function argument)) continuation) Measure.Set.univ)
    (targetSafe : Safe (.bind (.ret row) continuation) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Code.kernelAt (.bind (.ret (.app function argument)) continuation) sourceSafe input =
      Code.kernelAt (.bind (.ret row) continuation) targetSafe input := by
  have appSafe : Safe (Phrase.app function argument) Measure.Set.univ :=
    Safe.app (Safe.of_pure functionPure Measure.Set.univ)
      (Safe.of_pure argumentPure Measure.Set.univ)
  have rowSafe := Safe.of_pure rowPure Measure.Set.univ
  rw [Code.kernelAt_ret_bind (.app function argument) continuation sourceSafe appSafe
      continuationSafe input,
    Code.kernelAt_ret_bind row continuation targetSafe rowSafe continuationSafe input,
    Safe.Values.app_apply function argument appSafe (Safe.of_pure functionPure Measure.Set.univ)
      (Safe.of_pure argumentPure Measure.Set.univ) input,
    agrees input]

/-- Law-level library-call fill at arbitrary QBS `context` and result type `ty`. -/
@[trust_claim] noncomputable def callReturnFillAt {right : Grade}
    {function : Val context (.arrow (.real .all) (.real .all))}
    {argument row : context ⊢ ℝ}
    {continuation : Code (.real .all :: context) right ty}
    (functionPure : Pure function) (argumentPure : Pure argument) (rowPure : Pure row)
    (agrees : ∀ input,
      Safe.Meaning.meaning function (Safe.of_pure functionPure Measure.Set.univ) input
          (Safe.Meaning.meaning argument (Safe.of_pure argumentPure Measure.Set.univ) input) =
        Safe.Meaning.meaning row (Safe.of_pure rowPure Measure.Set.univ) input)
    (continuationSafe : Safe continuation Measure.Set.univ)
    (built : BuiltAt (.bind (.ret row) continuation) loss) :
    BuiltAt (.bind (.ret (.app function argument)) continuation) loss :=
  BuiltAt.ofRewrite
    (safe := Safe.Meaning.bind_safe _ _
      (Safe.ret (Safe.app (Safe.of_pure functionPure Measure.Set.univ)
        (Safe.of_pure argumentPure Measure.Set.univ)))
      continuationSafe)
    (domain := fun _ => True)
    (fun _ _ => trivial)
    built
    (fun input _ =>
      call_ret_kernelAt functionPure argumentPure rowPure agrees continuationSafe _ built.safe input)

end RePPL.Inference.ADEV.Summary.At
