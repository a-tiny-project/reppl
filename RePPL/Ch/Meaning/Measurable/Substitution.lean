module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Space.ValueMeasurable
public import RePPL.Ch.Surface.Derived.Retry
public import RePPL.Ch.Meaning.Space.Support
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Refinement
import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Syntax.Binding.Call
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Measurable.Substitution

open Probability.Measure Probability.Real

/-- Typed variable renaming pulls back the complete measurable environment. -/
@[trust_claim] theorem renaming_measurable {source target : Syntax.Core.Ctx}
    (sourceEnvironment : Carrier.Space.FirstOrderContext source)
    (targetEnvironment : Carrier.Space.FirstOrderContext target)
    (contextMap : Syntax.Binding.Renaming source target) :
    MeasurableMap targetEnvironment.space sourceEnvironment.space
      (contextMap.eval Carrier.Base.base) := by
  induction source with
  | nil => exact MeasurableMap.constant _ _ ()
  | cons head tail induction =>
      have first := @Space.ValueMeasurable.var _ _ targetEnvironment (contextMap .head)
      simp only [Space.ValueMeasurable, phrase_eval] at first
      intro set measurable
      exact Space.pair_measurable first
        (induction sourceEnvironment.2 (fun boundVar => contextMap (.tail boundVar))) measurable

/-- Renaming preserves the measurable interpretation of a pure value. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.rename
    {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {sourceEnvironment : Carrier.Space.FirstOrderContext source} {result : Syntax.FirstOrder ty}
    {value : source ⊢ ty} {pure : Syntax.Core.Pure value}
    (measurable : Space.ValueMeasurable sourceEnvironment result value pure)
    (targetEnvironment : Carrier.Space.FirstOrderContext target)
    (contextMap : Syntax.Binding.Renaming source target) :
    Space.ValueMeasurable targetEnvironment result (value.rename contextMap)
      ((value.admitted_rename contextMap).trans pure) := by
  rw [Space.ValueMeasurable, Syntax.Core.Phrase.eval_rename]
  exact MeasurableMap.comp measurable
    (renaming_measurable sourceEnvironment targetEnvironment contextMap)

/-- Pure substituted values determine a measurable map into the exact source
context. -/
@[trust_claim] theorem substitution_measurable {source target : Syntax.Core.Ctx}
    (sourceEnvironment : Carrier.Space.FirstOrderContext source)
    (targetEnvironment : Carrier.Space.FirstOrderContext target)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (pure : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Syntax.Core.Pure (substitution boundVar))
    (values : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Space.ValueMeasurable targetEnvironment (sourceEnvironment.lookup boundVar)
        (substitution boundVar) (pure boundVar)) :
    MeasurableMap targetEnvironment.space sourceEnvironment.space
      (substitution.eval Carrier.Base.base pure) := by
  induction source with
  | nil => exact MeasurableMap.constant _ _ ()
  | cons head tail induction =>
      exact Space.pair_measurable (values .head)
        (induction sourceEnvironment.2 (fun boundVar => substitution (.tail boundVar))
          (fun boundVar => pure (.tail boundVar)) (fun boundVar => values (.tail boundVar)))

/-- The purity of a substituted value, derived from the purity of its parts. -/
theorem subst_pure {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {value : source ⊢ ty}
    (valuePure : Syntax.Core.Pure value)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (pure : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Syntax.Core.Pure (substitution boundVar)) : Syntax.Core.Pure (value.subst substitution) :=
  Space.Support.Supported.subst valuePure substitution
    (Space.Support.SubstitutionSupported.of_pure pure)

/-- The purity of a call, derived from the purity of the callee and of each argument. -/
theorem call_pure {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {value : source ⊢ ty}
    (valuePure : Syntax.Core.Pure value)
    (arguments : RePPL.Ch.Syntax.Binding.Assignment target source)
    (pure : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Syntax.Core.Pure (arguments.get boundVar)) : Syntax.Core.Pure (value.call arguments) :=
  subst_pure valuePure arguments.substitution pure

/-- Hygienic substitution preserves continuous measurability through pure
evaluation. The substituted value is pure because its parts are. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.subst
    {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {sourceEnvironment : Carrier.Space.FirstOrderContext source}
    {targetEnvironment : Carrier.Space.FirstOrderContext target} {result : Syntax.FirstOrder ty}
    {value : source ⊢ ty} {valuePure : Syntax.Core.Pure value}
    (measurable : Space.ValueMeasurable sourceEnvironment result value valuePure)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (pure : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Syntax.Core.Pure (substitution boundVar))
    (values : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Space.ValueMeasurable targetEnvironment (sourceEnvironment.lookup boundVar)
        (substitution boundVar) (pure boundVar)) :
    Space.ValueMeasurable targetEnvironment result (value.subst substitution)
      (subst_pure valuePure substitution pure) := by
  have equal : (value.subst substitution).eval Carrier.Base.base
        (subst_pure valuePure substitution pure) =
      fun input =>
        value.eval Carrier.Base.base valuePure
          (substitution.eval Carrier.Base.base pure input) := by
    funext input
    exact Syntax.Core.Phrase.eval_subst Carrier.Base.base value substitution _ input
      (RePPL.Ch.Syntax.Binding.Substitution.agrees_eval Carrier.Base.base substitution pure input)
      valuePure (subst_pure valuePure substitution pure)
  rw [Space.ValueMeasurable, equal]
  exact measurable.comp
    (substitution_measurable sourceEnvironment targetEnvironment substitution pure values)

/-! ### Measurable substitutions

A substitution whose images are pure and measurable pulls the target
environment back to the source one through `Substitution.eval`. Renaming is the
special case whose images are variables.
-/

/-- A substitution whose every image is a pure value, measurable at the carrier
of the variable it replaces. -/
@[trust_claim] structure MeasurableSubstitution {source target : Syntax.Core.Ctx}
    (sourceEnvironment : Carrier.Space.FirstOrderContext source)
    (targetEnvironment : Carrier.Space.FirstOrderContext target)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target) : Prop where
  pure : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty), Syntax.Core.Pure (substitution boundVar)
  measurable : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
    Space.ValueMeasurable targetEnvironment (sourceEnvironment.lookup boundVar)
      (substitution boundVar) (pure boundVar)

namespace MeasurableSubstitution

/-- A measurable substitution extends beneath a binder with a first-order
carrier. The new variable maps to itself, and every other image is weakened. -/
@[trust_claim] theorem lift {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {sourceEnvironment : Carrier.Space.FirstOrderContext source}
    {targetEnvironment : Carrier.Space.FirstOrderContext target}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution source target}
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (carrier : Syntax.FirstOrder bound) :
    MeasurableSubstitution (Carrier.Space.FirstOrderContext.cons carrier sourceEnvironment)
      (Carrier.Space.FirstOrderContext.cons carrier targetEnvironment)
      (RePPL.Ch.Syntax.Binding.Substitution.lift (bound := bound) substitution) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact carrier.total
    | tail boundVar =>
        exact Space.Support.Supported.rename (measurable.pure boundVar)
          (Syntax.Binding.Renaming.weaken bound)
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact Space.ValueMeasurable.var
          (Carrier.Space.FirstOrderContext.cons carrier targetEnvironment) .head
    | tail boundVar =>
        exact Space.ValueMeasurable.rename (measurable.measurable boundVar)
          (Carrier.Space.FirstOrderContext.cons carrier targetEnvironment)
          (Syntax.Binding.Renaming.weaken bound)

/-- The environment map a measurable substitution induces is measurable. -/
@[trust_claim] theorem eval_measurable {source target : Syntax.Core.Ctx}
    {sourceEnvironment : Carrier.Space.FirstOrderContext source}
    {targetEnvironment : Carrier.Space.FirstOrderContext target}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution source target}
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    MeasurableMap targetEnvironment.space sourceEnvironment.space
      (substitution.eval Carrier.Base.base measurable.pure) :=
  substitution_measurable sourceEnvironment targetEnvironment substitution measurable.pure
    measurable.measurable

end MeasurableSubstitution

/-- A pure value evaluated after substitution is the value evaluated at the
substituted environment. -/
@[trust_claim] theorem eval_subst_pure {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : source ⊢ ty} (valuePure : Syntax.Core.Pure value)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (pure : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Syntax.Core.Pure (substitution boundVar))
    (substitutedPure : Syntax.Core.Pure (value.subst substitution))
    (input : Syntax.Core.Env Carrier.Base.base target) :
    (value.subst substitution).eval Carrier.Base.base substitutedPure input =
      value.eval Carrier.Base.base valuePure (substitution.eval Carrier.Base.base pure input) :=
  Syntax.Core.Phrase.eval_subst Carrier.Base.base value substitution _ input
    (RePPL.Ch.Syntax.Binding.Substitution.agrees_eval Carrier.Base.base substitution pure input)
    valuePure substitutedPure

/-- A pure value evaluated after a call is the value evaluated at the environment
its arguments evaluate to. -/
theorem eval_call_pure {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {value : source ⊢ ty}
    (valuePure : Syntax.Core.Pure value)
    (arguments : RePPL.Ch.Syntax.Binding.Assignment target source)
    (pure : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Syntax.Core.Pure (arguments.get boundVar))
    (calledPure : Syntax.Core.Pure (value.call arguments))
    (input : Syntax.Core.Env Carrier.Base.base target) :
    (value.call arguments).eval Carrier.Base.base calledPure input =
      value.eval Carrier.Base.base valuePure
        (RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base arguments.substitution pure
          input) :=
  eval_subst_pure valuePure arguments.substitution pure calledPure input

/-- A phrase evaluated after a call is the phrase evaluated at the environment
its arguments evaluate to. -/
@[trust_claim] theorem evalV_call {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (base : Syntax.Core.Base)
    (phrase : Syntax.Core.Phrase source judgment)
    (arguments : RePPL.Ch.Syntax.Binding.Assignment target source) :
    (phrase.call arguments).evalV base =
      Syntax.Core.JDen.comap base
        (RePPL.Ch.Syntax.Binding.Substitution.evalV base arguments.substitution)
        (phrase.evalV base) :=
  Syntax.Core.Phrase.evalV_subst base phrase arguments.substitution

/-- Evaluation of an assignment's images under evidence stated on its images is
the evaluation that asks for none. -/
@[trust_claim] theorem assignment_eval_eq_evalV {source target : Syntax.Core.Ctx}
    (base : Syntax.Core.Base) (arguments : RePPL.Ch.Syntax.Binding.Assignment target source)
    (pure : ∀ {replacement : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source replacement),
      Syntax.Core.Pure (arguments.get boundVar)) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base arguments.substitution pure =
      RePPL.Ch.Syntax.Binding.Substitution.evalV base arguments.substitution :=
  RePPL.Ch.Syntax.Binding.Substitution.eval_eq_evalV base _ _

@[trust_claim] theorem evalV_cons {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (base : Syntax.Core.Base) (value : Syntax.Core.Val target bound)
    (rest : RePPL.Ch.Syntax.Binding.Assignment target source)
    (input : Syntax.Core.Env base target) :
    RePPL.Ch.Syntax.Binding.Substitution.evalV base
        (RePPL.Ch.Syntax.Binding.Assignment.cons value rest).substitution input =
      (value.evalV base input,
        RePPL.Ch.Syntax.Binding.Substitution.evalV base rest.substitution input) :=
  rfl

@[trust_claim] theorem evalV_base {source target : Syntax.Core.Ctx} (base : Syntax.Core.Base)
    (images : RePPL.Ch.Syntax.Binding.Substitution source target)
    (input : Syntax.Core.Env base target) :
    RePPL.Ch.Syntax.Binding.Substitution.evalV base
        (RePPL.Ch.Syntax.Binding.Assignment.base images).substitution input =
      RePPL.Ch.Syntax.Binding.Substitution.evalV base images input :=
  rfl

@[trust_claim] theorem evalV_ofRenaming {source target : Syntax.Core.Ctx} (base : Syntax.Core.Base)
    (contextMap : RePPL.Ch.Syntax.Binding.Renaming source target)
    (input : Syntax.Core.Env base target) :
    RePPL.Ch.Syntax.Binding.Substitution.evalV base
        (RePPL.Ch.Syntax.Binding.Substitution.ofRenaming contextMap) input =
      RePPL.Ch.Syntax.Binding.Renaming.eval base contextMap input := by
  simp only [RePPL.Ch.Syntax.Binding.Substitution.evalV,
    RePPL.Ch.Syntax.Binding.Substitution.ofRenaming, phrase_eval,
    RePPL.Ch.Syntax.Binding.Renaming.eval]

/-- A substitution is measurable when each image is a measurable pure value,
asked one parameter at a time as value evidence `derive` reflects. -/
@[trust_claim] noncomputable def MeasurableSubstitution.build? :
    {source : Syntax.Core.Ctx} →
      (sourceEnvironment : Carrier.Space.FirstOrderContext source) →
      {target : Syntax.Core.Ctx} →
      (targetEnvironment : Carrier.Space.FirstOrderContext target) →
      (substitution : RePPL.Ch.Syntax.Binding.Substitution source target) →
      Refinement.{0, 1} (MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
  | [], _, _, _, _ =>
      Refinement.solved ⟨(fun boundVar => nomatch boundVar), (fun boundVar => nomatch boundVar)⟩
  | _ :: _, sourceEnvironment, _, targetEnvironment, substitution =>
      { Premise := PProd (ValueEvidence targetEnvironment sourceEnvironment.1 (substitution .head))
          (MeasurableSubstitution.build? sourceEnvironment.2 targetEnvironment fun boundVar =>
            substitution (.tail boundVar)).Premise
        reconstruct := fun premise =>
          let rest :=
            (MeasurableSubstitution.build? sourceEnvironment.2 targetEnvironment fun boundVar =>
                substitution (.tail boundVar)).reconstruct
              premise.2
          { pure := by
              intro _ boundVar
              cases boundVar with
              | head => exact premise.1.pure
              | tail other => exact rest.pure other
            measurable := by
              intro _ boundVar
              cases boundVar with
              | head => exact premise.1.measurable
              | tail other => exact rest.measurable other } }

end RePPL.Ch.Meaning.Measurable.Substitution
