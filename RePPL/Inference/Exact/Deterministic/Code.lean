module
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Fold.Scored
meta import Trust.Claim

@[expose] public section

/-!
# Deterministic Church code

A `ChurchValue` is a pure phrase, and its meaning is its evaluation. Some
functions of the environment are better computed by code: a fold whose state
is a tensor is code, and no value says it. `ChurchCode` is code with a proof
that its law at every environment is the point mass at a stated function of
that environment. It is what `churchCodeFamily` asks of an exhibit, held as a
structure so that it can be built up: from a returned value, by sequencing,
by a fold over a list, by a case split, and beneath an unused binder.

A consumer that binds deterministic code reads its body at `eval`, exactly as
a consumer that binds a value reads it at the value's evaluation.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Deterministic

open Probability.Measure Probability.Measure.Real Probability.Real
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {context : Ctx} {ty : Ty}

/-- A fold of kernels that are each a point mass is the point mass at the
fold of their points. -/
@[trust_claim] theorem foldList_dirac {β γ : Type} {space : Space γ}
    {step : β → Kernel space space} {next : γ → β → γ}
    (points : ∀ item state, step item state = Measure.dirac space (next state item))
    (items : List β) (state : γ) :
    Kernel.foldList step items state = Measure.dirac space (items.foldl next state) := by
  induction items generalizing state with
  | nil => rw [Kernel.foldList_nil, Kernel.deterministic_apply, List.foldl_nil]
  | cons item items induction =>
      rw [Kernel.foldList_cons, Kernel.comp_apply, points, Measure.dirac_bind, induction,
        List.foldl_cons]

/-- Deterministic Church code: probability code whose law at every environment
is the point mass at `eval` there. `eval` only states the law, so it never
reaches compiled code. -/
structure ChurchCode {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) : Type where
  code : context ⊢ Prob ty
  eval : Env base context → ty.denote base
  meaning : FirstOrderInterpretation environment result code
  law : ∀ input, meaning.kernel input = Measure.dirac result.space (eval input)

namespace ChurchCode

variable {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The law at any interpretation of the code: an interpretation is a proof. -/
@[trust_claim] theorem kernel_apply (delivered : ChurchCode environment result)
    (interpretation : FirstOrderInterpretation environment result delivered.code)
    (input : Env base context) :
    interpretation.kernel input = Measure.dirac result.space (delivered.eval input) :=
  delivered.law input

/-- Deterministic code realizes its `eval` at every encoding. -/
@[trust_claim] theorem realizes (delivered : ChurchCode environment result)
    (encode : α → Env base context) :
    Core.Request.Realizes (churchCodeFamily environment result encode) delivered.code
      (fun parameter => delivered.eval (encode parameter)) :=
  ⟨delivered.meaning, fun parameter => delivered.law (encode parameter)⟩

/-- Sequencing: the rest reads the first's point beside the environment. -/
@[implicit_reducible, trust_claim] def bind {first : Ty} {firstType : FirstOrder first}
    (source : ChurchCode environment firstType)
    (rest : ChurchCode (FirstOrderContext.cons firstType environment) result) :
    ChurchCode environment result where
  code := .bind source.code rest.code
  eval input := rest.eval (source.eval input, input)
  meaning := source.meaning.bind rest.meaning
  law input :=
    (FirstOrderInterpretation.kernel_bind_point firstType _ source.meaning rest.meaning
      (source.law input)).trans (rest.law _)

@[trust_claim] theorem bind_eval {first : Ty} {firstType : FirstOrder first}
    (source : ChurchCode environment firstType)
    (rest : ChurchCode (FirstOrderContext.cons firstType environment) result)
    (input : Env base context) :
    (source.bind rest).eval input = rest.eval (source.eval input, input) :=
  rfl

/-- A fold over a list value: the step's point, folded from the initial point
over the list's elements in order. -/
@[implicit_reducible, trust_claim] noncomputable def foldM {element : Ty} {elementType : FirstOrder element}
    (initial : ChurchCode environment result)
    (step : ChurchCode
      (FirstOrderContext.cons elementType (FirstOrderContext.cons result environment)) result)
    (rows : Plan.ChurchValue environment (.list elementType)) : ChurchCode environment result where
  code := .foldM initial.code step.code rows.value
  eval input :=
    (Surface.Derived.ListLaw.denoteDecode base element (rows.eval input)).foldl
      (fun state item => step.eval (item, state, input)) (initial.eval input)
  meaning :=
    ⟨Meaning.Safe.foldM initial.meaning.safe step.meaning.safe
      (Meaning.Safe.of_pure rows.evidence.pure _)⟩
  law input := by
    rw [FirstOrderInterpretation.kernel_foldM _ initial.meaning step.meaning rows.evidence.pure
      (Meaning.Safe.of_pure rows.evidence.pure _) input, initial.law, Measure.dirac_bind]
    exact foldList_dirac (fun item state => step.law (item, state, input)) _ _

@[trust_claim] theorem foldM_eval {element : Ty} {elementType : FirstOrder element}
    (initial : ChurchCode environment result)
    (step : ChurchCode
      (FirstOrderContext.cons elementType (FirstOrderContext.cons result environment)) result)
    (rows : Plan.ChurchValue environment (.list elementType)) (input : Env base context) :
    (initial.foldM (elementType := elementType) step rows).eval input =
      (Surface.Derived.ListLaw.denoteDecode base element (rows.eval input)).foldl
        (fun state item => step.eval (item, state, input)) (initial.eval input) :=
  rfl

/-- A case split on a sum value: the selected branch's point at the case's
value beside the environment. -/
@[implicit_reducible, trust_claim] noncomputable def sumCases {left right : Ty} {leftType : FirstOrder left}
    {rightType : FirstOrder right}
    (scrutinee : Plan.ChurchValue environment (.sum leftType rightType))
    (first : ChurchCode (FirstOrderContext.cons leftType environment) result)
    (second : ChurchCode (FirstOrderContext.cons rightType environment) result) :
    ChurchCode environment result where
  code := .sumCases scrutinee.value first.code second.code
  eval input :=
    Sum.elim (fun value => first.eval (value, input)) (fun value => second.eval (value, input))
      (scrutinee.eval input)
  meaning :=
    FirstOrderInterpretation.sumCases leftType rightType scrutinee.evidence.pure first.meaning
      second.meaning
  law input := by
    rw [FirstOrderInterpretation.kernel_sumCases_apply leftType rightType _ first.meaning
      second.meaning scrutinee.evidence.pure input]
    change Sum.elim _ _ (scrutinee.eval input) = _
    cases scrutinee.eval input with
    | inl value => exact first.law (value, input)
    | inr value => exact second.law (value, input)

/-- Deterministic code moved beneath one unused binder. -/
@[implicit_reducible, trust_claim] def weaken {bound : Ty}
    (delivered : ChurchCode environment result) (boundType : FirstOrder bound) :
    ChurchCode (FirstOrderContext.cons boundType environment) result where
  code := delivered.code.weaken bound
  eval input := delivered.eval input.2
  meaning := delivered.meaning.rename (Renaming.weaken bound) _
  law input := by
    obtain ⟨value, rest⟩ := input
    rw [FirstOrderInterpretation.kernel_rename_apply _ delivered.meaning, Renaming.eval_weaken]
    exact delivered.law rest

@[trust_claim] theorem weaken_eval {bound : Ty} (delivered : ChurchCode environment result)
    (boundType : FirstOrder bound) (value : bound.denote base) (input : Env base context) :
    (delivered.weaken boundType).eval (value, input) = delivered.eval input :=
  rfl

@[implicit_reducible] noncomputable def ofWeighted (program : context ⊢ Prob ty)
    (safe : Meaning.Safe program Probability.Measure.Set.univ)
    {value : (Meaning.Space.Types.environment context).Carrier →
      (Meaning.Space.Types.space ty).Carrier}
    (weighted : Meaning.Fold.Scored.Weighted program safe (fun _ => Probability.Real.ENNReal.one) value) :
    ChurchCode environment result where
  code := program
  eval input :=
    Meaning.Space.Comparison.toAtomic result
      (value (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input))
  meaning := ⟨safe⟩
  law input := by
    rw [FirstOrderInterpretation.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq,
      weighted _, Probability.QuasiBorel.SFinite.scale_one,
      Probability.QuasiBorel.SFinite.pure_val, Measure.map_dirac]

end ChurchCode

/-- A delivered value as deterministic code: the code returning it. -/
@[implicit_reducible, trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Plan.ChurchValue.toChurchCode
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : Plan.ChurchValue environment result) : ChurchCode environment result where
  code := delivered.toCode
  eval := delivered.eval
  meaning := delivered.toCodeInterpretation
  law := delivered.toCode_apply

@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.toChurchCode_eval
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : Plan.ChurchValue environment result) (input : Env base context) :
    delivered.toChurchCode.eval input = delivered.eval input :=
  rfl

end RePPL.Inference.Exact.Deterministic
