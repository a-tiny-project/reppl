module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Code
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Normalize
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Meaning.Space.Primitive
public import Probability.QuasiBorel.SFinite.Random
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Code

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Syntax RePPL.Ch.Meaning RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- The law of code at a law environment, read as a kernel between the induced
measurable spaces of its environment and its result. -/
@[trust_claim] noncomputable def kernelAt {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) (safe : Safe code Measure.Set.univ) :
    Kernel (environment context).toMeasurable (space ty).toMeasurable :=
  SFinite.toKernel (Hom.comp (Laws.embed grade (space ty)) (Safe.Meaning.meaning code safe))

/-- A probability program's kernel at the law is a probability measure at every
environment. -/
@[trust_claim] theorem kernelAt_isProbability {context : Ctx} {ty : Ty}
    (code : Code context .prob ty) (safe : Safe code Measure.Set.univ)
    (input : (environment context).Carrier) :
    Measure.IsProbability (kernelAt code safe input) :=
  SFinite.ofProbability_probability (Safe.Meaning.meaning code safe input)

/-- A return's kernel at the law is the Dirac measure at its value's meaning. -/
@[trust_claim] theorem kernelAt_ret {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (safe : Safe (.ret value) Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (input : (environment context).Carrier) :
    kernelAt (.ret value) safe input =
      Measure.dirac (space ty).toMeasurable (Safe.Meaning.meaning value valueSafe input) := by
  change (Laws.embed .prob (space ty) (Safe.Meaning.meaning (.ret value) safe input)).val = _
  rw [Safe.Rules.ret_everywhere_of value safe valueSafe input, Space.Laws.embed_unit,
    SFinite.pure_val]

/-- A lift's kernel at the law agrees with its body's kernel. -/
@[trust_claim] theorem kernelAt_lift {context : Ctx} {ty : Ty} (code : Code context .prob ty)
    (safe : Safe (.lift code) Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ)
    (input : (environment context).Carrier) :
    kernelAt (.lift code) safe input = kernelAt code codeSafe input := by
  change (Safe.Meaning.meaning (.lift code) safe input).val =
    (SFinite.ofProbability (Safe.Meaning.meaning code codeSafe input)).val
  have hLift : Safe.Meaning.meaning (.lift code) safe input =
      SFinite.ofProbability (Safe.Meaning.meaning code codeSafe input) :=
    (Safe.Meaning.meaning_apply (.lift code) safe input).trans
      ((Safe.lift_apply code safe ⟨input, trivial⟩).trans
        (congrArg SFinite.ofProbability
          (Safe.Meaning.meaningOn_eq_meaning code codeSafe safe.lift_body ⟨input, trivial⟩)))
  rw [hLift]

/-- A continuation's kernel at a fixed outer environment, as a measurable kernel
from the bound value's space into the continuation's result space. -/
@[trust_claim] noncomputable def continuationKernelAt {context : Ctx} {first ty : Ty} {grade : Grade}
    (body : Code (first :: context) grade ty) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    Kernel (space first).toMeasurable (space ty).toMeasurable :=
  SFinite.toKernel
    (Hom.comp (Laws.embed grade (space ty))
      (Hom.comp (Safe.Meaning.meaning body bodySafe)
        (Space.pair (Hom.identity (space first))
          (Hom.constant (space first) (environment context) input))))

@[simp] theorem continuationKernelAt_apply {context : Ctx} {first ty : Ty} {grade : Grade}
    (body : Code (first :: context) grade ty) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) (point : (space first).Carrier) :
    continuationKernelAt body bodySafe input point = kernelAt body bodySafe (point, input) :=
  rfl

/-- A bind's kernel at the law binds its source's kernel through its
continuation's fiber kernel. -/
@[trust_claim] theorem kernelAt_bind {context : Ctx} {left right : Grade} {first ty : Ty}
    (source : Code context left first) (body : Code (first :: context) right ty)
    (safe : Safe (.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    kernelAt (.bind source body) safe input =
      (kernelAt source sourceSafe input).bind (continuationKernelAt body bodySafe input) := by
  change (Laws.embed (Grade.join left right) (space ty)
      (Safe.Meaning.meaning (.bind source body) safe input)).val = _
  rw [Safe.Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe input,
    SFinite.bind_val]
  rfl

/-- Binding a return evaluates the continuation at the returned value's meaning. -/
@[trust_claim] theorem kernelAt_ret_bind {context : Ctx} {right : Grade} {first ty : Ty}
    (value : context ⊢ first) (body : Code (first :: context) right ty)
    (safe : Safe (.bind (.ret value) body) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    kernelAt (.bind (.ret value) body) safe input =
      kernelAt body bodySafe (Safe.Meaning.meaning value valueSafe input, input) := by
  rw [kernelAt_bind (.ret value) body safe (Safe.ret valueSafe) bodySafe input,
    kernelAt_ret value (Safe.ret valueSafe) valueSafe input, Measure.dirac_bind]
  rfl

/-- Binding a source into a return pushes the source's kernel along the
continuation's value morphism. -/
@[trust_claim] theorem kernelAt_bind_ret {context : Ctx} {left : Grade} {first ty : Ty}
    (source : Code context left first) (value : (context, first) ⊢ ty)
    (safe : Safe (.bind source (.ret value)) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (input : (environment context).Carrier)
    (map : (space first).Carrier → (space ty).Carrier)
    (mapEq : ∀ point, Safe.Meaning.meaning value valueSafe (point, input) = map point)
    (measurable : MeasurableMap (space first).toMeasurable (space ty).toMeasurable map) :
    kernelAt (.bind source (.ret value)) safe input =
      (kernelAt source sourceSafe input).map map measurable := by
  rw [kernelAt_bind source (.ret value) safe sourceSafe (Safe.ret valueSafe) input]
  have sameKernel : continuationKernelAt (.ret value) (Safe.ret valueSafe) input =
      Kernel.deterministic map measurable := by
    apply Kernel.ext
    intro point
    rw [continuationKernelAt_apply, kernelAt_ret value (Safe.ret valueSafe) valueSafe (point, input),
      mapEq point]
    rfl
  rw [sameKernel]
  exact Measure.bind_deterministic _ _ _

/-- A renamed program's kernel at the law evaluates at the renamed environment. -/
@[trust_claim] theorem kernelAt_rename {source target : Ctx} {grade : Grade} {ty : Ty}
    (code : Code source grade ty) (contextMap : Renaming source target)
    (safe : Safe (code.rename contextMap) Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {entry : Ty} (boundVar : Var source entry),
      Space.Types.lookup (contextMap boundVar) input = Space.Types.lookup boundVar original) :
    kernelAt (code.rename contextMap) safe input = kernelAt code codeSafe original := by
  change (Laws.embed grade (space ty)
      (Safe.Meaning.meaning (code.rename contextMap) safe input)).val =
    (Laws.embed grade (space ty) (Safe.Meaning.meaning code codeSafe original)).val
  rw [Safe.Meaning.rename_at code codeSafe contextMap safe input original agreement]

/-- A score's kernel at the law scales the Dirac measure on unit by its weight's
meaning. -/
@[trust_claim] theorem kernelAt_score {context : Ctx} (weight : context ⊢ ℝ≥0)
    (safe : Safe (.score weight) Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ)
    (input : (environment context).Carrier) :
    kernelAt (.score weight) safe input =
      Measure.smul (ENNReal.finite (Safe.Meaning.meaning weight weightSafe input))
        (Measure.dirac (space .unit).toMeasurable ()) := by
  change (Safe.Meaning.meaning (.score weight) safe input).val = _
  rw [Safe.Rules.score_apply weight safe weightSafe input]
  change (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
    (SFinite.score (ENNReal.finite (Safe.Meaning.meaning weight weightSafe input)))).val = _
  rw [SFinite.map_val, SFinite.score_val, Measure.map_smul, Measure.map_dirac]
  rfl

/-- The uniform primitive's kernel at the law is `uniform01` on `space 𝕀`. -/
@[trust_claim] theorem kernelAt_uniform {context : Ctx}
    (safe : Safe (.prim .uniform .argsNil : Code context .prob (.real .unitInterval))
      Measure.Set.univ)
    (input : (environment context).Carrier) :
    (kernelAt (.prim .uniform .argsNil) safe input).map (fun draw => draw)
        (FirstOrder.Values.read_measurable (.real .unitInterval)) =
      uniform01 := by
  change (Laws.embed .prob (space (.real .unitInterval))
      (Safe.Meaning.meaning (.prim .uniform .argsNil) safe input)).val.map
      (fun draw => draw) (FirstOrder.Values.read_measurable (.real .unitInterval)) = _
  rw [Safe.Rules.prim_apply .uniform .argsNil safe Safe.argsNil input]
  exact Space.Primitive.uniformLaw_toGiry

/-- A case split's kernel at the law selects the branch named by its scrutinee. -/
@[trust_claim] theorem kernelAt_sumCases {context : Ctx} {left right ty : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right) (first : Code (left :: context) grade ty)
    (second : Code (right :: context) grade ty)
    (safe : Safe (.sumCases scrutinee first second) Measure.Set.univ)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) :
    kernelAt (.sumCases scrutinee first second) safe input =
      match Safe.Meaning.meaning scrutinee scrutineeSafe input with
      | .inl payload => kernelAt first firstSafe (payload, input)
      | .inr payload => kernelAt second secondSafe (payload, input) := by
  change (Laws.embed grade (space ty)
      (Safe.Meaning.meaning (.sumCases scrutinee first second) safe input)).val = _
  rw [Safe.Meaning.sumCases_everywhere scrutinee first second safe scrutineeSafe firstSafe
      secondSafe input, Space.Operations.sumCases_apply]
  cases Safe.Meaning.meaning scrutinee scrutineeSafe input <;> rfl

/-- A promoted normalizer's kernel at the law is the normalized kernel of its
body. -/
@[trust_claim] theorem kernelAt_promoteNormalizeOk {context : Ctx} {ty : Ty}
    (body : Code context .sfin ty)
    (safe : Safe (Code.promote (Code.normalizeOk body)) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (environment context).Carrier)
    (ready : Measure.IsNormalizable (kernelAt body bodySafe input)) :
    kernelAt (Code.promote (Code.normalizeOk body)) safe input =
      Measure.normalize (kernelAt body bodySafe input) ready :=
  Safe.Normalize.promote_normalizeOk_apply body safe bodySafe input ready

/-- A law-level generated program for source code of result type `ty`: a
probability program on the dual context safe everywhere, with no first-order
premise on the context or result type. -/
structure GeneratedAt (context : Ctx) (ty : Ty) (shape : ReadoutShape := .point) : Type where
  program : Dual.Core.dualCtx context ⊢ Prob (shape.outputTy ty)
  safe : Safe program Measure.Set.univ

namespace GeneratedAt

variable {context : Ctx}

/-- Forget first-order carrier witnesses on a first-order generated program. -/
@[trust_claim] def ofGenerated {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {shape : ReadoutShape}
    (generated : Generated environment result shape) : GeneratedAt context ty shape where
  program := generated.program
  safe := generated.interpretation.safe

/-- Read a law-level generated program at first-order carriers. -/
@[trust_claim] def toGenerated {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {shape : ReadoutShape}
    (generated : GeneratedAt context ty shape) : Generated environment result shape where
  program := generated.program
  interpretation := ⟨generated.safe⟩

/-- The law kernel of a generated program. -/
@[trust_claim] noncomputable abbrev kernel {ty : Ty} {shape : ReadoutShape}
    (generated : GeneratedAt context ty shape) :
    Kernel (environment (Dual.Core.dualCtx context)).toMeasurable
      (space (shape.outputTy ty)).toMeasurable :=
  kernelAt generated.program generated.safe

theorem kernel_isProbability {ty : Ty} {shape : ReadoutShape}
    (generated : GeneratedAt context ty shape)
    (input : (environment (Dual.Core.dualCtx context)).Carrier) :
    Measure.IsProbability (generated.kernel input) :=
  kernelAt_isProbability generated.program generated.safe input

theorem unitJet_safe {ctx : Ctx} : Safe (unitJet (context := ctx)) Measure.Set.univ :=
  Safe.of_pure rfl Measure.Set.univ

theorem unitJet_meaning {ctx : Ctx} (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning (unitJet (context := ctx)) unitJet_safe input = unitJetValue := by
  unfold unitJet
  rw [Safe.Rules.pair_apply _ _ unitJet_safe (Safe.literal _ _) (Safe.literal _ _) input,
    Safe.Rules.literal_apply, Safe.Rules.literal_apply]
  rfl

/-- Safe witness for `Dual.Core.unary`. -/
theorem unary_safe {ctx : Ctx} {argument result : Ty} {body : (ctx, argument) ⊢ result}
    {value : ctx ⊢ argument} (bodySafe : Safe body Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) :
    Safe (Dual.Core.unary body value) Measure.Set.univ :=
  Safe.app (Safe.lam bodySafe) valueSafe

/-- Safe witness for `Dual.Core.binary`. -/
theorem binary_safe {ctx : Ctx} {left right result : Ty} {body : (ctx, left × right) ⊢ result}
    {leftValue : ctx ⊢ left} {rightValue : ctx ⊢ right} (bodySafe : Safe body Measure.Set.univ)
    (leftSafe : Safe leftValue Measure.Set.univ) (rightSafe : Safe rightValue Measure.Set.univ) :
    Safe (Dual.Core.binary body leftValue rightValue) Measure.Set.univ :=
  unary_safe bodySafe (Safe.pair leftSafe rightSafe)

/-- Meaning of `Dual.Core.binary (Dual.Core.Body.mul rfl)` at any QBS environment. -/
theorem mulJet_meaning {ctx : Ctx} (left right : ctx ⊢ Dual.Core.Jet)
    (safe : Safe (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
      left right) Measure.Set.univ)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning
        (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl) left right)
        safe input =
      (Carrier.Stock.Real.realLift
          (mul (Safe.Meaning.meaning left leftSafe input).1.val
            (Safe.Meaning.meaning right rightSafe input).1.val),
        Carrier.Stock.Real.realLift
          (add
            (mul (Safe.Meaning.meaning left leftSafe input).2.val
              (Safe.Meaning.meaning right rightSafe input).1.val)
            (mul (Safe.Meaning.meaning left leftSafe input).1.val
              (Safe.Meaning.meaning right rightSafe input).2.val))) := by
  let body := Dual.Core.Body.mul (context := ctx) (d := .all) (e := .all) (r := .all) rfl
  have bodyPure : Pure body := Body.mul_pure rfl
  have bodySafe : Safe body Measure.Set.univ := Safe.of_pure bodyPure Measure.Set.univ
  have step := Safe.Values.app_apply (.lam body) (.pair left right) safe
    (Safe.lam bodySafe) (Safe.pair leftSafe rightSafe) input
  rw [Safe.Values.lam_apply body (Safe.lam bodySafe) bodySafe input,
    Safe.Rules.pair_apply left right (Safe.pair leftSafe rightSafe) leftSafe rightSafe input] at step
  refine step.trans ?_
  let closedBody := Dual.Core.Body.mul (context := []) (d := .all) (e := .all) (r := .all) rfl
  have closedPure : Pure closedBody := Body.mul_pure rfl
  have closedSafe : Safe closedBody Measure.Set.univ := Safe.of_pure closedPure Measure.Set.univ
  let ren : Renaming [.product Dual.Core.Jet Dual.Core.Jet]
      (.product Dual.Core.Jet Dual.Core.Jet :: ctx) :=
    fun {_} boundVar => match boundVar with | .head => .head
  have atClosed : Safe.Meaning.meaning body bodySafe
        ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input),
          input) =
      Safe.Meaning.meaning closedBody closedSafe
        ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input),
          ()) :=
    Safe.Meaning.rename_at closedBody closedSafe ren bodySafe _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail rest => nomatch rest
  rw [atClosed]
  have related := Safe.Relation.meaning_related closedBody closedPure closedSafe
    ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input), ())
    ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input), ())
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, trivial⟩
  have evalEq : closedBody.eval base closedPure
        ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input), ()) =
      (Carrier.Stock.Real.realLift
          (mul (Safe.Meaning.meaning left leftSafe input).1.val
            (Safe.Meaning.meaning right rightSafe input).1.val),
        Carrier.Stock.Real.realLift
          (add
            (mul (Safe.Meaning.meaning left leftSafe input).2.val
              (Safe.Meaning.meaning right rightSafe input).1.val)
            (mul (Safe.Meaning.meaning left leftSafe input).1.val
              (Safe.Meaning.meaning right rightSafe input).2.val))) := by
    simp only [closedBody, Dual.Core.Body.mul, Dual.Core.Body.firstPrimal,
      Dual.Core.Body.firstTangent, Dual.Core.Body.secondPrimal, Dual.Core.Body.secondTangent,
      phrase_eval, Var.get, BinaryOp.eval, base, Carrier.Stock.Real.realLift,
      Dual.Core.widenValue_eval_val]
  exact (Prod.ext related.1 related.2).trans evalEq

/-- Meaning of `Dual.Core.unary (Dual.Core.Body.widen _)` on a nonnegative
weight jet at any QBS environment. -/
theorem widenWeightJet_meaning {ctx : Ctx}
    (weight : ctx ⊢ Dual.Core.dualTy (.real .nonneg))
    (safe : Safe (Dual.Core.unary (Dual.Core.Body.widen (Domain.le_all .nonneg)) weight)
      Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ) (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning (Dual.Core.unary (Dual.Core.Body.widen (Domain.le_all .nonneg)) weight)
        safe input =
      Dual.embedJet (Dual.projectJet (Safe.Meaning.meaning weight weightSafe input)) := by
  let body := Dual.Core.Body.widen (context := ctx) (Domain.le_all .nonneg)
  have bodyPure : Pure body := Body.widen_pure _
  have bodySafe : Safe body Measure.Set.univ := Safe.of_pure bodyPure Measure.Set.univ
  have step := Safe.Values.app_apply (.lam body) weight safe (Safe.lam bodySafe) weightSafe input
  rw [Safe.Values.lam_apply body (Safe.lam bodySafe) bodySafe input] at step
  refine step.trans ?_
  let closedBody := Dual.Core.Body.widen (context := []) (Domain.le_all .nonneg)
  have closedPure : Pure closedBody := Body.widen_pure _
  have closedSafe : Safe closedBody Measure.Set.univ := Safe.of_pure closedPure Measure.Set.univ
  let ren : Renaming [Dual.Core.dualTy (.real .nonneg)] (Dual.Core.dualTy (.real .nonneg) :: ctx) :=
    fun {_} boundVar => match boundVar with | .head => .head
  have atClosed : Safe.Meaning.meaning body bodySafe
        (Safe.Meaning.meaning weight weightSafe input, input) =
      Safe.Meaning.meaning closedBody closedSafe
        (Safe.Meaning.meaning weight weightSafe input, ()) :=
    Safe.Meaning.rename_at closedBody closedSafe ren bodySafe _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail rest => nomatch rest
  rw [atClosed]
  have related := Safe.Relation.meaning_related closedBody closedPure closedSafe
    (Safe.Meaning.meaning weight weightSafe input, ())
    (Safe.Meaning.meaning weight weightSafe input, ())
    ⟨⟨rfl, rfl⟩, trivial⟩
  have evalEq : closedBody.eval base closedPure
        (Safe.Meaning.meaning weight weightSafe input, ()) =
      Dual.embedJet (Dual.projectJet (Safe.Meaning.meaning weight weightSafe input)) := by
    simp only [closedBody, Dual.Core.Body.widen, phrase_eval, Var.get, UnaryOp.eval,
      Dual.embedJet, Dual.projectJet]
    rfl
  exact (Prod.ext related.1 related.2).trans evalEq

/-- Meaning of `Dual.Core.binary Dual.Core.Body.divClassified` at any QBS
environment. -/
theorem divClassifiedJet_meaning {ctx : Ctx} (left right : ctx ⊢ Dual.Core.Jet)
    (safe : Safe (Dual.Core.binary Dual.Core.Body.divClassified left right) Measure.Set.univ)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning (Dual.Core.binary Dual.Core.Body.divClassified left right) safe input =
      Dual.embedJet (div (Safe.Meaning.meaning left leftSafe input).1.val
          (Safe.Meaning.meaning right rightSafe input).1.val,
        div
          (sub
            (mul (Safe.Meaning.meaning left leftSafe input).2.val
              (Safe.Meaning.meaning right rightSafe input).1.val)
            (mul (Safe.Meaning.meaning left leftSafe input).1.val
              (Safe.Meaning.meaning right rightSafe input).2.val))
          (mul (Safe.Meaning.meaning right rightSafe input).1.val
            (Safe.Meaning.meaning right rightSafe input).1.val)) := by
  let body := Dual.Core.Body.divClassified (context := ctx)
  have bodyPure : Pure body := Body.divClassified_pure
  have bodySafe : Safe body Measure.Set.univ := Safe.of_pure bodyPure Measure.Set.univ
  have step := Safe.Values.app_apply (.lam body) (.pair left right) safe
    (Safe.lam bodySafe) (Safe.pair leftSafe rightSafe) input
  rw [Safe.Values.lam_apply body (Safe.lam bodySafe) bodySafe input,
    Safe.Rules.pair_apply left right (Safe.pair leftSafe rightSafe) leftSafe rightSafe input] at step
  refine step.trans ?_
  let closedBody := Dual.Core.Body.divClassified (context := [])
  have closedPure : Pure closedBody := Body.divClassified_pure
  have closedSafe : Safe closedBody Measure.Set.univ := Safe.of_pure closedPure Measure.Set.univ
  let ren : Renaming [.product Dual.Core.Jet Dual.Core.Jet]
      (.product Dual.Core.Jet Dual.Core.Jet :: ctx) :=
    fun {_} boundVar => match boundVar with | .head => .head
  have atClosed : Safe.Meaning.meaning body bodySafe
        ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input),
          input) =
      Safe.Meaning.meaning closedBody closedSafe
        ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input),
          ()) :=
    Safe.Meaning.rename_at closedBody closedSafe ren bodySafe _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail rest => nomatch rest
  rw [atClosed]
  have related := Safe.Relation.meaning_related closedBody closedPure closedSafe
    ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input), ())
    ((Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input), ())
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, trivial⟩
  have evalEq := (Dual.divClassified_eval (context := []) closedPure
      (Safe.Meaning.meaning left leftSafe input) (Safe.Meaning.meaning right rightSafe input)
      ()).trans
    (congrArg Dual.embedJet (Dual.divClassifiedJet_eq _ _))
  exact (Prod.ext related.1 related.2).trans evalEq

theorem scaleEntry_safe {ctx : Ctx} {ty : Ty} {weight : ctx ⊢ Dual.Core.Jet}
    {entry : ctx ⊢ entryTy ty} (weightSafe : Safe weight Measure.Set.univ)
    (entrySafe : Safe entry Measure.Set.univ) :
    Safe (scaleEntry weight entry) Measure.Set.univ :=
  Safe.pair (Safe.projectFirst entrySafe)
    (binary_safe (Safe.of_pure (Body.mul_pure rfl) Measure.Set.univ) weightSafe
      (Safe.projectSecond entrySafe))

theorem scaleEntries_safe {ctx : Ctx} {ty : Ty} {weight : ctx ⊢ Dual.Core.Jet}
    (weightSafe : Safe weight Measure.Set.univ) :
    (count : Nat) → {entries : ctx ⊢ entriesTy (entryTy ty) count} →
      Safe entries Measure.Set.univ → Safe (scaleEntries weight count entries) Measure.Set.univ
  | 0, _, entriesSafe => entriesSafe
  | count + 1, _, entriesSafe =>
      Safe.pair (scaleEntry_safe weightSafe (Safe.projectFirst entriesSafe))
        (scaleEntries_safe weightSafe count (Safe.projectSecond entriesSafe))

theorem scaleOutput_safe {ctx : Ctx} {ty : Ty} {weight : ctx ⊢ Dual.Core.Jet}
    (weightSafe : Safe weight Measure.Set.univ) :
    (shape : ReadoutShape) → {output : ctx ⊢ shape.outputTy ty} →
      Safe output Measure.Set.univ → Safe (scaleOutput weight shape output) Measure.Set.univ
  | .point, _, outputSafe => scaleEntry_safe weightSafe outputSafe
  | .terms count, _, outputSafe => scaleEntries_safe weightSafe count outputSafe

theorem asEntries_safe {ctx : Ctx} {ty : Ty} :
    (shape : ReadoutShape) → {output : ctx ⊢ shape.outputTy ty} →
      Safe output Measure.Set.univ → Safe (asEntries shape output) Measure.Set.univ
  | .point, _, outputSafe => Safe.pair outputSafe Safe.unit
  | .terms _, _, outputSafe => outputSafe

theorem appendEntries_safe {ctx : Ctx} {ty : Ty} {rest : Nat}
    {tail : ctx ⊢ entriesTy (entryTy ty) rest} (tailSafe : Safe tail Measure.Set.univ) :
    (width : Nat) → {block : ctx ⊢ entriesTy (entryTy ty) width} →
      Safe block Measure.Set.univ → Safe (appendEntries width block tail) Measure.Set.univ
  | 0, _, _ => tailSafe
  | width + 1, _, blockSafe =>
      Safe.pair (Safe.projectFirst blockSafe)
        (appendEntries_safe tailSafe width (Safe.projectSecond blockSafe))

theorem rowValue_safe {first ty : Ty} (shape : ReadoutShape) (count : Nat) :
    Safe (rowValue (context := context) (first := first) (ty := ty) shape count) Measure.Set.univ :=
  appendEntries_safe (Safe.var .head) shape.width
    (asEntries_safe shape
      (scaleOutput_safe
        (Safe.projectSecond (Safe.projectFirst (Safe.var (.tail (.tail (.tail (.tail .head)))))))
        shape (Safe.var (.tail (.tail .head)))))

/-- A return draws its value's dual at the unit weight, at any context and
result type. -/
@[trust_claim] def ret {ty : Ty} (value : context ⊢ ty) (pure : Pure value) :
    GeneratedAt context ty where
  program := ch% pure (Dual.Core.dualValue value, unitJet)
  safe := Safe.ret (Safe.pair (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ)
    unitJet_safe)

theorem ret_kernel {ty : Ty} (value : context ⊢ ty) (pure : Pure value)
    (input : (environment (Dual.Core.dualCtx context)).Carrier) :
    (GeneratedAt.ret value pure).kernel input =
      Measure.dirac (space (entryTy ty)).toMeasurable
        (Safe.Meaning.meaning (Dual.Core.dualValue value)
            (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) input,
          unitJetValue) := by
  refine (kernelAt_ret _ _
      (Safe.pair (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ) unitJet_safe)
      input).trans ?_
  rw [Safe.Rules.pair_apply _ _ _ (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ)
      unitJet_safe input, unitJet_meaning]

/-- A uniform draw at any QBS context pairs each draw with the constant unit
jet. -/
@[trust_claim] def uniform (context : Ctx) : GeneratedAt context (.real .unitInterval) where
  program :=
    ch% do
      let draw ← uniform
      return (draw, unitJet)
  safe := Safe.Meaning.bind_safe _ _ (Safe.prim .uniform Safe.argsNil)
    (Safe.ret (Safe.pair (Safe.var .head) unitJet_safe))

theorem uniform_kernel (context : Ctx)
    (input : (environment (Dual.Core.dualCtx context)).Carrier) :
    (GeneratedAt.uniform context).kernel input =
      (kernelAt (.prim .uniform .argsNil :
          Code (Dual.Core.dualCtx context) .prob (.real .unitInterval))
        (Safe.prim .uniform Safe.argsNil) input).map
        (fun draw => (draw, unitJetValue))
        (Space.pair (Hom.identity (space (.real .unitInterval)))
          (Hom.constant (space (.real .unitInterval)) (space Dual.Core.Jet)
            unitJetValue)).toMeasurable := by
  refine kernelAt_bind_ret (.prim .uniform .argsNil) (.pair (.var .head) unitJet)
    (GeneratedAt.uniform context).safe (Safe.prim .uniform Safe.argsNil)
    (Safe.pair (Safe.var .head) unitJet_safe) input (fun draw => (draw, unitJetValue))
    (fun draw => by
      rw [Safe.Rules.pair_apply _ _ _ (Safe.var .head) unitJet_safe (draw, input),
        Safe.Values.var_apply .head (Safe.var .head) (draw, input), unitJet_meaning]
      rfl)
    _

@[trust_claim] def unary {argument result : Ty} (op : UnaryOp argument result)
    (value : context ⊢ argument) (pure : Pure value) : GeneratedAt context result :=
  GeneratedAt.ret (.unary op value) pure

@[trust_claim] def nullary {result : Ty} (context : Ctx) (op : NullaryOp result) :
    GeneratedAt context result :=
  GeneratedAt.ret (.nullary op) rfl

/-- A score returns the unit with its weight's jet at any QBS context. -/
@[trust_claim] def score (weight : context ⊢ ℝ≥0) (pure : Pure weight) :
    GeneratedAt context .unit where
  program :=
    ch% pure ((), Dual.Core.unary (Dual.Core.Body.widen (Domain.le_all .nonneg))
      (Dual.Core.dualValue weight))
  safe := Safe.ret (Safe.pair Safe.unit
    (unary_safe (Safe.of_pure (Body.widen_pure _) Measure.Set.univ)
      (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ)))

theorem score_kernel (weight : context ⊢ ℝ≥0) (weightPure : Pure weight)
    (input : (environment (Dual.Core.dualCtx context)).Carrier) :
    (GeneratedAt.score weight weightPure).kernel input =
      Measure.dirac (space (entryTy .unit)).toMeasurable
        ((),
          Dual.embedJet
            (Dual.projectJet
              (Safe.Meaning.meaning (Dual.Core.dualValue weight)
                (Safe.of_pure (Dual.Core.dualValue_pure weightPure) Measure.Set.univ) input))) := by
  have weightSafe := Safe.of_pure (Dual.Core.dualValue_pure weightPure) Measure.Set.univ
  have jetSafe := unary_safe (Safe.of_pure (Body.widen_pure (Domain.le_all .nonneg)) Measure.Set.univ)
    weightSafe
  refine (kernelAt_ret _ _ (Safe.pair Safe.unit jetSafe) input).trans ?_
  rw [Safe.Rules.pair_apply _ _ _ Safe.unit jetSafe input, Safe.Rules.unit_apply,
    widenWeightJet_meaning _ jetSafe weightSafe input]

/-- A case split at any QBS context and arbitrary branch types `left` and
`right`. -/
@[trust_claim] def sumCases {left right ty : Ty} (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee) {shape : ReadoutShape}
    (first : GeneratedAt (left :: context) ty shape)
    (second : GeneratedAt (right :: context) ty shape) :
    GeneratedAt context ty shape where
  program :=
    ch% match Dual.Core.dualValue scrutinee with
      | inl left => first.program
      | inr right => second.program
  safe := Safe.sumCases (Safe.of_pure (Dual.Core.dualValue_pure pure) Measure.Set.univ)
    (Safe.safe_restrict _ (fun _ _ => trivial) first.safe)
    (Safe.safe_restrict _ (fun _ _ => trivial) second.safe)

/-- A law-level fiber program run at an input bound beneath the dual context. -/
structure FiberAt (context : Ctx) (input output : Ty) : Type where
  program : (Dual.Core.dualCtx context, input) ⊢ Prob output
  safe : Safe program Measure.Set.univ

/-- Run a continuation once at each entry a source drew, at any QBS context and
arbitrary types `first` and `ty`. -/
@[trust_claim] def runEntriesAt {first ty : Ty} {shape : ReadoutShape}
    (continuation : GeneratedAt (first :: context) ty shape) :
    (count : Nat) →
      FiberAt context (entriesTy (entryTy first) count)
        (entriesTy (entryTy ty) (entriesBlocksWidth shape.width count))
  | 0 => ⟨ch% pure (), Safe.ret Safe.unit⟩
  | count + 1 =>
      let rest := runEntriesAt continuation count
      { program :=
          ch% entries ⊢ do
              let drawn ← pure entries.1.1
              let output ← continuation.program.rename (Generated.skipPair _)
              let remaining ← pure entries.2
              let row ← rest.program.rename Generated.skipEntry
              return rowValue shape count
        safe := Safe.Meaning.bind_safe _ _
          (Safe.ret (Safe.projectFirst (Safe.projectFirst (Safe.var .head))))
          (Safe.Meaning.bind_safe _ _
            (Safe.rename continuation.program (Generated.skipPair _) continuation.safe)
            (Safe.Meaning.bind_safe _ _
              (Safe.ret (Safe.projectSecond (Safe.var (.tail (.tail .head)))))
              (Safe.Meaning.bind_safe _ _
                (Safe.rename rest.program Generated.skipEntry rest.safe)
                (Safe.ret (rowValue_safe shape count))))) }

theorem runEntriesAt_zero_kernel {first ty : Ty} {shape : ReadoutShape}
    (continuation : GeneratedAt (first :: context) ty shape)
    (entries : (space (entriesTy (entryTy first) 0)).Carrier)
    (input : (environment (Dual.Core.dualCtx context)).Carrier) :
    kernelAt (runEntriesAt continuation 0).program (runEntriesAt continuation 0).safe
        (entries, input) =
      Measure.dirac (space .unit).toMeasurable () :=
  kernelAt_ret (context := entriesTy (entryTy first) 0 :: Dual.Core.dualCtx context) .unit
    (Safe.ret Safe.unit) Safe.unit (entries, input)

/-- A bind at any QBS context and arbitrary types `first` and `ty`. -/
@[trust_claim] def bind {first ty : Ty} {sourceShape continuationShape : ReadoutShape}
    (source : GeneratedAt context first sourceShape)
    (continuation : GeneratedAt (first :: context) ty continuationShape) :
    GeneratedAt context ty (sourceShape.bind continuationShape) :=
  match sourceShape, continuationShape, source, continuation with
  | .point, .point, source, continuation =>
      { program :=
          ch% do
              let entry ← source.program
              let drawn ← pure entry.1
              let output ← continuation.program.rename (Generated.skipPair _)
              return (output.1, Dual.Core.binary
                (fun _jets => Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
                entry.2 output.2)
        safe := Safe.Meaning.bind_safe _ _ source.safe
          (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head)))
            (Safe.Meaning.bind_safe _ _
              (Safe.rename continuation.program (Generated.skipPair _) continuation.safe)
              (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var .head))
                (binary_safe (Safe.of_pure (Body.mul_pure rfl) Measure.Set.univ)
                  (Safe.projectSecond (Safe.var (.tail (.tail .head))))
                  (Safe.projectSecond (Safe.var .head))))))) }
  | .point, .terms count, source, continuation =>
      { program :=
          ch% do
              let entry ← source.program
              let drawn ← pure entry.1
              let output ← continuation.program.rename (Generated.skipPair _)
              return scaleEntries entry.2 count output
        safe := Safe.Meaning.bind_safe _ _ source.safe
          (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var .head)))
            (Safe.Meaning.bind_safe _ _
              (Safe.rename continuation.program (Generated.skipPair _) continuation.safe)
              (Safe.ret (scaleEntries_safe
                (Safe.projectSecond (Safe.var (.tail (.tail .head)))) count (Safe.var .head))))) }
  | .terms count, _, source, continuation =>
      let fiber := runEntriesAt continuation count
      { program :=
          ch% do
              let entries ← source.program
              fiber.program
        safe := Safe.Meaning.bind_safe _ _ source.safe fiber.safe }

/-- Normalization at any QBS context and arbitrary result type `ty`. -/
@[trust_claim] def normalize {ty : Ty} (source : GeneratedAt context ty)
    (mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet) (massPure : Pure mass) :
    GeneratedAt context ty where
  program :=
    ch% do
      let entry ← source.program
      return (entry.1, Dual.Core.binary (fun _jets => Dual.Core.Body.divClassified) entry.2
        (mass.weaken _))
  safe := Safe.Meaning.bind_safe _ _ source.safe
    (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var .head))
      (binary_safe (Safe.of_pure Body.divClassified_pure Measure.Set.univ)
        (Safe.projectSecond (Safe.var .head))
        (Safe.rename mass (Renaming.weaken _) (Safe.of_pure massPure Measure.Set.univ)))))

end GeneratedAt

end RePPL.Inference.ADEV.Code

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
