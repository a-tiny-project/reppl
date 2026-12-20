module

public import RePPL.Ch.Meaning.Space.Laws
public import Probability.QuasiBorel.SFinite.Weight
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The integrator translation's types and relation

The integrator translation turns a program into a description of its integral.
A law of type `τ` becomes an expectation operator: given a continuation that
reads a translated value as an integral, it returns the integral of that
continuation against the law. An integral is itself a program value, a thunk
of an s-finite law on `unit` (`outcome`), read as that law's total mass. It
need not be finite, and nothing here evaluates it.

The relation `IRel` says when a translated value describes a source value. At
ground types the two are equal. At laws it is `Integrates`: whenever a
continuation's masses agree with a test on related values over a measurable set
of full measure, the operator's mass is the test's integral against the law. Functions relate when they send related
arguments to related results. So a returned closure or law is compared through
the tests it supports, never by carrier equality.
-/

namespace RePPL.Inference.Exact.Integration.Relation

open RePPL.Ch
open Probability Probability.QuasiBorel

/-- The type of an opaque nonnegative integral. -/
@[reducible, trust_claim] def outcome : Syntax.Type.Ty := .thunk .sfin .unit

mutual
/-- Translate a type: ground types are unchanged, data and functions are
translated componentwise, and a thunk at `τ` becomes `(Iτ → outcome) → outcome`.
A declaration keeps its shape and translates its fields. -/
@[reducible, trust_claim] def integrator : Syntax.Type.Ty → Syntax.Type.Ty
  | .unit => .unit
  | .bool => .bool
  | .atom => .atom
  | .nat => .nat
  | .real domain => .real domain
  | .index shape => .index shape
  | .product left right => .product (integrator left) (integrator right)
  | .sum left right => .sum (integrator left) (integrator right)
  | .arrow argument result => .arrow (integrator argument) (integrator result)
  | .tensor shape element => .tensor shape (integrator element)
  | .thunk _ result => .arrow (.arrow (integrator result) outcome) outcome
  | .data children fields sort => .data children (integratorFields fields) sort
/-- A declaration's fields, each translated. -/
@[reducible, trust_claim] def integratorFields :
    {children : Syntax.Type.Children} → Syntax.Type.Fields children → Syntax.Type.Fields children
  | _, .nil => .nil
  | _, .cons head tail => .cons (integratorFieldList head) (integratorFields tail)
/-- A sort's fields, each translated. -/
@[reducible, trust_claim] def integratorFieldList :
    {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → Syntax.Type.FieldList ctors
  | _, .nil => .nil
  | _, .cons field tail => .cons (integrator field) (integratorFieldList tail)
end

@[reducible, trust_claim] def integratorContext (context : Syntax.Core.Ctx) : Syntax.Core.Ctx :=
  context.map integrator

/-- Code at `τ` translates to a value of the translated thunk type. -/
@[trust_claim] def integratorJudgment : Syntax.Core.Judgment → Syntax.Core.Judgment
  | .val ty => .val (integrator ty)
  | .args types => .args (integratorContext types)
  | .code grade ty => .val (integrator (.thunk grade ty))

@[trust_claim] def integratorVar :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var context ty →
      Syntax.Core.Var (integratorContext context) (integrator ty)
  | _, _, .head => .head
  | _, _, .tail boundVar => .tail (integratorVar boundVar)

/-- Continuations at `τ`: translated values to integrals. -/
noncomputable abbrev continuations (ty : Syntax.Type.Ty) :
    QuasiBorel.Space Meaning.Space.Types.randomSource :=
  Meaning.Space.Types.space (.arrow (integrator ty) outcome)

/-- `operator` describes `law` under `related`: take any measurable set of full
measure under the law, and any continuation whose masses equal a test's values
at the related points over that set. Then the operator's mass at the
continuation is the test's integral against the law. Agreement is asked only
where the law lives, so a continuation may do anything at values the law never
draws. -/
@[trust_claim] def Integrates {domain image : QuasiBorel.Space Meaning.Space.Types.randomSource}
    (related : domain.Carrier → image.Carrier → Prop) (law : SFinite.Law domain)
    (operator : Hom (Space.exponential image (Meaning.Space.Types.space outcome))
      (Meaning.Space.Types.space outcome)) : Prop :=
  ∀ (support : Measure.Set domain.Carrier),
    domain.toMeasurable.Measurable support →
      law.val (Measure.Set.complement support) = Real.ENNReal.zero →
      ∀ (test : Hom domain SFinite.weightSpace)
        (continuation : Hom image (Meaning.Space.Types.space outcome)),
        (∀ value,
            support value →
              ∀ translated,
                related value translated →
                  SFinite.mass (Meaning.Space.Types.space .unit) (continuation translated) =
                    test value) →
          SFinite.mass (Meaning.Space.Types.space .unit) (operator continuation) =
            Measure.lintegral law.val test

/-- Every law puts no mass off the whole space. -/
@[trust_claim] theorem null_univ {domain : QuasiBorel.Space Meaning.Space.Types.randomSource}
    (law : SFinite.Law domain) :
    law.val (Measure.Set.complement Measure.Set.univ) = Real.ENNReal.zero := by
  have empty : Measure.Set.complement (Measure.Set.univ : Measure.Set domain.Carrier) =
      Measure.Set.empty := funext fun _ => propext ⟨fun outside => outside trivial, False.elim⟩
  rw [empty]
  exact law.val.empty_apply

/-- A continuation that agrees with a test at every related pair is integrated
to the test's integral: the whole space is a support. -/
@[trust_claim] theorem Integrates.global
    {domain image : QuasiBorel.Space Meaning.Space.Types.randomSource}
    {related : domain.Carrier → image.Carrier → Prop} {law : SFinite.Law domain}
    {operator : Hom (Space.exponential image (Meaning.Space.Types.space outcome))
      (Meaning.Space.Types.space outcome)}
    (integrates : Integrates related law operator) (test : Hom domain SFinite.weightSpace)
    (continuation : Hom image (Meaning.Space.Types.space outcome))
    (agree : ∀ value translated,
      related value translated →
        SFinite.mass (Meaning.Space.Types.space .unit) (continuation translated) = test value) :
    SFinite.mass (Meaning.Space.Types.space .unit) (operator continuation) =
      Measure.lintegral law.val test :=
  integrates Measure.Set.univ domain.toMeasurable.univ (null_univ law) test continuation
    fun value _ => agree value

mutual
/-- The integrator's logical relation between a value and its translation.
Trees relate when they have one shape and related fields node by node. -/
@[trust_claim] def IRel :
    (ty : Syntax.Type.Ty) →
      (Meaning.Space.Types.space ty).Carrier →
      (Meaning.Space.Types.space (integrator ty)).Carrier →
      Prop
  | .unit, value, image => value = image
  | .bool, value, image => value = image
  | .atom, value, image => value = image
  | .nat, value, image => value = image
  | .real _, value, image => value = image
  | .index _, value, image => value = image
  | .product left right, value, image => IRel left value.1 image.1 ∧ IRel right value.2 image.2
  | .sum left right, value, image => Sum.LiftRel (IRel left) (IRel right) value image
  | .arrow argument result, function, image =>
      ∀ value translated,
        IRel argument value translated → IRel result (function value) (image translated)
  | .tensor _ element, tensor, image => ∀ index, IRel element (tensor index) (image index)
  | .thunk grade result, law, operator =>
      Integrates (IRel result)
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space result) law) operator
  | .data children fields _, value, image =>
      Probability.Tree.Lift
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
          IRel.fields fields sort ctor.val)
        value image
/-- The relation at a declaration's field, by sort and constructor position. -/
@[trust_claim] def IRel.fields :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort ctor : Nat) →
      (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
      (Meaning.Space.Types.Fields.fieldSpace (integratorFields fields) sort ctor).Carrier →
      Prop
  | _, .nil, _, _, value, image => value = image
  | _, .cons head _, 0, ctor, value, image => IRel.fieldList head ctor value image
  | _, .cons _ tail, sort + 1, ctor, value, image => IRel.fields tail sort ctor value image
/-- The relation at a constructor's field, by position. -/
@[trust_claim] def IRel.fieldList :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      (ctor : Nat) →
      (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
      (Meaning.Space.Types.FieldList.fieldSpace (integratorFieldList fields) ctor).Carrier →
      Prop
  | _, .nil, _, value, image => value = image
  | _, .cons field _, 0, value, image => IRel field value image
  | _, .cons _ tail, ctor + 1, value, image => IRel.fieldList tail ctor value image
end

/-- Environments relate componentwise. -/
@[trust_claim] def IEnvRel :
    (context : Syntax.Core.Ctx) →
      (Meaning.Space.Types.environment context).Carrier →
      (Meaning.Space.Types.environment (integratorContext context)).Carrier →
      Prop
  | [], _, _ => True
  | ty :: context, input, image => IRel ty input.1 image.1 ∧ IEnvRel context input.2 image.2

/-- The relation at a judgment; code relates as its thunk does. -/
@[trust_claim] def IJRel :
    (judgment : Syntax.Core.Judgment) →
      (Meaning.Space.Values.judgmentSpace judgment).Carrier →
      (Meaning.Space.Values.judgmentSpace (integratorJudgment judgment)).Carrier →
      Prop
  | .val ty, value, image => IRel ty value image
  | .args types, values, images => IEnvRel types values images
  | .code grade ty, law, operator => IRel (.thunk grade ty) law operator

/-- A source meaning and a translated meaning send related environments to
related results. The integrator's fundamental theorem states this per phrase. -/
@[trust_claim] def Related {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Values.judgmentSpace judgment))
    (target : Hom (Meaning.Space.Types.environment (integratorContext context))
      (Meaning.Space.Values.judgmentSpace (integratorJudgment judgment))) : Prop :=
  ∀ input image, IEnvRel context input image → IJRel judgment (source input) (target image)

/-! ## Operators the translated code denotes -/

section Operators

variable {parameter : QuasiBorel.Space Meaning.Space.Types.randomSource}

/-- `λk. k v`: the integral of a continuation against a Dirac law. -/
@[trust_claim] noncomputable def cpsReturn {ty : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (value : Hom parameter (Meaning.Space.Types.space (integrator ty))) :
    Hom parameter (Meaning.Space.Types.space (integrator (.thunk grade ty))) :=
  Space.curry (Hom.comp (Space.evaluate _ _)
    (Space.pair (Space.second parameter (continuations ty))
      (Hom.comp value (Space.first parameter (continuations ty)))))

/-- The continuation a bind passes its source: `λx. body (x, ρ) k`. -/
@[trust_claim] noncomputable def bindContinuation {first result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (body : Hom (Space.product (Meaning.Space.Types.space (integrator first)) parameter)
      (Meaning.Space.Types.space (integrator (.thunk grade result)))) :
    Hom (Space.product parameter (continuations result)) (continuations first) :=
  Space.curry (Hom.comp (Space.evaluate _ _)
    (Space.pair
      (Hom.comp body (Space.pair (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _))))
      (Hom.comp (Space.second _ _) (Space.first _ _))))

/-- `λk. source (λx. body x k)`: sequencing in continuation-passing form. -/
@[trust_claim] noncomputable def cpsBind {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    (source : Hom parameter (Meaning.Space.Types.space (integrator (.thunk left first))))
    (body : Hom (Space.product (Meaning.Space.Types.space (integrator first)) parameter)
      (Meaning.Space.Types.space (integrator (.thunk right result)))) :
    Hom parameter
      (Meaning.Space.Types.space
        (integrator (.thunk (Syntax.Type.Grade.join left right) result))) :=
  Space.curry (Hom.comp (Space.evaluate _ _)
    (Space.pair (Hom.comp source (Space.first _ _)) (bindContinuation body)))

/-- `λk. thunk (score w; force (k ()))`. -/
@[trust_claim] noncomputable def cpsScore
    (weight : Hom parameter (Meaning.Space.Types.space (.real .nonneg))) :
    Hom parameter (Meaning.Space.Types.space (integrator (.thunk .sfin .unit))) :=
  Space.curry (Hom.comp
    (SFinite.bindValue (Meaning.Space.Types.space .unit) (Meaning.Space.Types.space .unit))
    (Space.pair (Space.second parameter (continuations .unit))
      (Hom.comp Meaning.Space.Primitive.scoreValue (Hom.comp weight (Space.first _ _)))))

/-- `λk. thunk (x ← law; force (k (φ x)))`: the expectation block of a law,
with its values carried to the translated type by `φ`. -/
@[trust_claim] noncomputable def expectation {ty : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (translate : Hom (Meaning.Space.Types.space ty) (Meaning.Space.Types.space (integrator ty))) :
    Hom (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty))
      (Meaning.Space.Types.space (integrator (.thunk grade ty))) :=
  Space.curry (Hom.comp
    (SFinite.bindValue (Meaning.Space.Types.space ty) (Meaning.Space.Types.space .unit))
    (Space.pair
      (Hom.comp
        (Space.curry (Hom.comp (Space.evaluate _ _)
          (Space.productMap (Hom.identity (continuations ty)) translate)))
        (Space.second _ _))
      (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
        (Space.first _ _))))

@[trust_claim] theorem cpsBind_apply {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    (source : Hom parameter (Meaning.Space.Types.space (integrator (.thunk left first))))
    (body : Hom (Space.product (Meaning.Space.Types.space (integrator first)) parameter)
      (Meaning.Space.Types.space (integrator (.thunk right result))))
    (point : parameter.Carrier) (continuation : (continuations result).Carrier) :
    cpsBind source body point continuation =
      source point (bindContinuation body (point, continuation)) :=
  rfl

@[trust_claim] theorem cpsScore_apply
    (weight : Hom parameter (Meaning.Space.Types.space (.real .nonneg))) (point : parameter.Carrier)
    (continuation : (continuations .unit).Carrier) :
    cpsScore weight point continuation =
      SFinite.bind (Meaning.Space.Primitive.scoreValue (weight point)) continuation :=
  SFinite.bindValue_apply (domain := Meaning.Space.Types.space .unit)
    (codomain := Meaning.Space.Types.space .unit) continuation
    (Meaning.Space.Primitive.scoreValue (weight point))

@[trust_claim] theorem expectation_apply {ty : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (translate : Hom (Meaning.Space.Types.space ty) (Meaning.Space.Types.space (integrator ty)))
    (law : (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty)).Carrier)
    (continuation : (continuations ty).Carrier) :
    expectation grade translate law continuation =
      SFinite.bind (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) law)
        (Hom.comp continuation translate) :=
  SFinite.bindValue_apply (Hom.comp continuation translate)
    (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) law)

end Operators

end RePPL.Inference.Exact.Integration.Relation
