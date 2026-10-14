import RePPL.Ch.HigherOrder.Laws
import Problib.QuasiBorel.SFinite.Weight
import Trust.Claim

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
continuation's masses agree with a test on related values, the operator's mass
is the test's integral against the law. Functions relate when they send related
arguments to related results. So a returned closure or law is compared through
the tests it supports, never by carrier equality.
-/

namespace RePPL.Ch.HigherOrder.Integration

open Problib Problib.QuasiBorel

universe u v

/-- The type of an opaque nonnegative integral. -/
@[reducible, trust_claim] def outcome : Ty := .thunk .sfin .unit

/-- Translate a type: ground types are unchanged, data and functions are
translated componentwise, and a thunk at `τ` becomes `(Iτ → outcome) → outcome`. -/
@[reducible, trust_claim] def integrator : Ty → Ty
  | .unit => .unit
  | .bool => .bool
  | .atom => .atom
  | .nat => .nat
  | .real => .real
  | .nnreal => .nnreal
  | .positive => .positive
  | .unitInterval => .unitInterval
  | .index shape => .index shape
  | .product left right => .product (integrator left) (integrator right)
  | .sum left right => .sum (integrator left) (integrator right)
  | .arrow argument result => .arrow (integrator argument) (integrator result)
  | .tensor shape element => .tensor shape (integrator element)
  | .list element => .list (integrator element)
  | .thunk _ result => .arrow (.arrow (integrator result) outcome) outcome

@[reducible, trust_claim] def integratorContext (context : Ctx) : Ctx :=
  context.map integrator

/-- Code at `τ` translates to a value of the translated thunk type. -/
@[trust_claim] def integratorJudgment : Judgment → Judgment
  | .val ty => .val (integrator ty)
  | .args types => .args (integratorContext types)
  | .code grade ty => .val (integrator (.thunk grade ty))

@[trust_claim] def integratorVar : {context : Ctx} → {ty : Ty} →
    Var context ty → Var (integratorContext context) (integrator ty)
  | _, _, .head => .head
  | _, _, .tail boundVar => .tail (integratorVar boundVar)

/-- Continuations at `τ`: translated values to integrals. -/
noncomputable abbrev continuations (ty : Ty) : QuasiBorel.Space randomSource :=
  space (.arrow (integrator ty) outcome)

/-- `operator` describes `law` under `related`: every continuation whose
masses equal a test's values on related points has, under the operator, the
mass of the test's integral against the law. -/
@[trust_claim] def Integrates {domain image : QuasiBorel.Space randomSource}
    (related : domain.Carrier → image.Carrier → Prop) (law : SFinite.Law domain)
    (operator : Hom (Space.exponential image (space outcome)) (space outcome)) : Prop :=
  ∀ (test : Hom domain SFinite.weightSpace) (continuation : Hom image (space outcome)),
    (∀ value translated, related value translated →
      SFinite.mass (space .unit) (continuation translated) = test value) →
    SFinite.mass (space .unit) (operator continuation) = Measure.lintegral law.val test

/-- Related lists have equal lengths and related entries. -/
@[trust_claim] def listRelation {α : Type u} {β : Type v} (related : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | value :: values, image :: images => related value image ∧ listRelation related values images
  | _, _ => False

/-- The integrator's logical relation between a value and its translation. -/
@[trust_claim] def IRel : (ty : Ty) → (space ty).Carrier → (space (integrator ty)).Carrier → Prop
  | .unit, value, image => value = image
  | .bool, value, image => value = image
  | .atom, value, image => value = image
  | .nat, value, image => value = image
  | .real, value, image => value = image
  | .nnreal, value, image => value = image
  | .positive, value, image => value = image
  | .unitInterval, value, image => value = image
  | .index _, value, image => value = image
  | .product left right, value, image => IRel left value.1 image.1 ∧ IRel right value.2 image.2
  | .sum left right, value, image => Sum.LiftRel (IRel left) (IRel right) value image
  | .arrow argument result, function, image =>
      ∀ value translated, IRel argument value translated →
        IRel result (function value) (image translated)
  | .tensor _ element, tensor, image => ∀ index, IRel element (tensor index) (image index)
  | .list element, values, images => listRelation (IRel element) values images
  | .thunk grade result, law, operator =>
      Integrates (IRel result) (Laws.embed grade (space result) law) operator

/-- Environments relate componentwise. -/
@[trust_claim] def IEnvRel : (context : Ctx) → (environment context).Carrier →
    (environment (integratorContext context)).Carrier → Prop
  | [], _, _ => True
  | ty :: context, input, image => IRel ty input.1 image.1 ∧ IEnvRel context input.2 image.2

/-- The relation at a judgment; code relates as its thunk does. -/
@[trust_claim] def IJRel : (judgment : Judgment) → (judgmentSpace judgment).Carrier →
    (judgmentSpace (integratorJudgment judgment)).Carrier → Prop
  | .val ty, value, image => IRel ty value image
  | .args types, values, images => IEnvRel types values images
  | .code grade ty, law, operator => IRel (.thunk grade ty) law operator

/-- A source meaning and a translated meaning send related environments to
related results. The integrator's fundamental theorem states this per phrase. -/
@[trust_claim] def Related {context : Ctx} {judgment : Judgment}
    (source : Hom (environment context) (judgmentSpace judgment))
    (target : Hom (environment (integratorContext context))
      (judgmentSpace (integratorJudgment judgment))) : Prop :=
  ∀ input image, IEnvRel context input image → IJRel judgment (source input) (target image)

/-! ## Operators the translated code denotes -/

section Operators

variable {parameter : QuasiBorel.Space randomSource}

/-- `λk. k v`: the integral of a continuation against a Dirac law. -/
@[trust_claim] noncomputable def cpsReturn {ty : Ty} (grade : Grade)
    (value : Hom parameter (space (integrator ty))) :
    Hom parameter (space (integrator (.thunk grade ty))) :=
  Space.curry (Hom.comp (Space.evaluate _ _)
    (Space.pair (Space.second parameter (continuations ty))
      (Hom.comp value (Space.first parameter (continuations ty)))))

/-- The continuation a bind passes its source: `λx. body (x, ρ) k`. -/
@[trust_claim] noncomputable def bindContinuation {first result : Ty} {grade : Grade}
    (body : Hom (Space.product (space (integrator first)) parameter)
      (space (integrator (.thunk grade result)))) :
    Hom (Space.product parameter (continuations result)) (continuations first) :=
  Space.curry (Hom.comp (Space.evaluate _ _)
    (Space.pair
      (Hom.comp body (Space.pair (Space.second _ _)
        (Hom.comp (Space.first _ _) (Space.first _ _))))
      (Hom.comp (Space.second _ _) (Space.first _ _))))

/-- `λk. source (λx. body x k)`: sequencing in continuation-passing form. -/
@[trust_claim] noncomputable def cpsBind {first result : Ty} {left right : Grade}
    (source : Hom parameter (space (integrator (.thunk left first))))
    (body : Hom (Space.product (space (integrator first)) parameter)
      (space (integrator (.thunk right result)))) :
    Hom parameter (space (integrator (.thunk (Grade.join left right) result))) :=
  Space.curry (Hom.comp (Space.evaluate _ _)
    (Space.pair (Hom.comp source (Space.first _ _)) (bindContinuation body)))

/-- `λk. thunk (score w; force (k ()))`. -/
@[trust_claim] noncomputable def cpsScore (weight : Hom parameter (space .nnreal)) :
    Hom parameter (space (integrator (.thunk .sfin .unit))) :=
  Space.curry (Hom.comp (SFinite.bindValue (space .unit) (space .unit))
    (Space.pair (Space.second parameter (continuations .unit))
      (Hom.comp scoreValue (Hom.comp weight (Space.first _ _)))))

/-- `λk. thunk (x ← law; force (k (φ x)))`: the expectation block of a law,
with its values carried to the translated type by `φ`. -/
@[trust_claim] noncomputable def expectation {ty : Ty} (grade : Grade)
    (translate : Hom (space ty) (space (integrator ty))) :
    Hom (laws grade (space ty)) (space (integrator (.thunk grade ty))) :=
  Space.curry (Hom.comp (SFinite.bindValue (space ty) (space .unit))
    (Space.pair
      (Hom.comp (Space.curry (Hom.comp (Space.evaluate _ _)
        (Space.productMap (Hom.identity (continuations ty)) translate)))
        (Space.second _ _))
      (Hom.comp (Laws.embed grade (space ty)) (Space.first _ _))))

@[trust_claim] theorem cpsBind_apply {first result : Ty} {left right : Grade}
    (source : Hom parameter (space (integrator (.thunk left first))))
    (body : Hom (Space.product (space (integrator first)) parameter)
      (space (integrator (.thunk right result))))
    (point : parameter.Carrier) (continuation : (continuations result).Carrier) :
    cpsBind source body point continuation =
      source point (bindContinuation body (point, continuation)) :=
  rfl

@[trust_claim] theorem cpsScore_apply (weight : Hom parameter (space .nnreal))
    (point : parameter.Carrier) (continuation : (continuations .unit).Carrier) :
    cpsScore weight point continuation = SFinite.bind (scoreValue (weight point)) continuation :=
  SFinite.bindValue_apply (domain := space .unit) (codomain := space .unit) continuation
    (scoreValue (weight point))

@[trust_claim] theorem expectation_apply {ty : Ty} (grade : Grade)
    (translate : Hom (space ty) (space (integrator ty))) (law : (laws grade (space ty)).Carrier)
    (continuation : (continuations ty).Carrier) :
    expectation grade translate law continuation =
      SFinite.bind (Laws.embed grade (space ty) law) (Hom.comp continuation translate) :=
  SFinite.bindValue_apply (Hom.comp continuation translate) (Laws.embed grade (space ty) law)

end Operators

end RePPL.Ch.HigherOrder.Integration
