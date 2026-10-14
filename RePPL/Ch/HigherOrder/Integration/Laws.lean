import RePPL.Ch.HigherOrder.Integration.Relation
import Trust.Claim

set_option autoImplicit false

/-!
# Compatibility rules of the integrator relation

One rule per construct the integrator translation covers: each relates the
source meaning of the construct to the operator its translation denotes,
given related children. Variables, abstraction, application and pairs follow
from the shape of the relation. A return integrates against a Dirac law, and
an expectation block or a score integrates through `mass_bind`. Sequencing is
quasi-Borel Fubini (`SFinite.integral_bind`): the inner integral is again a
test because `SFinite.integral` is a morphism jointly in test and law.
-/

namespace RePPL.Ch.HigherOrder.Integration

open Problib Problib.QuasiBorel

/-- Related environments look up related values. -/
@[trust_claim] theorem IRel.lookup : {context : Ctx} → {ty : Ty} → (boundVar : Var context ty) →
    (input : (environment context).Carrier) →
    (image : (environment (integratorContext context)).Carrier) → IEnvRel context input image →
    IRel ty (HigherOrder.lookup boundVar input) (HigherOrder.lookup (integratorVar boundVar) image)
  | _, _, .head, _, _, related => related.1
  | _, _, .tail boundVar, input, image, related => IRel.lookup boundVar input.2 image.2 related.2

@[trust_claim] theorem related_var {context : Ctx} {ty : Ty} (boundVar : Var context ty) :
    Related (judgment := .val ty) (lookup boundVar) (lookup (integratorVar boundVar)) :=
  fun input image related => IRel.lookup boundVar input image related

@[trust_claim] theorem related_lam {context : Ctx} {argument result : Ty}
    {body : Hom (environment (argument :: context)) (space result)}
    {body' : Hom (environment (integratorContext (argument :: context))) (space (integrator result))}
    (related : Related (judgment := .val result) body body') :
    Related (judgment := .val (.arrow argument result)) (abstractValue body)
      (abstractValue (context := integratorContext context) body') :=
  fun input image environment value translated argumentRelated =>
    related (value, input) (translated, image) ⟨argumentRelated, environment⟩

@[trust_claim] theorem related_app {context : Ctx} {argument result : Ty}
    {function : Hom (environment context) (space (.arrow argument result))}
    {function' : Hom (environment (integratorContext context)) (space (integrator (.arrow argument result)))}
    {value : Hom (environment context) (space argument)}
    {value' : Hom (environment (integratorContext context)) (space (integrator argument))}
    (functionRelated : Related (judgment := .val (.arrow argument result)) function function')
    (valueRelated : Related (judgment := .val argument) value value') :
    Related (judgment := .val result) (Hom.comp (Space.evaluate _ _) (Space.pair function value))
      (Hom.comp (Space.evaluate (space (integrator argument)) (space (integrator result)))
        (Space.pair function' value')) :=
  fun input image environment =>
    functionRelated input image environment _ _ (valueRelated input image environment)

@[trust_claim] theorem related_pair {context : Ctx} {left right : Ty}
    {first : Hom (environment context) (space left)}
    {first' : Hom (environment (integratorContext context)) (space (integrator left))}
    {second : Hom (environment context) (space right)}
    {second' : Hom (environment (integratorContext context)) (space (integrator right))}
    (firstRelated : Related (judgment := .val left) first first')
    (secondRelated : Related (judgment := .val right) second second') :
    Related (judgment := .val (.product left right)) (Space.pair first second)
      (Space.pair first' second') :=
  fun input image environment =>
    ⟨firstRelated input image environment, secondRelated input image environment⟩

/-- Forcing a thunk value runs it: code relates as its thunk does. -/
@[trust_claim] theorem related_force {context : Ctx} {grade : Grade} {result : Ty}
    {thunk : Hom (environment context) (space (.thunk grade result))}
    {thunk' : Hom (environment (integratorContext context)) (space (integrator (.thunk grade result)))}
    (related : Related (judgment := .val (.thunk grade result)) thunk thunk') :
    Related (judgment := .code grade result) thunk thunk' :=
  related

/-- A return integrates a continuation at the returned value. -/
@[trust_claim] theorem related_ret {context : Ctx} {result : Ty}
    {value : Hom (environment context) (space result)}
    {value' : Hom (environment (integratorContext context)) (space (integrator result))}
    (related : Related (judgment := .val result) value value') :
    Related (judgment := .code .prob result) (Hom.comp (Laws.unit .prob _) value)
      (cpsReturn .prob value') := by
  intro input image environment test continuation agree
  change SFinite.mass _ (continuation (value' image)) =
    Measure.lintegral (Laws.embed .prob _ (Laws.unit .prob _ (value input))).val test
  rw [Laws.embed_unit, ← SFinite.integral_apply, SFinite.integral_pure]
  exact agree _ _ (related input image environment)

/-- An expectation block describes its law when `translate` relates every
value to its translation. -/
@[trust_claim] theorem integrates_expectation {ty : Ty} (grade : Grade)
    {translate : Hom (space ty) (space (integrator ty))}
    (translated : ∀ value, IRel ty value (translate value)) (law : (laws grade (space ty)).Carrier) :
    IRel (.thunk grade ty) law (expectation grade translate law) := by
  intro test continuation agree
  rw [expectation_apply, SFinite.mass_bind]
  exact congrArg (Measure.lintegral _)
    (funext fun value => agree value (translate value) (translated value))

/-- A law read identically on both sides, such as a primitive at equal ground
arguments, relates to its expectation block. -/
@[trust_claim] theorem related_expectation {context : Ctx} {grade : Grade} {ty : Ty}
    {law : Hom (environment context) (laws grade (space ty))}
    {law' : Hom (environment (integratorContext context)) (laws grade (space ty))}
    (same : ∀ input image, IEnvRel context input image → law input = law' image)
    {translate : Hom (space ty) (space (integrator ty))}
    (translated : ∀ value, IRel ty value (translate value)) :
    Related (judgment := .code grade ty) law (Hom.comp (expectation grade translate) law') := by
  intro input image environment
  change IRel (.thunk grade ty) (law input) (expectation grade translate (law' image))
  rw [same input image environment]
  exact integrates_expectation grade translated (law' image)

/-- A score weights the unit continuation by its weight. -/
@[trust_claim] theorem related_score {context : Ctx}
    {weight : Hom (environment context) (space .nnreal)}
    {weight' : Hom (environment (integratorContext context)) (space .nnreal)}
    (related : Related (judgment := .val .nnreal) weight weight') :
    Related (judgment := .code .sfin .unit) (Hom.comp scoreValue weight) (cpsScore weight') := by
  intro input image environment test continuation agree
  have equal : weight input = weight' image := related input image environment
  change SFinite.mass _ (cpsScore weight' image continuation) =
    Measure.lintegral (scoreValue (weight input)).val test
  rw [cpsScore_apply, SFinite.mass_bind, equal]
  exact congrArg (Measure.lintegral _) (funext fun point => agree point point rfl)

/-- Sequencing integrates the body's integral against the source: the
continuation passed to the source integrates the body at each translated
value, and Fubini reads the composite as one integral. -/
@[trust_claim] theorem related_bind {context : Ctx} {first result : Ty} {left right : Grade}
    {source : Hom (environment context) (laws left (space first))}
    {body : Hom (environment (first :: context)) (laws right (space result))}
    {source' : Hom (environment (integratorContext context)) (space (integrator (.thunk left first)))}
    {body' : Hom (environment (integratorContext (first :: context)))
      (space (integrator (.thunk right result)))}
    (sourceRelated : Related (judgment := .code left first) source source')
    (bodyRelated : Related (judgment := .code right result) body body') :
    Related (judgment := .code (Grade.join left right) result) (Laws.sequence left right source body)
      (cpsBind source' body') := by
  intro input image environment test continuation agree
  change SFinite.mass _ (cpsBind source' body' image continuation) =
    Measure.lintegral (Laws.embed (Grade.join left right) (space result)
      (Laws.sequence left right source body input)).val test
  rw [cpsBind_apply, Laws.sequence_apply, Laws.embed_bind, Laws.embed_widenLeft,
    ← SFinite.integral_apply, SFinite.integral_bind, SFinite.integral_apply]
  refine sourceRelated input image environment _ _ fun value translated valueRelated => ?_
  change SFinite.mass _ (body' (translated, image) continuation) =
    SFinite.integral _ (test, Laws.embed (Grade.join left right) (space result)
      (Laws.widenRight left right (space result) (body (value, input))))
  rw [Laws.embed_widenRight, SFinite.integral_apply]
  exact bodyRelated (value, input) (translated, image) ⟨valueRelated, environment⟩ test
    continuation agree

end RePPL.Ch.HigherOrder.Integration
