module

public import RePPL.Ch.Meaning.Space.Values
public import Probability.QuasiBorel.SFinite.Probability.Monad
public import Probability.QuasiBorel.SFinite.Probability.Normalize
public import Probability.QuasiBorel.SFinite.Mass.Monad
public import Probability.QuasiBorel.SFinite.Closed
public import Probability.QuasiBorel.SFinite.Commutative
public import Probability.QuasiBorel.SFinite.Scale
public import Probability.Real.Extended.Multiplication
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Program equations

The equations of higher-order code, stated as equalities of `meaning` at
both sides. A law of either grade embeds injectively into s-finite laws, so
each equation is proved once, by the s-finite monad laws, and read back at its
grade. Grades that differ only by the `Grade.join` laws are related by
`Laws.transport`. Normalization's equations read normalized laws as
measures and close by Probability's normalization lemmas.
-/

namespace RePPL.Ch.Meaning.Space.Laws

open Probability Probability.QuasiBorel

section

variable {domain codomain : Space SFinite.realSource}

/-- Two morphisms into the laws of a grade agree when their s-finite readings
agree at every point. -/
@[trust_claim] theorem ext_embed (grade : Syntax.Type.Grade)
    {first second : Hom domain (Monad.laws grade codomain)}
    (equal : ∀ point,
      Monad.Laws.embed grade codomain (first point) =
        Monad.Laws.embed grade codomain (second point)) : first = second :=
  Hom.ext fun point => Monad.Laws.embed_injective grade codomain (equal point)

@[trust_claim] theorem embed_unit (grade : Syntax.Type.Grade) (point : domain.Carrier) :
    Monad.Laws.embed grade domain (Monad.Laws.unit grade domain point) =
      SFinite.pure domain point := by
  cases grade
  · exact SFinite.ofProbability_pure point
  · rfl

@[trust_claim] theorem embed_bind (grade : Syntax.Type.Grade)
    (law : (Monad.laws grade domain).Carrier) (kernel : Hom domain (Monad.laws grade codomain)) :
    Monad.Laws.embed grade codomain (Monad.Laws.bind grade law kernel) =
      SFinite.bind (Monad.Laws.embed grade domain law)
        (Hom.comp (Monad.Laws.embed grade codomain) kernel) := by
  cases grade
  · exact SFinite.ofProbability_bind law kernel
  · exact congrArg (SFinite.bind law) (Hom.ext fun _ => rfl)

@[trust_claim] theorem embed_widenLeft (left right : Syntax.Type.Grade)
    (space : Space SFinite.realSource) (law : (Monad.laws left space).Carrier) :
    Monad.Laws.embed (Syntax.Type.Grade.join left right) space
        (Monad.Laws.widenLeft left right space law) = Monad.Laws.embed left space law := by
  cases left <;> cases right <;> rfl

@[trust_claim] theorem embed_widenRight (left right : Syntax.Type.Grade)
    (space : Space SFinite.realSource) (law : (Monad.laws right space).Carrier) :
    Monad.Laws.embed (Syntax.Type.Grade.join left right) space
        (Monad.Laws.widenRight left right space law) = Monad.Laws.embed right space law := by
  cases left <;> cases right <;> rfl

/-- Read a morphism into the laws of one grade at an equal grade. -/
@[trust_claim] noncomputable def transport {grade other : Syntax.Type.Grade} (equal : grade = other)
    (morphism : Hom domain (Monad.laws grade codomain)) : Hom domain (Monad.laws other codomain) :=
  equal ▸ morphism

@[trust_claim] theorem embed_transport {grade other : Syntax.Type.Grade} (equal : grade = other)
    (morphism : Hom domain (Monad.laws grade codomain)) (point : domain.Carrier) :
    Monad.Laws.embed other codomain (transport equal morphism point) =
      Monad.Laws.embed grade codomain (morphism point) := by
  cases equal
  rfl

/-- Pushforward commutes with reading a law as an s-finite law. -/
@[trust_claim] theorem embed_map (grade : Syntax.Type.Grade)
    {domain codomain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    (function : QuasiBorel.Hom domain codomain) (law : (Monad.laws grade domain).Carrier) :
    Monad.Laws.embed grade codomain (Tensor.Laws.map grade function law) =
      QuasiBorel.SFinite.map function (Monad.Laws.embed grade domain law) := by
  cases grade
  · exact QuasiBorel.SFinite.ofProbability_map function law
  · rfl

/-- A finite product of laws read as an s-finite law is the s-finite product of
its factors' readings. -/
@[trust_claim] theorem embed_finProduct (grade : Syntax.Type.Grade)
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource} (count : Nat)
    (family : Fin count → QuasiBorel.Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    Monad.Laws.embed grade (QuasiBorel.Space.pi fun _ : Fin count => domain)
        (Tensor.Laws.finProduct grade count family point) =
      QuasiBorel.SFinite.sequence count
        (fun index => QuasiBorel.Hom.comp (Monad.Laws.embed grade domain) (family index))
        point := by
  cases grade
  · exact QuasiBorel.Probability.ofProbability_sequence count family point
  · exact QuasiBorel.SFinite.sequence_congr_at count _ _ fun _ => rfl

/-- A shape product of laws read as an s-finite law is the s-finite shape product
of its factors' readings. -/
@[trust_claim] theorem embed_product (grade : Syntax.Type.Grade)
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → QuasiBorel.Hom parameter (Monad.laws grade domain))
    (point : parameter.Carrier) :
    Monad.Laws.embed grade (QuasiBorel.Space.pi fun _ : Syntax.Type.Shape.Index shape => domain)
        (Tensor.Laws.product grade shape family point) =
      Tensor.Laws.product .sfin shape
        (fun index => QuasiBorel.Hom.comp (Monad.Laws.embed grade domain) (family index)) point := by
  rw [Tensor.Laws.product_flat, Tensor.Laws.product_flat]
  exact (embed_map grade _ _).trans
    (congrArg (QuasiBorel.SFinite.map (Tensor.Laws.readPositions shape domain)).toFun
      (embed_finProduct grade (Syntax.Type.Shape.size shape) _ point))

@[trust_claim] theorem join_prob_right (grade : Syntax.Type.Grade) :
    Syntax.Type.Grade.join grade .prob = grade := by
  cases grade <;> rfl

@[trust_claim] theorem join_exchange (first second third : Syntax.Type.Grade) :
    Syntax.Type.Grade.join second (Syntax.Type.Grade.join first third) =
      Syntax.Type.Grade.join first (Syntax.Type.Grade.join second third) := by
  cases first <;> cases second <;> cases third <;> rfl

/-- Exchange the two newest binders. -/
@[trust_claim] def swap {context : Syntax.Core.Ctx} {first second : Syntax.Type.Ty} :
    Syntax.Binding.Renaming (second :: first :: context) (first :: second :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail boundVar)

@[trust_claim] theorem swap_agreement {context : Syntax.Core.Ctx} {first second : Syntax.Type.Ty}
    (firstValue : (Types.space first).Carrier) (secondValue : (Types.space second).Carrier)
    (input : (Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (second :: first :: context) ty),
      Types.lookup (swap boundVar) (firstValue, (secondValue, input)) =
        Types.lookup boundVar (secondValue, (firstValue, input)) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => cases boundVar <;> rfl

/-- Independent draws commute: a kernel that binds a fixed second law at every
point of the first is the kernel that binds the first at every point of the
second. -/
@[trust_claim] theorem bind_exchange {left right target : Space SFinite.realSource}
    (first : SFinite.Law left) (second : SFinite.Law right)
    (family : Hom (Space.product left right) (SFinite.object target))
    (inner : Hom left (SFinite.object target)) (outer : Hom right (SFinite.object target))
    (innerEqual : ∀ point, inner point = SFinite.bind second (Space.curry family point))
    (outerEqual : ∀ point,
      outer point =
        SFinite.bind first (Space.curry (Hom.comp family (Space.swap right left)) point)) :
    SFinite.bind first inner = SFinite.bind second outer := by
  have innerContext : inner =
      SFinite.bindContext (Hom.constant left (SFinite.object right) second) family :=
    Hom.ext fun point =>
      (innerEqual point).trans (SFinite.bindContext_apply
        (Hom.constant left (SFinite.object right) second) family point).symm
  have outerContext : outer =
      SFinite.bindContext (Hom.constant right (SFinite.object left) first)
        (Hom.comp family (Space.swap right left)) := Hom.ext fun point =>
    (outerEqual point).trans (SFinite.bindContext_apply
      (Hom.constant right (SFinite.object left) first) (Hom.comp family (Space.swap right left))
      point).symm
  rw [innerContext, outerContext]
  exact SFinite.bind_comm first second family

/-- Two scores in sequence are one score of the product weight. -/
@[trust_claim] theorem score_twice {target : Space SFinite.realSource}
    (first second : (Types.space (.real .nonneg)).Carrier) (law : SFinite.Law target) :
    SFinite.bind (Primitive.scoreValue first)
        (Hom.constant (Types.space .unit) (SFinite.object target)
          (SFinite.bind (Primitive.scoreValue second)
            (Hom.constant (Types.space .unit) (SFinite.object target) law))) =
      SFinite.bind
        (Primitive.scoreValue (Syntax.Core.BinaryOp.eval Carrier.Base.base
          (.mul (d := .nonneg) (e := .nonneg) rfl) first second))
        (Hom.constant (Types.space .unit) (SFinite.object target) law) := by
  rw [Primitive.scoreValue_apply, Primitive.scoreValue_apply, Primitive.scoreValue_apply,
    SFinite.bind_map, SFinite.bind_map, SFinite.bind_map]
  have weight : Real.ENNReal.finite (Syntax.Core.BinaryOp.eval Carrier.Base.base
        (.mul (d := .nonneg) (e := .nonneg) rfl) first second) =
      Real.ENNReal.mul (Real.ENNReal.finite first) (Real.ENNReal.finite second) :=
    (Real.ENNReal.finite_mul_finite first second).symm
  rw [weight, ← SFinite.score_sequence, SFinite.bind_assoc]
  exact congrArg (SFinite.bind _) (Hom.ext fun _ => rfl)

end

/-- Extending a kernel after the Dirac unit applies the kernel. -/
@[trust_claim] theorem extend_unit_apply {domain middle codomain : Space SFinite.realSource}
    (kernel : Hom middle (SFinite.object codomain)) (map : Hom domain middle)
    (point : domain.Carrier) :
    Hom.comp (SFinite.extend kernel) (Hom.comp (SFinite.unit middle) map) point =
      kernel (map point) :=
  SFinite.pure_bind _ _

/-! ### Normalization

`normalize` code means its body's law divided by the body's mass, wherever
that mass is finite and nonzero. Three equations follow: the normalized law of
a ready body, invariance under a nonzero score the rest ignores, and that a
probability law normalizes to itself. -/

end RePPL.Ch.Meaning.Space.Laws
