import RePPL.Ch.HigherOrder.Atoms
import Problib.QuasiBorel.Measurable.Countable
import Problib.QuasiBorel.SFinite.Probability.Sequence
import Trust.Claim

set_option autoImplicit false

/-!
# Mapping code over a tensor

`vmap` runs its body once per index of a shape, at that index's entry of the
tensor, and independently of every other index. Its law at an environment is
the product of the body's laws at the entries, and the results come back as a
tensor.

The product folds the shape as the kernel semantics folds it. A shape with no
extents has one index, so its product is the body's law at that index. A shape
with a head extent takes the finite product over the head of the products over
the rest, which is Problib's finite product of laws at the code's grade, and
reads the nested table as a table over the shape's indices. A tuple of entries
over a shape's indices is a tensor because a random index takes countably many
values and the entries' space selects by them.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

namespace Laws

variable {parameter domain codomain : Space SFinite.realSource}

/-- Push a law forward along a morphism at either grade. -/
@[trust_claim] noncomputable def map : (grade : Grade) → Hom domain codomain →
    Hom (laws grade domain) (laws grade codomain)
  | .prob, function => Probability.map function
  | .sfin, function => SFinite.map function

/-- Sample finitely many laws of one parameter independently at either grade,
and collect their results into a tuple. -/
@[trust_claim] noncomputable def finProduct : (grade : Grade) → (count : Nat) →
    (Fin count → Hom parameter (laws grade domain)) →
      Hom parameter (laws grade (Space.pi fun _ : Fin count => domain))
  | .prob, count, family => Probability.sequence count family
  | .sfin, count, family => SFinite.sequence count family

/-- Read a table over a head extent of tables over the rest of a shape as a
table over the shape's indices. -/
@[trust_claim] def reindex (extent : Nat) (rest : Shape) (domain : Space SFinite.realSource) :
    Hom (Space.pi fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => domain)
      (Space.pi fun _ : Shape.Index (extent :: rest) => domain) :=
  Space.tuple fun index : Fin extent × Shape.Index rest =>
    Hom.comp (Space.project _ index.2) (Space.project _ index.1)

/-- The product of one law per index of a shape, folded as the kernel product
folds it. -/
@[trust_claim] noncomputable def product (grade : Grade) : (shape : Shape) →
    (Shape.Index shape → Hom parameter (laws grade domain)) →
      Hom parameter (laws grade (Space.pi fun _ : Shape.Index shape => domain))
  | [], family =>
      Hom.comp (map grade (Space.tuple fun _ : Unit => Hom.identity domain)) (family ())
  | extent :: rest, family =>
      Hom.comp (map grade (reindex extent rest domain))
        (finProduct grade extent fun coordinate =>
          product grade rest fun index => family (coordinate, index))

/-- Two finite products agree at two parameters when their factors agree there. -/
@[trust_claim] theorem finProduct_congr_at {other : Space SFinite.realSource} (grade : Grade)
    (count : Nat) (left : Fin count → Hom parameter (laws grade domain))
    (right : Fin count → Hom other (laws grade domain))
    {leftPoint : parameter.Carrier} {rightPoint : other.Carrier}
    (equal : ∀ index, left index leftPoint = right index rightPoint) :
    finProduct grade count left leftPoint = finProduct grade count right rightPoint := by
  cases grade
  · exact Probability.sequence_congr_at count left right equal
  · exact SFinite.sequence_congr_at count left right equal

/-- Two shape products agree at two parameters when their factors agree there. -/
@[trust_claim] theorem product_congr_at {other : Space SFinite.realSource} (grade : Grade) :
    (shape : Shape) → (left : Shape.Index shape → Hom parameter (laws grade domain)) →
      (right : Shape.Index shape → Hom other (laws grade domain)) →
      {leftPoint : parameter.Carrier} → {rightPoint : other.Carrier} →
      (∀ index, left index leftPoint = right index rightPoint) →
      product grade shape left leftPoint = product grade shape right rightPoint
  | [], _, _, _, _, equal => congrArg (map grade _).toFun (equal ())
  | extent :: rest, left, right, _, _, equal =>
      congrArg (map grade (reindex extent rest domain)).toFun
        (finProduct_congr_at grade extent _ _ fun coordinate =>
          product_congr_at grade rest (fun index => left (coordinate, index))
            (fun index => right (coordinate, index)) fun index => equal (coordinate, index))

end Laws

/-- A tuple of entries over a shape's indices, read as a tensor. -/
@[trust_claim] noncomputable def ofEntries (shape : Shape) (result : Ty) :
    Hom (Space.pi fun _ : Shape.Index shape => space result) (space (.tensor shape result)) :=
  Space.piToExponential Measure.Real.borel (Measure.Space.discrete (Shape.Index shape))
    (space result)
    (Space.selects_of_nonempty ⟨indexCode shape, indexCode_injective shape⟩
      (fun _ => Measure.Space.discrete_measurable _) ⟨Real.Construction.Dedekind.zero⟩
      (space result))

/-- The body of a `vmap` read at one index's entry of the tensor. -/
@[trust_claim] noncomputable def vmapFactor {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Hom (environment context) (space (.tensor shape argument)))
    (body : Hom (environment (argument :: context)) (laws grade (space result)))
    (index : Shape.Index shape) : Hom (environment context) (laws grade (space result)) :=
  Hom.comp body
    (Space.pair
      (Hom.comp (Space.evaluate _ _)
        (Space.pair values (Hom.constant _ (space (.index shape)) index)))
      (Hom.identity _))

/-- The law a `vmap` draws: at each environment, the product over the shape's
indices of the body's laws at the tensor's entries, read as a tensor. -/
@[trust_claim] noncomputable def vmapValue {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Hom (environment context) (space (.tensor shape argument)))
    (body : Hom (environment (argument :: context)) (laws grade (space result))) :
    Hom (environment context) (laws grade (space (.tensor shape result))) :=
  Hom.comp (Laws.map grade (ofEntries shape result))
    (Laws.product grade shape (vmapFactor values body))

/-- At one environment, a `vmap` reads the body at each entry of the tensor
there. -/
@[trust_claim] theorem vmapValue_apply {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Hom (environment context) (space (.tensor shape argument)))
    (body : Hom (environment (argument :: context)) (laws grade (space result)))
    (input : (environment context).Carrier) :
    vmapValue values body input =
      Laws.map grade (ofEntries shape result)
        (Laws.product grade shape (vmapFactor values body) input) :=
  rfl

/-- Two `vmap`s agree at two environments when their tensors agree there and
their bodies agree at every entry paired with those environments. -/
@[trust_claim] theorem vmapValue_congr_at {context other : Ctx} {shape : Shape}
    {argument result : Ty} {grade : Grade}
    (leftValues : Hom (environment context) (space (.tensor shape argument)))
    (rightValues : Hom (environment other) (space (.tensor shape argument)))
    (left : Hom (environment (argument :: context)) (laws grade (space result)))
    (right : Hom (environment (argument :: other)) (laws grade (space result)))
    {leftInput : (environment context).Carrier} {rightInput : (environment other).Carrier}
    (valuesEqual : leftValues leftInput = rightValues rightInput)
    (equal : ∀ point : (space argument).Carrier,
      left (point, leftInput) = right (point, rightInput)) :
    vmapValue leftValues left leftInput = vmapValue rightValues right rightInput :=
  congrArg (Laws.map grade (ofEntries shape result)).toFun
    (Laws.product_congr_at grade shape _ _ fun index => by
      show left (leftValues leftInput index, leftInput) =
        right (rightValues rightInput index, rightInput)
      rw [valuesEqual]
      exact equal _)

end RePPL.Ch.HigherOrder
