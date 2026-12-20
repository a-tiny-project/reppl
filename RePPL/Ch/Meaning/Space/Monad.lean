module

public import Probability.QuasiBorel.Probability.Closed
public import Probability.QuasiBorel.SFinite.Closed
public import Probability.QuasiBorel.SFinite.Monad
public import Probability.QuasiBorel.SFinite.Probability.Inclusion
public import RePPL.Ch.Syntax.Type.Grade
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Monad

open Probability Probability.QuasiBorel

/-- The mathematical space of distributions or weighted measures denoted by a
probabilistic computation: normalized probability laws (total mass `1`) for
grade `prob`, and unnormalized s-finite measures (any total mass, including
zero or infinity) for grade `sfin`.

Given a `Grade` and a quasi-Borel space `space`, returns
`Probability.object space` for `.prob` and `SFinite.object space` for `.sfin`.
Used as the semantic carrier for both `Code` computations and `Ty.thunk` values. -/
@[reducible, trust_claim] noncomputable def laws :
    Syntax.Type.Grade → Space SFinite.realSource → Space SFinite.realSource
  | .prob, space => Probability.object space
  | .sfin, space => SFinite.object space

namespace Laws

variable {parameter domain codomain : Space SFinite.realSource}

/-- View any probability distribution or weighted measure in the common space
of s-finite laws, preserving every event weight without renormalizing.

Returns the inclusion `SFinite.ofProbabilityHom space` at grade `.prob` and the
identity morphism at grade `.sfin`, packaged as a quasi-Borel `Hom`. -/
@[trust_claim] noncomputable def embed :
    (grade : Syntax.Type.Grade) →
      (space : Space SFinite.realSource) →
      Hom (laws grade space) (SFinite.object space)
  | .prob, space => SFinite.ofProbabilityHom space
  | .sfin, space => Hom.identity (SFinite.object space)

@[trust_claim] theorem embed_injective (grade : Syntax.Type.Grade)
    (space : Space SFinite.realSource) : Function.Injective (embed grade space) := by
  cases grade
  · exact SFinite.ofProbability_injective
  · exact fun _ _ equal => equal

/-- The Dirac law of a point at either grade. -/
@[trust_claim] noncomputable def unit :
    (grade : Syntax.Type.Grade) → (space : Space SFinite.realSource) → Hom space (laws grade space)
  | .prob, space => Probability.unit space
  | .sfin, space => SFinite.unit space

/-- Bind a law against a kernel at either grade. -/
@[trust_claim] noncomputable def bind :
    (grade : Syntax.Type.Grade) →
      (laws grade domain).Carrier →
      Hom domain (laws grade codomain) →
      (laws grade codomain).Carrier
  | .prob, law, kernel => Probability.bind law kernel
  | .sfin, law, kernel => SFinite.bind law kernel

/-- Contextual bind at either grade: a law in context, then a kernel that
also reads the context. -/
@[trust_claim] noncomputable def bindContext :
    (grade : Syntax.Type.Grade) →
      Hom parameter (laws grade domain) →
      Hom (Space.product parameter domain) (laws grade codomain) →
      Hom parameter (laws grade codomain)
  | .prob, laws, kernel => Probability.bindContext laws kernel
  | .sfin, laws, kernel => SFinite.bindContext laws kernel

/-- A law of the left grade read at the join with the right grade: the
identity, or the inclusion of probability laws into s-finite laws. -/
@[trust_claim] noncomputable def widenLeft :
    (left right : Syntax.Type.Grade) →
      (space : Space SFinite.realSource) →
      Hom (laws left space) (laws (Syntax.Type.Grade.join left right) space)
  | .prob, .prob, space => Hom.identity (laws .prob space)
  | .prob, .sfin, space => SFinite.ofProbabilityHom space
  | .sfin, _, space => Hom.identity (laws .sfin space)

/-- A law of the right grade read at the join with the left grade. -/
@[trust_claim] noncomputable def widenRight :
    (left right : Syntax.Type.Grade) →
      (space : Space SFinite.realSource) →
      Hom (laws right space) (laws (Syntax.Type.Grade.join left right) space)
  | .prob, right, space => Hom.identity (laws right space)
  | .sfin, .prob, space => SFinite.ofProbabilityHom space
  | .sfin, .sfin, space => Hom.identity (laws .sfin space)

/-- Sequencing in context at the join of two grades. The body reads the
source's result at the head of its environment, so it is precomposed with
the swap of the product, as abstraction is. -/
@[trust_claim] noncomputable def sequence (left right : Syntax.Type.Grade)
    (source : Hom parameter (laws left domain))
    (body : Hom (Space.product domain parameter) (laws right codomain)) :
    Hom parameter (laws (Syntax.Type.Grade.join left right) codomain) :=
  bindContext (Syntax.Type.Grade.join left right) (Hom.comp (widenLeft left right domain) source)
    (Hom.comp (widenRight left right codomain) (Hom.comp body (Space.swap parameter domain)))

@[trust_claim] theorem bindContext_apply (grade : Syntax.Type.Grade)
    (laws : Hom parameter (laws grade domain))
    (kernel : Hom (Space.product parameter domain) (Monad.laws grade codomain))
    (point : parameter.Carrier) :
    bindContext grade laws kernel point = bind grade (laws point) (Space.curry kernel point) := by
  cases grade
  · exact Probability.bindContext_apply laws kernel point
  · exact SFinite.bindContext_apply laws kernel point

/-- Sequencing at a point binds the widened source law against the widened body. -/
@[trust_claim] theorem sequence_apply (left right : Syntax.Type.Grade)
    (source : Hom parameter (laws left domain))
    (body : Hom (Space.product domain parameter) (laws right codomain))
    (point : parameter.Carrier) :
    sequence left right source body point =
      bind (Syntax.Type.Grade.join left right) (widenLeft left right domain (source point))
        (Hom.comp (widenRight left right codomain)
          (Hom.comp body
            (Space.pair (Hom.identity domain) (Hom.constant domain parameter point)))) := by
  rw [sequence, bindContext_apply]
  rfl

/-- The left unit law at a point, at either grade. -/
@[trust_claim] theorem pure_bind (grade : Syntax.Type.Grade) (point : domain.Carrier)
    (kernel : Hom domain (laws grade codomain)) :
    bind grade (unit grade domain point) kernel = kernel point := by
  cases grade
  · exact Probability.pure_bind point kernel
  · exact SFinite.pure_bind point kernel

/-- The right unit law at a point, at either grade. -/
@[trust_claim] theorem bind_unit (grade : Syntax.Type.Grade) (law : (laws grade domain).Carrier) :
    bind grade law (unit grade domain) = law := by
  cases grade
  · exact Probability.bind_unit law
  · exact SFinite.bind_unit law

end Laws

end RePPL.Ch.Meaning.Space.Monad
