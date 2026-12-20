module

public import Probability.QuasiBorel.Domain.Relation.Admissible
public import Probability.QuasiBorel.Domain.FixedPoint

/-!
# Least fixed points of related functionals

A recursive definition denotes the least fixed point of a continuous
functional, the supremum of its iterates from bottom. When two functionals
send related points to related points and the two bottoms are related, every
pair of iterates is related, and admissibility carries the relation to the
suprema. So the fixed-point operators of two pointed predomains are related at
`(R ⇒ R) ⇒ R`.

The bottom premise is essential: an admissible relation need not relate the
bottoms, and then the iterates need not be related.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Relation

public section

open Probability.Domain
open Probability.QuasiBorel.Domain.Predomain (fix fix_apply)

universe u v w

variable {Ω : Type u} {source : Source Ω}

/-- Least fixed points of related continuous functionals are related. -/
theorem fix_related (D : Predomain.{u, v} source) (E : Predomain.{u, w} source)
    (p : Pointed D.order) (q : Pointed E.order) (R : Relation D E)
    (bottom : R.holds (p.bottom, q.bottom)) :
    (exponential (exponential R R) R).holds (fix D p, fix E q) := by
  intro first second related
  have left : (fix D p).val.toFun first = p.fix first.val.toFun first.property :=
    fix_apply D p first
  have right : (fix E q).val.toFun second = q.fix second.val.toFun second.property :=
    fix_apply E q second
  show R.holds ((fix D p).val.toFun first, (fix E q).val.toFun second)
  rw [left, right]
  exact R.closed (fun index => (p.iterate first.val.toFun index, q.iterate second.val.toFun index))
    (fun low high order => ⟨p.iterate_chain first.property.monotone low high order,
      q.iterate_chain second.property.monotone low high order⟩)
    (fun index => by
      induction index with
      | zero => exact bottom
      | succ index previous => exact related _ _ previous)

end

end Probability.QuasiBorel.Domain.Relation
