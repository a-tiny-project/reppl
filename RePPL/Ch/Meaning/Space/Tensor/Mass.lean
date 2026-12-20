module

public import RePPL.Ch.Meaning.Space.Tensor
public import Probability.QuasiBorel.SFinite.Product.Marginal
public import Probability.QuasiBorel.SFinite.Mass.Monad
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The mass of a product over a shape

The mass of independent s-finite laws sampled over a shape is the product of
their masses, in enumeration order (`Laws.mass_product`): one factor at shape
`[]`, none at a zero extent. The product is a finite sequence over the shape's
positions (`Laws.product_flat`), and the mass of a finite sequence is the product
of its factors' masses (`Laws.mass_sequence`).
A `vmap`'s law is such a product, so its mass is the product of the body's
masses at the entries.
-/

namespace RePPL.Ch.Meaning.Space.Tensor.Laws

open Probability Probability.QuasiBorel
open Syntax.Type.Shape (size unposition enumerate_positions)

/-- Independent laws sampled finitely many times have the product of their
masses, in index order. -/
@[trust_claim] theorem mass_sequence {domain space : Space SFinite.realSource} :
    (count : Nat) → (family : Fin count → Hom domain (SFinite.object space)) →
      (point : domain.Carrier) →
      SFinite.mass (Space.pi fun _ : Fin count => space) (SFinite.sequence count family point) =
        (List.finRange count).foldr
          (fun index total => Real.ENNReal.mul (SFinite.mass space (family index point)) total)
          Real.ENNReal.one
  | 0, _, _ => by
      rw [SFinite.sequence_zero, List.finRange_zero]
      exact SFinite.mass_pure _
  | count + 1, family, point => by
      rw [SFinite.sequence_succ, SFinite.mass_map, SFinite.mass_product,
        mass_sequence count (fun index => family index.succ) point, List.finRange_succ,
        List.foldr_cons, List.foldr_map]

/-- Independent laws over a shape's indices have the product of their masses,
in enumeration order. -/
@[trust_claim] theorem mass_product {parameter domain : Space SFinite.realSource}
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Hom parameter (SFinite.object domain))
    (point : parameter.Carrier) :
    SFinite.mass (Space.pi fun _ : Syntax.Type.Shape.Index shape => domain)
        (product .sfin shape family point) =
      Syntax.Type.Shape.fold Real.ENNReal.mul Real.ENNReal.one
        fun index => SFinite.mass domain (family index point) := by
  rw [product_flat]
  show SFinite.mass _ (SFinite.map (readPositions shape domain)
      (SFinite.sequence (size shape) (fun place => family (unposition shape place)) point)) = _
  rw [SFinite.mass_map, mass_sequence]
  unfold Syntax.Type.Shape.fold
  rw [enumerate_positions,
    show List.ofFn (unposition shape) = (List.finRange (size shape)).map (unposition shape)
      from List.map_ofFn.symm,
    List.foldr_map]

end RePPL.Ch.Meaning.Space.Tensor.Laws
