module

public import RePPL.Ch.Meaning.Space.Tensor
public import Probability.QuasiBorel.SFinite.Probability.Sequence.Marginal

@[expose] public section

set_option autoImplicit false

open Probability Probability.QuasiBorel

namespace RePPL.Ch.Meaning.Space.Tensor.Laws

open Syntax.Type.Shape (size position unposition unposition_position)

variable {parameter domain : Space SFinite.realSource}

theorem product_project (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Hom parameter (Probability.object domain))
    (point : parameter.Carrier) (index : Syntax.Type.Shape.Index shape) :
    Probability.map (Space.project (fun _ : Syntax.Type.Shape.Index shape => domain) index)
      (product .prob shape family point) = family index point := by
  rw [product_flat]
  change Probability.map _ (Probability.map (readPositions shape domain)
    (Probability.sequence (size shape) (fun place => family (unposition shape place)) point)) = _
  rw [← Hom.comp_apply, ← Probability.map_comp]
  change Probability.map (Space.project (fun _ : Fin (size shape) => domain) (position shape index))
    _ = _
  rw [Probability.sequence_project, unposition_position]

end RePPL.Ch.Meaning.Space.Tensor.Laws
