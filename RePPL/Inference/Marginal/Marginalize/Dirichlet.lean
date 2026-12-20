module

public import RePPL.Inference.Marginal.Distributions.DirichletCategorical.Frame
public import RePPL.Inference.Marginal.Distributions.DirichletCategorical.Pick
import RePPL.Inference.Marginal.Marginalize.Facts
public meta import RePPL.Inference.Marginal.Marginalize.Facts

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.Dirichlet

open RePPL.Inference.Marginal.Distributions.DirichletCategorical
open RePPL.Inference.Marginal.Distributions.DirichletCategorical.Frame
open RePPL.Inference.Marginal.Distributions.DirichletCategorical.Pick

attribute [frame_fact] weightsDraw_draws categoryLikelihood_scores weightsCell_absorbs
attribute [frame_fact] pickDraw_chains pickEmission_flips pickDraw_entry pickTable_flips

end RePPL.Inference.Marginal.Marginalize.Dirichlet
