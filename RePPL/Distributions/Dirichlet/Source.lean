module

public import RePPL.Distributions.Dirichlet.Code

@[expose] public section

namespace RePPL.Distributions.Dirichlet.Source

open RePPL.Ch RePPL.Ch.Syntax.Core

@[spelling] def source (dimension : Nat) :
    Code [Code.Weights dimension] .prob (Code.Weights dimension) :=
  ch% concentration ⊢ Dirichlet.Code.code dimension concentration

end RePPL.Distributions.Dirichlet.Source
