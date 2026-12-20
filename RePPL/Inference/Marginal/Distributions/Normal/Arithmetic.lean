module
import RePPL.Ch.Syntax.Binding.Renaming

public import RePPL.Ch.Meaning.Space.Operations

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal.Arithmetic

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

abbrev Point := (space (.real .all)).Carrier
abbrev Scale := (space (.real .positive)).Carrier
abbrev Statistic := (space (.product (.real .all) (.real .positive))).Carrier

noncomputable def times (left right : Point) : Point :=
  BinaryOp.eval Carrier.Base.base (.mul rfl) left right
noncomputable def square (scale : Scale) : Scale :=
  BinaryOp.eval Carrier.Base.base (.mul rfl) scale scale

noncomputable def spreadVar (emission : Point) (variance : Scale) (statistic : Statistic) : Scale :=
  BinaryOp.eval Carrier.Base.base (.add rfl) variance
    (BinaryOp.eval Carrier.Base.base (.mul rfl)
      (UnaryOp.eval Carrier.Base.base .clamp (times emission emission))
      (UnaryOp.eval Carrier.Base.base (.widen (e := .nonneg) rfl) statistic.2))

noncomputable def evidenceVar (emission : Point) (variance : Scale) (observation : Point)
    (statistic : Statistic) : Real.ENNReal :=
  Real.ENNReal.finite (Analysis.Gaussian.density (times emission statistic.1).val
    (spreadVar emission variance statistic).val observation.val)

noncomputable def updateVar (emission : Point) (variance : Scale) (observation : Point)
    (statistic : Statistic) : Statistic :=
  (BinaryOp.eval Carrier.Base.base (.div rfl)
      (BinaryOp.eval Carrier.Base.base (.add rfl)
        (times (UnaryOp.eval Carrier.Base.base (.widen (e := .all) rfl) variance)
          statistic.1)
        (times (times (UnaryOp.eval Carrier.Base.base (.widen (e := .all) rfl) statistic.2)
          emission) observation))
      (spreadVar emission variance statistic),
    BinaryOp.eval Carrier.Base.base (.div rfl)
      (BinaryOp.eval Carrier.Base.base (.mul rfl) statistic.2 variance)
      (spreadVar emission variance statistic))

end RePPL.Inference.Marginal.Distributions.Normal.Arithmetic
