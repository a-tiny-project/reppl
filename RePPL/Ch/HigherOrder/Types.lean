import RePPL.Ch.Semantics.Carrier
import Problib.QuasiBorel.CartesianClosed
import Problib.QuasiBorel.List
import Problib.QuasiBorel.Initial
import Problib.QuasiBorel.Sum
import Problib.QuasiBorel.Measurable.Embedding
import RePPL.Ch.HigherOrder.Monad
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

abbrev randomSource := QuasiBorel.Source.ofMeasurable Measure.Real.borel

/-- Embed a concrete first-order measurable carrier into quasi-Borel spaces. -/
@[reducible] noncomputable def atomic {ty : Ty} (evidence : Semantics.FirstOrder ty) :
    QuasiBorel.Space randomSource :=
  QuasiBorel.Space.ofMeasurable Measure.Real.borel evidence.space

/-- Function values carry QBS morphisms. Tensors use their finite index domain.
A thunk of a grade carries the laws of that grade, as its code does. -/
@[reducible, trust_claim] noncomputable def space : Ty → QuasiBorel.Space randomSource
  | .unit => atomic .unit
  | .bool => atomic .bool
  | .atom => atomic .atom
  | .nat => atomic .nat
  | .real => atomic .real
  | .nnreal => atomic .nnreal
  | .positive => atomic .positive
  | .unitInterval => atomic .unitInterval
  | .index shape => atomic (.index shape)
  | .product left right => QuasiBorel.Space.product (space left) (space right)
  | .sum left right => QuasiBorel.Space.sum (space left) (space right)
  | .arrow argument result => QuasiBorel.Space.exponential (space argument) (space result)
  | .tensor shape element => QuasiBorel.Space.exponential (atomic (.index shape)) (space element)
  | .list element => QuasiBorel.Space.list (space element)
  | .thunk grade result => laws grade (space result)

/-- A semantic environment contains only inhabitants of the interpreted types. -/
@[reducible, trust_claim] noncomputable def environment : Ctx → QuasiBorel.Space randomSource
  | [] => QuasiBorel.Space.terminal randomSource
  | ty :: context => QuasiBorel.Space.product (space ty) (environment context)

/-- Typed de Bruijn lookup is a composite of QBS product projections. -/
noncomputable def lookup : {context : Ctx} → {ty : Ty} →
    Var context ty → QuasiBorel.Hom (environment context) (space ty)
  | _, _, .head => QuasiBorel.Space.first _ _
  | _, _, .tail boundVar => QuasiBorel.Hom.comp (lookup boundVar) (QuasiBorel.Space.second _ _)

end RePPL.Ch.HigherOrder
