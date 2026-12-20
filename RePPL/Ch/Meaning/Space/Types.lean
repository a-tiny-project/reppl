module

public import RePPL.Ch.Carrier.Space
public import Probability.QuasiBorel.CartesianClosed
public import Probability.QuasiBorel.Tree
public import Probability.QuasiBorel.Initial
public import Probability.QuasiBorel.Sum
public import Probability.QuasiBorel.Measurable.Embedding
public import RePPL.Ch.Meaning.Space.Monad
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Types

open Probability

abbrev randomSource := QuasiBorel.Source.ofMeasurable Measure.Real.borel

/-- View a concrete first-order measurable space (such as numbers, Booleans,
or vectors) as a quasi-Borel space so it participates uniformly in RePPL's
higher-order probabilistic semantics.

Wraps `evidence.space` via `QuasiBorel.Space.ofMeasurable Measure.Real.borel`. -/
@[reducible] noncomputable def atomic {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty) :
    QuasiBorel.Space randomSource :=
  QuasiBorel.Space.ofMeasurable Measure.Real.borel evidence.space

mutual
/-- The mathematical space of possible values and random draws for a `λCh`
type, giving every scalar, pair, tensor, list, function, and suspended
computation a well-defined semantic domain.

Interprets each `Syntax.Type.Ty` as a `QuasiBorel.Space randomSource`, which
tracks both underlying values and admissible random elements. First-order base
types use their Borel or discrete measurable spaces, function values carry
quasi-Borel morphisms (`Hom`), tensors are indexed over finite shapes, thunks
carry probability or s-finite laws matching their grade, and algebraic data
carry tree spaces. This is the mathematical interpretation rather than a native
memory layout. -/
@[reducible, trust_claim] noncomputable def space : Syntax.Type.Ty → QuasiBorel.Space randomSource
  | .unit => atomic .unit
  | .bool => atomic .bool
  | .atom => atomic .atom
  | .nat => atomic .nat
  | .real d => atomic (.real d)
  | .index shape => atomic (.index shape)
  | .product left right => QuasiBorel.Space.product (space left) (space right)
  | .sum left right => QuasiBorel.Space.sum (space left) (space right)
  | .arrow argument result => QuasiBorel.Space.exponential (space argument) (space result)
  | .tensor shape element => QuasiBorel.Space.exponential (atomic (.index shape)) (space element)
  | .thunk grade result => Monad.laws grade (space result)
  | .data children fields sort =>
      QuasiBorel.Space.tree (signature := Syntax.Type.Children.signature children)
        (fun sort ctor => Fields.fieldSpace fields sort ctor.val) sort
/-- The space of a constructor's field, by sort and constructor position. A
position past the end has the unit space, which no tree reaches. -/
@[reducible] noncomputable def Fields.fieldSpace :
    {children : Syntax.Type.Children} →
      Syntax.Type.Fields children →
      Nat →
      Nat →
      QuasiBorel.Space randomSource
  | _, .nil, _, _ => atomic .unit
  | _, .cons head _, 0, ctor => FieldList.fieldSpace head ctor
  | _, .cons _ tail, sort + 1, ctor => Fields.fieldSpace tail sort ctor
/-- The space of a constructor's field, by position. -/
@[reducible] noncomputable def FieldList.fieldSpace :
    {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → Nat → QuasiBorel.Space randomSource
  | _, .nil, _ => atomic .unit
  | _, .cons field _, 0 => space field
  | _, .cons _ tail, ctor + 1 => FieldList.fieldSpace tail ctor
end

/-- The semantic input space of a `λCh` model, collecting one mathematical value
for every parameter and local variable currently in scope.

Given a context `Ctx` listing the types of free variables from innermost to
outermost, `environment` builds the iterated product of their quasi-Borel spaces
`space ty`, with the empty context interpreted as the one-point terminal space. -/
@[reducible, trust_claim] noncomputable def environment :
    Syntax.Core.Ctx → QuasiBorel.Space randomSource
  | [] => QuasiBorel.Space.terminal randomSource
  | ty :: context => QuasiBorel.Space.product (space ty) (environment context)

/-- Project one variable's value out of a semantic environment, giving the
meaning of a typed variable reference `Var context ty`.

Interpreted as a quasi-Borel morphism (`Hom`) composed of product projections
from `environment context` to `space ty`. -/
noncomputable def lookup :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var context ty →
      QuasiBorel.Hom (environment context) (space ty)
  | _, _, .head => QuasiBorel.Space.first _ _
  | _, _, .tail boundVar => QuasiBorel.Hom.comp (lookup boundVar) (QuasiBorel.Space.second _ _)

end RePPL.Ch.Meaning.Space.Types
