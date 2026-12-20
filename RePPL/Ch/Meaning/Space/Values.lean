module

public import RePPL.Ch.Meaning.Space.Countable
public import RePPL.Ch.Meaning.Space.Memo
public import RePPL.Ch.Meaning.Space.Operations
public import RePPL.Ch.Meaning.Space.Primitive
public import RePPL.Ch.Meaning.Space.Support
public import RePPL.Ch.Meaning.Space.Tensor
import RePPL.Ch.Syntax.Notation
public import Probability.QuasiBorel.SFinite.Probability.Normalize
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Values

open Probability

/-- The mathematical output space of a `λCh` phrase according to its judgment:
a value space for deterministic expressions, a product environment for argument
tuples, and a space of probability distributions or weighted measures for
probabilistic computations.

Maps `.val ty` to `Types.space ty`, `.args types` to `Types.environment types`,
and `.code grade ty` to `Monad.laws grade (Types.space ty)`. -/
@[reducible] noncomputable def judgmentSpace :
    Syntax.Core.Judgment → QuasiBorel.Space Types.randomSource
  | .val ty => Types.space ty
  | .args types => Types.environment types
  | .code grade ty => Monad.laws grade (Types.space ty)

/-- A literal's point of its QBS space: each scalar through the base's literal
field, and a tensor as the morphism its entries give out of the finite indices. -/
noncomputable def literalPoint :
    {place : Syntax.Core.LiteralPlace} →
      {ty : Syntax.Type.Ty} →
      (form : Syntax.Core.LiteralForm place ty) →
      form.Carrier →
      (Types.space ty).Carrier
  | _, _, .bool, value => value
  | _, _, .nat, value => value
  | _, _, .real _, value =>
      ⟨Carrier.Base.base.rat value.val, Carrier.Base.base.rat_mem value.property⟩
  | _, _, .index _, value => value
  | _, _, .atom, value => value
  | _, _, .product left right, value => (literalPoint left value.1, literalPoint right value.2)
  | _, _, .tensor _ element, value =>
      Atoms.ofIndex fun index => literalPoint element (value.apply index)

universe u v w x

/-- A mathematical meaning paired with the semantic condition (`Dom : Prop`)
under which that meaning is well-defined, keeping total denotation separate
from partial preconditions such as promotion or recursion invariants.

`get` reads `read` on a proof of `Dom` without inspecting the proof term, so a
phrase whose condition holds reduces cleanly. -/
@[trust_claim] structure Denotation (α : Type u) where
  Dom : Prop
  read : Dom → α

namespace Denotation

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

@[reducible, macro_inline] def get (value : Denotation α) : value.Dom → α :=
  value.read

/-- A meaning that always exists. -/
@[reducible, trust_claim] def total (value : α) : Denotation α := ⟨True, fun _ => value⟩

/-- A meaning this interpretation does not give. -/
@[reducible, trust_claim] def none : Denotation α := ⟨False, False.elim⟩

/-- A meaning built from one child's meaning. -/
@[reducible, trust_claim] def map (child : Denotation α) (function : α → β) : Denotation β :=
  ⟨child.Dom, fun exists_ => function (child.read exists_)⟩

/-- A meaning built from two children's meanings. -/
@[reducible, trust_claim] def map2 (left : Denotation α) (right : Denotation β)
    (function : α → β → γ) : Denotation γ :=
  ⟨left.Dom ∧ right.Dom, fun exists_ => function (left.read exists_.1) (right.read exists_.2)⟩

/-- A meaning built from three children's meanings. -/
@[reducible, trust_claim] def map3 (first : Denotation α) (second : Denotation β)
    (third : Denotation γ) (function : α → β → γ → δ) : Denotation δ :=
  ⟨first.Dom ∧ second.Dom ∧ third.Dom,
    fun exists_ => function (first.read exists_.1) (second.read exists_.2.1) (third.read exists_.2.2)⟩

end Denotation

/-- Normalization reads only the law it normalizes: equal laws at two points of
two families normalize to the same probability law. -/
@[trust_claim] theorem normalize_congr_at {domain codomain : QuasiBorel.Space Types.randomSource}
    {target : QuasiBorel.Space Types.randomSource}
    (left : QuasiBorel.Hom domain (QuasiBorel.SFinite.object target))
    (leftReady : ∀ point, Measure.Measure.IsNormalizable (left point).val)
    (right : QuasiBorel.Hom codomain (QuasiBorel.SFinite.object target))
    (rightReady : ∀ point, Measure.Measure.IsNormalizable (right point).val)
    {leftPoint : domain.Carrier} {rightPoint : codomain.Carrier}
    (equal : left leftPoint = right rightPoint) :
    QuasiBorel.SFinite.normalize left leftReady leftPoint =
      QuasiBorel.SFinite.normalize right rightReady rightPoint := by
  have measures : (left leftPoint).val = (right rightPoint).val := by rw [equal]
  apply QuasiBorel.Probability.Law.ext
  apply Subtype.ext
  rw [QuasiBorel.SFinite.normalize_val, QuasiBorel.SFinite.normalize_val]
  exact Measure.Measure.normalize_congr measures (leftReady leftPoint) (rightReady rightPoint)

/-- A value or argument-tuple judgment: anything but code. -/
@[trust_claim] class NotCode (judgment : Syntax.Core.Judgment) : Prop where
  notCode : ∀ grade ty, judgment ≠ .code grade ty

@[trust_claim] instance NotCode.val (ty : Syntax.Type.Ty) : NotCode (.val ty) :=
  ⟨fun _ _ equal => nomatch equal⟩

@[trust_claim] instance NotCode.args (types : List Syntax.Type.Ty) : NotCode (.args types) :=
  ⟨fun _ _ equal => nomatch equal⟩

end RePPL.Ch.Meaning.Space.Values

namespace RePPL.Ch.Meaning.Space.Values
open Probability

end RePPL.Ch.Meaning.Space.Values
