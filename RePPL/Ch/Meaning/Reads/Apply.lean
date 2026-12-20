module

public import RePPL.Ch.Meaning.Reads.List
public import RePPL.Ch.Meaning.Reads.Values
public import RePPL.Ch.Meaning.Safe.Region
meta import Trust.Claim

/-!
# Readings at a point

A rule gives a construct's reading as a morphism built from its parts'. These
equations say what such a morphism is at a point, so a goal about a reading
at a point rewrites to one about its parts' values there.

A pairing and a constant apply as themselves. A conditional's reading is the
branch its condition selects (`Region.holds_apply`).

A point of a region is read through `Space.ambient`, the environment it
holds. Neither its components nor the region's inclusion will do in a `simp`
lemma: a region's space is a subtype only after unfolding, so an equation
that shows a point's components does not typecheck where `simp` works, and
the inclusion names the context's environment space, which is reducible, so
a pattern through it at a general context matches no particular one.
`Space.subtypeVal_ambient` turns an inclusion into `Space.ambient`, and each
map into a region says what its point holds (`Region.ambient_extendMap`,
`Region.ambient_truePoint`, `Region.ambient_everywhere`).

An operator's value is its evaluation on the carriers. The operators on
naturals are stated at a pair, not at two operands, for the same reason: a
pair of operands shows the operands' spaces, which are reducible, and `simp`
does not find a lemma indexed through them. A list cell and a list fold read
as the list operations on the decoded values.

A value read everywhere is its raw evaluation at every environment
(`Reads.eval_everywhere`), and at a carried raw environment it is the carried
raw evaluation (`Reads.ofAtomic_eval`).

Lemmas that show a pair are stated at a pair variable
(`Region.ambient_extendMap`, `Safe.List.consValue_pair`), for the reason the
operators are. A natural is carried to itself at any evidence
(`Space.Comparison.ofAtomic_nat`): evidence taken from a context's evidence
does not reduce to the natural's own. A pair, an injection and a tensor are
carried through their parts (`Space.Comparison.ofAtomic_product`,
`ofAtomic_inl`, `ofAtomic_tensor`), so a value image is read from its parts'
readings with no purity of the image.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Probability.QuasiBorel

/-- A swap reads its pair's components in the other order. -/
@[simp] theorem Space.swap_apply {Ω : Type u} {source : Source Ω} (left right : Space source)
    (value : (Space.product left right).Carrier) :
    Space.swap left right value = (value.2, value.1) :=
  rfl

@[simp] theorem Space.pair_apply {Ω : Type u} {source : Source Ω} {domain left right : Space source}
    (leftMap : Hom domain left) (rightMap : Hom domain right) (value : domain.Carrier) :
    Space.pair leftMap rightMap value = (leftMap value, rightMap value) :=
  rfl

@[simp] theorem Hom.constant_apply {Ω : Type u} {source : Source Ω} (domain codomain : Space source)
    (point : codomain.Carrier) (value : domain.Carrier) :
    Hom.constant domain codomain point value = point :=
  rfl

/-- The point of a space that a point of its subspace is. It is the subspace's
inclusion as a function that `simp` does not unfold: a pattern through it
names no space, so it matches at every space. -/
def Space.ambient {Ω : Type u} {source : Source Ω} {space : Space source}
    {predicate : space.Carrier → Prop} (point : (space.subtype predicate).Carrier) :
    space.Carrier :=
  point.val

/-- A subspace's inclusion reads a point's ambient point. -/
theorem Space.subtypeVal_ambient {Ω : Type u} {source : Source Ω} (space : Space source)
    (predicate : space.Carrier → Prop) (point : (space.subtype predicate).Carrier) :
    space.subtypeVal predicate point = Space.ambient point :=
  rfl

end Probability.QuasiBorel

namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel
open Safe (Region)

namespace Safe.Region

variable {context : Syntax.Core.Ctx}

/-- Whether a condition holds at a point is decided by its Boolean there. -/
instance holdsDecidable {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool)) (point : region.space.Carrier) :
    Decidable (region.holds tag point) :=
  inferInstanceAs (Decidable (@Eq Bool (tag point) true))

/-- A condition holds at a point when its Boolean there is true. -/
@[trust_claim] theorem holds_iff {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool)) (point : region.space.Carrier) :
    region.holds tag point ↔ @Eq Bool (tag point) true :=
  ⟨fun holds => holds, fun holds => holds⟩

/-- A point where a condition holds, as a point of the part of the region
that selects the first branch. -/
@[trust_claim] noncomputable def truePoint {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool)) (point : region.space.Carrier)
    (holds : region.holds tag point) : (region.restrict (region.holds tag)).space.Carrier :=
  ⟨point.val, point.property, holds⟩

/-- A point where a condition fails, as a point of the part of the region
that selects the second branch. -/
@[trust_claim] noncomputable def falsePoint {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool)) (point : region.space.Carrier)
    (fails : ¬region.holds tag point) :
    (region.restrict (Measure.Set.complement (region.holds tag))).space.Carrier :=
  ⟨point.val, point.property, fun inside => fails inside⟩

/-- A point where a condition holds keeps its environment. -/
@[simp, trust_claim] theorem ambient_truePoint {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool)) (point : region.space.Carrier)
    (holds : region.holds tag point) :
    Space.ambient (truePoint tag point holds) = Space.ambient point :=
  rfl

/-- A point where a condition fails keeps its environment. -/
@[simp, trust_claim] theorem ambient_falsePoint {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool)) (point : region.space.Carrier)
    (fails : ¬region.holds tag point) :
    Space.ambient (falsePoint tag point fails) = Space.ambient point :=
  rfl

/-- A conditional on a region is, at each point, the branch its condition
selects there. The condition is stated as `region.holds tag point`, which
`simp` does not unfold, so the branches' points keep their proofs while the
branches simplify; `holds_iff` then reads the condition as a Boolean. -/
@[trust_claim] theorem holds_apply {codomain : Space Space.Types.randomSource}
    {region : Region context} (tag : Hom region.space (Space.Types.space .bool))
    (thenBody : Hom (region.restrict (region.holds tag)).space codomain)
    (elseBody : Hom (region.restrict (Measure.Set.complement (region.holds tag))).space codomain)
    (point : region.space.Carrier) :
    Hom.cases (region.holds_measurable tag) (Hom.comp thenBody (region.restrictMap _))
        (Hom.comp elseBody (region.restrictMap _)) point =
      if holds : region.holds tag point then thenBody (truePoint tag point holds)
      else elseBody (falsePoint tag point holds) := by
  by_cases holds : region.holds tag point
  · rw [dite_eq_left holds]
    exact Region.holds_true tag thenBody elseBody point holds
  · rw [dite_eq_right holds]
    exact Region.holds_false tag thenBody elseBody point (Bool.eq_false_iff.mpr holds)

/-- A binder's value beside a region's point carries that value beside the
point's environment. -/
@[simp, trust_claim] theorem ambient_extendMap (region : Region context)
    (argument : Syntax.Type.Ty)
    (pair : (Space.product (Space.Types.space argument) region.space).Carrier) :
    Space.ambient (region.extendMap argument pair) = (pair.1, Space.ambient pair.2) :=
  rfl

/-- A point of a part keeps its environment in the restricted region. -/
@[simp, trust_claim] theorem ambient_restrictMap (region : Region context)
    (part : Measure.Set region.space.Carrier) (point : (region.space.subtype part).Carrier) :
    Space.ambient (region.restrictMap part point) = Space.ambient (Space.ambient point) :=
  rfl

/-- An environment, as a point of the universal region, is itself. -/
@[simp, trust_claim] theorem ambient_everywhere
    (point : (Space.Types.environment context).Carrier) :
    Space.ambient (Region.everywhere context point) = point :=
  rfl

end Safe.Region

namespace Space.Types

/-- The newest variable reads the head of an environment. -/
@[simp, trust_claim] theorem lookup_head {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (point : (environment (ty :: context)).Carrier) :
    lookup (Syntax.Core.Var.head : Syntax.Core.Var (ty :: context) ty) point = point.1 :=
  rfl

/-- An older variable reads the tail of an environment. -/
@[simp, trust_claim] theorem lookup_tail {context : Syntax.Core.Ctx} {bound ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var context ty)
    (point : (environment (bound :: context)).Carrier) :
    lookup (Syntax.Core.Var.tail boundVar : Syntax.Core.Var (bound :: context) ty) point =
      lookup boundVar point.2 :=
  rfl

end Space.Types

namespace Space.Operations

/-- A binary operator's value, on the carriers, is its evaluation at the two
operands there. -/
@[trust_claim] theorem toAtomic_binaryValue {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result) (leftEvidence : Syntax.FirstOrder left)
    (rightEvidence : Syntax.FirstOrder right) (resultEvidence : Syntax.FirstOrder result)
    (first : (Space.Types.space left).Carrier) (second : (Space.Types.space right).Carrier) :
    Space.Comparison.toAtomic resultEvidence (binaryValue op (first, second)) =
      Syntax.Core.BinaryOp.eval Carrier.Base.base op
        (Space.Comparison.toAtomic leftEvidence first)
        (Space.Comparison.toAtomic rightEvidence second) := by
  cases op <;> rfl

/-- A unary operator's value, on the carriers, is its evaluation at the
operand there. -/
@[trust_claim] theorem toAtomic_unaryValue {operand result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp operand result) (operandEvidence : Syntax.FirstOrder operand)
    (resultEvidence : Syntax.FirstOrder result) (value : (Space.Types.space operand).Carrier) :
    Space.Comparison.toAtomic resultEvidence (unaryValue op value) =
      Syntax.Core.UnaryOp.eval Carrier.Base.base op
        (Space.Comparison.toAtomic operandEvidence value) := by
  cases op
  case classify domain =>
    show Space.Comparison.toAtomic resultEvidence
        (Syntax.Core.UnaryOp.eval Carrier.Base.base (.classify domain) value) =
      Syntax.Core.UnaryOp.eval Carrier.Base.base (.classify domain) value
    cases Syntax.Core.UnaryOp.eval Carrier.Base.base (.classify domain) value <;> rfl
  all_goals rfl

/-- The order of naturals is `Nat.blt`. -/
@[simp, trust_claim] theorem binaryValue_natLt
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natLt pair = Nat.blt pair.1 pair.2 :=
  rfl

/-- Equality of naturals is `Nat.beq`. -/
@[simp, trust_claim] theorem binaryValue_natEq
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natEq pair = Nat.beq pair.1 pair.2 :=
  rfl

/-- Addition of naturals is `Nat.add`. -/
@[simp, trust_claim] theorem binaryValue_natAdd
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natAdd pair = Nat.add pair.1 pair.2 :=
  rfl

/-- Subtraction of naturals is `Nat.sub`. -/
@[simp, trust_claim] theorem binaryValue_natSub
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natSub pair = Nat.sub pair.1 pair.2 :=
  rfl

/-- Multiplication of naturals is `Nat.mul`. -/
@[simp, trust_claim] theorem binaryValue_natMul
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natMul pair = Nat.mul pair.1 pair.2 :=
  rfl

/-- Floor division of naturals is `Nat.div`. -/
@[simp, trust_claim] theorem binaryValue_natDiv
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natDiv pair = Nat.div pair.1 pair.2 :=
  rfl

/-- The remainder of naturals is `Nat.mod`. -/
@[simp, trust_claim] theorem binaryValue_natMod
    (pair : (Space.product (Space.Types.space .nat) (Space.Types.space .nat)).Carrier) :
    binaryValue Syntax.Core.BinaryOp.natMod pair = Nat.mod pair.1 pair.2 :=
  rfl

end Space.Operations

namespace Space.Comparison

/-- A natural's quasi-Borel value is the natural, at any evidence. -/
@[simp, trust_claim] theorem ofAtomic_nat (evidence : Syntax.FirstOrder .nat) (value : Nat) :
    ofAtomic evidence value = value :=
  rfl

/-- A natural's carrier value is the natural, at any evidence. -/
@[simp, trust_claim] theorem toAtomic_nat (evidence : Syntax.FirstOrder .nat)
    (value : (Space.Types.space .nat).Carrier) : toAtomic evidence value = value :=
  rfl

/-- A pair is carried componentwise. -/
@[trust_claim] theorem ofAtomic_product {left right : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (.product left right))
    (value : (Syntax.Type.Ty.product left right).denote Carrier.Base.base) :
    ofAtomic evidence value =
      (ofAtomic evidence.product_left value.1, ofAtomic evidence.product_right value.2) :=
  rfl

/-- A pair is read componentwise. -/
@[trust_claim] theorem toAtomic_product {left right : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (.product left right))
    (value : (Space.Types.space (.product left right)).Carrier) :
    toAtomic evidence value =
      (toAtomic evidence.product_left value.1, toAtomic evidence.product_right value.2) :=
  rfl

/-- A left injection is carried under the injection. -/
@[trust_claim] theorem ofAtomic_inl {left right : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (.sum left right)) (value : left.denote Carrier.Base.base) :
    ofAtomic evidence (Sum.inl value) = Sum.inl (ofAtomic evidence.sum_left value) :=
  rfl

/-- A right injection is carried under the injection. -/
@[trust_claim] theorem ofAtomic_inr {left right : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (.sum left right)) (value : right.denote Carrier.Base.base) :
    ofAtomic evidence (Sum.inr value) = Sum.inr (ofAtomic evidence.sum_right value) :=
  rfl

/-- A tensor is carried at each index. -/
@[trust_claim] theorem ofAtomic_tensor {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (.tensor shape element))
    (value : (Syntax.Type.Ty.tensor shape element).denote Carrier.Base.base)
    (index : shape.Index) :
    ofAtomic evidence value index = ofAtomic evidence.tensor_element (value index) :=
  rfl

/-- A tensor is read at each index. -/
@[trust_claim] theorem toAtomic_tensor {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (.tensor shape element))
    (value : (Space.Types.space (.tensor shape element)).Carrier) :
    toAtomic evidence value = fun index => toAtomic evidence.tensor_element (value index) :=
  rfl

end Space.Comparison

namespace FirstOrder.Values

/-- A carried raw environment's newest entry is the carried newest entry. -/
@[simp, trust_claim] theorem ofAtomicEnvironmentHom_fst {ty : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} (evidence : Carrier.Space.FirstOrderContext (ty :: context))
    (raw : Syntax.Core.Env Carrier.Base.base (ty :: context)) :
    (ofAtomicEnvironmentHom evidence raw).1 = Space.Comparison.ofAtomic evidence.1 raw.1 :=
  rfl

/-- A carried raw environment's older entries are the carried older entries. -/
@[simp, trust_claim] theorem ofAtomicEnvironmentHom_snd {ty : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} (evidence : Carrier.Space.FirstOrderContext (ty :: context))
    (raw : Syntax.Core.Env Carrier.Base.base (ty :: context)) :
    (ofAtomicEnvironmentHom evidence raw).2 = ofAtomicEnvironmentHom evidence.2 raw.2 :=
  rfl

end FirstOrder.Values

namespace Safe.List

/-- A list cell at a pair is the encoded list of the pair's head before its
decoded tail. -/
@[simp, trust_claim] theorem consValue_pair {element : Syntax.Type.Ty}
    (pair : (Space.product (Space.Types.space element)
      (Space.Types.space (.list element))).Carrier) :
    consValue element pair =
      FirstOrder.List.encode (pair.1 :: FirstOrder.List.decode pair.2) :=
  consValue_apply element pair.1 pair.2

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- A list cell's reading at a point, decoded, is its head's value before its
tail's decoded values. -/
@[trust_claim] theorem decode_consValue {element : Syntax.Type.Ty}
    (headReading : Hom region.space (Space.Types.space element))
    (tailReading : Hom region.space (Space.Types.space (.list element)))
    (point : region.space.Carrier) :
    FirstOrder.List.decode
        (Hom.comp (consValue element) (Space.pair headReading tailReading) point) =
      headReading point :: FirstOrder.List.decode (tailReading point) :=
  (congrArg FirstOrder.List.decode (consValue_apply element _ _)).trans
    (FirstOrder.List.decode_encode _)

/-- A list cell's reading at a point encodes its head's value before its
tail's decoded values. -/
@[trust_claim] theorem consValue_comp_apply {element : Syntax.Type.Ty}
    (headReading : Hom region.space (Space.Types.space element))
    (tailReading : Hom region.space (Space.Types.space (.list element)))
    (point : region.space.Carrier) :
    Hom.comp (consValue element) (Space.pair headReading tailReading) point =
      FirstOrder.List.encode (headReading point :: FirstOrder.List.decode (tailReading point)) :=
  consValue_apply element _ _

/-- A list fold's reading at a point folds its step's value over its list's
decoded values, from its initial value. -/
@[trust_claim] theorem foldValue_comp_apply {element result : Syntax.Type.Ty}
    (stepReading : Hom region.space (Space.Types.space (.arrow element (.arrow result result))))
    (initialReading : Hom region.space (Space.Types.space result))
    (valuesReading : Hom region.space (Space.Types.space (.list element)))
    (point : region.space.Carrier) :
    Hom.comp (foldValue element result)
        (Space.pair stepReading (Space.pair initialReading valuesReading)) point =
      (FirstOrder.List.decode (valuesReading point)).foldr
        (fun head rest => stepReading point head rest) (initialReading point) :=
  foldValue_apply element result _ _ _

end Safe.List

/-- A value read everywhere is its raw evaluation at first-order types, at
every raw environment. -/
@[trust_claim] theorem Reads.eval_everywhere {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val ty)}
    {reading : Hom (Region.space (Measure.Set.univ : Region context)) (Space.Types.space ty)}
    (reads : Reads value Measure.Set.univ reading)
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (pure : Syntax.Core.Pure value) (raw : Syntax.Core.Env Carrier.Base.base context) :
    Space.Comparison.toAtomic result
        (reading (Region.everywhere context
          (FirstOrder.Values.ofAtomicEnvironmentHom environment raw))) =
      value.eval Carrier.Base.base pure raw :=
  reads.eval environment result pure raw trivial

/-- A value read everywhere, at a carried raw environment, is its carried raw
evaluation. -/
@[trust_claim] theorem Reads.ofAtomic_eval {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val ty)}
    {reading : Hom (Region.space (Measure.Set.univ : Region context)) (Space.Types.space ty)}
    (reads : Reads value Measure.Set.univ reading)
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (pure : Syntax.Core.Pure value) (raw : Syntax.Core.Env Carrier.Base.base context) :
    reading (Region.everywhere context
        (FirstOrder.Values.ofAtomicEnvironmentHom environment raw)) =
      Space.Comparison.ofAtomic result (value.eval Carrier.Base.base pure raw) := by
  rw [← reads.eval_everywhere environment result pure raw]
  exact (Space.Comparison.ofAtomic_toAtomic result _).symm

end RePPL.Ch.Meaning
