module
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Carrier.Space
public import Probability.Measure.Configuration.StandardBorel
public import Probability.Measure.StandardBorel.Pi
public import Probability.Measure.StandardBorel.Product
public import Probability.Measure.StandardBorel.Tree
public import Probability.Measure.Real.Borel
meta import Trust.Claim

@[expose] public section

/-! # Standard Borel carriers

Every first-order carrier is standard Borel: it embeds measurably into the unit
interval, with a measurable image. A countable leaf presents itself through an
injection into the naturals, the reals through Probability's real line, the
nonnegative reals through a real retraction, and the positive reals as a
measurable subset of the line. Products, sums, lists, tensors, tables, and
trees carry their parts' presentations. A probability kernel into a first-order carrier
therefore has a randomizer, which is how a memo table draws its value at each
key.
-/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Presentation

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction

/-- A natural code of a list of characters: zero for the empty list, and one
past the Cantor pair of the head's code point and the tail's code otherwise. -/
def charsCode : List Char → Nat
  | [] => 0
  | head :: tail => Probability.Countable.Pair.encode (head.toNat, charsCode tail) + 1

theorem charsCode_injective : Function.Injective charsCode := by
  intro left
  induction left with
  | nil =>
      intro right equal
      cases right with
      | nil => rfl
      | cons other rest =>
          change 0 = Probability.Countable.Pair.encode (other.toNat, charsCode rest) + 1 at equal
          omega
  | cons head tail induction =>
      intro right equal
      cases right with
      | nil =>
          change Probability.Countable.Pair.encode (head.toNat, charsCode tail) + 1 = 0 at equal
          omega
      | cons other rest =>
          change Probability.Countable.Pair.encode (head.toNat, charsCode tail) + 1 =
            Probability.Countable.Pair.encode (other.toNat, charsCode rest) + 1 at equal
          have same :=
            Prod.mk.inj (Probability.Countable.Pair.encode_injective (Nat.add_right_cancel equal))
          rw [Char.toNat_inj.mp same.1, induction same.2]

theorem boolCode_injective : Function.Injective Bool.toNat := by
  intro left right equal
  cases left <;> cases right <;> first | rfl | exact absurd equal (by decide)

/-- A natural code of a string, through its characters. -/
def stringCode (value : String) : Nat := charsCode value.toList

theorem stringCode_injective : Function.Injective stringCode :=
  fun _ _ equal => String.toList_injective (charsCode_injective equal)

/-- The key carrier of a first-order table injects into the naturals. -/
theorem _root_.RePPL.Ch.Syntax.FirstOrder.memo_code {key result : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder (ty% key → result)) :
    ∃ code : key.denote Base.base → Nat, Function.Injective code := by
  cases evidence with
  | memo keyEvidence _ =>
      exact ⟨(keyEvidence.enumeration Base.base).encode,
        fun _ _ equal => (keyEvidence.enumeration Base.base).encode_injective _ _ equal⟩

mutual
/-- Every first-order carrier is standard Borel. A table's key code is chosen
from the evidence, and no law built from the presentation depends on that
choice. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Syntax.FirstOrder.standardBorel :
    {ty : Syntax.Type.Ty} → (evidence : Syntax.FirstOrder ty) → StandardBorel evidence.space
  | .unit, _ => StandardBorel.unit
  | .bool, _ => StandardBorel.ofNatInjection Bool.toNat boolCode_injective
  | .atom, _ => StandardBorel.ofNatInjection stringCode stringCode_injective
  | .nat, _ => StandardBorel.natural
  | .real domain, _ =>
      StandardBorel.ofEmbedding
        (MeasurableEmbedding.subtype domain.Holds (Space.domain_measurable domain))
        StandardBorel.real
  | .index shape, _ =>
      StandardBorel.ofNatInjection (Syntax.Countable.Enumeration.shapeIndex shape).encode
        fun _ _ equal => (Syntax.Countable.Enumeration.shapeIndex shape).encode_injective _ _ equal
  | .product _ _, evidence =>
      StandardBorel.product (standardBorel evidence.product_left)
        (standardBorel evidence.product_right)
  | .sum _ _, evidence =>
      StandardBorel.sum (standardBorel evidence.sum_left) (standardBorel evidence.sum_right)
  | .tensor shape _, evidence =>
      StandardBorel.piOfNatInjection (Syntax.Countable.Enumeration.shapeIndex shape).encode
        (fun _ _ equal =>
          (Syntax.Countable.Enumeration.shapeIndex shape).encode_injective _ _ equal)
        fun _ => standardBorel evidence.tensor_element
  | .arrow _ _, evidence =>
      StandardBorel.piOfNatInjection (Classical.choose evidence.memo_code)
        (Classical.choose_spec evidence.memo_code) fun _ => standardBorel evidence.memo_result
  | .thunk _ _, evidence => False.elim (by cases evidence)
  | .data children _ sort, evidence =>
      StandardBorel.tree (Syntax.Type.Children.fibreCode children)
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
          fieldsStandardBorel evidence.data_fields sort ctor.val)
        sort
/-- Every field carrier of a first-order declaration is standard Borel. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Syntax.FirstOrder.fieldsStandardBorel :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      (evidence : Syntax.FirstOrder.FirstOrderFields fields) →
      (sort ctor : Nat) →
      StandardBorel (Syntax.FirstOrder.fieldsSpace evidence sort ctor)
  | _, .nil, _, _, _ => StandardBorel.unit
  | _, .cons _ _, evidence, 0, ctor => fieldListStandardBorel evidence.head ctor
  | _, .cons _ _, evidence, sort + 1, ctor => fieldsStandardBorel evidence.tail sort ctor
/-- Every field carrier of first-order constructors is standard Borel. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Syntax.FirstOrder.fieldListStandardBorel :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      (evidence : Syntax.FirstOrder.FirstOrderFieldList fields) →
      (ctor : Nat) →
      StandardBorel (Syntax.FirstOrder.fieldListSpace evidence ctor)
  | _, .nil, _, _ => StandardBorel.unit
  | _, .cons _ _, evidence, 0 => standardBorel evidence.head
  | _, .cons _ _, evidence, ctor + 1 => fieldListStandardBorel evidence.tail ctor
end

end RePPL.Ch.Carrier.Presentation
