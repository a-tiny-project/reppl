import RePPL.Ch.Semantics.Carrier
import Problib.Measure.Configuration.StandardBorel
import Problib.Measure.StandardBorel.Pi
import Problib.Measure.StandardBorel.Product
import Problib.Measure.Real.Borel
import Trust.Claim

/-! # Standard Borel carriers

Every first-order carrier is standard Borel: it embeds measurably into the unit
interval, with a measurable image. A countable leaf presents itself through an
injection into the naturals, the reals through Problib's real line, the
nonnegative reals through a real retraction, and the positive reals as a
measurable subset of the line. Products, sums, lists, tensors, and tables carry
their parts' presentations. A probability kernel into a first-order carrier
therefore has a randomizer, which is how a memo table draws its value at each
key.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction

/-- A natural code of a list of characters: zero for the empty list, and one
past the Cantor pair of the head's code point and the tail's code otherwise. -/
def charsCode : List Char → Nat
  | [] => 0
  | head :: tail => Problib.Countable.Pair.encode (head.toNat, charsCode tail) + 1

theorem charsCode_injective : Function.Injective charsCode := by
  intro left
  induction left with
  | nil =>
      intro right equal
      cases right with
      | nil => rfl
      | cons other rest =>
          change 0 = Problib.Countable.Pair.encode (other.toNat, charsCode rest) + 1 at equal
          omega
  | cons head tail induction =>
      intro right equal
      cases right with
      | nil =>
          change Problib.Countable.Pair.encode (head.toNat, charsCode tail) + 1 = 0 at equal
          omega
      | cons other rest =>
          change Problib.Countable.Pair.encode (head.toNat, charsCode tail) + 1 =
            Problib.Countable.Pair.encode (other.toNat, charsCode rest) + 1 at equal
          have same :=
            Prod.mk.inj (Problib.Countable.Pair.encode_injective (Nat.add_right_cancel equal))
          rw [Char.toNat_inj.mp same.1, induction same.2]

theorem boolCode_injective : Function.Injective Bool.toNat := by
  intro left right equal
  cases left <;> cases right <;> first | rfl | exact absurd equal (by decide)

/-- A natural code of a string, through its characters. -/
def stringCode (value : String) : Nat := charsCode value.toList

theorem stringCode_injective : Function.Injective stringCode :=
  fun _ _ equal => String.toList_injective (charsCode_injective equal)

/-- The key carrier of a first-order table injects into the naturals. -/
theorem FirstOrder.memo_code {key result : Ty} (evidence : FirstOrder (ty% key → result)) :
    ∃ code : key.denote base → Nat, Function.Injective code := by
  cases evidence with
  | memo keyEvidence _ =>
      exact ⟨(keyEvidence.countable.enumeration base).encode,
        fun _ _ equal => (keyEvidence.countable.enumeration base).encode_injective _ _ equal⟩

/-- Every first-order carrier is standard Borel. A table's key code is chosen
from the evidence, and no law built from the presentation depends on that
choice. -/
@[trust_claim] noncomputable def FirstOrder.standardBorel : {ty : Ty} → (evidence : FirstOrder ty) →
    StandardBorel evidence.space
  | .unit, _ => StandardBorel.unit
  | .bool, _ => StandardBorel.ofNatInjection Bool.toNat boolCode_injective
  | .atom, _ => StandardBorel.ofNatInjection stringCode stringCode_injective
  | .nat, _ => StandardBorel.natural
  | .real, _ => StandardBorel.real
  | .nnreal, _ => StandardBorel.ofRealLeftInverse NNReal.toReal NNReal.ofReal
      NNReal.ofReal_toReal nnrealToReal_measurable toNNReal_measurable
  | .positive, _ => StandardBorel.ofEmbedding
      (MeasurableEmbedding.subtype (Ioi Dedekind.zero) (measurable_ioi Dedekind.zero))
      StandardBorel.real
  | .unitInterval, _ => StandardBorel.unitInterval
  | .index shape, _ => StandardBorel.ofNatInjection (Enumeration.shapeIndex shape).encode
      fun _ _ equal => (Enumeration.shapeIndex shape).encode_injective _ _ equal
  | .product _ _, evidence =>
      StandardBorel.product (standardBorel evidence.product_left)
        (standardBorel evidence.product_right)
  | .sum _ _, evidence =>
      StandardBorel.sum (standardBorel evidence.sum_left) (standardBorel evidence.sum_right)
  | .tensor shape _, evidence =>
      StandardBorel.piOfNatInjection (Enumeration.shapeIndex shape).encode
        (fun _ _ equal => (Enumeration.shapeIndex shape).encode_injective _ _ equal)
        fun _ => standardBorel evidence.tensor_element
  | .list _, evidence => StandardBorel.list (standardBorel evidence.list_element)
  | .arrow _ _, evidence =>
      StandardBorel.piOfNatInjection (Classical.choose evidence.memo_code)
        (Classical.choose_spec evidence.memo_code) fun _ => standardBorel evidence.memo_result
  | .thunk _ _, evidence => False.elim (by cases evidence)

end RePPL.Ch.Semantics
