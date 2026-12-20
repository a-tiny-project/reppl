module

public import Probability.Algebra.Order.Multiplication
public import Probability.Real.Additive

namespace Probability.Real

public structure RationalMultiplicativeHomomorphism (α : Type)
    (one : α) (mul : α → α → α) (ofRat : Rat → α) where
  map_one : ofRat 1 = one
  map_mul : ∀ left right,
    ofRat (left * right) = mul (ofRat left) (ofRat right)

public structure OrderedCommutativeRingExtension
    (base : AdditiveSelection) where
  ring : Probability.Algebra.OrderedCommutativeRingLaws
    base.linearlyOrderedGroup
  rational : RationalMultiplicativeHomomorphism base.ordered.Carrier
    ring.multiplicative.one ring.multiplicative.mul base.ordered.ofRat

end Probability.Real
