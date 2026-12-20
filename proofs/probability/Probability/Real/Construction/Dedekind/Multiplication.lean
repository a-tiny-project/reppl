module

import Probability.Real.Multiplicative
import all Probability.Algebra.Order.Multiplication
import all Probability.Real.Construction.Dedekind.MultiplicationKernel

/-
Copyright (c) 2026 Si-Qi Liu.
Licensed under the MIT License.

Adapted from Tautology/RealBasic/ModuleBackend/Dedekind/Mul.lean,
MulNeg.lean, MulAssoc.lean, and MulDistrib.lean at commit
261012c7540673d59a4015371b7618b7573d43da.

Probability replaces the cut-specific signed proof chain with the generic signed
kernel extension. The concrete cut representation remains sealed.
-/

namespace Probability.Real.Construction.Dedekind

noncomputable def ringLaws :
    Probability.Algebra.OrderedCommutativeRingLaws
      additive.linearlyOrderedGroup :=
  multiplicationKernel.extend additive.linearlyOrderedGroup

theorem ring_mul (left right : selection.Carrier) :
    ringLaws.multiplicative.mul left right =
      Probability.Algebra.NonnegativeMultiplicationKernel.signedMul
        additive.linearlyOrderedGroup multiplicationKernel left right :=
  Probability.Algebra.NonnegativeMultiplicationKernel.extend_mul
    additive.linearlyOrderedGroup multiplicationKernel left right

end Probability.Real.Construction.Dedekind
