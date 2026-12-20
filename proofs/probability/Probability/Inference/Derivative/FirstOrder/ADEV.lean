module

public import Probability.Discrete.Finite
public import Probability.Inference.Derivative.FirstOrder.Linear
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Inference.Derivative.FirstOrder.ADEV

open Probability.Linear.Rational
open Probability.Discrete

universe u v

/-- The finite staged output expected after ADEV and effect-preserving partial
evaluation. Sampling and nonlinear coefficients are fixed before a tangent is
supplied. This is a semantic boundary, not a compiler for the published CPS
calculus. -/
structure Program (Outcome : Type u) (Value : Type v) (rows columns : Nat) where
  law : FinitePMF Outcome
  primal : Outcome → Value
  residual : Linear.Program Outcome rows columns

def Program.samplingLaw {Outcome : Type u} {Value : Type v} {rows columns : Nat}
    (program : Program Outcome Value rows columns) (_tangent : Vector columns) :
    FinitePMF Outcome :=
  program.law

@[trust_claim, simp] theorem Program.samplingLaw_independent_of_tangent
    {Outcome : Type u} {Value : Type v} {rows columns : Nat}
    (program : Program Outcome Value rows columns) (left right : Vector columns) :
    program.samplingLaw left = program.samplingLaw right :=
  rfl

def Program.execute {Outcome : Type u} {Value : Type v} {rows columns : Nat}
    (program : Program Outcome Value rows columns) (tangent : Vector columns) :
    FinitePMF (Value × Vector rows) :=
  program.law.map fun outcome =>
    (program.primal outcome, program.residual.apply outcome tangent)

def Program.JVPUnbiased {Outcome : Type u} {Value : Type v} {rows columns : Nat}
    (program : Program Outcome Value rows columns) (target : Matrix rows columns) : Prop :=
  Probability.Linear.Rational.JVPUnbiased program.law
    (fun outcome => program.residual.denote outcome) target

end Probability.Inference.Derivative.FirstOrder.ADEV
