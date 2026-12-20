module

public import Probability.QuasiBorel.SFinite.Iteration.StateLoop
public import Probability.QuasiBorel.SFinite.Scale
public import Probability.Real.Extended.Power
meta import Trust.Claim

set_option autoImplicit false

/-!
# A state loop with one step law is a geometric series

A state loop whose step is the same law at every state retries one attempt.
The attempt's law splits into the part that terminates (`accepted`) and the
part that continues (`rejected`), whose mass is the chance of another attempt.
The paths that first terminate at attempt `n` are the accepted part scaled by
that mass `n` times (`firstExit_constant`), so the loop's least law is the
geometric series of the accepted part (`least_constant`).

The states and the outputs are any quasi-Borel spaces.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}

/-- The part of an attempt's law that terminates with an output. -/
@[expose] noncomputable def accepted (law : Law (Space.sum X Y)) : Law Y :=
  bind law (Space.copair (zeroFamily X Y) (unit Y))

/-- The part of an attempt's law that continues at a state. -/
@[expose] noncomputable def rejected (law : Law (Space.sum X Y)) : Law X :=
  bind law (Space.copair (unit X) (zeroFamily Y X))

/-- Continuing with one law at every state scales that law by the mass that
continues. -/
@[trust_claim] theorem bind_continue (law : Law (Space.sum X Y)) (next : Law Y) :
    bind law (Space.copair (Hom.constant X (object Y) next) (zeroFamily Y Y)) =
      scale Y (mass X (rejected law), next) := by
  rw [← bind_const (rejected law) next, rejected, bind_assoc]
  refine bind_congr rfl fun outcome => ?_
  cases outcome with
  | inl state => exact (pure_bind state (Hom.constant X (object Y) next)).symm
  | inr output => exact (zero_bind (Hom.constant X (object Y) next)).symm

/-- The paths of a one-law loop that first terminate at attempt `n`: the
accepted part, scaled by the continuing mass `n` times. -/
@[trust_claim] theorem firstExit_constant (law : Law (Space.sum X Y)) (count : Nat)
    (state : X.Carrier) :
    firstExit (Hom.constant X (object (Space.sum X Y)) law) count state =
      scale Y (ENNReal.pow (mass X (rejected law)) count, accepted law) := by
  induction count generalizing state with
  | zero => exact (scale_one (accepted law)).symm
  | succ count induction =>
      have constant : firstExit (Hom.constant X (object (Space.sum X Y)) law) count =
          Hom.constant X (object Y)
            (scale Y (ENNReal.pow (mass X (rejected law)) count, accepted law)) :=
        Hom.ext induction
      change bind law (Space.copair
        (firstExit (Hom.constant X (object (Space.sum X Y)) law) count) (zeroFamily Y Y)) = _
      rw [constant, bind_continue, scale_scale]
      rfl

/-- GEOMETRIC SERIES. A one-law loop's least law is the sum, over the attempt
of first termination, of the accepted part scaled by the continuing mass that
many times. -/
@[trust_claim] theorem least_constant (law : Law (Space.sum X Y)) (state : X.Carrier) :
    least (stateLoop (Hom.constant X (object (Space.sum X Y)) law)) state =
      Law.sum fun count =>
        scale Y (ENNReal.pow (mass X (rejected law)) count, accepted law) := by
  rw [least_stateLoop]
  exact congrArg Law.sum (funext fun count => firstExit_constant law count state)

end

end Probability.QuasiBorel.SFinite
