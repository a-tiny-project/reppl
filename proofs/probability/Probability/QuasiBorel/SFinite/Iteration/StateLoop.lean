module

public import Probability.QuasiBorel.SFinite.Iteration
public import Probability.QuasiBorel.SFinite.Monad
public import Probability.QuasiBorel.SFinite.Mass.Monad
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Real.Series.Algebra
public import Probability.Real.Extended.Power
meta import Trust.Claim

/-!
# State loops

A state loop runs a step from the current state. The step either continues at
a new state or terminates with an output, so it is a family of laws on the sum
`X + Y` of states and outputs. The loop calls itself only in tail position:

```
H x = bind (step x) [H, pure]
```

Split the step at its first terminal outcome. The terminal part `T` keeps the
output paths, and the continuing part `Q H` runs `H` from each continuing
state. The least law is `Σₙ QⁿT` (`least_stateLoop`). The sum partitions paths
by the step at which they first terminate. Summing the cumulative unfoldings
instead would count a terminated path once per later depth.

The proof reads the increments of the positive map assembled from the step:
depth zero is `T`, and depth `n + 1` is `Q` of depth `n`.

A step that reads a parameter runs as a loop on states that carry the parameter
(`carried`, whose one step is `carried_operator`), and the loop at a fixed
parameter is that loop entered there (`least_carried`). A consumer whose parameter varies, such as an environment
drawn from a law, reads one loop at every parameter.

Mass one is a separate question. On an invariant region, where every step has
mass one and continues only into the region, the mass that has terminated
within `n` steps and the mass still running after `n` steps add to one
(`survival_balance`). The least law has mass one exactly when the running mass
falls to zero (`least_stateLoop_probability_iff`). Two certificates discharge
that. The retry rule (`least_stateLoop_probability_of_bound`) takes a bound on
each step's continuing mass, read at the step's state, below one at the root,
and never raised by a continuing step. The drift rule
(`least_stateLoop_probability_of_drift`) takes a potential that each step
lowers in expectation by a fixed positive amount, and also bounds the expected
number of steps by the potential over the amount.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}

/-- The tail-recursive reading of a step: bind the step, recurse on a
continuing state, and return a terminal output. -/
@[expose] noncomputable def stateLoop (step : FamilyHom X (Space.sum X Y)) :
    PositiveMap X Y X Y :=
  (PositiveMap.constant X Y step).compose
    (PositiveMap.copair (PositiveMap.identity X Y) (PositiveMap.constant X Y (unit Y)))

@[trust_claim] theorem stateLoop_operator (step : FamilyHom X (Space.sum X Y))
    (f : FamilyHom X Y) :
    (stateLoop step).operator f = Hom.comp (extend (Space.copair f (unit Y))) step := rfl

/-- A step that reads a parameter, as a step on states that carry it: a
continuing state keeps the parameter. -/
@[expose] noncomputable def carried {E : Space.{0, w} realSource}
    (step : Hom (Space.product X E) (object (Space.sum X Y))) :
    FamilyHom (Space.product X E) (Space.sum (Space.product X E) Y) :=
  bindContext step
    (Hom.comp (unit _)
      (Hom.comp
        (Space.uncurry (Space.copair
          (Space.curry (Hom.comp (Space.inl (Space.product X E) Y)
            (Space.pair (Space.first X (Space.product X E))
              (Hom.comp (Space.second X E) (Space.second X (Space.product X E))))))
          (Space.curry (Hom.comp (Space.inr (Space.product X E) Y)
            (Space.first Y (Space.product X E))))))
        (Space.swap _ _)))

/-- One step of the carried loop runs the step at the state and parameter, then
continues at the next state beside the same parameter. -/
@[trust_claim] theorem carried_operator {E : Space.{0, w} realSource}
    (step : Hom (Space.product X E) (object (Space.sum X Y)))
    (f : FamilyHom (Space.product X E) Y) (point : (Space.product X E).Carrier) :
    (stateLoop (carried step)).operator f point =
      bind (step point)
        (Space.copair (Hom.comp f (Space.pair (Hom.identity X) (Hom.constant X E point.2))) (unit Y)) := by
  show bind (carried step point) (Space.copair f (unit Y)) = _
  rw [carried, bindContext_apply, bind_assoc]
  apply bind_congr rfl
  intro outcome
  cases outcome with
  | inl next =>
      exact pure_bind (domain := Space.sum (Space.product X E) Y) (Sum.inl (next, point.2))
        (Space.copair f (unit Y))
  | inr value =>
      exact pure_bind (domain := Space.sum (Space.product X E) Y) (Sum.inr value)
        (Space.copair f (unit Y))

/-- A loop whose step reads a parameter fixed at `e` is the loop on states that
carry the parameter, entered at `e`. -/
@[trust_claim] theorem least_carried {E : Space.{0, w} realSource}
    (step : Hom (Space.product X E) (object (Space.sum X Y))) (e : E.Carrier) :
    least (stateLoop (Hom.comp step (Space.pair (Hom.identity X) (Hom.constant X E e)))) =
      Hom.comp (least (stateLoop (carried step)))
        (Space.pair (Hom.identity X) (Hom.constant X E e)) :=
  least_precomp _ _ _ fun f => Hom.ext fun x => (carried_operator step f (x, e)).symm

/-- The paths that terminate at the first step. -/
@[expose] noncomputable def terminal (step : FamilyHom X (Space.sum X Y)) : FamilyHom X Y :=
  Hom.comp (extend (Space.copair (zeroFamily X Y) (unit Y))) step

/-- The paths that continue at the first step and then follow `f`. -/
@[expose] noncomputable def continuing (step : FamilyHom X (Space.sum X Y))
    (f : FamilyHom X Y) : FamilyHom X Y :=
  Hom.comp (extend (Space.copair f (zeroFamily Y Y))) step

/-- The paths that first terminate at step `n`: `QⁿT`. -/
@[expose] noncomputable def firstExit (step : FamilyHom X (Space.sum X Y)) : Nat → FamilyHom X Y
  | 0 => terminal step
  | n + 1 => continuing step (firstExit step n)

/-- Extending any continuation along the empty family gives the empty family. -/
@[trust_claim] theorem extend_comp_zeroFamily {Z : Space.{0, w} realSource}
    (kernel : FamilyHom Y Z) :
    Hom.comp (extend kernel) (zeroFamily X Y) = zeroFamily X Z := by
  apply Hom.ext
  intro x
  exact zero_bind kernel

/-- The state loop's depth-`n` increment is the law of the paths that first
terminate at step `n`. -/
@[trust_claim] theorem increments_stateLoop (step : FamilyHom X (Space.sum X Y)) (n : Nat) :
    increments (stateLoop step) n = firstExit step n := by
  induction n with
  | zero =>
      rw [increments_eq_action]
      change addFamily (Hom.comp (extend _) (zeroFamily X (Space.sum X Y)))
        (Hom.comp (extend (addFamily (zeroFamily (Space.sum X Y) Y)
          (Space.copair (zeroFamily X Y) (unit Y)))) step) = terminal step
      rw [extend_comp_zeroFamily, addFamily_zero_left, addFamily_zero_left]
      rfl
  | succ n ih =>
      rw [increments_eq_action]
      change addFamily
        (Hom.comp (extend (Space.copair (increments (stateLoop step) n) (zeroFamily Y Y)))
          (prefixSum (fun k => if k = 0 then step else zeroFamily X (Space.sum X Y)) (n + 1)))
        (Hom.comp (extend _) (zeroFamily X (Space.sum X Y))) = continuing step (firstExit step n)
      have prefixStep : prefixSum (fun k => if k = 0 then step else zeroFamily X (Space.sum X Y))
          (n + 1) = step :=
        ((PositiveMap.constant X Y step).prefix_eq (increments (stateLoop step)) n).symm
      rw [prefixStep, extend_comp_zeroFamily, addFamily_zero_right, ih]
      rfl

/-- STATE-LOOP: the least law of a state loop is the sum, over the step of
first termination, of the paths that first terminate there. -/
@[trust_claim] theorem least_stateLoop (step : FamilyHom X (Space.sum X Y)) :
    least (stateLoop step) = sum (firstExit step) :=
  congrArg sum (funext (increments_stateLoop step))

/-- The state loop's least law solves `H = T + QH`. -/
@[trust_claim] theorem firstExit_unfold (step : FamilyHom X (Space.sum X Y)) :
    (stateLoop step).operator (sum (firstExit step)) = sum (firstExit step) := by
  rw [← least_stateLoop]
  exact least_unfold _

/-! ### Survival -/

/-- The law over states of the paths still running after `n` steps. -/
@[expose] noncomputable def running (step : FamilyHom X (Space.sum X Y)) : Nat → FamilyHom X X
  | 0 => unit X
  | n + 1 => Hom.comp (extend (Space.copair (running step n) (zeroFamily Y X))) step

/-- The step outcomes that continue outside a region. -/
@[expose] def escape (Y : Space.{0, v} realSource) (region : Set X.Carrier) :
    Set (Space.sum X Y).Carrier :=
  fun outcome => Sum.elim (fun state => ¬region state) (fun _ => False) outcome

/-- A region the loop never leaves, on which every step has mass one. -/
structure Invariant (step : FamilyHom X (Space.sum X Y)) (region : Set X.Carrier) : Prop where
  mass_one : ∀ state, region state → (step state).val Set.univ = ENNReal.one
  stays : ∀ state, region state → (step state).val (escape Y region) = ENNReal.zero

@[trust_claim] theorem running_mass_zero (step : FamilyHom X (Space.sum X Y))
    (state : X.Carrier) : (running step 0 state).val Set.univ = ENNReal.one :=
  mass_pure state

@[trust_claim] theorem running_mass_succ (step : FamilyHom X (Space.sum X Y)) (n : Nat)
    (state : X.Carrier) :
    (running step (n + 1) state).val Set.univ =
      lintegral (step state).val (fun outcome =>
        mass X (Space.copair (running step n) (zeroFamily Y X) outcome)) :=
  mass_bind (step state) _

@[trust_claim] theorem running_mass_one (step : FamilyHom X (Space.sum X Y)) (state : X.Carrier) :
    (running step 1 state).val Set.univ = (step state).val (Hom.leftRegion (Hom.identity _)) := by
  let continues := Hom.leftRegion (Hom.identity (Space.sum X Y))
  have measurable : (Space.sum X Y).toMeasurable.Measurable continues := by
    intro random accepted
    exact Hom.leftRegion_measurable (Hom.identity _) accepted
  refine (running_mass_succ step 0 state).trans ?_
  refine (lintegral_congr _
      (right := ennrealIndicator continues fun _ => ENNReal.one) fun outcome => ?_).trans ?_
  · cases outcome with
    | inl _ =>
        rw [ennrealIndicator_of_mem (region := continues) (point := Sum.inl _) rfl]
        exact mass_pure _
    | inr _ =>
        rw [ennrealIndicator_of_not_mem (region := continues) (point := Sum.inr _) Bool.false_ne_true]
        exact mass_zero _
  · rw [lintegral_indicator _ _ @measurable, lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]

@[trust_claim] theorem unroll_mass_succ (step : FamilyHom X (Space.sum X Y)) (n : Nat)
    (state : X.Carrier) :
    (unroll (stateLoop step) (n + 1) state).val Set.univ =
      lintegral (step state).val (fun outcome =>
        mass Y (Space.copair (unroll (stateLoop step) n) (unit Y) outcome)) :=
  mass_bind (step state) _

/-- On an invariant region, the mass terminated within `n` steps and the mass
still running after `n` steps add to one. -/
@[trust_claim] theorem survival_balance {step : FamilyHom X (Space.sum X Y)}
    {region : Set X.Carrier} (invariant : Invariant step region) (n : Nat) :
    ∀ state, region state →
      ENNReal.add ((unroll (stateLoop step) n state).val Set.univ)
        ((running step n state).val Set.univ) = ENNReal.one := by
  induction n with
  | zero =>
      intro state _
      rw [running_mass_zero]
      change ENNReal.add (mass Y (zero Y)) ENNReal.one = ENNReal.one
      rw [mass_zero, ENNReal.zero_add]
  | succ n ih =>
      intro state member
      have sum := lintegral_add (step state).val
        (left := fun outcome => mass Y (Space.copair (unroll (stateLoop step) n) (unit Y) outcome))
        (right := fun outcome => mass X (Space.copair (running step n) (zeroFamily Y X) outcome))
        (weight_measurable (Hom.comp (mass Y) (Space.copair (unroll (stateLoop step) n) (unit Y))))
        (weight_measurable (Hom.comp (mass X) (Space.copair (running step n) (zeroFamily Y X))))
      rw [unroll_mass_succ, running_mass_succ, ← sum]
      have almost : (step state).val.AEEq
          (fun outcome => ENNReal.add
            (mass Y (Space.copair (unroll (stateLoop step) n) (unit Y) outcome))
            (mass X (Space.copair (running step n) (zeroFamily Y X) outcome)))
          (fun _ => ENNReal.one) := by
        apply Measure.NullSet.mono (invariant.stays state member)
        intro outcome differ
        cases outcome with
        | inl next =>
            show ¬region next
            intro inside
            exact differ (ih next inside)
        | inr value =>
            apply differ
            show ENNReal.add (mass Y (pure Y value)) (mass X (zero X)) = ENNReal.one
            rw [mass_pure, mass_zero, ENNReal.add_zero]
      rw [lintegral_congr_ae almost, lintegral_const, invariant.mass_one state member,
        ENNReal.one_mul]

/-- On an invariant region, the least law's mass is one less the limit of the
running mass. -/
@[trust_claim] theorem least_stateLoop_mass {step : FamilyHom X (Space.sum X Y)}
    {region : Set X.Carrier} (invariant : Invariant step region)
    (state : X.Carrier) (member : region state) :
    (least (stateLoop step) state).val Set.univ =
      ENNReal.sub ENNReal.one (ENNReal.iInf (fun n => (running step n state).val Set.univ)) := by
  rw [ENNReal.sub_iInf, least_apply _ state (by exact Y.toMeasurable.univ)]
  apply congrArg ENNReal.iSup
  funext n
  have balance := survival_balance invariant n state member
  have finite : ENNReal.Finite ((running step n state).val Set.univ) := by
    cases equal : (running step n state).val Set.univ with
    | finite _ => trivial
    | top =>
        rw [equal, ENNReal.add_top] at balance
        exact ENNReal.noConfusion balance
  rw [← balance, ENNReal.add_sub_cancel_right finite]

/-- On an invariant region, the least law is a probability law exactly when the
running mass falls to zero. -/
@[trust_claim] theorem least_stateLoop_probability_iff {step : FamilyHom X (Space.sum X Y)}
    {region : Set X.Carrier} (invariant : Invariant step region)
    (state : X.Carrier) (member : region state) :
    Measure.IsProbability (least (stateLoop step) state).val ↔
      ENNReal.iInf (fun n => (running step n state).val Set.univ) = ENNReal.zero := by
  constructor
  · intro probability
    have total := probability.univ_eq_one
    rw [least_stateLoop_mass invariant state member] at total
    have below : ENNReal.le (ENNReal.iInf (fun n => (running step n state).val Set.univ))
        ENNReal.one := by
      have first := ENNReal.iInf_le (fun n => (running step n state).val Set.univ) 0
      rw [running_mass_zero] at first
      exact first
    have sum := ENNReal.sub_add_cancel below
    rw [total] at sum
    exact ENNReal.add_left_cancel_of_finite (factor := ENNReal.one) True.intro (sum.trans (ENNReal.add_zero _).symm)
  · intro vanish
    refine ⟨(least_stateLoop_mass invariant state member).trans ?_⟩
    rw [vanish, ENNReal.sub_zero]

/-! ### Retry -/

/-- If each step from the region continues with mass at most the bound at its
state, and continues only to states of no higher bound, the mass still running
after `n` steps is at most the bound to the `n`. -/
@[trust_claim] theorem running_mass_le_pow {step : FamilyHom X (Space.sum X Y)}
    {region : Set X.Carrier} (invariant : Invariant step region) {bound : X.Carrier → ENNReal}
    (settles : ∀ state, region state → (step state).val.AE (fun outcome =>
      Sum.elim (fun next => ENNReal.le (bound next) (bound state)) (fun _ => True) outcome))
    (continues : ∀ state, region state →
      ENNReal.le ((running step 1 state).val Set.univ) (bound state)) (n : Nat) :
    ∀ state, region state →
      ENNReal.le ((running step n state).val Set.univ) (ENNReal.pow (bound state) n) := by
  induction n with
  | zero =>
      intro state _
      rw [running_mass_zero]
      exact ENNReal.le_refl _
  | succ n ih =>
      intro state member
      rw [running_mass_succ]
      have almost : (step state).val.AE (fun outcome =>
          ENNReal.le (mass X (Space.copair (running step n) (zeroFamily Y X) outcome))
            (ENNReal.mul (ENNReal.pow (bound state) n)
              (mass X (Space.copair (unit X) (zeroFamily Y X) outcome)))) := by
        apply Measure.NullSet.mono
          (Measure.NullSet.union (invariant.stays state member) (settles state member))
        intro outcome fails
        cases outcome with
        | inl next =>
            by_cases inside : region next
            · refine Or.inr ?_
              intro lower
              apply fails
              show ENNReal.le (mass X (running step n next))
                (ENNReal.mul (ENNReal.pow (bound state) n) (mass X (pure X next)))
              rw [mass_pure, ENNReal.mul_one]
              exact ENNReal.le_trans (ih next inside) (ENNReal.pow_le_pow lower n)
            · exact Or.inl inside
        | inr value =>
            exfalso
            apply fails
            show ENNReal.le (mass X (zero X)) _
            rw [mass_zero]
            exact ENNReal.zero_le _
      refine ENNReal.le_trans (lintegral_mono_ae almost) ?_
      rw [lintegral_smul _ _
        (function := fun outcome => mass X (Space.copair (unit X) (zeroFamily Y X) outcome))
        (weight_measurable (Hom.comp (mass X) (Space.copair (unit X) (zeroFamily Y X))))]
      have first : lintegral (step state).val (fun outcome =>
          mass X (Space.copair (unit X) (zeroFamily Y X) outcome)) =
          (running step 1 state).val Set.univ :=
        (running_mass_succ step 0 state).symm
      rw [first, ENNReal.pow_succ, ENNReal.mul_comm (bound state)]
      exact ENNReal.mul_le_mul_left (continues state member) _

/-- Retry: when each step continues with mass at most the bound at its state,
continues only to states of no higher bound, and the bound at a state is below
one, the least law has mass one there. The bound is pointwise: a retry whose
acceptance is positive at every input but has no positive lower bound across
inputs takes one minus its acceptance. -/
@[trust_claim] theorem least_stateLoop_probability_of_bound
    {step : FamilyHom X (Space.sum X Y)} {region : Set X.Carrier}
    (invariant : Invariant step region) {bound : X.Carrier → ENNReal}
    (settles : ∀ state, region state → (step state).val.AE (fun outcome =>
      Sum.elim (fun next => ENNReal.le (bound next) (bound state)) (fun _ => True) outcome))
    (continues : ∀ state, region state →
      ENNReal.le ((running step 1 state).val Set.univ) (bound state))
    (state : X.Carrier) (member : region state) (below : ENNReal.lt (bound state) ENNReal.one) :
    Measure.IsProbability (least (stateLoop step) state).val := by
  apply (least_stateLoop_probability_iff invariant state member).mpr
  apply ENNReal.eq_zero_of_le_zero
  rw [← ENNReal.iInf_pow_eq_zero below]
  exact ENNReal.iInf_mono (fun n => running_mass_le_pow invariant settles continues n state member)

/-! ### Drift -/

/-- Partial sums of measurable functions are measurable. -/
@[trust_claim] theorem partialSum_measurable {α : Type u} {space : Probability.Measure.Space α}
    {functions : Nat → α → ENNReal}
    (measurable : ∀ index, ENNRealMeasurable space (functions index)) (count : Nat) :
    ENNRealMeasurable space (fun input => ENNReal.partialSum (fun index => functions index input)
      count) := by
  induction count with
  | zero => exact ENNRealMeasurable.constant space ENNReal.zero
  | succ count ih => exact ENNRealMeasurable.add ih (measurable count)

/-- The integral of a partial sum of measurable functions is the partial sum of
their integrals. -/
@[trust_claim] theorem lintegral_partialSum {α : Type u} {space : Probability.Measure.Space α}
    (measure : Measure space) {functions : Nat → α → ENNReal}
    (measurable : ∀ index, ENNRealMeasurable space (functions index)) (count : Nat) :
    lintegral measure (fun input => ENNReal.partialSum (fun index => functions index input)
      count) = ENNReal.partialSum (fun index => lintegral measure (functions index)) count := by
  induction count with
  | zero => exact (lintegral_const measure ENNReal.zero).trans (ENNReal.zero_mul _)
  | succ count ih =>
      change lintegral measure (fun input => ENNReal.add
        (ENNReal.partialSum (fun index => functions index input) count)
        (functions count input)) = _
      rw [lintegral_add measure (partialSum_measurable measurable count) (measurable count), ih]
      rfl

/-- The potential continued through a step: the potential at a continuing
state, and zero at an output. -/
@[expose] noncomputable def continuedPotential (Y : Space.{0, v} realSource)
    (potential : Hom X weightSpace) : Hom (Space.sum X Y) weightSpace :=
  Space.copair potential (Hom.constant Y weightSpace ENNReal.zero)

/-- If each step from the region lowers the potential in expectation by `rate`,
then `rate` times the expected number of steps run within `n` is at most the
potential. -/
@[trust_claim] theorem drift_partialSum_le {step : FamilyHom X (Space.sum X Y)}
    {region : Set X.Carrier} (invariant : Invariant step region)
    (potential : Hom X weightSpace) (rate : ENNReal)
    (decrease : ∀ state, region state →
      ENNReal.le (ENNReal.add (lintegral (step state).val (continuedPotential Y potential)) rate)
        (potential state)) (n : Nat) :
    ∀ state, region state →
      ENNReal.le (ENNReal.mul rate
        (ENNReal.partialSum (fun k => (running step k state).val Set.univ) n)) (potential state) := by
  induction n with
  | zero =>
      intro state _
      change ENNReal.le (ENNReal.mul rate ENNReal.zero) _
      rw [ENNReal.mul_zero]
      exact ENNReal.zero_le _
  | succ n ih =>
      intro state member
      let continuedMass : Nat → (Space.sum X Y).Carrier → ENNReal := fun k outcome =>
        mass X (Space.copair (running step k) (zeroFamily Y X) outcome)
      have continuedMeasurable : ∀ k, ENNRealMeasurable (Space.sum X Y).toMeasurable
          (continuedMass k) := fun k =>
        weight_measurable (Hom.comp (mass X) (Space.copair (running step k) (zeroFamily Y X)))
      have shifted : ENNReal.partialSum (fun k => (running step k state).val Set.univ) (n + 1) =
          ENNReal.add ENNReal.one
            (lintegral (step state).val (fun outcome =>
              ENNReal.partialSum (fun k => continuedMass k outcome) n)) := by
        rw [Nat.add_comm n 1, ENNReal.partialSum_append, lintegral_partialSum _ continuedMeasurable]
        have first : ENNReal.partialSum (fun k => (running step k state).val Set.univ) 1 =
            ENNReal.one := by
          change ENNReal.add ENNReal.zero ((running step 0 state).val Set.univ) = ENNReal.one
          rw [running_mass_zero, ENNReal.zero_add]
        rw [first]
        apply congrArg (ENNReal.add ENNReal.one)
        apply ENNReal.partialSum_congr
        intro k
        rw [Nat.add_comm 1 k]
        exact running_mass_succ step k state
      have almost : (step state).val.AE (fun outcome =>
          ENNReal.le (ENNReal.mul rate (ENNReal.partialSum (fun k => continuedMass k outcome) n))
            (continuedPotential Y potential outcome)) := by
        apply Measure.NullSet.mono (invariant.stays state member)
        intro outcome fails
        cases outcome with
        | inl next =>
            show ¬region next
            intro inside
            exact fails (ih next inside)
        | inr value =>
            apply fails
            have zero : ENNReal.partialSum (fun k => continuedMass k (Sum.inr value)) n =
                ENNReal.zero := by
              have each : ∀ k, continuedMass k (Sum.inr value) = ENNReal.zero := fun _ =>
                mass_zero X
              rw [ENNReal.partialSum_congr each, ENNReal.partialSum_zero]
            rw [zero, ENNReal.mul_zero]
            exact ENNReal.zero_le _
      rw [shifted, ENNReal.mul_add, ENNReal.mul_one,
        ← lintegral_smul _ _ (partialSum_measurable continuedMeasurable n), ENNReal.add_comm]
      exact ENNReal.le_trans (ENNReal.add_le_add (lintegral_mono_ae almost) (ENNReal.le_refl rate))
        (decrease state member)

/-- Drift: a potential, finite at the root, that each step from the region
lowers in expectation by a nonzero amount gives the least law mass one. -/
@[trust_claim] theorem least_stateLoop_probability_of_drift
    {step : FamilyHom X (Space.sum X Y)} {region : Set X.Carrier}
    (invariant : Invariant step region) (potential : Hom X weightSpace) {rate : ENNReal}
    (positive : rate ≠ ENNReal.zero)
    (decrease : ∀ state, region state →
      ENNReal.le (ENNReal.add (lintegral (step state).val (continuedPotential Y potential)) rate)
        (potential state))
    (state : X.Carrier) (member : region state) (finite : ENNReal.Finite (potential state)) :
    Measure.IsProbability (least (stateLoop step) state).val := by
  apply (least_stateLoop_probability_iff invariant state member).mpr
  apply Classical.byContradiction
  intro nonzero
  let floor := ENNReal.iInf (fun n => (running step n state).val Set.univ)
  have bounded : ENNReal.le (ENNReal.mul rate (ENNReal.tsum (fun _ => floor))) (potential state) := by
    unfold ENNReal.tsum
    rw [ENNReal.mul_iSup]
    apply ENNReal.iSup_le
    intro n
    exact ENNReal.le_trans
      (ENNReal.mul_le_mul_left (ENNReal.partialSum_mono
        (fun k => ENNReal.iInf_le (fun n => (running step n state).val Set.univ) k) n) rate)
      (drift_partialSum_le invariant potential rate decrease n state member)
  rw [ENNReal.tsum_const_of_ne_zero nonzero, ENNReal.mul_top_of_ne_zero positive] at bounded
  cases equal : potential state with
  | finite _ =>
      rw [equal] at bounded
      exact bounded
  | top =>
      rw [equal] at finite
      exact finite

end

end Probability.QuasiBorel.SFinite
