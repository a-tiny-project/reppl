import RePPL.Ag.Reflection.DiscreteCertificate.Fragment
import Problib.Inference.KnowledgeCompilation.Measure
import Problib.Measure.Integral.Lebesgue.Algebra
import Problib.Measure.Uniform
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Probability
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference.KnowledgeCompilation
open RePPL.Ch
open RePPL.Ch.Semantics (base)

/-! A fragment's circuit has one Boolean input per draw, one per score leaf,
and one per coordinate of the environment outside the fragment. This file
states what each input weighs, how a fragment reads an assignment of its
inputs, and the finite sum that the assignments add up to. -/

/-- How a fragment's context sits over the context outside it. A fragment binds
only Booleans and units, so every interval and weight variable it reads lies
outside it, and the frame names that outside variable. -/
@[trust_claim] structure Frame (context outer : Ctx) where
  restrict : Env base context → Env base outer
  interval : Var context (ty% 𝕀) → Var outer (ty% 𝕀)
  weight : Var context (ty% ℝ≥0) → Var outer (ty% ℝ≥0)
  interval_get : ∀ bound environment,
    (interval bound).get base (restrict environment) = bound.get base environment
  weight_get : ∀ bound environment,
    (weight bound).get base (restrict environment) = bound.get base environment

namespace Frame

/-- The context outside a fragment frames itself. -/
def root (outer : Ctx) : Frame outer outer where
  restrict := id
  interval := id
  weight := id
  interval_get := fun _ _ => rfl
  weight_get := fun _ _ => rfl

/-- Enter a Boolean binder. -/
def bool {context outer : Ctx} (frame : Frame context outer) : Frame (.bool :: context) outer where
  restrict := fun environment => frame.restrict environment.2
  interval := fun | .tail bound => frame.interval bound
  weight := fun | .tail bound => frame.weight bound
  interval_get := fun | .tail bound, environment => frame.interval_get bound environment.2
  weight_get := fun | .tail bound, environment => frame.weight_get bound environment.2

/-- Enter a unit binder. -/
def unit {context outer : Ctx} (frame : Frame context outer) : Frame (.unit :: context) outer where
  restrict := fun environment => frame.restrict environment.2
  interval := fun | .tail bound => frame.interval bound
  weight := fun | .tail bound => frame.weight bound
  interval_get := fun | .tail bound, environment => frame.interval_get bound environment.2
  weight_get := fun | .tail bound, environment => frame.weight_get bound environment.2

end Frame

/-- What a circuit input stands for. A draw weighs its two outcomes by the
threshold law. A score leaf weighs one and its weight, and the fragment forces
it to the leaf's path condition. A boundary input carries one coordinate of the
environment outside the fragment, with all its weight on that coordinate's
Boolean, so the circuit never depends on the environment. -/
@[trust_claim] inductive Input (outer : Ctx) where
  | draw (threshold : IntervalLiteral ⊕ Var outer (ty% 𝕀))
  | leaf (weight : NNRat ⊕ Var outer (ty% ℝ≥0))
  | boundary (position : Nat)

/-- The law of a flip at a threshold: Uniform pushed through the comparison. -/
@[trust_claim] noncomputable def thresholdLaw (threshold : UnitInterval) : Measure (Space.discrete Bool) :=
  uniform01.map (unitThreshold threshold) (unitThreshold_measurable threshold)

/-- A flip's two masses add up to one. -/
@[trust_claim] theorem thresholdLaw_normalized (threshold : UnitInterval) :
    ENNReal.add (thresholdLaw threshold (Set.singleton false))
      (thresholdLaw threshold (Set.singleton true)) = ENNReal.one := by
  have probability : Measure.IsProbability (thresholdLaw threshold) :=
    uniform01_isProbability.map _ (unitThreshold_measurable threshold)
  have split := lintegral_bool (thresholdLaw threshold) (fun _ => ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, probability.univ_eq_one, ENNReal.mul_one,
    ENNReal.mul_one] at split
  exact split.symm

/-- The Boolean a coordinate of an environment carries: its value when it is a
Boolean, and false otherwise. -/
def headBool : (ty : Ty) → ty.denote base → Bool
  | .bool, value => value
  | _, _ => false

/-- The Boolean at each position of an environment, false past its end. -/
@[trust_claim] def boundaryTarget : (outer : Ctx) → Env base outer → Nat → Bool
  | [], _, _ => false
  | ty :: _, environment, 0 => headBool ty environment.1
  | _ :: rest, environment, position + 1 => boundaryTarget rest environment.2 position

/-- The de Bruijn position of a variable. -/
def position {context : Ctx} {ty : Ty} : Var context ty → Nat
  | .head => 0
  | .tail bound => position bound + 1

/-- Every Boolean variable reads its own position's target. -/
@[trust_claim] theorem boundaryTarget_var : {outer : Ctx} → (bound : Var outer (ty% 𝔹)) →
    (environment : Env base outer) →
    boundaryTarget outer environment (position bound) = bound.get base environment
  | _, .head, _ => rfl
  | _, .tail bound, environment => boundaryTarget_var bound environment.2

/-- The weights that put all mass on one Boolean. -/
noncomputable def forcedWeights (value : Bool) : ENNReal × ENNReal :=
  if value then (ENNReal.zero, ENNReal.one) else (ENNReal.one, ENNReal.zero)

/-- The false and true weights of an input in the environment outside the
fragment. -/
@[trust_claim] noncomputable def Input.weights {outer : Ctx} :
    Input outer → Env base outer → ENNReal × ENNReal
  | .draw threshold, environment =>
      let value : UnitInterval :=
        threshold.elim base.intervalLiteral (fun bound => bound.get base environment)
      (thresholdLaw value (Set.singleton false), thresholdLaw value (Set.singleton true))
  | .leaf weight, environment =>
      (ENNReal.one,
        ENNReal.finite (weight.elim base.nnrealLiteral (fun bound => bound.get base environment)))
  | .boundary position, environment => forcedWeights (boundaryTarget outer environment position)

/-- Draws and boundary inputs weigh one in total. Score leaves are the only
inputs that do not. -/
def Input.normalizing {outer : Ctx} : Input outer → Bool
  | .leaf _ => false
  | _ => true

@[trust_claim] theorem Input.normalized {outer : Ctx} (input : Input outer) (environment : Env base outer)
    (normalizing : input.normalizing = true) :
    ENNReal.add (input.weights environment).1 (input.weights environment).2 = ENNReal.one := by
  cases input with
  | draw threshold => exact thresholdLaw_normalized _
  | leaf weight => exact Bool.noConfusion normalizing
  | boundary position =>
      change ENNReal.add (forcedWeights _).1 (forcedWeights _).2 = ENNReal.one
      cases boundaryTarget outer environment position
      · exact ENNReal.add_zero ENNReal.one
      · exact ENNReal.zero_add ENNReal.one

/-- The weights of consecutive inputs from an offset are theirs in an
environment. -/
@[trust_claim] def Matches {outer : Ctx} (weights : Weights ENNReal) (environment : Env base outer) :
    Nat → List (Input outer) → Prop
  | _, [] => True
  | offset, input :: rest =>
      weights offset = input.weights environment ∧ Matches weights environment (offset + 1) rest

@[trust_claim] theorem Matches.append {outer : Ctx} {weights : Weights ENNReal} {environment : Env base outer}
    (first second : List (Input outer)) (offset : Nat) :
    Matches weights environment offset (first ++ second) ↔
      Matches weights environment offset first ∧
        Matches weights environment (offset + first.length) second := by
  induction first generalizing offset with
  | nil => simp [Matches]
  | cons input rest induction =>
      rw [List.cons_append, List.length_cons,
        show offset + (rest.length + 1) = offset + 1 + rest.length by omega]
      simp only [Matches, induction, and_assoc]

/-- Inputs that each weigh one in total weigh one at every summed key. -/
@[trust_claim] theorem Matches.normalized {outer : Ctx} {weights : Weights ENNReal}
    {environment : Env base outer} :
    (inputs : List (Input outer)) → (offset : Nat) →
    Matches weights environment offset inputs →
    (∀ input, input ∈ inputs → input.normalizing = true) →
    ∀ key, key ∈ List.range' offset inputs.length →
      ENNReal.semiring.additive.add (weights key).1 (weights key).2 =
        ENNReal.semiring.multiplicative.one
  | [], _, _, _, key, member => by simp at member
  | input :: rest, offset, matching, normalizing, key, member => by
      rw [List.length_cons, List.range'_succ] at member
      rcases List.mem_cons.mp member with same | later
      · subst key
        rw [matching.1]
        exact input.normalized environment (normalizing input List.mem_cons_self)
      · exact Matches.normalized rest (offset + 1) matching.2
          (fun other inside => normalizing other (List.mem_cons_of_mem _ inside)) key later

namespace Weight

/-- The number of leaves, one circuit input each. -/
@[trust_claim] def width {context : Ctx} {weight : context ⊢ ℝ≥0} : Weight weight → Nat
  | .literal _ => 1
  | .parameter _ => 1
  | .ite _ high low => high.width + low.width

/-- The leaves' inputs, in order. -/
@[trust_claim] def inputs {context outer : Ctx} {weight : context ⊢ ℝ≥0} :
    Weight weight → Frame context outer → List (Input outer)
  | .literal given, _ => [.leaf (.inl given)]
  | .parameter bound, frame => [.leaf (.inr (frame.weight bound))]
  | .ite _ high low, frame => high.inputs frame ++ low.inputs frame

@[trust_claim] theorem inputs_length {context outer : Ctx} {weight : context ⊢ ℝ≥0}
    (expression : Weight weight) (frame : Frame context outer) :
    (expression.inputs frame).length = expression.width := by
  induction expression with
  | literal _ => rfl
  | parameter _ => rfl
  | ite _ high low highLength lowLength =>
      simp only [inputs, width, List.length_append, highLength, lowLength]

/-- Whether an assignment sets every leaf to its path condition. `active` is
the condition of the path that reached this subtree. -/
@[trust_claim] def run {context : Ctx} {weight : context ⊢ ℝ≥0} :
    Weight weight → Nat → Valuation context → (Nat → Bool) → Bool → Bool
  | .literal _, offset, _, assignment, active => assignment offset == active
  | .parameter _, offset, _, assignment, active => assignment offset == active
  | .ite condition high low, offset, valuation, assignment, active =>
      high.run offset valuation assignment (active && condition.eval valuation) &&
        low.run (offset + high.width) valuation assignment
          (active && !condition.eval valuation)

/-- A weight reads only its own inputs. -/
@[trust_claim] theorem run_congr {context : Ctx} {weight : context ⊢ ℝ≥0} (expression : Weight weight)
    (offset : Nat) (valuation : Valuation context) (first second : Nat → Bool)
    (agree : ∀ key, offset ≤ key → key < offset + expression.width → first key = second key)
    (active : Bool) :
    expression.run offset valuation first active =
      expression.run offset valuation second active := by
  induction expression generalizing offset active with
  | literal _ => simp only [run, agree offset (Nat.le_refl _) (by simp [width])]
  | parameter _ => simp only [run, agree offset (Nat.le_refl _) (by simp [width])]
  | ite condition high low highCongr lowCongr =>
      simp only [run, width] at agree ⊢
      rw [highCongr offset (fun key lower upper => agree key lower (by omega)),
        lowCongr (offset + high.width) (fun key lower upper => agree key (by omega) (by omega))]

end Weight

namespace Fragment

/-- The number of circuit inputs a fragment allocates. -/
@[trust_claim] def width {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)} :
    Fragment source → Nat
  | .ret _ => 0
  | .flip _ => 1
  | .bind first body => first.width + body.width
  | .score weight body => weight.width + body.width
  | .branch _ left right => left.width + right.width
  | .lift body => body.width

/-- The fragment's inputs, in the order it allocates them. -/
@[trust_claim] def inputs {context outer : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)} :
    Fragment source → Frame context outer → List (Input outer)
  | .ret _, _ => []
  | .flip (.literal given), _ => [.draw (.inl given)]
  | .flip (.parameter bound), frame => [.draw (.inr (frame.interval bound))]
  | .bind first body, frame => first.inputs frame ++ body.inputs frame.bool
  | .score weight body, frame => weight.inputs frame ++ body.inputs frame.unit
  | .branch _ left right, frame => left.inputs frame.unit ++ right.inputs frame.unit
  | .lift body, frame => body.inputs frame

@[trust_claim] theorem inputs_length {context outer : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    (fragment : Fragment source) (frame : Frame context outer) :
    (fragment.inputs frame).length = fragment.width := by
  induction fragment generalizing outer with
  | ret _ => rfl
  | flip threshold => cases threshold <;> rfl
  | bind first body firstLength bodyLength =>
      simp only [inputs, width, List.length_append, firstLength, bodyLength]
  | score weight body bodyLength =>
      simp only [inputs, width, List.length_append, weight.inputs_length, bodyLength]
  | branch _ left right leftLength rightLength =>
      simp only [inputs, width, List.length_append, leftLength, rightLength]
  | lift body bodyLength => exact bodyLength frame

/-- Probability fragments hold no score, so every input they allocate weighs
one in total. -/
@[trust_claim] theorem normalizing {context outer : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    (fragment : Fragment source) (probability : grade = .prob) (frame : Frame context outer) :
    ∀ input, input ∈ fragment.inputs frame → input.normalizing = true := by
  induction fragment generalizing outer with
  | ret _ => intro input member; simp [inputs] at member
  | flip threshold =>
      intro input member
      cases threshold <;> simp only [inputs, List.mem_singleton] at member <;> subst input <;> rfl
  | @bind _ left right _ _ first body firstNormal bodyNormal =>
      cases left <;> cases right
      all_goals try exact absurd probability (by decide)
      intro input member
      rcases List.mem_append.mp member with inFirst | inBody
      · exact firstNormal rfl frame input inFirst
      · exact bodyNormal rfl frame.bool input inBody
  | score _ _ _ => exact nomatch probability
  | branch _ left right leftNormal rightNormal =>
      intro input member
      rcases List.mem_append.mp member with inLeft | inRight
      · exact leftNormal rfl frame.unit input inLeft
      · exact rightNormal rfl frame.unit input inRight
  | lift _ _ => exact nomatch probability

/-- Read a fragment from an assignment of its inputs: whether every score leaf
takes its path condition, and the Boolean the fragment returns. Booleans bound
before the fragment come from the environment. -/
@[trust_claim] def run {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)} :
    Fragment source → Nat → Valuation context → (Nat → Bool) → Bool × Bool
  | .ret value, _, valuation, _ => (true, value.eval valuation)
  | .flip _, offset, _, assignment => (true, assignment offset)
  | .bind first body, offset, valuation, assignment =>
      let head := first.run offset valuation assignment
      let tail := body.run (offset + first.width) (valuation.bool head.2) assignment
      (head.1 && tail.1, tail.2)
  | .score weight body, offset, valuation, assignment =>
      let tail := body.run (offset + weight.width) valuation.unit assignment
      (weight.run offset valuation assignment true && tail.1, tail.2)
  | .branch condition left right, offset, valuation, assignment =>
      cond (condition.eval valuation)
        (left.run offset valuation.unit assignment)
        (right.run (offset + left.width) valuation.unit assignment)
  | .lift body, offset, valuation, assignment => body.run offset valuation assignment

/-- A fragment reads only its own inputs. -/
@[trust_claim] theorem run_congr {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    (fragment : Fragment source) (offset : Nat) (valuation : Valuation context)
    (first second : Nat → Bool)
    (agree : ∀ key, offset ≤ key → key < offset + fragment.width → first key = second key) :
    fragment.run offset valuation first = fragment.run offset valuation second := by
  induction fragment generalizing offset with
  | ret _ => rfl
  | flip _ => simp only [run, agree offset (Nat.le_refl _) (by simp [width])]
  | bind head body headCongr bodyCongr =>
      simp only [width] at agree
      simp only [run]
      rw [headCongr offset valuation (fun key lower upper => agree key lower (by omega))]
      rw [bodyCongr (offset + head.width) _ (fun key lower upper => agree key (by omega) (by omega))]
  | score weight body bodyCongr =>
      simp only [width] at agree
      simp only [run]
      rw [weight.run_congr offset valuation first second
          (fun key lower upper => agree key lower (by omega)),
        bodyCongr (offset + weight.width) _ (fun key lower upper => agree key (by omega) (by omega))]
  | branch condition left right leftCongr rightCongr =>
      simp only [width] at agree
      simp only [run]
      rw [leftCongr offset _ (fun key lower upper => agree key lower (by omega)),
        rightCongr (offset + left.width) _ (fun key lower upper => agree key (by omega) (by omega))]
  | lift body bodyCongr => exact bodyCongr offset valuation agree

/-- The integral of a payoff against the fragment, computed by its grammar. -/
@[trust_claim] noncomputable def integral {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)} :
    Fragment source → Env base context → (Bool → ENNReal) → ENNReal
  | .ret value, environment, payoff => payoff (value.eval (Valuation.of environment))
  | .flip threshold, environment, payoff =>
      ENNReal.add
        (ENNReal.mul (thresholdLaw (threshold.value environment) (Set.singleton false))
          (payoff false))
        (ENNReal.mul (thresholdLaw (threshold.value environment) (Set.singleton true))
          (payoff true))
  | .bind first body, environment, payoff =>
      first.integral environment (fun value => body.integral (value, environment) payoff)
  | .score weight body, environment, payoff =>
      ENNReal.mul (ENNReal.finite (weight.value environment))
        (body.integral ((), environment) payoff)
  | .branch condition left right, environment, payoff =>
      cond (condition.eval (Valuation.of environment))
        (left.integral ((), environment) payoff) (right.integral ((), environment) payoff)
  | .lift body, environment, payoff => body.integral environment payoff

end Fragment

/-- A sum of a constant over inputs that each weigh one is the constant. -/
private theorem orderedSum_constant (weights : Weights ENNReal) (order : List Nat)
    (nodup : order.Nodup)
    (normalized : ∀ key, key ∈ order →
      ENNReal.semiring.additive.add (weights key).1 (weights key).2 =
        ENNReal.semiring.multiplicative.one)
    (assignment : Nat → Bool) (value : ENNReal) :
    orderedSum ENNReal.semiring weights order assignment (fun _ => value) = value :=
  orderedSum_normalized ENNReal.semiring weights order nodup normalized assignment
    (fun _ => value) (fun _ _ _ _ => rfl)

/-- An assignment the sum over a range reaches agrees below the range. -/
private theorem below_range {offset width : Nat} {input assignment : Nat → Bool}
    (reachable : ∀ key, key ∉ List.range' offset width → input key = assignment key)
    (key : Nat) (below : key < offset) : input key = assignment key :=
  reachable key (fun member => by
    rw [List.mem_range'_1] at member
    omega)

/-- Summing a weight's leaves against their path conditions gives the weight
on an active path and one elsewhere. -/
@[trust_claim] theorem Weight.sum {context outer : Ctx} {weight : context ⊢ ℝ≥0}
    (expression : Weight weight) (frame : Frame context outer) (weights : Weights ENNReal)
    (offset : Nat) (environment : Env base context)
    (matching : Matches weights (frame.restrict environment) offset (expression.inputs frame))
    (assignment : Nat → Bool) (active : Bool) (value : ENNReal) :
    orderedSum ENNReal.semiring weights (List.range' offset expression.width) assignment
        (fun input => cond (expression.run offset (Valuation.of environment) input active) value
          ENNReal.zero) =
      cond active (ENNReal.mul (ENNReal.finite (expression.value environment)) value) value := by
  induction expression generalizing offset assignment active value with
  | literal given =>
      simp only [inputs, Matches] at matching
      simp only [width, List.range'_one, orderedSum, matching.1, Input.weights, Sum.elim_inl,
        run, assign, ↓reduceIte, Weight.value]
      cases active <;> simp [ENNReal.one_mul, ENNReal.mul_zero,
        ENNReal.add_zero, ENNReal.zero_add]
  | parameter bound =>
      simp only [inputs, Matches] at matching
      simp only [width, List.range'_one, orderedSum, matching.1, Input.weights, Sum.elim_inr,
        frame.weight_get, run, assign, ↓reduceIte, Weight.value]
      cases active <;> simp [ENNReal.one_mul, ENNReal.mul_zero,
        ENNReal.add_zero, ENNReal.zero_add]
  | ite condition high low highSum lowSum =>
      simp only [inputs] at matching
      rw [Matches.append, high.inputs_length] at matching
      let highActive := active && condition.eval (Valuation.of environment)
      let lowActive := active && !condition.eval (Valuation.of environment)
      have inner : ∀ first : Nat → Bool,
          orderedSum ENNReal.semiring weights (List.range' (offset + high.width) low.width)
              first (fun input =>
                cond ((Weight.ite condition high low).run offset (Valuation.of environment) input active)
                  value ENNReal.zero) =
            cond (high.run offset (Valuation.of environment) first highActive)
              (cond lowActive (ENNReal.mul (ENNReal.finite (low.value environment)) value) value)
              ENNReal.zero := by
        intro first
        rw [orderedSum_congr_outside ENNReal.semiring weights _ first _
            (fun input => cond (high.run offset (Valuation.of environment) first highActive)
              (cond (low.run (offset + high.width) (Valuation.of environment) input lowActive) value
                ENNReal.zero) ENNReal.zero)
            (fun input reachable => by
              simp only [run]
              rw [high.run_congr offset (Valuation.of environment) input first
                (fun key _ upper => below_range reachable key upper)]
              cases high.run offset (Valuation.of environment) first highActive <;> rfl)]
        cases high.run offset (Valuation.of environment) first highActive
        · exact orderedSum_zero ENNReal.semiring weights _ first
        · exact lowSum (offset + high.width) matching.2 first lowActive value
      change orderedSum ENNReal.semiring weights
        (List.range' offset (high.width + low.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner,
        highSum offset matching.1 assignment highActive]
      cases active <;> cases selected : condition.eval (Valuation.of environment) <;>
        simp [highActive, lowActive, Weight.value, selected]

/-- The fragment's finite sum: summing its inputs against the indicator of its
guard, weighted by the payoff at its return, gives its integral. -/
@[trust_claim] theorem Fragment.sum {context outer : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    (fragment : Fragment source) (frame : Frame context outer) (weights : Weights ENNReal)
    (offset : Nat) (environment : Env base context)
    (matching : Matches weights (frame.restrict environment) offset (fragment.inputs frame))
    (assignment : Nat → Bool) (payoff : Bool → ENNReal) :
    orderedSum ENNReal.semiring weights (List.range' offset fragment.width) assignment
        (fun input => cond (fragment.run offset (Valuation.of environment) input).1
          (payoff (fragment.run offset (Valuation.of environment) input).2) ENNReal.zero) =
      fragment.integral environment payoff := by
  induction fragment generalizing outer offset assignment payoff with
  | ret value => rfl
  | flip threshold =>
      cases threshold <;> simp only [inputs, Matches] at matching <;>
        simp only [width, List.range'_one, orderedSum, matching.1, Input.weights, Sum.elim_inl,
          Sum.elim_inr, frame.interval_get, run, assign, ↓reduceIte, integral,
          Threshold.value] <;> rfl
  | bind first body firstSum bodySum =>
      simp only [inputs] at matching
      rw [Matches.append, first.inputs_length frame] at matching
      have inner : ∀ head : Nat → Bool,
          orderedSum ENNReal.semiring weights (List.range' (offset + first.width) body.width)
              head (fun input =>
                cond ((Fragment.bind first body).run offset (Valuation.of environment) input).1
                  (payoff ((Fragment.bind first body).run offset (Valuation.of environment) input).2)
                  ENNReal.zero) =
            cond (first.run offset (Valuation.of environment) head).1
              (body.integral ((first.run offset (Valuation.of environment) head).2, environment) payoff)
              ENNReal.zero := by
        intro head
        rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
            (fun input => cond (first.run offset (Valuation.of environment) head).1
              (cond (body.run (offset + first.width)
                  (Valuation.of ((first.run offset (Valuation.of environment) head).2,
                    environment)) input).1
                (payoff (body.run (offset + first.width)
                  (Valuation.of ((first.run offset (Valuation.of environment) head).2,
                    environment)) input).2)
                ENNReal.zero) ENNReal.zero)
            (fun input reachable => by
              simp only [run, Valuation.of_bool]
              rw [first.run_congr offset (Valuation.of environment) input head
                (fun key _ upper => below_range reachable key upper)]
              cases (first.run offset (Valuation.of environment) head).1 <;> rfl)]
        cases (first.run offset (Valuation.of environment) head).1
        · exact orderedSum_zero ENNReal.semiring weights _ head
        · exact bodySum frame.bool (offset + first.width)
            ((first.run offset (Valuation.of environment) head).2, environment) matching.2 head payoff
      change orderedSum ENNReal.semiring weights
        (List.range' offset (first.width + body.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
      exact firstSum frame offset environment matching.1 assignment
        (fun value => body.integral (value, environment) payoff)
  | score weight body bodySum =>
      simp only [inputs] at matching
      rw [Matches.append, weight.inputs_length frame] at matching
      have inner : ∀ head : Nat → Bool,
          orderedSum ENNReal.semiring weights (List.range' (offset + weight.width) body.width)
              head (fun input =>
                cond ((Fragment.score weight body).run offset (Valuation.of environment) input).1
                  (payoff ((Fragment.score weight body).run offset (Valuation.of environment) input).2)
                  ENNReal.zero) =
            cond (weight.run offset (Valuation.of environment) head true)
              (body.integral ((), environment) payoff) ENNReal.zero := by
        intro head
        rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
            (fun input => cond (weight.run offset (Valuation.of environment) head true)
              (cond (body.run (offset + weight.width) (Valuation.of environment).unit input).1
                (payoff (body.run (offset + weight.width) (Valuation.of environment).unit input).2)
                ENNReal.zero) ENNReal.zero)
            (fun input reachable => by
              simp only [run]
              rw [weight.run_congr offset (Valuation.of environment) input head
                (fun key _ upper => below_range reachable key upper)]
              cases weight.run offset (Valuation.of environment) head true <;> rfl)]
        cases weight.run offset (Valuation.of environment) head true
        · exact orderedSum_zero ENNReal.semiring weights _ head
        · have tailSum := bodySum frame.unit (offset + weight.width) ((), environment) matching.2
            head payoff
          rwa [Valuation.of_unit] at tailSum
      change orderedSum ENNReal.semiring weights
        (List.range' offset (weight.width + body.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner,
        weight.sum frame weights offset environment matching.1 assignment true]
      rfl
  | branch condition left right leftSum rightSum =>
      simp only [inputs] at matching
      rw [Matches.append, left.inputs_length frame.unit] at matching
      change orderedSum ENNReal.semiring weights
        (List.range' offset (left.width + right.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append]
      cases selected : condition.eval (Valuation.of environment)
      · have inner : ∀ head : Nat → Bool,
            orderedSum ENNReal.semiring weights (List.range' (offset + left.width) right.width)
                head (fun input =>
                  cond ((Fragment.branch condition left right).run offset (Valuation.of environment) input).1
                    (payoff ((Fragment.branch condition left right).run offset (Valuation.of environment)
                      input).2) ENNReal.zero) =
              right.integral ((), environment) payoff := by
          intro head
          simp only [run, selected, Bool.cond_false]
          have tailSum := rightSum frame.unit (offset + left.width) ((), environment) matching.2
            head payoff
          rwa [Valuation.of_unit] at tailSum
        rw [orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
        simp only [integral, selected, Bool.cond_false]
        apply orderedSum_constant weights _ List.nodup_range'
        have normal := Matches.normalized (left.inputs frame.unit) offset matching.1
          (left.normalizing rfl frame.unit)
        rwa [left.inputs_length frame.unit] at normal
      · have inner : ∀ head : Nat → Bool,
            orderedSum ENNReal.semiring weights (List.range' (offset + left.width) right.width)
                head (fun input =>
                  cond ((Fragment.branch condition left right).run offset (Valuation.of environment) input).1
                    (payoff ((Fragment.branch condition left right).run offset (Valuation.of environment)
                      input).2) ENNReal.zero) =
              cond (left.run offset (Valuation.of environment).unit head).1
                (payoff (left.run offset (Valuation.of environment).unit head).2) ENNReal.zero := by
          intro head
          rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
              (fun _ => cond (left.run offset (Valuation.of environment).unit head).1
                (payoff (left.run offset (Valuation.of environment).unit head).2) ENNReal.zero)
              (fun input reachable => by
                simp only [run, selected, Bool.cond_true]
                rw [left.run_congr offset _ input head
                  (fun key _ upper => below_range reachable key upper)])]
          apply orderedSum_constant weights _ List.nodup_range'
          have normal := Matches.normalized (right.inputs frame.unit) (offset + left.width)
            matching.2 (right.normalizing rfl frame.unit)
          rwa [right.inputs_length frame.unit] at normal
        rw [orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
        simp only [integral, selected, Bool.cond_true]
        have headSum := leftSum frame.unit offset ((), environment) matching.1 assignment payoff
        rwa [Valuation.of_unit] at headSum
  | lift body bodySum => exact bodySum frame offset environment matching assignment payoff

end RePPL.Ag.Reflection.Discrete
