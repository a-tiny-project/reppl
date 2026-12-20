module
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind

public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope
public import RePPL.Inference.ADEV.Rules.Envelope
public import Probability.Analysis.Gaussian.Dominator
meta import Trust.Claim

@[expose] public section

/-! # Lane envelopes

A reparameterized reading reads the draw's lanes `w_d = μ_d + exp ρ_d · ε_d`,
and each lane is linear in its own noise. Along a related curve of parameters,
near zero, a lane's mean and log scale move as `Moves` says, within reach of
their jets and by at most the step's size times a rate. So the lane stays within
`a + b |ε_d|`, and it moves by at most `|step| · (a' + b' |ε_d|)`, where
`a, b, a', b'` read the jets alone (`laneAffine_moves`). A product of two such
bounds is a multiple of `1 + ε_d²` (`linear_mul_linear_le`), and the weight
bounds that (`lane_weight`).

Envelopes add (`QuadraticEnvelope.plus`, `QuadraticEnvelope.listSum`), scale
(`QuadraticEnvelope.scale`, `QuadraticEnvelope.scaleRight`), negate and
subtract (`QuadraticEnvelope.negate`, `QuadraticEnvelope.minus`). A constant has
one (`QuadraticEnvelope.constant`), and a map that moves by at most its
argument's move keeps one (`QuadraticEnvelope.lipschitz`). A lane, a lane's log
scale and a lane's square have envelopes along parameters read with related
jets (`QuadraticEnvelope.lane`, `QuadraticEnvelope.logScale`,
`QuadraticEnvelope.laneSquare`), so the sum of the reparameterized draw's
squares has one (`QuadraticEnvelope.squares`).
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes

open RePPL.Distributions RePPL.Distributions.DiagonalNormal
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Meaning.Measurable
open Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Rules.Envelope RePPL.Inference.ADEV.Rules
open Probability.Analysis.Real
open Probability.Analysis (exp exp_monotone exp_positive)
open Probability.Analysis.Gaussian (abs_exp_sub_le)

variable {D : Nat}

/-! ### Finite sums -/

/-- A finite sum is monotone in the terms its keys read. -/
private theorem listSum_le_of_mem {ι : Type} {left right : ι → selection.Carrier} :
    (keys : List ι) →
      (∀ key, key ∈ keys → le (left key) (right key)) →
      le (additiveLaws.listSum (keys.map left)) (additiveLaws.listSum (keys.map right))
  | [], _ => le_refl zero
  | key :: keys, below =>
      add_le_add (below key (List.mem_cons.mpr (Or.inl rfl)))
        (listSum_le_of_mem keys fun other member => below other (List.mem_cons.mpr (Or.inr member)))

/-- A nonnegative term is at most a finite sum of nonnegative terms that holds
it. -/
private theorem le_listSum_of_mem {ι : Type} {values : ι → selection.Carrier}
    (nonnegative : ∀ key, le zero (values key)) {key : ι} :
    (keys : List ι) → key ∈ keys → le (values key) (additiveLaws.listSum (keys.map values))
  | [], member => nomatch member
  | other :: keys, member => by
      have restNonnegative : le zero (additiveLaws.listSum (keys.map values)) := by
        have bound := listSum_le_of_mem (left := fun _ => zero) (right := values) keys fun key _ =>
          nonnegative key
        rwa [additiveLaws.listSum_map_zero] at bound
      have headNonnegative := nonnegative other
      show le (values key) (add (values other) (additiveLaws.listSum (keys.map values)))
      rcases List.mem_cons.mp member with same | member
      · rw [same]
        real_grind
      · have rest := le_listSum_of_mem nonnegative keys member
        real_grind

/-! ### The weight over one lane -/

/-- A lane's `1 + ε_d²` is at most the weight. -/
theorem lane_weight (noise : Law.Draw D) (index : Shape.Index [D]) :
    le (add one (mul (noise index).val (noise index).val)) (Envelope.weight noise) :=
  add_le_add (le_refl one)
    (le_listSum_of_mem (fun key => mul_self_nonnegative (noise key).val) (Shape.enumerate [D])
      (Shape.mem_enumerate [D] index))

/-- A product of two bounds linear in a noise's size is at most the product of
their coefficient sums times `1 + ε²`, since `|ε| ≤ 1 + ε²`. -/
theorem linear_mul_linear_le (noise : selection.Carrier)
    {first second third fourth : selection.Carrier} (firstNonnegative : le zero first)
    (secondNonnegative : le zero second) (thirdNonnegative : le zero third)
    (fourthNonnegative : le zero fourth) :
    le (mul (add first (mul second (abs noise))) (add third (mul fourth (abs noise))))
      (mul (mul (add first second) (add third fourth)) (add one (mul noise noise))) := by
  have square : mul noise noise = mul (abs noise) (abs noise) := by
    rw [← abs_mul, abs_of_nonnegative (mul_self_nonnegative noise)]
  rw [square]
  have size := abs_nonnegative noise
  have outer := mul_nonnegative secondNonnegative fourthNonnegative
  have inner := mul_nonnegative (mul_nonnegative firstNonnegative thirdNonnegative)
    (mul_self_nonnegative (abs noise))
  have shifted : le zero (add (mul (sub (abs noise) one) (sub (abs noise) one)) (abs noise)) :=
    add_nonnegative (mul_self_nonnegative _) size
  have cross := mul_nonnegative
    (add_nonnegative (mul_nonnegative firstNonnegative fourthNonnegative)
      (mul_nonnegative secondNonnegative thirdNonnegative))
    shifted
  real_grind

/-- The weight is at least one. -/
theorem one_le_weight (noise : Law.Draw D) : le one (Envelope.weight noise) := by
  have squares := Envelope.squareSum_nonnegative noise
  show le one (add one (Law.squareSum noise))
  real_grind

/-- A nonnegative number is at most itself times the weight. -/
theorem le_mul_weight {value : selection.Carrier} (nonnegative : le zero value)
    (noise : Law.Draw D) : le value (mul value (Envelope.weight noise)) := by
  have scaled := mul_le_mul_nonnegative_left (one_le_weight noise) nonnegative
  rwa [mul_one] at scaled

/-- A bound linear in a noise's size is at most its coefficient sum times
`1 + ε²`, since `|ε| ≤ 1 + ε²`. -/
theorem linear_le (noise : selection.Carrier) {first second : selection.Carrier}
    (firstNonnegative : le zero first) (secondNonnegative : le zero second) :
    le (add first (mul second (abs noise)))
      (mul (add first second) (add one (mul noise noise))) := by
  have square : mul noise noise = mul (abs noise) (abs noise) := by
    rw [← abs_mul, abs_of_nonnegative (mul_self_nonnegative noise)]
  rw [square]
  have size := abs_nonnegative noise
  have inner := mul_nonnegative firstNonnegative (mul_self_nonnegative (abs noise))
  have shifted : le zero (add (mul (sub (abs noise) one) (sub (abs noise) one)) (abs noise)) :=
    add_nonnegative (mul_self_nonnegative _) size
  have cross := mul_nonnegative secondNonnegative shifted
  real_grind

/-! ### Envelopes add and scale -/

namespace QuadraticEnvelope

variable {context : Ctx} {domain : Env base context → Prop}

/-- The zero reading has the zero envelope. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.vanish :
    Envelope.QuadraticEnvelope (D := D) context domain (fun _ _ => zero) (fun _ => zero)
      (fun _ => zero) where
  size_le _ _ := by
    rw [abs_zero, zero_mul]
    exact le_refl zero
  slope_nonnegative _ := le_refl zero
  near _ _ _ _ := NearZeroOn.of_forall fun _ _ => by
    rw [sub_self, abs_zero, zero_mul, mul_zero]
    exact le_refl zero

/-- Envelopes of two readings add to an envelope of their sum. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.plus
    {left right : Env base context → Law.Draw D → selection.Carrier}
    {leftSize rightSize : Env base context → selection.Carrier}
    {leftSlope rightSlope : Env base (dualCtx context) → selection.Carrier}
    (first : Envelope.QuadraticEnvelope context domain left leftSize leftSlope)
    (second : Envelope.QuadraticEnvelope context domain right rightSize rightSlope) :
    Envelope.QuadraticEnvelope context domain
      (fun input noise => add (left input noise) (right input noise))
      (fun input => add (leftSize input) (rightSize input))
      (fun dualInput => add (leftSlope dualInput) (rightSlope dualInput)) where
  size_le input noise := by
    rw [add_mul]
    exact le_trans (abs_add_le (left input noise) (right input noise))
      (add_le_add (first.size_le input noise) (second.size_le input noise))
  slope_nonnegative dualInput := add_nonnegative (first.slope_nonnegative dualInput)
    (second.slope_nonnegative dualInput)
  near curve dualInput related inside :=
    ((first.near curve dualInput related inside).and
        (second.near curve dualInput related inside)).mono
      fun step bounds noise => by
        have split : sub (add (left (curve step) noise) (right (curve step) noise))
              (add (left (curve zero) noise) (right (curve zero) noise)) =
            add (sub (left (curve step) noise) (left (curve zero) noise))
              (sub (right (curve step) noise) (right (curve zero) noise)) := by real_grind
        rw [split, add_mul, mul_add]
        exact le_trans (abs_add_le _ _) (add_le_add (bounds.1 noise) (bounds.2 noise))

/-- Envelopes over finitely many keys add to an envelope of the readings' sum. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.listSum {ι : Type}
    {reading : ι → Env base context → Law.Draw D → selection.Carrier}
    {size : ι → Env base context → selection.Carrier}
    {slope : ι → Env base (dualCtx context) → selection.Carrier}
    (envelopes : ∀ key,
      Envelope.QuadraticEnvelope context domain (reading key) (size key) (slope key)) :
    (keys : List ι) →
      Envelope.QuadraticEnvelope context domain
        (fun input noise => additiveLaws.listSum (keys.map fun key => reading key input noise))
        (fun input => additiveLaws.listSum (keys.map fun key => size key input))
        (fun dualInput => additiveLaws.listSum (keys.map fun key => slope key dualInput))
  | [] => Envelope.QuadraticEnvelope.vanish
  | key :: keys => (envelopes key).plus (listSum envelopes keys)

/-- An envelope scales with its reading: a constant factor scales both bounds
by its size. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.scale
    (factor : selection.Carrier) {reading : Env base context → Law.Draw D → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : Envelope.QuadraticEnvelope context domain reading size slope) :
    Envelope.QuadraticEnvelope context domain (fun input noise => mul factor (reading input noise))
      (fun input => mul (abs factor) (size input))
      (fun dualInput => mul (abs factor) (slope dualInput)) where
  size_le input noise := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_nonnegative_left (envelope.size_le input noise) (abs_nonnegative factor)
  slope_nonnegative dualInput := mul_nonnegative (abs_nonnegative factor)
    (envelope.slope_nonnegative dualInput)
  near curve dualInput related inside :=
    (envelope.near curve dualInput related inside).mono fun step bound noise => by
      rw [← mul_sub, abs_mul]
      have scaled := mul_le_mul_nonnegative_left (bound noise) (abs_nonnegative factor)
      have same : mul (abs factor)
            (mul (abs step) (mul (slope dualInput) (Envelope.weight noise))) =
          mul (abs step) (mul (mul (abs factor) (slope dualInput)) (Envelope.weight noise)) := by
        real_grind
      rw [← same]
      exact scaled

/-- An envelope scales with its reading on the right, as `scale` does on the
left. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.scaleRight
    (factor : selection.Carrier) {reading : Env base context → Law.Draw D → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : Envelope.QuadraticEnvelope context domain reading size slope) :
    Envelope.QuadraticEnvelope context domain (fun input noise => mul (reading input noise) factor)
      (fun input => mul (abs factor) (size input))
      (fun dualInput => mul (abs factor) (slope dualInput)) :=
  (envelope.scale factor).congr fun _ _ => mul_comm _ _

/-- A constant reading has its size as its envelope and no slope. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.constant
    (value : selection.Carrier) :
    Envelope.QuadraticEnvelope (D := D) context domain (fun _ _ => value) (fun _ => abs value)
      (fun _ => zero) where
  size_le _ noise := le_mul_weight (abs_nonnegative value) noise
  slope_nonnegative _ := le_refl zero
  near _ _ _ _ := NearZeroOn.of_forall fun _ _ => by
    rw [sub_self, abs_zero, zero_mul, mul_zero]
    exact le_refl zero

/-- An envelope bounds the negated reading. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.negate
    {reading : Env base context → Law.Draw D → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : Envelope.QuadraticEnvelope context domain reading size slope) :
    Envelope.QuadraticEnvelope context domain (fun input noise => neg (reading input noise)) size
      slope where
  size_le input noise := by
    rw [abs_neg]
    exact envelope.size_le input noise
  slope_nonnegative := envelope.slope_nonnegative
  near curve dualInput related inside :=
    (envelope.near curve dualInput related inside).mono fun step bound noise => by
      have flipped : sub (neg (reading (curve step) noise)) (neg (reading (curve zero) noise)) =
          neg (sub (reading (curve step) noise) (reading (curve zero) noise)) := by real_grind
      rw [flipped, abs_neg]
      exact bound noise

/-- Envelopes of two readings add to an envelope of their difference. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.minus
    {left right : Env base context → Law.Draw D → selection.Carrier}
    {leftSize rightSize : Env base context → selection.Carrier}
    {leftSlope rightSlope : Env base (dualCtx context) → selection.Carrier}
    (first : Envelope.QuadraticEnvelope context domain left leftSize leftSlope)
    (second : Envelope.QuadraticEnvelope context domain right rightSize rightSlope) :
    Envelope.QuadraticEnvelope context domain
      (fun input noise => sub (left input noise) (right input noise))
      (fun input => add (leftSize input) (rightSize input))
      (fun dualInput => add (leftSlope dualInput) (rightSlope dualInput)) :=
  (first.plus second.negate).congr fun input noise => by
    show sub (left input noise) (right input noise) =
      add (left input noise) (neg (right input noise))
    real_grind

/-- A map that moves by at most its argument's move, and stays within an offset
of its argument's size, keeps an envelope: the offset joins the size, and the
slope stays. -/
theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.lipschitz
    (map : selection.Carrier → selection.Carrier) {offset : selection.Carrier}
    (offsetNonnegative : le zero offset)
    (sized : ∀ value, le (abs (map value)) (add offset (abs value)))
    (moves : ∀ first second, le (abs (sub (map first) (map second))) (abs (sub first second)))
    {reading : Env base context → Law.Draw D → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : Envelope.QuadraticEnvelope context domain reading size slope) :
    Envelope.QuadraticEnvelope context domain (fun input noise => map (reading input noise))
      (fun input => add offset (size input)) slope where
  size_le input noise := by
    rw [add_mul]
    exact le_trans (sized _)
      (add_le_add (le_mul_weight offsetNonnegative noise) (envelope.size_le input noise))
  slope_nonnegative := envelope.slope_nonnegative
  near curve dualInput related inside :=
    (envelope.near curve dualInput related inside).mono fun _ bound noise =>
      le_trans (moves _ _) (bound noise)

end QuadraticEnvelope

/-! ### Lanes along related parameters -/

/-- Parameters read at every environment and jets read at every dual
environment, related along every related curve that stays in a domain near
zero. -/
structure ParameterReading (D : Nat) (context : Ctx) (domain : Env base context → Prop) where
  parameter : Env base context → Law.Parameter D
  jets : Env base (dualCtx context) → (RePPL.Inference.ADEV.Distributions.DiagonalNormal.ParameterJets D).denote base
  related : AlongRelated context domain fun curve dualInput =>
    Related .two (Code.parameterType D) (fun step => parameter (curve step)) (jets dualInput)

/-- How far a real curve with jet `(x₀, x')` reaches near zero, as `Moves`
bounds it: `|x₀| + |x'| + 1`. -/
noncomputable def jetReach (jet : (dualTy (.real .all)).denote base) : selection.Carrier :=
  add (abs jet.1.val) (add (abs jet.2.val) one)

/-- How fast a real curve with jet `(x₀, x')` moves near zero, as `Moves` bounds
it: `|x'| + 1`. -/
noncomputable def jetRate (jet : (dualTy (.real .all)).denote base) : selection.Carrier :=
  add (abs jet.2.val) one

/-- How far the scale `exp ρ` of a log scale with jet `jet` reaches near zero. -/
noncomputable def scaleReach (jet : (dualTy (.real .all)).denote base) : selection.Carrier :=
  exp (jetReach jet)

/-- How fast the scale `exp ρ` of a log scale with jet `jet` moves near zero. -/
noncomputable def scaleRate (jet : (dualTy (.real .all)).denote base) : selection.Carrier :=
  mul (jetRate jet) (add (scaleReach jet) (scaleReach jet))

theorem jetReach_nonnegative (jet : (dualTy (.real .all)).denote base) :
    le zero (jetReach jet) := by
  have first := abs_nonnegative jet.1.val
  have second := abs_nonnegative jet.2.val
  have unit := le_of_lt one_positive
  show le zero (add (abs jet.1.val) (add (abs jet.2.val) one))
  real_grind

theorem jetRate_nonnegative (jet : (dualTy (.real .all)).denote base) : le zero (jetRate jet) := by
  have second := abs_nonnegative jet.2.val
  have unit := le_of_lt one_positive
  show le zero (add (abs jet.2.val) one)
  real_grind

theorem scaleReach_nonnegative (jet : (dualTy (.real .all)).denote base) :
    le zero (scaleReach jet) :=
  le_of_lt (exp_positive _)

theorem scaleRate_nonnegative (jet : (dualTy (.real .all)).denote base) : le zero (scaleRate jet) :=
  mul_nonnegative (jetRate_nonnegative jet)
    (add_nonnegative (scaleReach_nonnegative jet) (scaleReach_nonnegative jet))

/-- At a step where a lane's mean and log scale move as `Moves` says, the
reparameterized lane `μ + exp ρ · ε` is within `jetReach m + scaleReach r · |ε|`,
and its increment is within `|step| · (jetRate m + scaleRate r · |ε|)`. -/
theorem laneAffine_moves {mean scale : selection.Carrier → selection.Carrier}
    {meanJet scaleJet : (dualTy (.real .all)).denote base}
    (scaleStart : scale zero = scaleJet.1.val) {step : selection.Carrier}
    (meanMoves : Moves mean (meanJet.1.val, meanJet.2.val) step)
    (scaleMoves : Moves scale (scaleJet.1.val, scaleJet.2.val) step) (noise : selection.Carrier) :
    le (abs (Law.laneAffine (mean step) (scale step) noise))
        (add (jetReach meanJet) (mul (scaleReach scaleJet) (abs noise))) ∧
      le
        (abs (sub (Law.laneAffine (mean step) (scale step) noise)
          (Law.laneAffine (mean zero) (scale zero) noise)))
        (mul (abs step) (add (jetRate meanJet) (mul (scaleRate scaleJet) (abs noise)))) := by
  have meanReach : le (abs (mean step)) (jetReach meanJet) := meanMoves.1
  have meanStep : le (abs (sub (mean step) (mean zero))) (mul (abs step) (jetRate meanJet)) :=
    meanMoves.2
  have scaleReachAt : le (abs (scale step)) (jetReach scaleJet) := scaleMoves.1
  have scaleStep : le (abs (sub (scale step) (scale zero))) (mul (abs step) (jetRate scaleJet)) :=
    scaleMoves.2
  have expBelow : le (exp (scale step)) (scaleReach scaleJet) :=
    exp_monotone (le_trans (le_abs (scale step)) scaleReachAt)
  have startBelow : le (exp (scale zero)) (scaleReach scaleJet) := by
    refine exp_monotone (le_trans (le_abs (scale zero)) ?_)
    rw [scaleStart]
    have second := abs_nonnegative scaleJet.2.val
    have unit := le_of_lt one_positive
    show le (abs scaleJet.1.val) (add (abs scaleJet.1.val) (add (abs scaleJet.2.val) one))
    real_grind
  have noiseSize := abs_nonnegative noise
  have expNonnegative := le_of_lt (exp_positive (scale step))
  refine ⟨?_, ?_⟩
  · have triangle := abs_add_le (mean step) (mul (exp (scale step)) noise)
    rw [abs_mul, abs_of_nonnegative expNonnegative] at triangle
    exact le_trans triangle (add_le_add meanReach (mul_le_mul_nonnegative_right expBelow noiseSize))
  · have difference : sub (Law.laneAffine (mean step) (scale step) noise)
          (Law.laneAffine (mean zero) (scale zero) noise) =
        add (sub (mean step) (mean zero))
          (mul (sub (exp (scale step)) (exp (scale zero))) noise) := by
      unfold Law.laneAffine
      real_grind
    rw [difference]
    have triangle := abs_add_le (sub (mean step) (mean zero))
      (mul (sub (exp (scale step)) (exp (scale zero))) noise)
    rw [abs_mul] at triangle
    have sumNonnegative : le zero (add (exp (scale zero)) (exp (scale step))) :=
      add_nonnegative (le_of_lt (exp_positive _)) expNonnegative
    have scaleIncrement : le (abs (sub (exp (scale step)) (exp (scale zero))))
        (mul (abs step) (scaleRate scaleJet)) := by
      have chained := le_trans (abs_exp_sub_le (scale zero) (scale step))
        (le_trans (mul_le_mul_nonnegative_right scaleStep sumNonnegative)
          (mul_le_mul_nonnegative_left (add_le_add startBelow expBelow)
            (mul_nonnegative (abs_nonnegative step) (jetRate_nonnegative scaleJet))))
      exact le_trans chained (le_of_equal (mul_assoc _ _ _))
    have total := le_trans triangle
      (add_le_add meanStep (mul_le_mul_nonnegative_right scaleIncrement noiseSize))
    have same : add (mul (abs step) (jetRate meanJet))
          (mul (mul (abs step) (scaleRate scaleJet)) (abs noise)) =
        mul (abs step) (add (jetRate meanJet) (mul (scaleRate scaleJet) (abs noise))) := by
      rw [mul_add, mul_assoc]
    rw [same] at total
    exact total

/-- The slope of a lane's square along a curve with mean jet `m` and log-scale
jet `r`. -/
noncomputable def laneSlope (meanJet scaleJet : (dualTy (.real .all)).denote base) :
    selection.Carrier :=
  mul (add (jetRate meanJet) (scaleRate scaleJet))
    (add (add (jetReach meanJet) (jetReach meanJet))
      (add (scaleReach scaleJet) (scaleReach scaleJet)))

theorem laneSlope_nonnegative (meanJet scaleJet : (dualTy (.real .all)).denote base) :
    le zero (laneSlope meanJet scaleJet) :=
  mul_nonnegative (add_nonnegative (jetRate_nonnegative meanJet) (scaleRate_nonnegative scaleJet))
    (add_nonnegative (add_nonnegative (jetReach_nonnegative meanJet) (jetReach_nonnegative meanJet))
      (add_nonnegative (scaleReach_nonnegative scaleJet) (scaleReach_nonnegative scaleJet)))

/-- At a step where a lane's mean and log scale move as `Moves` says, there and
at zero, the lane's square moves by at most `|step| · laneSlope m r · (1 + ε²)`:
the increment of a square is the increment times the sum, and both are linear in
`|ε|`. -/
theorem laneSquare_moves {mean scale : selection.Carrier → selection.Carrier}
    {meanJet scaleJet : (dualTy (.real .all)).denote base}
    (scaleStart : scale zero = scaleJet.1.val) {step : selection.Carrier}
    (meanMoves : Moves mean (meanJet.1.val, meanJet.2.val) step)
    (scaleMoves : Moves scale (scaleJet.1.val, scaleJet.2.val) step)
    (meanAtZero : Moves mean (meanJet.1.val, meanJet.2.val) zero)
    (scaleAtZero : Moves scale (scaleJet.1.val, scaleJet.2.val) zero) (noise : selection.Carrier) :
    le
      (abs (sub
        (mul (Law.laneAffine (mean step) (scale step) noise)
          (Law.laneAffine (mean step) (scale step) noise))
        (mul (Law.laneAffine (mean zero) (scale zero) noise)
          (Law.laneAffine (mean zero) (scale zero) noise))))
      (mul (abs step) (mul (laneSlope meanJet scaleJet) (add one (mul noise noise)))) := by
  obtain ⟨nowBound, increment⟩ := laneAffine_moves scaleStart meanMoves scaleMoves noise
  have beforeBound := (laneAffine_moves scaleStart meanAtZero scaleAtZero noise).1
  generalize Law.laneAffine (mean step) (scale step) noise = now at nowBound increment ⊢
  generalize Law.laneAffine (mean zero) (scale zero) noise = before at beforeBound increment ⊢
  have factor : sub (mul now now) (mul before before) = mul (sub now before) (add now before) := by
    real_grind
  have sumBound : le (abs (add now before))
      (add (add (jetReach meanJet) (jetReach meanJet))
        (mul (add (scaleReach scaleJet) (scaleReach scaleJet)) (abs noise))) := by
    have triangle := abs_add_le now before
    real_grind
  rw [factor]
  have linear := linear_mul_linear_le noise (jetRate_nonnegative meanJet)
    (scaleRate_nonnegative scaleJet)
    (add_nonnegative (jetReach_nonnegative meanJet) (jetReach_nonnegative meanJet))
    (add_nonnegative (scaleReach_nonnegative scaleJet) (scaleReach_nonnegative scaleJet))
  exact le_trans (abs_mul_le_of_le increment sumBound)
    (le_trans (le_of_equal (mul_assoc _ _ _))
      (mul_le_mul_nonnegative_left linear (abs_nonnegative step)))

/-! ### A lane's square -/

/-- The size of a lane's square at a parameter: `(|μ_d| + exp ρ_d)²`. -/
noncomputable def laneSquareSize (θ : Law.Parameter D) (index : Shape.Index [D]) :
    selection.Carrier :=
  mul (add (abs (θ.1 index).val) (exp (θ.2 index).val))
    (add (abs (θ.1 index).val) (exp (θ.2 index).val))

namespace QuadraticEnvelope

variable {context : Ctx} {domain : Env base context → Prop}

/-- A lane's square has a quadratic envelope along parameters read with related
jets: its size is `laneSquareSize` and its slope `laneSlope` at the lane's
jets. -/
@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.laneSquare
    (reading : ParameterReading D context domain) (index : Shape.Index [D]) :
    Envelope.QuadraticEnvelope context domain
      (fun input noise =>
        mul (Law.affineVector (reading.parameter input) noise index).val
          (Law.affineVector (reading.parameter input) noise index).val)
      (fun input => laneSquareSize (reading.parameter input) index) (fun dualInput =>
        laneSlope ((reading.jets dualInput).1 index) ((reading.jets dualInput).2 index)) where
  size_le input noise := by
    have expNonnegative := le_of_lt (exp_positive ((reading.parameter input).2 index).val)
    have lane : le (abs (Law.affineVector (reading.parameter input) noise index).val)
        (add (abs ((reading.parameter input).1 index).val)
          (mul (exp ((reading.parameter input).2 index).val) (abs (noise index).val))) := by
      have triangle := abs_add_le ((reading.parameter input).1 index).val
        (mul (exp ((reading.parameter input).2 index).val) (noise index).val)
      rw [abs_mul, abs_of_nonnegative expNonnegative] at triangle
      exact triangle
    exact le_trans (abs_mul_le_of_le lane lane)
      (le_trans
        (linear_mul_linear_le (noise index).val (abs_nonnegative _) expNonnegative
          (abs_nonnegative _) expNonnegative)
        (mul_le_mul_nonnegative_left (lane_weight noise index) (mul_self_nonnegative _)))
  slope_nonnegative dualInput := laneSlope_nonnegative _ _
  near curve dualInput related inside := by
    have parameters := reading.related curve dualInput related inside
    have meanNear := moves_near (side := .two)
      (curve := fun step => ((reading.parameter (curve step)).1 index).val)
      (dual := (((reading.jets dualInput).1 index).1.val, ((reading.jets dualInput).1 index).2.val))
      (parameters.1 index).1 (parameters.1 index).2
    have scaleNear := moves_near (side := .two)
      (curve := fun step => ((reading.parameter (curve step)).2 index).val)
      (dual := (((reading.jets dualInput).2 index).1.val, ((reading.jets dualInput).2 index).2.val))
      (parameters.2 index).1 (parameters.2 index).2
    have scaleStart : ((reading.parameter (curve zero)).2 index).val =
        ((reading.jets dualInput).2 index).1.val := (parameters.2 index).1
    have atZero := (meanNear.and scaleNear).at_zero
    refine (meanNear.and scaleNear).mono fun step moves noise => ?_
    exact le_trans
      (laneSquare_moves (mean := fun step => ((reading.parameter (curve step)).1 index).val)
        (scale := fun step => ((reading.parameter (curve step)).2 index).val) scaleStart moves.1
        moves.2 atZero.1 atZero.2 (noise index).val)
      (mul_le_mul_nonnegative_left
        (mul_le_mul_nonnegative_left (lane_weight noise index) (laneSlope_nonnegative _ _))
        (abs_nonnegative step))

/-- The sum of the reparameterized draw's squares has a quadratic envelope
along parameters read with related jets, lane by lane. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.squares
    (reading : ParameterReading D context domain) :
    Envelope.QuadraticEnvelope context domain
      (fun input noise => Law.squareSum (Law.affineVector (reading.parameter input) noise))
      (fun input =>
        additiveLaws.listSum
          ((Shape.enumerate [D]).map fun index => laneSquareSize (reading.parameter input) index))
      (fun dualInput =>
        additiveLaws.listSum ((Shape.enumerate [D]).map fun index =>
          laneSlope ((reading.jets dualInput).1 index) ((reading.jets dualInput).2 index))) :=
  Envelope.QuadraticEnvelope.listSum
    (fun index => Envelope.QuadraticEnvelope.laneSquare reading index) (Shape.enumerate [D])

/-- A reparameterized lane is within its mean's size plus its scale, times the
weight, and it moves within its jets' rates, times the weight. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.lane
    (reading : ParameterReading D context domain) (index : Shape.Index [D]) :
    Envelope.QuadraticEnvelope context domain
      (fun input noise => (Law.affineVector (reading.parameter input) noise index).val)
      (fun input =>
        add (abs ((reading.parameter input).1 index).val)
          (exp ((reading.parameter input).2 index).val))
      (fun dualInput =>
        add (jetRate ((reading.jets dualInput).1 index))
          (scaleRate ((reading.jets dualInput).2 index))) where
  size_le input noise := by
    have expNonnegative := le_of_lt (exp_positive ((reading.parameter input).2 index).val)
    have triangle := abs_add_le ((reading.parameter input).1 index).val
      (mul (exp ((reading.parameter input).2 index).val) (noise index).val)
    rw [abs_mul, abs_of_nonnegative expNonnegative] at triangle
    exact le_trans triangle
      (le_trans (linear_le (noise index).val (abs_nonnegative _) expNonnegative)
        (mul_le_mul_nonnegative_left (lane_weight noise index)
          (add_nonnegative (abs_nonnegative _) expNonnegative)))
  slope_nonnegative _ := add_nonnegative (jetRate_nonnegative _) (scaleRate_nonnegative _)
  near curve dualInput related inside := by
    have parameters := reading.related curve dualInput related inside
    have meanNear := moves_near (side := .two)
      (curve := fun step => ((reading.parameter (curve step)).1 index).val)
      (dual := (((reading.jets dualInput).1 index).1.val, ((reading.jets dualInput).1 index).2.val))
      (parameters.1 index).1 (parameters.1 index).2
    have scaleNear := moves_near (side := .two)
      (curve := fun step => ((reading.parameter (curve step)).2 index).val)
      (dual := (((reading.jets dualInput).2 index).1.val, ((reading.jets dualInput).2 index).2.val))
      (parameters.2 index).1 (parameters.2 index).2
    have scaleStart : ((reading.parameter (curve zero)).2 index).val =
        ((reading.jets dualInput).2 index).1.val := (parameters.2 index).1
    refine (meanNear.and scaleNear).mono fun step moves noise => ?_
    exact le_trans
      (laneAffine_moves (mean := fun step => ((reading.parameter (curve step)).1 index).val)
        (scale := fun step => ((reading.parameter (curve step)).2 index).val) scaleStart moves.1
        moves.2 (noise index).val).2
      (mul_le_mul_nonnegative_left
        (le_trans (linear_le (noise index).val (jetRate_nonnegative _) (scaleRate_nonnegative _))
          (mul_le_mul_nonnegative_left (lane_weight noise index)
            (add_nonnegative (jetRate_nonnegative _) (scaleRate_nonnegative _))))
        (abs_nonnegative step))

/-- A lane's log scale ignores the noise: its size bounds it, and its jet's
rate bounds its move. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope.logScale
    (reading : ParameterReading D context domain) (index : Shape.Index [D]) :
    Envelope.QuadraticEnvelope (D := D) context domain
      (fun input _ => ((reading.parameter input).2 index).val)
      (fun input => abs ((reading.parameter input).2 index).val)
      (fun dualInput => jetRate ((reading.jets dualInput).2 index)) where
  size_le _ noise := le_mul_weight (abs_nonnegative _) noise
  slope_nonnegative _ := jetRate_nonnegative _
  near curve dualInput related inside := by
    have parameters := reading.related curve dualInput related inside
    have scaleNear := moves_near (side := .two)
      (curve := fun step => ((reading.parameter (curve step)).2 index).val)
      (dual := (((reading.jets dualInput).2 index).1.val, ((reading.jets dualInput).2 index).2.val))
      (parameters.2 index).1 (parameters.2 index).2
    refine scaleNear.mono fun step moves noise => ?_
    have increment : le
        (abs (sub ((reading.parameter (curve step)).2 index).val
          ((reading.parameter (curve zero)).2 index).val))
        (mul (abs step) (jetRate ((reading.jets dualInput).2 index))) := moves.2
    exact le_trans increment
      (mul_le_mul_nonnegative_left (le_mul_weight (jetRate_nonnegative _) noise)
        (abs_nonnegative step))

end QuadraticEnvelope

/-! ### A call at the program's own parameter -/

/-- The parameter variable's evidence. -/
noncomputable def parameterEvidence (D : Nat) :
    ValueEvidence (Code.parameterEnvironment D) (Code.parameterOrder D) (.var .head) :=
  (ValueEvidence.build? _ _ (.var .head)).reconstruct ⟨rfl⟩

/-- The parameter variable's dual evidence. -/
noncomputable def parameterDual (D : Nat) :
    ValueEvidence (dual_firstOrderContext (Code.parameterEnvironment D))
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (.var .head)) :=
  (ValueEvidence.build? _ _ _).reconstruct ⟨rfl⟩

/-- The parameter itself, read with its own jets along every related curve. -/
noncomputable def parameterReading (D : Nat) (domain : Env base [Code.parameterType D] → Prop) :
    ParameterReading D [Code.parameterType D] domain where
  parameter input := input.1
  jets dualInput := dualInput.1
  related _ _ related _ := related.1

end RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes
