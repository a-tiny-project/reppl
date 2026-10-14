import RePPL.Distributions.Multinomial.Law
import RePPL.Functions.Gamma
import Trust.Claim

/-! # The multinomial log mass

A model scores observed counts with `multinomialLogMass`, Church code over the
counts, the weights and the number of draws:
`log Γ(n + 1) - Σᵢ log Γ(xᵢ + 1) + Σᵢ xᵢ log pᵢ`, with `pᵢ` the lane's share of
the weights the draw reads. At positive total `W` the code reads `log pᵢ` as
`log wᵢ - log W` where `wᵢ` is positive and as zero elsewhere. At zero total
every share is `1 / (K)`, so the last sum is `-n log K`. Where the mass is
positive the code is the mass's logarithm (`multinomialLogMass_realizes`).
There the counts total `n`, and a lane read as zero has count zero.

The counts head the context and the parameters follow in the kernel's order.
The log mass has no registry kind yet, so it stays a tagged claim.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Multinomial

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Logarithm
open Problib.Analysis.Real.SignedSeries (power power_zero power_nonnegative factorialTerm)
open Problib.Analysis.Count.Multinomial (weightTotal normalize product total coefficient)

variable (count : Nat)

/-! ### Sums over the lanes -/

private theorem fold_lanes (tensor : Shape.Index [count + 1] → Carrier) :
    ∀ lanes : List (Fin (count + 1)),
      (lanes.flatMap fun lane => (Shape.enumerate []).map fun index => (lane, index)).foldr
          (fun index sum => add (tensor index) sum) zero =
        lanes.foldr (fun lane sum => add (tensor (lane, ())) sum) zero
  | [] => rfl
  | lane :: rest => congrArg (add (tensor (lane, ()))) (fold_lanes tensor rest)

/-- Church's real sum over the lanes is Problib's total. -/
theorem reduce_sum (tensor : Shape.Index [count + 1] → Carrier) :
    base.realReduce (shape := [count + 1]) .sum tensor =
      weightTotal (count + 1) fun lane => tensor (lane, ()) := by
  show (Shape.enumerate [count + 1]).foldr (fun index sum => add (tensor index) sum)
    (selection.ofRat 0) = _
  rw [ofRat_zero]
  exact (fold_lanes count tensor (List.finRange (count + 1))).trans
    (Problib.Analysis.Count.Multinomial.weightTotal_eq_foldr _ _)

/-! ### The code -/

/-- `log Γ(n + 1) - Σᵢ log Γ(xᵢ + 1)`, the logarithm of the coefficient where
the counts total `n`. -/
def coefficientLog : Val [.tensor [count + 1] .nat, .tensor [count + 1] .nnreal, .nat] .real :=
  .realSub (.lgamma (RePPL.Functions.shiftedNat (.var (.tail (.tail .head)))))
    (.reduce .sum .real (.tabulate (.lgamma (RePPL.Functions.shiftedNat
      (.tensorIndex (.var (.tail .head)) (.var .head))))))

/-- The total of the weights, as a real. -/
def weightSum : Val [.tensor [count + 1] .nat, .tensor [count + 1] .nnreal, .nat] .real :=
  .reduce .sum .real (.tabulate (.nnrealToReal (.tensorIndex (.var (.tail (.tail .head))) (.var .head))))

/-- At zero total: `-n log K`. -/
def uniformLog :
    Val [.unit, .tensor [count + 1] .nat, .tensor [count + 1] .nnreal, .nat] .real :=
  .realMul (.natToReal (.var (.tail (.tail (.tail .head)))))
    (.realNeg (.logPositive (RePPL.Functions.shiftedNat (.nat count))))

/-- At positive total `W`: `Σᵢ xᵢ (log wᵢ - log W)`, with `log wᵢ - log W` read
as zero where `wᵢ` is zero. -/
def weightedLog :
    Val [.positive, .tensor [count + 1] .nat, .tensor [count + 1] .nnreal, .nat] .real :=
  .reduce .sum .real (.tabulate
    (.realMul (.natToReal (.tensorIndex (.var (.tail (.tail .head))) (.var .head)))
      (.valueSumCases
        (.toPositive (.nnrealToReal (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var .head))))
        (.real 0)
        (.realSub (.logPositive (.var .head)) (.logPositive (.var (.tail (.tail .head))))))))

/-- The log mass as Church code over counts, weights and a number of draws. -/
@[trust_claim] def multinomialLogMass :
    Val [.tensor [count + 1] .nat, .tensor [count + 1] .nnreal, .nat] .real :=
  .realAdd (coefficientLog count)
    (.valueSumCases (.toPositive (weightSum count)) (uniformLog count) (weightedLog count))

/-! ### The code realizes the logarithm of the mass -/

/-- A factor of a positive product of nonnegatives is positive. -/
private theorem positive_of_mul_left {left right : Carrier} (nonnegative : le zero left)
    (positive : lt zero (mul left right)) : lt zero left :=
  ⟨nonnegative, fun below => by
    rw [le_antisymm below nonnegative, zero_mul] at positive
    exact lt_irrefl zero positive⟩

private theorem positive_of_mul_right {left right : Carrier} (nonnegative : le zero right)
    (positive : lt zero (mul left right)) : lt zero right :=
  positive_of_mul_left nonnegative (by rw [mul_comm]; exact positive)

/-- `log (1 / a) = -log a` at a positive `a`. -/
private theorem log_reciprocal {value : Carrier} (positive : lt zero value) :
    logIntegral (div one value) = neg (logIntegral value) := by
  rw [div_eq_mul_inverse, one_mul, log_inverse value positive]

/-- `log (w / W) = log w - log W` at positive `w` and `W`. -/
private theorem log_share {weight total : Carrier} (weightPositive : lt zero weight)
    (totalPositive : lt zero total) :
    logIntegral (div weight total) = sub (logIntegral weight) (logIntegral total) := by
  rw [div_eq_mul_inverse, log_mul _ _ weightPositive (inverse_of_positive_positive totalPositive),
    log_inverse total totalPositive]
  real_grind

/-- The sum of the lanes' coefficient logarithms is the coefficient's. -/
private theorem coefficient_eval (counts : Fin (count + 1) → Nat) (trials : Nat)
    (reaches : total (count + 1) counts = trials) :
    sub (Problib.Analysis.lgamma (selection.ofRat ((trials + 1 : Nat) : Rat)))
        (weightTotal (count + 1) fun lane =>
          Problib.Analysis.lgamma (selection.ofRat ((counts lane + 1 : Nat) : Rat))) =
      logIntegral (selection.ofRat ((coefficient (count + 1) counts : Nat) : Rat)) := by
  simp only [Problib.Analysis.lgamma_nat]
  rw [Problib.Analysis.Count.Multinomial.weightTotal_neg,
    Problib.Analysis.Count.Multinomial.log_coefficient, reaches]
  real_grind

/-- Where the mass is positive, the code is its logarithm. -/
@[trust_claim] theorem multinomialLogMass_realizes (pure : Pure (multinomialLogMass count))
    (counts : Shape.Index [count + 1] → Nat) (weights : Shape.Index [count + 1] → NNReal)
    (trials : Nat)
    (support : lt zero (Problib.Analysis.Count.Multinomial.mass trials (probabilities count weights)
      (untransport count counts)).toReal) :
    (multinomialLogMass count).eval base pure (counts, weights, trials, ()) =
      logIntegral (Problib.Analysis.Count.Multinomial.mass trials (probabilities count weights)
        (untransport count counts)).toReal := by
  have probabilityNonnegative : ∀ lane, le zero (probabilities count weights lane) := fun lane =>
    mul_nonnegative (laneWeights_nonnegative count weights lane)
      (inverse_nonnegative (laneWeights_positive count weights).1)
  have nonnegative := Problib.Analysis.Count.Multinomial.term_nonnegative trials
    probabilityNonnegative (untransport count counts)
  rw [Problib.Analysis.Count.Multinomial.mass, NNReal.toReal_ofReal nonnegative] at support ⊢
  -- On the support the counts total the draws, and the term is a coefficient times powers.
  have reaches : total (count + 1) (untransport count counts) = trials := by
    refine Classical.byContradiction fun different => ?_
    rw [Problib.Analysis.Count.Multinomial.term, ite_eq_right different] at support
    exact lt_irrefl zero support
  rw [Problib.Analysis.Count.Multinomial.term, ite_eq_left reaches] at support ⊢
  have coefficientNonnegative : le zero
      (selection.ofRat ((coefficient (count + 1) (untransport count counts) : Nat) : Rat)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have powers := positive_of_mul_right
    (Problib.Analysis.Count.Multinomial.product_nonnegative fun lane =>
      power_nonnegative (probabilityNonnegative lane) _) support
  -- A lane with a positive count has a positive share.
  have shares : ∀ lane, 0 < untransport count counts lane →
      lt zero (probabilities count weights lane) := fun lane some =>
    ⟨probabilityNonnegative lane, fun below => by
      have vanishes : probabilities count weights lane = zero :=
        le_antisymm below (probabilityNonnegative lane)
      rw [Problib.Analysis.Count.Multinomial.product_eq_zero
        (values := fun lane => power (probabilities count weights lane) (untransport count counts lane))
        lane (by
          show power (probabilities count weights lane) (untransport count counts lane) = zero
          rw [vanishes, show untransport count counts lane = (untransport count counts lane - 1) + 1
            by omega, Problib.Analysis.Real.SignedSeries.power_succ, zero_mul])] at powers
      exact lt_irrefl zero powers⟩
  have factors : ∀ lane,
      lt zero (power (probabilities count weights lane) (untransport count counts lane)) := by
    intro lane
    by_cases some : 0 < untransport count counts lane
    · exact Problib.Analysis.Count.Binomial.power_positive (shares lane some) _
    · rw [Nat.eq_zero_of_not_pos some, power_zero]
      exact one_positive
  rw [log_mul _ _ (positive_of_mul_left coefficientNonnegative support) powers,
    Problib.Analysis.Count.Multinomial.log_product (count + 1) factors]
  -- The code, read at this environment.
  have coefficientRead : ∀ codePure,
      (coefficientLog count).eval base codePure (counts, weights, trials, ()) =
        logIntegral (selection.ofRat ((coefficient (count + 1) (untransport count counts) : Nat) : Rat)) := by
    intro codePure
    revert codePure
    unfold coefficientLog
    intro codePure
    simp only [Phrase.eval, UnaryOp.eval]
    show BinaryOp.eval base BinaryOp.realSub _ (base.realReduce (shape := [count + 1]) .sum _) = _
    rw [reduce_sum, ← coefficient_eval count (untransport count counts) trials reaches]
    show sub _ _ = sub _ _
    congr 1
    · exact RePPL.Functions.lgamma_shiftedNat _ _ (by rfl) _
    · congr 1
      funext lane
      exact RePPL.Functions.lgamma_shiftedNat _ _ (by rfl) _
  have totalRead : ∀ codePure, (weightSum count).eval base codePure (counts, weights, trials, ()) =
      weightTotal (count + 1) (readWeights count weights) := fun _ => reduce_sum count _
  -- The guards, as the code's evaluator states them.
  have positiveRead : ∀ {value : Carrier} (positive : lt zero value),
      UnaryOp.eval base UnaryOp.toPositive value = .inr ⟨value, positive⟩ :=
    fun positive => toPositive_of_positive positive
  have zeroRead : ∀ {value : Carrier}, ¬lt zero value →
      UnaryOp.eval base UnaryOp.toPositive value = .inl () :=
    fun outside => toPositive_of_not_positive outside
  revert pure
  unfold multinomialLogMass uniformLog weightedLog
  intro pure
  simp only [↓Val.eval_sumCases, Phrase.eval, coefficientRead, totalRead]
  show add _ _ = add _ _
  congr 1
  by_cases positive : lt zero (weightTotal (count + 1) (readWeights count weights))
  · -- Positive total: each share is the lane's weight over the total.
    rw [positiveRead positive]
    have own : laneWeights count weights = readWeights count weights := by
      unfold laneWeights
      exact funext fun _ => ite_eq_right fun (vanishes : weightTotal (count + 1) (readWeights count weights) = zero) =>
        lt_irrefl zero (vanishes ▸ positive)
    show base.realReduce (shape := [count + 1]) .sum _ = _
    rw [reduce_sum]
    congr 1
    funext lane
    have share : probabilities count weights lane =
        div (readWeights count weights lane) (weightTotal (count + 1) (readWeights count weights)) := by
      show div (laneWeights count weights lane) (weightTotal (count + 1) (laneWeights count weights)) = _
      rw [own]
    by_cases weightPositive : lt zero (readWeights count weights lane)
    · refine (congrArg (mul _) (congrArg (Sum.elim _ _) (positiveRead weightPositive))).trans ?_
      show mul (selection.ofRat ((untransport count counts lane : Nat) : Rat))
          (sub (logIntegral (readWeights count weights lane))
            (logIntegral (weightTotal (count + 1) (readWeights count weights)))) = _
      rw [← log_share weightPositive positive, ← share,
        Problib.Analysis.Count.Binomial.log_power
          (by rw [share]; exact mul_positive weightPositive (inverse_of_positive_positive positive))]
    · have none : untransport count counts lane = 0 := Nat.eq_zero_of_not_pos fun some => by
        have shared := shares lane some
        rw [share, le_antisymm (not_lt_iff_le.mp weightPositive) (weights (lane, ())).property,
          div_eq_mul_inverse, zero_mul] at shared
        exact lt_irrefl zero shared
      refine (congrArg (mul _) (congrArg (Sum.elim _ _) (zeroRead weightPositive))).trans ?_
      show mul (selection.ofRat ((untransport count counts lane : Nat) : Rat)) (selection.ofRat 0) = _
      rw [none, power_zero, log_one, ofRat_zero, mul_zero]
  · -- Zero total: every share is one over the number of lanes.
    rw [zeroRead positive]
    have vanishes : weightTotal (count + 1) (readWeights count weights) = zero :=
      le_antisymm (not_lt_iff_le.mp positive)
        (Problib.Analysis.Count.Multinomial.weightTotal_nonnegative fun lane =>
          (weights (lane, ())).property)
    have ones : laneWeights count weights = fun _ => one := by
      unfold laneWeights
      exact funext fun _ => ite_eq_left vanishes
    have lanes : lt zero (selection.ofRat ((count + 1 : Nat) : Rat)) := by
      rw [← ofRat_zero]
      exact (ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (Nat.succ_pos count))
    have share : ∀ lane, probabilities count weights lane =
        div one (selection.ofRat ((count + 1 : Nat) : Rat)) := fun lane => by
      show div (laneWeights count weights lane) (weightTotal (count + 1) (laneWeights count weights)) = _
      rw [ones, Problib.Analysis.Count.Multinomial.weightTotal_one]
    have reciprocal : lt zero (div one (selection.ofRat ((count + 1 : Nat) : Rat))) := by
      rw [div_eq_mul_inverse, one_mul]
      exact inverse_of_positive_positive lanes
    rw [← Problib.Analysis.Count.Multinomial.log_product (count + 1) factors]
    simp only [share]
    rw [Problib.Analysis.Count.Multinomial.product_power_constant, reaches,
      Problib.Analysis.Count.Binomial.log_power reciprocal, log_reciprocal lanes]
    show mul (selection.ofRat (trials : Rat))
        (neg (logIntegral ((RePPL.Functions.shiftedNat (.nat count)).eval base _ _).val)) = _
    rw [RePPL.Functions.shiftedNat_eval (.nat count) _ (by rfl)]
    rfl

end RePPL.Distributions.Multinomial
