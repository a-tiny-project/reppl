module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface
import Probability.Real.Grind

public import RePPL.Distributions.Multinomial.Law
public import RePPL.Distributions.Functions.Gamma
public import RePPL.Ch.Carrier.Reduce
import RePPL.Distributions.Binomial.Mass
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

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

namespace RePPL.Distributions.Multinomial.Mass

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Reduce
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm
open Probability.Analysis.Real.SignedSeries (power power_zero power_nonnegative factorialTerm)
open Probability.Analysis.Count.Multinomial (weightTotal normalize product total coefficient)

variable (count : Nat)

/-! ### Sums over the lanes -/

private theorem fold_lanes (tensor : Shape.Index [count + 1] → Carrier) :
    ∀ lanes : List (Fin (count + 1)),
      (lanes.flatMap fun lane => (Shape.enumerate []).map fun index => (lane, index)).foldr
          (fun index sum => add (tensor index) sum) zero =
        lanes.foldr (fun lane sum => add (tensor (lane, ())) sum) zero
  | [] => rfl
  | lane :: rest => congrArg (add (tensor (lane, ()))) (fold_lanes tensor rest)

/-- Church's real sum over the lanes is Probability's total. -/
theorem reduce_sum (tensor : Shape.Index [count + 1] → base.Refined .all) :
    (base.reduceAt (shape := [count + 1]) .sum .all rfl tensor).val =
      weightTotal (count + 1) fun lane => (tensor (lane, ())).val := by
  rw [reduceAt_sum_eq_listSum, ← Shape.fold_eq_listSum additiveLaws]
  exact (fold_lanes count (fun index => (tensor index).val) (List.finRange (count + 1))).trans
    (Probability.Analysis.Count.Multinomial.weightTotal_eq_foldr _ _)

/-! ### The code -/

/-- `log Γ(n + 1) - Σᵢ log Γ(xᵢ + 1)`, the logarithm of the coefficient where
the counts total `n`. -/
def coefficientLog :
    Val [.tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat] (.real .all) :=
  let trialShape : Val [.tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat]
      (.real .positive) := RePPL.Distributions.Functions.Gamma.shiftedNat (ch% trials, weights, counts ⊢ trials)
  let laneShape : Val
      [.index [count + 1], .tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat]
      (.real .positive) :=
    RePPL.Distributions.Functions.Gamma.shiftedNat (ch% trials, weights, counts, lane ⊢ counts[lane])
  ch% trials, weights, counts ⊢
    lgamma trialShape - sum (tabulate fun (lane : Fin [count + 1]) => lgamma laneShape)

/-- The total of the weights, as a real. -/
def weightSum :
    Val [.tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat] (.real .all) :=
  ch% trials, weights, counts ⊢
    sum (tabulate fun (lane : Fin [count + 1]) => toReal weights[lane])

/-- At zero total: `-n log K`. -/
def uniformLog :
    Val [.unit, .tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat] (.real .all) :=
  ch% trials, weights, counts, rejected ⊢
    toReal trials * -(log (RePPL.Distributions.Functions.Gamma.shiftedNat count))

/-- At positive total `W`: `Σᵢ xᵢ (log wᵢ - log W)`, with `log wᵢ - log W` read
as zero where `wᵢ` is zero. -/
def weightedLog :
    Val [.real .positive, .tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat]
      (.real .all) :=
  ch% trials, weights, counts, total ⊢
    sum (tabulate fun (lane : Fin [count + 1]) =>
      toReal counts[lane] * (match toPositive? (toReal weights[lane]) with
        | inl rejected => 0
        | inr weight => log weight - log total))

/-- The log mass as Church code over counts, weights and a number of draws. -/
@[trust_claim] def multinomialLogMass :
    Val [.tensor [count + 1] .nat, .tensor [count + 1] (.real .nonneg), .nat] (.real .all) :=
  ch% trials, weights, counts ⊢
    coefficientLog count + (match toPositive? (weightSum count) with
      | inl rejected => uniformLog count
      | inr total => weightedLog count)

/-! ### The code realizes the logarithm of the mass -/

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
    sub (Probability.Analysis.lgamma (selection.ofRat ((trials + 1 : Nat) : Rat)))
        (weightTotal (count + 1) fun lane =>
          Probability.Analysis.lgamma (selection.ofRat ((counts lane + 1 : Nat) : Rat))) =
      logIntegral (selection.ofRat ((coefficient (count + 1) counts : Nat) : Rat)) := by
  simp only [Probability.Analysis.lgamma_nat]
  rw [Probability.Analysis.Count.Multinomial.weightTotal_neg,
    Probability.Analysis.Count.Multinomial.log_coefficient, reaches]
  real_grind

/-- Where the mass is positive, the code is its logarithm. -/
@[trust_claim] theorem multinomialLogMass_realizes (pure : Pure (multinomialLogMass count))
    (counts : Shape.Index [count + 1] → Nat) (weights : Shape.Index [count + 1] → NNReal)
    (trials : Nat)
    (support : lt zero
      (Probability.Analysis.Count.Multinomial.mass trials (Law.probabilities count weights)
        (Law.untransport count counts)).toReal) :
    ((multinomialLogMass count).eval base pure (counts, weights, trials, ())).val =
      logIntegral (Probability.Analysis.Count.Multinomial.mass trials
        (Law.probabilities count weights) (Law.untransport count counts)).toReal := by
  have probabilityNonnegative : ∀ lane,
      le zero (Law.probabilities count weights lane) := fun lane =>
        mul_nonnegative (Law.laneWeights_nonnegative count weights lane)
          (inverse_nonnegative (Law.laneWeights_positive count weights).1)
  have nonnegative := Probability.Analysis.Count.Multinomial.term_nonnegative trials
    probabilityNonnegative (Law.untransport count counts)
  rw [Probability.Analysis.Count.Multinomial.mass, NNReal.toReal_ofReal nonnegative] at support ⊢
  -- On the support the counts total the draws, and the term is a coefficient times powers.
  have reaches : total (count + 1) (Law.untransport count counts) = trials := by
    refine Classical.byContradiction fun different => ?_
    rw [Probability.Analysis.Count.Multinomial.term, ite_eq_right different] at support
    exact lt_irrefl zero support
  rw [Probability.Analysis.Count.Multinomial.term, ite_eq_left reaches] at support ⊢
  have coefficientNonnegative : le zero
      (selection.ofRat ((coefficient (count + 1) (Law.untransport count counts) : Nat) : Rat)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have powers := Binomial.Mass.positive_of_mul_right
    (Probability.Analysis.Count.Multinomial.product_nonnegative fun lane =>
      power_nonnegative (probabilityNonnegative lane) _)
    support
  -- A lane with a positive count has a positive share.
  have shares : ∀ lane,
      0 < Law.untransport count counts lane →
        lt zero (Law.probabilities count weights lane) := fun lane some =>
          ⟨probabilityNonnegative lane, fun below => by
            have vanishes : Law.probabilities count weights lane = zero :=
              le_antisymm below (probabilityNonnegative lane)
            rw [Probability.Analysis.Count.Multinomial.product_eq_zero
                (values := fun lane =>
                  power (Law.probabilities count weights lane) (Law.untransport count counts lane))
                lane (by
                  show power (Law.probabilities count weights lane)
                      (Law.untransport count counts lane) = zero
                  rw [vanishes,
                    show Law.untransport count counts lane =
                      (Law.untransport count counts lane - 1) + 1 by omega,
                    Probability.Analysis.Real.SignedSeries.power_succ, zero_mul])] at powers
            exact lt_irrefl zero powers⟩
  have factors : ∀ lane,
      lt zero
        (power (Law.probabilities count weights lane) (Law.untransport count counts lane)) := by
    intro lane
    by_cases some : 0 < Law.untransport count counts lane
    · exact Probability.Analysis.Count.Binomial.power_positive (shares lane some) _
    · rw [Nat.eq_zero_of_not_pos some, power_zero]
      exact one_positive
  rw [log_mul _ _ (Binomial.Mass.positive_of_mul_left coefficientNonnegative support) powers,
    Probability.Analysis.Count.Multinomial.log_product (count + 1) factors]
  -- The code, read at this environment.
  have coefficientRead : ∀ codePure,
      ((coefficientLog count).eval base codePure (counts, weights, trials, ())).val =
        logIntegral (selection.ofRat
          ((coefficient (count + 1) (Law.untransport count counts) : Nat) : Rat)) := by
    intro codePure
    revert codePure
    unfold coefficientLog
    intro codePure
    simp only [phrase_eval, UnaryOp.eval]
    show sub _ (base.reduceAt (shape := [count + 1]) .sum .all rfl _).val = _
    rw [reduce_sum, ← coefficient_eval count (Law.untransport count counts) trials reaches]
    show sub _ _ = sub _ _
    congr 1
    · exact (RePPL.Distributions.Functions.Gamma.lgamma_shiftedNat (.var (.tail (.tail .head))) _ rfl _).trans
        (by simp only [phrase_eval, Var.get] <;> rfl)
    · congr 1
      funext lane
      exact (RePPL.Distributions.Functions.Gamma.lgamma_shiftedNat
          (.tensorIndex (.var (.tail .head)) (.var .head)) _ rfl _).trans
        (by simp only [phrase_eval, Var.get] <;> rfl)
  have totalRead : ∀ codePure,
      ((weightSum count).eval base codePure (counts, weights, trials, ())).val =
        weightTotal (count + 1) (Law.readWeights count weights) := by
    intro _
    simp only [weightSum, phrase_eval, Var.get]
    exact reduce_sum count _
  -- The guards, as the code's evaluator states them.
  have positiveRead : ∀ {value : Carrier} (positive : lt zero value),
      base.classify .positive value = .inr ⟨value, positive⟩ := fun positive =>
        classify_of_holds positive
  have zeroRead : ∀ {value : Carrier},
      ¬lt zero value → base.classify .positive value = .inl () := fun outside =>
        classify_of_not_holds outside
  revert pure
  unfold multinomialLogMass uniformLog weightedLog
  intro pure
  simp only [↓Val.eval_sumCases, phrase_eval, UnaryOp.eval, coefficientRead, totalRead]
  show add _ _ = add _ _
  congr 1
  by_cases positive : lt zero (weightTotal (count + 1) (Law.readWeights count weights))
  · -- Positive total: each share is the lane's weight over the total.
                                                                      rw [positiveRead positive]
                                                                      have own : Law.laneWeights
                                                                            count weights =
                                                                          Law.readWeights count
                                                                            weights := by
                                                                        unfold Law.laneWeights
                                                                        exact funext fun _ =>
                                                                          ite_eq_right
                                                                            fun (vanishes :
                                                                              weightTotal
                                                                                  (count + 1)
                                                                                  (Law.readWeights
                                                                                    count weights) =
                                                                                zero) =>
                                                                                  lt_irrefl zero
                                                                                    (vanishes ▸ positive)
                                                                      show (base.reduceAt
                                                                          (shape := [count + 1])
                                                                          .sum .all rfl _).val = _
                                                                      rw [reduce_sum]
                                                                      congr 1
                                                                      funext lane
                                                                      have share : Law.probabilities
                                                                            count weights lane =
                                                                          div
                                                                            (Law.readWeights count
                                                                              weights lane)
                                                                            (weightTotal (count + 1)
                                                                              (Law.readWeights count
                                                                                weights)) := by
                                                                        show div
                                                                            (Law.laneWeights count
                                                                              weights lane)
                                                                            (weightTotal (count + 1)
                                                                              (Law.laneWeights count
                                                                                weights)) = _
                                                                        rw [own]
                                                                      simp only [Var.get]
                                                                      by_cases weightPositive : lt zero (Law.readWeights count weights lane)
                                                                      · rw [positiveRead
                                                                            (value := (weights
                                                                              (lane, ())).val)
                                                                            weightPositive]
                                                                        show mul
                                                                            (selection.ofRat
                                                                              ((Law.untransport
                                                                                count counts lane :
                                                                                Nat) : Rat))
                                                                            (sub
                                                                              (logIntegral
                                                                                (Law.readWeights
                                                                                  count weights
                                                                                  lane))
                                                                              (logIntegral
                                                                                (weightTotal
                                                                                  (count + 1)
                                                                                  (Law.readWeights
                                                                                    count
                                                                                    weights)))) = _
                                                                        rw [← log_share
                                                                            weightPositive positive,
                                                                          ← share,
                                                                          Probability.Analysis.Count.Binomial.log_power
                                                                            (by
                                                                              rw [share]; exact mul_positive
                                                                                weightPositive
                                                                                (inverse_of_positive_positive
                                                                                  positive))]
                                                                      · have none : Law.untransport
                                                                              count counts lane =
                                                                            0 :=
                                                                          Nat.eq_zero_of_not_pos
                                                                            fun some => by
                                                                              have shared :=
                                                                                shares lane some
                                                                              rw [share,
                                                                                le_antisymm
                                                                                  (not_lt_iff_le.mp
                                                                                    weightPositive)
                                                                                  (weights (lane,
                                                                                    ())).property,
                                                                                div_eq_mul_inverse,
                                                                                zero_mul] at shared
                                                                              exact lt_irrefl zero
                                                                                shared
                                                                        rw [zeroRead
                                                                            (value := (weights
                                                                              (lane, ())).val)
                                                                            weightPositive]
                                                                        show mul
                                                                            (selection.ofRat
                                                                              ((Law.untransport
                                                                                count counts lane :
                                                                                Nat) : Rat))
                                                                            (selection.ofRat 0) = _
                                                                        rw [none, power_zero,
                                                                          log_one, ofRat_zero,
                                                                          mul_zero]
  · -- Zero total: every share is one over the number of lanes.
                                                               rw [zeroRead positive]
                                                               have vanishes : weightTotal
                                                                     (count + 1)
                                                                     (Law.readWeights count
                                                                       weights) = zero :=
                                                                 le_antisymm
                                                                   (not_lt_iff_le.mp positive)
                                                                   (Probability.Analysis.Count.Multinomial.weightTotal_nonnegative
                                                                     fun lane =>
                                                                       (weights
                                                                         (lane, ())).property)
                                                               have ones : Law.laneWeights count
                                                                     weights = fun _ => one := by
                                                                 unfold Law.laneWeights
                                                                 exact funext fun _ =>
                                                                   ite_eq_left vanishes
                                                               have lanes : lt zero
                                                                   (selection.ofRat ((count + 1 :
                                                                     Nat) : Rat)) := by
                                                                 rw [← ofRat_zero]
                                                                 exact (ofRat_lt_iff 0 _).mpr
                                                                   (Rat.natCast_pos.mpr
                                                                     (Nat.succ_pos count))
                                                               have share : ∀ lane,
                                                                   Law.probabilities count weights
                                                                       lane =
                                                                     div one
                                                                       (selection.ofRat ((count +
                                                                         1 : Nat) :
                                                                         Rat)) := fun lane => by
                                                                 show div
                                                                     (Law.laneWeights count weights
                                                                       lane)
                                                                     (weightTotal (count + 1)
                                                                       (Law.laneWeights count
                                                                         weights)) = _
                                                                 rw [ones,
                                                                   Probability.Analysis.Count.Multinomial.weightTotal_one]
                                                               have reciprocal : lt zero
                                                                   (div one
                                                                     (selection.ofRat ((count + 1 :
                                                                       Nat) : Rat))) := by
                                                                 rw [div_eq_mul_inverse, one_mul]
                                                                 exact inverse_of_positive_positive
                                                                   lanes
                                                               rw [← Probability.Analysis.Count.Multinomial.log_product
                                                                   (count + 1) factors]
                                                               simp only [share]
                                                               rw [Probability.Analysis.Count.Multinomial.product_power_constant,
                                                                 reaches,
                                                                 Probability.Analysis.Count.Binomial.log_power
                                                                   reciprocal,
                                                                 log_reciprocal lanes]
                                                               show mul
                                                                   (selection.ofRat (trials : Rat))
                                                                   (neg (logIntegral
                                                                     ((RePPL.Distributions.Functions.Gamma.shiftedNat
                                                                         (.nat count)).eval
                                                                       base _ _).val)) = _
                                                               rw [RePPL.Distributions.Functions.Gamma.shiftedNat_eval
                                                                   (.nat count) _ (by rfl)]
                                                               simp only [phrase_eval] <;> rfl

end RePPL.Distributions.Multinomial.Mass

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
