module

public import Examples.OrnsteinUhlenbeck.Law
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core Ch.Carrier.Base Ch.Surface.Derived.ListLaw
open Ch.Meaning.Space.Types Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.OrnsteinUhlenbeck
open RePPL.Inference.Core RePPL.Inference.Core.Law

noncomputable section

abbrev Input := Env base Γ

def steps (ρ : Input) : Nat := (denoteDecode base .unit ρ.1).length

def stepSize (ρ : Input) : selection.Carrier := ρ.2.1.val

theorem positive (ρ : Input) : lt zero (stepSize ρ) := ρ.2.1.property

def target (step : selection.Carrier → Kernel borel borel) (ρ : Input) : Measure borel :=
  (terminal (step (stepSize ρ)) (steps ρ)).withDensity quadratic

@[implicit_reducible] def process : Answer.Subject (Input → Measure borel) where
  Source := selection.Carrier → Kernel borel borel
  denotes step μ := μ = target step
  functional := fun left right => left.trans right.symm

def accuracy (f : selection.Carrier → ENNReal) (budget : Input → ENNReal)
    (μ : Input → Measure borel) (ν : Family) : Prop :=
  ∀ ρ, TestBound (μ ρ) (read ν ρ) f (budget ρ)

open Inference.Exact.Encoded

abbrev parameters := Encoding.extend (.list .unit)
  (inner := Encoding.extend (.real .positive) (inner := Encoding.closed Encoding.emptyContext))

abbrev sampling := Inference.Exact.Law.weightedSamplerAt (lawEncoding parameters.measurable) (.real .all)

def draws (s : LawAnswer sampling scored) :
    LawFamily (environment Γ) (QuasiBorel.SFinite.Lane (space (.real .all))) :=
  s.witness

variable {f : selection.Carrier → ENNReal} {budget : Input → ENNReal}

def priorBound (f : selection.Carrier → ENNReal) (budget : Input → ENNReal) : Prop :=
  ∀ ρ, TestBound (terminal (transition (stepSize ρ)) (steps ρ))
    (terminal (euler (stepSize ρ)) (steps ρ))
    (fun x => ENNReal.mul (quadratic x) (f x)) (budget ρ)

@[trust_claim] def discretize (mf : ENNRealMeasurable borel f) (bound : priorBound f budget) :
    Answer process (Request.model program (accuracy f budget)) transition :=
  let safe : Ch.Meaning.Safe scored Set.univ := by safe
  have sem := (sem_churchLaw_iff scored _).mpr ⟨safe, rfl⟩
  Answer.model (μ := target transition) rfl sem (fun ρ => by
    rw [scored_law sem]
    exact (TestBound.score quadratic_measurable mf).mpr (bound ρ))

@[trust_claim] def sample (mf : ENNRealMeasurable borel f) (bound : priorBound f budget)
    (s : LawAnswer sampling scored) :
    Answer process (Request.via (accuracy f budget) sampling) transition :=
  (discretize mf bound).through s

@[trust_claim] theorem sample_exhibit (mf : ENNRealMeasurable borel f)
    (bound : priorBound f budget) (s : LawAnswer sampling scored) :
    (sample mf bound s).exhibit = s.exhibit :=
  rfl

@[trust_claim] theorem weighted_reading (mf : ENNRealMeasurable borel f)
    (bound : priorBound f budget) (s : LawAnswer sampling scored) (ρ : Input) :
    ENNReal.Within (lintegral (target transition ρ) f)
      (lintegral (draws s (encode ρ)).val fun lane =>
        ENNReal.mul (ENNReal.finite lane.2) (f (value lane.1))) (budget ρ) := by
  have sat := (discretize mf bound).through_sat s
  rw [show (discretize mf bound).target = target transition from
    (discretize mf bound).denotation] at sat
  refine Inference.Weighted.via_integral (encode := lawEncoding parameters.measurable)
    (result := .real .all) sat ((ρ.2.2, ρ.2.1), ρ.1) (mf.comp value_measurable) ?_
  intro ν related
  erw [← read_integral ν ρ mf]
  exact related ρ

def bias (ρ : Input) : ENNReal := ENNReal.ofReal (excess (stepSize ρ) (steps ρ))

theorem evidence_bound : priorBound (fun _ => ENNReal.one) bias := by
  intro ρ
  simp only [ENNReal.mul_one]
  exact (quadratic_iff (positive ρ) (steps ρ) _).mpr (ENNReal.le_refl _)

@[trust_claim] def approximate : Answer process
    (Request.via (accuracy (fun _ => ENNReal.one) bias) sampling) transition :=
  sample (ENNRealMeasurable.constant _ _) evidence_bound sampler

@[trust_claim] theorem same_code : approximate.exhibit = draw := rfl

@[trust_claim] theorem mean_weight (s : LawAnswer sampling scored) (ρ : Input) :
    ENNReal.Within ENNReal.one
      (lintegral (draws s (encode ρ)).val fun lane => ENNReal.finite lane.2) (bias ρ) := by
  have reading := weighted_reading (ENNRealMeasurable.constant _ _) evidence_bound s ρ
  simp only [ENNReal.mul_one, lintegral_const, target, exact_terminal (positive ρ).1,
    Measure.withDensity_apply _ _ borel.univ, Measure.restrict_univ, stationary_second_moment] at reading
  exact reading

def grid (n : Nat) : Input :=
  (denoteEncode base .unit (List.replicate (n + 1) ()), ⟨mesh n, mesh_positive n⟩, ())

theorem grid_steps (n : Nat) : steps (grid n) = n + 1 := by
  unfold steps grid
  rw [denoteDecode_encode, List.length_replicate]

@[trust_claim] theorem sampler_integral (s : LawAnswer sampling scored) (ρ : Input)
    (mf : ENNRealMeasurable borel f) :
    (lintegral (draws s (encode ρ)).val fun lane =>
      ENNReal.mul (ENNReal.finite lane.2) (f (value lane.1))) =
      lintegral (terminal (euler (stepSize ρ)) (steps ρ))
        (fun x => ENNReal.mul (quadratic x) (f x)) := by
  have law := read_integral s.target ρ mf
  rw [scored_law s.denotation, lintegral_withDensity _ quadratic_measurable mf] at law
  rw [← Ch.Meaning.Square.lintegral_bind_weightedLane _ (mf.comp value_measurable)]
  exact (congrArg (fun ν => lintegral ν.val (fun x => f (value x)))
    (s.satisfaction ((ρ.2.2, ρ.2.1), ρ.1))).trans law.symm

@[trust_claim] theorem expected_weight (s : LawAnswer sampling scored) (ρ : Input) :
    (lintegral (draws s (encode ρ)).val fun lane => ENNReal.finite lane.2) =
      ENNReal.add ENNReal.one (bias ρ) := by
  have identity := sampler_integral s ρ (ENNRealMeasurable.constant borel ENNReal.one)
  simp only [ENNReal.mul_one] at identity
  exact identity.trans (euler_second_moment (positive ρ) _)

@[trust_claim] theorem mean_weight_iff (s : LawAnswer sampling scored) (ρ : Input) (ε : ENNReal) :
    ENNReal.Within ENNReal.one
      (lintegral (draws s (encode ρ)).val fun lane => ENNReal.finite lane.2) ε ↔
      ENNReal.le (bias ρ) ε := by
  rw [expected_weight s ρ]
  exact ENNReal.Within.add_iff trivial

@[trust_claim] theorem biased (s : LawAnswer sampling scored) (n : Nat) :
    (lintegral (draws s (encode (grid n))).val fun lane => ENNReal.finite lane.2) ≠
      ENNReal.one := by
  intro same
  have small := (mean_weight_iff s (grid n) _).mp (ENNReal.Within.zero_iff.mpr same.symm)
  rw [bias, grid_steps] at small
  have vanish := ENNReal.ofReal_eq_zero_iff.mp (ENNReal.eq_zero_of_le_zero small)
  exact (mul_positive (mesh_positive n) (mesh_positive n)).2
    (le_trans (excess_lower _ n) vanish)

@[trust_claim] theorem refined (n : Nat) :
    ENNReal.Within ENNReal.one
      (lintegral (draws sampler (encode (grid n))).val fun lane => ENNReal.finite lane.2)
      (ENNReal.ofReal (mesh n)) :=
  (mean_weight sampler (grid n)).mono
    (ENNReal.ofReal_monotone (excess_upper (mesh_positive n).1 (mesh_small n) _))

end

end Examples.OrnsteinUhlenbeck
