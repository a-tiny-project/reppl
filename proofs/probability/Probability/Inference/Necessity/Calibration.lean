module

public import Probability.Inference.Exchangeability
public import Probability.Inference.Necessity.PseudoMarginal
public import Probability.Inference.Necessity.Weighting
public import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference.Necessity.Calibration

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Exchangeable
open Probability.Inference
open Probability.Inference.Necessity.Weighting (bools fair halfMass lintegral_fair
  fair_probability half_sum_ofRat ofRat_congr)
open Probability.Inference.Necessity.PseudoMarginal (pairs_measurable)

public section

/-- Exact conditional posterior `K(x) = δ_x` for the deterministic-observation
model `z ~ Bernoulli(1/2), x := z`. -/
@[expose] noncomputable def exactPosterior : Kernel bools bools where
  toFun := fun x => Measure.dirac bools x
  measurable := fun _ => ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)

theorem exactPosterior_markov (x : Bool) : Measure.IsProbability (exactPosterior x) :=
  Measure.IsProbability.dirac bools x

/-- Prior-collapse proposal `Q(x) = P_Z = Bernoulli(1/2)` that ignores `x`. -/
@[expose] noncomputable def priorProposal : Kernel bools bools :=
  Kernel.const bools (fair bools true false)

theorem priorProposal_markov (x : Bool) : Measure.IsProbability (priorProposal x) :=
  fair_probability bools true false

/-- The prior-collapse proposal disagrees with the exact posterior at every
observation `x`. -/
@[trust_claim] theorem priorProposal_ne_exactPosterior (x : Bool) :
    priorProposal x ≠ exactPosterior x := by
  intro eq
  have atNot := congrArg (fun m : Measure bools => m (Set.singleton (!x))) eq
  have lhsHalf : priorProposal x (Set.singleton (!x)) = halfMass := by
    cases x
    · show fair bools true false (Set.singleton true) = halfMass
      rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
        Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
        Measure.dirac_apply_of_mem bools true (Space.discrete_measurable (Set.singleton true)) rfl,
        Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable (Set.singleton true)) (fun h => Bool.noConfusion h),
        ENNReal.add_zero, ENNReal.mul_one]
    · show fair bools true false (Set.singleton false) = halfMass
      rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
        Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
        Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h),
        Measure.dirac_apply_of_mem bools false (Space.discrete_measurable (Set.singleton false)) rfl,
        ENNReal.zero_add, ENNReal.mul_one]
  have rhsZero : exactPosterior x (Set.singleton (!x)) = ENNReal.zero := by
    apply Measure.dirac_apply_of_not_mem bools x (Space.discrete_measurable (Set.singleton (!x)))
    cases x <;> intro h <;> exact Bool.noConfusion h
  rw [lhsHalf, rhsZero] at atNot
  have bound : ENNReal.le (ENNReal.ofRat (1 / 2) (by decide +kernel))
      (ENNReal.ofRat 0 (by decide +kernel)) := by
    rw [ENNReal.ofRat_zero]
    exact atNot ▸ ENNReal.le_refl _
  exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)

/-- Necessity Counterexample 1a: marginal coordinate SBC is fooled by prior
collapse. Even though `priorProposal x ≠ exactPosterior x` for every `x`, any
score `f : Bool → ℝ` that ignores `x` produces exact `discreteUniform (L + 1)`
ranks for every `L : Nat`. -/
@[trust_claim] theorem marginal_sbc_fooled_by_prior (f : Bool → Carrier) (L : Nat) :
    (∀ x, priorProposal x ≠ exactPosterior x) ∧
      jointProposalRankMeasure (fair bools true false) exactPosterior priorProposal
        exactPosterior_markov priorProposal_markov
        (s := fun pair => f pair.2)
        (fun {S} _ => pairs_measurable (Set.preimage (fun pair : Bool × Bool => f pair.2) S)) L =
      discreteUniform (L + 1) := by
  refine ⟨priorProposal_ne_exactPosterior, ?_⟩
  let ν := fair bools true false
  have hν : Measure.IsProbability ν := fair_probability bools true false
  let hUSF := Measure.SFinite.ofFinite uniform01_isProbability.to_finite
  let augPrior := Measure.prod ν uniform01 hUSF
  have augPriorProb : Measure.IsProbability augPrior :=
    prod_isProbability hν uniform01_isProbability
  let augPriorSF := Measure.SFinite.ofFinite augPriorProb.to_finite
  let family : Fin (L + 1) → Kernel bools (Space.product bools unitBorel) :=
    Fin.cases (augmentUniformKernel exactPosterior exactPosterior_markov)
      (fun _ => augmentUniformKernel priorProposal priorProposal_markov)
  let famMarkov : ∀ i c, Measure.IsProbability (family i c) := fun i c =>
    Fin.cases (augmentUniformKernel_markov exactPosterior exactPosterior_markov c)
      (fun _ => augmentUniformKernel_markov priorProposal priorProposal_markov c) i
  let famSFin : ∀ i, Kernel.IsSFinite (family i) := fun i => Kernel.IsSFinite.ofMarkov (famMarkov i)
  let tableKernel := Kernel.finProduct (L + 1) family famSFin
  have bindTable : ν.bind tableKernel = power augPrior augPriorSF (L + 1) := by
    rw [power_eq_finProduct augPrior augPriorSF (L + 1)]
    apply Measure.ext
    intro E hE
    rw [Measure.bind_apply ν tableKernel hE, Kernel.finProduct_succ_apply]
    have consMeas : MeasurableMap (Space.product (Space.product bools unitBorel)
          (Space.pi fun _ : Fin L => Space.product bools unitBorel))
        (Space.pi fun _ : Fin (L + 1) => Space.product bools unitBorel)
        (fun pair => (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) :=
      fun {set} => Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product bools unitBorel)
    have preE : (Space.product (Space.product bools unitBorel)
        (Space.pi fun _ : Fin L => Space.product bools unitBorel)).Measurable
        (Set.preimage (fun pair : (Bool × UnitInterval) × (Fin L → Bool × UnitInterval) =>
          (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) E) :=
      consMeas hE
    have consMeasH : MeasurableMap (Space.product (Space.product bools unitBorel)
          (historySpace (Space.product bools unitBorel) L))
        (Space.pi fun _ : Fin (L + 1) => Space.product bools unitBorel)
        (fun pair => (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) :=
      fun {set} => consMeas
    have preEH : (Space.product (Space.product bools unitBorel)
        (historySpace (Space.product bools unitBorel) L)).Measurable
        (Set.preimage (fun pair : (Bool × UnitInterval) × (Fin L → Bool × UnitInterval) =>
          (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) E) :=
      preE
    have fiberExpand : ∀ x : Bool,
        tableKernel x E =
          ((Measure.prod (Measure.prod (Measure.dirac bools x) uniform01 hUSF)
              (power augPrior augPriorSF L) (power_sfinite augPrior augPriorSF L)).map
            (fun pair => (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval))
            consMeasH) E := by
      intro x
      show Kernel.finProduct (L + 1) family famSFin x E = _
      rw [Kernel.finProduct_succ_apply]
      have headEq : family 0 x = Measure.prod (Measure.dirac bools x) uniform01 hUSF :=
        augmentUniformKernel_apply exactPosterior exactPosterior_markov x
      have tailEq : Kernel.finProduct L (fun lane => family lane.succ) (fun lane => famSFin lane.succ) x =
          power augPrior augPriorSF L := by
        rw [power_eq_finProduct augPrior augPriorSF L]
        exact Kernel.finProduct_congr_at L _ _ _ _ x () (fun _ => augmentUniformKernel_apply priorProposal priorProposal_markov x)
      have prodEq : Measure.prod (family 0 x)
            (Kernel.finProduct L (fun lane => family lane.succ) (fun lane => famSFin lane.succ) x)
            ((Kernel.IsSFinite.finProduct L (fun lane => family lane.succ) (fun lane => famSFin lane.succ)).measure x) =
          Measure.prod (Measure.prod (Measure.dirac bools x) uniform01 hUSF)
            (power augPrior augPriorSF L) (power_sfinite augPrior augPriorSF L) := by
        rw [headEq]
        exact Measure.prod_congr_right _ _ (power_sfinite augPrior augPriorSF L) tailEq
      exact congrArg (fun m : Measure _ => (m.map _ consMeas) E) prodEq
    let g : Bool × UnitInterval → ENNReal := fun a =>
      (power augPrior augPriorSF L)
        (Set.preimage (fun b => (a, b))
          (Set.preimage (fun pair : (Bool × UnitInterval) × (Fin L → Bool × UnitInterval) =>
            (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) E))
    have gMeas : ENNRealMeasurable (Space.product bools unitBorel) g :=
      Kernel.section_apply_measurable (Kernel.const _ (power augPrior augPriorSF L))
        (Kernel.IsSFinite.const _ (power_sfinite augPrior augPriorSF L)) preEH
    have fiberLint : ∀ x : Bool,
        tableKernel x E = lintegral uniform01 (fun u => g (x, u)) := by
      intro x
      rw [fiberExpand x, Measure.map_apply _ _ consMeasH hE, Measure.prod_apply _ _ _ preEH,
        lintegral_prod _ _ _ gMeas,
        lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
    have rhsProdEq : Measure.prod
          ((Kernel.const (Space.discrete Unit) augPrior) ())
          (Kernel.finProduct L (fun _ => Kernel.const (Space.discrete Unit) augPrior)
            (fun _ => Kernel.IsSFinite.const _ augPriorSF) ())
          ((Kernel.IsSFinite.finProduct L (fun _ => Kernel.const (Space.discrete Unit) augPrior)
            (fun _ => Kernel.IsSFinite.const _ augPriorSF)).measure ()) =
        Measure.prod augPrior (power augPrior augPriorSF L) (power_sfinite augPrior augPriorSF L) :=
      Measure.prod_congr_right augPrior _ (power_sfinite augPrior augPriorSF L)
        (power_eq_finProduct augPrior augPriorSF L).symm
    have rhsEval : (Measure.prod augPrior (power augPrior augPriorSF L) (power_sfinite augPrior augPriorSF L))
          (Set.preimage (fun pair : (Bool × UnitInterval) × (Fin L → Bool × UnitInterval) =>
            (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) E) =
        lintegral ν (fun input => lintegral uniform01 (fun u => g (input, u))) := by
      rw [Measure.prod_apply augPrior (power augPrior augPriorSF L) (power_sfinite augPrior augPriorSF L) preEH,
        lintegral_prod ν uniform01 hUSF gMeas]
    rw [lintegral_congr ν fiberLint, Measure.map_apply _ _ consMeas hE]
    have rhsStep := congrArg (fun m : Measure _ => m
        (Set.preimage (fun pair : (Bool × UnitInterval) × (Fin L → Bool × UnitInterval) =>
          (Fin.cases pair.1 pair.2 : Fin (L + 1) → Bool × UnitInterval)) E)) rhsProdEq
    exact rhsEval.symm.trans rhsStep.symm
  have pushEq : jointProposalRankMeasure ν exactPosterior priorProposal
        exactPosterior_markov priorProposal_markov
        (s := fun pair => f pair.2)
        (fun {S} _ => pairs_measurable (Set.preimage (fun pair : Bool × Bool => f pair.2) S)) L =
      (ν.bind tableKernel).map (lexRank f) (lexRank_measurable (MeasurableMap.from_discrete borel f)) := by
    have mapMeas : MeasurableMap (Space.product bools (Space.pi fun _ : Fin (L + 1) => Space.product bools unitBorel))
        (Space.discrete (Fin (L + 1))) (fun pair => lexRank (fun y => f y) pair.2) :=
      fun {set} => jointLexRank_measurable (s := fun pair : Bool × Bool => f pair.2)
        (fun {S} _ => pairs_measurable (Set.preimage (fun pair : Bool × Bool => f pair.2) S))
    have lrMeas : MeasurableMap (Space.pi fun _ : Fin (L + 1) => Space.product bools unitBorel)
        (Space.discrete (Fin (L + 1))) (lexRank f) :=
      fun {set} => lexRank_measurable (MeasurableMap.from_discrete borel f)
    apply Measure.ext
    intro S hS
    change ((ν.semiproduct tableKernel (Kernel.IsSFinite.finProduct (L + 1) family famSFin)).map
        (fun pair => lexRank (fun y => f y) pair.2) mapMeas) S =
      ((ν.bind tableKernel).map (lexRank f) lrMeas) S
    rw [Measure.map_apply _ _ mapMeas hS,
      Measure.semiproduct_apply _ _ _ (mapMeas hS),
      Measure.map_apply _ _ lrMeas hS,
      Measure.bind_apply ν tableKernel (lrMeas hS)]
    rfl
  rw [pushEq, bindTable]
  exact lexRank_uniform hν (MeasurableMap.from_discrete borel f) L

/-- Joint `x`-dependent match score: `1` if `z = x`, else `0`. -/
@[expose] noncomputable def matchScore (pair : Bool × Bool) : Carrier :=
  if pair.1 = pair.2 then one else zero

theorem matchScore_measurable : MeasurableMap (Space.product bools bools) borel matchScore :=
  fun {S} _ => pairs_measurable (Set.preimage matchScore S)

private theorem uniform01_lt_prob :
    (Measure.prod uniform01 uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite))
      (fun pair : UnitInterval × UnitInterval => lt pair.1.val pair.2.val) = halfMass := by
  let hUSF := Measure.SFinite.ofFinite uniform01_isProbability.to_finite
  let U2 := Measure.prod uniform01 uniform01 hUSF
  have U2Prob : Measure.IsProbability U2 :=
    prod_isProbability uniform01_isProbability uniform01_isProbability
  let A : Set (UnitInterval × UnitInterval) := fun pair => lt pair.1.val pair.2.val
  let B : Set (UnitInterval × UnitInterval) := fun pair => lt pair.2.val pair.1.val
  let D : Set (UnitInterval × UnitInterval) := fun pair => pair.1 = pair.2
  have f1 : MeasurableMap (Space.product unitBorel unitBorel) borel (fun pair => pair.1.val) :=
    MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel)
  have f2 : MeasurableMap (Space.product unitBorel unitBorel) borel (fun pair => pair.2.val) :=
    MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel)
  have AMeas : (Space.product unitBorel unitBorel).Measurable A := measurable_lt f1 f2
  have BMeas : (Space.product unitBorel unitBorel).Measurable B := measurable_lt f2 f1
  have DMeas : (Space.product unitBorel unitBorel).Measurable D := by
    have eqSet : D = Set.inter (fun pair : UnitInterval × UnitInterval => le pair.1.val pair.2.val)
        (fun pair : UnitInterval × UnitInterval => le pair.2.val pair.1.val) :=
      Set.ext fun pair => ⟨fun h => ⟨by dsimp only; rw [h]; exact le_refl _,
          by dsimp only; rw [h]; exact le_refl _⟩,
        fun ⟨h1, h2⟩ => Subtype.ext (le_antisymm h1 h2)⟩
    rw [eqSet]; exact (Space.product unitBorel unitBorel).inter (measurable_le f1 f2) (measurable_le f2 f1)
  have BSwap : U2 B = U2 A := by
    have swapEq : U2.map (fun p => (p.2, p.1)) (Space.swap_measurable unitBorel unitBorel) = U2 :=
      Measure.prod_swap hUSF hUSF
    calc
      U2 B = U2 (Set.preimage (fun p => (p.2, p.1)) A) := rfl
      _ = (U2.map (fun p => (p.2, p.1)) (Space.swap_measurable unitBorel unitBorel)) A :=
          (Measure.map_apply U2 _ _ AMeas).symm
      _ = U2 A := by rw [swapEq]
  have DZero : U2 D = ENNReal.zero := by
    rw [Measure.prod_apply uniform01 uniform01 hUSF DMeas]
    have z : (fun u : UnitInterval => uniform01 (Set.preimage (fun v => (u, v)) D)) = fun _ => ENNReal.zero := by
      funext u
      have eqS : Set.preimage (fun v : UnitInterval => (u, v)) D = Set.singleton u :=
        Set.ext fun v => ⟨fun h => h.symm, fun h => h.symm⟩
      rw [eqS, uniform01_singleton u]
    rw [z, lintegral_zero]
  have cover : Set.union (Set.union A B) D = Set.univ := by
    apply Set.ext
    intro pair
    constructor
    · intro _; exact True.intro
    · intro _
      rcases le_total pair.1.val pair.2.val with hle | hge
      · by_cases heq : pair.1.val = pair.2.val
        · exact Or.inr (Subtype.ext heq)
        · exact Or.inl (Or.inl ⟨hle, fun rev => heq (le_antisymm hle rev)⟩)
      · by_cases heq : pair.2.val = pair.1.val
        · exact Or.inr (Subtype.ext heq.symm)
        · exact Or.inl (Or.inr ⟨hge, fun rev => heq (le_antisymm hge rev)⟩)
  have disjAB : Set.Disjoint A B := fun _ h1 h2 => h1.2 h2.1
  have disjABD : Set.Disjoint (Set.union A B) D := fun _ hAB hD => by
    rcases hAB with h1 | h2
    · exact h1.2 (by rw [hD]; exact le_refl _)
    · exact h2.2 (by rw [hD]; exact le_refl _)
  have sumOne : ENNReal.add (U2 A) (U2 A) = ENNReal.one := by
    calc
      ENNReal.add (U2 A) (U2 A) = ENNReal.add (U2 A) (U2 B) := by rw [BSwap]
      _ = ENNReal.add (U2 (Set.union A B)) (U2 D) := by
          rw [Measure.union_disjoint U2 AMeas BMeas disjAB, DZero, ENNReal.add_zero]
      _ = U2 (Set.union (Set.union A B) D) :=
          (Measure.union_disjoint U2 ((Space.product unitBorel unitBorel).union AMeas BMeas) DMeas disjABD).symm
      _ = ENNReal.one := by rw [cover, U2Prob.univ_eq_one]
  have halfTwo : ENNReal.mul halfMass (ENNReal.add (U2 A) (U2 A)) = U2 A := by
    have twoA : ENNReal.add (U2 A) (U2 A) = ENNReal.mul (ENNReal.ofRat 2 (by decide +kernel)) (U2 A) := by
      rw [ENNReal.mul_comm, ofRat_congr (show (2 : Rat) = 1 + 1 by decide +kernel) _ (by decide +kernel),
        ENNReal.ofRat_add 1 1 (by decide +kernel) (by decide +kernel),
        ENNReal.ofRat_one, ENNReal.mul_add, ENNReal.mul_one]
    rw [twoA, ← ENNReal.mul_assoc, halfMass,
      ← ENNReal.ofRat_mul _ _ (by decide +kernel) (by decide +kernel),
      ofRat_congr (show (1 / 2 : Rat) * 2 = 1 by decide +kernel) _ (by decide +kernel),
      ENNReal.ofRat_one, ENNReal.one_mul]
  rw [← halfTwo, sumOne, ENNReal.mul_one]

/-- Necessity Counterexample 1b: a joint `x`-dependent score detects prior
collapse immediately. At `L = 1`, `matchScore` assigns mass `1/4 ≠ 1/2` to
rank `0`, refuting uniformity. -/
@[trust_claim] theorem joint_score_detects_prior :
    jointProposalRankMeasure (fair bools true false) exactPosterior priorProposal
      exactPosterior_markov priorProposal_markov matchScore_measurable 1
      (fun r => r = 0) = ENNReal.ofRat (1 / 4) (by decide +kernel) ∧
    jointProposalRankMeasure (fair bools true false) exactPosterior priorProposal
      exactPosterior_markov priorProposal_markov matchScore_measurable 1 ≠
      discreteUniform 2 := by
  let ν := fair bools true false
  let hUSF := Measure.SFinite.ofFinite uniform01_isProbability.to_finite
  let augPrior := Measure.prod ν uniform01 hUSF
  let family : Fin 2 → Kernel bools (Space.product bools unitBorel) :=
    Fin.cases (augmentUniformKernel exactPosterior exactPosterior_markov)
      (fun _ => augmentUniformKernel priorProposal priorProposal_markov)
  let famMarkov : ∀ i c, Measure.IsProbability (family i c) := fun i c =>
    Fin.cases (augmentUniformKernel_markov exactPosterior exactPosterior_markov c)
      (fun _ => augmentUniformKernel_markov priorProposal priorProposal_markov c) i
  let famSFin : ∀ i, Kernel.IsSFinite (family i) := fun i => Kernel.IsSFinite.ofMarkov (famMarkov i)
  let tableKernel := Kernel.finProduct 2 family famSFin
  have rank0Char : ∀ (x : Bool) (u0 u1 : UnitInterval) (y1 : Bool),
      lexRank (fun y => matchScore (x, y))
        (Fin.cases (x, u0) (fun _ : Fin 1 => (y1, u1))) = 0 ↔
      y1 = x ∧ ¬ lt u1.val u0.val := by
    classical
    intro x u0 u1 y1
    let tbl : Fin 2 → Bool × UnitInterval := Fin.cases (x, u0) (fun _ => (y1, u1))
    have hRange : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide +kernel
    constructor
    · intro h0
      have val0 : lexRankNat (fun y => matchScore (x, y)) tbl 0 = 0 := congrArg Fin.val h0
      unfold lexRankNat at val0
      rw [hRange, List.filter_cons, decide_eq_false (lexLt_irrefl _), List.filter_cons,
        List.filter_nil] at val0
      have notLt1 : ¬ lexLt (matchScore (x, y1), u1) (matchScore (x, x), u0) := by
        intro hLt
        have hEq : decide (lexLt (matchScore (x, (tbl 1).1), (tbl 1).2)
            (matchScore (x, (tbl 0).1), (tbl 0).2)) = true := decide_eq_true hLt
        rw [hEq] at val0
        simp only [Bool.false_eq_true, ↓reduceIte] at val0
        exact Nat.succ_ne_zero 0 val0
      have yEqX : y1 = x := by
        apply Classical.byContradiction
        intro hne
        apply notLt1
        left
        show lt (if x = y1 then one else zero) (if x = x then one else zero)
        rw [ite_eq_right (fun eq => hne eq.symm), ite_eq_left rfl]
        exact one_positive
      refine ⟨yEqX, fun hU => notLt1 (Or.inr ⟨?_, hU⟩)⟩
      rw [yEqX]
    · rintro ⟨hy, notU⟩
      subst hy
      apply Fin.ext
      show lexRankNat (fun y => matchScore (y1, y)) tbl 0 = 0
      unfold lexRankNat
      rw [hRange, List.filter_cons, decide_eq_false (lexLt_irrefl _), List.filter_cons,
        List.filter_nil]
      have notLt : ¬ lexLt (matchScore (y1, (tbl 1).1), (tbl 1).2)
          (matchScore (y1, (tbl 0).1), (tbl 0).2) := by
        rintro (hS | ⟨_, hU⟩)
        · exact hS.2 (le_refl _)
        · exact notU hU
      rw [decide_eq_false notLt]
      rfl
  have fiberQuarter : ∀ x : Bool,
      tableKernel x (Set.preimage (lexRank (fun y => matchScore (x, y))) (fun r => r = 0)) =
        ENNReal.ofRat (1 / 4) (by decide +kernel) := by
    intro x
    let E : Set (Fin 2 → Bool × UnitInterval) :=
      Set.preimage (lexRank (fun y => matchScore (x, y))) (fun r => r = 0)
    have EMeas : (Space.pi fun _ : Fin 2 => Space.product bools unitBorel).Measurable E :=
      lexRank_measurable (MeasurableMap.from_discrete borel (fun y => matchScore (x, y)))
        (Space.discrete_measurable _)
    show Kernel.finProduct 2 family famSFin x E = _
    rw [Kernel.finProduct_succ_apply, Measure.map_apply _ _ _ EMeas]
    have headEq : family 0 x = Measure.prod (Measure.dirac bools x) uniform01 hUSF :=
      augmentUniformKernel_apply exactPosterior exactPosterior_markov x
    have tailEq : Kernel.finProduct 1 (fun l => family l.succ) (fun l => famSFin l.succ) x =
        augPrior.map (fun v _ => v) (Space.pi_measurable fun _ => MeasurableMap.identity _) := by
      have f1Eq : family (0 : Fin 1).succ x = augPrior :=
        augmentUniformKernel_apply priorProposal priorProposal_markov x
      have tail0Eq : Kernel.finProduct 0 (fun lane => family lane.succ.succ)
          (fun lane => famSFin lane.succ.succ) x =
          Measure.dirac (Space.pi fun _ : Fin 0 => Space.product bools unitBorel) (fun i => i.elim0) :=
        Kernel.finProduct_dirac 0 _ _ (values := fun i => i.elim0) fun i => i.elim0
      have prod1Eq : Measure.prod (family (0 : Fin 1).succ x)
            (Kernel.finProduct 0 (fun lane => family lane.succ.succ) (fun lane => famSFin lane.succ.succ) x)
            ((Kernel.IsSFinite.finProduct 0 (fun lane => family lane.succ.succ)
              (fun lane => famSFin lane.succ.succ)).measure x) =
          Measure.prod augPrior
            (Measure.dirac (Space.pi fun _ : Fin 0 => Space.product bools unitBorel) (fun i => i.elim0))
            (Measure.SFinite.ofFinite (Measure.IsProbability.dirac _ _).to_finite) := by
        rw [f1Eq]
        exact Measure.prod_congr_right augPrior _ _ tail0Eq
      rw [Kernel.finProduct_succ_apply, prod1Eq]
      apply Measure.ext
      intro S hS
      rw [Measure.map_apply _ _ _ hS, Measure.map_apply _ _ _ hS,
        Measure.prod_apply _ _ _ (Kernel.cons_measurable _ hS)]
      have diracSlice : ∀ v : Bool × UnitInterval,
          Measure.dirac (Space.pi fun _ : Fin 0 => Space.product bools unitBorel) (fun i => i.elim0)
            (Set.preimage (fun w => (v, w)) (Set.preimage (fun p => Fin.cases p.1 p.2) S)) =
          ennrealIndicator (Set.preimage (fun v _ => v) S) (fun _ => ENNReal.one) v := by
        intro v
        have eqFn : (Fin.cases v (fun i : Fin 0 => i.elim0) : Fin 1 → Bool × UnitInterval) = fun _ => v := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact j.elim0
        classical
        by_cases hv : S (fun _ => v)
        · rw [ennrealIndicator_of_mem (region := Set.preimage (fun v _ => v) S) hv]
          apply Measure.dirac_apply_of_mem _ _ (Kernel.pair_left_measurable v (Kernel.cons_measurable _ hS))
          change S (Fin.cases v (fun i => i.elim0))
          rw [eqFn]
          exact hv
        · rw [ennrealIndicator_of_not_mem (region := Set.preimage (fun v _ => v) S) hv]
          apply Measure.dirac_apply_of_not_mem _ _ (Kernel.pair_left_measurable v (Kernel.cons_measurable _ hS))
          intro mem
          change S (Fin.cases v (fun i => i.elim0)) at mem
          rw [eqFn] at mem
          exact hv mem
      rw [lintegral_congr augPrior diracSlice,
        lintegral_indicator augPrior _ (Space.pi_measurable (fun _ => MeasurableMap.identity _) hS),
        lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]
    rw [headEq, Measure.prod_congr_right _ _
      (Measure.SFinite.ofFinite ((prod_isProbability (fair_probability bools true false)
        uniform01_isProbability).map _ _).to_finite) tailEq]
    have preMeas : (Space.product (Space.product bools unitBorel)
        (Space.pi fun _ : Fin 1 => Space.product bools unitBorel)).Measurable
        (Set.preimage (fun p => Fin.cases p.1 p.2) E) := Kernel.cons_measurable _ EMeas
    rw [Measure.prod_apply _ _ _ preMeas]
    have innerEval : ∀ p0 : Bool × UnitInterval,
        (augPrior.map (fun v _ => v) (Space.pi_measurable fun _ => MeasurableMap.identity _))
          (Set.preimage (fun p1 => (p0, p1)) (Set.preimage (fun p => Fin.cases p.1 p.2) E)) =
        augPrior (fun p1 => lexRank (fun y => matchScore (x, y)) (Fin.cases p0 (fun _ : Fin 1 => p1)) = 0) := by
      intro p0
      rw [Measure.map_apply _ _ _ (Kernel.pair_left_measurable p0 preMeas)]
      rfl
    rw [lintegral_congr _ innerEval]
    let mappedPrior := augPrior.map (fun v (_ : Fin 1) => v)
      (Space.pi_measurable fun _ => MeasurableMap.identity _)
    have mappedPriorProb : Measure.IsProbability mappedPrior :=
      (prod_isProbability (fair_probability bools true false) uniform01_isProbability).map
        (fun v (_ : Fin 1) => v) (Space.pi_measurable fun _ => MeasurableMap.identity _)
    have outerMeas : ENNRealMeasurable (Space.product bools unitBorel)
        (fun p0 => augPrior (fun p1 => lexRank (fun y => matchScore (x, y)) (Fin.cases p0 (fun _ : Fin 1 => p1)) = 0)) := by
      have eqSec : (fun p0 => augPrior (fun p1 => lexRank (fun y => matchScore (x, y)) (Fin.cases p0 (fun _ : Fin 1 => p1)) = 0)) =
          fun p0 => mappedPrior
            (Set.preimage (fun p1 => (p0, p1)) (Set.preimage (fun p => Fin.cases p.1 p.2) E)) :=
        funext fun p0 => (innerEval p0).symm
      rw [eqSec]
      exact Kernel.section_apply_measurable (Kernel.const (Space.product bools unitBorel) mappedPrior)
        (Kernel.IsSFinite.const (Space.product bools unitBorel) (Measure.SFinite.ofFinite mappedPriorProb.to_finite))
        preMeas
    rw [lintegral_prod _ _ _ outerMeas,
      lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
    have atX : ∀ u0 : UnitInterval,
        augPrior (fun p1 => lexRank (fun y => matchScore (x, y)) (Fin.cases (x, u0) (fun _ : Fin 1 => p1)) = 0) =
          ENNReal.mul halfMass (uniform01 (fun u1 => ¬ lt u1.val u0.val)) := by
      intro u0
      have eqPred : (fun p1 : Bool × UnitInterval =>
            lexRank (fun y => matchScore (x, y)) (Fin.cases (x, u0) (fun _ : Fin 1 => p1)) = 0) =
          fun p1 => p1.1 = x ∧ ¬ lt p1.2.val u0.val :=
        Set.ext fun p1 => rank0Char x u0 p1.2 p1.1
      rw [eqPred]
      have predMeas : (Space.product bools unitBorel).Measurable (fun p1 : Bool × UnitInterval =>
          p1.1 = x ∧ ¬ lt p1.2.val u0.val) :=
        (Space.product bools unitBorel).inter
          (Space.first_measurable bools unitBorel (Space.discrete_measurable (fun b => b = x)))
          (Space.second_measurable bools unitBorel
            (unitBorel.complement (unitInclusion_measurable (measurable_iio u0.val))))
      rw [Measure.prod_apply ν uniform01 hUSF predMeas]
      have sliceEq : (fun y1 : Bool => uniform01 (Set.preimage (fun u1 => (y1, u1))
            (fun p1 => p1.1 = x ∧ ¬ lt p1.2.val u0.val))) =
          fun y1 => if y1 = x then uniform01 (fun u1 => ¬ lt u1.val u0.val) else ENNReal.zero := by
        funext y1
        by_cases hy : y1 = x
        · rw [ite_eq_left hy]
          have sEq : Set.preimage (fun u1 : UnitInterval => (y1, u1))
              (fun p1 => p1.1 = x ∧ ¬ lt p1.2.val u0.val) = fun u1 => ¬ lt u1.val u0.val :=
            Set.ext fun u1 => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
          rw [sEq]
        · rw [ite_eq_right hy]
          have sEq : Set.preimage (fun u1 : UnitInterval => (y1, u1))
              (fun p1 => p1.1 = x ∧ ¬ lt p1.2.val u0.val) = Set.empty :=
            Set.ext fun u1 => ⟨fun h => hy h.1, False.elim⟩
          rw [sEq, Measure.empty_apply]
      rw [sliceEq, lintegral_fair bools true false (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
      cases x
      · rw [ite_eq_right (by decide), ite_eq_left rfl, ENNReal.zero_add]
      · rw [ite_eq_left rfl, ite_eq_right (by decide), ENNReal.add_zero]
    rw [lintegral_congr uniform01 atX]
    have uMeas : ENNRealMeasurable unitBorel (fun u0 : UnitInterval => uniform01 (fun u1 => ¬ lt u1.val u0.val)) := by
      have compMeas : (Space.product unitBorel unitBorel).Measurable
          (fun pair : UnitInterval × UnitInterval => ¬ lt pair.2.val pair.1.val) :=
        (Space.product unitBorel unitBorel).complement
          (measurable_lt
            (MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel))
            (MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel)))
      exact Kernel.section_apply_measurable (Kernel.const unitBorel uniform01)
        (Kernel.IsSFinite.const unitBorel hUSF) compMeas
    rw [lintegral_smul uniform01 halfMass uMeas]
    have intHalf : lintegral uniform01 (fun u0 : UnitInterval => uniform01 (fun u1 => ¬ lt u1.val u0.val)) = halfMass := by
      have compMeas : (Space.product unitBorel unitBorel).Measurable
          (fun pair : UnitInterval × UnitInterval => ¬ lt pair.2.val pair.1.val) :=
        (Space.product unitBorel unitBorel).complement
          (measurable_lt
            (MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel))
            (MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel)))
      have ltMeas : (Space.product unitBorel unitBorel).Measurable
          (fun pair : UnitInterval × UnitInterval => lt pair.2.val pair.1.val) :=
        measurable_lt
          (MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel))
          (MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel))
      have asProd : lintegral uniform01 (fun u0 : UnitInterval => uniform01 (fun u1 => ¬ lt u1.val u0.val)) =
          (Measure.prod uniform01 uniform01 hUSF)
            (fun pair : UnitInterval × UnitInterval => ¬ lt pair.2.val pair.1.val) :=
        (Measure.prod_apply uniform01 uniform01 hUSF compMeas).symm
      rw [asProd]
      let U2 := Measure.prod uniform01 uniform01 hUSF
      have ltHalf : U2 (fun pair : UnitInterval × UnitInterval => lt pair.2.val pair.1.val) = halfMass := by
        have swapEq : U2.map (fun p => (p.2, p.1)) (Space.swap_measurable unitBorel unitBorel) = U2 :=
          Measure.prod_swap hUSF hUSF
        have ltMeas1 : (Space.product unitBorel unitBorel).Measurable
            (fun pair : UnitInterval × UnitInterval => lt pair.1.val pair.2.val) :=
          measurable_lt
            (MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel))
            (MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel))
        calc
          U2 (fun pair => lt pair.2.val pair.1.val) =
              (U2.map (fun p => (p.2, p.1)) (Space.swap_measurable unitBorel unitBorel))
                (fun pair => lt pair.1.val pair.2.val) :=
            (Measure.map_apply U2 (fun p => (p.2, p.1)) (Space.swap_measurable unitBorel unitBorel) ltMeas1).symm
          _ = halfMass := by rw [swapEq]; exact uniform01_lt_prob
      have addOne : ENNReal.add (U2 (fun pair => ¬ lt pair.2.val pair.1.val))
          (U2 (fun pair => lt pair.2.val pair.1.val)) = ENNReal.one := by
        have disj : Set.Disjoint (fun pair : UnitInterval × UnitInterval => ¬ lt pair.2.val pair.1.val)
            (fun pair => lt pair.2.val pair.1.val) := fun _ h1 h2 => h1 h2
        have unionU : Set.union (fun pair : UnitInterval × UnitInterval => ¬ lt pair.2.val pair.1.val)
            (fun pair => lt pair.2.val pair.1.val) = Set.univ := by
          apply Set.ext
          intro pair
          classical
          exact ⟨fun _ => True.intro, fun _ => by by_cases h : lt pair.2.val pair.1.val; exact Or.inr h; exact Or.inl h⟩
        rw [← Measure.union_disjoint U2 compMeas ltMeas disj, unionU,
          (prod_isProbability uniform01_isProbability uniform01_isProbability).univ_eq_one]
      rw [ltHalf] at addOne
      have halfPlusHalf : ENNReal.add halfMass halfMass = ENNReal.one := by
        rw [halfMass, ← ENNReal.ofRat_add _ _ (by decide +kernel) (by decide +kernel),
          ofRat_congr (show (1 / 2 : Rat) + 1 / 2 = 1 by decide +kernel) _ (by decide +kernel),
          ENNReal.ofRat_one]
      exact ENNReal.add_right_cancel_of_finite (factor := halfMass) True.intro
        (addOne.trans halfPlusHalf.symm)
    rw [intHalf, halfMass, ← ENNReal.ofRat_mul _ _ (by decide +kernel) (by decide +kernel)]
    exact ofRat_congr (by decide +kernel) _ _
  have massQuarter : jointProposalRankMeasure ν exactPosterior priorProposal
      exactPosterior_markov priorProposal_markov matchScore_measurable 1 (fun r => r = 0) =
      ENNReal.ofRat (1 / 4) (by decide +kernel) := by
    have mapMeas : MeasurableMap (Space.product bools (Space.pi fun _ : Fin 2 => Space.product bools unitBorel))
        (Space.discrete (Fin 2)) (fun pair => lexRank (fun y => matchScore (pair.1, y)) pair.2) :=
      fun {set} => jointLexRank_measurable matchScore_measurable
    change ((ν.semiproduct tableKernel (Kernel.IsSFinite.finProduct 2 family famSFin)).map
        (fun pair => lexRank (fun y => matchScore (pair.1, y)) pair.2) mapMeas) (fun r => r = 0) = _
    rw [Measure.map_apply _ _ mapMeas (Space.discrete_measurable _),
      Measure.semiproduct_apply _ _ _ (mapMeas (Space.discrete_measurable _))]
    have eqConst : (fun x : Bool => tableKernel x (Set.preimage (lexRank (fun y => matchScore (x, y))) (fun r => r = 0))) =
        fun _ => ENNReal.ofRat (1 / 4) (by decide +kernel) := funext fiberQuarter
    change lintegral ν (fun x => tableKernel x (Set.preimage (lexRank (fun y => matchScore (x, y))) (fun r => r = 0))) = _
    rw [eqConst, lintegral_const, (fair_probability bools true false).univ_eq_one, ENNReal.mul_one]
  refine ⟨massQuarter, fun eqUnif => ?_⟩
  have at0 := congrArg (fun m : Measure _ => m (fun r => r = 0)) eqUnif
  rw [massQuarter, discreteUniform_singleton 1 0] at at0
  have denom2 : NNReal.additiveLaws.listSum ((List.finRange 2).map (fun _ => NNReal.one)) =
      NNReal.ofRat 2 (by decide +kernel) := by
    have hR : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide +kernel
    rw [hR]
    apply NNReal.ext
    show add one (add one zero) = (NNReal.ofRat 2 _).toReal
    rw [add_zero, one_add_one, NNReal.toReal_ofRat]
  rw [denom2] at at0
  have divHalf : ENNReal.finite (NNReal.div NNReal.one (NNReal.ofRat 2 (by decide +kernel))) =
      ENNReal.ofRat (1 / 2) (by decide +kernel) := by
    apply congrArg ENNReal.finite
    apply NNReal.ext
    rw [NNReal.toReal_div, NNReal.toReal_one, NNReal.toReal_ofRat, NNReal.toReal_ofRat,
      ← ofRat_one, ← ofRat_div 1 2]
  rw [divHalf] at at0
  have bound : ENNReal.le (ENNReal.ofRat (1 / 2) (by decide +kernel))
      (ENNReal.ofRat (1 / 4) (by decide +kernel)) := at0.symm ▸ ENNReal.le_refl _
  exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)

/-- Strict rank without random tie-breaking: count of slots `j` with `s(Y_j) < s(Y_0)`. -/
@[expose] noncomputable def rawRank {α : Type} {L : Nat} (s : α → Carrier)
    (table : Fin (L + 1) → α) : Fin (L + 1) := by
  classical
  let count := ((List.finRange (L + 1)).filter fun j => decide (lt (s (table j)) (s (table 0)))).length
  have hlt : count < L + 1 := by
    have helper : ∀ (l : List (Fin (L + 1))) (p : Fin (L + 1) → Bool),
        (0 : Fin (L + 1)) ∈ l → p 0 = false → (l.filter p).length < l.length := by
      intro l p
      induction l with
      | nil => intro h; cases h
      | cons a t ih =>
          intro hmem hp0
          rw [List.filter_cons, List.length_cons]
          cases hmem with
          | head _ =>
              rw [hp0]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact Nat.lt_succ_of_le (List.length_filter_le p t)
          | tail _ ht =>
              cases hpa : p a
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_of_le (Nat.le_of_lt (ih ht hp0))
              · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_lt_succ (ih ht hp0)
    exact Nat.lt_of_lt_of_eq
      (helper (List.finRange (L + 1)) _ (List.mem_finRange 0)
        (decide_eq_false (fun h => h.2 (le_refl _))))
      List.length_finRange
  exact ⟨count, hlt⟩

theorem history_bool_measurable (n : Nat) (S : Set (Fin n → Bool)) :
    (historySpace bools n).Measurable S := by
  induction n with
  | zero =>
      have pt : ∀ h : Fin 0 → Bool, h = empty := fun h => funext fun i => i.elim0
      classical
      by_cases h0 : S empty
      · have : S = Set.univ := Set.ext fun h => ⟨fun _ => True.intro, fun _ => pt h ▸ h0⟩
        rw [this]; exact (historySpace bools 0).univ
      · have : S = Set.empty := Set.ext fun h => ⟨fun m => h0 (pt h ▸ m), False.elim⟩
        rw [this]; exact (historySpace bools 0).empty
  | succ k ih =>
      let split : (Fin (k + 1) → Bool) → (Fin k → Bool) × Bool :=
        fun h => (fun i => h i.castSucc, h (Fin.last k))
      have splitMeas : MeasurableMap (historySpace bools (k + 1))
          (Space.product (historySpace bools k) bools) split :=
        Space.pair_measurable (Space.pi_reindex (fun _ => bools) Fin.castSucc)
          (Space.coordinate_measurable (fun _ => bools) (Fin.last k))
      have uEq : S = Set.preimage split
          (Set.union
            (Set.product (fun h => S (snoc h true)) (Set.singleton true))
            (Set.product (fun h => S (snoc h false)) (Set.singleton false))) := by
        apply Set.ext
        intro h
        constructor
        · intro m
          cases hl : h (Fin.last k)
          · right; refine ⟨?_, hl⟩
            change S (snoc (fun i => h i.castSucc) false)
            rw [← hl, snoc_init_last]; exact m
          · left; refine ⟨?_, hl⟩
            change S (snoc (fun i => h i.castSucc) true)
            rw [← hl, snoc_init_last]; exact m
        · intro m
          rcases m with ⟨m1, h1⟩ | ⟨m2, h2⟩
          · have eqL : h (Fin.last k) = true := h1
            change S (snoc (fun i => h i.castSucc) true) at m1
            rw [← eqL, snoc_init_last] at m1
            exact m1
          · have eqL : h (Fin.last k) = false := h2
            change S (snoc (fun i => h i.castSucc) false) at m2
            rw [← eqL, snoc_init_last] at m2
            exact m2
      rw [uEq]
      exact splitMeas ((Space.product (historySpace bools k) bools).union
        (Space.product_set_measurable _ _ (ih _) (Space.discrete_measurable _))
        (Space.product_set_measurable _ _ (ih _) (Space.discrete_measurable _)))

/-- Necessity Counterexample 2a: without random tie-breaking, a Dirac law puts
mass `1 ≠ 1/2` on rank `0` for every score `s`. -/
@[trust_claim] theorem untiebroken_dirac_nonuniform (s : Bool → Carrier) :
    let μ := Measure.dirac bools true
    let hμ := Measure.IsProbability.dirac bools true
    let law := (power μ (Measure.SFinite.ofFinite hμ.to_finite) 2).map
      (rawRank s) (fun {_} _ => history_bool_measurable 2 _)
    law (fun r => r = 0) = ENNReal.one ∧ law ≠ discreteUniform 2 := by
  intro μ hμ law
  have powerDirac : power μ (Measure.SFinite.ofFinite hμ.to_finite) 2 =
      Measure.dirac (historySpace bools 2) (fun _ => true) := by
    rw [power_succ, power_succ, power_zero, Measure.prod_dirac_left, Measure.map_dirac,
      Measure.map_dirac, Measure.prod_dirac_left, Measure.map_dirac, Measure.map_dirac]
    apply congrArg (Measure.dirac _)
    funext i
    unfold snoc
    dsimp only
    split
    · split
      · omega
      · rfl
    · rfl
  have rawAtConst : rawRank s (fun _ : Fin 2 => true) = 0 := by
    apply Fin.ext
    classical
    show ((List.finRange 2).filter fun j => decide (lt (s true) (s true))).length = 0
    have hR : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide +kernel
    rw [hR, List.filter_cons, decide_eq_false (fun h => h.2 (le_refl _)),
      List.filter_cons, List.filter_nil]
    rfl
  have massOne : law (fun r => r = 0) = ENNReal.one := by
    show ((power μ (Measure.SFinite.ofFinite hμ.to_finite) 2).map (rawRank s) _) (fun r => r = 0) = ENNReal.one
    rw [powerDirac, Measure.map_dirac, rawAtConst,
      Measure.dirac_apply_of_mem (Space.discrete (Fin 2)) 0 (Space.discrete_measurable (fun r => r = 0)) rfl]
  refine ⟨massOne, fun eqUnif => ?_⟩
  have at0 := congrArg (fun m : Measure _ => m (fun r => r = 0)) eqUnif
  rw [massOne, discreteUniform_singleton 1 0] at at0
  have denom2 : NNReal.additiveLaws.listSum ((List.finRange 2).map (fun _ => NNReal.one)) =
      NNReal.ofRat 2 (by decide +kernel) := by
    have hR : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide +kernel
    rw [hR]
    apply NNReal.ext
    show add one (add one zero) = (NNReal.ofRat 2 _).toReal
    rw [add_zero, one_add_one, NNReal.toReal_ofRat]
  rw [denom2] at at0
  have divHalf : ENNReal.finite (NNReal.div NNReal.one (NNReal.ofRat 2 (by decide +kernel))) =
      ENNReal.ofRat (1 / 2) (by decide +kernel) := by
    apply congrArg ENNReal.finite
    apply NNReal.ext
    rw [NNReal.toReal_div, NNReal.toReal_one, NNReal.toReal_ofRat, NNReal.toReal_ofRat,
      ← ofRat_one, ← ofRat_div 1 2]
  rw [divHalf, ← ENNReal.ofRat_one] at at0
  have bound : ENNReal.le (ENNReal.ofRat 1 (by decide +kernel))
      (ENNReal.ofRat (1 / 2) (by decide +kernel)) := at0 ▸ ENNReal.le_refl _
  exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)

/-- Indicator score `true ↦ 1, false ↦ 0` on `Bool`. -/
@[expose] noncomputable def boolScore (b : Bool) : Carrier :=
  if b then one else zero

/-- Necessity Counterexample 2b: without random tie-breaking, `Bernoulli(1/2)`
puts mass `3/4 ≠ 1/2` on rank `0` at `L = 1`. -/
@[trust_claim] theorem untiebroken_bernoulli_nonuniform :
    let μ := fair bools false true
    let hμ := fair_probability bools false true
    let law := (power μ (Measure.SFinite.ofFinite hμ.to_finite) 2).map
      (rawRank boolScore) (fun {_} _ => history_bool_measurable 2 _)
    law (fun r => r = 0) = ENNReal.ofRat (3 / 4) (by decide +kernel) ∧ law ≠ discreteUniform 2 := by
  intro μ hμ law
  have rawEval : ∀ a b : Bool,
      rawRank boolScore (snoc (snoc empty a) b) = 0 ↔ ¬ (a = true ∧ b = false) := by
    classical
    intro a b
    let tbl := snoc (snoc empty a) b
    have h0 : tbl 0 = a := by rfl
    have h1 : tbl 1 = b := by rfl
    have hR : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide +kernel
    constructor
    · intro hr ⟨ha, hb⟩
      have v0 : ((List.finRange 2).filter fun j => decide (lt (boolScore (tbl j)) (boolScore (tbl 0)))).length = 0 :=
        congrArg Fin.val hr
      rw [hR, List.filter_cons, decide_eq_false (fun h => h.2 (le_refl _)),
        List.filter_cons, List.filter_nil, h0, h1, ha, hb] at v0
      have lt01 : lt (boolScore false) (boolScore true) := one_positive
      rw [decide_eq_true lt01] at v0
      simp only [Bool.false_eq_true, ↓reduceIte] at v0
      exact Nat.succ_ne_zero 0 v0
    · intro hnot
      apply Fin.ext
      show ((List.finRange 2).filter fun j => decide (lt (boolScore (tbl j)) (boolScore (tbl 0)))).length = 0
      rw [hR, List.filter_cons, decide_eq_false (fun h => h.2 (le_refl _)),
        List.filter_cons, List.filter_nil, h0, h1]
      have notLt : ¬ lt (boolScore b) (boolScore a) := by
        cases a <;> cases b
        · exact fun h => h.2 (le_refl zero)
        · exact fun h => h.2 one_positive.1
        · exact fun _ => hnot ⟨rfl, rfl⟩
        · exact fun h => h.2 (le_refl one)
      rw [decide_eq_false notLt]
      rfl
  have hist0ProdMeas : ∀ S : Set ((Fin 0 → Bool) × Bool),
      (Space.product (historySpace bools 0) bools).Measurable S := by
    intro S
    have eqPre : S = Set.preimage Prod.snd (fun b => S (empty, b)) :=
      Set.ext fun ⟨h, b⟩ => by
        have hEq : h = empty := funext fun i => i.elim0
        rw [hEq]
        exact Iff.rfl
    rw [eqPre]
    exact Space.second_measurable (historySpace bools 0) bools (Space.discrete_measurable _)
  have massThreeQuarters : law (fun r => r = 0) = ENNReal.ofRat (3 / 4) (by decide +kernel) := by
    show ((power μ (Measure.SFinite.ofFinite hμ.to_finite) 2).map (rawRank boolScore) _) (fun r => r = 0) = _
    rw [Measure.map_apply _ _ _ (Space.discrete_measurable _),
      power_succ, Measure.map_apply _ _ _ (history_bool_measurable 2 _),
      Measure.prod_apply _ _ _ (snoc_measurable bools 1 (history_bool_measurable 2 _)),
      power_succ, power_zero,
      lintegral_map _ _ _ (ENNRealMeasurable.of_measurableMap fun {_} _ => history_bool_measurable 1 _),
      lintegral_prod _ _ _ (ENNRealMeasurable.of_measurableMap fun {_} _ => hist0ProdMeas _),
      lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap fun {_} _ => history_bool_measurable 0 _)]
    have innerEval : ∀ a : Bool,
        μ (Set.preimage (fun b => (snoc empty a, b))
            (Set.preimage (fun p => snoc p.1 p.2) (Set.preimage (rawRank boolScore) (fun r => r = 0)))) =
          if a then halfMass else ENNReal.one := by
      intro a
      have preEq : Set.preimage (fun b => (snoc empty a, b))
            (Set.preimage (fun p => snoc p.1 p.2) (Set.preimage (rawRank boolScore) (fun r => r = 0))) =
          fun b => ¬ (a = true ∧ b = false) := Set.ext fun b => rawEval a b
      rw [preEq]
      cases a
      · have eqU : (fun b : Bool => ¬ (false = true ∧ b = false)) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ h => Bool.noConfusion h.1⟩
        rw [eqU, hμ.univ_eq_one]
        rfl
      · have eqT : (fun b : Bool => ¬ (true = true ∧ b = false)) = Set.singleton true :=
          Set.ext fun b => by cases b <;> simp [Set.singleton]
        rw [eqT]
        show fair bools false true (Set.singleton true) = halfMass
        rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
          Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
          Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable (Set.singleton true)) (fun h => Bool.noConfusion h),
          Measure.dirac_apply_of_mem bools true (Space.discrete_measurable (Set.singleton true)) rfl,
          ENNReal.zero_add, ENNReal.mul_one]
    rw [lintegral_congr μ innerEval,
      lintegral_fair bools false true (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
    show ENNReal.mul halfMass (ENNReal.add ENNReal.one halfMass) = ENNReal.ofRat (3 / 4) (by decide +kernel)
    rw [halfMass, ← ENNReal.ofRat_one, ← ENNReal.ofRat_add _ _ (by decide +kernel) (by decide +kernel),
      ← ENNReal.ofRat_mul _ _ (by decide +kernel) (by decide +kernel)]
    exact ofRat_congr (by decide +kernel) _ _
  refine ⟨massThreeQuarters, fun eqUnif => ?_⟩
  have at0 := congrArg (fun m : Measure _ => m (fun r => r = 0)) eqUnif
  rw [massThreeQuarters, discreteUniform_singleton 1 0] at at0
  have denom2 : NNReal.additiveLaws.listSum ((List.finRange 2).map (fun _ => NNReal.one)) =
      NNReal.ofRat 2 (by decide +kernel) := by
    have hR : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide +kernel
    rw [hR]
    apply NNReal.ext
    show add one (add one zero) = (NNReal.ofRat 2 _).toReal
    rw [add_zero, one_add_one, NNReal.toReal_ofRat]
  rw [denom2] at at0
  have divHalf : ENNReal.finite (NNReal.div NNReal.one (NNReal.ofRat 2 (by decide +kernel))) =
      ENNReal.ofRat (1 / 2) (by decide +kernel) := by
    apply congrArg ENNReal.finite
    apply NNReal.ext
    rw [NNReal.toReal_div, NNReal.toReal_one, NNReal.toReal_ofRat, NNReal.toReal_ofRat,
      ← ofRat_one, ← ofRat_div 1 2]
  rw [divHalf] at at0
  have bound : ENNReal.le (ENNReal.ofRat (3 / 4) (by decide +kernel))
      (ENNReal.ofRat (1 / 2) (by decide +kernel)) := at0 ▸ ENNReal.le_refl _
  exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)

end

end Probability.Inference.Necessity.Calibration
