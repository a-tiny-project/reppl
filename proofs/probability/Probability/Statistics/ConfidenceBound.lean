module

meta import Trust.Claim
public import Probability.Analysis.Enclosure
public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Real.Monotone
public import Probability.Analysis.Real.Composition
public import Probability.Measure.Configuration.Power
public import Probability.Measure.Integral.Lebesgue.Markov
public import Probability.Measure.Integral.Real
public import Probability.Measure.Space.Sum
public import Probability.Measure.Real.Order
public import Probability.Real.Grind.Basic
import Probability.Real.Grind

set_option autoImplicit false

namespace Probability.Statistics.ConfidenceBound

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real
open Probability.Analysis Probability.Analysis.Real
open Probability.Analysis.Logarithm Probability.Analysis.Enclosure

public section

/-- Minimum of two Dedekind reals. -/
@[expose] noncomputable def minReal (a b : Carrier) : Carrier :=
  @ite Carrier (le a b) (Classical.propDecidable _) a b

theorem minReal_le_left (a b : Carrier) : le (minReal a b) a := by
  classical
  unfold minReal
  split
  · exact le_refl a
  · rename_i h
    exact (le_total a b).resolve_left h

theorem minReal_le_right (a b : Carrier) : le (minReal a b) b := by
  classical
  unfold minReal
  split
  · rename_i h; exact h
  · exact le_refl b

theorem le_minReal_iff {c a b : Carrier} : le c (minReal a b) ↔ le c a ∧ le c b := by
  classical
  unfold minReal
  split
  · rename_i h
    exact ⟨fun hca => ⟨hca, le_trans hca h⟩, fun ⟨hca, _⟩ => hca⟩
  · rename_i h
    have hba : le b a := (le_total a b).resolve_left h
    exact ⟨fun hcb => ⟨le_trans hcb hba, hcb⟩, fun ⟨_, hcb⟩ => hcb⟩

theorem measurable_minReal {α : Type} {source : Space α} {f g : α → Carrier}
    (hf : MeasurableMap source borel f) (hg : MeasurableMap source borel g) :
    MeasurableMap source borel (fun x => minReal (f x) (g x)) :=
  measurable_piecewise (measurable_le hf hg) hf hg

theorem unitSet_measurable : borel.Measurable unitSet :=
  measurable_icc zero one

/-- Hedged betting stake `min(stake, hedge / candidate)` at positive `candidate`,
keeping every wealth factor at least `1 - hedge`. -/
@[expose] noncomputable def hedgeStake (hedge stake candidate : Carrier) : Carrier :=
  @ite Carrier (lt zero candidate) (Classical.propDecidable _)
    (minReal stake (div hedge candidate)) stake

theorem hedgeStake_nonneg {hedge stake candidate : Carrier}
    (hh : le zero hedge) (hs : le zero stake) (_hc : le zero candidate) :
    le zero (hedgeStake hedge stake candidate) := by
  classical
  unfold hedgeStake
  split
  · rename_i hpos
    exact le_minReal_iff.mpr ⟨hs, div_nonnegative hh (le_of_lt hpos)⟩
  · exact hs

theorem hedgeStake_mul_candidate_le {hedge stake candidate : Carrier}
    (hh : le zero hedge) (_hs : le zero stake) (hc : le zero candidate) :
    le (mul (hedgeStake hedge stake candidate) candidate) hedge := by
  classical
  unfold hedgeStake
  split
  · rename_i hpos
    have hle : le (minReal stake (div hedge candidate)) (div hedge candidate) :=
      minReal_le_right _ _
    have hscaled := mul_le_mul_nonnegative_right hle (le_of_lt hpos)
    rwa [div_mul_cancel _ (nonzero_of_positive hpos)] at hscaled
  · rename_i hnot
    have hzero : candidate = zero := le_antisymm (not_lt_iff_le.mp hnot) hc
    rw [hzero, mul_zero]
    exact hh

/-- Single-step wealth factor `1 + hedgeStake(h, λ, m) * (y - m)`. -/
@[expose] noncomputable def capitalFactor (hedge stake candidate y : Carrier) : Carrier :=
  add one (mul (hedgeStake hedge stake candidate) (sub y candidate))

theorem capitalFactor_nonneg {hedge stake candidate y : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one) (hs : le zero stake)
    (hc0 : le zero candidate) (hy0 : le zero y) :
    le zero (capitalFactor hedge stake candidate y) := by
  unfold capitalFactor
  have hst := hedgeStake_nonneg hh0 hs hc0
  have hmc := hedgeStake_mul_candidate_le hh0 hs hc0
  have hterm : le (neg hedge) (mul (hedgeStake hedge stake candidate) (sub y candidate)) := by
    have h1 : le (mul (hedgeStake hedge stake candidate) (neg candidate))
        (mul (hedgeStake hedge stake candidate) (sub y candidate)) := by
      apply mul_le_mul_nonnegative_left _ hst
      real_grind
    have h2 : le (neg hedge) (mul (hedgeStake hedge stake candidate) (neg candidate)) := by
      rw [mul_neg]
      exact neg_le_neg_iff.mpr hmc
    exact le_trans h2 h1
  real_grind

/-- Monotonicity of the hedged capital factor (Waudby-Smith & Ramdas 2024):
for fixed observation `y ∈ [0, 1]`, nonnegative stake `λ`, and hedge `h ∈ [0, 1]`,
the wealth factor `1 + min(λ, h/m) (y - m)` is non-increasing in `m ∈ [0, 1]`. -/
@[trust_claim]
theorem capitalFactor_antitone {hedge stake y m₁ m₂ : Carrier}
    (hh0 : le zero hedge) (hs : le zero stake) (hy0 : le zero y)
    (hm₁0 : le zero m₁) (hle : le m₁ m₂) :
    le (capitalFactor hedge stake m₂ y) (capitalFactor hedge stake m₁ y) := by
  classical
  unfold capitalFactor
  have hcore : le (mul (hedgeStake hedge stake m₂) (sub y m₂))
      (mul (hedgeStake hedge stake m₁) (sub y m₁)) := by
    by_cases hm₁pos : lt zero m₁
    · have hm₂pos : lt zero m₂ := lt_of_lt_of_le hm₁pos hle
      have hm₁ne : m₁ ≠ zero := nonzero_of_positive hm₁pos
      have hm₂ne : m₂ ≠ zero := nonzero_of_positive hm₂pos
      have hs₁_eq : hedgeStake hedge stake m₁ = minReal stake (div hedge m₁) := by
        unfold hedgeStake; rw [ite_eq_left hm₁pos]
      have hs₂_eq : hedgeStake hedge stake m₂ = minReal stake (div hedge m₂) := by
        unfold hedgeStake; rw [ite_eq_left hm₂pos]
      rw [hs₁_eq, hs₂_eq]
      have hdiv_le : le (div hedge m₂) (div hedge m₁) := by
        rw [div_eq_mul_inverse, div_eq_mul_inverse]
        exact mul_le_mul_nonnegative_left (inverse_le_inverse_of_positive hm₁pos hle) hh0
      have hs₂_nonneg : le zero (minReal stake (div hedge m₂)) :=
        le_minReal_iff.mpr ⟨hs, div_nonnegative hh0 (le_of_lt hm₂pos)⟩
      have hs₁_nonneg : le zero (minReal stake (div hedge m₁)) :=
        le_minReal_iff.mpr ⟨hs, div_nonnegative hh0 (le_of_lt hm₁pos)⟩
      have hs_le : le (minReal stake (div hedge m₂)) (minReal stake (div hedge m₁)) :=
        le_minReal_iff.mpr ⟨minReal_le_left _ _, le_trans (minReal_le_right _ _) hdiv_le⟩
      rcases le_total m₂ y with hym₂ | hm₂y
      · have hsub₂ : le zero (sub y m₂) := sub_nonnegative hym₂
        have hsub_le : le (sub y m₂) (sub y m₁) := by real_grind
        exact le_trans (mul_le_mul_nonnegative_right hs_le hsub₂)
          (mul_le_mul_nonnegative_left hsub_le hs₁_nonneg)
      · rcases le_total m₁ y with hym₁ | hm₁y
        · have hleft : le (mul (minReal stake (div hedge m₂)) (sub y m₂)) zero := by
            have hneg : le zero (sub m₂ y) := sub_nonnegative hm₂y
            have hprod := mul_nonnegative hs₂_nonneg hneg
            real_grind
          have hright : le zero (mul (minReal stake (div hedge m₁)) (sub y m₁)) :=
            mul_nonnegative hs₁_nonneg (sub_nonnegative hym₁)
          exact le_trans hleft hright
        · have hdiv_step :
              le (mul (div hedge m₂) (sub y m₂)) (mul (div hedge m₁) (sub y m₁)) := by
            have h1 : mul (div hedge m₂) (sub y m₂) = sub (mul (div hedge m₂) y) hedge := by
              rw [mul_sub, div_mul_cancel _ hm₂ne]
            have h2 : mul (div hedge m₁) (sub y m₁) = sub (mul (div hedge m₁) y) hedge := by
              rw [mul_sub, div_mul_cancel _ hm₁ne]
            rw [h1, h2]
            have hhy := mul_le_mul_nonnegative_right hdiv_le hy0
            real_grind
          by_cases hcase1 : le stake (div hedge m₁)
          · have hmin1 : minReal stake (div hedge m₁) = stake := by
              unfold minReal; rw [ite_eq_left hcase1]
            rw [hmin1]
            by_cases hcase2 : le stake (div hedge m₂)
            · have hmin2 : minReal stake (div hedge m₂) = stake := by
                unfold minReal; rw [ite_eq_left hcase2]
              rw [hmin2]
              have hsub_le : le (sub y m₂) (sub y m₁) := by real_grind
              exact mul_le_mul_nonnegative_left hsub_le hs
            · have hmin2 : minReal stake (div hedge m₂) = div hedge m₂ := by
                unfold minReal; rw [ite_eq_right hcase2]
              rw [hmin2]
              have hflip : le (mul (div hedge m₁) (sub y m₁)) (mul stake (sub y m₁)) := by
                have hposneg : le zero (sub m₁ y) := sub_nonnegative hm₁y
                have hmul := mul_le_mul_nonnegative_right hcase1 hposneg
                real_grind
              exact le_trans hdiv_step hflip
          · have hmin1 : minReal stake (div hedge m₁) = div hedge m₁ := by
              unfold minReal; rw [ite_eq_right hcase1]
            have hnot2 : ¬ le stake (div hedge m₂) := fun h2 => hcase1 (le_trans h2 hdiv_le)
            have hmin2 : minReal stake (div hedge m₂) = div hedge m₂ := by
              unfold minReal; rw [ite_eq_right hnot2]
            rw [hmin1, hmin2]
            exact hdiv_step
    · have hm₁zero : m₁ = zero := le_antisymm (not_lt_iff_le.mp hm₁pos) hm₁0
      subst hm₁zero
      have hs₁_eq : hedgeStake hedge stake zero = stake := by
        unfold hedgeStake; rw [ite_eq_right (lt_irrefl zero)]
      rw [hs₁_eq, sub_zero]
      have hm₂0 : le zero m₂ := hle
      have hs₂_nonneg := hedgeStake_nonneg hh0 hs hm₂0
      have hs₂_le : le (hedgeStake hedge stake m₂) stake := by
        unfold hedgeStake
        split
        · exact minReal_le_left _ _
        · exact le_refl stake
      rcases le_total m₂ y with hym₂ | hm₂y
      · have hsub₂ : le zero (sub y m₂) := sub_nonnegative hym₂
        have hsub_le : le (sub y m₂) y := by real_grind
        exact le_trans (mul_le_mul_nonnegative_right hs₂_le hsub₂)
          (mul_le_mul_nonnegative_left hsub_le hs)
      · have hleft : le (mul (hedgeStake hedge stake m₂) (sub y m₂)) zero := by
          have hprod := mul_nonnegative hs₂_nonneg (sub_nonnegative hm₂y)
          real_grind
        exact le_trans hleft (mul_nonnegative hs hy0)
  real_grind

/-- Predictable capital process evaluated on reversed chronological observations
`y_n :: ... :: y_0`, where `strategy past` depends only on strictly earlier draws. -/
@[expose] noncomputable def capitalRev (hedge : Carrier) (strategy : List Carrier → Carrier)
    (candidate : Carrier) : List Carrier → Carrier
  | [] => one
  | y :: past => mul (capitalRev hedge strategy candidate past)
      (capitalFactor hedge (strategy past) candidate y)

/-- Tracks the wealth of a sequential betting game testing whether the true mean
of bounded observations `[y_0, ..., y_{n-1}]` equals `candidate`: wealth starts
at `1` and multiplies by a factor that grows when the data contradict
`candidate`, enabling tight finite-sample confidence bounds.

Evaluates the predictable betting capital process in chronological order by
applying `capitalRev` to `ys.reverse`, where each bet depends only on strictly
earlier observations. At the true mean `μ`, the expected capital equals `1`
(`lintegral_capital_eq_one`). -/
@[expose] noncomputable def capital (hedge : Carrier) (strategy : List Carrier → Carrier)
    (candidate : Carrier) (ys : List Carrier) : Carrier :=
  capitalRev hedge strategy candidate ys.reverse

/-- Predicate that every element of a list lies in `region`. -/
@[expose] def allInSet {α : Type} (region : Set α) : List α → Prop
  | [] => True
  | x :: xs => region x ∧ allInSet region xs

theorem allInSet_iff_mem {α : Type} (region : Set α) :
    ∀ xs : List α, allInSet region xs ↔ ∀ x ∈ xs, region x
  | [] => by simp [allInSet]
  | x :: xs => by
      simp only [allInSet, List.mem_cons, forall_eq_or_imp]
      rw [allInSet_iff_mem region xs]

theorem allInSet_reverse {α : Type} (region : Set α) (xs : List α) :
    allInSet region xs.reverse ↔ allInSet region xs := by
  rw [allInSet_iff_mem, allInSet_iff_mem]
  constructor
  · intro h x hx; exact h x (List.mem_reverse.mpr hx)
  · intro h x hx; exact h x (List.mem_reverse.mp hx)

theorem allInSet_measurable {α : Type} {space : Space α} {region : Set α}
    (hreg : space.Measurable region) :
    (Space.list space).Measurable (allInSet region) := by
  classical
  let step : α × (Bool × Unit) → Bool := fun p => decide (region p.1) && p.2.1
  have hstep : MeasurableMap (Space.product space (Space.product (Space.discrete Bool) (Space.discrete Unit)))
      (Space.discrete Bool) step := by
    apply MeasurableMap.to_discrete
    intro S
    have hbool : (Space.product space (Space.product (Space.discrete Bool) (Space.discrete Unit))).Measurable
        (fun p => decide (region p.1) = true) := by
      have heq : (fun p : α × (Bool × Unit) => decide (region p.1) = true) =
          Set.preimage Prod.fst region := by
        funext p; simp [Set.preimage]
      rw [heq]
      exact Space.first_measurable _ _ hreg
    have hprev : (Space.product space (Space.product (Space.discrete Bool) (Space.discrete Unit))).Measurable
        (fun p => p.2.1 = true) :=
      MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)
        (set := fun b => b = true) trivial
    have htrue : (Space.product space (Space.product (Space.discrete Bool) (Space.discrete Unit))).Measurable
        (fun p => step p = true) := by
      have heq : (fun p => step p = true) =
          Set.inter (fun p => decide (region p.1) = true) (fun p => p.2.1 = true) := by
        funext p; simp [step, Set.inter]
      rw [heq]
      exact (Space.product _ _).inter hbool hprev
    have hfalse : (Space.product space (Space.product (Space.discrete Bool) (Space.discrete Unit))).Measurable
        (fun p => step p = false) := by
      have heq : (fun p => step p = false) = Set.complement (fun p => step p = true) := by
        funext p; cases hs : step p <;> simp [Set.complement, hs]
      rw [heq]
      exact (Space.product _ _).complement htrue
    by_cases ht : S true <;> by_cases hf : S false
    · have heq : Set.preimage step S = Set.univ := by
        funext p; cases hs : step p
        · simp [Set.preimage, Set.univ, hs, hf]
        · simp [Set.preimage, Set.univ, hs, ht]
      rw [heq]; exact (Space.product _ _).univ
    · have heq : Set.preimage step S = (fun p => step p = true) := by
        funext p; cases hs : step p
        · simp [Set.preimage, hs, hf]
        · simp [Set.preimage, hs, ht]
      rw [heq]; exact htrue
    · have heq : Set.preimage step S = (fun p => step p = false) := by
        funext p; cases hs : step p
        · simp [Set.preimage, hs, hf]
        · simp [Set.preimage, hs, ht]
      rw [heq]; exact hfalse
    · have heq : Set.preimage step S = Set.empty := by
        funext p; cases hs : step p
        · simp [Set.preimage, Set.empty, hs, hf]
        · simp [Set.preimage, Set.empty, hs, ht]
      rw [heq]; exact (Space.product _ _).empty
  have hfold : MeasurableMap (Space.product (Space.list space) (Space.discrete Unit)) (Space.discrete Bool)
      (fun p => p.1.foldr (fun head rest => step (head, rest, p.2)) true) :=
    ListSpace.fold_measurable (element := space) (result := Space.discrete Bool)
      (parameter := Space.discrete Unit) (initial := fun _ => true) (step := step)
      (MeasurableMap.constant _ _ true) hstep
  have hcomp : MeasurableMap (Space.list space) (Space.discrete Bool)
      (fun xs => xs.foldr (fun head rest => step (head, rest, ())) true) :=
    MeasurableMap.comp hfold
      (Space.pair_measurable (MeasurableMap.identity (Space.list space))
        (MeasurableMap.constant (Space.list space) (Space.discrete Unit) ()))
  have hset := hcomp (set := fun b => b = true) trivial
  have heq : Set.preimage (fun xs : List α =>
      xs.foldr (fun head rest => decide (region head) && rest) true) (fun b => b = true) =
      allInSet region := by
    funext xs
    induction xs with
    | nil => simp [Set.preimage, allInSet]
    | cons x xs ih =>
        simp only [Set.preimage, List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq, allInSet]
        rw [show (xs.foldr (fun head rest => decide (region head) && rest) true = true) =
          allInSet region xs from ih]
  rwa [heq] at hset

/-- If a measure `ν` is supported on `region` (`ν (complement region) = 0`),
then its `n`-fold i.i.d. power is supported on `allInSet region`. -/
theorem listPower_allInSet_complement_zero {α : Type} {space : Space α}
    {ν : Measure space} (hfin : Measure.SFinite ν) {region : Set α}
    (hreg : space.Measurable region) (hnull : ν (Set.complement region) = ENNReal.zero) :
    ∀ n : Nat, Measure.listPower ν hfin n (Set.complement (allInSet region)) = ENNReal.zero
  | 0 => by
      rw [Measure.listPower_zero, Measure.dirac_apply _ _
        ((Space.list space).complement (allInSet_measurable hreg))]
      simp [Set.complement, allInSet]
  | n + 1 => by
      have hallMeas := allInSet_measurable hreg
      rw [Measure.listPower_succ,
        Measure.map_apply _ _ _ ((Space.list space).complement hallMeas)]
      have hsub : Set.Subset
          (Set.preimage (fun pair : α × List α => pair.1 :: pair.2)
            (Set.complement (allInSet region)))
          (Set.union (Set.product (Set.complement region) Set.univ)
            (Set.product Set.univ (Set.complement (allInSet region)))) := by
        intro pair hp
        by_cases hx : region pair.1
        · exact Or.inr ⟨trivial, fun hxs => hp ⟨hx, hxs⟩⟩
        · exact Or.inl ⟨hx, trivial⟩
      apply ENNReal.eq_zero_of_le_zero
      refine ENNReal.le_trans ((Measure.prod ν _ _).mono hsub)
        (ENNReal.le_trans ((Measure.prod ν _ _).union_le _ _) ?_)
      rw [Measure.prod_apply_product _ _ _ (space.complement hreg) (Space.list space).univ,
        Measure.prod_apply_product _ _ _ space.univ ((Space.list space).complement hallMeas),
        hnull, listPower_allInSet_complement_zero hfin hreg hnull n,
        ENNReal.zero_mul, ENNReal.mul_zero, ENNReal.add_zero]
      exact ENNReal.le_refl _

theorem capitalRev_nonneg {hedge : Carrier} {strategy : List Carrier → Carrier}
    {candidate : Carrier} (hh0 : le zero hedge) (hh1 : le hedge one)
    (hstrat : ∀ past, le zero (strategy past)) (hc0 : le zero candidate) :
    ∀ {ys : List Carrier}, allInSet unitSet ys → le zero (capitalRev hedge strategy candidate ys)
  | [], _ => one_nonnegative
  | _ :: past, ⟨hy, hpast⟩ =>
      mul_nonnegative (capitalRev_nonneg hh0 hh1 hstrat hc0 hpast)
        (capitalFactor_nonneg hh0 hh1 (hstrat past) hc0 hy.1)

theorem capitalRev_antitone {hedge : Carrier} {strategy : List Carrier → Carrier}
    {m₁ m₂ : Carrier} (hh0 : le zero hedge) (hh1 : le hedge one)
    (hstrat : ∀ past, le zero (strategy past)) (hm₁0 : le zero m₁) (hle : le m₁ m₂) :
    ∀ {ys : List Carrier}, allInSet unitSet ys →
      le (capitalRev hedge strategy m₂ ys) (capitalRev hedge strategy m₁ ys)
  | [], _ => le_refl one
  | y :: past, ⟨hy, hpast⟩ => by
      have hm₂0 : le zero m₂ := le_trans hm₁0 hle
      have hprev := capitalRev_antitone hh0 hh1 hstrat hm₁0 hle hpast
      have hfac := capitalFactor_antitone hh0 (hstrat past) hy.1 hm₁0 hle
      have hprevNonneg := capitalRev_nonneg hh0 hh1 hstrat hm₂0 hpast
      have hfacNonneg := capitalFactor_nonneg hh0 hh1 (hstrat past) hm₁0 hy.1
      exact le_trans
        (mul_le_mul_nonnegative_left hfac hprevNonneg)
        (mul_le_mul_nonnegative_right hprev hfacNonneg)

theorem capital_antitone {hedge : Carrier} {strategy : List Carrier → Carrier}
    {m₁ m₂ : Carrier} (hh0 : le zero hedge) (hh1 : le hedge one)
    (hstrat : ∀ past, le zero (strategy past)) (hm₁0 : le zero m₁) (hle : le m₁ m₂)
    {ys : List Carrier} (hys : allInSet unitSet ys) :
    le (capital hedge strategy m₂ ys) (capital hedge strategy m₁ ys) :=
  capitalRev_antitone hh0 hh1 hstrat hm₁0 hle ((allInSet_reverse unitSet ys).mpr hys)

private noncomputable def capitalRevN (hedge : Carrier) (strategy : List Carrier → Carrier)
    (candidate : Carrier) : Nat → List Carrier → Carrier
  | 0, _ => one
  | _ + 1, [] => one
  | n + 1, y :: past =>
      mul (capitalRevN hedge strategy candidate n past)
        (capitalFactor hedge (strategy past) candidate y)

private theorem capitalRevN_length (hedge : Carrier) (strategy : List Carrier → Carrier)
    (candidate : Carrier) :
    ∀ ys : List Carrier,
      capitalRevN hedge strategy candidate ys.length ys =
        capitalRev hedge strategy candidate ys
  | [] => rfl
  | y :: past => by
      change mul (capitalRevN hedge strategy candidate past.length past) _ = _
      rw [capitalRevN_length hedge strategy candidate past]
      rfl

theorem capitalFactor_measurable {α : Type} {source : Space α}
    (hedge candidate : Carrier) {stakeFn yFn : α → Carrier}
    (hs : MeasurableMap source borel stakeFn) (hy : MeasurableMap source borel yFn) :
    MeasurableMap source borel (fun x => capitalFactor hedge (stakeFn x) candidate (yFn x)) := by
  unfold capitalFactor hedgeStake
  have hstake : MeasurableMap source borel
      (fun x => @ite Carrier (lt zero candidate) (Classical.propDecidable _)
        (minReal (stakeFn x) (div hedge candidate)) (stakeFn x)) := by
    classical
    by_cases hc : lt zero candidate
    · simp only [hc, ↓reduceIte]
      exact measurable_minReal hs (MeasurableMap.constant source borel (div hedge candidate))
    · simp only [hc, ↓reduceIte]
      exact hs
  intro set hset
  exact measurable_add (MeasurableMap.constant source borel one)
    (measurable_mul hstake (measurable_sub hy (MeasurableMap.constant source borel candidate))) hset

private theorem capitalRevN_measurable (hedge : Carrier) {strategy : List Carrier → Carrier}
    (hstrat : MeasurableMap (Space.list borel) borel strategy) (candidate : Carrier) :
    ∀ n : Nat, MeasurableMap (Space.list borel) borel (capitalRevN hedge strategy candidate n)
  | 0 => MeasurableMap.constant _ borel one
  | n + 1 => by
      have heq : capitalRevN hedge strategy candidate (n + 1) =
          fun ys => Sum.elim (fun _ : Unit => one)
            (fun pair : Carrier × List Carrier =>
              mul (capitalRevN hedge strategy candidate n pair.2)
                (capitalFactor hedge (strategy pair.2) candidate pair.1))
            (ListSpace.view ys) := by
        funext ys; cases ys <;> rfl
      rw [heq]
      refine MeasurableMap.comp (MeasurableMap.sum_elim (MeasurableMap.constant _ borel one) ?_)
        (ListSpace.view_measurable borel)
      exact measurable_mul
        (MeasurableMap.comp (capitalRevN_measurable hedge hstrat candidate n)
          (Space.second_measurable borel (Space.list borel)))
        (capitalFactor_measurable hedge candidate
          (MeasurableMap.comp hstrat (Space.second_measurable borel (Space.list borel)))
          (Space.first_measurable borel (Space.list borel)))

/-- Measurability of `capitalRev` for any measurable predictable strategy. -/
theorem capitalRev_measurable (hedge : Carrier) {strategy : List Carrier → Carrier}
    (hstrat : MeasurableMap (Space.list borel) borel strategy) (candidate : Carrier) :
    MeasurableMap (Space.list borel) borel (capitalRev hedge strategy candidate) := by
  have hpiece : MeasurableMap (Space.list borel) borel
      (fun ys => capitalRevN hedge strategy candidate ys.length ys) :=
    MeasurableMap.countable_piecewise
      (fun n => ListSpace.length_measurable borel (set := fun l => l = n) trivial)
      (fun n => capitalRevN_measurable hedge hstrat candidate n)
  have heq : (fun ys => capitalRevN hedge strategy candidate ys.length ys) =
      capitalRev hedge strategy candidate :=
    funext (capitalRevN_length hedge strategy candidate)
  rwa [heq] at hpiece

/-- Measurability of chronological `capital` for any measurable predictable strategy. -/
theorem capital_measurable (hedge : Carrier) {strategy : List Carrier → Carrier}
    (hstrat : MeasurableMap (Space.list borel) borel strategy) (candidate : Carrier) :
    MeasurableMap (Space.list borel) borel (capital hedge strategy candidate) :=
  MeasurableMap.comp (capitalRev_measurable hedge hstrat candidate) (reverse_measurable borel)

/-- `HasRealIntegral` is invariant under almost-everywhere equality of measurable integrands. -/
theorem hasRealIntegral_congr_ae {α : Type} {space : Space α} {μ : Measure space}
    {f g : α → Carrier} {val : Carrier}
    (hf : HasRealIntegral μ f val) (hg : MeasurableMap space borel g) (hae : μ.AEEq f g) :
    HasRealIntegral μ g val := by
  rcases hasRealIntegral_iff_parts.mp hf with ⟨_, pos, neg_, hpos, hneg, hval⟩
  apply hasRealIntegral_iff_parts.mpr
  refine ⟨hg, pos, neg_, ?_, ?_, hval⟩
  · rw [← hpos]
    exact lintegral_congr_ae (Measure.NullSet.mono hae fun x hne heq => hne (congrArg ENNReal.ofReal heq.symm))
  · rw [← hneg]
    exact lintegral_congr_ae (Measure.NullSet.mono hae fun x hne heq =>
      hne (congrArg (fun z => ENNReal.ofReal (neg z)) heq.symm))

theorem hasRealIntegral_value_nonneg {α : Type} {space : Space α} {μ : Measure space}
    {f : α → Carrier} {val : Carrier}
    (hnonneg : ∀ x, le zero (f x)) (hf : HasRealIntegral μ f val) :
    le zero val := by
  rcases hasRealIntegral_iff_parts.mp hf with ⟨_, pos, neg_, _, hneg, hval⟩
  have hzero : (fun x => ENNReal.ofReal (neg (f x))) = fun _ => ENNReal.zero := by
    funext x
    exact ENNReal.ofReal_eq_zero_iff.mpr (neg_nonpositive_iff.mp (hnonneg x))
  rw [hzero, lintegral_zero] at hneg
  have hneg0 : neg_ = NNReal.zero := ENNReal.finite_injective hneg.symm
  rw [hval, hneg0, NNReal.toReal_zero, sub_zero]
  exact pos.property

/-- A probability measure supported on `[0, 1]` has mean in `[0, 1]`. -/
theorem mean_mem_unitSet {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) : unitSet μ := by
  have hae : ν.AEEq id (fun y => (clamp01 y).val) :=
    Measure.NullSet.mono hsupp fun y hne hy => hne (clamp01_of_mem hy).symm
  have hclamp : HasRealIntegral ν (fun y => (clamp01 y).val) μ :=
    hasRealIntegral_congr_ae hmean (MeasurableMap.comp unitInclusion_measurable clamp01_measurable) hae
  constructor
  · exact hasRealIntegral_value_nonneg (fun y => (clamp01 y).property.1) hclamp
  · have hsub := (HasRealIntegral.const hprob one).sub hclamp
    have hge := hasRealIntegral_value_nonneg (fun y => sub_nonnegative (clamp01 y).property.2) hsub
    real_grind

/-- Martingale expectation identity: under `n` i.i.d. draws from a probability
law `ν` supported on `[0, 1]` with true mean `μ`, the hedged predictable capital
process evaluated at `μ` has exact lower integral `1`. -/
@[trust_claim]
theorem lintegral_capitalRev_eq_one {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past)) :
    ∀ n : Nat,
      lintegral (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n)
        (fun ys => ENNReal.ofReal (capitalRev hedge strategy μ ys)) = ENNReal.one
  | 0 => by
      rw [Measure.listPower_zero,
        lintegral_dirac _ _ (ofReal_measurable.comp (capitalRev_measurable hedge hstratMeas μ))]
      exact ENNReal.ofReal_one
  | n + 1 => by
      have hμ : unitSet μ := mean_mem_unitSet hprob hsupp hmean
      let hSfin := Measure.SFinite.ofFinite hprob.to_finite
      have hjointMeas : ENNRealMeasurable (Space.product borel (Space.list borel))
          (fun pair : Carrier × List Carrier =>
            ENNReal.ofReal (capitalRev hedge strategy μ (pair.1 :: pair.2))) :=
        ofReal_measurable.comp (MeasurableMap.comp (capitalRev_measurable hedge hstratMeas μ)
          (ListSpace.cons_measurable borel))
      rw [Measure.listPower_succ,
        lintegral_map _ _ (ListSpace.cons_measurable borel)
          (ofReal_measurable.comp (capitalRev_measurable hedge hstratMeas μ)),
        lintegral_prod_symm ν _ hSfin _ hjointMeas]
      have hinner : ∀ past : List Carrier, allInSet unitSet past →
          lintegral ν (fun y => ENNReal.ofReal (capitalRev hedge strategy μ (y :: past))) =
            ENNReal.ofReal (capitalRev hedge strategy μ past) := by
        intro past hpast
        have hprevNonneg := capitalRev_nonneg hh0 hh1 hstratNonneg hμ.1 hpast
        have hfactorAe : ν.AEEq
            (fun y => ENNReal.ofReal (capitalRev hedge strategy μ (y :: past)))
            (fun y => ENNReal.mul (ENNReal.ofReal (capitalRev hedge strategy μ past))
              (ENNReal.ofReal (capitalFactor hedge (strategy past) μ (clamp01 y).val))) := by
          refine Measure.NullSet.mono hsupp ?_
          intro y hne hy
          apply hne
          change ENNReal.ofReal (mul (capitalRev hedge strategy μ past)
            (capitalFactor hedge (strategy past) μ y)) =
            ENNReal.mul (ENNReal.ofReal (capitalRev hedge strategy μ past))
              (ENNReal.ofReal (capitalFactor hedge (strategy past) μ (unitInclusion (clamp01 y))))
          rw [clamp01_of_mem hy]
          exact ofReal_mul hprevNonneg
            (capitalFactor_nonneg hh0 hh1 (hstratNonneg past) hμ.1 hy.1)
        rw [lintegral_congr_ae hfactorAe,
          lintegral_smul _ _ (ofReal_measurable.comp
            (capitalFactor_measurable hedge μ (MeasurableMap.constant borel borel (strategy past))
              (MeasurableMap.comp unitInclusion_measurable clamp01_measurable)))]
        have haeId : ν.AEEq id (fun y => (clamp01 y).val) :=
          Measure.NullSet.mono hsupp fun y hne hy => hne (clamp01_of_mem hy).symm
        have hclampMean : HasRealIntegral ν (fun y => (clamp01 y).val) μ :=
          hasRealIntegral_congr_ae hmean
            (MeasurableMap.comp unitInclusion_measurable clamp01_measurable) haeId
        have hcentered : HasRealIntegral ν (fun y => sub (clamp01 y).val μ) zero := by
          have h := hclampMean.sub (HasRealIntegral.const hprob μ)
          rwa [sub_self] at h
        have hscaled : HasRealIntegral ν
            (fun y => mul (hedgeStake hedge (strategy past) μ) (sub (clamp01 y).val μ)) zero := by
          have h := hcentered.smul (hedgeStake hedge (strategy past) μ)
          rwa [mul_zero] at h
        have hfactorInt : HasRealIntegral ν
            (fun y => capitalFactor hedge (strategy past) μ (clamp01 y).val) one := by
          have h := (HasRealIntegral.const hprob one).add hscaled
          rwa [add_zero] at h
        have hfacLint := hfactorInt.lintegral_ofReal
          (fun y => capitalFactor_nonneg hh0 hh1 (hstratNonneg past) hμ.1 (clamp01 y).property.1)
        rw [hfacLint, ENNReal.ofReal_one, ENNReal.mul_one]
      have haePast : (Measure.listPower ν hSfin n).AEEq
          (fun past => lintegral ν (fun y => ENNReal.ofReal (capitalRev hedge strategy μ (y :: past))))
          (fun past => ENNReal.ofReal (capitalRev hedge strategy μ past)) := by
        refine Measure.NullSet.mono
          (listPower_allInSet_complement_zero hSfin unitSet_measurable hsupp n) ?_
        intro past hne hpast
        exact hne (hinner past hpast)
      rw [lintegral_congr_ae haePast]
      exact lintegral_capitalRev_eq_one hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n

/-- Martingale expectation identity for chronological observations `[y_0, ..., y_{n-1}]`. -/
@[trust_claim]
theorem lintegral_capital_eq_one {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past)) (n : Nat) :
    lintegral (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n)
      (fun ys => ENNReal.ofReal (capital hedge strategy μ ys)) = ENNReal.one := by
  have hrev := Measure.listPower_reverse ν (Measure.SFinite.ofFinite hprob.to_finite) n
  have hmap := lintegral_map (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n)
    List.reverse (reverse_measurable borel)
    (ofReal_measurable.comp (capitalRev_measurable hedge hstratMeas μ))
  rw [hrev] at hmap
  exact hmap.symm.trans
    (lintegral_capitalRev_eq_one hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n)

/-- Finite-sample false-alarm bound for betting tests (*Markov/Ville bound*): if
`μ` is the true mean of `n` independent draws in `[0, 1]`, no predictable
betting strategy can multiply initial wealth of `1` to `1 / α` or more with
probability exceeding `α`.

Applies Markov's inequality to `lintegral_capital_eq_one`, certifying
`P(K_n(μ) ≥ 1 / α) ≤ α` for any probability law `ν` supported on `[0, 1]` with
mean `μ`, hedge in `[0, 1]`, measurable nonnegative strategy, and `α > 0`. -/
@[trust_claim]
theorem betting_capital_markov {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => le (inverse α) (capital hedge strategy μ ys)))
      (ENNReal.ofReal α) := by
  have hinvPos : lt zero (inverse α) := inverse_of_positive_positive hα
  have hmarkov := Measure.markov
    (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n)
    (ofReal_measurable.comp (capital_measurable hedge hstratMeas μ))
    (ENNReal.ofReal (inverse α))
  rw [lintegral_capital_eq_one hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n] at hmarkov
  have hsub : Set.Subset (fun ys => le (inverse α) (capital hedge strategy μ ys))
      (upperLevel (fun ys => ENNReal.ofReal (capital hedge strategy μ ys))
        (ENNReal.ofReal (inverse α))) := fun ys h => ENNReal.ofReal_monotone h
  have hmul : ENNReal.le
      (ENNReal.mul (ENNReal.ofReal (inverse α))
        (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
          (fun ys => le (inverse α) (capital hedge strategy μ ys))))
      (ENNReal.mul (ENNReal.ofReal (inverse α)) (ENNReal.ofReal α)) := by
    rw [ENNReal.mul_comm (ENNReal.ofReal (inverse α)) (ENNReal.ofReal α),
      ofReal_mul_ofReal_inverse hα]
    exact ENNReal.le_trans
      (ENNReal.mul_le_mul_left ((Measure.listPower ν _ n).mono hsub) _) hmarkov
  have hthreshPos : ENNReal.lt ENNReal.zero (ENNReal.ofReal (inverse α)) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (le_refl zero) hinvPos.1).mpr hinvPos
  exact (ENNReal.mul_le_mul_left_iff (ENNReal.ofReal_finite _) hthreshPos).mp hmul

/-- Finite-sample coverage guarantee for betting lower confidence bounds on
`[0, 1]`: whenever a reported lower bound `L(ys)` is backed by betting capital
reaching at least `1 / α`, the true mean `μ` falls below `L(ys)` with
probability at most `α`, for any sample size `n` and without normality
assumptions.

Kernel-checked validity under `n` i.i.d. draws from any probability law `ν`
supported on `[0, 1]` with certified real mean `μ`. -/
@[trust_claim]
theorem betting_lower_bound_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (lower : List Carrier → Carrier)
    (hcert : ∀ ys, allInSet unitSet ys → lt zero (lower ys) →
      le (inverse α) (capital hedge strategy (lower ys) ys)) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => lt μ (lower ys)))
      (ENNReal.ofReal α) := by
  have hμ := mean_mem_unitSet hprob hsupp hmean
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  have hsub : Set.Subset (fun ys => lt μ (lower ys))
      (Set.union (Set.complement (allInSet unitSet))
        (fun ys => le (inverse α) (capital hedge strategy μ ys))) := by
    intro ys hlt
    classical
    by_cases hin : allInSet unitSet ys
    · right
      have hpos : lt zero (lower ys) := lt_of_le_of_lt hμ.1 hlt
      exact le_trans (hcert ys hin hpos)
        (capital_antitone hh0 hh1 hstratNonneg hμ.1 (le_of_lt hlt) hin)
    · exact Or.inl hin
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [listPower_allInSet_complement_zero hSfin unitSet_measurable hsupp n, ENNReal.zero_add]
  exact betting_capital_markov hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n hα

/-- Strict-positive refutation validity: if `L(ys) > 0` implies `K_n(L(ys); ys) ≥ 1 / α`,
then `P(0 < L(ys) ∧ μ ≤ L(ys)) ≤ α`. In particular, when `μ = 0`, observing `L(ys) > 0`
refutes `μ = 0` with Type-I error at most `α`. -/
@[trust_claim]
theorem betting_lower_bound_refutation_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (lower : List Carrier → Carrier)
    (hcert : ∀ ys, allInSet unitSet ys → lt zero (lower ys) →
      le (inverse α) (capital hedge strategy (lower ys) ys)) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => lt zero (lower ys) ∧ le μ (lower ys)))
      (ENNReal.ofReal α) := by
  have hμ := mean_mem_unitSet hprob hsupp hmean
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  have hsub : Set.Subset (fun ys => lt zero (lower ys) ∧ le μ (lower ys))
      (Set.union (Set.complement (allInSet unitSet))
        (fun ys => le (inverse α) (capital hedge strategy μ ys))) := by
    intro ys ⟨hpos, hle⟩
    classical
    by_cases hin : allInSet unitSet ys
    · right
      exact le_trans (hcert ys hin hpos)
        (capital_antitone hh0 hh1 hstratNonneg hμ.1 hle hin)
    · exact Or.inl hin
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [listPower_allInSet_complement_zero hSfin unitSet_measurable hsupp n, ENNReal.zero_add]
  exact betting_capital_markov hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n hα

/-- Affine rescaling from `[a, b]` to `[0, 1]`. -/
@[expose] noncomputable def rescale (a b x : Carrier) : Carrier :=
  div (sub x a) (sub b a)

/-- Reflection `y ↦ 1 - y` on `[0, 1]`. -/
@[expose] noncomputable def reflect01 (y : Carrier) : Carrier := sub one y

theorem rescale_measurable (a b : Carrier) :
    MeasurableMap borel borel (rescale a b) :=
  measurable_div (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant borel borel a))
    (MeasurableMap.constant borel borel (sub b a))

theorem reflect01_measurable : MeasurableMap borel borel reflect01 :=
  measurable_sub (MeasurableMap.constant borel borel one) (MeasurableMap.identity borel)

theorem listMap_measurable {α β : Type} {source : Space α} {target : Space β}
    {f : α → β} (hf : MeasurableMap source target f) :
    MeasurableMap (Space.list source) (Space.list target) (List.map f) := by
  apply ListSpace.measurable
  · have hlen : (fun xs : List α => (xs.map f).length) = List.length := by
      funext xs; exact List.length_map f
    rw [hlen]
    intro set hset
    exact ListSpace.length_measurable source hset
  · intro n
    have hcoord : (fun xs : List α => ListSpace.coordinate n (xs.map f)) =
        fun xs => Sum.map id f (ListSpace.coordinate n xs) := by
      funext xs
      induction xs generalizing n with
      | nil => simp [ListSpace.coordinate, Sum.map]
      | cons x xs ih =>
          cases n with
          | zero => simp [ListSpace.coordinate, Sum.map]
          | succ m => exact ih m
    rw [hcoord]
    intro set hset
    exact MeasurableMap.comp (MeasurableMap.sum_map (MeasurableMap.identity _) hf)
      (ListSpace.coordinate_measurable source n) hset

theorem listPower_certificate_irrelevant {α : Type} {space : Space α}
    (ν : Measure space) (h1 h2 : Measure.SFinite ν) :
    ∀ n : Nat, Measure.listPower ν h1 n = Measure.listPower ν h2 n
  | 0 => rfl
  | n + 1 => by
      rw [Measure.listPower_succ, Measure.listPower_succ]
      congr 1
      exact Measure.prod_congr_right ν _ _ (listPower_certificate_irrelevant ν h1 h2 n)

theorem listPower_congr_measure {α : Type} {space : Space α}
    {μ₁ μ₂ : Measure space} (hμ : μ₁ = μ₂) (h1 : Measure.SFinite μ₁) (h2 : Measure.SFinite μ₂)
    (n : Nat) : Measure.listPower μ₁ h1 n = Measure.listPower μ₂ h2 n := by
  subst hμ
  exact listPower_certificate_irrelevant μ₁ h1 h2 n

/-- Mapping each element of an i.i.d. list power equals the i.i.d. list power of
the pushed-forward measure. -/
theorem listPower_map {α β : Type} {source : Space α} {target : Space β}
    {ν : Measure source} (hfin : Measure.SFinite ν) {f : α → β}
    (hf : MeasurableMap source target f) :
    ∀ n : Nat,
      (Measure.listPower ν hfin n).map (List.map f) (listMap_measurable hf) =
        Measure.listPower (ν.map f hf) (hfin.map f hf) n
  | 0 => by
      rw [Measure.listPower_zero, Measure.listPower_zero, Measure.map_dirac]
      rfl
  | n + 1 => by
      rw [Measure.listPower_succ, Measure.listPower_succ]
      have hprodMap :
          (Measure.prod ν (Measure.listPower ν hfin n) (Measure.SFinite.listPower hfin n)).map
            (fun pair : α × List α => (f pair.1, pair.2.map f))
            (Space.product_map hf (listMap_measurable hf)) =
          Measure.prod (ν.map f hf) (Measure.listPower (ν.map f hf) (hfin.map f hf) n)
            (Measure.SFinite.listPower (hfin.map f hf) n) := by
        have hstep1 :
            (Measure.prod ν (Measure.listPower ν hfin n) (Measure.SFinite.listPower hfin n)).map
              (fun pair : α × List α => (f pair.1, pair.2.map f))
              (Space.product_map hf (listMap_measurable hf)) =
            ((Measure.prod ν (Measure.listPower ν hfin n) (Measure.SFinite.listPower hfin n)).map
              (fun pair => (f pair.1, pair.2))
              (Space.product_map hf (MeasurableMap.identity _))).map
              (fun pair => (pair.1, pair.2.map f))
              (Space.product_map (MeasurableMap.identity _) (listMap_measurable hf)) := by
          rw [Measure.map_comp]
        rw [hstep1, ← Measure.prod_map_left, ← Measure.prod_map_right]
        · exact Measure.prod_congr_right _ _ _ (listPower_map hfin hf n)
        · exact listMap_measurable hf
      calc
        ((Measure.prod ν (Measure.listPower ν hfin n) (Measure.SFinite.listPower hfin n)).map
            (fun input => input.1 :: input.2) (ListSpace.cons_measurable source)).map
            (List.map f) (listMap_measurable hf)
            = ((Measure.prod ν (Measure.listPower ν hfin n) (Measure.SFinite.listPower hfin n)).map
                (fun pair => (f pair.1, pair.2.map f))
                (Space.product_map hf (listMap_measurable hf))).map
                (fun input => input.1 :: input.2) (ListSpace.cons_measurable target) := by
                rw [Measure.map_comp, Measure.map_comp]; rfl
        _ = (Measure.prod (ν.map f hf) (Measure.listPower (ν.map f hf) (hfin.map f hf) n)
              (Measure.SFinite.listPower (hfin.map f hf) n)).map
              (fun input => input.1 :: input.2) (ListSpace.cons_measurable target) := by
                rw [hprodMap]

/-- Kernel-checked finite-sample validity of a betting upper confidence bound on `[0, 1]`,
obtained by reflecting observations `y ↦ 1 - y`. -/
@[trust_claim]
theorem betting_upper_bound_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (upper : List Carrier → Carrier)
    (hcert : ∀ ys, allInSet unitSet ys → lt (upper ys) one →
      le (inverse α) (capital hedge strategy (sub one (upper ys)) (ys.map reflect01))) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => lt (upper ys) μ))
      (ENNReal.ofReal α) := by
  have hμ := mean_mem_unitSet hprob hsupp hmean
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  let νRef := ν.map reflect01 reflect01_measurable
  have hprobRef : Measure.IsProbability νRef := hprob.map reflect01 reflect01_measurable
  have hsuppRef : νRef (Set.complement unitSet) = ENNReal.zero := by
    rw [Measure.map_apply _ _ _ (borel.complement unitSet_measurable)]
    have hpre : Set.preimage reflect01 (Set.complement unitSet) = Set.complement unitSet := by
      apply Set.ext
      intro y
      simp only [Set.preimage, Set.complement, unitSet, reflect01]
      exact not_congr ⟨fun ⟨h0, h1⟩ => ⟨by real_grind, by real_grind⟩,
        fun ⟨h0, h1⟩ => ⟨by real_grind, by real_grind⟩⟩
    rwa [hpre]
  have hmeanRef : HasRealIntegral νRef id (sub one μ) := by
    have h1 := (HasRealIntegral.const hprob one).sub hmean
    exact h1.map reflect01_measurable (MeasurableMap.identity borel)
  have hsub : Set.Subset (fun ys => lt (upper ys) μ)
      (Set.union (Set.complement (allInSet unitSet))
        (Set.preimage (List.map reflect01)
          (fun zs => le (inverse α) (capital hedge strategy (sub one μ) zs)))) := by
    intro ys hlt
    classical
    by_cases hin : allInSet unitSet ys
    · right
      have hlt1 : lt (upper ys) one := lt_of_lt_of_le hlt hμ.2
      have hrefUnit : allInSet unitSet (ys.map reflect01) := by
        rw [allInSet_iff_mem] at hin ⊢
        intro z hz
        rw [List.mem_map] at hz
        rcases hz with ⟨y, hy, rfl⟩
        have ⟨hy0, hy1⟩ := hin y hy
        exact ⟨by unfold reflect01; real_grind, by unfold reflect01; real_grind⟩
      have horder : le (sub one μ) (sub one (upper ys)) := by real_grind
      exact le_trans (hcert ys hin hlt1)
        (capital_antitone hh0 hh1 hstratNonneg (sub_nonnegative hμ.2) horder hrefUnit)
    · exact Or.inl hin
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [listPower_allInSet_complement_zero hSfin unitSet_measurable hsupp n, ENNReal.zero_add]
  have hevMeas : (Space.list borel).Measurable
      (fun zs => le (inverse α) (capital hedge strategy (sub one μ) zs)) :=
    measurable_le (MeasurableMap.constant _ borel (inverse α))
      (capital_measurable hedge hstratMeas (sub one μ))
  have hmapEq :
      Measure.listPower ν hSfin n
        (Set.preimage (List.map reflect01)
          (fun zs => le (inverse α) (capital hedge strategy (sub one μ) zs))) =
      Measure.listPower νRef (Measure.SFinite.ofFinite hprobRef.to_finite) n
        (fun zs => le (inverse α) (capital hedge strategy (sub one μ) zs)) := by
    rw [← Measure.map_apply _ (List.map reflect01) (listMap_measurable reflect01_measurable) hevMeas,
      listPower_map hSfin reflect01_measurable n,
      listPower_certificate_irrelevant νRef _ (Measure.SFinite.ofFinite hprobRef.to_finite) n]
  rw [hmapEq]
  exact betting_capital_markov hprobRef hsuppRef hmeanRef hh0 hh1 hstratMeas hstratNonneg n hα

/-- Kernel-checked finite-sample validity of a two-sided betting confidence
interval `[L, U]` on `[0, 1]`, combining level-`α / 2` lower and upper bounds. -/
@[trust_claim]
theorem betting_two_sided_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (lower upper : List Carrier → Carrier)
    (hcertLo : ∀ ys, allInSet unitSet ys → lt zero (lower ys) →
      le (inverse (half α)) (capital hedge strategy (lower ys) ys))
    (hcertHi : ∀ ys, allInSet unitSet ys → lt (upper ys) one →
      le (inverse (half α)) (capital hedge strategy (sub one (upper ys)) (ys.map reflect01))) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => lt μ (lower ys) ∨ lt (upper ys) μ))
      (ENNReal.ofReal α) := by
  have hhalfPos := half_positive hα
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_
  rw [← add_half α, ENNReal.ofReal_add hhalfPos.1 hhalfPos.1]
  exact ENNReal.add_le_add
    (betting_lower_bound_valid hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n hhalfPos lower hcertLo)
    (betting_upper_bound_valid hprob hsupp hmean hh0 hh1 hstratMeas hstratNonneg n hhalfPos upper hcertHi)

/-- Kernel-checked finite-sample validity of a betting lower confidence bound
for observations bounded in `[a, b]` (`a < b`). -/
@[trust_claim]
theorem betting_bounded_lower_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    {a b : Carrier} (hab : lt a b)
    (hsupp : ν (Set.complement (Icc a b)) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (lower : List Carrier → Carrier)
    (hcert : ∀ xs, allInSet (Icc a b) xs → lt a (lower xs) →
      le (inverse α) (capital hedge strategy (rescale a b (lower xs)) (xs.map (rescale a b)))) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun xs => lt μ (lower xs)))
      (ENNReal.ofReal α) := by
  have hspanPos : lt zero (sub b a) := sub_positive_iff.mpr hab
  have hspanNe : sub b a ≠ zero := nonzero_of_positive hspanPos
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  let ν01 := ν.map (rescale a b) (rescale_measurable a b)
  have hprob01 : Measure.IsProbability ν01 := hprob.map _ (rescale_measurable a b)
  have hsupp01 : ν01 (Set.complement unitSet) = ENNReal.zero := by
    rw [Measure.map_apply _ _ _ (borel.complement unitSet_measurable)]
    have hpre : Set.preimage (rescale a b) (Set.complement unitSet) = Set.complement (Icc a b) := by
      apply Set.ext
      intro x
      simp only [Set.preimage, Set.complement, unitSet, Icc, rescale]
      refine not_congr ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
      · have h0' := mul_le_mul_nonnegative_right h0 (le_of_lt hspanPos)
        have h1' := mul_le_mul_nonnegative_right h1 (le_of_lt hspanPos)
        rw [zero_mul, div_mul_cancel _ hspanNe] at h0'
        rw [one_mul, div_mul_cancel _ hspanNe] at h1'
        exact ⟨by real_grind, by real_grind⟩
      · constructor
        · exact div_nonnegative (sub_nonnegative hlo) (le_of_lt hspanPos)
        · have hle : le (sub x a) (sub b a) := by real_grind
          have hdiv := div_le_div_right hspanPos hle
          rwa [div_self hspanNe] at hdiv
    rwa [hpre]
  have hmean01 : HasRealIntegral ν01 id (rescale a b μ) := by
    have hsub := hmean.sub (HasRealIntegral.const hprob a)
    have hscaled := hsub.smul (inverse (sub b a))
    have hval : mul (inverse (sub b a)) (sub μ a) = rescale a b μ := by
      unfold rescale
      rw [div_eq_mul_inverse, mul_comm]
    rw [hval] at hscaled
    exact (hscaled.congr fun x => by unfold rescale; rw [div_eq_mul_inverse, mul_comm]; rfl).map
      (rescale_measurable a b) (MeasurableMap.identity borel)
  have hμ01 := mean_mem_unitSet hprob01 hsupp01 hmean01
  have hsub : Set.Subset (fun xs => lt μ (lower xs))
      (Set.union (Set.complement (allInSet (Icc a b)))
        (Set.preimage (List.map (rescale a b))
          (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys)))) := by
    intro xs hlt
    classical
    by_cases hin : allInSet (Icc a b) xs
    · right
      have hμge : le a μ := by
        have h0 := mul_le_mul_nonnegative_right hμ01.1 (le_of_lt hspanPos)
        unfold rescale at h0
        rw [zero_mul, div_mul_cancel _ hspanNe] at h0
        real_grind
      have hpos : lt a (lower xs) := lt_of_le_of_lt hμge hlt
      have hxsUnit : allInSet unitSet (xs.map (rescale a b)) := by
        rw [allInSet_iff_mem] at hin ⊢
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have ⟨hx0, hx1⟩ := hin x hx
        refine ⟨div_nonnegative (sub_nonnegative hx0) (le_of_lt hspanPos), ?_⟩
        have hle : le (sub x a) (sub b a) := by real_grind
        have hdiv := div_le_div_right hspanPos hle
        rwa [div_self hspanNe] at hdiv
      have horder : le (rescale a b μ) (rescale a b (lower xs)) := by
        unfold rescale
        exact div_le_div_right hspanPos (by real_grind)
      exact le_trans (hcert xs hin hpos)
        (capital_antitone hh0 hh1 hstratNonneg hμ01.1 horder hxsUnit)
    · exact Or.inl hin
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [listPower_allInSet_complement_zero hSfin (measurable_icc a b) hsupp n, ENNReal.zero_add]
  have hevMeas : (Space.list borel).Measurable
      (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys)) :=
    measurable_le (MeasurableMap.constant _ borel (inverse α))
      (capital_measurable hedge hstratMeas (rescale a b μ))
  have hmapEq :
      Measure.listPower ν hSfin n
        (Set.preimage (List.map (rescale a b))
          (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys))) =
      Measure.listPower ν01 (Measure.SFinite.ofFinite hprob01.to_finite) n
        (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys)) := by
    rw [← Measure.map_apply _ (List.map (rescale a b)) (listMap_measurable (rescale_measurable a b)) hevMeas,
      listPower_map hSfin (rescale_measurable a b) n,
      listPower_certificate_irrelevant ν01 _ (Measure.SFinite.ofFinite hprob01.to_finite) n]
  rw [hmapEq]
  exact betting_capital_markov hprob01 hsupp01 hmean01 hh0 hh1 hstratMeas hstratNonneg n hα

/-- Kernel-checked finite-sample validity of a betting upper confidence bound
for observations bounded in `[a, b]` (`a < b`). -/
@[trust_claim]
theorem betting_bounded_upper_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    {a b : Carrier} (hab : lt a b)
    (hsupp : ν (Set.complement (Icc a b)) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {hedge : Carrier}
    (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (upper : List Carrier → Carrier)
    (hcert : ∀ xs, allInSet (Icc a b) xs → lt (upper xs) b →
      le (inverse α) (capital hedge strategy (sub one (rescale a b (upper xs)))
        ((xs.map (rescale a b)).map reflect01))) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun xs => lt (upper xs) μ))
      (ENNReal.ofReal α) := by
  have hspanPos : lt zero (sub b a) := sub_positive_iff.mpr hab
  have hspanNe : sub b a ≠ zero := nonzero_of_positive hspanPos
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  let f : Carrier → Carrier := fun x => reflect01 (rescale a b x)
  have hfMeas : MeasurableMap borel borel f :=
    MeasurableMap.comp reflect01_measurable (rescale_measurable a b)
  let νRef := ν.map f hfMeas
  have hprobRef : Measure.IsProbability νRef := hprob.map f hfMeas
  have hsuppRef : νRef (Set.complement unitSet) = ENNReal.zero := by
    rw [Measure.map_apply _ _ _ (borel.complement unitSet_measurable)]
    have hpre : Set.preimage f (Set.complement unitSet) = Set.complement (Icc a b) := by
      apply Set.ext
      intro x
      simp only [Set.preimage, Set.complement, unitSet, Icc, f, reflect01, rescale]
      refine not_congr ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
      · have hr0 : le zero (div (sub x a) (sub b a)) := by real_grind
        have hr1 : le (div (sub x a) (sub b a)) one := by real_grind
        have h0' := mul_le_mul_nonnegative_right hr0 (le_of_lt hspanPos)
        have h1' := mul_le_mul_nonnegative_right hr1 (le_of_lt hspanPos)
        rw [zero_mul, div_mul_cancel _ hspanNe] at h0'
        rw [one_mul, div_mul_cancel _ hspanNe] at h1'
        exact ⟨by real_grind, by real_grind⟩
      · have hr0 : le zero (div (sub x a) (sub b a)) :=
          div_nonnegative (sub_nonnegative hlo) (le_of_lt hspanPos)
        have hr1 : le (div (sub x a) (sub b a)) one := by
          have hdiv := div_le_div_right hspanPos (by real_grind : le (sub x a) (sub b a))
          rwa [div_self hspanNe] at hdiv
        exact ⟨by real_grind, by real_grind⟩
    rwa [hpre]
  have hmeanRef : HasRealIntegral νRef id (sub one (rescale a b μ)) := by
    have hsub := hmean.sub (HasRealIntegral.const hprob a)
    have hscaled := hsub.smul (inverse (sub b a))
    have hval : mul (inverse (sub b a)) (sub μ a) = rescale a b μ := by
      unfold rescale; rw [div_eq_mul_inverse, mul_comm]
    rw [hval] at hscaled
    have hresc : HasRealIntegral ν (rescale a b) (rescale a b μ) :=
      hscaled.congr fun x => by unfold rescale; rw [div_eq_mul_inverse, mul_comm]; rfl
    exact ((HasRealIntegral.const hprob one).sub hresc).map hfMeas (MeasurableMap.identity borel)
  have hμRef := mean_mem_unitSet hprobRef hsuppRef hmeanRef
  have hsub : Set.Subset (fun xs => lt (upper xs) μ)
      (Set.union (Set.complement (allInSet (Icc a b)))
        (Set.preimage (List.map f)
          (fun ys => le (inverse α) (capital hedge strategy (sub one (rescale a b μ)) ys)))) := by
    intro xs hlt
    classical
    by_cases hin : allInSet (Icc a b) xs
    · right
      have hμle : le μ b := by
        have h1 : le (rescale a b μ) one := by
          have := hμRef.1
          real_grind
        have h1' := mul_le_mul_nonnegative_right h1 (le_of_lt hspanPos)
        unfold rescale at h1'
        rw [one_mul, div_mul_cancel _ hspanNe] at h1'
        real_grind
      have hltb : lt (upper xs) b := lt_of_lt_of_le hlt hμle
      have hxsUnit : allInSet unitSet (xs.map f) := by
        rw [allInSet_iff_mem] at hin ⊢
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have ⟨hx0, hx1⟩ := hin x hx
        have hr0 : le zero (rescale a b x) :=
          div_nonnegative (sub_nonnegative hx0) (le_of_lt hspanPos)
        have hr1 : le (rescale a b x) one := by
          unfold rescale
          have hdiv := div_le_div_right hspanPos (by real_grind : le (sub x a) (sub b a))
          rwa [div_self hspanNe] at hdiv
        exact ⟨by unfold f reflect01; real_grind, by unfold f reflect01; real_grind⟩
      have horder : le (sub one (rescale a b μ)) (sub one (rescale a b (upper xs))) := by
        have hrle : le (rescale a b (upper xs)) (rescale a b μ) := by
          unfold rescale
          exact div_le_div_right hspanPos (by real_grind)
        real_grind
      have hmapEq : xs.map f = (xs.map (rescale a b)).map reflect01 := by
        rw [List.map_map]; rfl
      rw [Set.preimage, hmapEq]
      exact le_trans (hcert xs hin hltb)
        (capital_antitone hh0 hh1 hstratNonneg hμRef.1 horder (hmapEq ▸ hxsUnit))
    · exact Or.inl hin
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [listPower_allInSet_complement_zero hSfin (measurable_icc a b) hsupp n, ENNReal.zero_add]
  have hevMeas : (Space.list borel).Measurable
      (fun ys => le (inverse α) (capital hedge strategy (sub one (rescale a b μ)) ys)) :=
    measurable_le (MeasurableMap.constant _ borel (inverse α))
      (capital_measurable hedge hstratMeas (sub one (rescale a b μ)))
  have hmapEq :
      Measure.listPower ν hSfin n
        (Set.preimage (List.map f)
          (fun ys => le (inverse α) (capital hedge strategy (sub one (rescale a b μ)) ys))) =
      Measure.listPower νRef (Measure.SFinite.ofFinite hprobRef.to_finite) n
        (fun ys => le (inverse α) (capital hedge strategy (sub one (rescale a b μ)) ys)) := by
    rw [← Measure.map_apply _ (List.map f) (listMap_measurable hfMeas) hevMeas,
      listPower_map hSfin hfMeas n,
      listPower_certificate_irrelevant νRef _ (Measure.SFinite.ofFinite hprobRef.to_finite) n]
  rw [hmapEq]
  exact betting_capital_markov hprobRef hsuppRef hmeanRef hh0 hh1 hstratMeas hstratNonneg n hα

/-- Extended-real confidence endpoint supporting certified `+∞` on support violations. -/
inductive ExtendedBound where
  | finite (value : Rat)
  | posInf
  deriving Repr, DecidableEq, BEq

/-- Real strict order alias for use inside `ExtendedReal.lt`. -/
noncomputable abbrev realLt : Carrier → Carrier → Prop := lt

/-- Semantic extended real value (`Carrier ∪ {+∞}`). -/
inductive ExtendedReal where
  | finite (value : Carrier)
  | posInf

/-- Strict order on `ExtendedReal` (`finite x < finite y`, `finite x < posInf`). -/
@[expose] def ExtendedReal.lt : ExtendedReal → ExtendedReal → Prop
  | .finite x, .finite y => realLt x y
  | .finite _, .posInf => True
  | .posInf, _ => False

/-- Whether any observation in a `Unit ⊕ α` sample is `Sum.inl ()` (signaling `+∞` / support violation). -/
@[expose] def anyInl {α : Type} : List (Unit ⊕ α) → Bool
  | [] => false
  | .inl () :: _ => true
  | .inr _ :: xs => anyInl xs

/-- Extract finite values from a `Unit ⊕ α` sample using `fallback` for any `inl ()`. -/
@[expose] def extractFinite {α : Type} (fallback : α) : List (Unit ⊕ α) → List α :=
  List.map (Sum.elim (fun _ => fallback) id)

/-- Zero-error refutation of finite support: if `ν` assigns probability `0` to
`Sum.inl ()`, then `n` i.i.d. draws from `ν` observe `Sum.inl ()` with exact
probability `0`. Observing any `Sum.inl ()` therefore refutes `ν {inl ()} = 0`
with zero Type-I error. -/
@[trust_claim]
theorem listPower_anyInl_eq_zero {ν : Measure (Space.sum (Space.discrete Unit) borel)}
    (hfin : Measure.SFinite ν)
    (hnull : ν (fun x => x = Sum.inl ()) = ENNReal.zero) (n : Nat) :
    Measure.listPower ν hfin n (fun xs => anyInl xs = true) = ENNReal.zero := by
  let isRight : Set (Unit ⊕ Carrier) := fun x => match x with | .inl () => False | .inr _ => True
  have hmeas : (Space.sum (Space.discrete Unit) borel).Measurable isRight := by
    refine ⟨?_, ?_⟩
    · have : Set.preimage Sum.inl isRight = Set.empty := by
        funext u; cases u; rfl
      rw [this]; exact (Space.discrete Unit).empty
    · have : Set.preimage Sum.inr isRight = Set.univ := by
        funext _; rfl
      rw [this]; exact borel.univ
  have hcomp : Set.complement isRight = (fun x => x = Sum.inl ()) := by
    funext x
    cases x with
    | inl u => cases u; simp [Set.complement, isRight]
    | inr _ => simp [Set.complement, isRight]
  have hnullComp : ν (Set.complement isRight) = ENNReal.zero := hcomp ▸ hnull
  have heq : (fun xs : List (Unit ⊕ Carrier) => anyInl xs = true) =
      Set.complement (allInSet isRight) := by
    funext xs
    induction xs with
    | nil => simp [anyInl, Set.complement, allInSet]
    | cons x xs ih =>
        cases x with
        | inl u => cases u; simp [anyInl, Set.complement, allInSet, isRight]
        | inr _ =>
            simp only [anyInl, Set.complement, allInSet, isRight, true_and]
            exact ih
  rw [heq]
  exact listPower_allInSet_complement_zero hfin hmeas hnullComp n

/-- Extended betting lower confidence bound on `Unit ⊕ Carrier`: returns `.posInf`
immediately if any `Sum.inl ()` occurs, and otherwise delegates to `lower`. -/
@[expose] noncomputable def extendedLower (fallback : Carrier) (lower : List Carrier → Carrier)
    (xs : List (Unit ⊕ Carrier)) : ExtendedReal :=
  if anyInl xs then .posInf else .finite (lower (extractFinite fallback xs))

/-- Extended betting upper confidence bound on `Unit ⊕ Carrier`: returns `.posInf`
immediately if any `Sum.inl ()` occurs, and otherwise delegates to `upper`. -/
@[expose] noncomputable def extendedUpper (fallback : Carrier) (upper : List Carrier → Carrier)
    (xs : List (Unit ⊕ Carrier)) : ExtendedReal :=
  if anyInl xs then .posInf else .finite (upper (extractFinite fallback xs))

/-- Any observation of `Sum.inl ()` immediately certifies `+∞` upper bound. -/
@[trust_claim]
theorem extendedUpper_eq_posInf_of_inl (fallback : Carrier) (upper : List Carrier → Carrier)
    {xs : List (Unit ⊕ Carrier)} (h : anyInl xs = true) :
    extendedUpper fallback upper xs = .posInf := by
  unfold extendedUpper
  rw [h]
  rfl

/-- Validity of `extendedLower` when the true extended expectation is `+∞`:
the violation probability is identically `0`. -/
@[trust_claim]
theorem extended_betting_lower_valid_posInf {ν : Measure (Space.sum (Space.discrete Unit) borel)}
    (hfin : Measure.SFinite ν) (fallback : Carrier) (lower : List Carrier → Carrier)
    (n : Nat) {α : Carrier} (_hα : lt zero α) :
    ENNReal.le
      (Measure.listPower ν hfin n
        (fun xs => ExtendedReal.lt .posInf (extendedLower fallback lower xs)))
      (ENNReal.ofReal α) := by
  have hempty : (fun xs => ExtendedReal.lt .posInf (extendedLower fallback lower xs)) = Set.empty := by
    funext xs
    cases extendedLower fallback lower xs <;> rfl
  rw [hempty, Measure.empty_apply]
  exact ENNReal.zero_le _

/-- Validity of `extendedLower` under finite bounded support (`ν {inl ()} = 0`
and finite branch supported on `[a, b]` with true mean `μ`): returning `.posInf`
on `anyInl` adds zero error, so total violation probability is at most `α`. -/
@[trust_claim]
theorem extended_betting_lower_valid_finite
    {ν : Measure (Space.sum (Space.discrete Unit) borel)} (hprob : Measure.IsProbability ν)
    (hnoInl : ν (fun x => x = Sum.inl ()) = ENNReal.zero)
    {a b : Carrier} (hab : lt a b)
    (hsupp : (ν.map (Sum.elim (fun _ => a) id)
      (MeasurableMap.sum_elim (MeasurableMap.constant _ borel a) (MeasurableMap.identity borel)))
      (Set.complement (Icc a b)) = ENNReal.zero)
    {μ : Carrier}
    (hmean : HasRealIntegral (ν.map (Sum.elim (fun _ => a) id)
      (MeasurableMap.sum_elim (MeasurableMap.constant _ borel a) (MeasurableMap.identity borel))) id μ)
    {hedge : Carrier} (hh0 : le zero hedge) (hh1 : le hedge one)
    {strategy : List Carrier → Carrier}
    (hstratMeas : MeasurableMap (Space.list borel) borel strategy)
    (hstratNonneg : ∀ past, le zero (strategy past))
    (n : Nat) {α : Carrier} (hα : lt zero α)
    (lower : List Carrier → Carrier)
    (hcert : ∀ xs, allInSet (Icc a b) xs → lt a (lower xs) →
      le (inverse α) (capital hedge strategy (rescale a b (lower xs)) (xs.map (rescale a b)))) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun xs => ExtendedReal.lt (.finite μ) (extendedLower a lower xs)))
      (ENNReal.ofReal α) := by
  let proj : Unit ⊕ Carrier → Carrier := Sum.elim (fun _ => a) id
  have hprojMeas : MeasurableMap (Space.sum (Space.discrete Unit) borel) borel proj :=
    MeasurableMap.sum_elim (MeasurableMap.constant _ borel a) (MeasurableMap.identity borel)
  let νFin := ν.map proj hprojMeas
  have hprobFin : Measure.IsProbability νFin := hprob.map proj hprojMeas
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  have hspanPos : lt zero (sub b a) := sub_positive_iff.mpr hab
  have hspanNe : sub b a ≠ zero := nonzero_of_positive hspanPos
  let ν01 := νFin.map (rescale a b) (rescale_measurable a b)
  have hprob01 : Measure.IsProbability ν01 := hprobFin.map _ (rescale_measurable a b)
  have hsub : Set.Subset
      (fun xs => ExtendedReal.lt (.finite μ) (extendedLower a lower xs))
      (Set.union (fun xs => anyInl xs = true)
        (Set.union (Set.preimage (extractFinite a) (Set.complement (allInSet (Icc a b))))
          (Set.preimage (List.map (fun x => rescale a b (proj x)))
            (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys))))) := by
    intro xs hlt
    classical
    by_cases hinl : anyInl xs = true
    · exact Or.inl hinl
    · right
      have hinlF : anyInl xs = false := Bool.eq_false_iff.mpr hinl
      unfold extendedLower at hlt
      rw [hinlF] at hlt
      change lt μ (lower (extractFinite a xs)) at hlt
      by_cases hIcc : allInSet (Icc a b) (extractFinite a xs)
      · right
        have hsupp01 : ν01 (Set.complement unitSet) = ENNReal.zero := by
          rw [Measure.map_apply _ _ _ (borel.complement unitSet_measurable)]
          have hpre : Set.preimage (rescale a b) (Set.complement unitSet) = Set.complement (Icc a b) := by
            apply Set.ext; intro x
            simp only [Set.preimage, Set.complement, unitSet, Icc, rescale]
            refine not_congr ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
            · have h0' := mul_le_mul_nonnegative_right h0 (le_of_lt hspanPos)
              have h1' := mul_le_mul_nonnegative_right h1 (le_of_lt hspanPos)
              rw [zero_mul, div_mul_cancel _ hspanNe] at h0'
              rw [one_mul, div_mul_cancel _ hspanNe] at h1'
              exact ⟨by real_grind, by real_grind⟩
            · refine ⟨div_nonnegative (sub_nonnegative hlo) (le_of_lt hspanPos), ?_⟩
              have hdiv := div_le_div_right hspanPos (by real_grind : le (sub x a) (sub b a))
              rwa [div_self hspanNe] at hdiv
          rwa [hpre]
        have hmean01 : HasRealIntegral ν01 id (rescale a b μ) := by
          have hscaled := (hmean.sub (HasRealIntegral.const hprobFin a)).smul (inverse (sub b a))
          have hval : mul (inverse (sub b a)) (sub μ a) = rescale a b μ := by
            unfold rescale; rw [div_eq_mul_inverse, mul_comm]
          rw [hval] at hscaled
          exact (hscaled.congr fun x => by unfold rescale; rw [div_eq_mul_inverse, mul_comm]; rfl).map
            (rescale_measurable a b) (MeasurableMap.identity borel)
        have hμ01 := mean_mem_unitSet hprob01 hsupp01 hmean01
        have hμge : le a μ := by
          have h0 := mul_le_mul_nonnegative_right hμ01.1 (le_of_lt hspanPos)
          unfold rescale at h0
          rw [zero_mul, div_mul_cancel _ hspanNe] at h0
          real_grind
        have hpos : lt a (lower (extractFinite a xs)) := lt_of_le_of_lt hμge hlt
        have hxsUnit : allInSet unitSet ((extractFinite a xs).map (rescale a b)) := by
          rw [allInSet_iff_mem] at hIcc ⊢
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          have ⟨hx0, hx1⟩ := hIcc x hx
          refine ⟨div_nonnegative (sub_nonnegative hx0) (le_of_lt hspanPos), ?_⟩
          have hdiv := div_le_div_right hspanPos (by real_grind : le (sub x a) (sub b a))
          rwa [div_self hspanNe] at hdiv
        have horder : le (rescale a b μ) (rescale a b (lower (extractFinite a xs))) := by
          unfold rescale; exact div_le_div_right hspanPos (by real_grind)
        have hmapEq : xs.map (fun x => rescale a b (proj x)) = (extractFinite a xs).map (rescale a b) := by
          unfold extractFinite; rw [List.map_map]; rfl
        rw [Set.preimage, hmapEq]
        exact le_trans (hcert (extractFinite a xs) hIcc hpos)
          (capital_antitone hh0 hh1 hstratNonneg hμ01.1 horder hxsUnit)
      · exact Or.inl hIcc
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [listPower_anyInl_eq_zero hSfin hnoInl n, ENNReal.zero_add]
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_
  have hnullIcc : Measure.listPower ν hSfin n
      (Set.preimage (extractFinite a) (Set.complement (allInSet (Icc a b)))) = ENNReal.zero := by
    have hExtEq : extractFinite a = List.map proj := rfl
    rw [hExtEq, ← Measure.map_apply _ (List.map proj) (listMap_measurable hprojMeas)
      ((Space.list borel).complement (allInSet_measurable (measurable_icc a b))),
      listPower_map hSfin hprojMeas n]
    exact listPower_allInSet_complement_zero (hSfin.map proj hprojMeas) (measurable_icc a b) hsupp n
  rw [hnullIcc, ENNReal.zero_add]
  have hcompMeas : MeasurableMap (Space.sum (Space.discrete Unit) borel) borel
      (fun x => rescale a b (proj x)) :=
    MeasurableMap.comp (rescale_measurable a b) hprojMeas
  have hevMeas : (Space.list borel).Measurable
      (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys)) :=
    measurable_le (MeasurableMap.constant _ borel (inverse α))
      (capital_measurable hedge hstratMeas (rescale a b μ))
  have hmapEq :
      Measure.listPower ν hSfin n
        (Set.preimage (List.map (fun x => rescale a b (proj x)))
          (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys))) =
      Measure.listPower ν01 (Measure.SFinite.ofFinite hprob01.to_finite) n
        (fun ys => le (inverse α) (capital hedge strategy (rescale a b μ) ys)) := by
    rw [← Measure.map_apply _ _ (listMap_measurable hcompMeas) hevMeas,
      listPower_map hSfin hcompMeas n]
    have hν01Eq : ν.map (fun x => rescale a b (proj x)) hcompMeas = ν01 :=
      (Measure.map_comp ν proj (rescale a b) hprojMeas (rescale_measurable a b)).symm
    rw [listPower_congr_measure hν01Eq _ (Measure.SFinite.ofFinite hprob01.to_finite) n]
  rw [hmapEq]
  have hsupp01 : ν01 (Set.complement unitSet) = ENNReal.zero := by
    rw [Measure.map_apply _ _ _ (borel.complement unitSet_measurable)]
    have hpre : Set.preimage (rescale a b) (Set.complement unitSet) = Set.complement (Icc a b) := by
      apply Set.ext; intro x
      simp only [Set.preimage, Set.complement, unitSet, Icc, rescale]
      refine not_congr ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
      · have h0' := mul_le_mul_nonnegative_right h0 (le_of_lt hspanPos)
        have h1' := mul_le_mul_nonnegative_right h1 (le_of_lt hspanPos)
        rw [zero_mul, div_mul_cancel _ hspanNe] at h0'
        rw [one_mul, div_mul_cancel _ hspanNe] at h1'
        exact ⟨by real_grind, by real_grind⟩
      · refine ⟨div_nonnegative (sub_nonnegative hlo) (le_of_lt hspanPos), ?_⟩
        have hdiv := div_le_div_right hspanPos (by real_grind : le (sub x a) (sub b a))
        rwa [div_self hspanNe] at hdiv
    rwa [hpre]
  have hmean01 : HasRealIntegral ν01 id (rescale a b μ) := by
    have hscaled := (hmean.sub (HasRealIntegral.const hprobFin a)).smul (inverse (sub b a))
    have hval : mul (inverse (sub b a)) (sub μ a) = rescale a b μ := by
      unfold rescale; rw [div_eq_mul_inverse, mul_comm]
    rw [hval] at hscaled
    exact (hscaled.congr fun x => by unfold rescale; rw [div_eq_mul_inverse, mul_comm]; rfl).map
      (rescale_measurable a b) (MeasurableMap.identity borel)
  exact betting_capital_markov hprob01 hsupp01 hmean01 hh0 hh1 hstratMeas hstratNonneg n hα

/-- Capital evaluated along an explicit chronological list of paired stakes and observations. -/
@[expose] noncomputable def capitalList (hedge : Carrier) (candidate : Carrier) :
    List Carrier → List Carrier → Carrier
  | [], _ => one
  | _, [] => one
  | s :: ss, y :: ys => mul (capitalFactor hedge s candidate y) (capitalList hedge candidate ss ys)

theorem capitalList_nonneg {hedge candidate : Carrier} (hh0 : le zero hedge) (hh1 : le hedge one)
    (hc0 : le zero candidate) :
    ∀ {stakes ys : List Carrier},
      (∀ s ∈ stakes, le zero s) → (∀ y ∈ ys, le zero y) →
        le zero (capitalList hedge candidate stakes ys)
  | [], _, _, _ => one_nonnegative
  | _ :: _, [], _, _ => one_nonnegative
  | s :: _, y :: _, hs, hy =>
      mul_nonnegative
        (capitalFactor_nonneg hh0 hh1 (hs s List.mem_cons_self) hc0 (hy y List.mem_cons_self))
        (capitalList_nonneg hh0 hh1 hc0
          (fun t ht => hs t (List.mem_cons_of_mem s ht))
          (fun z hz => hy z (List.mem_cons_of_mem y hz)))

/-- Extract the chronological stake sequence produced by a predictable strategy. -/
@[expose] noncomputable def strategyStakes (strategy : List Carrier → Carrier) :
    List Carrier → List Carrier
  | [] => []
  | _ :: past => strategyStakes strategy past ++ [strategy past]

private theorem capitalList_append_singleton (hedge candidate : Carrier) :
    ∀ (stakes ys : List Carrier) (s y : Carrier),
      stakes.length = ys.length →
      capitalList hedge candidate (stakes ++ [s]) (ys ++ [y]) =
        mul (capitalList hedge candidate stakes ys) (capitalFactor hedge s candidate y)
  | [], [], s, y, _ => by
      simp only [List.nil_append, capitalList, mul_one, one_mul]
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | s0 :: ss, y0 :: ys, s, y, h => by
      simp only [List.cons_append, capitalList]
      rw [capitalList_append_singleton hedge candidate ss ys s y (by simpa using h), mul_assoc]

theorem strategyStakes_length (strategy : List Carrier → Carrier) :
    ∀ past : List Carrier, (strategyStakes strategy past).length = past.length
  | [] => rfl
  | _ :: past => by simp [strategyStakes, strategyStakes_length strategy past]

/-- `capitalList` on `strategyStakes strategy ys.reverse` equals `capital hedge strategy m ys`. -/
theorem capitalList_strategyStakes (hedge : Carrier) (strategy : List Carrier → Carrier)
    (candidate : Carrier) :
    ∀ past : List Carrier,
      capitalList hedge candidate (strategyStakes strategy past) past.reverse =
        capitalRev hedge strategy candidate past
  | [] => rfl
  | y :: past => by
      simp only [strategyStakes, List.reverse_cons, capitalRev]
      rw [capitalList_append_singleton hedge candidate _ _ _ _
        (by rw [strategyStakes_length, List.length_reverse]),
        capitalList_strategyStakes hedge strategy candidate past]

/-- Outward-rounded lower step for one observation (matching `pplbench/betting.py`'s
`_reaches` and `_hedges`): every operation rounds toward a smaller capital. -/
@[expose] def capitalLowerStep (precision : Nat) (hedge stake candidate y : Rat) : Rat :=
  let gap := y - candidate
  let bet :=
    if candidate == 0 then stake
    else
      let hBound := if 0 ≤ gap then roundDown precision (hedge / candidate)
        else roundUp precision (hedge / candidate)
      min stake hBound
  roundDown precision (1 + bet * gap)

/-- Outward-rounded dyadic lower bound on the betting capital across paired
`(stakes, ys)`, keeping denominators bounded by `2^precision`. -/
@[expose] def capitalLowerLoop (precision : Nat) (hedge candidate : Rat) (acc : Rat) :
    List Rat → List Rat → Rat
  | [], _ => acc
  | _, [] => acc
  | s :: ss, y :: ys =>
      let fac := capitalLowerStep precision hedge s candidate y
      if fac ≤ 0 then 0
      else capitalLowerLoop precision hedge candidate (roundDown precision (acc * fac)) ss ys

/-- Outward-rounded dyadic lower bound on the exact rational betting capital. -/
@[expose] def capitalLower (precision : Nat) (hedge : Rat) (stakes : List Rat)
    (candidate : Rat) (ys : List Rat) : Rat :=
  capitalLowerLoop precision hedge candidate 1 stakes ys

/-- Computable outward-rounded certificate checking `K_n(candidate; ys) ≥ 1 / α`
(matching `pplbench/betting.py`'s `_reaches`). -/
@[expose] def reaches (precision : Nat) (hedge : Rat) (stakes : List Rat)
    (candidate : Rat) (ys : List Rat) (alpha : Rat) : Bool :=
  decide (0 < alpha ∧ 1 ≤ alpha * capitalLower precision hedge stakes candidate ys)

theorem capitalLowerStep_le_capitalFactor (precision : Nat) {hedge stake candidate y : Rat}
    (_hh0 : 0 ≤ hedge) (_hs : 0 ≤ stake) (hc0 : 0 ≤ candidate) :
    le (selection.ofRat (capitalLowerStep precision hedge stake candidate y))
      (capitalFactor (selection.ofRat hedge) (selection.ofRat stake)
        (selection.ofRat candidate) (selection.ofRat y)) := by
  classical
  unfold capitalLowerStep capitalFactor hedgeStake
  refine le_trans ((ofRat_le_iff _ _).mpr (roundDown_le precision _)) ?_
  rw [ofRat_add, ofRat_one, ofRat_mul, ofRat_sub]
  have hterm :
      le (mul (selection.ofRat (if candidate == 0 then stake
        else min stake (if 0 ≤ y - candidate then roundDown precision (hedge / candidate)
          else roundUp precision (hedge / candidate))))
        (sub (selection.ofRat y) (selection.ofRat candidate)))
      (mul (@ite Carrier (lt zero (selection.ofRat candidate)) (Classical.propDecidable _)
        (minReal (selection.ofRat stake) (div (selection.ofRat hedge) (selection.ofRat candidate)))
        (selection.ofRat stake))
        (sub (selection.ofRat y) (selection.ofRat candidate))) := by
    by_cases hc : candidate = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, ofRat_zero, lt_irrefl]
      exact le_refl _
    · have hcpos : 0 < candidate := Rat.lt_of_le_of_ne hc0 (Ne.symm hc)
      have hcposR : lt zero (selection.ofRat candidate) := by
        rw [← ofRat_zero]
        exact (ofRat_lt_iff 0 candidate).mpr hcpos
      have hbeq : (candidate == 0) = false := by simp [hc]
      rw [hbeq, ite_eq_right (by decide), ite_eq_left hcposR]
      by_cases hgap : 0 ≤ y - candidate
      · rw [ite_eq_left hgap]
        have hgapR : le zero (sub (selection.ofRat y) (selection.ofRat candidate)) := by
          rw [← ofRat_sub, ← ofRat_zero]
          exact (ofRat_le_iff 0 _).mpr hgap
        apply mul_le_mul_nonnegative_right _ hgapR
        apply le_minReal_iff.mpr
        constructor
        · exact (ofRat_le_iff _ _).mpr (by rw [Rat.min_def]; split <;> grind)
        · rw [← ofRat_div]
          exact (ofRat_le_iff _ _).mpr (by
            have hrd := roundDown_le precision (hedge / candidate)
            rw [Rat.min_def]; split <;> grind)
      · rw [ite_eq_right hgap]
        have hgapNeg : 0 ≤ candidate - y := by grind
        have hgapNegR : le zero (sub (selection.ofRat candidate) (selection.ofRat y)) := by
          rw [← ofRat_sub, ← ofRat_zero]
          exact (ofRat_le_iff 0 _).mpr hgapNeg
        have hru := le_roundUp precision (hedge / candidate)
        have hminLe : le (minReal (selection.ofRat stake)
            (div (selection.ofRat hedge) (selection.ofRat candidate)))
            (selection.ofRat (min stake (roundUp precision (hedge / candidate)))) := by
          rw [Rat.min_def]
          split
          · exact minReal_le_left _ _
          · rw [← ofRat_div]
            exact le_trans (minReal_le_right _ _) ((ofRat_le_iff _ _).mpr hru)
        have hmul := mul_le_mul_nonnegative_right hminLe hgapNegR
        real_grind
  real_grind

private theorem capitalLowerLoop_le (precision : Nat) {hedge candidate : Rat}
    (hh0 : 0 ≤ hedge) (hh1 : hedge ≤ 1) (hc0 : 0 ≤ candidate) :
    ∀ {acc : Rat} {stakes ys : List Rat} {accR : Carrier},
      0 ≤ acc → le (selection.ofRat acc) accR →
      (∀ s ∈ stakes, 0 ≤ s) → (∀ y ∈ ys, 0 ≤ y) →
        le (selection.ofRat (capitalLowerLoop precision hedge candidate acc stakes ys))
          (mul accR (capitalList (selection.ofRat hedge) (selection.ofRat candidate)
            (stakes.map selection.ofRat) (ys.map selection.ofRat)))
  | acc, [], _, accR, _, hacc, _, _ => by
      simp only [capitalLowerLoop, List.map_nil, capitalList, mul_one]
      exact hacc
  | acc, _ :: _, [], accR, _, hacc, _, _ => by
      simp only [capitalLowerLoop, List.map_cons, List.map_nil, capitalList, mul_one]
      exact hacc
  | acc, s :: ss, y :: ys, accR, hacc0, hacc, hs, hy => by
      simp only [capitalLowerLoop, List.map_cons, capitalList]
      have hs0 : 0 ≤ s := hs s List.mem_cons_self
      have hy0 : 0 ≤ y := hy y List.mem_cons_self
      have hh0R : le zero (selection.ofRat hedge) := by
        rw [← ofRat_zero]; exact (ofRat_le_iff 0 hedge).mpr hh0
      have hh1R : le (selection.ofRat hedge) one := by
        rw [← ofRat_one]; exact (ofRat_le_iff hedge 1).mpr hh1
      have hs0R : le zero (selection.ofRat s) := by
        rw [← ofRat_zero]; exact (ofRat_le_iff 0 s).mpr hs0
      have hc0R : le zero (selection.ofRat candidate) := by
        rw [← ofRat_zero]; exact (ofRat_le_iff 0 candidate).mpr hc0
      have hy0R : le zero (selection.ofRat y) := by
        rw [← ofRat_zero]; exact (ofRat_le_iff 0 y).mpr hy0
      have haccR0 : le zero accR :=
        le_trans (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 acc).mpr hacc0) hacc
      have hfacNonneg : le zero (capitalFactor (selection.ofRat hedge) (selection.ofRat s)
          (selection.ofRat candidate) (selection.ofRat y)) :=
        capitalFactor_nonneg hh0R hh1R hs0R hc0R hy0R
      have hrestNonneg : le zero (capitalList (selection.ofRat hedge) (selection.ofRat candidate)
          (ss.map selection.ofRat) (ys.map selection.ofRat)) :=
        capitalList_nonneg hh0R hh1R hc0R
          (fun t ht => by
            rw [List.mem_map] at ht
            rcases ht with ⟨q, hq, rfl⟩
            rw [← ofRat_zero]
            exact (ofRat_le_iff 0 q).mpr (hs q (List.mem_cons_of_mem s hq)))
          (fun z hz => by
            rw [List.mem_map] at hz
            rcases hz with ⟨q, hq, rfl⟩
            rw [← ofRat_zero]
            exact (ofRat_le_iff 0 q).mpr (hy q (List.mem_cons_of_mem y hq)))
      split
      · rw [ofRat_zero]
        exact mul_nonnegative haccR0 (mul_nonnegative hfacNonneg hrestNonneg)
      · rename_i hpos
        have hfacPos : 0 ≤ capitalLowerStep precision hedge s candidate y := by
          have := Rat.not_le.mp hpos; exact Rat.le_of_lt this
        have hnext0 : 0 ≤ roundDown precision (acc * capitalLowerStep precision hedge s candidate y) :=
          roundDown_nonnegative (Rat.mul_nonneg hacc0 hfacPos)
        have hfacLe := capitalLowerStep_le_capitalFactor precision hh0 hs0 hc0 (y := y)
        have hnextLe :
            le (selection.ofRat (roundDown precision (acc * capitalLowerStep precision hedge s candidate y)))
              (mul accR (capitalFactor (selection.ofRat hedge) (selection.ofRat s)
                (selection.ofRat candidate) (selection.ofRat y))) := by
          refine le_trans ((ofRat_le_iff _ _).mpr (roundDown_le precision _)) ?_
          rw [ofRat_mul]
          exact le_trans
            (mul_le_mul_nonnegative_right hacc (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 _).mpr hfacPos))
            (mul_le_mul_nonnegative_left hfacLe haccR0)
        rw [← mul_assoc]
        exact capitalLowerLoop_le precision hh0 hh1 hc0 hnext0 hnextLe
          (fun t ht => hs t (List.mem_cons_of_mem s ht))
          (fun z hz => hy z (List.mem_cons_of_mem y hz))

/-- Outward-rounded soundness: `capitalLower` is always a lower bound on the
exact real betting capital. -/
@[trust_claim]
theorem capitalLower_le_capitalList (precision : Nat) {hedge candidate : Rat}
    (hh0 : 0 ≤ hedge) (hh1 : hedge ≤ 1) (hc0 : 0 ≤ candidate)
    {stakes ys : List Rat}
    (hs : ∀ s ∈ stakes, 0 ≤ s) (hy : ∀ y ∈ ys, 0 ≤ y) :
    le (selection.ofRat (capitalLower precision hedge stakes candidate ys))
      (capitalList (selection.ofRat hedge) (selection.ofRat candidate)
        (stakes.map selection.ofRat) (ys.map selection.ofRat)) := by
  have h := capitalLowerLoop_le precision hh0 hh1 hc0 (acc := 1) (accR := one)
    (by decide) (by rw [ofRat_one]; exact le_refl one) hs hy
  rwa [one_mul] at h

/-- Soundness of the computable outward-rounded certificate `reaches`:
whenever `reaches precision hedge stakes candidate ys alpha = true`, the exact
real capital at `candidate` is at least `1 / alpha`. -/
@[trust_claim]
theorem reaches_sound (precision : Nat) {hedge candidate alpha : Rat}
    (hh0 : 0 ≤ hedge) (hh1 : hedge ≤ 1) (hc0 : 0 ≤ candidate)
    {stakes ys : List Rat}
    (hs : ∀ s ∈ stakes, 0 ≤ s) (hy : ∀ y ∈ ys, 0 ≤ y)
    (hreach : reaches precision hedge stakes candidate ys alpha = true) :
    le (inverse (selection.ofRat alpha))
      (capitalList (selection.ofRat hedge) (selection.ofRat candidate)
        (stakes.map selection.ofRat) (ys.map selection.ofRat)) := by
  have hdec := of_decide_eq_true hreach
  have hαPos : lt zero (selection.ofRat alpha) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 alpha).mpr hdec.1
  have hinvPos : lt zero (inverse (selection.ofRat alpha)) := inverse_of_positive_positive hαPos
  have hprod : le one (mul (selection.ofRat alpha)
      (selection.ofRat (capitalLower precision hedge stakes candidate ys))) := by
    rw [← ofRat_mul, ← ofRat_one]
    exact (ofRat_le_iff 1 _).mpr hdec.2
  have hlower : le (inverse (selection.ofRat alpha))
      (selection.ofRat (capitalLower precision hedge stakes candidate ys)) := by
    have hscaled := mul_le_mul_nonnegative_left hprod (le_of_lt hinvPos)
    rw [mul_one, ← mul_assoc, inverse_mul_cancel (nonzero_of_positive hαPos), one_mul] at hscaled
    exact hscaled
  exact le_trans hlower (capitalLower_le_capitalList precision hh0 hh1 hc0 hs hy)

/-- Computable predictable plug-in stakes matching Waudby-Smith & Ramdas (2024)
and `pplbench/betting.py`'s `bets`: `λ_i = √(2 log(1/α) / (n · σ_i²))` computed
via certified `Enclosure.logPoint` and `Enclosure.sqrtLower` on strictly earlier draws. -/
@[expose] def plugInStakes (ys : List Rat) (alpha : Rat) (precision : Nat := 24) : List Rat :=
  let n := ys.length
  if n == 0 || alpha ≤ 0 || 1 ≤ alpha then
    ys.map (fun _ => 0)
  else
    let logInv := max 0 (logPoint precision (1 / alpha)).1
    let numerator := 2 * logInv
    let rec go (seen : Nat) (sumY : Rat) (sumSq : Rat) : List Rat → List Rat
      | [] => []
      | y :: rest =>
          let sigmaSq := (1 / 4 + sumSq) / ((seen + 1 : Nat) : Rat)
          let stake := sqrtLower precision (numerator / ((n : Rat) * sigmaSq))
          let nextSeen := seen + 1
          let nextSumY := sumY + y
          let nextMean := (1 / 2 + nextSumY) / ((nextSeen + 1 : Nat) : Rat)
          let diff := y - nextMean
          stake :: go nextSeen nextSumY (sumSq + diff * diff) rest
    go 0 0 0 ys

theorem plugInStakes_nonneg (ys : List Rat) (alpha : Rat) (precision : Nat) :
    ∀ s ∈ plugInStakes ys alpha precision, 0 ≤ s := by
  unfold plugInStakes
  dsimp only
  split
  · intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨_, _, rfl⟩
    exact Rat.le_refl
  · intro s hs
    have hgo : ∀ (seen : Nat) (sumY sumSq : Rat) (xs : List Rat),
        ∀ t ∈ plugInStakes.go precision ys.length (2 * max 0 (logPoint precision (1 / alpha)).1)
          seen sumY sumSq xs, 0 ≤ t := by
      intro seen sumY sumSq xs
      induction xs generalizing seen sumY sumSq with
      | nil => intro t ht; cases ht
      | cons y rest ih =>
          intro t ht
          simp only [plugInStakes.go, List.mem_cons] at ht
          rcases ht with rfl | hmem
          · exact sqrtLower_nonnegative precision _
          · exact ih _ _ _ t hmem
    exact hgo 0 0 0 ys s hs

/-- Exact rational bisection finding the largest `m ∈ [0, 1]` certified by
`reaches` within `halvings` steps (returning `0` if none certifies). -/
@[expose] def bisectLower (precision : Nat) (hedge : Rat) (stakes : List Rat)
    (ys : List Rat) (alpha : Rat) : Nat → Rat → Rat → Rat
  | 0, low, _ => low
  | k + 1, low, high =>
      let mid := (low + high) / 2
      if reaches precision hedge stakes mid ys alpha then
        bisectLower precision hedge stakes ys alpha k mid high
      else
        bisectLower precision hedge stakes ys alpha k low mid

theorem bisectLower_certified (precision : Nat) (hedge : Rat) (stakes ys : List Rat) (alpha : Rat) :
    ∀ (k : Nat) (low high : Rat),
      (0 < low → reaches precision hedge stakes low ys alpha = true) →
      (0 < bisectLower precision hedge stakes ys alpha k low high →
        reaches precision hedge stakes (bisectLower precision hedge stakes ys alpha k low high) ys alpha = true)
  | 0, _, _, hlow => hlow
  | k + 1, low, high, hlow => by
      simp only [bisectLower]
      split
      · rename_i hmid
        exact bisectLower_certified precision hedge stakes ys alpha k _ high (fun _ => hmid)
      · exact bisectLower_certified precision hedge stakes ys alpha k low _ hlow

theorem bisectLower_bounds (precision : Nat) (hedge : Rat) (stakes ys : List Rat) (alpha : Rat) :
    ∀ (k : Nat) (low high : Rat), 0 ≤ low → low ≤ high → high ≤ 1 →
      0 ≤ bisectLower precision hedge stakes ys alpha k low high ∧
        bisectLower precision hedge stakes ys alpha k low high ≤ 1
  | 0, low, high, h0, hle, h1 => ⟨h0, Rat.le_trans hle h1⟩
  | k + 1, low, high, h0, hle, h1 => by
      simp only [bisectLower]
      have hmidLo : low ≤ (low + high) / 2 := by grind
      have hmidHi : (low + high) / 2 ≤ high := by grind
      split
      · exact bisectLower_bounds precision hedge stakes ys alpha k _ high
          (Rat.le_trans h0 hmidLo) hmidHi h1
      · exact bisectLower_bounds precision hedge stakes ys alpha k low _
          h0 hmidLo (Rat.le_trans hmidHi h1)

/-- Computable outward-rounded Waudby-Smith & Ramdas (2024) betting lower
confidence bound on `[0, 1]`. -/
@[expose] def bettingLowerBound (ys : List Rat) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : Rat :=
  if ys.isEmpty || alpha ≤ 0 || 1 ≤ alpha then 0
  else
    let stakes := plugInStakes ys alpha precision
    bisectLower precision (1 / 2) stakes ys alpha halvings 0 1

/-- Every positive value returned by `bettingLowerBound` is outward-rounded certified
by `reaches`. -/
@[trust_claim]
theorem bettingLowerBound_certified (ys : List Rat) (alpha : Rat)
    (precision halvings : Nat)
    (hpos : 0 < bettingLowerBound ys alpha precision halvings) :
    reaches precision (1 / 2) (plugInStakes ys alpha precision)
      (bettingLowerBound ys alpha precision halvings) ys alpha = true := by
  unfold bettingLowerBound at hpos ⊢
  split at hpos
  · exact absurd hpos (Rat.lt_irrefl)
  · rename_i hok
    rw [ite_eq_right hok]
    exact bisectLower_certified precision (1 / 2) (plugInStakes ys alpha precision) ys alpha
      halvings 0 1 (fun h => absurd h Rat.lt_irrefl) hpos

/-- Computable outward-rounded betting upper confidence bound on `[0, 1]`. -/
@[expose] def bettingUpperBound (ys : List Rat) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : Rat :=
  1 - bettingLowerBound (ys.map fun y => 1 - y) alpha precision halvings

/-- Computes a tight, non-asymptotic `(1 - α)` betting confidence interval
`[lo, hi]` for the mean of observations in `[0, 1]` (Waudby-Smith & Ramdas
2024), using outward-rounded rational arithmetic so numerical rounding can never
undercut the coverage guarantee.

Splits the error budget `alpha` evenly into `alpha / 2` for the lower and upper
one-sided betting bounds. -/
@[expose] def bettingBounds (ys : List Rat) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : Rat × Rat :=
  let halfAlpha := alpha / 2
  (bettingLowerBound ys halfAlpha precision halvings,
   bettingUpperBound ys halfAlpha precision halvings)

/-- Computable outward-rounded betting lower confidence bound on `[a, b]`. -/
@[expose] def bettingLowerBoundBounded (a b : Rat) (xs : List Rat) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : Rat :=
  if b ≤ a then a
  else
    let span := b - a
    let ys := xs.map fun x => (x - a) / span
    a + span * bettingLowerBound ys alpha precision halvings

/-- Computable outward-rounded betting upper confidence bound on `[a, b]`. -/
@[expose] def bettingUpperBoundBounded (a b : Rat) (xs : List Rat) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : Rat :=
  if b ≤ a then b
  else
    let span := b - a
    let ys := xs.map fun x => (x - a) / span
    a + span * bettingUpperBound ys alpha precision halvings

/-- Computes a tight, non-asymptotic `(1 - α)` betting confidence interval for
the mean of observations bounded inside `[a, b]`, rescaling to `[0, 1]` and
mapping the outward-rounded bounds back to `[a, b]`. -/
@[expose] def bettingBoundsBounded (a b : Rat) (xs : List Rat) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : Rat × Rat :=
  let halfAlpha := alpha / 2
  (bettingLowerBoundBounded a b xs halfAlpha precision halvings,
   bettingUpperBoundBounded a b xs halfAlpha precision halvings)

/-- Computable extended betting confidence bounds for `Unit ⊕ Rat` observations:
any `Sum.inl ()` immediately certifies `(.posInf, .posInf)`. -/
@[expose] def extendedBettingBounds (a b : Rat) (xs : List (Unit ⊕ Rat)) (alpha : Rat)
    (precision : Nat := 24) (halvings : Nat := 32) : ExtendedBound × ExtendedBound :=
  if anyInl xs then (.posInf, .posInf)
  else
    let finiteXs := extractFinite a xs
    let (lo, hi) := bettingBoundsBounded a b finiteXs alpha precision halvings
    (.finite lo, .finite hi)

/-- Convexity of `exp` on `[0, 1]`: `exp(t y) ≤ (1 - y) + y exp(t)`. -/
theorem hoeffding_exp_convex {y : Carrier} (hy : unitSet y) (t : Carrier) :
    le (exp (mul t y)) (add (sub one y) (mul y (exp t))) := by
  have h0 := Gaussian.exp_tangent (neg (mul t y))
  have h1 := Gaussian.exp_tangent (mul t (sub one y))
  have hexpPos : le zero (exp (mul t y)) := le_of_lt (exp_positive _)
  have hleft := mul_le_mul_nonnegative_right h0 hexpPos
  have hright := mul_le_mul_nonnegative_right h1 hexpPos
  rw [← exp_add, show add (neg (mul t y)) (mul t y) = zero by real_grind, exp_zero] at hleft
  rw [← exp_add, show add (mul t (sub one y)) (mul t y) = t by real_grind] at hright
  have ha := mul_le_mul_nonnegative_left hleft (sub_nonnegative hy.2)
  have hb := mul_le_mul_nonnegative_left hright hy.1
  have hsum := add_le_add ha hb
  have hident :
      add (mul (sub one y) (mul (add one (neg (mul t y))) (exp (mul t y))))
        (mul y (mul (add one (mul t (sub one y))) (exp (mul t y)))) = exp (mul t y) := by
    real_grind
  rw [hident] at hsum
  real_grind

private theorem hoeffding_g_nonpos_of_pos {μ : Carrier} (hμ0 : lt zero μ) (hμ1 : lt μ one) :
    ∀ t : Carrier,
      le (sub (sub (logIntegral (add (sub one μ) (mul μ (exp t)))) (mul t μ))
        (div (mul t t) (selection.ofRat 8))) zero := by
  let denom : Carrier → Carrier := fun x => add (sub one μ) (mul μ (exp x))
  let p : Carrier → Carrier := fun x => div (mul μ (exp x)) (denom x)
  let g : Carrier → Carrier := fun x =>
    sub (sub (logIntegral (denom x)) (mul x μ)) (div (mul x x) (selection.ofRat 8))
  let g' : Carrier → Carrier := fun x => sub (sub (p x) μ) (div x (selection.ofRat 4))
  let g'' : Carrier → Carrier := fun x =>
    sub (mul (p x) (sub one (p x))) (div one (selection.ofRat 4))
  have hdenomPos : ∀ x, lt zero (denom x) := fun x => by
    have h1 : lt zero (sub one μ) := sub_positive_iff.mpr hμ1
    have h2 : lt zero (mul μ (exp x)) := mul_positive hμ0 (exp_positive x)
    show lt zero (add (sub one μ) (mul μ (exp x)))
    real_grind
  have hdenomNe : ∀ x, denom x ≠ zero := fun x => nonzero_of_positive (hdenomPos x)
  have hfourNe : selection.ofRat 4 ≠ zero :=
    nonzero_of_positive (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 4).mpr (by decide))
  have heightNe : selection.ofRat 8 ≠ zero :=
    nonzero_of_positive (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 8).mpr (by decide))
  have hgDeriv : ∀ x, HasDerivative g x (g' x) := by
    intro x
    have hdDenom : HasDerivative denom x (mul μ (exp x)) := by
      have h := hasDerivative_add (hasDerivative_const (sub one μ) x)
        (hasDerivative_smul μ (hasDerivative_exp x))
      rwa [zero_add] at h
    have hdLog : HasDerivative (fun z => logIntegral (denom z)) x (p x) := by
      have h := hasDerivative_comp (hasDerivative_log (hdenomPos x)) hdDenom
      have heq : mul (inverse (denom x)) (mul μ (exp x)) = p x := by
        unfold p; rw [div_eq_mul_inverse, mul_comm]
      rwa [heq] at h
    have hdLin : HasDerivative (fun z => mul z μ) x μ := by
      have h := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_const μ x)
      rwa [one_mul, mul_zero, add_zero] at h
    have hdQuad : HasDerivative (fun z => div (mul z z) (selection.ofRat 8)) x
        (div x (selection.ofRat 4)) := by
      have hsq := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)
      rw [one_mul, mul_one] at hsq
      have hsc := hasDerivative_smul (inverse (selection.ofRat 8)) hsq
      have hcongr : (fun z => mul (inverse (selection.ofRat 8)) (mul z z)) =
          (fun z => div (mul z z) (selection.ofRat 8)) := by
        funext z; rw [div_eq_mul_inverse, mul_comm]
      rw [hcongr] at hsc
      have hval : mul (inverse (selection.ofRat 8)) (add x x) = div x (selection.ofRat 4) := by
        have h84 : selection.ofRat 8 = mul (selection.ofRat 2) (selection.ofRat 4) := by
          rw [← ofRat_mul]; congr 1; grind
        rw [div_eq_mul_inverse, h84]
        real_grind
      rwa [hval] at hsc
    exact hasDerivative_sub (hasDerivative_sub hdLog hdLin) hdQuad
  have hg'Deriv : ∀ x, HasDerivative g' x (g'' x) := by
    intro x
    have hdNum : HasDerivative (fun z => mul μ (exp z)) x (mul μ (exp x)) :=
      hasDerivative_smul μ (hasDerivative_exp x)
    have hdDenom : HasDerivative denom x (mul μ (exp x)) := by
      have h := hasDerivative_add (hasDerivative_const (sub one μ) x) hdNum
      rwa [zero_add] at h
    have hdP : HasDerivative p x (mul (p x) (sub one (p x))) := by
      have hq := hasDerivative_div hdNum hdDenom (hdenomNe x)
      have hval :
          div (sub (mul (mul μ (exp x)) (denom x)) (mul (mul μ (exp x)) (mul μ (exp x))))
            (mul (denom x) (denom x)) = mul (p x) (sub one (p x)) := by
        unfold p
        have hd := hdenomNe x
        real_grind
      rwa [hval] at hq
    have hdDiv4 : HasDerivative (fun z => div z (selection.ofRat 4)) x
        (div one (selection.ofRat 4)) := by
      have h := hasDerivative_smul (inverse (selection.ofRat 4)) (hasDerivative_identity x)
      have hcongr : (fun z => mul (inverse (selection.ofRat 4)) z) =
          (fun z => div z (selection.ofRat 4)) := by
        funext z; rw [div_eq_mul_inverse, mul_comm]
      rw [hcongr, mul_one, ← one_mul (inverse (selection.ofRat 4)), ← div_eq_mul_inverse] at h
      exact h
    have hsub1 := hasDerivative_sub hdP (hasDerivative_const μ x)
    rw [sub_zero] at hsub1
    exact hasDerivative_sub hsub1 hdDiv4
  have hg''Nonpos : ∀ x, le (g'' x) zero := by
    intro x
    have hsq := mul_self_nonnegative (sub (p x) (selection.ofRat (1 / 2)))
    have h4 : mul (selection.ofRat (1 / 2)) (selection.ofRat (1 / 2)) = div one (selection.ofRat 4) := by
      rw [← ofRat_mul, ← ofRat_one, ← ofRat_div]
      congr 1; grind
    have hhalf : add (selection.ofRat (1 / 2)) (selection.ofRat (1 / 2)) = one := by
      rw [← ofRat_add, ← ofRat_one]; congr 1; grind
    have halg : sub (mul (p x) (sub one (p x))) (div one (selection.ofRat 4)) =
        neg (mul (sub (p x) (selection.ofRat (1 / 2))) (sub (p x) (selection.ofRat (1 / 2)))) := by
      rw [← h4]
      real_grind
    show le (sub (mul (p x) (sub one (p x))) (div one (selection.ofRat 4))) zero
    rw [halg]
    real_grind
  have hg0 : g zero = zero := by
    show sub (sub (logIntegral (add (sub one μ) (mul μ (exp zero)))) (mul zero μ))
      (div (mul zero zero) (selection.ofRat 8)) = zero
    rw [exp_zero, mul_one, show add (sub one μ) μ = one by real_grind, log_one,
      zero_mul, zero_mul, zero_div]
    real_grind
  have hg'0 : g' zero = zero := by
    show sub (sub (div (mul μ (exp zero)) (add (sub one μ) (mul μ (exp zero)))) μ)
      (div zero (selection.ofRat 4)) = zero
    rw [exp_zero, mul_one, show add (sub one μ) μ = one by real_grind,
      div_eq_mul_inverse, inverse_one, mul_one, zero_div]
    real_grind
  have hg'Nonpos : ∀ x, le zero x → le (g' x) zero := by
    intro x hx
    rw [← hg'0]
    exact le_of_hasDerivative_nonpositive (fun z _ _ => hg'Deriv z)
      (fun z _ _ => hg''Nonpos z)
      (by real_grind : lt (sub zero one) zero)
      (by real_grind : lt x (add x one)) hx
  have hg'Nonneg : ∀ x, le x zero → le zero (g' x) := by
    intro x hx
    rw [← hg'0]
    exact le_of_hasDerivative_nonpositive (fun z _ _ => hg'Deriv z)
      (fun z _ _ => hg''Nonpos z)
      (by real_grind : lt (sub x one) x)
      (by real_grind : lt zero one) hx
  intro t
  rcases le_total zero t with htpos | htneg
  · by_cases ht0 : t = zero
    · subst ht0; change le (g zero) zero; rw [hg0]; exact le_refl zero
    · have htStrict : lt zero t := ⟨htpos, fun h => ht0 (le_antisymm h htpos)⟩
      apply le_of_le_add_positive
      intro err herr
      rw [zero_add]
      have hcont := hasDerivative_continuous (hgDeriv zero)
      rcases hcont err herr with ⟨rad, hradPos, hclose⟩
      let eps := half (minReal t rad)
      have hminPos : lt zero (minReal t rad) := by
        classical
        unfold minReal
        split
        · exact htStrict
        · exact hradPos
      have hepsPos : lt zero eps := half_positive hminPos
      have hepsLtMin : lt eps (minReal t rad) := by
        have h := add_lt_add_left eps hepsPos
        rwa [add_zero, add_half] at h
      have hepsLtT : lt eps t := lt_of_lt_of_le hepsLtMin (minReal_le_left t rad)
      have hepsLtRad : lt (abs eps) rad := by
        rw [abs_of_nonnegative hepsPos.1]
        exact lt_of_lt_of_le hepsLtMin (minReal_le_right t rad)
      have hnear := (abs_lt.mp (hclose eps (nonzero_of_positive hepsPos) hepsLtRad)).2
      dsimp only at hnear
      rw [zero_add, hg0, sub_zero] at hnear
      have hdec := le_of_hasDerivative_nonpositive (fun z _ _ => hgDeriv z)
        (fun z hz _ => hg'Nonpos z hz.1)
        hepsPos (by real_grind : lt t (add t one)) hepsLtT.1
      exact le_trans hdec hnear.1
  · by_cases ht0 : t = zero
    · subst ht0; change le (g zero) zero; rw [hg0]; exact le_refl zero
    · have htStrict : lt t zero := ⟨htneg, fun h => ht0 (le_antisymm htneg h)⟩
      apply le_of_le_add_positive
      intro err herr
      rw [zero_add]
      have hcont := hasDerivative_continuous (hgDeriv zero)
      rcases hcont err herr with ⟨rad, hradPos, hclose⟩
      let eps := half (minReal (neg t) rad)
      have hnegTPos : lt zero (neg t) := neg_positive_iff.mpr htStrict
      have hminPos : lt zero (minReal (neg t) rad) := by
        classical
        unfold minReal
        split
        · exact hnegTPos
        · exact hradPos
      have hepsPos : lt zero eps := half_positive hminPos
      have hepsLtMin : lt eps (minReal (neg t) rad) := by
        have h := add_lt_add_left eps hepsPos
        rwa [add_zero, add_half] at h
      have hepsLtNegT : lt eps (neg t) := lt_of_lt_of_le hepsLtMin (minReal_le_left _ _)
      have hnegEpsGtT : lt t (neg eps) := by real_grind
      have hnegEpsLt0 : lt (neg eps) zero := by real_grind
      have hnegEpsSmall : lt (abs (neg eps)) rad := by
        rw [abs_neg, abs_of_nonnegative hepsPos.1]
        exact lt_of_lt_of_le hepsLtMin (minReal_le_right _ _)
      have hnear := (abs_lt.mp (hclose (neg eps) (nonzero_of_positive hepsPos ∘ fun h => by real_grind)
        hnegEpsSmall)).2
      dsimp only at hnear
      rw [zero_add, hg0, sub_zero] at hnear
      have hinc := le_of_hasDerivative_nonnegative (fun z _ _ => hgDeriv z)
        (fun z _ hz => hg'Nonneg z hz.1)
        (by real_grind : lt (sub t one) t) hnegEpsLt0 hnegEpsGtT.1
      exact le_trans hinc hnear.1

/-- Scalar Hoeffding MGF inequality: for `μ ∈ [0, 1]` and all `t : ℝ`,
`(1 - μ) e^{-t μ} + μ e^{t(1 - μ)} ≤ e^{t^2 / 8}`. -/
@[trust_claim]
theorem hoeffding_scalar_mgf {μ : Carrier} (hμ : unitSet μ) (t : Carrier) :
    le (add (mul (sub one μ) (exp (neg (mul t μ)))) (mul μ (exp (mul t (sub one μ)))))
      (exp (div (mul t t) (selection.ofRat 8))) := by
  have h8pos : lt zero (selection.ofRat 8) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 8).mpr (by decide)
  have hquadNonneg : le zero (div (mul t t) (selection.ofRat 8)) :=
    div_nonnegative (mul_self_nonnegative t) (le_of_lt h8pos)
  by_cases h0 : μ = zero
  · subst h0
    rw [sub_zero, mul_zero, neg_zero, exp_zero, one_mul, zero_mul, add_zero, ← exp_zero]
    exact exp_monotone hquadNonneg
  · by_cases h1 : μ = one
    · subst h1
      rw [sub_self, zero_mul, zero_add, one_mul, mul_zero, exp_zero, ← exp_zero]
      exact exp_monotone hquadNonneg
    · have hμ0 : lt zero μ := ⟨hμ.1, fun h => h0 (le_antisymm h hμ.1)⟩
      have hμ1 : lt μ one := ⟨hμ.2, fun h => h1 (le_antisymm hμ.2 h)⟩
      have hg := hoeffding_g_nonpos_of_pos hμ0 hμ1 t
      have hdenomPos : lt zero (add (sub one μ) (mul μ (exp t))) := by
        have ha : lt zero (sub one μ) := sub_positive_iff.mpr hμ1
        have hb : lt zero (mul μ (exp t)) := mul_positive hμ0 (exp_positive t)
        real_grind
      have hexp := exp_monotone hg
      rw [exp_zero] at hexp
      have hsplit :
          sub (sub (logIntegral (add (sub one μ) (mul μ (exp t)))) (mul t μ))
            (div (mul t t) (selection.ofRat 8)) =
          add (add (logIntegral (add (sub one μ) (mul μ (exp t)))) (neg (mul t μ)))
            (neg (div (mul t t) (selection.ofRat 8))) := by real_grind
      rw [hsplit, exp_add, exp_add, exp_log _ hdenomPos,
        exp_neg (div (mul t t) (selection.ofRat 8))] at hexp
      have hposQ := exp_positive (div (mul t t) (selection.ofRat 8))
      have hscaled := mul_le_mul_nonnegative_right hexp (le_of_lt hposQ)
      rw [one_mul, mul_assoc, inverse_mul_cancel (nonzero_of_positive hposQ), mul_one] at hscaled
      have hrewrite :
          mul (add (sub one μ) (mul μ (exp t))) (exp (neg (mul t μ))) =
            add (mul (sub one μ) (exp (neg (mul t μ)))) (mul μ (exp (mul t (sub one μ)))) := by
        rw [add_mul, mul_assoc, ← exp_add, show add t (neg (mul t μ)) = mul t (sub one μ) by real_grind]
      rwa [hrewrite] at hscaled

/-- Hoeffding's Lemma: for any probability law `ν` supported on `[0, 1]` with
mean `μ` and any real `t`, `∫ exp(t(y - μ)) dν(y) ≤ exp(t^2 / 8)`. -/
@[trust_claim]
theorem hoeffding_lemma {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) (t : Carrier) :
    ENNReal.le
      (lintegral ν (fun y => ENNReal.ofReal (exp (mul t (sub y μ)))))
      (ENNReal.ofReal (exp (div (mul t t) (selection.ofRat 8)))) := by
  have hμ := mean_mem_unitSet hprob hsupp hmean
  have haeId : ν.AEEq id (fun y => (clamp01 y).val) :=
    Measure.NullSet.mono hsupp fun y hne hy => hne (clamp01_of_mem hy).symm
  have hclampMean : HasRealIntegral ν (fun y => (clamp01 y).val) μ :=
    hasRealIntegral_congr_ae hmean
      (MeasurableMap.comp unitInclusion_measurable clamp01_measurable) haeId
  have hfactor : ν.AEEq
      (fun y => ENNReal.ofReal (exp (mul t (sub y μ))))
      (fun y => ENNReal.mul (ENNReal.ofReal (exp (neg (mul t μ))))
        (ENNReal.ofReal (exp (mul t (clamp01 y).val)))) := by
    refine Measure.NullSet.mono hsupp ?_
    intro y hne hy
    apply hne
    change ENNReal.ofReal (exp (mul t (sub y μ))) =
      ENNReal.mul (ENNReal.ofReal (exp (neg (mul t μ))))
        (ENNReal.ofReal (exp (mul t (unitInclusion (clamp01 y)))))
    rw [clamp01_of_mem hy, ← ofReal_mul (le_of_lt (exp_positive _)) (le_of_lt (exp_positive _)),
      ← exp_add, show add (neg (mul t μ)) (mul t y) = mul t (sub y μ) by real_grind]
  rw [lintegral_congr_ae hfactor,
    lintegral_smul _ _ (ofReal_measurable.comp (MeasurableMap.comp exp_measurable
      (measurable_mul (MeasurableMap.constant borel borel t)
        (MeasurableMap.comp unitInclusion_measurable clamp01_measurable))))]
  have hconv : ∀ y : Carrier,
      ENNReal.le (ENNReal.ofReal (exp (mul t (clamp01 y).val)))
        (ENNReal.ofReal (add (sub one (clamp01 y).val) (mul (clamp01 y).val (exp t)))) :=
    fun y => ENNReal.ofReal_monotone (hoeffding_exp_convex (clamp01 y).property t)
  have hlinInt : HasRealIntegral ν
      (fun y => add (sub one (clamp01 y).val) (mul (clamp01 y).val (exp t)))
      (add (sub one μ) (mul μ (exp t))) := by
    have h1 := (HasRealIntegral.const hprob one).sub hclampMean
    have h2 := (hclampMean.smul (exp t)).congr (fun y => mul_comm _ _)
    rw [mul_comm] at h2
    exact h1.add h2
  have hlinNonneg : ∀ y : Carrier, le zero (add (sub one (clamp01 y).val) (mul (clamp01 y).val (exp t))) :=
    fun y => add_nonnegative (sub_nonnegative (clamp01 y).property.2)
      (mul_nonnegative (clamp01 y).property.1 (le_of_lt (exp_positive t)))
  have hlinLint := hlinInt.lintegral_ofReal hlinNonneg
  refine ENNReal.le_trans
    (ENNReal.mul_le_mul_left (lintegral_mono ν hconv) _) ?_
  rw [hlinLint, ← ofReal_mul (le_of_lt (exp_positive _))
    (add_nonnegative (sub_nonnegative hμ.2) (mul_nonnegative hμ.1 (le_of_lt (exp_positive t))))]
  have hrew :
      mul (exp (neg (mul t μ))) (add (sub one μ) (mul μ (exp t))) =
        add (mul (sub one μ) (exp (neg (mul t μ)))) (mul μ (exp (mul t (sub one μ)))) := by
    rw [mul_add, mul_comm (exp (neg (mul t μ))) (sub one μ),
      mul_comm (exp (neg (mul t μ))) (mul μ (exp t)), mul_assoc, ← exp_add,
      show add t (neg (mul t μ)) = mul t (sub one μ) by real_grind]
  rw [hrew]
  exact ENNReal.ofReal_monotone (hoeffding_scalar_mgf hμ t)

/-- Sum of real elements of a list. -/
@[expose] noncomputable def realListSum : List Carrier → Carrier
  | [] => zero
  | x :: xs => add x (realListSum xs)

theorem realListSum_measurable : MeasurableMap (Space.list borel) borel realListSum := by
  have hfold : MeasurableMap (Space.product (Space.list borel) (Space.discrete Unit)) borel
      (fun p => p.1.foldr (fun head rest => add head rest) zero) :=
    ListSpace.fold_measurable (element := borel) (result := borel)
      (parameter := Space.discrete Unit) (initial := fun _ => zero)
      (step := fun p => add p.1 p.2.1)
      (MeasurableMap.constant _ borel zero)
      (measurable_add (Space.first_measurable _ _)
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
  have hcomp : MeasurableMap (Space.list borel) borel
      (fun xs => xs.foldr (fun head rest => add head rest) zero) :=
    MeasurableMap.comp hfold
      (Space.pair_measurable (MeasurableMap.identity (Space.list borel))
        (MeasurableMap.constant (Space.list borel) (Space.discrete Unit) ()))
  have heq : (fun xs : List Carrier => xs.foldr (fun head rest => add head rest) zero) = realListSum := by
    funext xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, realListSum, ih]
  rwa [heq] at hcomp

/-- Sample mean `(1 / n) ∑ x_i` on a list of length `n` (zero when `n = 0`). -/
@[expose] noncomputable def realSampleMean (n : Nat) (xs : List Carrier) : Carrier :=
  div (realListSum xs) (selection.ofRat (n : Rat))

private theorem hoeffding_mgf_listPower {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) (t : Carrier) :
    ∀ n : Nat,
      ENNReal.le
        (lintegral (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n)
          (fun ys => ENNReal.ofReal (exp (mul t (sub (realListSum ys) (mul (selection.ofRat (n : Rat)) μ))))))
        (ENNReal.ofReal (exp (mul (selection.ofRat (n : Rat)) (div (mul t t) (selection.ofRat 8)))))
  | 0 => by
      rw [Measure.listPower_zero,
        lintegral_dirac _ _ (ofReal_measurable.comp (MeasurableMap.comp exp_measurable
          (measurable_mul (MeasurableMap.constant _ borel t)
            (measurable_sub realListSum_measurable (MeasurableMap.constant _ borel _)))))]
      rw [realListSum, show selection.ofRat ((0 : Nat) : Rat) = zero from ofRat_zero,
        zero_mul, sub_zero, mul_zero, zero_mul]
      exact ENNReal.le_refl _
  | n + 1 => by
      let hSfin := Measure.SFinite.ofFinite hprob.to_finite
      have hcast : selection.ofRat ((n + 1 : Nat) : Rat) = add one (selection.ofRat (n : Rat)) := by
        rw [Rat.natCast_add, ofRat_add, show selection.ofRat ((1 : Nat) : Rat) = one from ofRat_one,
          add_comm]
      have hjointMeas : ENNRealMeasurable (Space.product borel (Space.list borel))
          (fun pair : Carrier × List Carrier =>
            ENNReal.ofReal (exp (mul t (sub (realListSum (pair.1 :: pair.2))
              (mul (selection.ofRat ((n + 1 : Nat) : Rat)) μ))))) :=
        ofReal_measurable.comp (MeasurableMap.comp exp_measurable
          (measurable_mul (MeasurableMap.constant _ borel t)
            (measurable_sub (MeasurableMap.comp realListSum_measurable (ListSpace.cons_measurable borel))
              (MeasurableMap.constant _ borel _))))
      rw [Measure.listPower_succ,
        lintegral_map _ _ (ListSpace.cons_measurable borel)
          (ofReal_measurable.comp (MeasurableMap.comp exp_measurable
            (measurable_mul (MeasurableMap.constant _ borel t)
              (measurable_sub realListSum_measurable (MeasurableMap.constant _ borel _))))),
        lintegral_prod ν _ _ hjointMeas]
      have hsplit : ∀ y : Carrier, ∀ ys : List Carrier,
          ENNReal.ofReal (exp (mul t (sub (realListSum (y :: ys))
            (mul (selection.ofRat ((n + 1 : Nat) : Rat)) μ)))) =
          ENNReal.mul
            (ENNReal.ofReal (exp (mul t (sub y μ))))
            (ENNReal.ofReal (exp (mul t (sub (realListSum ys) (mul (selection.ofRat (n : Rat)) μ))))) := by
        intro y ys
        rw [← ofReal_mul (le_of_lt (exp_positive _)) (le_of_lt (exp_positive _)), ← exp_add]
        congr 2
        rw [realListSum, hcast]
        real_grind
      have hinner : ∀ y : Carrier,
          lintegral (Measure.listPower ν hSfin n) (fun ys =>
            ENNReal.ofReal (exp (mul t (sub (realListSum (y :: ys))
              (mul (selection.ofRat ((n + 1 : Nat) : Rat)) μ))))) =
          ENNReal.mul (ENNReal.ofReal (exp (mul t (sub y μ))))
            (lintegral (Measure.listPower ν hSfin n) (fun ys =>
              ENNReal.ofReal (exp (mul t (sub (realListSum ys) (mul (selection.ofRat (n : Rat)) μ)))))) := by
        intro y
        rw [lintegral_congr _ (fun ys => hsplit y ys),
          lintegral_smul _ _ (ofReal_measurable.comp (MeasurableMap.comp exp_measurable
            (measurable_mul (MeasurableMap.constant _ borel t)
              (measurable_sub realListSum_measurable (MeasurableMap.constant _ borel _)))))]
      rw [lintegral_congr _ hinner]
      let innerIntegral : ENNReal :=
        lintegral (Measure.listPower ν hSfin n) (fun ys =>
          ENNReal.ofReal (exp (mul t (sub (realListSum ys) (mul (selection.ofRat (n : Rat)) μ)))))
      have houter :
          lintegral ν (fun y => ENNReal.mul (ENNReal.ofReal (exp (mul t (sub y μ)))) innerIntegral) =
          ENNReal.mul
            (lintegral ν (fun y => ENNReal.ofReal (exp (mul t (sub y μ)))))
            innerIntegral := by
        have hcomm : (fun y => ENNReal.mul (ENNReal.ofReal (exp (mul t (sub y μ)))) innerIntegral) =
            (fun y => ENNReal.mul innerIntegral (ENNReal.ofReal (exp (mul t (sub y μ))))) := by
          funext y; exact ENNReal.mul_comm _ _
        rw [hcomm, lintegral_smul _ _ (ofReal_measurable.comp (MeasurableMap.comp exp_measurable
          (measurable_mul (MeasurableMap.constant borel borel t)
            (measurable_sub (MeasurableMap.identity borel) (MeasurableMap.constant borel borel μ))))),
          ENNReal.mul_comm]
      rw [houter]
      have h1 := hoeffding_lemma hprob hsupp hmean t
      have h2 := hoeffding_mgf_listPower hprob hsupp hmean t n
      refine ENNReal.le_trans (ENNReal.mul_le_mul_right h1 _)
        (ENNReal.le_trans (ENNReal.mul_le_mul_left h2 _) ?_)
      rw [← ofReal_mul (le_of_lt (exp_positive _)) (le_of_lt (exp_positive _)), ← exp_add]
      have hexpEq :
          add (div (mul t t) (selection.ofRat 8))
            (mul (selection.ofRat (n : Rat)) (div (mul t t) (selection.ofRat 8))) =
          mul (selection.ofRat ((n + 1 : Nat) : Rat)) (div (mul t t) (selection.ofRat 8)) := by
        rw [hcast]; real_grind
      rw [hexpEq]
      exact ENNReal.le_refl _

/-- Outward-rounded Hoeffding margin `√(log(1/α) / (2 n))` computed via
`Enclosure.logPoint` and `Enclosure.sqrtUpper`. -/
@[expose] def hoeffdingMargin (n : Nat) (alpha : Rat) (precision : Nat := 32) : Rat :=
  if n == 0 || alpha ≤ 0 || 1 ≤ alpha then 1
  else
    let logHi := (logPoint precision (1 / alpha)).2
    let spread := logHi / ((2 * n : Nat) : Rat)
    sqrtUpper precision spread

theorem hoeffdingMargin_sound {n : Nat} (hn : 0 < n) {alpha : Rat}
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (precision : Nat) :
    le (div (logIntegral (inverse (selection.ofRat alpha))) (selection.ofRat ((2 * n : Nat) : Rat)))
      (mul (selection.ofRat (hoeffdingMargin n alpha precision))
        (selection.ofRat (hoeffdingMargin n alpha precision))) := by
  unfold hoeffdingMargin
  have hcond : (n == 0 || alpha ≤ 0 || 1 ≤ alpha) = false := by
    have h1 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
    have h2 : decide (alpha ≤ 0) = false := by
      rw [decide_eq_false_iff_not]; exact Rat.not_le.mpr hα0
    have h3 : decide (1 ≤ alpha) = false := by
      rw [decide_eq_false_iff_not]; exact Rat.not_le.mpr hα1
    simp [h1, h2, h3]
  rw [hcond, ite_eq_right (by decide)]
  have hinvPos : 0 < 1 / alpha := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hα0
  have hlogCont := (logPoint_contains precision hinvPos).2
  have h1lt : (1 : Rat) < 1 / alpha := by
    rw [Rat.div_def, Rat.one_mul]
    have hinv := inv_le_inv_of_positive hα0 (Rat.le_of_lt hα1)
    have h1inv : (1 : Rat)⁻¹ = 1 := by
      rw [← Rat.one_mul (1 : Rat)⁻¹]
      exact Rat.mul_inv_cancel 1 (by decide)
    rw [h1inv] at hinv
    have hne : alpha⁻¹ ≠ 1 := by
      intro heq
      have hmul := congrArg (· * alpha) heq
      rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hα0), Rat.one_mul] at hmul
      exact Rat.ne_of_lt hα1 hmul.symm
    exact Rat.lt_of_le_of_ne hinv (Ne.symm hne)
  have hlogPos : le zero (logIntegral (selection.ofRat (1 / alpha))) := by
    rw [← log_one, ← ofRat_one]
    exact log_monotone _ _ (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 1).mpr (by decide))
      ((ofRat_le_iff 1 (1 / alpha)).mpr (Rat.le_of_lt h1lt))
  have hlogHiNonneg : 0 ≤ (logPoint precision (1 / alpha)).2 :=
    (ofRat_le_iff 0 _).mp (by rw [ofRat_zero]; exact le_trans hlogPos hlogCont)
  have h2nPos : (0 : Rat) < ((2 * n : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hspreadNonneg : 0 ≤ (logPoint precision (1 / alpha)).2 / ((2 * n : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hlogHiNonneg (Rat.le_of_lt (Rat.inv_pos.mpr h2nPos))
  have hsq := Rat.le_of_lt (lt_sqrtUpper_square precision hspreadNonneg)
  have hsqR : le (selection.ofRat ((logPoint precision (1 / alpha)).2 / ((2 * n : Nat) : Rat)))
      (mul (selection.ofRat (sqrtUpper precision ((logPoint precision (1 / alpha)).2 / ((2 * n : Nat) : Rat))))
        (selection.ofRat (sqrtUpper precision ((logPoint precision (1 / alpha)).2 / ((2 * n : Nat) : Rat))))) := by
    rw [← ofRat_mul]
    exact (ofRat_le_iff _ _).mpr hsq
  refine le_trans ?_ hsqR
  rw [ofRat_div]
  have h2nPosR : lt zero (selection.ofRat ((2 * n : Nat) : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 _).mpr h2nPos
  have hinvEq : selection.ofRat (1 / alpha) = inverse (selection.ofRat alpha) := by
    rw [Rat.div_def, Rat.one_mul, ofRat_inverse]
  rw [hinvEq] at hlogCont
  exact div_le_div_right h2nPosR hlogCont

/-- Finite-sample Hoeffding lower confidence bound guarantee for bounded
observations in `[0, 1]`: for any sample size `n > 0`, the true mean `μ` falls
more than `hoeffdingMargin n alpha precision` below the sample mean with
probability at most `alpha`.

Kernel-checked against `Measure.listPower ν _ n` using the outward-rounded
`Enclosure` margin `hoeffdingMargin` for any probability law `ν` supported on
`[0, 1]` with certified mean `μ` and `0 < alpha < 1`. -/
@[trust_claim]
theorem hoeffding_lower_bound_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {n : Nat} (hn : 0 < n)
    {alpha : Rat} (hα0 : 0 < alpha) (hα1 : alpha < 1) (precision : Nat) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => lt μ (sub (realSampleMean n ys) (selection.ofRat (hoeffdingMargin n alpha precision)))))
      (ENNReal.ofReal (selection.ofRat alpha)) := by
  let eps : Carrier := selection.ofRat (hoeffdingMargin n alpha precision)
  let t : Carrier := mul (selection.ofRat 4) eps
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  have hnPos : lt zero (selection.ofRat (n : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr hn)
  have hnNe : selection.ofRat (n : Rat) ≠ zero := nonzero_of_positive hnPos
  have hepsNonneg : le zero eps := by
    unfold eps hoeffdingMargin
    split
    · rw [ofRat_one]; exact one_nonnegative
    · rw [← ofRat_zero]; exact (ofRat_le_iff 0 _).mpr (sqrtUpper_nonnegative precision _)
  have htNonneg : le zero t :=
    mul_nonnegative (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 4).mpr (by decide)) hepsNonneg
  have hsub : Set.Subset
      (fun ys => lt μ (sub (realSampleMean n ys) eps))
      (upperLevel
        (fun ys => ENNReal.ofReal (exp (mul t (sub (realListSum ys) (mul (selection.ofRat (n : Rat)) μ)))))
        (ENNReal.ofReal (exp (mul t (mul (selection.ofRat (n : Rat)) eps))))) := by
    intro ys hlt
    have hdiff : le eps (sub (realSampleMean n ys) μ) := by real_grind
    have hscaled := mul_le_mul_nonnegative_left hdiff (le_of_lt hnPos)
    unfold realSampleMean at hscaled
    rw [mul_sub, mul_comm (selection.ofRat (n : Rat)) (div _ _),
      div_mul_cancel _ hnNe] at hscaled
    exact ENNReal.ofReal_monotone (exp_monotone (mul_le_mul_nonnegative_left hscaled htNonneg))
  have hmarkov := Measure.markov (Measure.listPower ν hSfin n)
    (ofReal_measurable.comp (MeasurableMap.comp exp_measurable
      (measurable_mul (MeasurableMap.constant _ borel t)
        (measurable_sub realListSum_measurable
          (MeasurableMap.constant _ borel (mul (selection.ofRat (n : Rat)) μ))))))
    (ENNReal.ofReal (exp (mul t (mul (selection.ofRat (n : Rat)) eps))))
  have hmgf := hoeffding_mgf_listPower hprob hsupp hmean t n
  have hcomb := ENNReal.le_trans
    (ENNReal.mul_le_mul_left ((Measure.listPower ν hSfin n).mono hsub) _)
    (ENNReal.le_trans hmarkov hmgf)
  have hαPosR : lt zero (selection.ofRat alpha) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 alpha).mpr hα0
  have hinvPosR : lt zero (inverse (selection.ofRat alpha)) := inverse_of_positive_positive hαPosR
  have hmargin := hoeffdingMargin_sound hn hα0 hα1 precision
  have hexpBound : le (exp (mul (selection.ofRat (n : Rat)) (div (mul t t) (selection.ofRat 8))))
      (mul (exp (mul t (mul (selection.ofRat (n : Rat)) eps))) (selection.ofRat alpha)) := by
    have h2nPosR : lt zero (selection.ofRat ((2 * n : Nat) : Rat)) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (by omega))
    have h2nEq : selection.ofRat ((2 * n : Nat) : Rat) =
        mul (selection.ofRat 2) (selection.ofRat (n : Rat)) := by
      rw [Rat.natCast_mul, ofRat_mul]
      rfl
    have hlogLe : le (logIntegral (inverse (selection.ofRat alpha)))
        (mul (selection.ofRat ((2 * n : Nat) : Rat)) (mul eps eps)) := by
      have hsc := mul_le_mul_nonnegative_left hmargin (le_of_lt h2nPosR)
      rwa [mul_comm (selection.ofRat ((2 * n : Nat) : Rat)) (div _ _),
        div_mul_cancel _ (nonzero_of_positive h2nPosR)] at hsc
    have hlogStep :
        le (sub (mul (selection.ofRat (n : Rat)) (div (mul t t) (selection.ofRat 8)))
            (mul t (mul (selection.ofRat (n : Rat)) eps)))
          (neg (logIntegral (inverse (selection.ofRat alpha)))) := by
      have h8eq : selection.ofRat 8 = mul (selection.ofRat 2) (selection.ofRat 4) := by
        rw [← ofRat_mul]; congr 1; grind
      have h16eq : mul (selection.ofRat 4) (selection.ofRat 4) =
          mul (selection.ofRat 2) (selection.ofRat 8) := by
        rw [← ofRat_mul, ← ofRat_mul]; congr 1; grind
      have halg : sub (mul (selection.ofRat (n : Rat)) (div (mul t t) (selection.ofRat 8)))
          (mul t (mul (selection.ofRat (n : Rat)) eps)) =
          neg (mul (selection.ofRat ((2 * n : Nat) : Rat)) (mul eps eps)) := by
        unfold t
        rw [h2nEq]
        have h8ne : selection.ofRat 8 ≠ zero :=
          nonzero_of_positive (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 8).mpr (by decide))
        real_grind
      rw [halg]
      exact neg_le_neg_iff.mpr hlogLe
    have hexpStep := exp_monotone hlogStep
    rw [sub_eq_add_neg, exp_add, exp_neg, exp_neg, exp_log _ hinvPosR, inverse_inverse] at hexpStep
    have hposE := exp_positive (mul t (mul (selection.ofRat (n : Rat)) eps))
    have hsc := mul_le_mul_nonnegative_left hexpStep (le_of_lt hposE)
    rwa [mul_comm (exp (mul t (mul (selection.ofRat (n : Rat)) eps)))
      (mul _ (inverse _)), mul_assoc, inverse_mul_cancel (nonzero_of_positive hposE),
      mul_one] at hsc
  have hmulBound : ENNReal.le
      (ENNReal.mul (ENNReal.ofReal (exp (mul t (mul (selection.ofRat (n : Rat)) eps))))
        (Measure.listPower ν hSfin n (fun ys => lt μ (sub (realSampleMean n ys) eps))))
      (ENNReal.mul (ENNReal.ofReal (exp (mul t (mul (selection.ofRat (n : Rat)) eps))))
        (ENNReal.ofReal (selection.ofRat alpha))) := by
    rw [← ofReal_mul (le_of_lt (exp_positive _)) hαPosR.1]
    exact ENNReal.le_trans hcomb (ENNReal.ofReal_monotone hexpBound)
  have hthreshPos : ENNReal.lt ENNReal.zero
      (ENNReal.ofReal (exp (mul t (mul (selection.ofRat (n : Rat)) eps)))) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (le_refl zero) (le_of_lt (exp_positive _))).mpr
      (exp_positive _)
  exact (ENNReal.mul_le_mul_left_iff (ENNReal.ofReal_finite _) hthreshPos).mp hmulBound

/-- Finite-sample Hoeffding upper confidence bound guarantee for bounded
observations in `[0, 1]`: for any sample size `n > 0`, the true mean `μ`
exceeds the sample mean plus `hoeffdingMargin n alpha precision` with
probability at most `alpha`.

Derived from `hoeffding_lower_bound_valid` by reflecting observations through
`y ↦ 1 - y`. -/
@[trust_claim]
theorem hoeffding_upper_bound_valid {ν : Measure borel} (hprob : Measure.IsProbability ν)
    (hsupp : ν (Set.complement unitSet) = ENNReal.zero) {μ : Carrier}
    (hmean : HasRealIntegral ν id μ) {n : Nat} (hn : 0 < n)
    {alpha : Rat} (hα0 : 0 < alpha) (hα1 : alpha < 1) (precision : Nat) :
    ENNReal.le
      (Measure.listPower ν (Measure.SFinite.ofFinite hprob.to_finite) n
        (fun ys => lt (add (realSampleMean n ys) (selection.ofRat (hoeffdingMargin n alpha precision))) μ))
      (ENNReal.ofReal (selection.ofRat alpha)) := by
  let hSfin := Measure.SFinite.ofFinite hprob.to_finite
  let νRef := ν.map reflect01 reflect01_measurable
  have hprobRef : Measure.IsProbability νRef := hprob.map reflect01 reflect01_measurable
  have hsuppRef : νRef (Set.complement unitSet) = ENNReal.zero := by
    rw [Measure.map_apply _ _ _ (borel.complement unitSet_measurable)]
    have hpre : Set.preimage reflect01 (Set.complement unitSet) = Set.complement unitSet := by
      apply Set.ext; intro y
      simp only [Set.preimage, Set.complement, unitSet, reflect01]
      exact not_congr ⟨fun ⟨h0, h1⟩ => ⟨by real_grind, by real_grind⟩,
        fun ⟨h0, h1⟩ => ⟨by real_grind, by real_grind⟩⟩
    rwa [hpre]
  have hmeanRef : HasRealIntegral νRef id (sub one μ) :=
    ((HasRealIntegral.const hprob one).sub hmean).map reflect01_measurable (MeasurableMap.identity borel)
  have hsumRef : ∀ ys : List Carrier,
      realListSum (ys.map reflect01) =
        sub (selection.ofRat (ys.length : Rat)) (realListSum ys) := by
    intro ys
    induction ys with
    | nil => simp [realListSum, ofRat_zero]; real_grind
    | cons y ys ih =>
        simp only [List.map_cons, realListSum, List.length_cons, ih, reflect01]
        rw [Rat.natCast_add, ofRat_add, show selection.ofRat ((1 : Nat) : Rat) = one from ofRat_one]
        real_grind
  have hnNe : selection.ofRat (n : Rat) ≠ zero :=
    nonzero_of_positive (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr hn))
  have hsub : Set.Subset
      (fun ys => lt (add (realSampleMean n ys) (selection.ofRat (hoeffdingMargin n alpha precision))) μ)
      (Set.union (fun ys => ys.length ≠ n)
        (Set.preimage (List.map reflect01)
          (fun zs => lt (sub one μ)
            (sub (realSampleMean n zs) (selection.ofRat (hoeffdingMargin n alpha precision)))))) := by
    intro ys hlt
    by_cases hlen : ys.length = n
    · right
      change lt (sub one μ)
        (sub (realSampleMean n (ys.map reflect01)) (selection.ofRat (hoeffdingMargin n alpha precision)))
      have hmeanFlip : realSampleMean n (ys.map reflect01) = sub one (realSampleMean n ys) := by
        unfold realSampleMean
        rw [hsumRef ys, hlen, sub_div, div_self hnNe]
      rw [hmeanFlip]
      real_grind
    · exact Or.inl hlen
  refine ENNReal.le_trans ((Measure.listPower ν hSfin n).mono hsub)
    (ENNReal.le_trans ((Measure.listPower ν hSfin n).union_le _ _) ?_)
  rw [Measure.listPower_length_null, ENNReal.zero_add]
  have hevMeas : (Space.list borel).Measurable
      (fun zs => lt (sub one μ)
        (sub (realSampleMean n zs) (selection.ofRat (hoeffdingMargin n alpha precision)))) :=
    measurable_lt (MeasurableMap.constant _ borel (sub one μ))
      (measurable_sub
        (measurable_div realListSum_measurable (MeasurableMap.constant _ borel _))
        (MeasurableMap.constant _ borel _))
  have hmapEq :
      Measure.listPower ν hSfin n
        (Set.preimage (List.map reflect01)
          (fun zs => lt (sub one μ)
            (sub (realSampleMean n zs) (selection.ofRat (hoeffdingMargin n alpha precision))))) =
      Measure.listPower νRef (Measure.SFinite.ofFinite hprobRef.to_finite) n
        (fun zs => lt (sub one μ)
          (sub (realSampleMean n zs) (selection.ofRat (hoeffdingMargin n alpha precision)))) := by
    rw [← Measure.map_apply _ (List.map reflect01) (listMap_measurable reflect01_measurable) hevMeas,
      listPower_map hSfin reflect01_measurable n,
      listPower_certificate_irrelevant νRef _ (Measure.SFinite.ofFinite hprobRef.to_finite) n]
  rw [hmapEq]
  exact hoeffding_lower_bound_valid hprobRef hsuppRef hmeanRef hn hα0 hα1 precision

/-- Computable sample mean of a rational list (zero on empty list). -/
@[expose] def ratMean (xs : List Rat) : Rat :=
  if xs.isEmpty then 0
  else xs.foldl (· + ·) 0 / (xs.length : Rat)

/-- Computable outward-rounded Hoeffding lower confidence bound on `[0, 1]`. -/
@[expose] def hoeffdingLowerBound (ys : List Rat) (alpha : Rat) (precision : Nat := 32) : Rat :=
  max 0 (ratMean ys - hoeffdingMargin ys.length alpha precision)

/-- Computable outward-rounded Hoeffding upper confidence bound on `[0, 1]`. -/
@[expose] def hoeffdingUpperBound (ys : List Rat) (alpha : Rat) (precision : Nat := 32) : Rat :=
  min 1 (ratMean ys + hoeffdingMargin ys.length alpha precision)

/-- Computes a closed-form, finite-sample `(1 - α)` Hoeffding confidence interval
`[lo, hi]` for the mean of observations in `[0, 1]` using outward-rounded
rational arithmetic.

Splits `alpha` evenly into `alpha / 2` for the lower and upper tails. Valid for
any sample size `n > 0` without distributional shape assumptions beyond
boundedness in `[0, 1]`. -/
@[expose] def hoeffdingBounds (ys : List Rat) (alpha : Rat) (precision : Nat := 32) : Rat × Rat :=
  let halfAlpha := alpha / 2
  (hoeffdingLowerBound ys halfAlpha precision, hoeffdingUpperBound ys halfAlpha precision)

/-- Computable outward-rounded two-sided Hoeffding confidence interval on `[a, b]`. -/
@[expose] def hoeffdingBoundsBounded (a b : Rat) (xs : List Rat) (alpha : Rat)
    (precision : Nat := 32) : Rat × Rat :=
  if b ≤ a then (a, b)
  else
    let span := b - a
    let (lo, hi) := hoeffdingBounds (xs.map fun x => (x - a) / span) alpha precision
    (a + span * lo, a + span * hi)

/-- Concrete kernel-checked outward-rounded betting certification witness:
eight draws of `1` with unit stakes reach `1 / (1 / 4) = 4` at candidate `1 / 2`. -/
@[trust_claim]
theorem witness_reaches_eight_ones :
    reaches 16 (1 / 2) [1, 1, 1, 1, 1, 1, 1, 1] (1 / 2) [1, 1, 1, 1, 1, 1, 1, 1] (1 / 4) = true := by
  decide +kernel

/-- Concrete kernel-checked exact real capital witness obtained from `reaches_sound`. -/
@[trust_claim]
theorem witness_capital_ge_four :
    le (inverse (selection.ofRat (1 / 4)))
      (capitalList (selection.ofRat (1 / 2)) (selection.ofRat (1 / 2))
        ([1, 1, 1, 1, 1, 1, 1, 1].map selection.ofRat)
        ([1, 1, 1, 1, 1, 1, 1, 1].map selection.ofRat)) :=
  reaches_sound 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s hs => by simp at hs; subst hs; decide +kernel)
    (fun y hy => by simp at hy; subst hy; decide +kernel)
    witness_reaches_eight_ones

/-- Concrete kernel-checked witness that any `Sum.inl ()` observation immediately
certifies `(.posInf, .posInf)`. -/
@[trust_claim]
theorem witness_extended_inl_posInf :
    extendedBettingBounds 0 1 [Sum.inr (1 / 2), Sum.inl ()] (1 / 20) 16 16 = (.posInf, .posInf) :=
  rfl

end

end Probability.Statistics.ConfidenceBound
