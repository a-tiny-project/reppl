module

public import RePPL.Execution.Probability.Partition
public import RePPL.Execution.Error.DrawThresholds
public import Probability.Measure.Uniform.Band
public import Probability.Measure.Kernel.Product.Basic
public import Probability.Measure.Integral.Real
public import Probability.Analysis.Real.Dominated
meta import Trust.Claim

@[expose] public section

/-! # Approximate `(ε, δ)`-Coupling Algebra over `Partition.joint`

Connects compiled finite-precision execution (`Outcome (ProfileValue profile ty)`)
to ideal `λCh` semantics over a shared probability space `(Ω, source, measure)`:
outside a measurable exceptional set `B` of measure at most `δ`, execution lands
in `Outcome.held` and satisfies `ValueRelations.ValueRel profile accuracy`.

Key constructions and theorems:
* `ApproxCoupled` with monotonicity, loss-mass and `Partition.joint` region bounds,
  and sequential / pairing composition (`δ_total ≤ δ_1 + δ_2`);
* quantized `p`-bit dyadic grid draw coupling (`δ = 0` on `uniform01`) and Polar
  Box-Muller `(1/2, 1/2)` corner refusal absorption (`δ = 2^-106`);
* branch / guard crossings recovering margin-separated `DrawThresholds` (`δ = 0`)
  and anti-concentrated continuous guard bands (`δ_guard = δ_x + M * ε_x`);
* bounded-Lipschitz (`W_1`) expectation drift (`|E_hat - E| ≤ L * ε + 2 * B_h * δ`);
* scale-invariant `.sfin` normalized posterior expectation drift under `LogClose`
  requiring only `Z > 0` with no evidence floor.
-/

set_option autoImplicit false

namespace RePPL.Execution.Probability.Coupling

open RePPL.Ch RePPL.Ch.Carrier.Domain RePPL.Ch.Syntax.Type
open RePPL.Choir.Binary64 RePPL.Choir.Binary64.Format
open RePPL.Execution.Observation RePPL.Execution.Error
open Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction
open Probability.Real.Construction.Dedekind

private theorem ofRat_nonneg {q : Rat} (nonneg : 0 ≤ q) : le zero (selection.ofRat q) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 q).mpr nonneg

private theorem dedekind_zero_lt_one : lt zero one := by
  rw [← ofRat_zero, ← ofRat_one]
  exact (ofRat_lt_iff 0 1).mpr (by decide)

private theorem dedekind_add_lt_add_right {a b c : DomainReal} (h : lt a b) :
    lt (add a c) (add b c) :=
  ⟨add_le_add h.1 (le_refl c), fun rev => h.2 (by
    have s := add_le_add rev (le_refl (neg c))
    rwa [add_assoc, add_assoc, add_neg, add_zero, add_zero] at s)⟩

/-- Classical boolean decision of `Dedekind.lt a b`. -/
noncomputable def realLtBool (a b : DomainReal) : Bool :=
  @decide (lt a b) (Classical.propDecidable (lt a b))

theorem realLtBool_eq_true {a b : DomainReal} (h : lt a b) : realLtBool a b = true :=
  @decide_eq_true (lt a b) (Classical.propDecidable (lt a b)) h

theorem realLtBool_eq_false {a b : DomainReal} (h : ¬ lt a b) : realLtBool a b = false :=
  @decide_eq_false (lt a b) (Classical.propDecidable (lt a b)) h

private theorem ennreal_ofReal_mul {a b : DomainReal} (ha : le zero a) (hb : le zero b) :
    ENNReal.ofReal (Dedekind.mul a b) = ENNReal.mul (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  have hab : le zero (Dedekind.mul a b) := mul_nonnegative ha hb
  rw [ENNReal.ofReal_of_nonnegative hab, ENNReal.ofReal_of_nonnegative ha,
    ENNReal.ofReal_of_nonnegative hb]
  rfl

private theorem ennreal_ofReal_rat_add {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (selection.ofRat (a + b)) =
      ENNReal.add (ENNReal.ofReal (selection.ofRat a)) (ENNReal.ofReal (selection.ofRat b)) := by
  rw [ofRat_add]
  exact ENNReal.ofReal_add (ofRat_nonneg ha) (ofRat_nonneg hb)

private theorem ennreal_ofReal_rat_mul {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (selection.ofRat (a * b)) =
      ENNReal.mul (ENNReal.ofReal (selection.ofRat a)) (ENNReal.ofReal (selection.ofRat b)) := by
  rw [ofRat_mul]
  exact ennreal_ofReal_mul (ofRat_nonneg ha) (ofRat_nonneg hb)

private theorem natCast_pow2 : ∀ bits : Nat, ((2 ^ bits : Nat) : Rat) = (2 : Rat) ^ bits
  | 0 => by decide +kernel
  | n + 1 => by
      rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, natCast_pow2 n]
      rfl

private theorem pow2_pos_rat : ∀ bits : Nat, (0 : Rat) < (2 : Rat) ^ bits
  | 0 => by decide +kernel
  | n + 1 => by
      rw [Rat.pow_succ]
      exact Rat.mul_pos (pow2_pos_rat n) (by decide)

private theorem power_neg_eq_inv_pow2 (bits : Nat) :
    power (-(bits : Int)) = (1 : Rat) / (2 : Rat) ^ bits := by
  cases bits with
  | zero => decide +kernel
  | succ n =>
      unfold power
      have hNeg : ¬ (0 : Int) ≤ -((n + 1 : Nat) : Int) := by omega
      have hAbs : (-((n + 1 : Nat) : Int)).natAbs = n + 1 := by omega
      simp only [hNeg, ↓reduceIte, hAbs, Rat.div_def, Rat.one_mul]

/-- Every probability measure carries a constructive s-finite witness. -/
noncomputable def sFiniteOfIsProbability {α : Type} {space : Space α}
    {measure : Measure space} (prob : Measure.IsProbability measure) :
    Measure.SFinite measure :=
  Measure.SFinite.ofFinite ⟨by rw [prob.univ_eq_one]; exact True.intro⟩

/-! ### Core `(ε, δ)`-Coupling predicate -/

/-- `(ε, δ)`-coupling between an ideal measurable map `ideal` and a compiled
profile execution `observed` on a common measure space `(Ω, source, measure)`:
outside a measurable bad event `B` of measure at most `δ`, execution succeeds
(`.held actual`) and satisfies `ValueRel profile accuracy actual (ideal ω)`. -/
def ApproxCoupled (profile : Identity.ProfileKey) {Ω : Type} {source : Space Ω} {ty : Ty}
    (accuracy : ValueRelations.Accuracy ty) (delta : Rat)
    (measure : Measure source)
    (ideal : Ω → ty.denote Carrier.Base.base)
    (observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)) : Prop :=
  0 ≤ delta ∧
    ∃ bad : Set Ω,
      source.Measurable bad ∧
        ENNReal.le (measure bad) (ENNReal.ofReal (selection.ofRat delta)) ∧
        ∀ ω, ¬ bad ω →
          ∃ actual,
            observed ω = .held actual ∧
              ValueRelations.ValueRel profile accuracy actual (ideal ω)

namespace ApproxCoupled

variable {profile : Identity.ProfileKey} {Ω : Type} {source : Space Ω}

/-- The exceptional-mass parameter `δ` of an approximate coupling is nonnegative. -/
theorem delta_nonneg {ty : Ty} {accuracy : ValueRelations.Accuracy ty} {delta : Rat}
    {measure : Measure source} {ideal : Ω → ty.denote Carrier.Base.base}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    (coupled : ApproxCoupled profile accuracy delta measure ideal observed) : 0 ≤ delta :=
  coupled.1

/-- Widening the bad-event mass budget preserves `ApproxCoupled`. -/
@[trust_claim] theorem mono_delta {ty : Ty} {accuracy : ValueRelations.Accuracy ty}
    {delta larger : Rat} {measure : Measure source}
    {ideal : Ω → ty.denote Carrier.Base.base}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    (coupled : ApproxCoupled profile accuracy delta measure ideal observed)
    (increase : delta ≤ larger) :
    ApproxCoupled profile accuracy larger measure ideal observed := by
  obtain ⟨deltaNonneg, bad, badMeas, badMass, good⟩ := coupled
  refine ⟨Rat.le_trans deltaNonneg increase, bad, badMeas, ?_, good⟩
  exact ENNReal.le_trans badMass (ENNReal.ofReal_monotone ((ofRat_le_iff _ _).mpr increase))

/-- Weakening the value-level accuracy relation preserves `ApproxCoupled`. -/
@[trust_claim] theorem mono_accuracy {ty : Ty} {first second : ValueRelations.Accuracy ty}
    {delta : Rat} {measure : Measure source}
    {ideal : Ω → ty.denote Carrier.Base.base}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    (coupled : ApproxCoupled profile first delta measure ideal observed)
    (weaken : ∀ actual x,
      ValueRelations.ValueRel profile first actual x →
        ValueRelations.ValueRel profile second actual x) :
    ApproxCoupled profile second delta measure ideal observed := by
  obtain ⟨deltaNonneg, bad, badMeas, badMass, good⟩ := coupled
  refine ⟨deltaNonneg, bad, badMeas, badMass, fun ω notBad => ?_⟩
  obtain ⟨actual, held, rel⟩ := good ω notBad
  exact ⟨actual, held, weaken actual (ideal ω) rel⟩

/-- A deterministic pointwise value refinement induces a `δ = 0` coupling. -/
@[trust_claim] theorem of_pointwise {ty : Ty} {accuracy : ValueRelations.Accuracy ty}
    {measure : Measure source}
    {ideal : Ω → ty.denote Carrier.Base.base}
    {actual : Ω → ProfileSemantics.ProfileValue profile ty}
    (refines : ∀ ω, ValueRelations.ValueRel profile accuracy (actual ω) (ideal ω)) :
    ApproxCoupled profile accuracy 0 measure ideal (fun ω => .held (actual ω)) := by
  refine ⟨by decide, Set.empty, source.empty, ?_, fun ω _ => ⟨actual ω, rfl, refines ω⟩⟩
  rw [measure.empty_apply, ofRat_zero, ENNReal.ofReal_zero]
  exact ENNReal.le_refl _

/-- Every lost sample lies inside the coupling's bad set, so total refusal mass
is bounded by `δ`. -/
@[trust_claim] theorem loss_mass_le {ty : Ty} {accuracy : ValueRelations.Accuracy ty}
    {delta : Rat} {measure : Measure source}
    {ideal : Ω → ty.denote Carrier.Base.base}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    (coupled : ApproxCoupled profile accuracy delta measure ideal observed) :
    ENNReal.le (measure (Set.complement (Outcome.heldEvent observed)))
      (ENNReal.ofReal (selection.ofRat delta)) := by
  obtain ⟨_, bad, _, badMass, good⟩ := coupled
  have sub : Set.Subset (Set.complement (Outcome.heldEvent observed)) bad := by
    intro ω notHeld
    by_cases h : bad ω
    · exact h
    · obtain ⟨actual, eqHeld, _⟩ := good ω h
      exact False.elim (notHeld ⟨actual, eqHeld.symm⟩)
  exact ENNReal.le_trans (measure.mono sub) badMass

/-- Directly over `Partition.lostMeasure`, the summed refusal measures over all
status codes have total mass at most `δ`. -/
@[trust_claim] theorem partition_lost_mass_le {ty : Ty}
    {values : Space (ProfileSemantics.ProfileValue profile ty)}
    {accuracy : ValueRelations.Accuracy ty} {delta : Rat} {measure : Measure source}
    {ideal : Ω → ty.denote Carrier.Base.base}
    {reference : Ω → ProfileSemantics.ProfileValue profile ty}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    (xMeas : MeasurableMap source values reference)
    (rMeas : MeasurableMap source (Outcome.outcomeSpace values) observed)
    (coupled : ApproxCoupled profile accuracy delta measure ideal observed) :
    ENNReal.le (Measure.sum (Partition.lostMeasure measure reference observed xMeas) Set.univ)
      (ENNReal.ofReal (selection.ofRat delta)) := by
  rw [Partition.loss_mass measure reference observed xMeas rMeas]
  exact coupled.loss_mass_le

/-- Directly over `Partition.joint`, any measurable subset of `(ideal, observed)`
pairs on which the coupled relation fails has joint measure at most `δ`. -/
@[trust_claim] theorem joint_bad_region_le {ty : Ty} {X : Type} {values : Space X}
    {accuracy : ValueRelations.Accuracy ty} {delta : Rat} {measure : Measure source}
    {ideal : Ω → ty.denote Carrier.Base.base}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    {projIdeal : Ω → X} {projObserved : Ω → Outcome X}
    (xMeas : MeasurableMap source values projIdeal)
    (rMeas : MeasurableMap source (Outcome.outcomeSpace values) projObserved)
    (coupled : ApproxCoupled profile accuracy delta measure ideal observed)
    {badPairs : Set (X × Outcome X)}
    (badPairsMeas : (Space.product values (Outcome.outcomeSpace values)).Measurable badPairs)
    (excludesGood : ∀ ω actual,
      observed ω = .held actual →
      ValueRelations.ValueRel profile accuracy actual (ideal ω) →
      ¬ badPairs (projIdeal ω, projObserved ω)) :
    ENNReal.le (Partition.joint measure projIdeal projObserved xMeas rMeas badPairs)
      (ENNReal.ofReal (selection.ofRat delta)) := by
  obtain ⟨_, bad, _, badMass, good⟩ := coupled
  rw [Partition.joint,
    Measure.map_apply measure (fun sample => (projIdeal sample, projObserved sample))
      (Space.pair_measurable xMeas rMeas) badPairsMeas]
  have sub : Set.Subset (Set.preimage (fun ω => (projIdeal ω, projObserved ω)) badPairs) bad := by
    intro ω mem
    by_cases h : bad ω
    · exact h
    · obtain ⟨actual, eqHeld, rel⟩ := good ω h
      exact False.elim (excludesGood ω actual eqHeld rel mem)
  exact ENNReal.le_trans (measure.mono sub) badMass

/-! ### Composition Laws (`pair`, `map`, `seq`) -/

/-- Combine two outcomes by pairing held values and propagating the first refusal. -/
def pairOutcome {α β : Type} : Outcome α → Outcome β → Outcome (α × β)
  | .held a, .held b => .held (a, b)
  | .lost s, _ => .lost s
  | .held _, .lost s => .lost s

/-- Map a function over a held outcome, preserving refusals. -/
def mapOutcome {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .held a => .held (f a)
  | .lost s => .lost s

/-- Sequence an outcome through a continuation that may itself refuse. -/
def bindOutcome {α β : Type} (first : Outcome α) (next : α → Outcome β) : Outcome β :=
  match first with
  | .held a => next a
  | .lost s => .lost s

/-- Pairing two exact approximate couplings adds their exceptional probabilities
(`δ_total = δ_1 + δ_2`) via union bound. -/
@[trust_claim] theorem pair_exact {left right : Ty} {d1 d2 : Rat} {measure : Measure source}
    {ideal1 : Ω → left.denote Carrier.Base.base}
    {ideal2 : Ω → right.denote Carrier.Base.base}
    {obs1 : Ω → Outcome (ProfileSemantics.ProfileValue profile left)}
    {obs2 : Ω → Outcome (ProfileSemantics.ProfileValue profile right)}
    (c1 : ApproxCoupled profile .exact d1 measure ideal1 obs1)
    (c2 : ApproxCoupled profile .exact d2 measure ideal2 obs2) :
    ApproxCoupled profile (ty := .product left right) .exact (d1 + d2) measure
      (fun ω => (ideal1 ω, ideal2 ω))
      (fun ω => pairOutcome (obs1 ω) (obs2 ω)) := by
  obtain ⟨hd1, bad1, m1, mass1, good1⟩ := c1
  obtain ⟨hd2, bad2, m2, mass2, good2⟩ := c2
  refine ⟨Rat.add_nonneg hd1 hd2, Set.union bad1 bad2, source.union m1 m2, ?_, fun ω notBad => ?_⟩
  · rw [ennreal_ofReal_rat_add hd1 hd2]
    exact ENNReal.le_trans (measure.union_le bad1 bad2) (ENNReal.add_le_add mass1 mass2)
  · obtain ⟨a1, eq1, rel1⟩ := good1 ω (fun h => notBad (Or.inl h))
    obtain ⟨a2, eq2, rel2⟩ := good2 ω (fun h => notBad (Or.inr h))
    exact ⟨(a1, a2), by simp only [pairOutcome, eq1, eq2], ValueRelations.ExactValueRel.product rel1 rel2⟩

/-- Pairing two bounded approximate couplings produces a `.product` budget with
combined exceptional probability `δ_1 + δ_2`. -/
@[trust_claim] theorem pair_bounded {left right : Ty}
    {b1 : ValueRelations.ErrorBudget left} {b2 : ValueRelations.ErrorBudget right}
    {d1 d2 : Rat} {measure : Measure source}
    {ideal1 : Ω → left.denote Carrier.Base.base}
    {ideal2 : Ω → right.denote Carrier.Base.base}
    {obs1 : Ω → Outcome (ProfileSemantics.ProfileValue profile left)}
    {obs2 : Ω → Outcome (ProfileSemantics.ProfileValue profile right)}
    (c1 : ApproxCoupled profile (.bounded b1) d1 measure ideal1 obs1)
    (c2 : ApproxCoupled profile (.bounded b2) d2 measure ideal2 obs2) :
    ApproxCoupled profile (.bounded (.product b1 b2)) (d1 + d2) measure
      (fun ω => (ideal1 ω, ideal2 ω))
      (fun ω => pairOutcome (obs1 ω) (obs2 ω)) := by
  obtain ⟨hd1, bad1, m1, mass1, good1⟩ := c1
  obtain ⟨hd2, bad2, m2, mass2, good2⟩ := c2
  refine ⟨Rat.add_nonneg hd1 hd2, Set.union bad1 bad2, source.union m1 m2, ?_, fun ω notBad => ?_⟩
  · rw [ennreal_ofReal_rat_add hd1 hd2]
    exact ENNReal.le_trans (measure.union_le bad1 bad2) (ENNReal.add_le_add mass1 mass2)
  · obtain ⟨a1, eq1, rel1⟩ := good1 ω (fun h => notBad (Or.inl h))
    obtain ⟨a2, eq2, rel2⟩ := good2 ω (fun h => notBad (Or.inr h))
    exact ⟨(a1, a2), by simp only [pairOutcome, eq1, eq2], ValueRelations.BoundedValueRel.product rel1 rel2⟩

/-- Deterministic post-processing preserving value refinement keeps `δ` unchanged. -/
@[trust_claim] theorem map {ty1 ty2 : Ty}
    {acc1 : ValueRelations.Accuracy ty1} {acc2 : ValueRelations.Accuracy ty2}
    {delta : Rat} {measure : Measure source}
    {ideal1 : Ω → ty1.denote Carrier.Base.base}
    {obs1 : Ω → Outcome (ProfileSemantics.ProfileValue profile ty1)}
    (fHat : ProfileSemantics.ProfileValue profile ty1 → ProfileSemantics.ProfileValue profile ty2)
    (fIdeal : ty1.denote Carrier.Base.base → ty2.denote Carrier.Base.base)
    (coupled : ApproxCoupled profile acc1 delta measure ideal1 obs1)
    (localLaw : ∀ a x,
      ValueRelations.ValueRel profile acc1 a x →
        ValueRelations.ValueRel profile acc2 (fHat a) (fIdeal x)) :
    ApproxCoupled profile acc2 delta measure
      (fun ω => fIdeal (ideal1 ω))
      (fun ω => mapOutcome fHat (obs1 ω)) := by
  obtain ⟨hd, bad, m, mass, good⟩ := coupled
  refine ⟨hd, bad, m, mass, fun ω notBad => ?_⟩
  obtain ⟨a1, eq1, rel1⟩ := good ω notBad
  exact ⟨fHat a1, by simp only [mapOutcome, eq1], localLaw a1 (ideal1 ω) rel1⟩

/-- Monadic / sequential composition of two stages whose bad sets have mass
`≤ d1` and `≤ d2`, yielding combined bad-event mass `≤ d1 + d2`. -/
@[trust_claim] theorem seq {ty1 ty2 : Ty}
    {acc1 : ValueRelations.Accuracy ty1} {acc2 : ValueRelations.Accuracy ty2}
    {d1 d2 : Rat} {measure : Measure source}
    {ideal1 : Ω → ty1.denote Carrier.Base.base}
    {obs1 : Ω → Outcome (ProfileSemantics.ProfileValue profile ty1)}
    {ideal2 : Ω → ty1.denote Carrier.Base.base → ty2.denote Carrier.Base.base}
    {obs2 : Ω → ProfileSemantics.ProfileValue profile ty1 →
      Outcome (ProfileSemantics.ProfileValue profile ty2)}
    (first : ApproxCoupled profile acc1 d1 measure ideal1 obs1)
    (d2Nonneg : 0 ≤ d2)
    (bad2 : Set Ω) (bad2Meas : source.Measurable bad2)
    (bad2Mass : ENNReal.le (measure bad2) (ENNReal.ofReal (selection.ofRat d2)))
    (second : ∀ ω a1, ¬ bad2 ω →
      ValueRelations.ValueRel profile acc1 a1 (ideal1 ω) →
      ∃ a2, obs2 ω a1 = .held a2 ∧
        ValueRelations.ValueRel profile acc2 a2 (ideal2 ω (ideal1 ω))) :
    ApproxCoupled profile acc2 (d1 + d2) measure
      (fun ω => ideal2 ω (ideal1 ω))
      (fun ω => bindOutcome (obs1 ω) (obs2 ω)) := by
  obtain ⟨hd1, bad1, m1, mass1, good1⟩ := first
  refine ⟨Rat.add_nonneg hd1 d2Nonneg, Set.union bad1 bad2, source.union m1 bad2Meas, ?_,
    fun ω notBad => ?_⟩
  · rw [ennreal_ofReal_rat_add hd1 d2Nonneg]
    exact ENNReal.le_trans (measure.union_le bad1 bad2) (ENNReal.add_le_add mass1 bad2Mass)
  · obtain ⟨a1, eq1, rel1⟩ := good1 ω (fun h => notBad (Or.inl h))
    obtain ⟨a2, eq2, rel2⟩ := second ω a1 (fun h => notBad (Or.inr h)) rel1
    exact ⟨a2, by simp only [bindOutcome, eq1, eq2], rel2⟩

end ApproxCoupled

/-! ### Quantized Dyadic Grid Draws and Polar Box-Muller Corner (`δ = 2^-106`) -/

/-- A `bits`-bit dyadic grid draw `uHat = k / 2^bits` coupled to a continuous
real `u ∈ [0, 1)` by lying in the half-open cell `[k / 2^bits, (k + 1) / 2^bits)`. -/
def DyadicGridCoupled (bits : Nat) (uHat : Rat) (u : DomainReal) : Prop :=
  ∃ k : Nat,
    k < 2 ^ bits ∧
      uHat = (k : Rat) / (2 : Rat) ^ bits ∧
      le (selection.ofRat uHat) u ∧
      lt u (selection.ofRat (((k + 1 : Nat) : Rat) / (2 : Rat) ^ bits))

private theorem dyadic_cell_exists_aux (bits : Nat) :
    ∀ (n : Nat) {u : DomainReal},
      le zero u →
      lt u (selection.ofRat ((n : Rat) / (2 : Rat) ^ bits)) →
      ∃ k : Nat, k < n ∧
        le (selection.ofRat ((k : Rat) / (2 : Rat) ^ bits)) u ∧
        lt u (selection.ofRat (((k + 1 : Nat) : Rat) / (2 : Rat) ^ bits))
  | 0, u, nonneg, ltZero => by
      have zeroEq : ((0 : Nat) : Rat) / (2 : Rat) ^ bits = 0 := by
        rw [show ((0 : Nat) : Rat) = 0 by decide, Rat.div_def, Rat.zero_mul]
      rw [zeroEq, ofRat_zero] at ltZero
      exact False.elim (not_lt_iff_le.mpr nonneg ltZero)
  | n + 1, u, nonneg, ltSucc => by
      by_cases below : lt u (selection.ofRat ((n : Rat) / (2 : Rat) ^ bits))
      · obtain ⟨k, hk, lo, hi⟩ := dyadic_cell_exists_aux bits n nonneg below
        exact ⟨k, Nat.lt_succ_of_lt hk, lo, hi⟩
      · exact ⟨n, Nat.lt_succ_self n, not_lt_iff_le.mp below, ltSucc⟩

/-- Every real `u ∈ [0, 1)` falls inside a unique `bits`-bit dyadic grid cell. -/
@[trust_claim] theorem dyadic_grid_exists (bits : Nat) {u : DomainReal}
    (nonneg : le zero u) (ltOne : lt u one) :
    ∃ uHat : Rat, DyadicGridCoupled bits uHat u := by
  have powPos := pow2_pos_rat bits
  have powNe : (2 : Rat) ^ bits ≠ 0 := fun h => Rat.lt_irrefl (h ▸ powPos)
  have oneEq : (((2 ^ bits : Nat) : Rat) / (2 : Rat) ^ bits) = 1 := by
    rw [natCast_pow2 bits, Rat.div_def, Rat.mul_inv_cancel _ powNe]
  have ltTop : lt u (selection.ofRat (((2 ^ bits : Nat) : Rat) / (2 : Rat) ^ bits)) := by
    rwa [oneEq, ofRat_one]
  obtain ⟨k, hk, lo, hi⟩ := dyadic_cell_exists_aux bits (2 ^ bits) nonneg ltTop
  exact ⟨(k : Rat) / (2 : Rat) ^ bits, k, hk, rfl, lo, hi⟩

/-- Any `bits`-bit dyadic grid coupling satisfies `RealClose (2^-bits)`. -/
@[trust_claim] theorem dyadic_grid_realClose {bits : Nat} {uHat : Rat} {u : DomainReal}
    (grid : DyadicGridCoupled bits uHat u) :
    ValueRelations.RealClose (power (-(bits : Int))) (selection.ofRat uHat) u := by
  obtain ⟨k, _, rfl, lo, hi⟩ := grid
  have pNonneg : 0 ≤ power (-(bits : Int)) := power_nonneg _
  refine ⟨pNonneg, ?_⟩
  apply Probability.Analysis.Real.abs_le.mpr
  have diffNonpos : le (sub (selection.ofRat ((k : Rat) / (2 : Rat) ^ bits)) u) zero := by
    have shifted := add_le_add lo (le_refl (neg u))
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at shifted
  have upperPos : le zero (selection.ofRat (power (-(bits : Int)))) := ofRat_nonneg pNonneg
  have stepEq : (((k + 1 : Nat) : Rat) / (2 : Rat) ^ bits) =
      (k : Rat) / (2 : Rat) ^ bits + power (-(bits : Int)) := by
    rw [power_neg_eq_inv_pow2, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide,
      Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.one_mul]
  constructor
  · have hiLe : le u (add (selection.ofRat ((k : Rat) / (2 : Rat) ^ bits))
        (selection.ofRat (power (-(bits : Int))))) := by
      rw [← ofRat_add, ← stepEq]
      exact le_of_lt hi
    have shifted := add_le_add hiLe (le_refl (neg u))
    rw [← sub_eq_add_neg, sub_self, add_comm (selection.ofRat ((k : Rat) / (2 : Rat) ^ bits)),
      add_assoc, ← sub_eq_add_neg] at shifted
    have negShift := add_le_add shifted (le_refl (neg (selection.ofRat (power (-(bits : Int))))))
    rw [zero_add] at negShift
    have rhsEq : add (add (selection.ofRat (power (-(bits : Int))))
        (sub (selection.ofRat ((k : Rat) / (2 : Rat) ^ bits)) u))
        (neg (selection.ofRat (power (-(bits : Int))))) =
        sub (selection.ofRat ((k : Rat) / (2 : Rat) ^ bits)) u := by
      rw [add_comm (selection.ofRat (power (-(bits : Int)))), add_assoc, add_neg, add_zero]
    rwa [rhsEq] at negShift
  · exact le_trans diffNonpos upperPos

/-- Coupling `uniform01` with a `bits`-bit quantized dyadic draw on `[0, 1)`
absorbs the endpoint `{1}` (mass 0) and achieves `(2^-bits, 0)`-coupling. -/
@[trust_claim] theorem dyadic_grid_approxCoupled (profile : Identity.ProfileKey)
    (bits : Nat) (uHat : UnitInterval → Rat)
    (words : UnitInterval → ProfileSemantics.RealWords)
    (encoded : ∀ u : UnitInterval, lt u.val one →
      (words u).meaning = .finite (uHat u) ∧ DyadicGridCoupled bits (uHat u) u.val) :
    ApproxCoupled profile (.bounded (.real .unitInterval (power (-(bits : Int))))) 0
      uniform01 (fun u => u) (fun u => .held (words u)) := by
  let topPoint : UnitInterval := ⟨one, ⟨le_of_lt dedekind_zero_lt_one, le_refl one⟩⟩
  refine ⟨by decide, Set.singleton topPoint, ?_, ?_, fun u notTop => ?_⟩
  · have eqIci : Set.singleton topPoint =
        Set.preimage unitInclusion (Ici one) := by
      apply Set.ext
      intro u
      constructor
      · intro eq
        rw [eq]
        exact le_refl one
      · intro geOne
        exact Subtype.ext (le_antisymm u.property.2 geOne)
    rw [eqIci]
    exact unitInclusion_measurable (measurable_ici one)
  · rw [uniform01_singleton, ofRat_zero, ENNReal.ofReal_zero]
    exact ENNReal.le_refl _
  · have ltOne : lt u.val one :=
      ⟨u.property.2, fun geOne => notTop (Subtype.ext (le_antisymm u.property.2 geOne))⟩
    obtain ⟨read, grid⟩ := encoded u ltOne
    have close := dyadic_grid_realClose grid
    obtain ⟨k, hk, eqK, _, _⟩ := grid
    have powPos := pow2_pos_rat bits
    have nonnegHat : (0 : Rat) ≤ uHat u := by
      rw [eqK, Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr powPos))
    have leOneHat : uHat u ≤ 1 := by
      rw [eqK]
      apply (Probability.Analysis.Enclosure.div_le_iff_le_mul powPos).mpr
      rw [Rat.one_mul, ← natCast_pow2 bits]
      exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)
    refine ⟨words u, rfl, ValueRelations.BoundedValueRel.real read ?_ close⟩
    simp only [Domain.HoldsRat, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨nonnegHat, leOneHat⟩

/-- The single 53-bit dyadic cell `[1/2, 1/2 + 2^-53)` that quantizes to `1/2`. -/
def polarHalfBand : Set UnitInterval :=
  unitBand (selection.ofRat (1 / 2)) (selection.ofRat (1 / 2 + power (-53)))

/-- The 2D corner cell `[1/2, 1/2 + 2^-53)^2` where both 53-bit dyadic draws
quantize to `1/2` (producing Polar Box-Muller radius `0`). -/
def polarCornerCell : Set (UnitInterval × UnitInterval) :=
  Set.product polarHalfBand polarHalfBand

theorem polarHalfBand_measurable : unitBorel.Measurable polarHalfBand :=
  unitBand_measurable _ _

theorem polarCornerCell_measurable :
    (Space.product unitBorel unitBorel).Measurable polarCornerCell :=
  Space.product_set_measurable unitBorel unitBorel polarHalfBand_measurable polarHalfBand_measurable

/-- Exact 2D uniform probability mass of the Polar Box-Muller corner cell: `2^-106`. -/
@[trust_claim] theorem polarCornerCell_mass :
    Measure.prod uniform01 uniform01 (sFiniteOfIsProbability uniform01_isProbability)
      polarCornerCell = ENNReal.ofReal (selection.ofRat (power (-106))) := by
  have p53Nonneg : (0 : Rat) ≤ power (-53) := power_nonneg _
  have p53LeHalf : power (-53) ≤ 1 / 2 := by
    rw [show (1 / 2 : Rat) = power (-1) by decide +kernel]
    exact power_mono (by decide)
  have bandMass : uniform01 polarHalfBand = ENNReal.ofReal (selection.ofRat (power (-53))) := by
    have h := uniform01_unitBand (1 / 2) (1 / 2 + power (-53))
      (by decide +kernel) (by grind) (by grind)
    have subEq : (1 / 2 + power (-53) : Rat) - 1 / 2 = power (-53) := by grind
    rwa [subEq] at h
  rw [polarCornerCell,
    Measure.prod_apply_product uniform01 uniform01 (sFiniteOfIsProbability uniform01_isProbability)
      polarHalfBand_measurable polarHalfBand_measurable,
    bandMass, ← ennreal_ofReal_rat_mul p53Nonneg p53Nonneg]
  have mulEq : power (-53) * power (-53) = power (-106) := by
    rw [← power_add]; congr 1
  rw [mulEq]

/-- Outside `polarCornerCell`, 53-bit dyadic grid quantization never produces
the Polar Box-Muller zero-radius pair `(1/2, 1/2)`. -/
@[trust_claim] theorem polarCorner_avoidance {u1 u2 : UnitInterval} {u1Hat u2Hat : Rat}
    (g1 : DyadicGridCoupled 53 u1Hat u1.val)
    (g2 : DyadicGridCoupled 53 u2Hat u2.val)
    (outside : ¬ polarCornerCell (u1, u2)) :
    ¬ (u1Hat = 1 / 2 ∧ u2Hat = 1 / 2) := by
  rintro ⟨eq1, eq2⟩
  apply outside
  have memBand : ∀ {u : UnitInterval} {uHat : Rat},
      DyadicGridCoupled 53 uHat u.val → uHat = 1 / 2 → polarHalfBand u := by
    intro u uHat g eqHalf
    obtain ⟨k, _, rfl, lo, hi⟩ := g
    have pEq : power (-53) = (1 : Rat) / (2 : Rat) ^ 53 := power_neg_eq_inv_pow2 53
    have stepEq : (((k + 1 : Nat) : Rat) / (2 : Rat) ^ 53) = 1 / 2 + power (-53) := by
      have step : (((k + 1 : Nat) : Rat) / (2 : Rat) ^ 53) =
          (k : Rat) / (2 : Rat) ^ 53 + power (-53) := by
        rw [pEq, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide,
          Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.one_mul]
      rw [step, eqHalf]
    rw [eqHalf] at lo
    rw [stepEq] at hi
    exact ⟨lo, hi⟩
  exact ⟨memBand g1 eq1, memBand g2 eq2⟩

/-- Absorbing the Polar Box-Muller `(1/2, 1/2)` corner refusal into `δ = 2^-106`
over `uniform01 × uniform01`, coupling any post-corner kernel whose outputs
are held and `ValueRel`-related whenever `(u1Hat, u2Hat) ≠ (1/2, 1/2)`. -/
@[trust_claim] theorem polar_boxMuller_corner_approxCoupled (profile : Identity.ProfileKey)
    {ty : Ty} {accuracy : ValueRelations.Accuracy ty}
    (u1Hat u2Hat : UnitInterval → Rat)
    (ideal : UnitInterval × UnitInterval → ty.denote Carrier.Base.base)
    (observed : UnitInterval × UnitInterval → Outcome (ProfileSemantics.ProfileValue profile ty))
    (g1 : ∀ u : UnitInterval, lt u.val one → DyadicGridCoupled 53 (u1Hat u) u.val)
    (g2 : ∀ u : UnitInterval, lt u.val one → DyadicGridCoupled 53 (u2Hat u) u.val)
    (outsideGood : ∀ p : UnitInterval × UnitInterval,
      lt p.1.val one → lt p.2.val one →
      ¬ (u1Hat p.1 = 1 / 2 ∧ u2Hat p.2 = 1 / 2) →
      ∃ actual, observed p = .held actual ∧ ValueRelations.ValueRel profile accuracy actual (ideal p)) :
    ApproxCoupled profile accuracy (power (-106))
      (Measure.prod uniform01 uniform01 (sFiniteOfIsProbability uniform01_isProbability))
      ideal observed := by
  let topPoint : UnitInterval := ⟨one, ⟨le_of_lt dedekind_zero_lt_one, le_refl one⟩⟩
  let topMeas : unitBorel.Measurable (Set.singleton topPoint) := by
    have eqIci : Set.singleton topPoint = Set.preimage unitInclusion (Ici one) := by
      apply Set.ext
      intro u
      constructor
      · intro eq; rw [eq]; exact le_refl one
      · intro geOne; exact Subtype.ext (le_antisymm u.property.2 geOne)
    rw [eqIci]
    exact unitInclusion_measurable (measurable_ici one)
  let topEdge : Set (UnitInterval × UnitInterval) :=
    Set.union (Set.product (Set.singleton topPoint) Set.univ)
      (Set.product Set.univ (Set.singleton topPoint))
  let prodMeasure := Measure.prod uniform01 uniform01 (sFiniteOfIsProbability uniform01_isProbability)
  have topEdgeMeas : (Space.product unitBorel unitBorel).Measurable topEdge :=
    (Space.product unitBorel unitBorel).union
      (Space.product_set_measurable unitBorel unitBorel topMeas unitBorel.univ)
      (Space.product_set_measurable unitBorel unitBorel unitBorel.univ topMeas)
  have topEdgeZero : prodMeasure topEdge = ENNReal.zero := by
    apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
    have h1 : prodMeasure (Set.product (Set.singleton topPoint) Set.univ) = ENNReal.zero := by
      rw [Measure.prod_apply_product uniform01 uniform01 _ topMeas unitBorel.univ,
        uniform01_singleton, ENNReal.zero_mul]
    have h2 : prodMeasure (Set.product Set.univ (Set.singleton topPoint)) = ENNReal.zero := by
      rw [Measure.prod_apply_product uniform01 uniform01 _ unitBorel.univ topMeas,
        uniform01_singleton, ENNReal.mul_zero]
    have u := prodMeasure.union_le (Set.product (Set.singleton topPoint) Set.univ)
      (Set.product Set.univ (Set.singleton topPoint))
    rw [h1, h2, ENNReal.add_zero] at u
    exact u
  refine ⟨power_nonneg _, Set.union polarCornerCell topEdge,
    (Space.product unitBorel unitBorel).union polarCornerCell_measurable topEdgeMeas, ?_, ?_⟩
  · have u := prodMeasure.union_le polarCornerCell topEdge
    rw [polarCornerCell_mass, topEdgeZero, ENNReal.add_zero] at u
    exact u
  · intro p notBad
    have notCorner : ¬ polarCornerCell p := fun h => notBad (Or.inl h)
    have notTop1 : p.1 ≠ topPoint := fun h => notBad (Or.inr (Or.inl ⟨h, trivial⟩))
    have notTop2 : p.2 ≠ topPoint := fun h => notBad (Or.inr (Or.inr ⟨trivial, h⟩))
    have lt1 : lt p.1.val one :=
      ⟨p.1.property.2, fun geOne => notTop1 (Subtype.ext (le_antisymm p.1.property.2 geOne))⟩
    have lt2 : lt p.2.val one :=
      ⟨p.2.property.2, fun geOne => notTop2 (Subtype.ext (le_antisymm p.2.property.2 geOne))⟩
    exact outsideGood p lt1 lt2 (polarCorner_avoidance (g1 p.1 lt1) (g2 p.2 lt2) notCorner)

/-! ### Branch and Guard Crossings (`DrawThresholds` and `AntiConcentrated`) -/

/-- Closed guard band `{ω | |x ω - threshold| ≤ radius}` around a comparison threshold. -/
def guardBand {Ω : Type} (x : Ω → DomainReal) (threshold : DomainReal) (radius : Rat) : Set Ω :=
  fun ω => le (Probability.Analysis.Real.abs (sub (x ω) threshold)) (selection.ofRat radius)

/-- The guard band around a real threshold is measurable whenever `x` is Borel measurable. -/
theorem guardBand_measurable {Ω : Type} {source : Space Ω} {x : Ω → DomainReal}
    (xMeas : MeasurableMap source borel x) (threshold : DomainReal) (radius : Rat) :
    source.Measurable (guardBand x threshold radius) := by
  have eqInter : guardBand x threshold radius =
      Set.inter (Set.preimage x (Ici (sub threshold (selection.ofRat radius))))
        (Set.preimage x (Iic (add threshold (selection.ofRat radius)))) := by
    apply Set.ext
    intro ω
    change le (Probability.Analysis.Real.abs (sub (x ω) threshold)) (selection.ofRat radius) ↔
      le (sub threshold (selection.ofRat radius)) (x ω) ∧
        le (x ω) (add threshold (selection.ofRat radius))
    rw [Probability.Analysis.Real.abs_le]
    constructor
    · rintro ⟨lo, hi⟩
      have s1 := (add_le_add_right_iff (shift := threshold)).mpr lo
      rw [sub_add_cancel, add_comm (neg (selection.ofRat radius)) threshold, ← sub_eq_add_neg] at s1
      have s2 := (add_le_add_right_iff (shift := threshold)).mpr hi
      rw [sub_add_cancel, add_comm (selection.ofRat radius) threshold] at s2
      exact ⟨s1, s2⟩
    · rintro ⟨lo, hi⟩
      have s1 := (add_le_add_right_iff (shift := neg threshold)).mpr lo
      have lhs1 : add (sub threshold (selection.ofRat radius)) (neg threshold) =
          neg (selection.ofRat radius) := by
        rw [sub_eq_add_neg, add_comm threshold, add_assoc, add_neg, add_zero]
      rw [lhs1, ← sub_eq_add_neg] at s1
      have s2 := (add_le_add_right_iff (shift := neg threshold)).mpr hi
      have rhs2 : add (add threshold (selection.ofRat radius)) (neg threshold) =
          selection.ofRat radius := by
        rw [add_comm threshold, add_assoc, add_neg, add_zero]
      rw [rhs2, ← sub_eq_add_neg] at s2
      exact ⟨s1, s2⟩
  rw [eqInter]
  exact source.inter (xMeas (measurable_ici _)) (xMeas (measurable_iic _))

/-- Anti-concentration of a real random variable `x` at `threshold` with density
constant `densityBound`: `P(|x - threshold| ≤ Δ) ≤ densityBound * Δ` for all `Δ ≥ 0`. -/
def AntiConcentrated {Ω : Type} {source : Space Ω} (measure : Measure source)
    (x : Ω → DomainReal) (threshold : DomainReal) (densityBound : Rat) : Prop :=
  0 ≤ densityBound ∧
    ∀ radius : Rat, 0 ≤ radius →
      ENNReal.le (measure (guardBand x threshold radius))
        (ENNReal.ofReal (selection.ofRat (densityBound * radius)))

/-- `uniform01` is anti-concentrated with density bound `2` at every rational threshold. -/
@[trust_claim] theorem uniform01_antiConcentrated (threshold : Rat) :
    AntiConcentrated uniform01 (fun u => u.val) (selection.ofRat threshold) 2 := by
  refine ⟨by decide, fun radius rNonneg => ?_⟩
  let lo : Rat := max 0 (threshold - radius)
  let hi : Rat := min 1 (threshold + radius)
  have loNonneg : 0 ≤ lo := by dsimp only [lo]; grind
  have hiLeOne : hi ≤ 1 := by dsimp only [hi]; grind
  have loGeSub : threshold - radius ≤ lo := by dsimp only [lo]; grind
  have hiLeAdd : hi ≤ threshold + radius := by dsimp only [hi]; grind
  have clampBounds : ∀ u : UnitInterval,
      guardBand (fun v : UnitInterval => v.val) (selection.ofRat threshold) radius u →
      le (selection.ofRat lo) u.val ∧ le u.val (selection.ofRat hi) := by
    intro u mem
    have bounds := Probability.Analysis.Real.abs_le.mp mem
    have s1 := (add_le_add_right_iff (shift := selection.ofRat threshold)).mpr bounds.1
    rw [sub_add_cancel, add_comm (neg (selection.ofRat radius)), ← sub_eq_add_neg,
      ← ofRat_sub] at s1
    have s2 := (add_le_add_right_iff (shift := selection.ofRat threshold)).mpr bounds.2
    rw [sub_add_cancel, add_comm (selection.ofRat radius), ← ofRat_add] at s2
    constructor
    · by_cases h : (0 : Rat) ≤ threshold - radius
      · have eqLo : lo = threshold - radius := by dsimp only [lo]; grind
        rw [eqLo]; exact s1
      · have eqLo : lo = 0 := by dsimp only [lo]; grind
        rw [eqLo, ofRat_zero]; exact u.property.1
    · by_cases h : (1 : Rat) ≤ threshold + radius
      · have eqHi : hi = 1 := by dsimp only [hi]; grind
        rw [eqHi, ofRat_one]; exact u.property.2
      · have eqHi : hi = threshold + radius := by dsimp only [hi]; grind
        rw [eqHi]; exact s2
  by_cases emptyCase : hi < lo
  · have isEmpty : guardBand (fun u : UnitInterval => u.val)
        (selection.ofRat threshold) radius = Set.empty := by
      apply Set.ext
      intro u
      refine ⟨fun mem => ?_, False.elim⟩
      obtain ⟨uGeLo, uLeHi⟩ := clampBounds u mem
      have loLeHiReal : le (selection.ofRat lo) (selection.ofRat hi) := le_trans uGeLo uLeHi
      have loLeHi : lo ≤ hi := (ofRat_le_iff _ _).mp loLeHiReal
      exact Rat.not_le.mpr emptyCase loLeHi
    rw [isEmpty, uniform01.empty_apply]
    exact ENNReal.zero_le _
  · have loLeHi : lo ≤ hi := by grind
    let topPt : UnitInterval := ⟨selection.ofRat hi,
      ⟨ofRat_nonneg (Rat.le_trans loNonneg loLeHi),
       by rw [← ofRat_one]; exact (ofRat_le_iff _ _).mpr hiLeOne⟩⟩
    have subUnion : Set.Subset (guardBand (fun u : UnitInterval => u.val)
        (selection.ofRat threshold) radius)
        (Set.union (unitBand (selection.ofRat lo) (selection.ofRat hi)) (Set.singleton topPt)) := by
      intro u mem
      obtain ⟨uGeLo, uLeHi⟩ := clampBounds u mem
      by_cases eqTop : u.val = selection.ofRat hi
      · exact Or.inr (Subtype.ext eqTop)
      · exact Or.inl ⟨uGeLo, ⟨uLeHi, fun geHi => eqTop (le_antisymm uLeHi geHi)⟩⟩
    have widthLe : hi - lo ≤ 2 * radius := by grind
    have uBound := ENNReal.le_trans (uniform01.mono subUnion) (uniform01.union_le _ _)
    rw [uniform01_unitBand lo hi loNonneg loLeHi hiLeOne, uniform01_singleton, ENNReal.add_zero] at uBound
    exact ENNReal.le_trans uBound (ENNReal.ofReal_monotone ((ofRat_le_iff _ _).mpr widthLe))

/-- Margin-separated guard crossing (recovering `DrawThresholds.ProfileLessLaw`
with zero additional bad mass `δ_branch = δ_x`). -/
@[trust_claim] theorem guard_lt_margin_zero_delta {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {domain : Domain} {epsX deltaX : Rat}
    {measure : Measure source}
    {ideal : Ω → (Ty.real domain).denote Carrier.Base.base}
    {observed : Ω → Outcome ProfileSemantics.RealWords}
    {threshold : Rat} {thresholdWord : ProfileSemantics.RealWords}
    {choice : Ω → Outcome Bool}
    (thresholdRead : thresholdWord.meaning = .finite threshold)
    (coupled : ApproxCoupled profile (.bounded (.real domain epsX)) deltaX measure ideal observed)
    (cmpLaw : ∀ ω xWord, observed ω = .held xWord →
      ∃ b, choice ω = .held b ∧ DrawThresholds.ProfileLessLaw xWord thresholdWord b)
    (separated : ∀ ω, lt (selection.ofRat epsX)
      (Probability.Analysis.Real.abs (sub (ideal ω).val (selection.ofRat threshold)))) :
    ApproxCoupled profile (ty := .bool) .exact deltaX measure
      (fun ω => realLtBool (ideal ω).val (selection.ofRat threshold))
      choice := by
  obtain ⟨hd, bad, badMeas, badMass, good⟩ := coupled
  refine ⟨hd, bad, badMeas, badMass, fun ω notBad => ?_⟩
  obtain ⟨xWord, eqHeld, rel⟩ := good ω notBad
  cases rel with
  | real represented _ close =>
      obtain ⟨b, eqChoice, law⟩ := cmpLaw ω xWord eqHeld
      have sep := separated ω
      have threshZero : ValueRelations.ScalarError 0 thresholdWord (selection.ofRat threshold) :=
        ⟨threshold, thresholdRead, ValueRelations.RealClose.refl _⟩
      have xErr : ValueRelations.ScalarError epsX xWord (ideal ω).val :=
        ⟨_, represented, close⟩
      have bEq : b = realLtBool (ideal ω).val (selection.ofRat threshold) := by
        by_cases hlt : lt (ideal ω).val (selection.ofRat threshold)
        · have margin : lt (add (ideal ω).val (selection.ofRat epsX))
              (sub (selection.ofRat threshold) (selection.ofRat 0)) := by
            have negSub : le (sub (ideal ω).val (selection.ofRat threshold)) zero := by
              have s := add_le_add (le_of_lt hlt) (le_refl (neg (selection.ofRat threshold)))
              rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
            rw [Probability.Analysis.Real.abs_of_nonpositive negSub] at sep
            have negEq : neg (sub (ideal ω).val (selection.ofRat threshold)) =
                sub (selection.ofRat threshold) (ideal ω).val := by
              rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
            rw [negEq] at sep
            rw [ofRat_zero, sub_zero]
            have shifted := dedekind_add_lt_add_right (c := (ideal ω).val) sep
            rwa [sub_add_cancel, add_comm (selection.ofRat epsX)] at shifted
          rw [law.margin_true xErr threshZero margin, realLtBool_eq_true hlt]
        · have geT : le (selection.ofRat threshold) (ideal ω).val := not_lt_iff_le.mp hlt
          have posSub : le zero (sub (ideal ω).val (selection.ofRat threshold)) := by
            have s := add_le_add geT (le_refl (neg (selection.ofRat threshold)))
            rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
          rw [Probability.Analysis.Real.abs_of_nonnegative posSub] at sep
          have margin : le (add (selection.ofRat threshold) (selection.ofRat 0))
              (sub (ideal ω).val (selection.ofRat epsX)) := by
            rw [ofRat_zero, add_zero]
            have shifted := add_le_add (le_of_lt sep) (le_refl (selection.ofRat threshold))
            rw [sub_add_cancel] at shifted
            have final := add_le_add shifted (le_refl (neg (selection.ofRat epsX)))
            rw [add_comm (selection.ofRat epsX), add_assoc, add_neg, add_zero,
              ← sub_eq_add_neg] at final
            exact final
          rw [law.margin_false xErr threshZero margin, realLtBool_eq_false hlt]
      refine ⟨b, eqChoice, ?_⟩
      rw [bEq]
      exact ValueRelations.ExactValueRel.bool _

/-- Anti-concentrated guard crossing: comparing a compiled real `xHat` (within
`ε_x` outside `B_x`) against a constant threshold `c` keeps compiled and ideal
branches identical outside `B_x ∪ {|x - c| ≤ ε_x}` of mass `≤ δ_x + M * ε_x`. -/
@[trust_claim] theorem guard_lt_anticoncentrated {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {domain : Domain} {epsX deltaX densityBound : Rat}
    {measure : Measure source}
    {ideal : Ω → (Ty.real domain).denote Carrier.Base.base}
    {observed : Ω → Outcome ProfileSemantics.RealWords}
    {threshold : Rat} {thresholdWord : ProfileSemantics.RealWords}
    {choice : Ω → Outcome Bool}
    (epsNonneg : 0 ≤ epsX)
    (xMeas : MeasurableMap source borel (fun ω => (ideal ω).val))
    (antiConc : AntiConcentrated measure (fun ω => (ideal ω).val) (selection.ofRat threshold) densityBound)
    (thresholdRead : thresholdWord.meaning = .finite threshold)
    (coupled : ApproxCoupled profile (.bounded (.real domain epsX)) deltaX measure ideal observed)
    (cmpLaw : ∀ ω xWord, observed ω = .held xWord →
      ∃ b, choice ω = .held b ∧ DrawThresholds.ProfileLessLaw xWord thresholdWord b) :
    ApproxCoupled profile (ty := .bool) .exact (deltaX + densityBound * epsX) measure
      (fun ω => realLtBool (ideal ω).val (selection.ofRat threshold))
      choice := by
  obtain ⟨hd, badX, badXMeas, badXMass, goodX⟩ := coupled
  let band := guardBand (fun ω => (ideal ω).val) (selection.ofRat threshold) epsX
  have bandMeas : source.Measurable band := guardBand_measurable xMeas (selection.ofRat threshold) epsX
  have bandMass : ENNReal.le (measure band) (ENNReal.ofReal (selection.ofRat (densityBound * epsX))) :=
    antiConc.2 epsX epsNonneg
  refine ⟨Rat.add_nonneg hd (Rat.mul_nonneg antiConc.1 epsNonneg),
    Set.union badX band, source.union badXMeas bandMeas, ?_, fun ω notBad => ?_⟩
  · rw [ennreal_ofReal_rat_add hd (Rat.mul_nonneg antiConc.1 epsNonneg)]
    exact ENNReal.le_trans (measure.union_le badX band) (ENNReal.add_le_add badXMass bandMass)
  · obtain ⟨xWord, eqHeld, rel⟩ := goodX ω (fun h => notBad (Or.inl h))
    have sep : lt (selection.ofRat epsX)
        (Probability.Analysis.Real.abs (sub (ideal ω).val (selection.ofRat threshold))) :=
      not_le_iff_lt.mp (fun h => notBad (Or.inr h))
    cases rel with
    | real represented _ close =>
        obtain ⟨b, eqChoice, law⟩ := cmpLaw ω xWord eqHeld
        have threshZero : ValueRelations.ScalarError 0 thresholdWord (selection.ofRat threshold) :=
          ⟨threshold, thresholdRead, ValueRelations.RealClose.refl _⟩
        have xErr : ValueRelations.ScalarError epsX xWord (ideal ω).val :=
          ⟨_, represented, close⟩
        have bEq : b = realLtBool (ideal ω).val (selection.ofRat threshold) := by
          by_cases hlt : lt (ideal ω).val (selection.ofRat threshold)
          · have margin : lt (add (ideal ω).val (selection.ofRat epsX))
                (sub (selection.ofRat threshold) (selection.ofRat 0)) := by
              have negSub : le (sub (ideal ω).val (selection.ofRat threshold)) zero := by
                have s := add_le_add (le_of_lt hlt) (le_refl (neg (selection.ofRat threshold)))
                rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
              rw [Probability.Analysis.Real.abs_of_nonpositive negSub] at sep
              have negEq : neg (sub (ideal ω).val (selection.ofRat threshold)) =
                  sub (selection.ofRat threshold) (ideal ω).val := by
                rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
              rw [negEq] at sep
              rw [ofRat_zero, sub_zero]
              have shifted := dedekind_add_lt_add_right (c := (ideal ω).val) sep
              rwa [sub_add_cancel, add_comm (selection.ofRat epsX)] at shifted
            rw [law.margin_true xErr threshZero margin, realLtBool_eq_true hlt]
          · have geT : le (selection.ofRat threshold) (ideal ω).val := not_lt_iff_le.mp hlt
            have posSub : le zero (sub (ideal ω).val (selection.ofRat threshold)) := by
              have s := add_le_add geT (le_refl (neg (selection.ofRat threshold)))
              rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
            rw [Probability.Analysis.Real.abs_of_nonnegative posSub] at sep
            have margin : le (add (selection.ofRat threshold) (selection.ofRat 0))
                (sub (ideal ω).val (selection.ofRat epsX)) := by
              rw [ofRat_zero, add_zero]
              have shifted := add_le_add (le_of_lt sep) (le_refl (selection.ofRat threshold))
              rw [sub_add_cancel] at shifted
              have final := add_le_add shifted (le_refl (neg (selection.ofRat epsX)))
              rw [add_comm (selection.ofRat epsX), add_assoc, add_neg, add_zero,
                ← sub_eq_add_neg] at final
              exact final
            rw [law.margin_false xErr threshZero margin, realLtBool_eq_false hlt]
        refine ⟨b, eqChoice, ?_⟩
        rw [bEq]
        exact ValueRelations.ExactValueRel.bool _

/-- Two-sided anti-concentrated comparison `xHat < yHat`: when `x - y` is
anti-concentrated at `0` with constant `M`, the compiled comparison agrees with
ideal `x < y` outside a bad event of mass `≤ δ_x + δ_y + M * (ε_x + ε_y)`. -/
@[trust_claim] theorem guard_lt_two_sided_anticoncentrated {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {domain : Domain} {epsX epsY deltaX deltaY densityBound : Rat}
    {measure : Measure source}
    {idealX idealY : Ω → (Ty.real domain).denote Carrier.Base.base}
    {obsX obsY : Ω → Outcome ProfileSemantics.RealWords}
    {choice : Ω → Outcome Bool}
    (epsXNonneg : 0 ≤ epsX) (epsYNonneg : 0 ≤ epsY)
    (diffMeas : MeasurableMap source borel (fun ω => sub (idealX ω).val (idealY ω).val))
    (antiConc : AntiConcentrated measure (fun ω => sub (idealX ω).val (idealY ω).val) zero densityBound)
    (coupledX : ApproxCoupled profile (.bounded (.real domain epsX)) deltaX measure idealX obsX)
    (coupledY : ApproxCoupled profile (.bounded (.real domain epsY)) deltaY measure idealY obsY)
    (cmpLaw : ∀ ω xWord yWord, obsX ω = .held xWord → obsY ω = .held yWord →
      ∃ b, choice ω = .held b ∧ DrawThresholds.ProfileLessLaw xWord yWord b) :
    ApproxCoupled profile (ty := .bool) .exact (deltaX + deltaY + densityBound * (epsX + epsY)) measure
      (fun ω => realLtBool (idealX ω).val (idealY ω).val)
      choice := by
  obtain ⟨hdX, badX, mX, massX, goodX⟩ := coupledX
  obtain ⟨hdY, badY, mY, massY, goodY⟩ := coupledY
  let epsSum := epsX + epsY
  have epsSumNonneg : 0 ≤ epsSum := Rat.add_nonneg epsXNonneg epsYNonneg
  let band := guardBand (fun ω => sub (idealX ω).val (idealY ω).val) zero epsSum
  have bandMeas : source.Measurable band := guardBand_measurable diffMeas zero epsSum
  have bandMass : ENNReal.le (measure band)
      (ENNReal.ofReal (selection.ofRat (densityBound * epsSum))) :=
    antiConc.2 epsSum epsSumNonneg
  refine ⟨Rat.add_nonneg (Rat.add_nonneg hdX hdY) (Rat.mul_nonneg antiConc.1 epsSumNonneg),
    Set.union (Set.union badX badY) band,
    source.union (source.union mX mY) bandMeas, ?_, fun ω notBad => ?_⟩
  · rw [ennreal_ofReal_rat_add (Rat.add_nonneg hdX hdY) (Rat.mul_nonneg antiConc.1 epsSumNonneg),
      ennreal_ofReal_rat_add hdX hdY]
    exact ENNReal.le_trans (measure.union_le _ _)
      (ENNReal.add_le_add (ENNReal.le_trans (measure.union_le _ _) (ENNReal.add_le_add massX massY))
        bandMass)
  · obtain ⟨xWord, eqX, relX⟩ := goodX ω (fun h => notBad (Or.inl (Or.inl h)))
    obtain ⟨yWord, eqY, relY⟩ := goodY ω (fun h => notBad (Or.inl (Or.inr h)))
    have sep : lt (selection.ofRat epsSum)
        (Probability.Analysis.Real.abs (sub (sub (idealX ω).val (idealY ω).val) zero)) :=
      not_le_iff_lt.mp (fun h => notBad (Or.inr h))
    rw [sub_zero] at sep
    cases relX with
    | real repX _ closeX =>
        cases relY with
        | real repY _ closeY =>
            obtain ⟨b, eqChoice, law⟩ := cmpLaw ω xWord yWord eqX eqY
            have xErr : ValueRelations.ScalarError epsX xWord (idealX ω).val := ⟨_, repX, closeX⟩
            have yErr : ValueRelations.ScalarError epsY yWord (idealY ω).val := ⟨_, repY, closeY⟩
            have bEq : b = realLtBool (idealX ω).val (idealY ω).val := by
              by_cases hlt : lt (idealX ω).val (idealY ω).val
              · have negSub : le (sub (idealX ω).val (idealY ω).val) zero := by
                  have s := add_le_add (le_of_lt hlt) (le_refl (neg (idealY ω).val))
                  rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
                rw [Probability.Analysis.Real.abs_of_nonpositive negSub] at sep
                have negEq : neg (sub (idealX ω).val (idealY ω).val) =
                    sub (idealY ω).val (idealX ω).val := by
                  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
                rw [negEq] at sep
                have margin : lt (add (idealX ω).val (selection.ofRat epsX))
                    (sub (idealY ω).val (selection.ofRat epsY)) := by
                  have s1 := dedekind_add_lt_add_right (c := (idealX ω).val) sep
                  rw [sub_add_cancel, show selection.ofRat epsSum =
                    add (selection.ofRat epsX) (selection.ofRat epsY) from ofRat_add epsX epsY] at s1
                  have s2 := dedekind_add_lt_add_right (c := neg (selection.ofRat epsY)) s1
                  have lhsEq : add (add (add (selection.ofRat epsX) (selection.ofRat epsY)) (idealX ω).val)
                      (neg (selection.ofRat epsY)) =
                      add (idealX ω).val (selection.ofRat epsX) := by
                    rw [add_comm (add (selection.ofRat epsX) (selection.ofRat epsY)) (idealX ω).val,
                      add_assoc, add_assoc, add_neg, add_zero]
                  rw [lhsEq, ← sub_eq_add_neg] at s2
                  exact s2
                rw [law.margin_true xErr yErr margin, realLtBool_eq_true hlt]
              · have geY : le (idealY ω).val (idealX ω).val := not_lt_iff_le.mp hlt
                have posSub : le zero (sub (idealX ω).val (idealY ω).val) := by
                  have s := add_le_add geY (le_refl (neg (idealY ω).val))
                  rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
                rw [Probability.Analysis.Real.abs_of_nonnegative posSub] at sep
                have margin : le (add (idealY ω).val (selection.ofRat epsY))
                    (sub (idealX ω).val (selection.ofRat epsX)) := by
                  have s1 := add_le_add (le_of_lt sep) (le_refl (idealY ω).val)
                  rw [sub_add_cancel, show selection.ofRat epsSum =
                    add (selection.ofRat epsX) (selection.ofRat epsY) from ofRat_add epsX epsY] at s1
                  have s2 := add_le_add s1 (le_refl (neg (selection.ofRat epsX)))
                  have lhsEq : add (add (add (selection.ofRat epsX) (selection.ofRat epsY)) (idealY ω).val)
                      (neg (selection.ofRat epsX)) =
                      add (idealY ω).val (selection.ofRat epsY) := by
                    rw [add_comm (selection.ofRat epsX) (selection.ofRat epsY),
                      add_comm (add (selection.ofRat epsY) (selection.ofRat epsX)) (idealY ω).val,
                      add_assoc, add_assoc, add_neg, add_zero]
                  rw [lhsEq, ← sub_eq_add_neg] at s2
                  exact s2
                rw [law.margin_false xErr yErr margin, realLtBool_eq_false hlt]
            refine ⟨b, eqChoice, ?_⟩
            rw [bEq]
            exact ValueRelations.ExactValueRel.bool _

/-- Anti-concentrated zero-threshold classification (`x < 0` vs `0 ≤ x`, covering
`realClassify` and `clamp` / `ReLU` kinks): keeps compiled and ideal zero-sign
branches identical outside `B_x ∪ {|x| ≤ ε_x}` of mass `≤ δ_x + M * ε_x`. -/
@[trust_claim] theorem classify_zero_anticoncentrated {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {domain : Domain} {epsX deltaX densityBound : Rat}
    {measure : Measure source}
    {ideal : Ω → (Ty.real domain).denote Carrier.Base.base}
    {observed : Ω → Outcome ProfileSemantics.RealWords}
    {zeroWord : ProfileSemantics.RealWords}
    {choice : Ω → Outcome Bool}
    (epsNonneg : 0 ≤ epsX)
    (xMeas : MeasurableMap source borel (fun ω => (ideal ω).val))
    (antiConc : AntiConcentrated measure (fun ω => (ideal ω).val) zero densityBound)
    (zeroRead : zeroWord.meaning = .finite 0)
    (coupled : ApproxCoupled profile (.bounded (.real domain epsX)) deltaX measure ideal observed)
    (cmpLaw : ∀ ω xWord, observed ω = .held xWord →
      ∃ b, choice ω = .held b ∧ DrawThresholds.ProfileLessLaw xWord zeroWord b) :
    ApproxCoupled profile (ty := .bool) .exact (deltaX + densityBound * epsX) measure
      (fun ω => realLtBool (ideal ω).val zero)
      choice := by
  have h := guard_lt_anticoncentrated (threshold := 0) epsNonneg xMeas
    (by rwa [ofRat_zero]) zeroRead coupled cmpLaw
  simpa only [ofRat_zero] using h

/-- Conditional `select` / `ite` coupling: given an exact-`Bool` coupled guard
and two coupled branch executions sharing a common accuracy, the selected
outcome is coupled with `δ_cond + δ_yes + δ_no`. -/
@[trust_claim] theorem select_coupled {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {ty : Ty} {accuracy : ValueRelations.Accuracy ty}
    {dCond dYes dNo : Rat} {measure : Measure source}
    {condIdeal : Ω → Bool} {condObs : Ω → Outcome Bool}
    {yesIdeal noIdeal : Ω → ty.denote Carrier.Base.base}
    {yesObs noObs : Ω → Outcome (ProfileSemantics.ProfileValue profile ty)}
    (cCond : ApproxCoupled profile (ty := .bool) .exact dCond measure condIdeal condObs)
    (cYes : ApproxCoupled profile accuracy dYes measure yesIdeal yesObs)
    (cNo : ApproxCoupled profile accuracy dNo measure noIdeal noObs) :
    ApproxCoupled profile accuracy (dCond + dYes + dNo) measure
      (fun ω => if condIdeal ω then yesIdeal ω else noIdeal ω)
      (fun ω => ApproxCoupled.bindOutcome (condObs ω) fun b => if b then yesObs ω else noObs ω) := by
  obtain ⟨hdC, bC, mC, massC, goodC⟩ := cCond
  obtain ⟨hdY, bY, mY, massY, goodY⟩ := cYes
  obtain ⟨hdN, bN, mN, massN, goodN⟩ := cNo
  refine ⟨Rat.add_nonneg (Rat.add_nonneg hdC hdY) hdN,
    Set.union (Set.union bC bY) bN, source.union (source.union mC mY) mN, ?_, fun ω notBad => ?_⟩
  · rw [ennreal_ofReal_rat_add (Rat.add_nonneg hdC hdY) hdN, ennreal_ofReal_rat_add hdC hdY]
    exact ENNReal.le_trans (measure.union_le _ _)
      (ENNReal.add_le_add (ENNReal.le_trans (measure.union_le _ _) (ENNReal.add_le_add massC massY))
        massN)
  · obtain ⟨b, eqC, relC⟩ := goodC ω (fun h => notBad (Or.inl (Or.inl h)))
    cases relC
    cases hCond : condIdeal ω with
    | true =>
        obtain ⟨aY, eqY, relY⟩ := goodY ω (fun h => notBad (Or.inl (Or.inr h)))
        refine ⟨aY, ?_, ?_⟩
        · simp only [ApproxCoupled.bindOutcome, eqC, hCond, ↓reduceIte, eqY]
        · simpa only [hCond, ↓reduceIte] using relY
    | false =>
        obtain ⟨aN, eqN, relN⟩ := goodN ω (fun h => notBad (Or.inr h))
        refine ⟨aN, ?_, ?_⟩
        · simp only [ApproxCoupled.bindOutcome, eqC, hCond, Bool.false_eq_true, ↓reduceIte, eqN]
        · simpa only [hCond, Bool.false_eq_true, ↓reduceIte] using relN

/-! ### Bounded-Lipschitz (`W_1`) Expectation Drift Corollaries -/

private theorem inter_complement_empty {α : Type} (s : Set α) :
    Set.inter (Set.complement s) s = Set.empty :=
  Set.ext fun _ => ⟨fun ⟨h1, h2⟩ => h1 h2, False.elim⟩

private theorem inter_self_complement_empty {α : Type} (s : Set α) :
    Set.inter s (Set.complement s) = Set.empty :=
  Set.ext fun _ => ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩

/-- General expectation drift bound on a probability space: if `|hHat - hIdeal| ≤ eps`
outside a measurable bad set `B` of measure `≤ delta`, and `|hHat - hIdeal| ≤ tailBound`
on `B`, then `|E[hHat] - E[hIdeal]| ≤ eps + tailBound * delta`. -/
@[trust_claim] theorem expectation_drift_tail_bound {Ω : Type} {source : Space Ω}
    {measure : Measure source} (prob : Measure.IsProbability measure)
    {hHat hIdeal : Ω → DomainReal} {eHat eIdeal : DomainReal}
    {eps tailBound delta : Rat}
    (epsNonneg : 0 ≤ eps) (tailNonneg : 0 ≤ tailBound) (deltaNonneg : 0 ≤ delta)
    {bad : Set Ω} (badMeas : source.Measurable bad)
    (badMass : ENNReal.le (measure bad) (ENNReal.ofReal (selection.ofRat delta)))
    (goodDiff : ∀ ω, ¬ bad ω →
      le (Probability.Analysis.Real.abs (sub (hHat ω) (hIdeal ω))) (selection.ofRat eps))
    (badDiff : ∀ ω, bad ω →
      le (Probability.Analysis.Real.abs (sub (hHat ω) (hIdeal ω))) (selection.ofRat tailBound))
    (intHat : HasRealIntegral measure hHat eHat)
    (intIdeal : HasRealIntegral measure hIdeal eIdeal) :
    ValueRelations.RealClose (eps + tailBound * delta) eHat eIdeal := by
  refine ⟨Rat.add_nonneg epsNonneg (Rat.mul_nonneg tailNonneg deltaNonneg), ?_⟩
  obtain ⟨diffParts, diffVal⟩ := intHat.sub intIdeal
  have absLe := diffParts.abs_value_le
  rw [diffVal] at absLe
  have split : Measure.add (measure.restrict bad) (measure.restrict (Set.complement bad)) = measure :=
    measure.restrict_add_complement badMeas
  rw [← split, lintegral_add_measure] at absLe
  have badTerm : ENNReal.le
      (lintegral (measure.restrict bad) (fun ω =>
        ENNReal.ofReal (Probability.Analysis.Real.abs (sub (hHat ω) (hIdeal ω)))))
      (ENNReal.ofReal (selection.ofRat (tailBound * delta))) := by
    have aeBound : (measure.restrict bad).AE (fun ω =>
        ENNReal.le
          (ENNReal.ofReal (Probability.Analysis.Real.abs (sub (hHat ω) (hIdeal ω))))
          (ENNReal.ofReal (selection.ofRat tailBound))) := by
      have aeIn : (measure.restrict bad).AE bad := by
        show (measure.restrict bad) (Set.complement bad) = ENNReal.zero
        rw [measure.restrict_apply bad (source.complement badMeas), inter_complement_empty,
          measure.empty_apply]
      exact aeIn.mono fun ω h => ENNReal.ofReal_monotone (badDiff ω h)
    have step1 := lintegral_mono_ae aeBound
    rw [lintegral_const, measure.restrict_apply_univ] at step1
    rw [ennreal_ofReal_rat_mul tailNonneg deltaNonneg]
    exact ENNReal.le_trans step1 (ENNReal.mul_le_mul_left badMass _)
  have goodTerm : ENNReal.le
      (lintegral (measure.restrict (Set.complement bad)) (fun ω =>
        ENNReal.ofReal (Probability.Analysis.Real.abs (sub (hHat ω) (hIdeal ω)))))
      (ENNReal.ofReal (selection.ofRat eps)) := by
    have aeBound : (measure.restrict (Set.complement bad)).AE (fun ω =>
        ENNReal.le
          (ENNReal.ofReal (Probability.Analysis.Real.abs (sub (hHat ω) (hIdeal ω))))
          (ENNReal.ofReal (selection.ofRat eps))) := by
      have aeIn : (measure.restrict (Set.complement bad)).AE (Set.complement bad) := by
        show (measure.restrict (Set.complement bad)) (Set.complement (Set.complement bad)) = ENNReal.zero
        rw [measure.restrict_apply (Set.complement bad) (source.complement (source.complement badMeas)),
          Set.complement_complement, inter_self_complement_empty, measure.empty_apply]
      exact aeIn.mono fun ω h => ENNReal.ofReal_monotone (goodDiff ω h)
    have step1 := lintegral_mono_ae aeBound
    rw [lintegral_const, measure.restrict_apply_univ] at step1
    have massLeOne : ENNReal.le (measure (Set.complement bad)) ENNReal.one := by
      rw [← prob.univ_eq_one]
      exact measure.mono (fun _ _ => trivial)
    have step2 := ENNReal.mul_le_mul_left massLeOne (ENNReal.ofReal (selection.ofRat eps))
    rw [ENNReal.mul_one] at step2
    exact ENNReal.le_trans step1 step2
  have combined := ENNReal.le_trans absLe (ENNReal.add_le_add badTerm goodTerm)
  rw [ENNReal.add_comm, ← ennreal_ofReal_rat_add epsNonneg (Rat.mul_nonneg tailNonneg deltaNonneg)] at combined
  exact (ENNReal.ofReal_le_ofReal_iff (Probability.Analysis.Real.abs_nonnegative _)
    (ofRat_nonneg (Rat.add_nonneg epsNonneg (Rat.mul_nonneg tailNonneg deltaNonneg)))).mp combined

/-- Bounded-Lipschitz (`W_1`) expectation drift corollary for `(ε, δ)`-coupled
real executions: for any `L`-Lipschitz observable `h` bounded by `B_h` (with
compiled readout `hHat` bounded by `B_h` and matching `h` on held outcomes),
`|E[hHat] - E[h(ideal)]| ≤ L * ε + 2 * B_h * δ`. -/
@[trust_claim] theorem expectation_drift_bounded_lipschitz {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {domain : Domain}
    {measure : Measure source} (prob : Measure.IsProbability measure)
    {eps delta lip boundH : Rat}
    (epsNonneg : 0 ≤ eps) (lipNonneg : 0 ≤ lip) (boundNonneg : 0 ≤ boundH)
    {ideal : Ω → (Ty.real domain).denote Carrier.Base.base}
    {observed : Ω → Outcome ProfileSemantics.RealWords}
    {h : DomainReal → DomainReal} {hHat : Ω → DomainReal}
    {eHat eIdeal : DomainReal}
    (coupled : ApproxCoupled profile (.bounded (.real domain eps)) delta measure ideal observed)
    (lipschitz : ∀ a b,
      le (Probability.Analysis.Real.abs (sub (h a) (h b)))
        (Dedekind.mul (selection.ofRat lip) (Probability.Analysis.Real.abs (sub a b))))
    (readoutOnHeld : ∀ ω xWord q, observed ω = .held xWord → xWord.meaning = .finite q →
      hHat ω = h (selection.ofRat q))
    (hatBounded : ∀ ω, le (Probability.Analysis.Real.abs (hHat ω)) (selection.ofRat boundH))
    (idealBounded : ∀ ω, le (Probability.Analysis.Real.abs (h (ideal ω).val)) (selection.ofRat boundH))
    (intHat : HasRealIntegral measure hHat eHat)
    (intIdeal : HasRealIntegral measure (fun ω => h (ideal ω).val) eIdeal) :
    ValueRelations.RealClose (lip * eps + 2 * boundH * delta) eHat eIdeal := by
  obtain ⟨hd, bad, badMeas, badMass, good⟩ := coupled
  exact expectation_drift_tail_bound prob (Rat.mul_nonneg lipNonneg epsNonneg)
    (Rat.mul_nonneg (by decide) boundNonneg) hd badMeas badMass
    (fun ω notBad => by
      obtain ⟨xWord, eqHeld, rel⟩ := good ω notBad
      cases rel with
      | real rep _ close =>
          rw [readoutOnHeld ω xWord _ eqHeld rep, ofRat_mul]
          exact le_trans (lipschitz _ _) (mul_le_mul_nonnegative_left close.2 (ofRat_nonneg lipNonneg)))
    (fun ω _ => by
      have tri := Probability.Analysis.Real.abs_add_le (hHat ω) (neg (h (ideal ω).val))
      rw [← sub_eq_add_neg, Probability.Analysis.Real.abs_neg] at tri
      have twoEq : selection.ofRat (2 * boundH) = add (selection.ofRat boundH) (selection.ofRat boundH) := by
        rw [← ofRat_add]; congr 1; grind
      rw [twoEq]
      exact le_trans tri (add_le_add (hatBounded ω) (idealBounded ω)))
    intHat intIdeal

/-- Direct scalar expectation drift corollary (`L = 1`) for an `(ε, δ)`-coupled
real variable bounded by `boundH`: `|E[xHat] - E[x]| ≤ ε + 2 * boundH * δ`. -/
@[trust_claim] theorem expectation_drift_scalar {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {domain : Domain}
    {measure : Measure source} (prob : Measure.IsProbability measure)
    {eps delta boundH : Rat}
    (epsNonneg : 0 ≤ eps) (boundNonneg : 0 ≤ boundH)
    {ideal : Ω → (Ty.real domain).denote Carrier.Base.base}
    {observed : Ω → Outcome ProfileSemantics.RealWords}
    {xHat : Ω → DomainReal} {eHat eIdeal : DomainReal}
    (coupled : ApproxCoupled profile (.bounded (.real domain eps)) delta measure ideal observed)
    (readoutOnHeld : ∀ ω xWord q, observed ω = .held xWord → xWord.meaning = .finite q →
      xHat ω = selection.ofRat q)
    (hatBounded : ∀ ω, le (Probability.Analysis.Real.abs (xHat ω)) (selection.ofRat boundH))
    (idealBounded : ∀ ω, le (Probability.Analysis.Real.abs (ideal ω).val) (selection.ofRat boundH))
    (intHat : HasRealIntegral measure xHat eHat)
    (intIdeal : HasRealIntegral measure (fun ω => (ideal ω).val) eIdeal) :
    ValueRelations.RealClose (eps + 2 * boundH * delta) eHat eIdeal := by
  have h := expectation_drift_bounded_lipschitz (h := id) (lip := 1) prob epsNonneg
    (by decide) boundNonneg coupled
    (fun a b => by rw [ofRat_one, one_mul]; exact le_refl _)
    readoutOnHeld hatBounded idealBounded intHat intIdeal
  rwa [Rat.one_mul] at h

/-! ### Weighted `.sfin` Coupling and Floor-Free Normalized Posterior Drift -/

/-- Weighted `(ε, δ)`-coupling for `.sfin` executions: outside a bad event `B`
of measure `≤ δ`, the value is `ValueRel`-coupled and the nonnegative weight
satisfies scale-invariant `LogClose weightRadius`. -/
def WeightedApproxCoupled (profile : Identity.ProfileKey) {Ω : Type} {source : Space Ω} {ty : Ty}
    (accuracy : ValueRelations.Accuracy ty) (weightRadius delta : Rat)
    (measure : Measure source)
    (idealVal : Ω → ty.denote Carrier.Base.base)
    (idealWeight : Ω → DomainReal)
    (observedVal : Ω → Outcome (ProfileSemantics.ProfileValue profile ty))
    (observedWeight : Ω → Outcome ProfileSemantics.RealWords) : Prop :=
  0 ≤ delta ∧ 0 ≤ weightRadius ∧
    ∃ bad : Set Ω,
      source.Measurable bad ∧
        ENNReal.le (measure bad) (ENNReal.ofReal (selection.ofRat delta)) ∧
        ∀ ω, ¬ bad ω →
          (∃ actual, observedVal ω = .held actual ∧
            ValueRelations.ValueRel profile accuracy actual (idealVal ω)) ∧
          (∃ wWord, observedWeight ω = .held wWord ∧
            ValueRelations.ScalarLogError weightRadius wWord (idealWeight ω))

/-- Pointwise `LogClose r` integrates to `LogClose r` between certified integrals. -/
@[trust_claim] theorem logClose_integral {Ω : Type} {source : Space Ω}
    {measure : Measure source} {wHat w : Ω → DomainReal} {zHat z : DomainReal} {r : Rat}
    (rNonneg : 0 ≤ r)
    (pointwise : ∀ ω, ValueRelations.LogClose r (wHat ω) (w ω))
    (intHat : HasRealIntegral measure wHat zHat)
    (intIdeal : HasRealIntegral measure w z) :
    ValueRelations.LogClose r zHat z := by
  have zNonneg : le zero z := intIdeal.value_nonnegative (fun ω => (pointwise ω).2.1)
  have lowerInt := intHat.sub (intIdeal.smul (Probability.Analysis.exp (neg (selection.ofRat r))))
  have lowerNonneg := lowerInt.value_nonnegative (fun ω => by
    have h := (pointwise ω).2.2.1
    have s := add_le_add h (le_refl (neg (Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat r))) (w ω))))
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s)
  have upperInt := (intIdeal.smul (Probability.Analysis.exp (selection.ofRat r))).sub intHat
  have upperNonneg := upperInt.value_nonnegative (fun ω => by
    have h := (pointwise ω).2.2.2
    have s := add_le_add h (le_refl (neg (wHat ω)))
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s)
  have lo : le (Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat r))) z) zHat := by
    have s := add_le_add lowerNonneg
      (le_refl (Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat r))) z))
    rwa [zero_add, sub_add_cancel] at s
  have hi : le zHat (Dedekind.mul (Probability.Analysis.exp (selection.ofRat r)) z) := by
    have s := add_le_add upperNonneg (le_refl zHat)
    rwa [zero_add, sub_add_cancel] at s
  exact ⟨rNonneg, zNonneg, lo, hi⟩

/-- Floor-free normalized posterior expectation drift under `LogClose`:
when nonnegative weights satisfy `LogClose rW` (`2 * rW < 1`), ideal total
evidence satisfies ONLY `0 < Z` (no evidence floor!), and observables satisfy
`|hHat ω - h ω| ≤ epsH` and `|h ω| ≤ boundH`, the normalized posterior
expectation drift satisfies
`|E[wHat * hHat] / E[wHat] - E[w * h] / E[w]| ≤ epsH + boundH * ((2 * rW) / (1 - 2 * rW))`. -/
@[trust_claim] theorem normalized_posterior_drift_floor_free {Ω : Type} {source : Space Ω}
    {measure : Measure source}
    {wHat w hHat h : Ω → DomainReal}
    {numHat numIdeal zHat zIdeal : DomainReal}
    {rW epsH boundH : Rat}
    (rWNonneg : 0 ≤ rW) (small : 2 * rW < 1)
    (epsHNonneg : 0 ≤ epsH) (boundHNonneg : 0 ≤ boundH)
    (weightClose : ∀ ω, ValueRelations.LogClose rW (wHat ω) (w ω))
    (obsDiff : ∀ ω, le (Probability.Analysis.Real.abs (sub (hHat ω) (h ω)))
      (selection.ofRat epsH))
    (obsBound : ∀ ω, le (Probability.Analysis.Real.abs (h ω)) (selection.ofRat boundH))
    (intZHat : HasRealIntegral measure wHat zHat)
    (intZ : HasRealIntegral measure w zIdeal)
    (intNumHat : HasRealIntegral measure (fun ω => Dedekind.mul (wHat ω) (hHat ω)) numHat)
    (intNumIdeal : HasRealIntegral measure (fun ω => Dedekind.mul (w ω) (h ω)) numIdeal)
    (intMixed : ∃ m, HasRealIntegral measure (fun ω => Dedekind.mul (wHat ω) (h ω)) m)
    (positiveEvidence : lt zero zIdeal) :
    ValueRelations.RealClose (epsH + boundH * ((2 * rW) / (1 - 2 * rW)))
      (div numHat zHat) (div numIdeal zIdeal) := by
  have zLog : ValueRelations.LogClose rW zHat zIdeal :=
    logClose_integral rWNonneg weightClose intZHat intZ
  have zHatPos : lt zero zHat := zLog.pos_iff.mpr positiveEvidence
  obtain ⟨mixed, intMixedVal⟩ := intMixed
  have term1 : ValueRelations.RealClose epsH (div numHat zHat) (div mixed zHat) := by
    refine ⟨epsHNonneg, ?_⟩
    have diffInt := intNumHat.sub intMixedVal
    have upperDiff := (intZHat.smul (selection.ofRat epsH)).sub diffInt
    have upperNonneg := upperDiff.value_nonnegative (fun ω => by
      have eqMul : sub (Dedekind.mul (wHat ω) (hHat ω)) (Dedekind.mul (wHat ω) (h ω)) =
          Dedekind.mul (wHat ω) (sub (hHat ω) (h ω)) := (mul_sub _ _ _).symm
      rw [eqMul]
      have wHatNonneg : le zero (wHat ω) := (weightClose ω).actual_nonneg
      have leAbs := (Probability.Analysis.Real.abs_le.mp (obsDiff ω)).2
      have scaled := mul_le_mul_nonnegative_left leAbs wHatNonneg
      rw [mul_comm (wHat ω) (selection.ofRat epsH)] at scaled
      have s := add_le_add scaled (le_refl (neg (Dedekind.mul (wHat ω) (sub (hHat ω) (h ω)))))
      rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s)
    have lowerDiff := diffInt.add (intZHat.smul (selection.ofRat epsH))
    have lowerNonneg := lowerDiff.value_nonnegative (fun ω => by
      have eqMul : sub (Dedekind.mul (wHat ω) (hHat ω)) (Dedekind.mul (wHat ω) (h ω)) =
          Dedekind.mul (wHat ω) (sub (hHat ω) (h ω)) := (mul_sub _ _ _).symm
      rw [eqMul]
      have wHatNonneg : le zero (wHat ω) := (weightClose ω).actual_nonneg
      have geAbs := (Probability.Analysis.Real.abs_le.mp (obsDiff ω)).1
      have scaled := mul_le_mul_nonnegative_left geAbs wHatNonneg
      rw [mul_neg, mul_comm (wHat ω) (selection.ofRat epsH)] at scaled
      have s := add_le_add scaled (le_refl (Dedekind.mul (selection.ofRat epsH) (wHat ω)))
      rwa [add_comm (neg _), add_neg] at s)
    have absNum : le (Probability.Analysis.Real.abs (sub numHat mixed))
        (Dedekind.mul (selection.ofRat epsH) zHat) := by
      apply Probability.Analysis.Real.abs_le.mpr
      constructor
      · have s := add_le_add lowerNonneg (le_refl (neg (Dedekind.mul (selection.ofRat epsH) zHat)))
        rwa [zero_add, add_assoc, add_neg, add_zero] at s
      · have s := add_le_add upperNonneg (le_refl (sub numHat mixed))
        rwa [zero_add, sub_add_cancel] at s
    rw [← sub_div, Probability.Analysis.Real.abs_div,
      Probability.Analysis.Real.abs_of_nonnegative (le_of_lt zHatPos)]
    have d := div_le_div_right zHatPos absNum
    rwa [div_eq_mul_inverse (Dedekind.mul _ _), mul_assoc,
      mul_inverse_cancel_of_positive zHatPos, mul_one] at d
  have ratioNonneg : 0 ≤ (2 * rW) / (1 - 2 * rW) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) rWNonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have term2 : ValueRelations.RealClose (boundH * ((2 * rW) / (1 - 2 * rW)))
      (div mixed zHat) (div numIdeal zIdeal) := by
    refine ⟨Rat.mul_nonneg boundHNonneg ratioNonneg, ?_⟩
    have normDiffInt := (intMixedVal.smul (inverse zHat)).sub (intNumIdeal.smul (inverse zIdeal))
    have normZInt := intZ.smul (inverse zIdeal)
    have normZVal : Dedekind.mul (inverse zIdeal) zIdeal = one := by
      rw [mul_comm]; exact mul_inverse_cancel_of_positive positiveEvidence
    have twoREq : rW + rW = 2 * rW := by grind
    have pointwiseRatio : ∀ ω,
        le (Probability.Analysis.Real.abs
            (sub (div (wHat ω) zHat) (div (w ω) zIdeal)))
          (Dedekind.mul (selection.ofRat ((2 * rW) / (1 - 2 * rW))) (div (w ω) zIdeal)) := by
      intro ω
      have logDiv : ValueRelations.LogClose (2 * rW) (div (wHat ω) zHat) (div (w ω) zIdeal) := by
        rw [← twoREq]
        exact (weightClose ω).div zLog positiveEvidence
      have rClose := logDiv.toRatioClose small
      have wDivPos : le zero (div (w ω) zIdeal) := logDiv.ideal_nonneg
      have diffFactor : (1 / (1 - 2 * rW) : Rat) - 1 = (2 * rW) / (1 - 2 * rW) := by
        have denNe : (1 - 2 * rW : Rat) ≠ 0 := by grind
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        have h1 : (1 - 2 * rW : Rat) * (1 - 2 * rW)⁻¹ = 1 := Rat.mul_inv_cancel _ denNe
        have h2 : (1 - 2 * rW : Rat) * ((1 - 2 * rW)⁻¹ + (-1)) = 2 * rW := by
          rw [Rat.mul_add, h1]; grind
        have h3 := congrArg (fun q => q * (1 - 2 * rW)⁻¹) h2
        rw [Rat.mul_comm (1 - 2 * rW), Rat.mul_assoc, h1, Rat.mul_one] at h3
        have subEq : (1 - 2 * rW)⁻¹ - 1 = (1 - 2 * rW)⁻¹ + (-1) := by grind
        rw [subEq]
        exact h3
      have subFactor : (1 - (1 - 2 * rW) : Rat) ≤ (2 * rW) / (1 - 2 * rW) := by
        have step1 : (1 - (1 - 2 * rW) : Rat) = 2 * rW := by grind
        rw [step1]
        have denPos : (0 : Rat) < 1 - 2 * rW := by grind
        apply (Probability.Analysis.Enclosure.le_div_iff_mul_le denPos).mpr
        have leOne : (1 - 2 * rW : Rat) ≤ 1 := by grind
        have h := Rat.mul_le_mul_of_nonneg_left leOne (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) rWNonneg)
        rwa [Rat.mul_one] at h
      apply Probability.Analysis.Real.abs_le.mpr
      constructor
      · have lo1 := rClose.2.2.2.2.1
        have shift := add_le_add lo1 (le_refl (neg (div (w ω) zIdeal)))
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at shift
        have eqL : sub (Dedekind.mul (selection.ofRat (1 - 2 * rW)) (div (w ω) zIdeal))
            (div (w ω) zIdeal) =
            neg (Dedekind.mul (selection.ofRat (1 - (1 - 2 * rW))) (div (w ω) zIdeal)) := by
          have eq2 : (1 - 2 * rW : Rat) - 1 = -(1 - (1 - 2 * rW)) := by grind
          conv => lhs; arg 2; rw [← one_mul (div (w ω) zIdeal), ← ofRat_one]
          rw [← sub_mul, ← ofRat_sub, eq2, ofRat_neg, neg_mul]
        rw [eqL] at shift
        have mono := neg_le_neg_iff.mpr
          (mul_le_mul_nonnegative_right ((ofRat_le_iff _ _).mpr subFactor) wDivPos)
        exact le_trans mono shift
      · have hi1 := rClose.2.2.2.2.2
        have shift := add_le_add hi1 (le_refl (neg (div (w ω) zIdeal)))
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at shift
        have eqR : sub (Dedekind.mul (selection.ofRat (1 / (1 - 2 * rW))) (div (w ω) zIdeal))
            (div (w ω) zIdeal) =
            Dedekind.mul (selection.ofRat ((2 * rW) / (1 - 2 * rW))) (div (w ω) zIdeal) := by
          rw [← diffFactor, ofRat_sub, ofRat_one, sub_mul, one_mul]
        rwa [eqR] at shift
    let coeff : Rat := boundH * ((2 * rW) / (1 - 2 * rW))
    have upperInt := (normZInt.smul (selection.ofRat coeff)).sub normDiffInt
    have lowerInt := normDiffInt.add (normZInt.smul (selection.ofRat coeff))
    have integrandRewrite : ∀ ω,
        sub (Dedekind.mul (inverse zHat) (Dedekind.mul (wHat ω) (h ω)))
          (Dedekind.mul (inverse zIdeal) (Dedekind.mul (w ω) (h ω))) =
        Dedekind.mul (sub (div (wHat ω) zHat) (div (w ω) zIdeal)) (h ω) := by
      intro ω
      rw [sub_mul, div_eq_mul_inverse, div_eq_mul_inverse,
        ← mul_assoc (inverse zHat), mul_comm (inverse zHat),
        ← mul_assoc (inverse zIdeal), mul_comm (inverse zIdeal)]
    have absIntegrandLe : ∀ ω,
        le (Probability.Analysis.Real.abs
            (sub (Dedekind.mul (inverse zHat) (Dedekind.mul (wHat ω) (h ω)))
              (Dedekind.mul (inverse zIdeal) (Dedekind.mul (w ω) (h ω)))))
          (Dedekind.mul (selection.ofRat coeff) (Dedekind.mul (inverse zIdeal) (w ω))) := by
      intro ω
      rw [integrandRewrite ω]
      have p1 := Probability.Analysis.Real.abs_mul_le_of_le (pointwiseRatio ω) (obsBound ω)
      have eqRhs : Dedekind.mul
          (Dedekind.mul (selection.ofRat ((2 * rW) / (1 - 2 * rW))) (div (w ω) zIdeal))
          (selection.ofRat boundH) =
          Dedekind.mul (selection.ofRat coeff) (Dedekind.mul (inverse zIdeal) (w ω)) := by
        dsimp only [coeff]
        rw [ofRat_mul, div_eq_mul_inverse, mul_comm (w ω) (inverse zIdeal)]
        calc
          Dedekind.mul
              (Dedekind.mul (selection.ofRat ((2 * rW) / (1 - 2 * rW)))
                (Dedekind.mul (inverse zIdeal) (w ω)))
              (selection.ofRat boundH)
            = Dedekind.mul (selection.ofRat boundH)
                (Dedekind.mul (selection.ofRat ((2 * rW) / (1 - 2 * rW)))
                  (Dedekind.mul (inverse zIdeal) (w ω))) := mul_comm _ _
          _ = Dedekind.mul
                (Dedekind.mul (selection.ofRat boundH)
                  (selection.ofRat ((2 * rW) / (1 - 2 * rW))))
                (Dedekind.mul (inverse zIdeal) (w ω)) := (mul_assoc _ _ _).symm
      rwa [eqRhs] at p1
    have upperNonneg := upperInt.value_nonnegative (fun ω => by
      have leA := (Probability.Analysis.Real.abs_le.mp (absIntegrandLe ω)).2
      have s := add_le_add leA
        (le_refl (neg (sub (Dedekind.mul (inverse zHat) (Dedekind.mul (wHat ω) (h ω)))
          (Dedekind.mul (inverse zIdeal) (Dedekind.mul (w ω) (h ω))))))
      rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s)
    have lowerNonneg := lowerInt.value_nonnegative (fun ω => by
      have geA := (Probability.Analysis.Real.abs_le.mp (absIntegrandLe ω)).1
      have s := add_le_add geA
        (le_refl (Dedekind.mul (selection.ofRat coeff) (Dedekind.mul (inverse zIdeal) (w ω))))
      rwa [add_comm (neg _), add_neg] at s)
    rw [normZVal, mul_one] at upperNonneg lowerNonneg
    have eqSub : sub (div mixed zHat) (div numIdeal zIdeal) =
        sub (Dedekind.mul (inverse zHat) mixed) (Dedekind.mul (inverse zIdeal) numIdeal) := by
      rw [div_eq_mul_inverse, div_eq_mul_inverse, mul_comm mixed, mul_comm numIdeal]
    rw [eqSub]
    apply Probability.Analysis.Real.abs_le.mpr
    constructor
    · have s := add_le_add lowerNonneg (le_refl (neg (selection.ofRat coeff)))
      rwa [zero_add, add_assoc, add_neg, add_zero] at s
    · have s := add_le_add upperNonneg
        (le_refl (sub (Dedekind.mul (inverse zHat) mixed) (Dedekind.mul (inverse zIdeal) numIdeal)))
      rwa [zero_add, sub_add_cancel] at s
  exact term1.trans term2

end RePPL.Execution.Probability.Coupling
