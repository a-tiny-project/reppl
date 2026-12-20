module
meta import Trust.Claim

public import Examples.Studies.CollapsedGibbs.Gaussian
public import RePPL.Inference.Density.Distributions.Normal

@[expose] public section

set_option autoImplicit false

/-! # The scan reaches every partition

From any canonical partition of `n + 1` items, one scan reaches every other
partition with positive probability (`scan_primitive`), so two scans do too
(`scan_scan_positive`). On the partitions the scan's chain is therefore
irreducible, and aperiodic since it can stay put. The claim is positivity in
the regime `0 ≤ d < 1`, `θ > -d`, with positive key masses. It carries no rate
and no convergence statement.

Site `i` puts positive mass on a partition `z'` whenever `z'` agrees with the
current partition once item `i` is deleted (`site_positive`): `z'` is item `i`
re-seated at its slot among the others (`insert_siteView`), and every slot up to
the table count has a positive seat factor (`seatFactor_positive`) and a
positive predictive. The scan from `z` to `z'` passes through
`canon (z'.take k ++ z.drop k)`, whose consecutive states differ at item `k`
alone, so they agree once item `k` is deleted (`canon_eraseIdx_canon`).

The collapsed-filter example's key masses are conjugate evidences, products of Gaussian
densities, so its scan meets the premise (`gaussian_scan_primitive`).
-/

namespace Examples.Studies.CollapsedGibbs.Positivity

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Space.Types Examples.Studies.PitmanYor Examples.Studies.PitmanYorFilter.Model
open Probability Probability.Real Probability.Measure Probability.Inference Probability.Analysis
open Carrier.Lanes (indexLanes laneDraw laneTotal laneDraw_positive)
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

noncomputable section

/-! ### Positive mass at a point -/

theorem label_singleton (z : List Nat) : Target.Labels.Measurable (Set.singleton z) :=
  positions_map_measurable (Space.discrete (List Nat)) id (set := Set.singleton z) trivial

/-- A composite reaches a point through any point the first kernel reaches. -/
theorem comp_positive {first second : Kernel Target.Labels Target.Labels} {x y z : List Nat}
    (reach : ENNReal.lt ENNReal.zero (first x (Set.singleton y)))
    (next : ENNReal.lt ENNReal.zero (second y (Set.singleton z))) :
    ENNReal.lt ENNReal.zero (first.comp second x (Set.singleton z)) := by
  rw [Kernel.comp_apply_measurable _ _ _ (label_singleton z)]
  exact lintegral_positive _ reach (second.measurable (label_singleton z)) fun _ same => same ▸ next

/-- A run of kernels reaches the end of a chain of points each step reaches. -/
theorem fold_positive :
    ∀ (steps : List (Kernel Target.Labels Target.Labels)) (states : Nat → List Nat),
      (∀ k (bound : k < steps.length),
          ENNReal.lt ENNReal.zero (steps[k] (states k) (Set.singleton (states (k + 1))))) →
        ENNReal.lt ENNReal.zero
          ((steps.foldr Kernel.comp (stay Target.Labels)) (states 0)
            (Set.singleton (states steps.length)))
  | [], states, _ => by
      show ENNReal.lt ENNReal.zero
        (Measure.dirac Target.Labels (states 0) (Set.singleton (states 0)))
      rw [Measure.dirac_apply _ _ (label_singleton _),
        ite_eq_left (show Set.singleton (states 0) (states 0) from rfl)]
      exact ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero
  | step :: rest, states, reach =>
      comp_positive (reach 0 (Nat.succ_pos _))
        (fold_positive rest (fun k => states (k + 1)) fun k bound =>
          reach (k + 1) (Nat.succ_lt_succ bound))

/-! ### Deleting an item from a relabelled list -/

/-- Deleting an item commutes with restoring first-use labels. -/
theorem canon_eraseIdx_canon (u : List Nat) (i : Nat) :
    canon ((canon u).eraseIdx i) = canon (u.eraseIdx i) := by
  have mapped : (canon u).eraseIdx i = (u.eraseIdx i).map (firstUse u).idxOf := by
    simp [canon, List.eraseIdx_eq_take_drop_succ]
  rw [mapped]
  apply canon_map_on
  intro a left b right same
  have ha := (mem_firstUse u a).mpr (List.mem_of_mem_eraseIdx left)
  have hb := (mem_firstUse u b).mpr (List.mem_of_mem_eraseIdx right)
  have equal : (firstUse u)[(firstUse u).idxOf a]'(List.idxOf_lt_length_of_mem ha) =
      (firstUse u)[(firstUse u).idxOf b]'(List.idxOf_lt_length_of_mem hb) := by congr 1
  exact (List.getElem_idxOf _).symm.trans (equal.trans (List.getElem_idxOf _))

/-- Moving item `k` from the source's labels to the target's changes nothing
else. -/
theorem mix_eraseIdx (u v : List Nat) {k : Nat} (fits : k < v.length) :
    (v.take k ++ u.drop k).eraseIdx k = (v.take (k + 1) ++ u.drop (k + 1)).eraseIdx k := by
  rw [List.eraseIdx_append_of_length_le
      (by simp; omega), List.eraseIdx_append_of_lt_length (by simp; omega)]
  simp [List.eraseIdx_eq_take_drop_succ, List.take_take, Nat.min_eq_left (Nat.le_of_lt fits)]

/-! ### Positive seats -/

/-- In the regime every slot up to the table count has a positive seat
factor. -/
theorem seatFactor_positive {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ)
    {w : List Nat} (valid : Valid w) {a : Nat} (bound : a ≤ tables w) : 0 < seatFactor θ d w a := by
  obtain ⟨nonnegative, below, strength⟩ := regime
  unfold seatFactor
  split
  · rename_i empty
    subst empty
    rw [ite_eq_left (by simp [tables] at bound; omega)]
    grind
  · rename_i nonempty
    obtain ⟨label, member⟩ := List.exists_mem_of_ne_nil w nonempty
    have cast : ∀ k : Nat, 1 ≤ k → (1 : selection.Carrier) ≤ (k : selection.Carrier) := fun k one =>
      (ofRat_le_iff 1 k).mpr (by exact_mod_cast one)
    have items := cast _ (List.length_pos_of_mem member)
    have open_ := cast _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (valid.label_lt label member))
    generalize (w.length : selection.Carrier) = m at items ⊢
    have denominator : 0 < θ + m := by grind
    split
    · rename_i seated
      have count := cast _ (valid.count_pos a seated)
      generalize (w.count a : selection.Carrier) = k at count ⊢
      have numerator : 0 < k - d := by grind
      rw [← Probability.Real.Grind.zero_eq] at numerator denominator ⊢
      exact div_positive numerator denominator
    · rw [ite_eq_left (by omega)]
      generalize (tables w : selection.Carrier) = t at open_ ⊢
      have opened : 0 ≤ t - 1 := by grind
      have product : 0 ≤ (t - 1) * d := by
        rw [← Probability.Real.Grind.zero_eq] at opened nonnegative ⊢
        exact mul_nonnegative opened nonnegative
      have numerator : 0 < θ + t * d := by grind
      rw [← Probability.Real.Grind.zero_eq] at numerator denominator ⊢
      exact div_positive numerator denominator

variable {context : Ctx} {result : Ty} {n : Nat}
  (c : Likelihood.KeyCertificate context (n + 1) result) (outer : (environment context).Carrier)
  (θ d : selection.Carrier)

/-- With positive key masses, the item's weight at every slot up to the table
count is positive. -/
theorem seat_positive (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ)
    (positive : ∀ keys key, c.keyMass outer keys key ≠ NNReal.zero) (i : Fin (n + 1)) {w : List Nat}
    (valid : Valid w) {a : Nat} (bound : a ≤ tables w) :
    NNReal.lt NNReal.zero (Target.seat c outer θ d i w a) := by
  have factor := seatFactor_positive regime valid bound
  rw [← Probability.Real.Grind.zero_eq] at factor
  have read : NNReal.lt NNReal.zero (NNReal.ofReal (seatFactor θ d w a)) := by
    change lt zero (NNReal.toReal (NNReal.ofReal (seatFactor θ d w a)))
    rw [NNReal.toReal_ofReal (Probability.Real.Construction.Dedekind.le_of_lt factor)]
    exact factor
  exact NNReal.mul_positive read
    (NNReal.div_positive ((NNReal.zero_lt_iff_ne_zero _).mpr (positive _ _))
      ((NNReal.zero_lt_iff_ne_zero _).mpr (positive _ _)))

/-! ### Sites and scans -/

/-- A site reaches every partition that agrees with the current one once its
item is deleted. -/
theorem site_positive (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ)
    (positive : ∀ keys key, c.keyMass outer keys key ≠ NNReal.zero) (i : Fin (n + 1))
    {z z' : List Nat} (target : z' ∈ Target.partitions (n + 1))
    (same : deleteCanon i z = deleteCanon i z') :
    ENNReal.lt ENNReal.zero (Step.siteStep c outer θ d i z (Set.singleton z')) := by
  obtain ⟨valid', length'⟩ := Target.mem_partitions.mp target
  obtain ⟨valid, _, bound⟩ := siteView_valid i length'
  have within : slot i z' < n + 1 := by
    have := (Target.mem_partitions.mp target).2
    have := (siteView_valid i length').2.1
    have := valid.tables_le_length
    omega
  let lane : Shape.Index [n + 1] := (⟨slot i z', within⟩, ())
  have weight : NNReal.lt NNReal.zero (Step.lanes c outer θ d i (deleteCanon i z') lane) :=
    seat_positive c outer θ d regime positive i valid bound
  have nonzero : laneTotal (n + 1) (Step.lanes c outer θ d i (deleteCanon i z')) ≠
      NNReal.zero := fun zero =>
        (NNReal.zero_lt_iff_ne_zero _).mp weight
          (Step.listSum_eq_zero_mem _ _ zero lane ((indexLanes (n + 1)).enumeration.complete lane))
  have share : categoricalShare (indexLanes (n + 1)).list
        (Step.lanes c outer θ d i (deleteCanon i z')) lane ≠ ENNReal.zero := fun zero =>
          (NNReal.zero_lt_iff_ne_zero _).mp
            (NNReal.div_positive weight ((NNReal.zero_lt_iff_ne_zero _).mpr nonzero))
            (ENNReal.finite_injective (zero : ENNReal.finite _ = ENNReal.finite NNReal.zero))
  have reach : ENNReal.le
      (categorical (indexLanes (n + 1)).list (Step.lanes c outer θ d i (deleteCanon i z'))
        (fun other => other = lane))
      (categorical (indexLanes (n + 1)).list (Step.lanes c outer θ d i (deleteCanon i z'))
        (Set.preimage (fun lane => insertCanon i.val (deleteCanon i z') lane.1.val)
          (Set.singleton z'))) := Measure.mono _ fun other (equal : other = lane) => by
    subst equal
    exact insert_siteView i valid' length'
  rw [categorical_apply_category (indexLanes (n + 1)).enumeration] at reach
  have value : Step.siteMove c outer θ d i z (Set.singleton z') =
      categorical (indexLanes (n + 1)).list (Step.lanes c outer θ d i (deleteCanon i z'))
        (Set.preimage (fun lane => insertCanon i.val (deleteCanon i z') lane.1.val)
          (Set.singleton z')) := by
    rw [Step.siteMove, same]
    refine (Measure.map_apply _ _ (MeasurableMap.from_discrete Target.Labels _)
        (label_singleton z')).trans
      ?_
    rw [laneDraw_positive _ _ nonzero]
  change ENNReal.lt ENNReal.zero (Step.siteMove c outer θ d i z (Set.singleton z'))
  rw [value]
  exact ENNReal.zero_lt_iff_ne_zero.mpr fun zero => share (ENNReal.le_zero_iff.mp (zero ▸ reach))

/-- One scan reaches every partition from every partition. -/
@[trust_claim] theorem scan_primitive (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ)
    (positive : ∀ keys key, c.keyMass outer keys key ≠ NNReal.zero) {z z' : List Nat}
    (source : z ∈ Target.partitions (n + 1)) (target : z' ∈ Target.partitions (n + 1)) :
    ENNReal.lt ENNReal.zero (Step.scan c outer θ d z (Set.singleton z')) := by
  obtain ⟨valid, length⟩ := Target.mem_partitions.mp source
  obtain ⟨valid', length'⟩ := Target.mem_partitions.mp target
  have reached :=
    fold_positive ((List.finRange (n + 1)).map (Step.siteStep c outer θ d))
      (fun k => canon (z'.take k ++ z.drop k)) fun k bound => by
        rw [List.length_map, List.length_finRange] at bound
        rw [List.getElem_map, List.getElem_finRange]
        refine site_positive c outer θ d regime positive _
          (Target.mem_partitions.mpr ⟨(canon_valid _).1, ?_⟩) ?_
        · rw [canon_length, List.length_append, List.length_take, List.length_drop]
          omega
        · unfold deleteCanon
          rw [canon_eraseIdx_canon, canon_eraseIdx_canon]
          exact congrArg canon (mix_eraseIdx z z' (by omega))
  have whole : z'.take (n + 1) = z' := List.take_of_length_le (by omega)
  have none : z.drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
  rw [List.length_map, List.length_finRange, List.take_zero, List.drop_zero, List.nil_append, whole,
    none, List.append_nil, canon_eq_self valid, canon_eq_self valid'] at reached
  exact reached

/-- Two scans reach every partition from every partition. -/
theorem scan_scan_positive (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ)
    (positive : ∀ keys key, c.keyMass outer keys key ≠ NNReal.zero) {z z' : List Nat}
    (source : z ∈ Target.partitions (n + 1)) (target : z' ∈ Target.partitions (n + 1)) :
    ENNReal.lt ENNReal.zero
      ((Step.scan c outer θ d).comp (Step.scan c outer θ d) z (Set.singleton z')) :=
  comp_positive (scan_primitive c outer θ d regime positive source source)
    (scan_primitive c outer θ d regime positive source target)

end

/-! ### The collapsed-filter example's key masses -/

section Gaussian

open Examples.Studies.CollapsedFilter.Conjugate RePPL.Distributions Probability.Measure.Real
open RePPL.Distributions.Normal.Statistic (State)

-- Consume the conjugate fold reading without unfolding its code.
attribute [local irreducible] stateAfter earlierItems

/-- A key's evidence stays positive along its conjugate updates. -/
theorem foldAt_evidence {n : Nat} (variance : (space (.real .positive)).Carrier)
    (observations : Fin n → Carrier) (keys : Fin n → Nat) (key : Nat) :
    ∀ (items : List (Fin n)) (state : (space State).Carrier),
      state.2 ≠ NNReal.zero → (foldAt variance observations keys key items state).2 ≠ NNReal.zero
  | [], _, positive => positive
  | item :: items, state, positive => by
      have next : (updateAt variance (observations item) (keys item) key state).2 ≠
          NNReal.zero := by
        unfold updateAt
        split
        · exact (NNReal.zero_lt_iff_ne_zero _).mp (NNReal.mul_positive
            ((NNReal.zero_lt_iff_ne_zero _).mpr positive)
            ((NNReal.zero_lt_iff_ne_zero _).mpr (Normal.Conjugate.evidence_nonzero _)))
        · exact positive
      exact foldAt_evidence variance observations keys key items _ next

variable {context : Ctx} {n : Nat}
  {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n + 1] (.real .all))}
  {active : Val context (.index [n + 2])} (priorS : Safe priorVariance Set.univ)
  (likelihoodS : Safe likelihoodVariance Set.univ) (observationsS : Safe observations Set.univ)
  (activeS : Safe active Set.univ)

/-- The collapsed-filter example's key masses are positive. -/
theorem gaussian_keyMass (outer : (environment context).Carrier) (keys : Fin (n + 1) → Nat)
    (key : Nat) :
    (Gaussian.gaussianCertificate priorS likelihoodS observationsS activeS).keyMass outer keys key ≠
      NNReal.zero := by
  have projected := projectSecond_apply
    (finalState priorVariance likelihoodVariance observations active)
    (keyMass_safe priorS likelihoodS observationsS activeS)
    (finalState_safe priorS likelihoodS observationsS activeS)
    (key, Likelihood.assignmentOf keys, outer)
  have folded := congrArg Prod.snd
    (finalState_apply (context := context) (n := n + 1) (priorVariance := priorVariance)
      (likelihoodVariance := likelihoodVariance) (observations := observations) (active := active)
      priorS likelihoodS observationsS activeS key (Likelihood.assignmentOf keys) outer)
  have prior := congrArg Prod.snd
    (pair_apply _ _ (priorState_safe priorS) (Safe.pair
        (by safe) (Safe.rename _ _ priorS)) (by safe) (key, Likelihood.assignmentOf keys, outer))
  exact fun zero =>
    foldAt_evidence _ _ _ _ _ _
      (fun same =>
        NNReal.one_ne_zero (NNReal.ofRat_one.symm.trans
          ((literal_apply _ _ _ _).symm.trans (prior.symm.trans same))))
      (folded.symm.trans (projected.symm.trans zero))

/-- One scan of the example's collapsed Gibbs sampler reaches every partition
from every partition. -/
@[trust_claim] theorem gaussian_scan_primitive (outer : (environment context).Carrier)
    {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) {z z' : List Nat}
    (source : z ∈ Target.partitions (n + 1)) (target : z' ∈ Target.partitions (n + 1)) :
    ENNReal.lt ENNReal.zero
      (Step.scan (Gaussian.gaussianCertificate priorS likelihoodS observationsS activeS) outer θ d z
        (Set.singleton z')) :=
  scan_primitive _ outer θ d regime
    (gaussian_keyMass priorS likelihoodS observationsS activeS outer) source target

end Gaussian

end Examples.Studies.CollapsedGibbs.Positivity
