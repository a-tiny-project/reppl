module

public import Probability.Measure.Exchangeable.Site
public import Probability.Measure.Integral.Lebesgue.Discrete
public import Probability.Measure.Real.Arithmetic
public import Probability.Real.Series.Tail
public import Probability.Measure.Exchangeable.PitmanYor.Pattern
public import Probability.Measure.Exchangeable.PitmanYor.Site
meta import Trust.Claim

@[expose] public section

/-! # The Pitman–Yor urn

`pyUrn θ d` keeps the seating as its statistic, appends each new label, and
predicts each label by its seat factor. In the infinite-block regime the seat
factors of a valid seating are nonnegative and sum to one, so the urn samples
against counting on the labels (`pySampled`), and the chain of a valid seating
is its partition probability (`py_chain`). A history's chain is positive only
at a valid seating, which is its own pattern, so the pattern view's mass at a
value is the partition probability there, and reordering keeps it
(`py_exchangeable`). The pattern is its own history and a new label re-seats in
first-use labels (`pySite`), so `chain_site` gives `eppf_site` (`py_site`).
-/

set_option autoImplicit false
namespace Probability.Measure.Exchangeable.PitmanYor

open Probability.Measure.Exchangeable.PitmanYor
open Probability.Measure Probability.Measure.Exchangeable
open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind
noncomputable section

/-- Pitman–Yor's infinite-block regime. -/
def InfinitePY (θ d : selection.Carrier) : Prop := 0 ≤ d ∧ d < 1 ∧ -d < θ

/-- The space of seatings. -/
abbrev seatings : Space (List Nat) := Space.discrete (List Nat)

theorem countable_measurable {β : Type} {space : Space β} (code : β → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ value, space.Measurable (Set.singleton value)) (set : Set β) :
    space.Measurable set := by
  classical
  let pieces : Nat → Set β := fun index value => set value ∧ code value = index
  have piecesMeasurable : ∀ index, space.Measurable (pieces index) := by
    intro index
    by_cases present : ∃ value, set value ∧ code value = index
    · rcases present with ⟨value, member, coded⟩
      have equal : pieces index = Set.singleton value := by
        apply Set.ext
        intro other
        constructor
        · rintro ⟨_, otherCoded⟩
          exact injective (otherCoded.trans coded.symm)
        · intro same
          change other = value at same
          subst same
          exact ⟨member, coded⟩
      rw [equal]
      exact singletons value
    · have equal : pieces index = Set.empty :=
        Set.ext fun other => ⟨fun member => present ⟨other, member⟩, False.elim⟩
      rw [equal]
      exact space.empty
  have union : Set.iUnion pieces = set :=
    Set.ext fun value => ⟨fun ⟨_, member⟩ => member.1, fun member => ⟨code value, member, rfl⟩⟩
  rw [← union]
  exact space.iUnion piecesMeasurable

/-- Every set of seatings is measurable. -/
theorem seatings_measurable (set : Set (List Nat)) : seatings.Measurable set :=
  Space.discrete_measurable set

/-- Every set of a seating and a label is measurable. -/
theorem seatingLabel_measurable (set : Set (List Nat × Nat)) :
    (Space.product seatings (Space.discrete Nat)).Measurable set := by
  apply countable_measurable (fun pair : List Nat × Nat =>
    Probability.Countable.Pair.encode (Probability.Countable.Pair.encodeList pair.1, pair.2))
  · intro first second equal
    have pairs := Probability.Countable.Pair.encode_injective equal
    exact Prod.ext (Probability.Countable.Pair.encodeList_injective (Prod.mk.inj pairs).1)
      (Prod.mk.inj pairs).2
  · intro pair
    have equal : Set.singleton pair =
        Set.product (Set.singleton pair.1) (Set.singleton pair.2) := by
      apply Set.ext
      intro other
      constructor
      · intro same
        change other = pair at same
        subst same
        exact ⟨rfl, rfl⟩
      · intro member
        exact Prod.ext member.1 member.2
    rw [equal]
    exact Space.product_set_measurable _ _
      (seatings_measurable (Set.singleton pair.1)) True.intro

/-- The Pitman–Yor urn: the seating is the statistic, each label is appended,
and the predictive is the seat factor. -/
@[trust_claim] def pyUrn (θ d : selection.Carrier) : Urn.{0, 0} (Space.discrete Nat) where
  Stat := List Nat
  statSpace := seatings
  init := []
  incorporate z a := z ++ [a]
  predictive z a := ENNReal.ofReal (seatFactor θ d z a)
  incorporate_measurable := fun _ => seatingLabel_measurable _
  predictive_measurable := fun _ => seatingLabel_measurable _

/-- The statistic after a sequence is the seating with the sequence appended. -/
theorem py_stat (θ d : selection.Carrier) :
    ∀ (z ys : List Nat), (pyUrn θ d).stat z ys = z ++ ys
  | z, [] => (List.append_nil z).symm
  | z, y :: ys => by
      show (pyUrn θ d).stat (z ++ [y]) ys = z ++ y :: ys
      rw [py_stat θ d (z ++ [y]) ys, List.append_assoc]
      rfl

/-- From the empty seating the statistic is the sequence itself. -/
theorem py_stat_init (θ d : selection.Carrier) (ys : List Nat) :
    (pyUrn θ d).stat (pyUrn θ d).init ys = ys :=
  (py_stat θ d [] ys).trans (List.nil_append ys)

/-- Past the next table the seat factor is zero. -/
theorem seatFactor_beyond (θ d : selection.Carrier) {z : List Nat} {a : Nat}
    (beyond : tables z < a) : seatFactor θ d z a = 0 := by
  unfold seatFactor
  by_cases empty : z = []
  · subst empty
    have nonzero : a ≠ 0 := by
      have zero : tables ([] : List Nat) = 0 := rfl
      omega
    rw [ite_eq_left rfl, ite_eq_right nonzero]
  · rw [ite_eq_right empty, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A label with positive predictive opens at most the next table. -/
theorem seat_bound {θ d : selection.Carrier} {z : List Nat} {a : Nat}
    (positive : (pyUrn θ d).predictive z a ≠ ENNReal.zero) : a ≤ tables z := by
  by_cases bound : a ≤ tables z
  · exact bound
  · have zero : (pyUrn θ d).predictive z a = ENNReal.zero := by
      change ENNReal.ofReal (seatFactor θ d z a) = ENNReal.zero
      rw [seatFactor_beyond θ d (by omega), ← Probability.Real.Grind.zero_eq]
      exact ENNReal.ofReal_zero
    exact absurd zero positive

/-- The items at the first `count` labels. -/
def countSum (z : List Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => countSum z count + z.count count

theorem countSum_nil : ∀ count, countSum [] count = 0
  | 0 => rfl
  | count + 1 => by rw [countSum, countSum_nil count]; rfl

theorem countSum_cons (z : List Nat) (b : Nat) :
    ∀ count, countSum (b :: z) count = countSum z count + if b < count then 1 else 0
  | 0 => rfl
  | count + 1 => by
      simp only [countSum, countSum_cons z b count, List.count_cons, beq_iff_eq]
      split <;> split <;> split <;> omega

/-- Counting every label below a bound counts every item. -/
theorem countSum_length : ∀ (z : List Nat) (count : Nat), (∀ a ∈ z, a < count) →
    countSum z count = z.length
  | [], count, _ => countSum_nil count
  | b :: z, count, below => by
      rw [countSum_cons, countSum_length z count (fun a member => below a (.tail _ member)),
        ite_eq_left (below b (.head _)), List.length_cons]

/-- The seat factors of the first `count` labels. -/
def factorSum (θ d : selection.Carrier) (z : List Nat) : Nat → selection.Carrier
  | 0 => 0
  | count + 1 => factorSum θ d z count + seatFactor θ d z count

/-- Over the open tables the seat factors add the items less a discount each. -/
theorem factorSum_open (θ d : selection.Carrier) {z : List Nat} (nonempty : z ≠ []) :
    ∀ count, count ≤ tables z → factorSum θ d z count =
      ((countSum z count : selection.Carrier) - (count : selection.Carrier) * d) /
        (θ + (z.length : selection.Carrier))
  | 0, _ => by
      simp only [factorSum, countSum]
      grind
  | count + 1, bound => by
      rw [factorSum, factorSum_open θ d nonempty count (by omega), countSum]
      unfold seatFactor
      rw [ite_eq_right nonempty, ite_eq_left (by omega)]
      grind

/-- In the infinite-block regime the seat factors of a valid seating sum to one. -/
theorem factorSum_total {θ d : selection.Carrier} (regime : InfinitePY θ d) {z : List Nat}
    (valid : Valid z) : factorSum θ d z (tables z + 1) = 1 := by
  by_cases empty : z = []
  · subst empty
    show factorSum θ d [] 0 + seatFactor θ d [] 0 = 1
    simp only [factorSum, seatFactor, ite_eq_left]
    grind
  · obtain ⟨nonnegative, below, strength⟩ := regime
    rw [factorSum, factorSum_open θ d empty (tables z) (Nat.le_refl _),
      countSum_length z (tables z) valid.label_lt]
    unfold seatFactor
    rw [ite_eq_right empty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    obtain ⟨label, member⟩ := List.exists_mem_of_ne_nil z empty
    have cast : (1 : selection.Carrier) ≤ (z.length : selection.Carrier) :=
      (ofRat_le_iff 1 z.length).mpr (by exact_mod_cast List.length_pos_of_mem member)
    generalize (z.length : selection.Carrier) = m at cast ⊢
    have positive : θ + m ≠ 0 := by grind
    grind

/-- The partial sums of the embedded seat factors embed the partial sums. -/
theorem partialSum_seatFactor {θ d : selection.Carrier} (regime : InfinitePY θ d)
    {z : List Nat} (valid : Valid z) : ∀ count,
    ENNReal.partialSum (fun a => ENNReal.ofReal (seatFactor θ d z a)) count =
      ENNReal.ofReal (factorSum θ d z count)
  | 0 => by
      show ENNReal.zero = ENNReal.ofReal 0
      rw [← Probability.Real.Grind.zero_eq]
      exact ENNReal.ofReal_zero.symm
  | count + 1 => by
      have sumNonnegative : ∀ count, 0 ≤ factorSum θ d z count := by
        intro count
        induction count with
        | zero => exact le_refl _
        | succ count induction =>
            have term := seatFactor_nonnegative regime valid count
            change 0 ≤ factorSum θ d z count + seatFactor θ d z count
            grind
      rw [ENNReal.partialSum, partialSum_seatFactor regime valid count, factorSum]
      have sum := sumNonnegative count
      have term := seatFactor_nonnegative regime valid count
      rw [← Probability.Real.Grind.zero_eq] at sum term
      exact (ENNReal.ofReal_add sum term).symm

/-- The Pitman–Yor draw kernel: counting on the labels weighted by the seat
factors. -/
def pyKernel (θ d : selection.Carrier) : Kernel seatings (Space.discrete Nat) :=
  (Kernel.const seatings Measure.counting).withDensity
    (Kernel.IsSFinite.const seatings Measure.countingSigmaFinite.toSFinite)
    (fun z a => (pyUrn θ d).predictive z a) (fun _ => seatingLabel_measurable _)

/-- At a valid seating the draw kernel is a probability law. -/
theorem pyKernel_markov {θ d : selection.Carrier} (regime : InfinitePY θ d) {z : List Nat}
    (valid : Valid z) : Measure.IsProbability (pyKernel θ d z) := by
  constructor
  change (Measure.counting.withDensity fun a => ENNReal.ofReal (seatFactor θ d z a))
    Set.univ = ENNReal.one
  rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ,
    lintegral_discrete]
  have atoms : ∀ a, ENNReal.mul (ENNReal.ofReal (seatFactor θ d z a))
      (Measure.counting (Set.singleton a)) = ENNReal.ofReal (seatFactor θ d z a) := by
    intro a
    rw [show Measure.counting (Set.singleton a) = ENNReal.one from Measure.counting_singleton a,
      ENNReal.mul_one]
  rw [ENNReal.tsum_congr atoms, ← ENNReal.partialSum_add_tail _ (tables z + 1),
    partialSum_seatFactor regime valid, factorSum_total regime valid]
  have tail : ∀ index, ENNReal.ofReal (seatFactor θ d z (tables z + 1 + index)) =
      ENNReal.zero := by
    intro index
    rw [seatFactor_beyond θ d (by omega), ← Probability.Real.Grind.zero_eq]
    exact ENNReal.ofReal_zero
  rw [ENNReal.tsum_congr tail, ENNReal.tsum_zero, ENNReal.add_zero, ← Probability.Real.Grind.one_eq]
  exact ENNReal.ofReal_one

/-- The Pitman–Yor urn samples against counting at every valid seating. -/
@[trust_claim] def pySampled {θ d : selection.Carrier} (regime : InfinitePY θ d) :
    (pyUrn θ d).Sampled where
  Valid := Valid
  valid_measurable := seatings_measurable _
  valid_init := .nil
  valid_inc := fun valid positive => .snoc valid (seat_bound positive)
  base := Measure.counting
  baseFinite := Measure.countingSigmaFinite.toSFinite
  kernel := pyKernel θ d
  kernelFinite := Kernel.IsSFinite.withDensity
    (Kernel.IsSFinite.const seatings Measure.countingSigmaFinite.toSFinite)
    (fun z a => (pyUrn θ d).predictive z a) (fun _ => seatingLabel_measurable _)
  markov := pyKernel_markov regime
  kernel_eq := fun _ => rfl

/-- The chain of a valid seating is its partition probability. -/
@[trust_claim] theorem py_chain {θ d : selection.Carrier} (regime : InfinitePY θ d)
    {z : List Nat} (valid : Valid z) :
    (pyUrn θ d).chain (pyUrn θ d).init z = ENNReal.ofReal (eppf θ d z) := by
  induction valid with
  | nil =>
      show ENNReal.one = ENNReal.ofReal (eppf θ d [])
      unfold eppf
      rw [ite_eq_left rfl, ← Probability.Real.Grind.one_eq]
      exact ENNReal.ofReal_one.symm
  | @snoc z a valid bound induction =>
      rw [Urn.chain_snoc, induction, py_stat_init, eppf_snoc (Or.inl regime) valid a bound]
      have left := eppf_nonnegative (Or.inl regime) valid
      have right := seatFactor_nonnegative regime valid a
      rw [← Probability.Real.Grind.zero_eq] at left right
      exact (Probability.Measure.Real.ofReal_mul left right).symm

/-! ### Exchangeability of the partition view -/

/-- A positive history is a valid seating. -/
theorem py_valid {θ d : selection.Carrier} (regime : InfinitePY θ d) {n : Nat}
    {ys : Fin n → Nat} (positive : (pyUrn θ d).chain (pyUrn θ d).init (toList ys) ≠ ENNReal.zero) :
    Valid (toList ys) := by
  have valid := Urn.valid_of_chain (pySampled regime) (q := (pyUrn θ d).init) (toList ys)
    Valid.nil positive
  rw [py_stat_init] at valid
  exact valid

/-- A history's listed labels have its length. -/
theorem toList_length {n : Nat} (ys : Fin n → Nat) : (toList ys).length = n :=
  List.length_ofFn

/-- Reading a listed history at a slot reads the history there. -/
theorem toList_getD {n : Nat} (ys : Fin n → Nat) (index : Fin n) :
    (toList ys).getD index.val 0 = ys index := by
  simp [toList, List.getD_eq_getElem?_getD, index.isLt]

/-- Histories with the same listed labels are equal. -/
theorem toList_injective {n : Nat} {first second : Fin n → Nat}
    (same : toList first = toList second) : first = second :=
  funext fun index => by
    rw [← toList_getD first index, ← toList_getD second index, same]

/-- A history whose labels form a valid seating is its own pattern. -/
theorem pattern_canonical {n : Nat} {ys : Fin n → Nat} (valid : Valid (toList ys)) :
    pattern ys = ys := by
  apply toList_injective
  change toList (pattern ys) = toList ys
  rw [toList_pattern, canon_eq_self valid]

/-- Every pattern is a valid seating. -/
theorem pattern_valid {n : Nat} (ys : Fin n → Nat) : Valid (toList (pattern ys)) := by
  rw [toList_pattern]
  exact (canon_valid _).1

/-- Permuting a pattern and taking the pattern again is the pattern of the
permuted history. -/
theorem pattern_permute {n : Nat} (σ : Perm n) (ys : Fin n → Nat) :
    pattern (permute σ (pattern ys)) = pattern (permute σ ys) :=
  pattern_comp ys σ.inverse

/-- The pattern view does not depend on which fresh label a new table takes. -/
@[trust_claim] theorem patternView_snoc_fresh {n : Nat} {ys : Fin n → Nat} {a b : Nat}
    (aFresh : a ∉ toList ys) (bFresh : b ∉ toList ys) :
    patternView.view (n + 1) (snoc ys a) = patternView.view (n + 1) (snoc ys b) := by
  apply toList_injective
  change toList (pattern (snoc ys a)) = toList (pattern (snoc ys b))
  rw [toList_pattern, toList_pattern, toList_snoc, toList_snoc, canon_snoc, canon_snoc,
    List.idxOf_eq_length fun member => aFresh ((mem_firstUse _ a).mp member),
    List.idxOf_eq_length fun member => bFresh ((mem_firstUse _ b).mp member)]

theorem permute_permute_symm {β : Type} {n : Nat} (σ : Perm n) (ys : Fin n → β) :
    permute σ (permute σ.symm ys) = ys :=
  funext fun index => congrArg ys (σ.forward_inverse index)

/-- The partition view of the Pitman–Yor history law is exchangeable. -/
@[trust_claim] theorem py_exchangeable {θ d : selection.Carrier} (regime : InfinitePY θ d) :
    Exchangeable (pyUrn θ d) (pySampled regime) patternView := by
  constructor
  intro n σ
  apply Measure.ext_of_atoms (space := patternView.space n) (Probability.Countable.Pair.encodeTuple n)
    (Probability.Countable.Pair.encodeTuple_injective n) (fun _ => Space.discrete_measurable _)
  intro w
  have discrete : ∀ set : Set (patternView.V n), (patternView.space n).Measurable set :=
    fun _ => Space.discrete_measurable _
  rw [Measure.map_apply _ _ _ (discrete _), Measure.map_apply _ _ _ (discrete _),
    Measure.map_apply _ _ _ (discrete _)]
  have moved : ∀ ys : Fin n → Nat, Set.preimage (patternView.view n)
      (Set.preimage (patternView.act n σ) (Set.singleton w)) ys ↔
        pattern (permute σ ys) = w := by
    intro ys
    change pattern (permute σ (pattern ys)) = w ↔ _
    rw [pattern_permute]
  by_cases valid : Valid (toList w)
  · have left := Urn.law_unique (pySampled regime) rfl n
      (set := Set.preimage (patternView.view n)
        (Set.preimage (patternView.act n σ) (Set.singleton w)))
      (h := pattern (permute σ.symm w))
      ((moved _).mpr (by
        rw [pattern_permute, permute_permute_symm σ (w : Fin n → Nat), pattern_canonical valid]))
      (fun ys inside positive => by
        rw [← (moved ys).mp inside, pattern_permute, permute_symm_permute σ ys,
          pattern_canonical (py_valid regime positive)])
    have right := Urn.law_unique (pySampled regime) rfl n
      (set := Set.preimage (patternView.view n) (Set.singleton w)) (h := w)
      (pattern_canonical valid)
      (fun ys inside positive =>
        (pattern_canonical (py_valid regime positive)).symm.trans inside)
    rw [left, right]
    change (pyUrn θ d).chain (pyUrn θ d).init (toList (pattern (permute σ.symm w))) =
      (pyUrn θ d).chain (pyUrn θ d).init (toList w)
    rw [py_chain regime (pattern_valid _), py_chain regime valid, toList_pattern, eppf_canon,
      eppf_permute θ d (toList_permute σ.symm w)]
  · have left := Urn.law_null (pySampled regime) rfl n
      (set := Set.preimage (patternView.view n)
        (Set.preimage (patternView.act n σ) (Set.singleton w)))
      (fun ys inside => by
        by_cases zero : (pyUrn θ d).chain (pyUrn θ d).init (toList ys) = ENNReal.zero
        · exact zero
        · exact absurd (by rw [← (moved ys).mp inside]; exact pattern_valid _) valid)
    have right := Urn.law_null (pySampled regime) rfl n
      (set := Set.preimage (patternView.view n) (Set.singleton w))
      (fun ys inside => by
        by_cases zero : (pyUrn θ d).chain (pyUrn θ d).init (toList ys) = ENNReal.zero
        · exact zero
        · have same : pattern ys = w := inside
          exact absurd (by rw [← same]; exact pattern_valid _) valid)
    rw [left, right]

/-! ### The site transport -/

/-- A seating read as a history of `n` labels. -/
def ofSeating (n : Nat) (z : List Nat) : Fin n → Nat := fun index => z.getD index.val 0

theorem toList_ofSeating {n : Nat} {z : List Nat} (length : z.length = n) :
    toList (ofSeating n z) = z := by
  subst length
  unfold toList ofSeating
  apply List.ext_getElem List.length_ofFn
  intro k _ inside
  rw [List.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]

/-- Moving slot `i` last lists the others in order, then the slot. -/
theorem toList_permute_toLast {n : Nat} (i : Fin (n + 1)) (h : Fin (n + 1) → Nat) :
    toList (permute (Perm.toLast i) h) = (toList h).eraseIdx i.val ++ [h i] := by
  unfold toList
  rw [List.ofFn_succ_last]
  congr 1
  · apply List.ext_getElem
    · rw [List.length_ofFn, List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact i.isLt),
        List.length_ofFn]
      rfl
    · intro k inside _
      rw [List.getElem_ofFn, List.getElem_eraseIdx, permute,
        Perm.toLast_inverse_castSucc]
      rw [List.length_ofFn] at inside
      split
      · rename_i below
        rw [List.getElem_ofFn]
        exact congrArg h (Fin.ext (by rw [skip_val]; simp [below]))
      · rename_i above
        rw [List.getElem_ofFn]
        exact congrArg h (Fin.ext (by rw [skip_val]; simp [above]))
  · rw [permute, Perm.toLast_inverse_last]

/-- Re-seating at a slot of a valid seating, moved last, gives the seating
with the slot appended. -/
theorem canon_moveLast_insert {n : Nat} (i : Fin (n + 1)) {w : List Nat} (valid : Valid w)
    (length : w.length = n) {a : Nat} (bound : a ≤ tables w) :
    canon ((insertCanon i.val w a).eraseIdx i.val ++ [(insertCanon i.val w a).getD i.val 0]) =
      w ++ [a] := by
  have view := siteView_insert i valid length bound
  change (deleteCanon i (insertCanon i.val w a), slot i.val (insertCanon i.val w a)) =
    (w, a) at view
  have moved := canon_moveLast i (insertCanon_length i.val length a)
  rw [show (lastShuffle i.val).forward (insertCanon i.val w a) =
      (insertCanon i.val w a).eraseIdx i.val ++ (insertCanon i.val w a)[i.val]?.toList from
    moveLast_erase i.val _, List.getElem?_eq_getElem (by
    rw [insertCanon_length i.val length a]; exact i.isLt), Option.toList_some] at moved
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    rw [insertCanon_length i.val length a]; exact i.isLt), Option.getD_some, moved,
    (Prod.mk.inj view).1, (Prod.mk.inj view).2]

/-- The partition view's site transport: a pattern is its own history, and a
new label at a slot is re-seated in first-use labels. -/
@[trust_claim] def pySite {θ d : selection.Carrier} (regime : InfinitePY θ d) :
    SiteTransport (pyUrn θ d) patternView where
  rep _ v := v
  rep_view _ ys := pattern_canonical (pattern_valid ys)
  canonical _ ys positive := (pattern_canonical (py_valid regime positive)).symm
  Slot _ v a := Valid (toList v) ∧ a ≤ tables (toList v)
  insert n i v a := ofSeating (n + 1) (insertCanon i.val (toList v) a)
  insert_view n i v a _ := pattern_canonical (by
    rw [toList_ofSeating (insertCanon_length i.val (toList_length v) a)]
    exact insertCanon_valid _ _ _)
  transport n i v a slot := by
    apply toList_injective
    change toList (pattern (snoc v a)) = toList (pattern (permute (Perm.toLast i)
      (ofSeating (n + 1) (insertCanon i.val (toList v) a))))
    have length := insertCanon_length i.val (toList_length v) a
    rw [toList_pattern, toList_pattern, toList_snoc v a, canon_eq_self (Valid.snoc slot.1 slot.2),
      toList_permute_toLast, toList_ofSeating length]
    have read : ofSeating (n + 1) (insertCanon i.val (toList v) a) i =
        (insertCanon i.val (toList v) a).getD i.val 0 := rfl
    rw [read, canon_moveLast_insert i slot.1 (toList_length v) slot.2]

/-- In the infinite-block regime every open seat factor of a valid seating is
positive. -/
theorem seatFactor_positive {θ d : selection.Carrier} (regime : InfinitePY θ d) {w : List Nat}
    (valid : Valid w) {a : Nat} (bound : a ≤ tables w) : 0 < seatFactor θ d w a := by
  obtain ⟨nonnegative, below, strength⟩ := regime
  unfold seatFactor
  by_cases empty : w = []
  · subst empty
    have zero : a = 0 := by
      have none : tables ([] : List Nat) = 0 := rfl
      omega
    rw [ite_eq_left rfl, ite_eq_left zero]
    grind
  · rw [ite_eq_right empty]
    obtain ⟨label, member⟩ := List.exists_mem_of_ne_nil w empty
    have cast : ∀ k : Nat, 1 ≤ k → (1 : selection.Carrier) ≤ (k : selection.Carrier) :=
      fun k one => (ofRat_le_iff 1 k).mpr (by exact_mod_cast one)
    have items := cast _ (List.length_pos_of_mem member)
    have open_ := cast _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (valid.label_lt label member))
    have denominator : 0 < θ + (w.length : selection.Carrier) := by grind
    by_cases seated : a < tables w
    · rw [ite_eq_left seated]
      have count := cast _ (valid.count_pos a seated)
      have numerator : 0 < (w.count a : selection.Carrier) - d := by grind
      rw [← Probability.Real.Grind.zero_eq] at numerator denominator ⊢
      exact div_positive numerator denominator
    · have next : a = tables w := by omega
      rw [ite_eq_right seated, ite_eq_left next]
      have opened : 0 ≤ (tables w : selection.Carrier) - 1 := by grind
      have product : 0 ≤ ((tables w : selection.Carrier) - 1) * d := by
        rw [← Probability.Real.Grind.zero_eq] at opened nonnegative ⊢
        exact mul_nonnegative opened nonnegative
      have numerator : 0 < θ + (tables w : selection.Carrier) * d := by grind
      rw [← Probability.Real.Grind.zero_eq] at numerator denominator ⊢
      exact div_positive numerator denominator

/-- In the infinite-block regime every valid seating has positive partition
probability. -/
theorem eppf_positive {θ d : selection.Carrier} (regime : InfinitePY θ d) {w : List Nat}
    (valid : Valid w) : 0 < eppf θ d w := by
  induction valid with
  | nil =>
      unfold eppf
      rw [ite_eq_left rfl]
      grind
  | @snoc seating label previous bound induction =>
      rw [eppf_snoc (Or.inl regime) previous label bound]
      have factor := seatFactor_positive regime previous bound
      rw [← Probability.Real.Grind.zero_eq] at induction factor ⊢
      exact mul_positive induction factor

/-- `chain_site` at the Pitman–Yor urn is `eppf_site`: the partition
probability at a re-seating is the others' partition probability times the
seat factor at the slot. -/
@[trust_claim] theorem py_site {θ d : selection.Carrier} (regime : InfinitePY θ d) {n : Nat}
    (i : Fin (n + 1)) {w : List Nat} (valid : Valid w) (length : w.length = n) {a : Nat}
    (bound : a ≤ tables w) :
    eppf θ d (insertCanon i.val w a) = eppf θ d w * seatFactor θ d w a := by
  have slot : (pySite regime).Slot n (ofSeating n w) a := by
    change Valid (toList (ofSeating n w)) ∧ a ≤ tables (toList (ofSeating n w))
    rw [toList_ofSeating length]
    exact ⟨valid, bound⟩
  have positive : (pyUrn θ d).chain (pyUrn θ d).init
      (toList (snoc ((pySite regime).rep n (ofSeating n w)) a)) ≠ ENNReal.zero := by
    change (pyUrn θ d).chain (pyUrn θ d).init (toList (snoc (ofSeating n w) a)) ≠ ENNReal.zero
    rw [toList_snoc, toList_ofSeating length, py_chain regime (Valid.snoc valid bound)]
    intro zero
    have nonpositive := ENNReal.ofReal_eq_zero_iff.mp zero
    have strict := eppf_positive regime (Valid.snoc valid bound)
    change eppf θ d (w ++ [a]) ≤ Construction.Dedekind.zero at nonpositive
    rw [Probability.Real.Grind.zero_eq] at nonpositive
    grind
  have site := chain_site (py_exchangeable regime) (pySite regime) rfl
    (fun _ _ => Space.discrete_measurable _) n i (ofSeating n w) a slot positive
  change (pyUrn θ d).chain (pyUrn θ d).init
      (toList (ofSeating (n + 1) (insertCanon i.val (toList (ofSeating n w)) a))) =
    ENNReal.mul ((pyUrn θ d).chain (pyUrn θ d).init (toList (ofSeating n w)))
      (ENNReal.ofReal (seatFactor θ d ((pyUrn θ d).stat (pyUrn θ d).init (toList (ofSeating n w))) a)) at site
  rw [toList_ofSeating length, toList_ofSeating (insertCanon_length i.val length a),
    py_chain regime (insertCanon_valid _ _ _), py_chain regime valid, py_stat_init,
    ← Probability.Measure.Real.ofReal_mul
      (Probability.Real.Grind.zero_eq ▸ eppf_nonnegative (Or.inl regime) valid :
        Construction.Dedekind.le Construction.Dedekind.zero (eppf θ d w))
      (Probability.Real.Grind.zero_eq ▸ seatFactor_nonnegative regime valid a :
        Construction.Dedekind.le Construction.Dedekind.zero (seatFactor θ d w a))] at site
  have real := congrArg ENNReal.toReal site
  have eppfZero : ∀ {seating : List Nat}, Valid seating →
      Construction.Dedekind.le Construction.Dedekind.zero (eppf θ d seating) :=
    fun valid => Probability.Real.Grind.zero_eq ▸ eppf_nonnegative (Or.inl regime) valid
  rw [ENNReal.toReal_ofReal (eppfZero (insertCanon_valid _ _ _)),
    ENNReal.toReal_ofReal (mul_nonnegative (eppfZero valid)
      (Probability.Real.Grind.zero_eq ▸ seatFactor_nonnegative regime valid a))] at real
  exact real

/-- The Chinese restaurant urn is the Pitman–Yor urn without discount. -/
@[trust_claim] abbrev crpUrn (θ : selection.Carrier) : Urn.{0, 0} (Space.discrete Nat) :=
  pyUrn θ 0

end
end Probability.Measure.Exchangeable.PitmanYor
