module

public import Probability.Measure.Memo.Sequence
public import Probability.Measure.AlmostEverywhere.Transport
public import Probability.Measure.Kernel.Piecewise.Countable
public import Probability.Measure.Space.Countable
public import RePPL.Execution.Word

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Tape

open Probability.Measure Probability.Measure.Real Probability.Real

def allCoordinatesWhole : Set (Nat → UnitInterval) :=
  fun tape => ∀ index, Memo.Cell.whole.region (tape index)

theorem ideal_allCoordinatesWhole : Memo.uniformSequence.AE allCoordinatesWhole := by
  apply Measure.ae_all_iff.mpr
  intro index
  have coordinate := Memo.uniformSequence_isProduct.coordinate index
  have atCoordinate :
      (Memo.uniformSequence.map (fun tape => tape index)
            (Space.coordinate_measurable (fun _ : Nat => unitBorel) index)).AE
          Memo.Cell.whole.region := by
    rw [coordinate]
    exact Memo.whole_complement_null
  exact Measure.AE.of_map _ _ atCoordinate

theorem ideal_endpoint_exception :
    ∃ exceptional : Set (Nat → UnitInterval),
      (Space.pi fun _ : Nat => unitBorel).Measurable exceptional ∧
        Memo.uniformSequence.NullSet exceptional ∧
        ∀ tape, ¬ exceptional tape → allCoordinatesWhole tape :=
  ideal_allCoordinatesWhole.exists_null_exception

def wordBlockIndex (block : Nat) (position : Fin 64) : Nat := 64 * block + position.val

theorem wordBlockIndex_injective (block : Nat) (position : Fin 64) (other : Nat) (second : Fin 64)
    (equal : wordBlockIndex block position = wordBlockIndex other second) :
    block = other ∧ position = second := by
  have firstBound := position.isLt
  have secondBound := second.isLt
  unfold wordBlockIndex at equal
  constructor
  · omega
  · apply Fin.ext
    omega

noncomputable def fairBitLaw : Measure (Space.pi fun _ : Nat => Space.discrete Bool) :=
  Memo.law (fun _ => Memo.fair)

noncomputable def wordBlockLaw :
    Measure (Space.pi fun _ : Nat => Space.pi fun _ : Fin 64 => Space.discrete Bool) :=
  fairBitLaw.map (fun tape block position => tape (wordBlockIndex block position))
    (Space.pi_measurable fun block =>
      Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex block))

theorem wordBlocks_product :
    Pi.IsProduct wordBlockLaw (fun block =>
      fairBitLaw.map (fun tape position => tape (wordBlockIndex block position))
        (Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex block))) :=
  (Memo.law_isProduct (fun _ => Memo.fair)).blocks wordBlockIndex wordBlockIndex_injective

def packBits {count : Nat} (bits : Fin count → Bool) : BitVec count :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast (List.length_ofFn ..)

theorem packBits_bit {count : Nat} (bits : Fin count → Bool) (index : Fin count) :
    (packBits bits).getLsbD index.val = bits index := by
  simp only [packBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  have bounded : index.val < (List.ofFn bits).length := by simp
  rw [← List.getElem_eq_getD (h := bounded) false]
  simp

theorem packBits_inverse {count : Nat} (word : BitVec count) :
    packBits (fun index : Fin count => word.getLsbD index.val) = word := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro index bounded
  exact packBits_bit _ ⟨index, bounded⟩

theorem packBits_fiber {count : Nat} (word : BitVec count) :
    Set.preimage packBits (Set.singleton word) =
      Pi.cylinder (List.finRange count)
        (fun index : Fin count => Set.singleton (word.getLsbD index.val)) := by
  apply Set.ext
  intro bits
  constructor
  · intro equal index _
    change bits index = word.getLsbD index.val
    have observation := congrArg (fun result : BitVec count => result.getLsbD index.val) equal
    simpa only [packBits_bit] using observation
  · intro same
    have equal : bits = fun index : Fin count => word.getLsbD index.val := by
      funext index
      exact same index (List.mem_finRange index)
    change packBits bits = word
    rw [equal, packBits_inverse]

theorem packBits_measurable (count : Nat) :
    MeasurableMap (Space.pi fun _ : Fin count => Space.discrete Bool)
      (Space.discrete (BitVec count)) packBits := by
  classical
  intro region _
  let pieces (word : BitVec count) : Set (Fin count → Bool) :=
    if region word then Set.preimage packBits (Set.singleton word) else Set.empty
  have measured : ∀ word, (Space.pi fun _ : Fin count => Space.discrete Bool).Measurable (pieces word) := by
    intro word
    by_cases member : region word
    · simp only [pieces, ite_eq_left member, packBits_fiber]
      exact Pi.cylinder_measurable (fun _ _ => trivial)
    · simp only [pieces, ite_eq_right member]
      exact (Space.pi _).empty
  have union := Space.i_union_of_nat_injection (Space.pi fun _ : Fin count => Space.discrete Bool)
    BitVec.toNat (fun _ _ equal => BitVec.toNat_inj.mp equal) pieces measured
  have equal : (fun bits => ∃ word, pieces word bits) = Set.preimage packBits region := by
    apply Set.ext
    intro bits
    constructor
    · rintro ⟨word, member⟩
      by_cases inside : region word
      · simp only [pieces, ite_eq_left inside] at member
        change packBits bits = word at member
        exact show region (packBits bits) from member.symm ▸ inside
      · simp only [pieces, ite_eq_right inside, Set.empty] at member
    · intro member
      change region (packBits bits) at member
      refine ⟨packBits bits, ?_⟩
      simp only [pieces, ite_eq_left member, Set.preimage, Set.singleton]
  rw [equal] at union
  exact union

noncomputable def iidWordLaw : Measure (Space.pi fun _ : Nat => Space.discrete (BitVec 64)) :=
  wordBlockLaw.map (fun tape block => packBits (tape block))
    (Space.pi_map fun _ => packBits_measurable 64)

theorem fair_coordinate_atom (index : Nat) (value : Bool) :
    (fairBitLaw.map (fun tape => tape index)
          (Space.coordinate_measurable (fun _ : Nat => Space.discrete Bool) index))
        (Set.singleton value) = ENNReal.half ENNReal.one := by
  have atom :=
    Memo.Indexed.law_reading (fun n : Nat => n) some (fun _ => rfl) (fun _ => Memo.fair) index value
  rw [Memo.law_natural] at atom
  exact atom.trans (Memo.weight_fair value)

theorem massProduct_constant {α : Type} (keys : List α) (factor : ENNReal) :
    Pi.massProduct keys (fun _ => factor) = ENNReal.pow factor keys.length := by
  induction keys with
  | nil => rfl
  | cons head tail ih => rw [Pi.massProduct_cons, ih, List.length_cons, ENNReal.pow_succ]

theorem packed_block_atom (block : Nat) (word : BitVec 64) :
    ((fairBitLaw.map (fun tape position => tape (wordBlockIndex block position))
            (Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex block))).map
          packBits (packBits_measurable 64))
        (Set.singleton word) = ENNReal.pow (ENNReal.half ENNReal.one) 64 := by
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), packBits_fiber]
  have product := (Memo.law_isProduct (fun _ => Memo.fair)).reindex (wordBlockIndex block)
    (fun first second equal => (wordBlockIndex_injective block first block second equal).2)
  unfold fairBitLaw
  rw [product (List.finRange 64) (List.nodup_finRange 64)
      (fun index => Set.singleton (word.getLsbD index.val)) (fun _ _ => trivial)]
  calc
    Pi.massProduct (List.finRange 64) _ =
      Pi.massProduct (List.finRange 64) (fun _ => ENNReal.half ENNReal.one) :=
      Pi.massProduct_congr (fun index _ => fair_coordinate_atom _ _)
    _ = ENNReal.pow (ENNReal.half ENNReal.one) 64 := by
      rw [massProduct_constant, List.length_finRange]

theorem block_marginal_equal (block : Nat) :
    fairBitLaw.map (fun tape position => tape (wordBlockIndex block position))
        (Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex block)) =
      fairBitLaw.map (fun tape position => tape (wordBlockIndex 0 position))
        (Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex 0)) := by
  have first := (Memo.law_isProduct (fun _ => Memo.fair)).reindex (wordBlockIndex block)
    (fun i j equal => (wordBlockIndex_injective block i block j equal).2)
  have second := (Memo.law_isProduct (fun _ => Memo.fair)).reindex (wordBlockIndex 0)
    (fun i j equal => (wordBlockIndex_injective 0 i 0 j equal).2)
  exact (first.congr_laws (fun _ => Memo.law_marginal_congr _ rfl)).ext second

noncomputable def uniformWordLaw : Measure (Space.discrete (BitVec 64)) :=
  (fairBitLaw.map (fun tape position => tape (wordBlockIndex 0 position))
      (Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex 0))).map
    packBits (packBits_measurable 64)

theorem iidWordLaw_product : Pi.IsProduct iidWordLaw (fun _ => uniformWordLaw) := by
  have product := wordBlocks_product.map (fun _ => packBits) (fun _ => packBits_measurable 64)
  apply product.congr_laws
  intro block
  exact congrArg (fun law => law.map packBits (packBits_measurable 64)) (block_marginal_equal block)

theorem uniformWordLaw_atom (word : BitVec 64) :
    uniformWordLaw (Set.singleton word) = ENNReal.pow (ENNReal.half ENNReal.one) 64 :=
  packed_block_atom 0 word

theorem packed_coordinates_atom (count : Nat) (indices : Fin count → Nat)
    (injective : Function.Injective indices) (word : BitVec count) :
    ((fairBitLaw.map (fun tape position => tape (indices position))
            (Space.pi_reindex (fun _ : Nat => Space.discrete Bool) indices)).map
          packBits (packBits_measurable count))
        (Set.singleton word) = ENNReal.pow (ENNReal.half ENNReal.one) count := by
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), packBits_fiber]
  have product := (Memo.law_isProduct (fun _ => Memo.fair)).reindex indices injective
  unfold fairBitLaw
  rw [product (List.finRange count) (List.nodup_finRange count)
      (fun index => Set.singleton (word.getLsbD index.val)) (fun _ _ => trivial)]
  calc
    Pi.massProduct (List.finRange count) _ =
      Pi.massProduct (List.finRange count) (fun _ => ENNReal.half ENNReal.one) :=
      Pi.massProduct_congr (fun index _ => fair_coordinate_atom _ _)
    _ = ENNReal.pow (ENNReal.half ENNReal.one) count := by
      rw [massProduct_constant, List.length_finRange]

def gridNumerator (word : BitVec 64) : BitVec 53 := word.extractLsb' 11 53

theorem gridNumerator_pack (tape : Nat → Bool) :
    gridNumerator (packBits (fun index : Fin 64 => tape (wordBlockIndex 0 index))) =
      packBits (fun index : Fin 53 => tape (11 + index.val)) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro index bounded
  simp only [gridNumerator, BitVec.getLsbD_extractLsb', bounded, decide_true, Bool.true_and]
  have highBound : 11 + index < 64 := by omega
  rw [packBits_bit _ ⟨11 + index, highBound⟩, packBits_bit _ ⟨index, bounded⟩]
  simp only [wordBlockIndex, Nat.mul_zero, Nat.zero_add]

noncomputable def gridNumeratorLaw : Measure (Space.discrete (BitVec 53)) :=
  uniformWordLaw.map gridNumerator (MeasurableMap.from_discrete _ _)

theorem gridNumeratorLaw_representation :
    gridNumeratorLaw =
      (fairBitLaw.map (fun tape (position : Fin 53) => tape (11 + position.val))
          (Space.pi_reindex (fun _ : Nat => Space.discrete Bool)
            (fun position : Fin 53 => 11 + position.val))).map
        packBits (packBits_measurable 53) := by
  unfold gridNumeratorLaw uniformWordLaw
  rw [Measure.map_comp, Measure.map_comp, Measure.map_comp]
  apply Measure.map_congr_function
  funext tape
  exact gridNumerator_pack tape
  all_goals first
    | exact Space.pi_reindex (fun _ : Nat => Space.discrete Bool) (wordBlockIndex 0)
    | exact packBits_measurable 64
    | exact MeasurableMap.from_discrete (Space.discrete (BitVec 53)) gridNumerator

theorem gridNumeratorLaw_atom (value : BitVec 53) :
    gridNumeratorLaw (Set.singleton value) = ENNReal.pow (ENNReal.half ENNReal.one) 53 := by
  rw [gridNumeratorLaw_representation]
  exact packed_coordinates_atom 53 (fun index : Fin 53 => 11 + index.val)
    (fun _ _ equal => Fin.ext (Nat.add_left_cancel equal)) value

def gridFiber (value : BitVec 53) (low : Fin (2 ^ 11)) : BitVec 64 :=
  BitVec.ofNat 64 (value.toNat * 2 ^ 11 + low.val)

theorem gridFiber_toNat (value : BitVec 53) (low : Fin (2 ^ 11)) :
    (gridFiber value low).toNat = value.toNat * 2 ^ 11 + low.val := by
  have highBound := value.isLt
  have lowBound := low.isLt
  simp only [gridFiber, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

theorem gridFiber_count (value : BitVec 53) (low : Fin (2 ^ 11)) :
    Word.uniformCount (gridFiber value low) = value.toNat := by
  unfold Word.uniformCount
  rw [gridFiber_toNat]
  have lowBound := low.isLt
  omega

theorem gridFiber_injective (value : BitVec 53) : Function.Injective (gridFiber value) := by
  intro first second equal
  have same := congrArg BitVec.toNat equal
  rw [gridFiber_toNat, gridFiber_toNat] at same
  apply Fin.ext
  omega

theorem gridFiber_surjective (value : BitVec 53) (word : BitVec 64)
    (same : Word.uniformCount word = value.toNat) :
    ∃ low : Fin (2 ^ 11), gridFiber value low = word := by
  refine ⟨⟨word.toNat % 2 ^ 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
  apply BitVec.toNat_inj.mp
  rw [gridFiber_toNat]
  change value.toNat * 2 ^ 11 + word.toNat % 2 ^ 11 = word.toNat
  unfold Word.uniformCount at same
  omega

end RePPL.Execution.Probability.Tape
