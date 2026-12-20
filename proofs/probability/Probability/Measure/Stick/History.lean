module

public import Probability.Measure.Stick.Assign
public import Probability.Measure.Exchangeable.PitmanYor

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure.Exchangeable.PitmanYor

noncomputable def drawMass (weights : Nat → ENNReal) : List Nat → ENNReal
  | [] => ENNReal.one
  | atom :: history => ENNReal.mul (weights atom) (drawMass weights history)

theorem drawMass_snoc (weights : Nat → ENNReal) (history : List Nat) (atom : Nat) :
    drawMass weights (history ++ [atom]) =
      ENNReal.mul (drawMass weights history) (weights atom) := by
  induction history with
  | nil => simp only [List.nil_append, drawMass, ENNReal.mul_one, ENNReal.one_mul]
  | cons head history induction =>
      simp only [List.cons_append, drawMass, induction, ENNReal.mul_assoc]

noncomputable def overHistories : Nat → (List Nat → ENNReal) → ENNReal
  | 0, term => term []
  | length + 1, term => overHistories length fun history =>
      ENNReal.tsum fun atom => term (history ++ [atom])

theorem overHistories_congr {length : Nat} {left right : List Nat → ENNReal}
    (same : ∀ history, history.length = length → left history = right history) :
    overHistories length left = overHistories length right := by
  induction length generalizing left right with
  | zero => exact same [] rfl
  | succ length induction =>
      apply induction
      intro history size
      apply ENNReal.tsum_congr
      intro atom
      apply same
      simp [size]

theorem overHistories_zero (count : Nat) :
    overHistories count (fun _ => ENNReal.zero) = ENNReal.zero := by
  induction count with
  | zero => rfl
  | succ count induction =>
      simp only [overHistories, ENNReal.tsum_zero, induction]

noncomputable def atomSum : Nat → (Nat → Bool) → (List Nat → ENNReal) → ENNReal
  | 0, _, term => term []
  | count + 1, openAtoms, term => ENNReal.tsum fun atom =>
      if openAtoms atom then atomSum count (close openAtoms atom) fun atoms => term (atom :: atoms)
      else ENNReal.zero

theorem atomSum_congr {count : Nat} {openAtoms : Nat → Bool} {left right : List Nat → ENNReal}
    (same : ∀ atoms, atoms.length = count → left atoms = right atoms) :
    atomSum count openAtoms left = atomSum count openAtoms right := by
  induction count generalizing openAtoms left right with
  | zero => exact same [] rfl
  | succ count induction =>
      apply ENNReal.tsum_congr
      intro atom
      split
      · apply induction
        intro atoms size
        exact same (atom :: atoms) (by simp [size])
      · rfl

theorem atomSum_mul_left (factor : ENNReal) (count : Nat) (openAtoms : Nat → Bool)
    (term : List Nat → ENNReal) :
    atomSum count openAtoms (fun atoms => ENNReal.mul factor (term atoms)) =
      ENNReal.mul factor (atomSum count openAtoms term) := by
  induction count generalizing openAtoms term with
  | zero => rfl
  | succ count induction =>
      simp only [atomSum]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_congr
      intro atom
      split
      · exact induction _ _
      · rw [ENNReal.mul_zero]

theorem atomSum_snoc (count : Nat) (openAtoms : Nat → Bool) (term : List Nat → ENNReal) :
    atomSum (count + 1) openAtoms term =
      atomSum count openAtoms fun atoms => ENNReal.tsum fun atom =>
        if openAtoms atom && !atoms.contains atom then term (atoms ++ [atom])
        else ENNReal.zero := by
  induction count generalizing openAtoms term with
  | zero =>
      simp only [atomSum]
      apply ENNReal.tsum_congr
      intro atom
      simp
  | succ count induction =>
      have inner := fun atom : Nat =>
        induction (close openAtoms atom) fun atoms => term (atom :: atoms)
      simp only [atomSum] at inner ⊢
      apply ENNReal.tsum_congr
      intro first
      split
      · rw [inner first]
        apply atomSum_congr
        intro atoms _
        apply ENNReal.tsum_congr
        intro atom
        have same : (close openAtoms first atom && !atoms.contains atom) =
            (openAtoms atom && !(first :: atoms).contains atom) := by
          simp only [close, List.contains_cons]
          cases openAtoms atom <;> cases decide (atom = first) <;> simp_all <;> grind
        rw [same]
        rfl
      · rfl

def seat (atoms : List Nat) (label : Nat) : Nat := atoms.getD label 0

theorem canon_reconstruct (history : List Nat) :
    (canon history).map (seat (firstUse history)) = history := by
  unfold canon
  rw [List.map_map]
  calc
    _ = history.map id := by
      apply List.map_congr_left
      intro atom member
      have held := (mem_firstUse history atom).mpr member
      have below := List.idxOf_lt_length_of_mem held
      simp only [Function.comp_def, seat, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem below, Option.getD_some, id_eq]
      exact List.getElem_idxOf below
    _ = history := List.map_id history

def blockSizes (seating : List Nat) : List Nat :=
  (List.range (tables seating)).map seating.count

theorem canon_snoc_iff {history seating : List Nat} {atom label : Nat} :
    canon (history ++ [atom]) = seating ++ [label] ↔
      canon history = seating ∧ (firstUse history).idxOf atom = label := by
  rw [canon_snoc]
  constructor
  · intro same
    have := List.append_inj' same (by simp)
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem firstUse_length_of_canon {history seating : List Nat}
    (same : canon history = seating) : (firstUse history).length = tables seating := by
  rw [← same]
  exact (canon_valid history).2.symm

private theorem map_seat_snoc {atoms : List Nat} {atom : Nat} {seating : List Nat}
    (below : ∀ label ∈ seating, label < atoms.length) :
    seating.map (seat (atoms ++ [atom])) = seating.map (seat atoms) := by
  apply List.map_congr_left
  intro label member
  simp only [seat, List.getD_eq_getElem?_getD, List.getElem?_append_left (below label member)]

theorem overHistories_canon (weights : Nat → ENNReal) {seating : List Nat} (valid : Valid seating)
    (term : List Nat → ENNReal) :
    overHistories seating.length
        (fun history =>
          if canon history = seating then
            ENNReal.mul (drawMass weights history) (term (firstUse history))
          else ENNReal.zero) =
      atomSum (tables seating) (fun _ => true) (fun atoms =>
        ENNReal.mul (drawMass weights (seating.map (seat atoms))) (term atoms)) := by
  induction valid generalizing term with
  | nil =>
      simp only [List.length_nil, overHistories, canon, List.map_nil, firstUse, ite_true,
        tables, List.foldl_nil, atomSum, drawMass]
  | @snoc seating label valid bound induction =>
      let next : List Nat → ENNReal := fun atoms =>
        if label < atoms.length then
          ENNReal.mul (weights (seat atoms label)) (term atoms)
        else ENNReal.tsum fun atom =>
          if !atoms.contains atom then ENNReal.mul (weights atom) (term (atoms ++ [atom]))
          else ENNReal.zero
      have inner : ∀ history, history.length = seating.length →
          (ENNReal.tsum fun atom =>
            if canon (history ++ [atom]) = seating ++ [label] then
              ENNReal.mul (drawMass weights (history ++ [atom]))
                (term (firstUse (history ++ [atom])))
            else ENNReal.zero) =
          if canon history = seating then
            ENNReal.mul (drawMass weights history) (next (firstUse history))
          else ENNReal.zero := by
        intro history _
        by_cases same : canon history = seating
        · simp only [same, ite_true, canon_snoc_iff, true_and]
          have nodup := firstUse_nodup history
          have count := firstUse_length_of_canon same
          by_cases open_ : label < (firstUse history).length
          · simp only [next, open_, ite_true]
            have read : seat (firstUse history) label = (firstUse history)[label] := by
              simp [seat, open_]
            rw [ENNReal.tsum_eq_of_at_most_one_nonzero _ (firstUse history)[label]]
            · have index := nodup.idxOf_getElem label open_
              have member : (firstUse history)[label] ∈ firstUse history :=
                List.getElem_mem open_
              simp only [index, ite_true, drawMass_snoc, firstUse_append, member, read,
                ENNReal.mul_assoc]
            · intro atom different
              rw [ite_eq_right]
              intro index
              apply different
              have held : atom ∈ firstUse history := by
                by_cases missing : atom ∈ firstUse history
                · exact missing
                · rw [List.idxOf_eq_length missing] at index
                  omega
              have atIndex := List.getElem_idxOf (List.idxOf_lt_length_of_mem held)
              simpa only [index] using atIndex.symm
          · have fresh : label = (firstUse history).length := by omega
            simp only [next, open_, ite_false]
            rw [← ENNReal.tsum_mul_left]
            apply ENNReal.tsum_congr
            intro atom
            by_cases held : atom ∈ firstUse history
            · have below := List.idxOf_lt_length_of_mem held
              have contains : (firstUse history).contains atom = true := by simpa using held
              rw [ite_eq_right (by omega)]
              simp only [contains, Bool.not_true, Bool.false_eq_true, ite_false, ENNReal.mul_zero]
            · have contains : (firstUse history).contains atom = false := by simpa using held
              simp only [List.idxOf_eq_length held, fresh, ite_true, contains, Bool.not_false,
                drawMass_snoc, firstUse_append, held, ite_false, ENNReal.mul_assoc]
        · simp only [same, ite_false, canon_snoc_iff, false_and]
          exact ENNReal.tsum_zero
      have tableStep := (valid.append bound).2
      have lengthStep : (seating ++ [label]).length = seating.length + 1 := by simp
      rw [lengthStep]
      simp only [overHistories]
      rw [overHistories_congr inner, induction next]
      by_cases fresh : label = tables seating
      · rw [tableStep, ite_eq_left fresh, atomSum_snoc]
        apply atomSum_congr
        intro atoms size
        have closedAtoms : ¬ label < atoms.length := by omega
        simp only [next, closedAtoms, ite_false]
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_congr
        intro atom
        simp only [Bool.true_and]
        split
        · have below : ∀ table ∈ seating, table < atoms.length := fun table member => by
            rw [size]
            exact valid.label_lt table member
          have readLast : seat (atoms ++ [atom]) label = atom := by
            simp [seat, fresh, ← size]
          rw [List.map_append, map_seat_snoc below]
          simp only [List.map_singleton, readLast, drawMass_snoc, ENNReal.mul_assoc]
        · rw [ENNReal.mul_zero]
      · rw [tableStep, ite_eq_right fresh]
        apply atomSum_congr
        intro atoms size
        have openAtom : label < atoms.length := by omega
        simp only [next, openAtom, ite_true, List.map_append, List.map_singleton, drawMass_snoc,
          ENNReal.mul_assoc]

theorem overHistories_canon_scored (weights : Nat → ENNReal) {seating : List Nat}
    (valid : Valid seating) (score : List Nat → ENNReal) :
    overHistories seating.length
        (fun history => if canon history = seating then
          ENNReal.mul (drawMass weights history) (score history) else ENNReal.zero) =
      atomSum (tables seating) (fun _ => true) (fun atoms =>
        ENNReal.mul (drawMass weights (seating.map (seat atoms)))
          (score (seating.map (seat atoms)))) := by
  rw [overHistories_congr (right := fun history => if canon history = seating then
    ENNReal.mul (drawMass weights history) (score (seating.map (seat (firstUse history))))
    else ENNReal.zero) (fun history _ => by
      split
      · rename_i same
        rw [← same, canon_reconstruct]
      · rfl)]
  exact overHistories_canon weights valid (fun atoms => score (seating.map (seat atoms)))

noncomputable def zipMass (weights : Nat → ENNReal) : List Nat → List Nat → ENNReal
  | size :: sizes, atom :: atoms =>
      ENNReal.mul (ENNReal.pow (weights atom) size) (zipMass weights sizes atoms)
  | _, _ => ENNReal.one

theorem atomSum_zip (weights : Nat → ENNReal) (sizes : List Nat) (openAtoms : Nat → Bool) :
    atomSum sizes.length openAtoms (zipMass weights sizes) = assign sizes weights openAtoms := by
  induction sizes generalizing openAtoms with
  | nil => rfl
  | cons size sizes induction =>
      simp only [List.length_cons, atomSum, assign, zipMass]
      apply ENNReal.tsum_congr
      intro atom
      split
      · rw [atomSum_mul_left, induction]
      · rfl

private theorem zip_zero (weights : Nat → ENNReal) (count : Nat) (atoms : List Nat)
    (size : atoms.length = count) (sizes : Nat → Nat) (none : ∀ table, sizes table = 0) :
    zipMass weights ((List.range count).map sizes) atoms = ENNReal.one := by
  induction count generalizing atoms sizes with
  | zero => rfl
  | succ count induction =>
      cases atoms with
      | nil => simp at size
      | cons atom atoms =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [zipMass, none, ENNReal.pow_zero, ENNReal.one_mul]
          exact induction atoms (by simpa using size) _ fun table => none _

private theorem zip_bump (weights : Nat → ENNReal) (count : Nat) (atoms : List Nat)
    (size : atoms.length = count) (sizes sizes' : Nat → Nat) (table : Nat) (below : table < count)
    (bump : ∀ other, sizes' other = sizes other + if table = other then 1 else 0) :
    zipMass weights ((List.range count).map sizes') atoms =
      ENNReal.mul (weights (seat atoms table)) (zipMass weights ((List.range count).map sizes) atoms) := by
  induction count generalizing atoms sizes sizes' table with
  | zero => omega
  | succ count induction =>
      cases atoms with
      | nil => simp at size
      | cons atom atoms =>
          have rest : atoms.length = count := by simpa using size
          rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
          simp only [zipMass]
          cases table with
          | zero =>
              have first : sizes' 0 = sizes 0 + 1 := by simpa using bump 0
              have same : (sizes' ∘ Nat.succ) = (sizes ∘ Nat.succ) := by
                funext other
                simpa [Function.comp, Nat.succ_ne_zero] using bump (other + 1)
              rw [first, same, ENNReal.pow_succ, ENNReal.mul_assoc]
              rfl
          | succ table =>
              have first : sizes' 0 = sizes 0 := by simpa using bump 0
              have read : seat (atom :: atoms) (table + 1) = seat atoms table := rfl
              rw [first, read, induction atoms rest (sizes ∘ Nat.succ) (sizes' ∘ Nat.succ) table
                (by omega) fun other => by simpa [Function.comp] using bump (other + 1),
                ← ENNReal.mul_assoc, ← ENNReal.mul_assoc,
                ENNReal.mul_comm (ENNReal.pow _ _) (weights _)]

private theorem drawMass_seats (weights : Nat → ENNReal) (atoms : List Nat) (seating : List Nat)
    (below : ∀ label ∈ seating, label < atoms.length) :
    drawMass weights (seating.map (seat atoms)) =
      zipMass weights ((List.range atoms.length).map seating.count) atoms := by
  induction seating with
  | nil =>
      exact (zip_zero weights _ atoms rfl _ fun _ => List.count_nil ..).symm
  | cons label seating induction =>
      have tailBelow := fun other member => below other (List.mem_cons_of_mem _ member)
      simp only [List.map_cons, drawMass, induction tailBelow]
      refine (zip_bump weights _ atoms rfl seating.count (label :: seating).count label
        (below label (List.mem_cons_self ..)) fun other => ?_).symm
      simp only [List.count_cons, beq_iff_eq]

theorem canon_mass (weights : Nat → ENNReal) {seating : List Nat} (valid : Valid seating) :
    overHistories seating.length
        (fun history => if canon history = seating then drawMass weights history else ENNReal.zero) =
      assign (blockSizes seating) weights (fun _ => true) := by
  have main := overHistories_canon weights valid (fun _ => ENNReal.one)
  simp only [ENNReal.mul_one] at main
  rw [main, ← atomSum_zip]
  have size : (blockSizes seating).length = tables seating := by simp [blockSizes]
  rw [size]
  apply atomSum_congr
  intro atoms length
  rw [drawMass_seats weights atoms seating fun label member => by
    rw [length]; exact valid.label_lt label member, length]
  rfl

theorem blockSizes_positive {seating : List Nat} (valid : Valid seating) :
    ∀ size ∈ blockSizes seating, 0 < size := by
  intro size member
  obtain ⟨table, inside, rfl⟩ := List.mem_map.mp member
  exact valid.count_pos table (List.mem_range.mp inside)

end Probability.Measure.Stick
