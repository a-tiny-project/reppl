module

public import Probability.Analysis.Real.FiniteVector.Borel
public import Probability.Measure.Product

/-! Concatenation of finite vectors and its two projections. Each is
measurable for the coordinate Borel spaces, so Lebesgue measure and PAP maps
can both be stated on concatenated coordinates.

Concatenation adds, scales and pairs block by block. A list of entries with one
block each concatenates in list order, and when no entry repeats, reading every
entry's block back gives the vector again. -/

set_option autoImplicit false

namespace Probability.Analysis.Real.FiniteVector

open Probability.Measure
open Probability.Real.Construction.Dedekind

/-- Concatenate finite vectors without changing either coordinate block. -/
@[expose] public def pairVector {left right : Nat}
    (first : carrier left) (second : carrier right) : carrier (left + right) :=
  fun coordinate => Fin.addCases (fun index => first index)
    (fun index => second index) coordinate

/-- The first block of a concatenated vector. -/
@[expose] public def leftVector {left right : Nat} :
    carrier (left + right) → carrier left :=
  fun vector coordinate => vector (Fin.castAdd right coordinate)

/-- The second block of a concatenated vector. -/
@[expose] public def rightVector {left right : Nat} :
    carrier (left + right) → carrier right :=
  fun vector coordinate => vector (Fin.natAdd left coordinate)

@[simp] public theorem leftVector_pairVector {left right : Nat}
    (first : carrier left) (second : carrier right) :
    leftVector (pairVector first second) = first := by
  funext coordinate
  simp only [leftVector, pairVector, Fin.addCases_left]

@[simp] public theorem rightVector_pairVector {left right : Nat}
    (first : carrier left) (second : carrier right) :
    rightVector (pairVector first second) = second := by
  funext coordinate
  simp only [rightVector, pairVector, Fin.addCases_right]

@[simp] public theorem pairVector_left_right {left right : Nat}
    (vector : carrier (left + right)) :
    pairVector (leftVector vector) (rightVector vector) = vector := by
  funext coordinate
  refine Fin.addCases (fun index => ?_) (fun index => ?_) coordinate
  · simp only [pairVector, leftVector, Fin.addCases_left]
  · simp only [pairVector, rightVector, Fin.addCases_right]

/-- Concatenation is measurable on the product of the two blocks' Borel
spaces. -/
public theorem pairVector_measurable (left right : Nat) :
    MeasurableMap (Space.product (vectorBorel left) (vectorBorel right))
      (vectorBorel (left + right)) (fun pair => pairVector pair.1 pair.2) := by
  apply Space.pi_measurable
  intro coordinate
  refine Fin.addCases (fun index => ?_) (fun index => ?_) coordinate
  · have equal : (fun pair : carrier left × carrier right =>
        pairVector pair.1 pair.2 (Fin.castAdd right index)) =
        fun pair => pair.1 index := by
      funext pair
      simp only [pairVector, Fin.addCases_left]
    rw [equal]
    exact MeasurableMap.comp
      (Space.coordinate_measurable (fun _ : Fin left => Probability.Measure.Real.borel) index)
      (Space.first_measurable _ _)
  · have equal : (fun pair : carrier left × carrier right =>
        pairVector pair.1 pair.2 (Fin.natAdd left index)) =
        fun pair => pair.2 index := by
      funext pair
      simp only [pairVector, Fin.addCases_right]
    rw [equal]
    exact MeasurableMap.comp
      (Space.coordinate_measurable (fun _ : Fin right => Probability.Measure.Real.borel) index)
      (Space.second_measurable _ _)

public theorem leftVector_measurable (left right : Nat) :
    MeasurableMap (vectorBorel (left + right)) (vectorBorel left)
      (leftVector (left := left) (right := right)) :=
  Space.pi_measurable fun coordinate =>
    Space.coordinate_measurable (fun _ : Fin (left + right) => Probability.Measure.Real.borel)
      (Fin.castAdd right coordinate)

public theorem rightVector_measurable (left right : Nat) :
    MeasurableMap (vectorBorel (left + right)) (vectorBorel right)
      (rightVector (left := left) (right := right)) :=
  Space.pi_measurable fun coordinate =>
    Space.coordinate_measurable (fun _ : Fin (left + right) => Probability.Measure.Real.borel)
      (Fin.natAdd left coordinate)

/-! ### Arithmetic on blocks -/

/-- Concatenation adds block by block. -/
public theorem pairVector_addVector {left right : Nat} (first second : carrier left)
    (third fourth : carrier right) :
    addVector (pairVector first third) (pairVector second fourth) =
      pairVector (addVector first second) (addVector third fourth) := by
  funext coordinate
  refine Fin.addCases (fun index => ?_) (fun index => ?_) coordinate
  · simp only [addVector, pairVector, Fin.addCases_left]
  · simp only [addVector, pairVector, Fin.addCases_right]

/-- Concatenation scales block by block. -/
public theorem pairVector_scaleVector {left right : Nat} (scalar : selection.Carrier)
    (first : carrier left) (second : carrier right) :
    scaleVector scalar (pairVector first second) =
      pairVector (scaleVector scalar first) (scaleVector scalar second) := by
  funext coordinate
  refine Fin.addCases (fun index => ?_) (fun index => ?_) coordinate
  · simp only [scaleVector, pairVector, Fin.addCases_left]
  · simp only [scaleVector, pairVector, Fin.addCases_right]

/-- Concatenating an empty block leaves a vector as it is. -/
private theorem pairVector_empty {left : Nat} (first : carrier left) (second : carrier 0) :
    pairVector first second = first := by
  funext coordinate
  show Fin.addCases (fun index => first index) (fun index => second index)
    (Fin.castAdd 0 coordinate) = first coordinate
  rw [Fin.addCases_left]

/-- Every coordinate but the last of a concatenation whose second block is not
empty: the first block and every coordinate but the last of the second. -/
private theorem pairVector_castSucc {left right : Nat} (first : carrier left)
    (second : carrier (right + 1)) :
    (fun coordinate : Fin (left + right) => pairVector first second coordinate.castSucc) =
      pairVector first fun coordinate => second coordinate.castSucc := by
  funext coordinate
  refine Fin.addCases (fun index => ?_) (fun index => ?_) coordinate
  · have cast : (Fin.castAdd right index).castSucc = Fin.castAdd (right + 1) index :=
      Fin.ext rfl
    simp only [pairVector, cast, Fin.addCases_left]
  · have cast : (Fin.natAdd left index).castSucc = Fin.natAdd left index.castSucc :=
      Fin.ext rfl
    simp only [pairVector, cast, Fin.addCases_right]

/-- The last coordinate of a concatenation is the second block's last. -/
private theorem pairVector_last {left right : Nat} (first : carrier left)
    (second : carrier (right + 1)) :
    pairVector first second (Fin.last (left + right)) = second (Fin.last right) := by
  have cast : Fin.last (left + right) = Fin.natAdd left (Fin.last right) := Fin.ext rfl
  simp only [pairVector, cast, Fin.addCases_right]

/-- The sum of coordinate products splits at the blocks. -/
public theorem dotVector_pairVector {left : Nat} : {right : Nat} →
    (first second : carrier left) → (third fourth : carrier right) →
    dotVector (pairVector first third) (pairVector second fourth) =
      add (dotVector first second) (dotVector third fourth)
  | 0, first, second, third, fourth => by
      rw [pairVector_empty, pairVector_empty]
      exact (add_zero _).symm
  | right + 1, first, second, third, fourth => by
      show add (dotVector (fun coordinate : Fin (left + right) =>
            pairVector first third coordinate.castSucc)
          (fun coordinate => pairVector second fourth coordinate.castSucc))
        (mul (pairVector first third (Fin.last (left + right)))
          (pairVector second fourth (Fin.last (left + right)))) = _
      rw [pairVector_castSucc, pairVector_castSucc, pairVector_last, pairVector_last,
        dotVector_pairVector]
      exact add_assoc _ _ _

/-! ### One block per entry -/

/-- The width of one block of `width` coordinates per entry. -/
@[expose] public def blocksWidth {α : Type} (width : Nat) : List α → Nat
  | [] => 0
  | _ :: rest => width + blocksWidth width rest

/-- Each entry's block, concatenated in list order. -/
@[expose] public def blocksVector {α : Type} {width : Nat} (block : α → carrier width) :
    (entries : List α) → carrier (blocksWidth width entries)
  | [] => zeroVector 0
  | entry :: rest => pairVector (block entry) (blocksVector block rest)

/-- The block at the first position that holds `wanted`, and zero when no
position does. -/
@[expose] public def blockAt {α : Type} [DecidableEq α] {width : Nat} :
    (entries : List α) → carrier (blocksWidth width entries) → α → carrier width
  | [], _, _ => zeroVector width
  | entry :: rest, vector, wanted =>
      if entry = wanted then leftVector vector else blockAt rest (rightVector vector) wanted

private theorem blockAt_here {α : Type} [DecidableEq α] {width : Nat} (entry : α)
    (rest : List α) (vector : carrier (blocksWidth width (entry :: rest))) :
    blockAt (entry :: rest) vector entry = leftVector vector := by
  simp only [blockAt, ↓reduceIte]

private theorem blockAt_there {α : Type} [DecidableEq α] {width : Nat} {entry wanted : α}
    (other : entry ≠ wanted) (rest : List α)
    (vector : carrier (blocksWidth width (entry :: rest))) :
    blockAt (entry :: rest) vector wanted = blockAt rest (rightVector vector) wanted := by
  simp only [blockAt, other, ↓reduceIte]

/-- Blocks that agree on every entry concatenate to one vector. -/
public theorem blocksVector_congr {α : Type} {width : Nat} {block other : α → carrier width} :
    (entries : List α) → (∀ entry, entry ∈ entries → block entry = other entry) →
    blocksVector block entries = blocksVector other entries
  | [], _ => rfl
  | entry :: rest, same => by
      show pairVector (block entry) (blocksVector block rest) =
        pairVector (other entry) (blocksVector other rest)
      rw [same entry List.mem_cons_self,
        blocksVector_congr rest fun inner member => same inner (List.mem_cons_of_mem entry member)]

/-- An entry's block reads back from the concatenation. -/
public theorem blockAt_blocksVector {α : Type} [DecidableEq α] {width : Nat}
    (block : α → carrier width) : (entries : List α) → (wanted : α) → wanted ∈ entries →
    blockAt entries (blocksVector block entries) wanted = block wanted
  | [], _, member => nomatch member
  | entry :: rest, wanted, member => by
      by_cases same : entry = wanted
      · subst same
        rw [blockAt_here]
        exact leftVector_pairVector _ _
      · rw [blockAt_there same]
        show blockAt rest (rightVector (pairVector (block entry) (blocksVector block rest)))
          wanted = _
        rw [rightVector_pairVector]
        exact blockAt_blocksVector block rest wanted
          ((List.mem_cons.mp member).resolve_left fun equal => same equal.symm)

/-- With no entry repeated, the blocks read back concatenate to the vector. -/
public theorem blocksVector_blockAt {α : Type} [DecidableEq α] {width : Nat} :
    (entries : List α) → entries.Nodup → (vector : carrier (blocksWidth width entries)) →
    blocksVector (blockAt entries vector) entries = vector
  | [], _, vector => funext fun coordinate => coordinate.elim0
  | entry :: rest, nodup, vector => by
      have fresh := (List.nodup_cons.mp nodup).1
      have below : blocksVector (blockAt (entry :: rest) vector) rest =
          blocksVector (blockAt rest (rightVector vector)) rest :=
        blocksVector_congr rest fun inner member =>
          blockAt_there (fun equal => fresh (by rw [equal]; exact member)) rest vector
      show pairVector (blockAt (entry :: rest) vector entry)
        (blocksVector (blockAt (entry :: rest) vector) rest) = vector
      rw [below, blocksVector_blockAt rest (List.nodup_cons.mp nodup).2, blockAt_here]
      exact pairVector_left_right vector

/-- Concatenated blocks add block by block. -/
public theorem blocksVector_addVector {α : Type} {width : Nat} (first second : α → carrier width) :
    (entries : List α) →
    addVector (blocksVector first entries) (blocksVector second entries) =
      blocksVector (fun entry => addVector (first entry) (second entry)) entries
  | [] => funext fun coordinate => coordinate.elim0
  | entry :: rest => by
      show addVector (pairVector _ _) (pairVector _ _) = pairVector _ _
      rw [pairVector_addVector, blocksVector_addVector first second rest]

/-- Concatenated blocks scale block by block. -/
public theorem blocksVector_scaleVector {α : Type} {width : Nat} (scalar : selection.Carrier)
    (block : α → carrier width) : (entries : List α) →
    scaleVector scalar (blocksVector block entries) =
      blocksVector (fun entry => scaleVector scalar (block entry)) entries
  | [] => funext fun coordinate => coordinate.elim0
  | entry :: rest => by
      show scaleVector scalar (pairVector _ _) = pairVector _ _
      rw [pairVector_scaleVector, blocksVector_scaleVector scalar block rest]

/-- The sum of coordinate products over concatenated blocks is the sum, in list
order, of each entry's. -/
public theorem dotVector_blocksVector {α : Type} {width : Nat} (first second : α → carrier width) :
    (entries : List α) →
    dotVector (blocksVector first entries) (blocksVector second entries) =
      entries.foldr (fun entry total => add (dotVector (first entry) (second entry)) total) zero
  | [] => rfl
  | entry :: rest => by
      show dotVector (pairVector _ _) (pairVector _ _) = _
      rw [dotVector_pairVector, dotVector_blocksVector first second rest]
      rfl

/-- Concatenating blocks that are each measurable is measurable. -/
public theorem blocksVector_measurable {α β : Type} {width : Nat} {space : Space β}
    {block : β → α → carrier width}
    (measurable : ∀ entry, MeasurableMap space (vectorBorel width) fun value => block value entry) :
    (entries : List α) →
    MeasurableMap space (vectorBorel (blocksWidth width entries))
      fun value => blocksVector (block value) entries
  | [] => MeasurableMap.constant _ _ _
  | entry :: rest =>
      MeasurableMap.comp (pairVector_measurable width (blocksWidth width rest))
        (Space.pair_measurable (measurable entry) (blocksVector_measurable measurable rest))

/-- Reading one entry's block is measurable. -/
public theorem blockAt_measurable {α : Type} [DecidableEq α] {width : Nat} (wanted : α) :
    (entries : List α) →
    MeasurableMap (vectorBorel (blocksWidth width entries)) (vectorBorel width)
      fun vector => blockAt entries vector wanted
  | [] => MeasurableMap.constant _ _ _
  | entry :: rest => by
      by_cases same : entry = wanted
      · subst same
        have here : (fun vector : carrier (blocksWidth width (entry :: rest)) =>
            blockAt (entry :: rest) vector entry) =
            leftVector (left := width) (right := blocksWidth width rest) :=
          funext (blockAt_here entry rest)
        rw [here]
        exact leftVector_measurable width (blocksWidth width rest)
      · have there : (fun vector : carrier (blocksWidth width (entry :: rest)) =>
            blockAt (entry :: rest) vector wanted) =
            fun vector => blockAt rest (rightVector vector) wanted :=
          funext (blockAt_there same rest)
        rw [there]
        exact MeasurableMap.comp (blockAt_measurable wanted rest)
          (rightVector_measurable width (blocksWidth width rest))

end Probability.Analysis.Real.FiniteVector
