module

public import Probability.Inference.KnowledgeCompilation.Circuit
public import Probability.Inference.KnowledgeCompilation.Lookup

namespace Probability.Inference.KnowledgeCompilation
@[expose] public section

/-- A decision node. References zero and one denote the Boolean terminals. -/
structure Node where
  key : Nat
  low : Nat
  high : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Node at array position n has reference n + 2. -/
structure Diagram where
  nodes : Array Node
  deriving Repr, Inhabited

/-- Read a nonterminal reference without conflating either terminal with a node. -/
def Diagram.node? (diagram : Diagram) : Nat → Option Node
  | 0 | 1 => none
  | index + 2 => diagram.nodes[index]?

def Diagram.indexedNode? (diagram : Diagram) : Nat → Option Node
  | 0 | 1 => none
  | index + 2 => Lookup.get? diagram.nodes index

theorem Diagram.indexedNode?_eq (diagram : Diagram) : diagram.indexedNode? = diagram.node? := by
  funext reference
  match reference with
  | 0 | 1 => rfl
  | index + 2 => exact Lookup.get?_eq _ index

/-- Total Boolean interpretation of an untrusted diagram. -/
def Diagram.eval (diagram : Diagram) (assignment : Nat → Bool) (reference : Nat) : Bool :=
  match reference with
  | 0 => false
  | 1 => true
  | index + 2 =>
      match diagram.nodes[index]? with
      | none => false
      | some node =>
          if _bound : node.low < index + 2 ∧ node.high < index + 2 then
            if assignment node.key then diagram.eval assignment node.high
            else diagram.eval assignment node.low
          else false
termination_by reference

def Diagram.cofactorWith (readNode : Nat → Option Node) (reference key : Nat) (branch : Bool) :
    Nat :=
  match readNode reference with
  | none => reference
  | some node =>
      if node.key = key ∧ node.low < reference ∧ node.high < reference then
        if branch then node.high else node.low
      else reference

/-- Peel a root decision on one key. An unrelated root stays unchanged. -/
def Diagram.cofactor (diagram : Diagram) (reference key : Nat) (branch : Bool) : Nat :=
  cofactorWith diagram.node? reference key branch

/-- Root cofactoring preserves interpretation for the selected assignment branch. -/
theorem Diagram.eval_cofactor (diagram : Diagram) (assignment : Nat → Bool)
    (reference key : Nat) :
    diagram.eval assignment (diagram.cofactor reference key (assignment key)) =
      diagram.eval assignment reference := by
  cases reference with
  | zero => simp [cofactor, cofactorWith, node?]
  | succ reference =>
      cases reference with
      | zero => simp [cofactor, cofactorWith, node?]
      | succ index =>
          simp only [cofactor, cofactorWith, node?]
          split
          · rfl
          · rename_i node found
            split
            · rename_i conditions
              rcases conditions with ⟨same, low, high⟩
              rw [eval]
              have bounds : node.low < index + 2 ∧ node.high < index + 2 := ⟨low, high⟩
              simp only [found, dite_eq_left bounds, same]
              cases assignment key <;> rfl
            · rfl

/-- The canonical decision node realizes its named input variable. -/
theorem Diagram.eval_variable (diagram : Diagram) (assignment : Nat → Bool)
    (reference key : Nat) (found : diagram.node? reference = some ⟨key, 0, 1⟩) :
    diagram.eval assignment reference = assignment key := by
  cases reference with
  | zero => simp [node?] at found
  | succ reference =>
      cases reference with
      | zero => simp [node?] at found
      | succ index =>
          change diagram.nodes[index]? = some ⟨key, 0, 1⟩ at found
          rw [eval]
          simp only [found]
          have bounds : 0 < index + 2 ∧ 1 < index + 2 := by omega
          simp only [dite_eq_left bounds]
          cases assignment key <;> simp [eval]

/-- Ordering against an arbitrary position function on keys. -/
def Diagram.AfterAt (diagram : Diagram) (position : Nat → Nat) (key reference : Nat) : Prop :=
  match diagram.node? reference with
  | none => True
  | some node => position key < position node.key

instance (diagram : Diagram) (position : Nat → Nat) (key reference : Nat) :
    Decidable (diagram.AfterAt position key reference) :=
  decidable_of_iff ((diagram.indexedNode? reference).all
      (fun node => position key < position node.key) = true) <| by
    rw [Diagram.indexedNode?_eq]
    unfold Diagram.AfterAt
    cases diagram.node? reference <;> simp

/-- Decision ordering compares positions, so input labels may appear in any order. -/
def Diagram.After (diagram : Diagram) (order : List Nat) (key reference : Nat) : Prop :=
  match diagram.node? reference with
  | none => True
  | some node => order.idxOf key < order.idxOf node.key

instance (diagram : Diagram) (order : List Nat) (key reference : Nat) :
    Decidable (diagram.After order key reference) :=
  inferInstanceAs (Decidable (diagram.AfterAt (order.idxOf ·) key reference))

def Diagram.NodeValid (diagram : Diagram) (order : List Nat) (index : Nat) (node : Node) : Prop :=
  node.key ∈ order ∧ node.low < index + 2 ∧ node.high < index + 2 ∧
    node.low ≠ node.high ∧ diagram.After order node.key node.low ∧
    diagram.After order node.key node.high

instance (diagram : Diagram) (order : List Nat) (index : Nat) (node : Node) :
    Decidable (diagram.NodeValid order index node) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- An ordered diagram has listed labels, earlier children, and distinct branches. -/
def Diagram.Valid (diagram : Diagram) (order : List Nat) : Prop :=
  ∀ index : Fin diagram.nodes.size,
    diagram.NodeValid order index diagram.nodes[index]

def Diagram.NodeValidAt (diagram : Diagram) (length : Nat) (position : Nat → Nat)
    (index : Nat) (node : Node) : Prop :=
  position node.key < length ∧ node.low < index + 2 ∧ node.high < index + 2 ∧
    node.low ≠ node.high ∧ diagram.AfterAt position node.key node.low ∧
    diagram.AfterAt position node.key node.high

instance (diagram : Diagram) (length : Nat) (position : Nat → Nat) (index : Nat) (node : Node) :
    Decidable (diagram.NodeValidAt length position index node) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Validity read through a position function; listed keys have positions below the length. -/
def Diagram.ValidAt (diagram : Diagram) (length : Nat) (position : Nat → Nat) : Prop :=
  ∀ index : Fin diagram.nodes.size,
    diagram.NodeValidAt length position index diagram.nodes[index]

instance (diagram : Diagram) (length : Nat) (position : Nat → Nat) :
    Decidable (diagram.ValidAt length position) :=
  decideEntries diagram.nodes (diagram.NodeValidAt length position)

/-- Validity is validity read through list positions. -/
theorem Diagram.validAt_iff (diagram : Diagram) (order : List Nat) :
    diagram.ValidAt order.length (order.idxOf ·) ↔ diagram.Valid order := by
  simp only [ValidAt, Valid, NodeValidAt, NodeValid, AfterAt, After, List.idxOf_lt_length_iff]

private theorem lookup_zipIdx (order : List Nat) (start key : Nat) :
    ((order.zipIdx start).lookup key).getD (start + order.length) = start + order.idxOf key := by
  induction order generalizing start with
  | nil => simp
  | cons head tail ih =>
    by_cases eq : key = head
    · subst key
      simp
    · have bound : start + (head :: tail).length = start + 1 + tail.length := by simp; omega
      have different : (key == head) = false := by simpa using eq
      rw [bound, List.zipIdx_cons, List.lookup_cons, different]
      simp only [ih, List.idxOf_cons, beq_iff_eq, Ne.symm eq, ↓reduceIte]
      omega

def Diagram.orderPosition (order : List Nat) (key : Nat) : Nat :=
  let size := order.length
  if key < size then (Lookup.assocTree size order.zipIdx (size.log2 + 1) 0).get key
  else order.idxOf key

theorem Diagram.orderPosition_eq (order : List Nat) : orderPosition order = (order.idxOf ·) := by
  funext key
  dsimp only [orderPosition]
  split
  · rename_i bound
    have high : key < 0 + 2 ^ (order.length.log2 + 1) := by
      simpa using Nat.lt_trans bound Nat.lt_log2_self
    rw [Lookup.get_assocTree _ _ _ _ _ (Nat.zero_le _) high]
    simpa using lookup_zipIdx order 0 key
  · rfl

instance (diagram : Diagram) (order : List Nat) : Decidable (diagram.Valid order) :=
  decidable_of_iff (diagram.ValidAt order.length (Diagram.orderPosition order)) <| by
    rw [Diagram.orderPosition_eq]
    exact diagram.validAt_iff order

def Diagram.decideOfPerm (diagram : Diagram) (order : List Nat) (size : Nat)
    (permutation : order.Perm (List.range size)) : Decidable (diagram.Valid order) :=
  letI (key reference : Nat) : Decidable (diagram.After order key reference) :=
    decidable_of_iff (diagram.AfterAt (orderPosition order) key reference)
      (by rw [orderPosition_eq]; rfl)
  letI (index : Nat) (node : Node) : Decidable (diagram.NodeValid order index node) :=
    @instDecidableAnd _ _
      (decidable_of_iff (node.key < size) (by rw [permutation.mem_iff, List.mem_range]))
      (inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _)))
  decideEntries diagram.nodes (diagram.NodeValid order)

/-- Positions of the keys below the order's length, computed once. -/
def Diagram.keyPositions (order : List Nat) : Array Nat :=
  Array.ofFn fun key : Fin order.length => order.idxOf key.val

namespace Diagram

def fillPositions (entries : List (Nat × Nat)) (table : Array Nat) : Array Nat :=
  entries.foldr (fun (key, position) acc => acc.setIfInBounds key position) table

private theorem size_fillPositions (entries : List (Nat × Nat)) (table : Array Nat) :
    (fillPositions entries table).size = table.size := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    simpa only [fillPositions, List.foldr_cons, Array.size_setIfInBounds] using ih

private theorem get_fillPositions (entries : List (Nat × Nat)) (table : Array Nat)
    (key : Nat) (bound : key < table.size) :
    (fillPositions entries table)[key]'(by simpa only [size_fillPositions] using bound) =
      (entries.lookup key).getD table[key] := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨label, value⟩ := head
    have inside : key < (fillPositions tail table).size := by
      simpa only [size_fillPositions] using bound
    change ((fillPositions tail table).setIfInBounds label value)[key]'
      (by simpa only [Array.size_setIfInBounds] using inside) = _
    rw [Array.getElem_setIfInBounds inside, List.lookup_cons]
    by_cases eq : label = key
    · subst label
      simp
    · have different : (key == label) = false := by simpa using Ne.symm eq
      simp [eq, different, ih]

def keyPositionsByEntry (order : List Nat) : Array Nat :=
  fillPositions order.zipIdx (Array.replicate order.length order.length)

@[csimp] theorem keyPositions_eq_byEntry : @keyPositions = @keyPositionsByEntry := by
  funext order
  apply Array.ext (by simp [keyPositions, keyPositionsByEntry, size_fillPositions])
  intro key original built
  have bound : key < (Array.replicate order.length order.length).size := by
    simpa only [keyPositionsByEntry, size_fillPositions] using built
  rw [show (keyPositionsByEntry order)[key] = _ from get_fillPositions _ _ key bound]
  simpa [keyPositions] using (lookup_zipIdx order 0 key).symm

end Diagram

/-- A key's position, read from the table when it covers the key. -/
def Diagram.keyPosition (table : Array Nat) (order : List Nat) (key : Nat) : Nat :=
  match table[key]? with
  | some position => position
  | none => order.idxOf key

theorem Diagram.keyPosition_keyPositions (order : List Nat) :
    Diagram.keyPosition (Diagram.keyPositions order) order = (order.idxOf ·) := by
  funext key
  by_cases bound : key < order.length <;> simp [keyPosition, keyPositions, bound]

/-- Decide validity with one position table instead of a list scan per reference. -/
def Diagram.check (diagram : Diagram) (order : List Nat) : Bool :=
  decide (diagram.ValidAt order.length (Diagram.keyPosition (Diagram.keyPositions order) order))

theorem Diagram.check_eq (diagram : Diagram) (order : List Nat) :
    diagram.check order = decide (diagram.Valid order) := by
  simp only [check, keyPosition_keyPositions]
  exact decide_eq_decide.mpr (diagram.validAt_iff order)

/-- Extract the checked invariant of a referenced decision node. -/
theorem Diagram.valid_node (diagram : Diagram) {order : List Nat} {reference : Nat} {node : Node}
    (valid : diagram.Valid order) (found : diagram.node? reference = some node) :
    node.key ∈ order ∧ node.low < reference ∧ node.high < reference ∧ node.low ≠ node.high ∧
      diagram.After order node.key node.low ∧ diagram.After order node.key node.high := by
  cases reference with
  | zero => simp [node?] at found
  | succ reference =>
      cases reference with
      | zero => simp [node?] at found
      | succ index =>
          change diagram.nodes[index]? = some node at found
          obtain ⟨bound, equal⟩ := Array.getElem?_eq_some_iff.mp found
          have localValid := valid ⟨index, bound⟩
          change diagram.nodes[index].key ∈ order ∧
            diagram.nodes[index].low < index + 2 ∧ diagram.nodes[index].high < index + 2 ∧
            diagram.nodes[index].low ≠ diagram.nodes[index].high ∧
            diagram.After order diagram.nodes[index].key diagram.nodes[index].low ∧
            diagram.After order diagram.nodes[index].key diagram.nodes[index].high at localValid
          simpa only [equal] using localValid

/-- Unfold the Boolean meaning of a checked decision node. -/
theorem Diagram.eval_node (diagram : Diagram) (assignment : Nat → Bool)
    {reference : Nat} {node : Node} (found : diagram.node? reference = some node)
    (bounds : node.low < reference ∧ node.high < reference) :
    diagram.eval assignment reference =
      if assignment node.key then diagram.eval assignment node.high
      else diagram.eval assignment node.low := by
  cases reference with
  | zero => simp [node?] at found
  | succ reference =>
      cases reference with
      | zero => simp [node?] at found
      | succ index =>
          change diagram.nodes[index]? = some node at found
          rw [eval]
          simp only [found, dite_eq_left bounds]

end
end Probability.Inference.KnowledgeCompilation
