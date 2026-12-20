module
public import Probability.Inference.KnowledgeCompilation.Certificate
public import Probability.Inference.KnowledgeCompilation.Count
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-!
# A diagram's count, level by level

`Diagram.countAt` computes one value for each node, in the diagram's own
order. A program that does the same binds one value for each node. A layout
arranges the count as one step for each key of the order instead, from the
last key to the first, over a vector of a fixed width: above level `p`, each
entry of the vector stands for a reference, and holds that reference's count
times the totals of the keys from `p` up to the reference's own position.

One rule moves the vector up a level. With the level's two weights `w0` and
`w1`, each entry is `w0` times one entry beneath plus `w1` times another. An
entry whose reference the level decides reads its node's two children. Any
other entry reads itself on both sides, which multiplies it by `w0 + w1`: the
factor `Diagram.countPrefix` puts on an edge that skips the key, and
`Diagram.countAt` puts above a root. So the vector above level zero holds
`countAt` at every root.

`Layout.Reads` is what a layout must satisfy for this, and `rows_root` is the
theorem. `Layout.valid` decides `Reads`. `Layout.dense`, which gives every
reference an entry at every level, satisfies it for every valid diagram, and
`Layout.checked` takes a planned layout where it passes the check and has an
entry, and the dense one otherwise, so no statement depends on how a layout was planned.
-/

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete

open Probability.Algebra Probability.Inference.KnowledgeCompilation

/-- A compilation's count laid out in levels, one for each key of its order.
Row `p` of `references` names what the entries stand for above level `p`, and
the row after the last level names the entries beneath every level. Row `p` of
`low` and `high` gives, for each entry above level `p`, the entry beneath it
that it reads on each side. `roots` places each requested root above level
zero. -/
structure Layout where
  width : Nat
  references : Array (Array Nat)
  low : Array (Array Nat)
  high : Array (Array Nat)
  roots : Array Nat
  deriving Repr, Inhabited

namespace Layout

/-- One entry of a table of rows, zero outside it. -/
def entry (table : Array (Array Nat)) (level slot : Nat) : Nat :=
  (table.getD level #[]).getD slot 0

/-- The reference an entry stands for above a level. -/
def label (layout : Layout) (level slot : Nat) : Nat :=
  entry layout.references level slot

def lowAt (layout : Layout) (level slot : Nat) : Nat :=
  entry layout.low level slot

def highAt (layout : Layout) (level slot : Nat) : Nat :=
  entry layout.high level slot

def rootAt (layout : Layout) (index : Nat) : Nat :=
  layout.roots.getD index 0

/-- The node a reference decides at a key, if it decides there. -/
def decided (diagram : Diagram) (key reference : Nat) : Option Node :=
  match diagram.node? reference with
  | some node => if node.key = key then some node else none
  | none => none

/-- What an entry's two reads must stand for: its node's children where the
level decides it, and itself where the level does not. -/
def Step (layout : Layout) (diagram : Diagram) (key level slot : Nat) : Prop :=
  layout.lowAt level slot < layout.width ∧ layout.highAt level slot < layout.width ∧
    match decided diagram key (layout.label level slot) with
    | some node =>
        layout.label (level + 1) (layout.lowAt level slot) = node.low ∧
          layout.label (level + 1) (layout.highAt level slot) = node.high
    | none =>
        layout.label (level + 1) (layout.lowAt level slot) = layout.label level slot ∧
          layout.label (level + 1) (layout.highAt level slot) = layout.label level slot

/-- A layout reads a diagram's counts at some roots: beneath every level the
first entry is the false terminal and each other entry the true terminal or a
node, every entry of every level reads what `Step` says, and each root has
its entry above level zero. -/
structure Reads (layout : Layout) (diagram : Diagram) (order : List Nat) (roots : Array Nat) :
    Prop where
  base : ∀ slot, slot < layout.width →
    layout.label order.length slot = (if slot = 0 then 0 else 1) ∨
      (slot ≠ 0 ∧ (diagram.node? (layout.label order.length slot)).isSome = true)
  step : ∀ level key, order[level]? = some key → ∀ slot, slot < layout.width →
    layout.Step diagram key level slot
  root : ∀ index, index < roots.size →
    layout.rootAt index < layout.width ∧
      layout.label 0 (layout.rootAt index) = roots.getD index 0

section Count

variable {R : Type} (laws : CommutativeSemiringLaws R) (weights : Weights R) (payoff : Bool → R)

/-- The vector beneath every level: the false terminal first, then true. -/
def start (slot : Nat) : R :=
  if slot = 0 then payoff false else payoff true

/-- The vector above a level, from the keys of that level and beneath it. -/
def rows (layout : Layout) : Nat → List Nat → Nat → R
  | _, [] => start payoff
  | level, key :: rest => fun slot =>
      laws.additive.add
        (laws.multiplicative.mul (weights key).1
          (rows layout (level + 1) rest (layout.lowAt level slot)))
        (laws.multiplicative.mul (weights key).2
          (rows layout (level + 1) rest (layout.highAt level slot)))

variable (diagram : Diagram) (order : List Nat)

/-- A reference's value in the diagram's own count. -/
def value (reference : Nat) : R :=
  (diagram.countPrefix laws order weights payoff diagram.nodes.size)[reference]?.getD
    laws.additive.zero

/-- A reference's value above a level: its value times the totals of the keys
from the level up to the reference's position. -/
def scaled (level reference : Nat) : R :=
  laws.multiplicative.mul
    (laws.multiplicative.listProduct
      (((order.drop level).take (diagram.position order reference - level)).map
        fun key => laws.additive.add (weights key).1 (weights key).2))
    (value laws weights payoff diagram order reference)

/-- A later prefix keeps every value an earlier one computed. -/
theorem countPrefix_stable (count index : Nat) (below : index < count + 2) :
    (extra : Nat) → (diagram.countPrefix laws order weights payoff (count + extra))[index]? =
      (diagram.countPrefix laws order weights payoff count)[index]?
  | 0 => rfl
  | extra + 1 => by
      rw [← Nat.add_assoc, Diagram.countPrefix]
      simp only [Array.getElem?_push, Diagram.countPrefix_size]
      simp only [show ¬ index = count + extra + 2 from by omega, ↓reduceIte]
      exact countPrefix_stable count index below extra

theorem value_prefix (count index : Nat) (within : count ≤ diagram.nodes.size)
    (below : index < count + 2) :
    value laws weights payoff diagram order index =
      (diagram.countPrefix laws order weights payoff count)[index]?.getD laws.additive.zero := by
  obtain ⟨extra, equal⟩ := Nat.exists_eq_add_of_le within
  unfold value
  rw [equal, countPrefix_stable laws weights payoff diagram order count index below extra]

theorem value_false : value laws weights payoff diagram order 0 = payoff false :=
  value_prefix laws weights payoff diagram order 0 0 (Nat.zero_le _) (by omega)

theorem value_true : value laws weights payoff diagram order 1 = payoff true :=
  value_prefix laws weights payoff diagram order 0 1 (Nat.zero_le _) (by omega)

/-- A node's value is its two children's, each above the level beneath the
node's own, weighted by the node's key. -/
theorem value_node (valid : diagram.Valid order) (reference : Nat) (node : Node)
    (found : diagram.node? reference = some node) :
    value laws weights payoff diagram order reference =
      laws.additive.add
        (laws.multiplicative.mul (weights node.key).1
          (scaled laws weights payoff diagram order (order.idxOf node.key + 1) node.low))
        (laws.multiplicative.mul (weights node.key).2
          (scaled laws weights payoff diagram order (order.idxOf node.key + 1) node.high)) := by
  obtain ⟨_, lowBelow, highBelow, _⟩ := diagram.valid_node valid found
  match reference, found with
  | index + 2, found =>
      change diagram.nodes[index]? = some node at found
      obtain ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp found
      rw [value_prefix laws weights payoff diagram order (index + 1) (index + 2) bound (by omega),
        Diagram.countPrefix]
      simp only [Array.getElem?_push, Diagram.countPrefix_size, ↓reduceIte, Option.getD_some, found]
      unfold scaled Diagram.edgeFactor
      rw [value_prefix laws weights payoff diagram order index node.low (by omega) (by omega),
        value_prefix laws weights payoff diagram order index node.high (by omega) (by omega)]

/-- A terminal sits beneath every level. -/
theorem position_terminal (reference : Nat) (terminal : diagram.node? reference = none) :
    diagram.position order reference = order.length := by
  simp only [Diagram.position, terminal]

/-- The key at a level of an order without repeats is found at that level. -/
theorem idxOf_level (nodup : order.Nodup) (level key : Nat) (found : order[level]? = some key) :
    order.idxOf key = level := by
  obtain ⟨bound, equal⟩ := List.getElem?_eq_some_iff.mp found
  subst equal
  exact List.Nodup.idxOf_getElem nodup level bound

theorem decided_some {key reference : Nat} {node : Node}
    (found : decided diagram key reference = some node) :
    diagram.node? reference = some node ∧ node.key = key := by
  unfold decided at found
  split at found
  · rename_i other present
    split at found
    · rename_i same
      cases found
      exact ⟨present, same⟩
    · cases found
  · cases found

/-- A reference a level does not decide, at or beneath the level, is beneath it. -/
theorem position_beneath (valid : diagram.Valid order) (level key reference : Nat)
    (found : order[level]? = some key) (other : decided diagram key reference = none)
    (live : level ≤ diagram.position order reference) :
    level + 1 ≤ diagram.position order reference := by
  obtain ⟨bound, equal⟩ := List.getElem?_eq_some_iff.mp found
  cases present : diagram.node? reference with
  | none =>
      rw [position_terminal diagram order reference present]
      exact bound
  | some node =>
      have position : diagram.position order reference = order.idxOf node.key := by
        simp only [Diagram.position, present]
      rw [position] at live ⊢
      refine Nat.lt_of_le_of_ne live fun same => ?_
      have member := (diagram.valid_node valid present).1
      have read : order[order.idxOf node.key]'(List.idxOf_lt_length_of_mem member) = node.key :=
        List.getElem_idxOf _
      have keyed : node.key = key := by
        rw [← read, ← equal]
        congr 1
        exact same.symm
      unfold decided at other
      simp only [present, keyed, ↓reduceIte] at other
      cases other

/-- The vector above every level a layout reads holds, at each entry whose
reference sits at or beneath the level, that reference's scaled value. -/
theorem rows_scaled (layout : Layout) (roots : Array Nat)
    (reads : layout.Reads diagram order roots) (valid : diagram.Valid order) (nodup : order.Nodup) :
    (keys : List Nat) → (level : Nat) → level ≤ order.length → order.drop level = keys →
      ∀ slot, slot < layout.width →
      level ≤ diagram.position order (layout.label level slot) →
      rows laws weights payoff layout level keys slot =
        scaled laws weights payoff diagram order level (layout.label level slot)
  | [], level, inside, dropped, slot, within, live => by
      have last : level = order.length :=
        Nat.le_antisymm inside (List.drop_eq_nil_iff.mp dropped)
      subst last
      have empty : scaled laws weights payoff diagram order order.length
            (layout.label order.length slot) =
          value laws weights payoff diagram order (layout.label order.length slot) := by
        unfold scaled
        rw [dropped, List.take_nil, List.map_nil, laws.multiplicative.listProduct_nil]
        exact laws.multiplicative.one_mul _
      rw [empty]
      change start payoff slot = _
      cases reads.base slot within with
      | inl terminal =>
          rw [terminal]
          unfold start
          split
          · exact (value_false laws weights payoff diagram order).symm
          · exact (value_true laws weights payoff diagram order).symm
      | inr node =>
          obtain ⟨found, present⟩ := Option.isSome_iff_exists.mp node.2
          have member := (diagram.valid_node valid present).1
          have position : diagram.position order (layout.label order.length slot) =
              order.idxOf found.key := by
            simp only [Diagram.position, present]
          rw [position] at live
          exact absurd (List.idxOf_lt_length_of_mem member) (Nat.not_lt.mpr live)
  | key :: rest, level, inside, dropped, slot, within, live => by
      have found : order[level]? = some key := by
        rw [← List.head?_drop, dropped]
        rfl
      have beneath : order.drop (level + 1) = rest := by
        rw [← List.drop_drop, dropped]
        rfl
      have below : level + 1 ≤ order.length :=
        (List.getElem?_eq_some_iff.mp found).1
      obtain ⟨lowIn, highIn, reading⟩ := reads.step level key found slot within
      have indexed := idxOf_level order nodup level key found
      change laws.additive.add
          (laws.multiplicative.mul (weights key).1
            (rows laws weights payoff layout (level + 1) rest (layout.lowAt level slot)))
          (laws.multiplicative.mul (weights key).2
            (rows laws weights payoff layout (level + 1) rest (layout.highAt level slot))) = _
      cases chosen : decided diagram key (layout.label level slot) with
      | some node =>
          rw [chosen] at reading
          obtain ⟨present, keyed⟩ := decided_some diagram chosen
          obtain ⟨member, _, _, _, lowAfter, highAfter⟩ := diagram.valid_node valid present
          have lowLive := diagram.position_after order node.key member node.low lowAfter
          have highLive := diagram.position_after order node.key member node.high highAfter
          rw [keyed, indexed] at lowLive highLive
          rw [rows_scaled layout roots reads valid nodup rest (level + 1) below beneath _ lowIn
              (by rw [reading.1]; exact lowLive),
            rows_scaled layout roots reads valid nodup rest (level + 1) below beneath _ highIn
              (by rw [reading.2]; exact highLive),
            reading.1, reading.2]
          have here : diagram.position order (layout.label level slot) = level := by
            simp only [Diagram.position, present, keyed, indexed]
          unfold scaled
          rw [here, Nat.sub_self, List.take_zero, List.map_nil,
            laws.multiplicative.listProduct_nil, laws.multiplicative.one_mul,
            value_node laws weights payoff diagram order valid _ node present, keyed, indexed]
          rfl
      | none =>
          rw [chosen] at reading
          have deeper := position_beneath diagram order valid level key _ found chosen live
          rw [rows_scaled layout roots reads valid nodup rest (level + 1) below beneath _ lowIn
              (by rw [reading.1]; exact deeper),
            rows_scaled layout roots reads valid nodup rest (level + 1) below beneath _ highIn
              (by rw [reading.2]; exact deeper),
            reading.1, reading.2, ← laws.add_mul]
          unfold scaled
          obtain ⟨gap, equal⟩ := Nat.exists_eq_add_of_le deeper
          have above : diagram.position order (layout.label level slot) - level = gap + 1 := by
            omega
          have under : diagram.position order (layout.label level slot) - (level + 1) = gap := by
            omega
          rw [above, under, dropped, beneath, List.take_succ_cons, List.map_cons,
            laws.multiplicative.listProduct_cons, laws.multiplicative.mul_assoc]

/-- The vector above level zero holds the diagram's count at every root. -/
@[trust_claim] theorem rows_root (layout : Layout) (roots : Array Nat)
    (reads : layout.Reads diagram order roots) (valid : diagram.Valid order) (nodup : order.Nodup)
    (index : Nat) (bound : index < roots.size) :
    rows laws weights payoff layout 0 order (layout.rootAt index) =
      diagram.countAt laws order weights payoff (roots.getD index 0) := by
  obtain ⟨within, placed⟩ := reads.root index bound
  rw [rows_scaled laws weights payoff diagram order layout roots reads valid nodup order 0
    (Nat.zero_le _) rfl _ within (Nat.zero_le _), placed]
  rfl

end Count

/-! ### Deciding a layout -/

instance (layout : Layout) (diagram : Diagram) (key level slot : Nat) :
    Decidable (layout.Step diagram key level slot) := by
  unfold Step
  split <;> infer_instance

/-- Whether a layout reads a diagram's counts at some roots. -/
def valid (layout : Layout) (diagram : Diagram) (order : List Nat) (roots : Array Nat) : Bool :=
  ((List.range layout.width).all fun slot =>
      decide (layout.label order.length slot = (if slot = 0 then 0 else 1) ∨
        (slot ≠ 0 ∧ (diagram.node? (layout.label order.length slot)).isSome = true))) &&
    ((List.range order.length).all fun level =>
      match order[level]? with
      | some key => (List.range layout.width).all fun slot =>
          decide (layout.Step diagram key level slot)
      | none => true) &&
    ((List.range roots.size).all fun index =>
      decide (layout.rootAt index < layout.width ∧
        layout.label 0 (layout.rootAt index) = roots.getD index 0))

theorem valid_reads {layout : Layout} {diagram : Diagram} {order : List Nat} {roots : Array Nat}
    (accepted : layout.valid diagram order roots = true) : layout.Reads diagram order roots := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    at accepted
  obtain ⟨⟨base, step⟩, root⟩ := accepted
  refine ⟨base, fun level key found slot within => ?_, root⟩
  have checked := step level (List.getElem?_eq_some_iff.mp found).1
  rw [found] at checked
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at checked
  exact checked slot within

/-! ### The dense layout -/

/-- One entry for every reference at every level: an entry reads its node's
children at the level that decides it, and itself at every other. -/
def dense (diagram : Diagram) (order : List Nat) (roots : Array Nat) : Layout :=
  let width := diagram.nodes.size + 2
  let side (pick : Node → Nat) : Array (Array Nat) :=
    (order.map fun key =>
      (Array.range width).map fun reference =>
        match decided diagram key reference with
        | some node => pick node
        | none => reference).toArray
  { width
    references := Array.replicate (order.length + 1) (Array.range width)
    low := side (·.low)
    high := side (·.high)
    roots }

theorem dense_label (diagram : Diagram) (order : List Nat) (roots : Array Nat) (level slot : Nat)
    (inside : level ≤ order.length) (within : slot < diagram.nodes.size + 2) :
    (dense diagram order roots).label level slot = slot := by
  have level' : level < order.length + 1 := by omega
  simp only [label, entry, dense, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, level',
    ↓reduceIte, Option.getD_some, Array.getElem?_range, within]

theorem dense_side (diagram : Diagram) (order : List Nat) (pick : Node → Nat) (level key slot : Nat)
    (found : order[level]? = some key) (within : slot < diagram.nodes.size + 2) :
    entry (order.map fun key =>
        (Array.range (diagram.nodes.size + 2)).map fun reference =>
          match decided diagram key reference with
          | some node => pick node
          | none => reference).toArray level slot =
      match decided diagram key slot with
      | some node => pick node
      | none => slot := by
  simp only [entry, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, found,
    Option.map_some, Option.getD_some, Array.getElem?_map, Array.getElem?_range, within,
    ↓reduceIte]

/-- The dense layout reads every valid diagram at roots inside it. -/
@[trust_claim] theorem dense_reads (diagram : Diagram) (order : List Nat) (roots : Array Nat)
    (valid : diagram.Valid order)
    (rooted : ∀ index, index < roots.size → roots.getD index 0 < diagram.nodes.size + 2) :
    (dense diagram order roots).Reads diagram order roots where
  base slot within := by
    have within : slot < diagram.nodes.size + 2 := within
    rw [dense_label diagram order roots order.length slot (Nat.le_refl _) within]
    match slot, within with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inl rfl
    | index + 2, within =>
        refine .inr ⟨by omega, ?_⟩
        change (diagram.nodes[index]?).isSome = true
        rw [Array.getElem?_eq_getElem (by omega)]
        rfl
  step level key found slot within := by
    have within : slot < diagram.nodes.size + 2 := within
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have low : (dense diagram order roots).lowAt level slot = _ :=
      dense_side diagram order (·.low) level key slot found within
    have high : (dense diagram order roots).highAt level slot = _ :=
      dense_side diagram order (·.high) level key slot found within
    unfold Step
    rw [dense_label diagram order roots level slot (Nat.le_of_lt inside) within, low, high]
    cases chosen : decided diagram key slot with
    | some node =>
        obtain ⟨present, _⟩ := decided_some diagram chosen
        obtain ⟨_, lowBelow, highBelow, _⟩ := diagram.valid_node valid present
        have lowIn : node.low < diagram.nodes.size + 2 := Nat.lt_trans lowBelow within
        have highIn : node.high < diagram.nodes.size + 2 := Nat.lt_trans highBelow within
        exact ⟨lowIn, highIn, dense_label diagram order roots (level + 1) _ inside lowIn,
          dense_label diagram order roots (level + 1) _ inside highIn⟩
    | none =>
        exact ⟨within, within, dense_label diagram order roots (level + 1) _ inside within,
          dense_label diagram order roots (level + 1) _ inside within⟩
  root index bound :=
    ⟨rooted index bound,
      dense_label diagram order roots 0 _ (Nat.zero_le _) (rooted index bound)⟩

/-- A planned layout where it reads the diagram, and the dense one otherwise. -/
def checked (planned : Layout) (diagram : Diagram) (order : List Nat) (roots : Array Nat) :
    Layout :=
  if planned.valid diagram order roots && decide (0 < planned.width) then planned
  else dense diagram order roots

/-- Whatever was planned, the checked layout reads a valid diagram. -/
@[trust_claim] theorem checked_reads (planned : Layout) (diagram : Diagram) (order : List Nat)
    (roots : Array Nat) (valid : diagram.Valid order)
    (rooted : ∀ index, index < roots.size → roots.getD index 0 < diagram.nodes.size + 2) :
    (checked planned diagram order roots).Reads diagram order roots := by
  unfold checked
  split
  · rename_i accepted
    exact valid_reads (Bool.and_eq_true_iff.mp accepted).1
  · exact dense_reads diagram order roots valid rooted

/-- The checked layout has an entry. -/
@[trust_claim] theorem checked_wide (planned : Layout) (diagram : Diagram) (order : List Nat)
    (roots : Array Nat) : 0 < (checked planned diagram order roots).width := by
  unfold checked
  split
  · rename_i accepted
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  · exact Nat.succ_pos _

/-! ### Planning a layout

`plan` carries each reference only at the levels between a reader and the
level that decides it. Nothing is proved of it: `checked` decides whether its
result is used. -/

def hold (row : Array Nat) (reference : Nat) : Array Nat :=
  if row.contains reference then row else row.push reference

def place (row : Array Nat) (reference : Nat) : Nat :=
  (row.idxOf? reference).getD 0

/-- The references the row beneath a level needs: both children of each entry
the level decides, and every other entry itself. -/
def beneath (diagram : Diagram) (key : Nat) (row : Array Nat) : Array Nat :=
  row.foldl (init := #[0, 1]) fun next reference =>
    match decided diagram key reference with
    | some node => hold (hold next node.low) node.high
    | none => hold next reference

def plan (diagram : Diagram) (order : List Nat) (roots : Array Nat) : Layout :=
  let keys := order.toArray
  let rows := keys.foldl (init := #[roots.foldl hold #[0, 1]]) fun rows key =>
    rows.push (beneath diagram key (rows.back?.getD #[]))
  let width := rows.foldl (fun most row => max most row.size) 0
  let references := rows.map fun row => row ++ Array.replicate (width - row.size) 1
  let table (side : Node → Nat) : Array (Array Nat) :=
    (Array.range keys.size).map fun level =>
      let next := references.getD (level + 1) #[]
      (references.getD level #[]).map fun reference =>
        match decided diagram (keys.getD level 0) reference with
        | some node => place next (side node)
        | none => place next reference
  { width, references, low := table (·.low), high := table (·.high),
    roots := roots.map (place (references.getD 0 #[])) }

/-- The layout a count is delivered over. -/
def ofCompilation (compilation : Compilation) (roots : Array Nat) : Layout :=
  checked (plan compilation.diagram compilation.order roots) compilation.diagram compilation.order
    roots

@[trust_claim] theorem ofCompilation_wide (compilation : Compilation) (roots : Array Nat) :
    0 < (ofCompilation compilation roots).width :=
  checked_wide _ _ _ _

end Layout

end RePPL.Inference.Circuits.Discrete

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
