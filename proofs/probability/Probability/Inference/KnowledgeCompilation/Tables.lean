module

public import Probability.Inference.KnowledgeCompilation.Certificate

namespace Probability.Inference.KnowledgeCompilation
@[expose] public section

/-- `left ⩓ right` is `left && right` as the Boolean recursor applied to `left`. The kernel
reduces a recursor at a constructor in one step, where it reaches `&&` through the function, its
matcher and `Bool.casesOn`, with a substitution at each. The checks below are reduced for every
entry of a certificate, tens of connectives an entry, so they are stated in this form.
`rec_and` gives the Boolean reading back to a proof. -/
local notation:35 left:35 " ⩓ " right:36 => @Bool.rec (fun _ => Bool) false right left

/-- `left ⩔ right` is `left || right` as the Boolean recursor applied to `left`. -/
local notation:30 left:30 " ⩔ " right:31 => @Bool.rec (fun _ => Bool) right true left

theorem rec_and (left right : Bool) : (left ⩓ right) = (left && right) := by
  cases left <;> rfl

theorem rec_or (left right : Bool) : (left ⩔ right) = (left || right) := by
  cases left <;> rfl

theorem rec_not (value : Bool) : @Bool.rec (fun _ => Bool) true false value = !value := by
  cases value <;> rfl

theorem rec_pick (test : Bool) (whenTrue whenFalse : Nat) :
    @Bool.rec (fun _ => Nat) whenFalse whenTrue test = bif test then whenTrue else whenFalse := by
  cases test <;> rfl

/-- A test holds at every index below a bound. The recursor consumes a literal bound directly,
so kernel reduction spends a fixed number of steps per index. -/
noncomputable def allBelow (test : Nat → Bool) (size : Nat) : Bool :=
  Nat.rec true (fun index rest => test index ⩓ rest) size

theorem allBelow_spec {test : Nat → Bool} {size : Nat} (accepted : allBelow test size = true)
    (index : Nat) (bound : index < size) : test index = true := by
  induction size with
  | zero => omega
  | succ size ih =>
      have step : allBelow test (size + 1) = (test size && allBelow test size) :=
        rec_and (test size) (allBelow test size)
      rw [step, Bool.and_eq_true] at accepted
      by_cases last : index = size
      · exact last ▸ accepted.1
      · exact ih accepted.2 (by omega)

/-- A test holds at `count` indices from `low`. A caller reduces one such block per theorem, so
the kernel's reduction caches start empty for each and stay small. -/
noncomputable def allBetween (test : Nat → Bool) (low count : Nat) : Bool :=
  Nat.rec true (fun index rest => test (Nat.add low index) ⩓ rest) count

theorem allBelow_zero (test : Nat → Bool) : allBelow test 0 = true :=
  rfl

/-- A block that starts where the checked indices end extends them. -/
theorem allBelow_extend {test : Nat → Bool} {low count : Nat}
    (below : allBelow test low = true) (block : allBetween test low count = true) :
    allBelow test (low + count) = true := by
  induction count with
  | zero => exact below
  | succ count ih =>
      have here : allBetween test low (count + 1) =
          (test (low + count) && allBetween test low count) :=
        rec_and (test (low + count)) (allBetween test low count)
      have next : allBelow test (low + (count + 1)) =
          (test (low + count) && allBelow test (low + count)) :=
        rec_and (test (low + count)) (allBelow test (low + count))
      rw [here, Bool.and_eq_true] at block
      rw [next, Bool.and_eq_true]
      exact ⟨block.1, ih block.2⟩

/-- Two adjacent blocks are one block. -/
theorem allBetween_append {test : Nat → Bool} {low first second : Nat}
    (left : allBetween test low first = true)
    (right : allBetween test (low + first) second = true) :
    allBetween test low (first + second) = true := by
  induction second with
  | zero => exact left
  | succ second ih =>
      have here : allBetween test (low + first) (second + 1) =
          (test (low + first + second) && allBetween test (low + first) second) :=
        rec_and (test (low + first + second)) (allBetween test (low + first) second)
      have next : allBetween test low (first + (second + 1)) =
          (test (low + (first + second)) && allBetween test low (first + second)) :=
        rec_and (test (low + (first + second))) (allBetween test low (first + second))
      rw [here, Bool.and_eq_true] at right
      rw [next, Bool.and_eq_true, ← Nat.add_assoc]
      exact ⟨right.1, ih right.2⟩

/-- A block from zero is every index below its count. -/
theorem allBelow_of_allBetween {test : Nat → Bool} {size : Nat}
    (block : allBetween test 0 size = true) : allBelow test size = true := by
  have extended := allBelow_extend (allBelow_zero test) block
  rwa [Nat.zero_add] at extended

def Node.same (left right : Node) : Bool :=
  Nat.beq left.key right.key && Nat.beq left.low right.low && Nat.beq left.high right.high

theorem Node.eq_of_same {left right : Node} (same : left.same right = true) : left = right := by
  cases left
  cases right
  simp only [Node.same, Bool.and_eq_true, Nat.beq_eq] at same
  simp only [Node.mk.injEq]
  exact ⟨same.1.1, same.1.2, same.2⟩

noncomputable def Statement.same (left right : Statement) : Bool :=
  Nat.beq left.condition right.condition ⩓ Nat.beq left.whenTrue right.whenTrue ⩓
    Nat.beq left.whenFalse right.whenFalse ⩓ Nat.beq left.result right.result

theorem Statement.eq_of_same {left right : Statement} (same : left.same right = true) :
    left = right := by
  cases left
  cases right
  simp only [Statement.same, rec_and, Bool.and_eq_true, Nat.beq_eq] at same
  simp only [Statement.mk.injEq]
  exact ⟨same.1.1.1, same.1.1.2, same.1.2, same.2⟩

/-- A compilation presented as lookup functions with their sizes. The functions are untrusted:
the compilation is read off them, so no separate copy has to agree with them. -/
structure Tables where
  variables : Nat
  nodes : Nat
  claims : Nat
  operations : Nat
  order : Nat → Nat
  position : Nat → Nat
  node : Nat → Node
  claim : Nat → Claim
  root : Nat → Nat
  step : Nat → Nat

/-- The compilation a set of tables denotes. -/
def Tables.compilation (tables : Tables) : Compilation where
  order := (List.range tables.variables).map tables.order
  diagram := ⟨(Array.range tables.nodes).map tables.node⟩
  roots := (Array.range tables.operations).map tables.root
  claims := (Array.range tables.claims).map tables.claim
  steps := (Array.range tables.operations).map tables.step

theorem tabled_getElem? {α : Type} (entry : Nat → α) (size index : Nat) :
    ((Array.range size).map entry)[index]? =
      if index < size then some (entry index) else none := by
  by_cases bound : index < size <;> simp [bound]

/-- A reference names a stored node. -/
noncomputable def Tables.found (tables : Tables) (reference : Nat) : Bool :=
  Nat.ble 2 reference ⩓ Nat.blt (Nat.sub reference 2) tables.nodes

theorem Tables.node?_eq (tables : Tables) (reference : Nat) :
    tables.compilation.diagram.node? reference =
      if tables.found reference = true then some (tables.node (reference - 2)) else none := by
  match reference with
  | 0 => simp [Diagram.node?, found, Nat.ble]
  | 1 => simp [Diagram.node?, found, Nat.ble]
  | index + 2 =>
      simp only [Diagram.node?, compilation, tabled_getElem?, found, rec_and, Nat.sub_eq,
        Nat.add_sub_cancel, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
      by_cases bound : index < tables.nodes <;> simp [bound]

noncomputable def Tables.cofactor (tables : Tables) (reference key : Nat) (branch : Bool) : Nat :=
  let node := tables.node (Nat.sub reference 2)
  @Bool.rec (fun _ => Nat) reference (@Bool.rec (fun _ => Nat) node.low node.high branch)
    (tables.found reference ⩓ Nat.beq node.key key ⩓ Nat.blt node.low reference ⩓
      Nat.blt node.high reference)

theorem Tables.cofactor_eq (tables : Tables) (reference key : Nat) (branch : Bool) :
    tables.cofactor reference key branch =
      tables.compilation.diagram.cofactor reference key branch := by
  simp only [Tables.cofactor, rec_pick, rec_and, Diagram.cofactor, Diagram.cofactorWith,
    tables.node?_eq, Nat.sub_eq]
  by_cases found : tables.found reference = true
  · simp only [found, ite_true, Bool.true_and, cond_eq_ite, Bool.and_eq_true, Nat.beq_eq,
      Nat.blt_eq, and_assoc]
  · simp [Bool.eq_false_iff.mpr found]

noncomputable def Tables.cofactorStatement (tables : Tables) (statement : Statement) (key : Nat)
    (branch : Bool) : Statement where
  condition := tables.cofactor statement.condition key branch
  whenTrue := tables.cofactor statement.whenTrue key branch
  whenFalse := tables.cofactor statement.whenFalse key branch
  result := tables.cofactor statement.result key branch

theorem Tables.cofactorStatement_eq (tables : Tables) (statement : Statement) (key : Nat)
    (branch : Bool) :
    tables.cofactorStatement statement key branch =
      statement.cofactor tables.compilation.diagram key branch := by
  simp only [Tables.cofactorStatement, Statement.cofactor, Statement.cofactorWith, Tables.cofactor_eq]

/-- The order and its inverse agree at one index, read once as a position and once as a key. -/
noncomputable def Tables.orderValid (tables : Tables) (index : Nat) : Bool :=
  Nat.blt (tables.order index) tables.variables ⩓
    Nat.beq (tables.position (tables.order index)) index ⩓
    Nat.blt (tables.position index) tables.variables ⩓
    Nat.beq (tables.order (tables.position index)) index

noncomputable def Tables.after (tables : Tables) (place reference : Nat) : Bool :=
  Nat.ble reference 1 ⩔ Nat.blt place (tables.position (tables.node (Nat.sub reference 2)).key)

noncomputable def Tables.nodeValid (tables : Tables) (index : Nat) : Bool :=
  let node := tables.node index
  let place := tables.position node.key
  Nat.blt node.key tables.variables ⩓ Nat.blt node.low (index + 2) ⩓
    Nat.blt node.high (index + 2) ⩓
    @Bool.rec (fun _ => Bool) true false (Nat.beq node.low node.high) ⩓
    tables.after place node.low ⩓ tables.after place node.high

/-- `low` and `high` are the two cofactors of `reference` at `key`. It is
`Nat.beq low (tables.cofactor reference key false) && Nat.beq high (tables.cofactor reference key true)`
with the test of `cofactor` evaluated once for the two branches: the kernel pays for every
unfolding of a definition by substituting its body, and a claim has four references. -/
noncomputable def Tables.splits (tables : Tables) (key reference low high : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (Nat.beq low reference ⩓ Nat.beq high reference)
    (Nat.beq low (tables.node (Nat.sub reference 2)).low ⩓
      Nat.beq high (tables.node (Nat.sub reference 2)).high)
    (tables.found reference ⩓ Nat.beq (tables.node (Nat.sub reference 2)).key key ⩓
      Nat.blt (tables.node (Nat.sub reference 2)).low reference ⩓
      Nat.blt (tables.node (Nat.sub reference 2)).high reference)

theorem Tables.splits_eq (tables : Tables) (key reference low high : Nat) :
    tables.splits key reference low high =
      (Nat.beq low (tables.cofactor reference key false) &&
        Nat.beq high (tables.cofactor reference key true)) := by
  simp only [Tables.splits, Tables.cofactor]
  generalize (tables.found reference ⩓ Nat.beq (tables.node (Nat.sub reference 2)).key key ⩓
      Nat.blt (tables.node (Nat.sub reference 2)).low reference ⩓
      Nat.blt (tables.node (Nat.sub reference 2)).high reference) = test
  cases test <;> exact rec_and _ _

/-- The rule's cases are the recursor's, a terminal claim first, for the reason `⩓` is. A split
claim's two premises are its statement's cofactors, compared a reference at a time. The claim is
written out where it is read and not bound by a `let`, which the kernel would substitute through
the whole test before it reduced any of it. -/
noncomputable def Tables.claimValid (tables : Tables) (index : Nat) : Bool :=
  @Rule.rec (fun _ => Bool)
    ((Nat.beq (tables.claim index).condition 0 ⩓
        Nat.beq (tables.claim index).result (tables.claim index).whenFalse) ⩔
      (Nat.beq (tables.claim index).condition 1 ⩓
        Nat.beq (tables.claim index).result (tables.claim index).whenTrue) ⩔
      (Nat.beq (tables.claim index).whenTrue (tables.claim index).whenFalse ⩓
        Nat.beq (tables.claim index).result (tables.claim index).whenTrue) ⩔
      (Nat.beq (tables.claim index).result (tables.claim index).condition ⩓
        (Nat.beq (tables.claim index).whenTrue 1 ⩔
          Nat.beq (tables.claim index).whenTrue (tables.claim index).condition) ⩓
        (Nat.beq (tables.claim index).whenFalse 0 ⩔
          Nat.beq (tables.claim index).whenFalse (tables.claim index).condition)))
    (fun key low high =>
      Nat.blt low index ⩓ Nat.blt high index ⩓
        tables.splits key (tables.claim index).condition (tables.claim low).condition
          (tables.claim high).condition ⩓
        tables.splits key (tables.claim index).whenTrue (tables.claim low).whenTrue
          (tables.claim high).whenTrue ⩓
        tables.splits key (tables.claim index).whenFalse (tables.claim low).whenFalse
          (tables.claim high).whenFalse ⩓
        tables.splits key (tables.claim index).result (tables.claim low).result
          (tables.claim high).result)
    (tables.claim index).rule

def Tables.rootValid (tables : Tables) (index : Nat) : Bool :=
  Nat.blt (tables.root index) (tables.nodes + 2)

/-- One source operation is closed, acyclic and linked to its root. -/
noncomputable def Tables.linked (tables : Tables) (variables index : Nat) : Operation → Bool
  | .falsity => Nat.beq (tables.root index) 0
  | .truth => Nat.beq (tables.root index) 1
  | .variable key =>
      Nat.blt key variables && tables.found (tables.root index) &&
        (tables.node (Nat.sub (tables.root index) 2)).same ⟨key, 0, 1⟩
  | .ite condition whenTrue whenFalse =>
      Nat.blt condition index && Nat.blt whenTrue index && Nat.blt whenFalse index &&
        Nat.blt (tables.step index) tables.claims &&
        (tables.claim (tables.step index)).toStatement.same
          ⟨tables.root condition, tables.root whenTrue, tables.root whenFalse, tables.root index⟩

/-- The source walk: the sizes agree, the output is an operation, and every operation is closed,
acyclic and linked to its root. -/
noncomputable def Tables.sourceValid (tables : Tables) (source : Circuit) : Bool :=
  Nat.beq tables.variables source.variables &&
    Nat.blt source.root tables.operations &&
    allFrom (tables.linked source.variables) tables.operations source.operations.toList 0

/-- The source walk at a source that may be absent: false where it is, and the walk over
`circuit` of what was found where it is present. One evaluation of `found` so decides both that
it is present and that the tables are linked to its circuit. -/
noncomputable def Tables.sourceValidAt.{u} {α : Type u} (tables : Tables) (circuit : α → Circuit)
    (found : Option α) : Bool :=
  @Option.rec α (fun _ => Bool) false (fun value => tables.sourceValid (circuit value)) found

theorem Tables.sourceValidAt_isSome.{u} {α : Type u} {tables : Tables} {circuit : α → Circuit}
    {found : Option α} (valid : tables.sourceValidAt circuit found = true) :
    found.isSome = true := by
  cases found with
  | none => exact Bool.noConfusion valid
  | some _ => rfl

theorem Tables.sourceValidAt_get.{u} {α : Type u} {tables : Tables} {circuit : α → Circuit}
    {found : Option α} (valid : tables.sourceValidAt circuit found = true)
    (present : found.isSome = true) :
    tables.sourceValid (circuit (found.get present)) = true := by
  cases found with
  | none => exact Bool.noConfusion present
  | some _ => exact valid

/-- The whole check. Every table is read a bounded number of times per entry, and the source
operations are walked once. -/
noncomputable def Tables.check (tables : Tables) (source : Circuit) : Bool :=
  tables.sourceValid source &&
    allBelow tables.orderValid tables.variables &&
    allBelow tables.nodeValid tables.nodes &&
    allBelow tables.rootValid tables.operations &&
    allBelow tables.claimValid tables.claims

section Sound

variable {tables : Tables}

theorem Tables.order_facts (ordered : allBelow tables.orderValid tables.variables = true)
    (index : Nat) (bound : index < tables.variables) :
    tables.order index < tables.variables ∧ tables.position (tables.order index) = index ∧
      tables.position index < tables.variables ∧ tables.order (tables.position index) = index := by
  have accepted := allBelow_spec ordered index bound
  simp only [Tables.orderValid, rec_and, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at accepted
  exact ⟨accepted.1.1.1, accepted.1.1.2, accepted.1.2, accepted.2⟩

theorem Tables.order_nodup (ordered : allBelow tables.orderValid tables.variables = true) :
    tables.compilation.order.Nodup := by
  change ((List.range tables.variables).map tables.order).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := tables.variables))
  intro left right leftMember rightMember distinct same
  have leftBound := List.mem_range.mp leftMember
  have rightBound := List.mem_range.mp rightMember
  have leftBack := (tables.order_facts ordered left leftBound).2.1
  have rightBack := (tables.order_facts ordered right rightBound).2.1
  exact distinct (by rw [← leftBack, ← rightBack, same])

theorem Tables.order_mem (ordered : allBelow tables.orderValid tables.variables = true)
    (key : Nat) : key ∈ tables.compilation.order ↔ key < tables.variables := by
  change key ∈ (List.range tables.variables).map tables.order ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨index, member, rfl⟩
    exact (tables.order_facts ordered index (List.mem_range.mp member)).1
  · intro bound
    have facts := tables.order_facts ordered key bound
    exact ⟨tables.position key, List.mem_range.mpr facts.2.2.1, facts.2.2.2⟩

theorem Tables.order_perm (ordered : allBelow tables.orderValid tables.variables = true) :
    tables.compilation.order.isPerm (List.range tables.variables) = true := by
  rw [List.isPerm_iff, List.perm_ext_iff_of_nodup (tables.order_nodup ordered) List.nodup_range]
  intro key
  rw [tables.order_mem ordered, List.mem_range]

theorem Tables.order_idxOf (ordered : allBelow tables.orderValid tables.variables = true)
    (key : Nat) (bound : key < tables.variables) :
    tables.compilation.order.idxOf key = tables.position key := by
  have facts := tables.order_facts ordered key bound
  have inside : tables.position key < tables.compilation.order.length := by
    simpa [Tables.compilation] using facts.2.2.1
  have entry : tables.compilation.order[tables.position key] = key := by
    simpa [Tables.compilation] using facts.2.2.2
  have located := (tables.order_nodup ordered).idxOf_getElem (tables.position key) inside
  rwa [entry] at located

theorem Tables.node_facts (ordered : allBelow tables.orderValid tables.variables = true)
    (checked : allBelow tables.nodeValid tables.nodes = true)
    (index : Nat) (bound : index < tables.nodes) :
    (tables.node index).key ∈ tables.compilation.order ∧
      (tables.node index).low < index + 2 ∧ (tables.node index).high < index + 2 ∧
      (tables.node index).low ≠ (tables.node index).high ∧
      tables.compilation.diagram.After tables.compilation.order (tables.node index).key
        (tables.node index).low ∧
      tables.compilation.diagram.After tables.compilation.order (tables.node index).key
        (tables.node index).high := by
  have keyBound : ∀ other, other < tables.nodes → (tables.node other).key < tables.variables := by
    intro other otherBound
    have accepted := allBelow_spec checked other otherBound
    simp only [Tables.nodeValid, rec_and, Bool.and_eq_true, Nat.blt_eq] at accepted
    exact accepted.1.1.1.1.1
  have accepted := allBelow_spec checked index bound
  simp only [Tables.nodeValid, rec_and, rec_not, Bool.and_eq_true, Nat.blt_eq,
    Bool.not_eq_true'] at accepted
  obtain ⟨⟨⟨⟨⟨key, low⟩, high⟩, differ⟩, lowAfter⟩, highAfter⟩ := accepted
  have distinct : (tables.node index).low ≠ (tables.node index).high := by
    intro same
    rw [same, Nat.beq_refl] at differ
    cases differ
  have after : ∀ reference, reference < index + 2 →
      tables.after (tables.position (tables.node index).key) reference = true →
      tables.compilation.diagram.After tables.compilation.order (tables.node index).key
        reference := by
    intro reference before later
    simp only [Diagram.After, tables.node?_eq]
    by_cases found : tables.found reference = true
    · simp only [found, ite_true]
      simp only [Tables.found, rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
        Nat.sub_eq] at found
      have child := keyBound (reference - 2) found.2
      rw [tables.order_idxOf ordered _ key, tables.order_idxOf ordered _ child]
      simp only [Tables.after, rec_or, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
        Nat.sub_eq] at later
      rcases later with terminal | later
      · omega
      · exact later
    · simp only [found]
      trivial
  exact ⟨(tables.order_mem ordered _).mpr key, low, high, distinct, after _ low lowAfter,
    after _ high highAfter⟩

theorem Tables.claim_getD (index : Nat) (bound : index < tables.claims) :
    tables.compilation.claims[index]?.getD default = tables.claim index := by
  simp [Tables.compilation, bound]

theorem Tables.claim_facts (checked : allBelow tables.claimValid tables.claims = true)
    (index : Nat) (bound : index < tables.claims) :
    (tables.claim index).rule.Valid tables.compilation.diagram tables.compilation.claims index
      (tables.claim index).toStatement := by
  have accepted := allBelow_spec checked index bound
  simp only [Tables.claimValid] at accepted
  cases rule : (tables.claim index).rule with
  | terminal =>
      simp only [rule, rec_and, rec_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at accepted
      simpa only [Rule.Valid, Rule.ValidWith, or_assoc, and_assoc] using accepted
  | split key low high =>
      simp only [rule, rec_and, Tables.splits_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
        at accepted
      obtain ⟨⟨⟨⟨⟨lowBefore, highBefore⟩, condition⟩, whenTrue⟩, whenFalse⟩, result⟩ := accepted
      refine ⟨lowBefore, highBefore, ?_, ?_⟩
      · change (tables.compilation.claims[low]?.getD default).toStatement =
          (tables.claim index).toStatement.cofactor tables.compilation.diagram key false
        rw [tables.claim_getD low (by omega), ← tables.cofactorStatement_eq]
        cases lowStatement : (tables.claim low).toStatement
        simp only [lowStatement] at condition whenTrue whenFalse result
        simp only [Tables.cofactorStatement, Statement.mk.injEq]
        exact ⟨condition.1, whenTrue.1, whenFalse.1, result.1⟩
      · change (tables.compilation.claims[high]?.getD default).toStatement =
          (tables.claim index).toStatement.cofactor tables.compilation.diagram key true
        rw [tables.claim_getD high (by omega), ← tables.cofactorStatement_eq]
        cases highStatement : (tables.claim high).toStatement
        simp only [highStatement] at condition whenTrue whenFalse result
        simp only [Tables.cofactorStatement, Statement.mk.injEq]
        exact ⟨condition.2, whenTrue.2, whenFalse.2, result.2⟩

theorem Tables.rootAt_eq (index : Nat) (bound : index < tables.operations) :
    tables.compilation.rootAt index = tables.root index := by
  simp [Compilation.rootAt, Tables.compilation, bound]

theorem Tables.linked_facts {variables index : Nat} {operation : Operation}
    (bound : index < tables.operations)
    (accepted : tables.linked variables index operation = true) :
    operation.Valid variables index ∧ tables.compilation.Matches index operation := by
  cases operation with
  | falsity =>
      refine ⟨trivial, ?_⟩
      simpa only [Compilation.Matches, Compilation.Reader.Matches, Compilation.reader, tables.rootAt_eq index bound, Tables.linked,
        Nat.beq_eq] using accepted
  | truth =>
      refine ⟨trivial, ?_⟩
      simpa only [Compilation.Matches, Compilation.Reader.Matches, Compilation.reader, tables.rootAt_eq index bound, Tables.linked,
        Nat.beq_eq] using accepted
  | «variable» key =>
      simp only [Tables.linked, Bool.and_eq_true, Nat.blt_eq] at accepted
      obtain ⟨⟨closed, found⟩, same⟩ := accepted
      refine ⟨closed, ?_⟩
      simp only [Compilation.Matches, Compilation.Reader.Matches, Compilation.reader, tables.rootAt_eq index bound, tables.node?_eq, found,
        ite_true]
      exact congrArg some (Node.eq_of_same same)
  | ite condition whenTrue whenFalse =>
      simp only [Tables.linked, Bool.and_eq_true, Nat.blt_eq] at accepted
      obtain ⟨⟨⟨⟨conditionBefore, trueBefore⟩, falseBefore⟩, stepBound⟩, same⟩ := accepted
      refine ⟨⟨conditionBefore, trueBefore, falseBefore⟩, ?_⟩
      have step : tables.compilation.steps[index]?.getD 0 = tables.step index := by
        simp [Tables.compilation, bound]
      have size : tables.compilation.claims.size = tables.claims := by
        simp [Tables.compilation]
      simp only [Compilation.Matches, Compilation.Reader.Matches, Compilation.reader, step, size]
      refine ⟨stepBound, ?_⟩
      rw [tables.claim_getD _ stepBound]
      simp only [Statement.withRoot, tables.rootAt_eq index bound,
        tables.rootAt_eq condition (by omega), tables.rootAt_eq whenTrue (by omega),
        tables.rootAt_eq whenFalse (by omega)]
      exact Statement.eq_of_same same

/-- The check, from its five parts. Each index part can be assembled from blocks by
`allBelow_extend`. -/
theorem Tables.check_intro {source : Circuit} (linked : tables.sourceValid source = true)
    (ordered : allBelow tables.orderValid tables.variables = true)
    (nodes : allBelow tables.nodeValid tables.nodes = true)
    (roots : allBelow tables.rootValid tables.operations = true)
    (claims : allBelow tables.claimValid tables.claims = true) :
    tables.check source = true := by
  simp only [Tables.check, linked, ordered, nodes, roots, claims, Bool.and_self]

/-- An accepted set of tables denotes a valid compilation of the source. -/
theorem Tables.valid {source : Circuit} (accepted : tables.check source = true) :
    tables.compilation.Valid source := by
  simp only [Tables.check, Tables.sourceValid, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at accepted
  obtain ⟨⟨⟨⟨⟨⟨variables, root⟩, linked⟩, ordered⟩, nodes⟩, roots⟩, claims⟩ := accepted
  obtain ⟨length, each⟩ := allFrom_spec linked
  have operations : source.operations.size = tables.operations := by
    simpa using length
  have operation : ∀ index : Fin source.operations.size,
      source.operations[index].Valid source.variables index ∧
        tables.compilation.Matches index source.operations[index] := by
    intro index
    have here := each index (by simp)
    simp only [Nat.zero_add, Array.getElem_toList] at here
    exact tables.linked_facts (operations ▸ index.isLt) here
  refine ⟨⟨operations ▸ root, fun index => (operation index).1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    fun index => (operation index).2⟩
  · exact variables ▸ tables.order_perm ordered
  · intro index
    have bound : index.val < tables.nodes := by simpa [Tables.compilation] using index.isLt
    have entry : tables.compilation.diagram.nodes[index.val] = tables.node index := by
      simp [Tables.compilation]
    simpa only [Diagram.NodeValid, Fin.getElem_fin, entry] using tables.node_facts ordered nodes index bound
  · simp [Tables.compilation, operations]
  · simp [Tables.compilation, operations]
  · intro index
    have bound : index.val < tables.operations := by simpa [Tables.compilation] using index.isLt
    have entry : tables.compilation.roots[index.val] = tables.root index := by
      simp [Tables.compilation]
    have here := allBelow_spec roots index bound
    simp only [Tables.rootValid, Nat.blt_eq] at here
    have size : tables.compilation.diagram.nodes.size = tables.nodes := by
      simp [Tables.compilation]
    simpa only [Fin.getElem_fin, entry, size] using here
  · intro index
    have bound : index.val < tables.claims := by simpa [Tables.compilation] using index.isLt
    have entry : tables.compilation.claims[index.val] = tables.claim index := by
      simp [Tables.compilation]
    simpa only [Fin.getElem_fin, entry] using tables.claim_facts claims index bound

/-- Kernel reduction of the table check discharges the reference checker. -/
theorem Tables.accepted {source : Circuit} (accepted : tables.check source = true) :
    checkCompilation source tables.compilation = true :=
  decide_eq_true (Tables.valid accepted)

end Sound

end
end Probability.Inference.KnowledgeCompilation
