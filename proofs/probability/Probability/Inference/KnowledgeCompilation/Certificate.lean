module

public import Probability.Inference.KnowledgeCompilation.Diagram

namespace Probability.Inference.KnowledgeCompilation
@[expose] public section

/-- A claimed Boolean if-then-else identity between diagram references. -/
structure Statement where
  condition : Nat
  whenTrue : Nat
  whenFalse : Nat
  result : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Local proof rules contain no assignments or truth tables. -/
inductive Rule where
  | terminal
  | split (key lowClaim highClaim : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One local ITE identity with its finite reconstruction instruction. -/
structure Claim extends Statement where
  rule : Rule
  deriving DecidableEq, Repr, Inhabited

def Statement.cofactorWith (statement : Statement) (readCofactor : Nat → Nat → Bool → Nat)
    (key : Nat) (branch : Bool) : Statement where
  condition := readCofactor statement.condition key branch
  whenTrue := readCofactor statement.whenTrue key branch
  whenFalse := readCofactor statement.whenFalse key branch
  result := readCofactor statement.result key branch

/-- Restrict the four roots to a decision variable. -/
def Statement.cofactor (statement : Statement) (diagram : Diagram) (key : Nat) (branch : Bool) :
    Statement :=
  statement.cofactorWith diagram.cofactor key branch

/-- The semantic obligation quantifies over every possible input assignment. -/
def Statement.Holds (statement : Statement) (diagram : Diagram) : Prop :=
  ∀ assignment : Nat → Bool,
    diagram.eval assignment statement.result =
      if diagram.eval assignment statement.condition then
        diagram.eval assignment statement.whenTrue
      else diagram.eval assignment statement.whenFalse

def Rule.ValidWith (rule : Rule) (prior : Nat → Claim)
    (readCofactor : Nat → Nat → Bool → Nat) (index : Nat) (statement : Statement) : Prop :=
  match rule with
  | .terminal =>
      (statement.condition = 0 ∧ statement.result = statement.whenFalse) ∨
      (statement.condition = 1 ∧ statement.result = statement.whenTrue) ∨
      (statement.whenTrue = statement.whenFalse ∧ statement.result = statement.whenTrue) ∨
      (statement.result = statement.condition ∧
        (statement.whenTrue = 1 ∨ statement.whenTrue = statement.condition) ∧
        (statement.whenFalse = 0 ∨ statement.whenFalse = statement.condition))
  | .split key lowClaim highClaim =>
      lowClaim < index ∧ highClaim < index ∧
      (prior lowClaim).toStatement = statement.cofactorWith readCofactor key false ∧
      (prior highClaim).toStatement = statement.cofactorWith readCofactor key true

instance (rule : Rule) (prior : Nat → Claim) (readCofactor : Nat → Nat → Bool → Nat)
    (index : Nat) (statement : Statement) :
    Decidable (rule.ValidWith prior readCofactor index statement) := by
  cases rule <;> unfold Rule.ValidWith <;> infer_instance

/-- Local terminal identities and earlier cofactor identities are decidable. -/
def Rule.Valid (rule : Rule) (diagram : Diagram) (claims : Array Claim)
    (index : Nat) (statement : Statement) : Prop :=
  rule.ValidWith (fun i => claims[i]?.getD default) diagram.cofactor index statement

instance (rule : Rule) (diagram : Diagram) (claims : Array Claim)
    (index : Nat) (statement : Statement) : Decidable (rule.Valid diagram claims index statement) :=
  decidable_of_iff (rule.ValidWith (Lookup.getD claims default)
      (Diagram.cofactorWith diagram.indexedNode?) index statement) <| by
    have prior : Lookup.getD claims default = fun i => claims[i]?.getD default :=
      funext (Lookup.getD_eq claims default)
    rw [prior, Diagram.indexedNode?_eq]
    rfl

/-- The accepted local rule reconstructs the claimed identity. -/
theorem Rule.sound (rule : Rule) (diagram : Diagram) (claims : Array Claim)
    (index : Nat) (statement : Statement)
    (previous : ∀ prior, prior < index →
      (claims[prior]?.getD default).toStatement.Holds diagram)
    (accepted : rule.Valid diagram claims index statement) : statement.Holds diagram := by
  cases rule with
  | terminal =>
      rcases accepted with ⟨condition, result⟩ | ⟨condition, result⟩ | ⟨same, result⟩ |
        ⟨result, whenTrue, whenFalse⟩
      · intro assignment
        simp [condition, result, Diagram.eval]
      · intro assignment
        simp [condition, result, Diagram.eval]
      · intro assignment
        simp [same, result]
      · intro assignment
        rcases whenTrue with whenTrue | whenTrue <;> rcases whenFalse with whenFalse | whenFalse <;>
          cases value : diagram.eval assignment statement.condition <;>
          simp [result, whenTrue, whenFalse, value, Diagram.eval]
  | split key lowClaim highClaim =>
      rcases accepted with ⟨lowBefore, highBefore, low, high⟩
      have lowHolds := previous lowClaim lowBefore
      have highHolds := previous highClaim highBefore
      rw [low] at lowHolds
      rw [high] at highHolds
      intro assignment
      have selected : (statement.cofactor diagram key (assignment key)).Holds diagram := by
        cases assignment key
        · exact lowHolds
        · exact highHolds
      have equation := selected assignment
      simpa only [Statement.cofactor, Statement.cofactorWith, Diagram.eval_cofactor] using equation

/-- An untrusted compilation carries the graph and the local proof DAG. -/
structure Compilation where
  order : List Nat
  diagram : Diagram
  roots : Array Nat
  claims : Array Claim
  steps : Array Nat
  deriving Repr, Inhabited

/-- Output roots are indexed by source operation, independently of diagram nodes. -/
def Compilation.rootAt (compilation : Compilation) (index : Nat) : Nat :=
  compilation.roots[index]?.getD 0

def Statement.withRoot (readRoot : Nat → Nat)
    (root condition whenTrue whenFalse : Nat) : Statement where
  condition := readRoot condition
  whenTrue := readRoot whenTrue
  whenFalse := readRoot whenFalse
  result := root

structure Compilation.Reader where
  root : Nat → Nat
  node? : Nat → Option Node
  claim : Nat → Claim
  count : Nat

def Compilation.reader (compilation : Compilation) : Compilation.Reader :=
  ⟨compilation.rootAt, compilation.diagram.node?, fun i => compilation.claims[i]?.getD default,
    compilation.claims.size⟩

def Compilation.indexedReader (compilation : Compilation) : Compilation.Reader where
  root := Lookup.getD compilation.roots 0
  node? := compilation.diagram.indexedNode?
  claim := Lookup.getD compilation.claims default
  count := compilation.claims.size

theorem Compilation.indexedReader_eq (compilation : Compilation) :
    compilation.indexedReader = compilation.reader := by
  change Reader.mk (Lookup.getD compilation.roots 0) compilation.diagram.indexedNode?
      (Lookup.getD compilation.claims default) compilation.claims.size = _
  rw [Diagram.indexedNode?_eq]
  unfold reader
  congr 1
  · funext i
    exact Lookup.getD_eq _ _ _
  · funext i
    exact Lookup.getD_eq _ _ _

def Compilation.Reader.Matches (reader : Compilation.Reader) (root step : Nat) : Operation → Prop
  | .falsity => root = 0
  | .truth => root = 1
  | .variable key => reader.node? root = some ⟨key, 0, 1⟩
  | .ite condition whenTrue whenFalse =>
      step < reader.count ∧
        (reader.claim step).toStatement =
          Statement.withRoot reader.root root condition whenTrue whenFalse

instance (reader : Compilation.Reader) (root step : Nat) (operation : Operation) :
    Decidable (reader.Matches root step operation) := by
  cases operation <;> unfold Compilation.Reader.Matches <;> infer_instance

/-- A source operation selects either a canonical root or a checked local claim.
The step index is read only for an ITE operation; every other entry is padding. -/
def Compilation.Matches (compilation : Compilation) (index : Nat) : Operation → Prop :=
  compilation.reader.Matches (compilation.rootAt index) (compilation.steps[index]?.getD 0)

instance (compilation : Compilation) (index : Nat) (operation : Operation) :
    Decidable (compilation.Matches index operation) :=
  inferInstanceAs (Decidable (compilation.reader.Matches _ _ _))

def Compilation.decideLinks (compilation : Compilation) (operations : Array Operation)
    (roots : compilation.roots.size = operations.size)
    (steps : compilation.steps.size = operations.size) :
    Decidable (∀ i : Fin operations.size, compilation.Matches i operations[i]) :=
  let rows := operations.toList.zip (compilation.roots.toList.zip compilation.steps.toList)
  decidable_of_iff (rows.all (fun ⟨op, root, step⟩ =>
      decide (compilation.indexedReader.Matches root step op)) = true) <| by
    rw [indexedReader_eq]
    simp only [List.all_eq_true, decide_eq_true_eq, List.forall_mem_iff_forall_getElem]
    have size : rows.length = operations.size := by simp [rows, roots, steps]
    have entry (i : Nat) (h : i < rows.length) :
        compilation.reader.Matches rows[i].2.1 rows[i].2.2 rows[i].1 =
          compilation.Matches i (getElem operations i (size ▸ h)) := by
      have hroot : i < compilation.roots.size := by omega
      have hstep : i < compilation.steps.size := by omega
      simp only [rows, List.getElem_zip, Array.getElem_toList, Matches, rootAt,
        Array.getElem?_eq_getElem hroot, Array.getElem?_eq_getElem hstep, Option.getD_some]
    constructor
    · intro checked i
      have h : i.val < rows.length := size.symm ▸ i.isLt
      exact entry i h ▸ checked i h
    · intro checked i h
      exact (entry i h).symm ▸ checked ⟨i, size ▸ h⟩

def Compilation.decideLinksByIndex (compilation : Compilation) (operations : Array Operation)
    (_ : compilation.roots.size = operations.size) (_ : compilation.steps.size = operations.size) :
    Decidable (∀ i : Fin operations.size, compilation.Matches i operations[i]) :=
  inferInstance

@[csimp] theorem Compilation.decideLinks_eq : @decideLinks = @decideLinksByIndex := by
  funext compilation operations roots steps
  exact Subsingleton.elim _ _

/-- The finite checker validates both graph structure and source linkage. -/
def Compilation.Valid (compilation : Compilation) (source : Circuit) : Prop :=
  source.Valid ∧ compilation.order.isPerm (List.range source.variables) = true ∧
    compilation.diagram.Valid compilation.order ∧
    compilation.roots.size = source.operations.size ∧
    compilation.steps.size = source.operations.size ∧
    (∀ index : Fin compilation.roots.size,
      compilation.roots[index] < compilation.diagram.nodes.size + 2) ∧
    (∀ index : Fin compilation.claims.size,
      let claim := compilation.claims[index]
      claim.rule.Valid compilation.diagram compilation.claims index claim.toStatement) ∧
    (∀ index : Fin source.operations.size,
      compilation.Matches index source.operations[index])

def checkOrder (order : List Nat) (variables : Nat) : Bool :=
  order.length == variables && go ((1 <<< variables) - 1) order
where
  go (remaining : Nat) : List Nat → Bool
    | [] => remaining == 0
    | key :: rest => remaining.testBit key && go (remaining ^^^ (1 <<< key)) rest

private theorem checkOrder_go_eq (order keys : List Nat) (remaining : Nat)
    (distinct : keys.Nodup) (bits : ∀ key, remaining.testBit key = keys.contains key) :
    checkOrder.go remaining order = order.isPerm keys := by
  induction order generalizing keys remaining with
  | nil =>
    cases keys with
    | nil =>
      have zero : remaining = 0 := Nat.eq_of_testBit_eq (by simpa using bits)
      simp [checkOrder.go, List.isPerm, zero]
    | cons key rest =>
      have nonzero : remaining ≠ 0 := by
        intro zero
        simpa [zero] using bits key
      simp [checkOrder.go, List.isPerm, nonzero]
  | cons key order ih =>
    simp only [checkOrder.go, List.isPerm, bits key]
    by_cases present : key ∈ keys
    · simp only [List.contains_iff_mem.mpr present, Bool.true_and]
      apply ih _ _ (distinct.erase _)
      intro index
      by_cases same : index = key
      · subst index
        simp [Nat.testBit_xor, Nat.one_shiftLeft, bits, present,
          distinct.not_mem_erase]
      · simp [Nat.testBit_xor, Nat.one_shiftLeft, Ne.symm same, bits,
          List.contains_eq_mem, List.mem_erase_of_ne same]
    · simp [present]

theorem checkOrder_eq (order : List Nat) (size : Nat) :
    checkOrder order size = order.isPerm (List.range size) := by
  rw [checkOrder, checkOrder_go_eq order (List.range size) _ List.nodup_range
    (by simp [Nat.one_shiftLeft, List.contains_eq_mem])]
  by_cases length : order.length = size
  · simp [length]
  · have invalid : ¬ order.Perm (List.range size) := fun h => length (by simpa using h.length_eq)
    simp [length, List.isPerm_iff, invalid]

def Compilation.decideWithOrder (compilation : Compilation) (source : Circuit)
    (diagram : compilation.order.Perm (List.range source.variables) →
      Decidable (compilation.diagram.Valid compilation.order)) :
    Decidable (compilation.Valid source) :=
  let order : Decidable (compilation.order.isPerm (List.range source.variables) = true) :=
    decidable_of_iff (checkOrder compilation.order source.variables = true)
      (by rw [checkOrder_eq])
  letI := decideEntries compilation.roots fun _ root => root < compilation.diagram.nodes.size + 2
  letI := decideEntries compilation.claims fun index claim =>
    claim.rule.Valid compilation.diagram compilation.claims index claim.toStatement
  if sizes : compilation.roots.size = source.operations.size ∧
      compilation.steps.size = source.operations.size then
    letI := compilation.decideLinks source.operations sizes.1 sizes.2
    letI : Decidable (compilation.roots.size = source.operations.size) := isTrue sizes.1
    letI : Decidable (compilation.steps.size = source.operations.size) := isTrue sizes.2
    @instDecidableAnd _ _ inferInstance (match order with
      | isFalse invalid => isFalse fun rest => invalid rest.1
      | isTrue checked => @instDecidableAnd _ _ (isTrue checked)
          (@instDecidableAnd _ _ (diagram (List.isPerm_iff.mp checked)) inferInstance))
  else isFalse fun valid => sizes ⟨valid.2.2.2.1, valid.2.2.2.2.1⟩

def Compilation.decideWithDiagram (compilation : Compilation) (source : Circuit)
    (diagram : Decidable (compilation.diagram.Valid compilation.order)) :
    Decidable (compilation.Valid source) :=
  compilation.decideWithOrder source (fun _ => diagram)

instance (compilation : Compilation) (source : Circuit) :
    Decidable (compilation.Valid source) :=
  compilation.decideWithOrder source
    (compilation.diagram.decideOfPerm compilation.order source.variables)

/-- Kernel reduction of this checker establishes source equivalence without enumeration. -/
def checkCompilation (source : Circuit) (compilation : Compilation) : Bool :=
  decide (compilation.Valid source)

/-- The same decision with the diagram decided through one position table. -/
def Compilation.decideFast (compilation : Compilation) (source : Circuit) :
    Decidable (compilation.Valid source) :=
  compilation.decideWithDiagram source <|
    decidable_of_iff (compilation.diagram.check compilation.order = true)
      (by rw [Diagram.check_eq]; exact decide_eq_true_iff)

/-- Compiled form of `checkCompilation`. -/
def checkCompilationFast (source : Circuit) (compilation : Compilation) : Bool :=
  @decide (compilation.Valid source) (compilation.decideFast source)

@[csimp] theorem checkCompilation_eq_fast : @checkCompilation = @checkCompilationFast := by
  funext source compilation
  exact decide_eq_decide.mpr Iff.rfl

theorem checkCompilation_valid {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true) : compilation.Valid source :=
  of_decide_eq_true accepted

/-- Every mapped source root is an in-bounds diagram reference. -/
theorem Compilation.rootAt_bound {source : Circuit} (compilation : Compilation)
    (valid : compilation.Valid source) (index : Nat) (bound : index < source.operations.size) :
    compilation.rootAt index < compilation.diagram.nodes.size + 2 := by
  have mapped : index < compilation.roots.size := by
    rw [valid.2.2.2.1]
    exact bound
  have rootBound := valid.2.2.2.2.2.1 ⟨index, mapped⟩
  change compilation.roots[index] < compilation.diagram.nodes.size + 2 at rootBound
  simpa only [rootAt, Array.getElem?_eq_getElem mapped, Option.getD_some] using rootBound

/-- Earlier-claim induction reconstructs every accepted certificate statement. -/
theorem Compilation.claims_sound {source : Circuit} (compilation : Compilation)
    (valid : compilation.Valid source) (index : Nat) (bound : index < compilation.claims.size) :
    (compilation.claims[index]?.getD default).toStatement.Holds compilation.diagram := by
  induction index using Nat.strongRecOn with
  | ind index induction =>
      have localRule := valid.2.2.2.2.2.2.1 ⟨index, bound⟩
      change compilation.claims[index].rule.Valid compilation.diagram compilation.claims index
        compilation.claims[index].toStatement at localRule
      have found : compilation.claims[index]?.getD default = compilation.claims[index] := by
        simp [bound]
      rw [← found] at localRule
      apply Rule.sound _ _ _ index _ (fun prior before => induction prior before (by omega))
      exact localRule

/-- Every linked operation root denotes its source operation for every assignment. -/
theorem Compilation.node_sound {source : Circuit} (compilation : Compilation)
    (valid : compilation.Valid source) (assignment : Nat → Bool)
    (index : Nat) (bound : index < source.operations.size) :
    compilation.diagram.eval assignment (compilation.rootAt index) =
      source.evalAt assignment index := by
  induction index using Nat.strongRecOn with
  | ind index induction =>
      have operationValid := valid.1.2 ⟨index, bound⟩
      have linked := valid.2.2.2.2.2.2.2 ⟨index, bound⟩
      change source.operations[index].Valid source.variables index at operationValid
      change compilation.Matches index source.operations[index] at linked
      rw [Circuit.evalAt]
      simp only [Array.getElem?_eq_getElem bound]
      cases operation : source.operations[index] with
      | falsity =>
          rw [operation] at linked
          exact (congrArg (compilation.diagram.eval assignment) linked).trans (by rw [Diagram.eval])
      | truth =>
          rw [operation] at linked
          exact (congrArg (compilation.diagram.eval assignment) linked).trans (by rw [Diagram.eval])
      | «variable» key =>
          rw [operation] at linked
          exact compilation.diagram.eval_variable assignment _ key linked
      | ite condition whenTrue whenFalse =>
          rw [operation] at operationValid linked
          rcases operationValid with ⟨conditionBefore, trueBefore, falseBefore⟩
          rcases linked with ⟨stepBound, statement⟩
          have holds := compilation.claims_sound valid _ stepBound
          simp only [Compilation.reader] at statement
          rw [statement] at holds
          have equation := holds assignment
          simp only [Statement.withRoot] at equation
          simp only [induction condition conditionBefore (by omega),
            induction whenTrue trueBefore (by omega),
            induction whenFalse falseBefore (by omega)] at equation
          have bounds : condition < index ∧ whenTrue < index ∧ whenFalse < index :=
            ⟨conditionBefore, trueBefore, falseBefore⟩
          simpa only [dite_eq_left bounds] using equation

/-- An accepted compilation preserves the source result for every assignment. -/
theorem checkCompilation_sound {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true) (assignment : Nat → Bool) :
    compilation.diagram.eval assignment (compilation.rootAt source.root) =
      source.eval assignment := by
  have valid := checkCompilation_valid accepted
  exact compilation.node_sound valid assignment source.root valid.1.1

end
end Probability.Inference.KnowledgeCompilation
