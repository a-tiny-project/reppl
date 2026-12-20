module

public import Probability.Measure.StandardBorel.Tree
public import Probability.Measure.StandardBorel.Real
public import Probability.QuasiBorel.Measurable.Tree
public import Probability.QuasiBorel.Domain.Tree
public import Probability.QuasiBorel.Domain.Tree.Layer
public import Probability.QuasiBorel.Domain.Lifting
public import Probability.Tree.Vector
public import Probability.Tree.Term

set_option autoImplicit false

/-!
# Tree examples

Binary trees with a real label at every node, a signature with one sort.
First-order formulas over terms, with two sorts, where an atom's child is a
term. Vectors, with a sort for each length. Simply typed terms over one base
type, with a sort for each context and type, where an application's argument
type lives in its constructor. Bit streams as sorts, uncountably many, each
with two constructors. All use only the generic tree theorems.

Size and depth are folds that read only the children's results, so they are
measurable over any signature, through the tree's branching. Evaluation of
typed terms is a fold whose result type depends on the sort. Trees with lifted
fields form a predomain that is not ordered by equality, and folding them with
the roll algebra copies them.
-/

namespace Probability.TreeExample

open Probability.Measure
open Probability.Signature (vector vectorCode term termCode)
open Probability.Signature.Term (Ty)

/-- A leaf, or a branch with two children. -/
abbrev binary : Signature Unit where
  Ctor := fun _ => Fin 2
  arity := fun _ ctor => 2 * ctor.val
  childSort := fun _ _ _ => ()

def binaryCode : binary.FibreCode where
  code := fun _ => Fin.val
  code_injective := fun _ _ _ => Fin.ext

/-- Terms and formulas. -/
inductive FormulaSort where
  | term
  | formula

/-- A variable and a sum of two terms build terms. An atom about one term,
negation, conjunction and disjunction build formulas. -/
inductive FormulaCtor : FormulaSort → Type where
  | variable_ : FormulaCtor .term
  | sum : FormulaCtor .term
  | atom : FormulaCtor .formula
  | negation : FormulaCtor .formula
  | conjunction : FormulaCtor .formula
  | disjunction : FormulaCtor .formula

def FormulaCtor.code : {sort : FormulaSort} → FormulaCtor sort → Nat
  | _, .variable_ => 0
  | _, .sum => 1
  | _, .atom => 2
  | _, .negation => 3
  | _, .conjunction => 4
  | _, .disjunction => 5

theorem FormulaCtor.code_injective (sort : FormulaSort) : Function.Injective (FormulaCtor.code (sort := sort)) := by
  intro left right
  cases left <;> cases right <;> intro same <;> first | rfl | exact absurd same (by decide)

def FormulaCtor.arity : {sort : FormulaSort} → FormulaCtor sort → Nat
  | _, .variable_ => 0
  | _, .atom | _, .negation => 1
  | _, .sum | _, .conjunction | _, .disjunction => 2

/-- A sum's and an atom's children are terms. Every other child is a formula. -/
def FormulaCtor.childSort : {sort : FormulaSort} → (ctor : FormulaCtor sort) → Fin ctor.arity → FormulaSort
  | _, .sum, _ | _, .atom, _ => .term
  | _, .variable_, _ | _, .negation, _ | _, .conjunction, _ | _, .disjunction, _ => .formula

abbrev formula : Signature FormulaSort where
  Ctor := FormulaCtor
  arity := fun _ ctor => ctor.arity
  childSort := fun _ ctor => ctor.childSort

def formulaCode : formula.FibreCode where
  code := fun _ => FormulaCtor.code
  code_injective := FormulaCtor.code_injective

/-- A variable carries its number and an atom its predicate's number. -/
def FormulaField : (sort : FormulaSort) → formula.Ctor sort → Type
  | _, .variable_ | _, .atom => Nat
  | _, .sum | _, .negation | _, .conjunction | _, .disjunction => Unit

noncomputable def fieldCode : ∀ sort ctor, FormulaField sort ctor → Nat
  | _, .variable_, index | _, .atom, index => index
  | _, .sum, _ | _, .negation, _ | _, .conjunction, _ | _, .disjunction, _ => 0

theorem fieldCode_injective : ∀ sort ctor, Function.Injective (fieldCode sort ctor)
  | _, .variable_ | _, .atom => fun _ _ equal => equal
  | _, .sum | _, .negation | _, .conjunction | _, .disjunction => fun _ _ _ => rfl

section Folds

variable {Sorts : Type} {signature : Signature.{0, 0} Sorts} {Field : (sort : Sorts) → signature.Ctor sort → Type}

/-- A fold that combines only its children's naturals, by their number. -/
def childrenFold (combine : ∀ length, (Fin length → Nat) → Nat) {sort : Sorts} :
    Tree signature Field sort → Nat :=
  Tree.fold (Result := fun _ => Nat) fun _ layer => combine _ layer.2.2

def size {sort : Sorts} : Tree signature Field sort → Nat :=
  childrenFold fun _ children => 1 + (List.ofFn children).sum

def depth {sort : Sorts} : Tree signature Field sort → Nat :=
  childrenFold fun _ children => 1 + (List.ofFn children).foldr max 0

example {sort : Sorts} (layer : Tree.Layer signature Field (Tree signature Field) sort) :
    size (Tree.roll layer) = 1 + (List.ofFn fun index => size (layer.2.2 index)).sum :=
  Tree.fold_roll (Result := fun _ => Nat) (fun _ layer => 1 + (List.ofFn layer.2.2).sum) layer

example {sort : Sorts} (layer : Tree.Layer signature Field (Tree signature Field) sort) :
    depth (Tree.roll layer) = 1 + (List.ofFn fun index => depth (layer.2.2 index)).foldr max 0 :=
  Tree.fold_roll (Result := fun _ => Nat) (fun _ layer => 1 + (List.ofFn layer.2.2).foldr max 0) layer

/-- A fold that reads only its children's naturals is a fold of the tree's
branching. -/
theorem childrenFold_branching (combine : ∀ length, (Fin length → Nat) → Nat) {sort : Sorts}
    (tree : Tree signature Field sort) : childrenFold combine (Tree.branching tree) = childrenFold combine tree := by
  induction tree with
  | node ctor field children induction =>
      change combine _ (fun index => childrenFold combine (Tree.branching (children index))) =
        combine _ fun index => childrenFold combine (children index)
      rw [funext induction]

/-- Such a fold is measurable at every sort over any signature, with no code
for the constructors. -/
theorem childrenFold_measurable (fields : ∀ sort ctor, Space (Field sort ctor))
    (combine : ∀ length, (Fin length → Nat) → Nat) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete Nat) (childrenFold combine) := by
  have equal : (childrenFold combine : Tree signature Field sort → Nat) =
      fun tree => childrenFold combine (Tree.branching tree) :=
    funext fun tree => (childrenFold_branching combine tree).symm
  rw [equal]
  intro region _
  exact TreeSpace.branching_measurable fields sort (set := fun form => region (childrenFold combine form)) trivial

theorem size_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete Nat) size :=
  childrenFold_measurable fields _ sort

theorem depth_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete Nat) depth :=
  childrenFold_measurable fields _ sort

/-- Every map out of a finite tuple of naturals is measurable. -/
theorem tuple_measurable (length : Nat) (function : (Fin length → Nat) → Nat) :
    MeasurableMap (Space.pi fun _ : Fin length => Space.discrete Nat) (Space.discrete Nat) function := by
  intro region _
  have point : ∀ entries : Fin length → Nat,
      (Space.pi fun _ : Fin length => Space.discrete Nat).Measurable fun other => other = entries := by
    intro entries
    have differs := Space.i_union_of_nat_injection _ Fin.val (fun _ _ => Fin.ext) _ fun index =>
      Space.coordinate_measurable (fun _ : Fin length => Space.discrete Nat) index
        (Space.discrete_measurable fun value => ¬value = entries index)
    have equal : (fun other : Fin length → Nat => other = entries) =
        Set.complement fun other => ∃ index, ¬other index = entries index := by
      funext other
      apply propext
      constructor
      · rintro rfl ⟨index, differ⟩
        exact differ rfl
      · intro agree
        funext index
        exact Classical.byContradiction fun differ => agree ⟨index, differ⟩
    rw [equal]
    exact Space.complement _ differs
  have equal : Set.preimage function region =
      fun other => ∃ entries : {entries // region (function entries)}, other = entries.val := by
    funext other
    exact propext ⟨fun member => ⟨⟨other, member⟩, rfl⟩,
      fun ⟨entries, same⟩ => same ▸ entries.property⟩
  rw [equal]
  exact Space.i_union_of_nat_injection _ (fun entries => Countable.Pair.encodeTuple length entries.val)
    (fun _ _ same => Subtype.ext (Countable.Pair.encodeTuple_injective length same)) _
    fun entries => point entries.val

end Folds

section QuasiBorel

open Probability.QuasiBorel

variable {Ω : Type} {seeds : Measure.Space Ω} {Sorts : Type} {signature : Signature.{0, 0} Sorts}

/-- A random layer whose children are measurable naturals combines into a
measurable natural. -/
theorem layer_children_measurable
    (fields : ∀ sort, signature.Ctor sort → QuasiBorel.Space.{0, 0} (Source.ofMeasurable seeds))
    (combine : ∀ length, (Fin length → Nat) → Nat) {sort : Sorts}
    {layer : Ω → (QuasiBorel.Space.treeLayer fields
      (fun _ => QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) sort).Carrier}
    (accepted : (QuasiBorel.Space.treeLayer fields
      (fun _ => QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) sort).Random layer) :
    MeasurableMap seeds (Measure.Space.discrete Nat) fun seed => combine _ (layer seed).2.2 := by
  induction accepted with
  | mk ctor accepted =>
      exact MeasurableMap.comp (tuple_measurable _ (combine _)) (Measure.Space.pi_measurable accepted.2)
  | reparam measurable _ induction => exact MeasurableMap.comp induction measurable
  | piecewise measurable _ induction => exact MeasurableMap.countable_piecewise measurable induction

/-- The size algebra, into the measurable naturals. -/
def sizeAlgebra (fields : ∀ sort, signature.Ctor sort → QuasiBorel.Space.{0, 0} (Source.ofMeasurable seeds))
    (sort : Sorts) :
    Hom (QuasiBorel.Space.product (QuasiBorel.Space.treeLayer fields
        (fun _ => QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) sort)
        (QuasiBorel.Space.terminal _))
      (QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) where
  toFun := fun input => 1 + (List.ofFn input.1.2.2).sum
  map_random := fun accepted =>
    layer_children_measurable fields (fun _ children => 1 + (List.ofFn children).sum) accepted.1

/-- Size as a quasi-Borel morphism into the measurable naturals at every sort,
from the generic fold. -/
def sizeHom (fields : ∀ sort, signature.Ctor sort → QuasiBorel.Space.{0, 0} (Source.ofMeasurable seeds))
    (sort : Sorts) :
    Hom (QuasiBorel.Space.product (QuasiBorel.Space.tree fields sort) (QuasiBorel.Space.terminal _))
      (QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) :=
  QuasiBorel.Space.treeFold fields
    (result := fun _ => QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) (sizeAlgebra fields) sort

example (fields : ∀ sort, signature.Ctor sort → QuasiBorel.Space.{0, 0} (Source.ofMeasurable seeds))
    (sort : Sorts) (tree : (QuasiBorel.Space.tree fields sort).Carrier) :
    sizeHom fields sort (tree, ()) = size tree := rfl

/-- Terms and formulas over any quasi-Borel fields are quasi-Borel spaces, and
size is a morphism out of each. -/
example (fields : ∀ sort, formula.Ctor sort → QuasiBorel.Space.{0, 0} (Source.ofMeasurable seeds)) :
    Hom (QuasiBorel.Space.product (QuasiBorel.Space.tree (signature := formula) fields FormulaSort.term)
        (QuasiBorel.Space.terminal _)) (QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) ×
      Hom (QuasiBorel.Space.product (QuasiBorel.Space.tree (signature := formula) fields FormulaSort.formula)
        (QuasiBorel.Space.terminal _)) (QuasiBorel.Space.ofMeasurable seeds (Measure.Space.discrete Nat)) :=
  (sizeHom fields FormulaSort.term, sizeHom fields FormulaSort.formula)

end QuasiBorel

/-- Real-labelled binary trees are standard Borel. -/
noncomputable example : StandardBorel (Space.tree (signature := binary) (fun _ _ => Real.borel) ()) :=
  StandardBorel.tree binaryCode (fun _ _ => StandardBorel.real) ()

/-- Size is measurable on real-labelled binary trees. -/
example : MeasurableMap (Space.tree (signature := binary) (fun _ _ => Real.borel) ()) (Space.discrete Nat) size :=
  size_measurable _ ()

/-- The fields of terms and formulas, measured discretely. -/
noncomputable abbrev formulaFields : ∀ sort (ctor : formula.Ctor sort), Space (FormulaField sort ctor) :=
  fun sort ctor => Space.discrete (FormulaField sort ctor)

/-- Terms and formulas are each countable. -/
example (sort : FormulaSort) :
    Function.Injective (Tree.code (signature := formula) formulaCode fieldCode (sort := sort)) :=
  Tree.code_injective formulaCode fieldCode_injective

/-- Terms and formulas are each standard Borel, from the same field codes. -/
noncomputable example :
    StandardBorel (Space.tree formulaFields FormulaSort.term) ×'
      StandardBorel (Space.tree formulaFields FormulaSort.formula) :=
  ⟨StandardBorel.tree formulaCode
      (fun sort ctor => StandardBorel.ofNatInjection _ (fieldCode_injective sort ctor)) FormulaSort.term,
    StandardBorel.tree formulaCode
      (fun sort ctor => StandardBorel.ofNatInjection _ (fieldCode_injective sort ctor)) FormulaSort.formula⟩

/-- Size and depth are measurable on terms and on formulas. -/
example : MeasurableMap (Space.tree formulaFields FormulaSort.term) (Space.discrete Nat) size ∧
    MeasurableMap (Space.tree formulaFields FormulaSort.formula) (Space.discrete Nat) size ∧
    MeasurableMap (Space.tree formulaFields FormulaSort.term) (Space.discrete Nat) depth ∧
    MeasurableMap (Space.tree formulaFields FormulaSort.formula) (Space.discrete Nat) depth :=
  ⟨size_measurable _ FormulaSort.term, size_measurable _ FormulaSort.formula,
    depth_measurable _ FormulaSort.term, depth_measurable _ FormulaSort.formula⟩

/-- `P₀(x₀ + x₁) ∧ ¬P₁(x₂)` has eight nodes, and four on its longest path. -/
example :
    let variable_ := fun index : Nat =>
      (Tree.node (signature := formula) (Field := FormulaField) FormulaCtor.variable_
        (show FormulaField _ .variable_ from index) (fun index => Fin.elim0 index) :
        Tree formula FormulaField FormulaSort.term)
    let sum := (Tree.node (signature := formula) FormulaCtor.sum (show FormulaField _ .sum from ())
      fun index => if index.val = 0 then variable_ 0 else variable_ 1 : Tree formula FormulaField FormulaSort.term)
    let atom := fun (predicate : Nat) (argument : Tree formula FormulaField FormulaSort.term) =>
      (Tree.node (signature := formula) FormulaCtor.atom (show FormulaField _ .atom from predicate)
        fun _ => argument : Tree formula FormulaField FormulaSort.formula)
    let negation := (Tree.node (signature := formula) FormulaCtor.negation (show FormulaField _ .negation from ())
      fun _ => atom 1 (variable_ 2) : Tree formula FormulaField FormulaSort.formula)
    let conjunction := (Tree.node (signature := formula) FormulaCtor.conjunction
      (show FormulaField _ .conjunction from ())
      fun index => if index.val = 0 then atom 0 sum else negation : Tree formula FormulaField FormulaSort.formula)
    size conjunction = 8 ∧ depth conjunction = 4 := by
  decide

/-! ## Vectors -/

/-- A cons carries its head. -/
def VectorField (α : Type) : (length : Nat) → vector.Ctor length → Type
  | _, .nil => Unit
  | _, .cons _ => α

def vectorLength {α : Type} {length : Nat} : Tree vector (VectorField α) length → Nat :=
  Tree.fold (Result := fun _ => Nat) fun _ (layer : Tree.Layer vector (VectorField α) (fun _ => Nat) _) =>
    Signature.Vector.Ctor.arity layer.1 + (List.ofFn layer.2.2).sum

/-- The length fold is the sort. -/
theorem vectorLength_eq {α : Type} : ∀ {length : Nat} (tree : Tree vector (VectorField α) length),
    vectorLength tree = length
  | _, .node .nil _ _ => rfl
  | _, .node (.cons length) _ children => by
      show (Signature.Vector.Ctor.cons length).arity +
        (List.ofFn (n := 1) fun index => vectorLength (children index)).sum = length + 1
      simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil]
      show 1 + (vectorLength (children ⟨0, Nat.zero_lt_one⟩) + 0) = length + 1
      have step : vectorLength (children ⟨0, Nat.zero_lt_one⟩) = length := vectorLength_eq _
      rw [step]
      omega

/-- Discrete at the empty vector, and the element space at a cons. -/
def vectorFields {α : Type} (elements : Space α) : ∀ length (ctor : vector.Ctor length),
    Space (VectorField α length ctor)
  | _, .nil => Space.discrete Unit
  | _, .cons _ => elements

noncomputable def vectorPresentations {α : Type} {elements : Space α} (presentation : StandardBorel elements) :
    ∀ length ctor, StandardBorel (vectorFields elements length ctor)
  | _, .nil => StandardBorel.unit
  | _, .cons _ => presentation

/-- Vectors of every length over standard-Borel elements are standard Borel. -/
noncomputable example {α : Type} {elements : Space α} (presentation : StandardBorel elements) (length : Nat) :
    StandardBorel (Space.tree (vectorFields elements) length) :=
  StandardBorel.tree vectorCode (vectorPresentations presentation) length

section VectorSampler

open Probability.QuasiBorel

variable {Ω : Type} {source : Source Ω}

/-- Terminal at the empty vector, and the element space at a cons. -/
def vectorSpaces (elements : QuasiBorel.Space.{0, 0} source) :
    ∀ length, vector.Ctor length → QuasiBorel.Space.{0, 0} source
  | _, .nil => QuasiBorel.Space.terminal source
  | _, .cons _ => elements

/-- The vector of a tuple. -/
def vectorOfFnAt (elements : QuasiBorel.Space.{0, 0} source) :
    (length : Nat) → (Fin length → elements.Carrier) →
      Tree vector (fun length ctor => (vectorSpaces elements length ctor).Carrier) length
  | 0, _ => .node Signature.Vector.Ctor.nil () fun index => Fin.elim0 index
  | length + 1, entries => .node (Signature.Vector.Ctor.cons length) (entries 0)
      fun _ => vectorOfFnAt elements length fun index => entries index.succ

theorem vectorOfFnAt_random (elements : QuasiBorel.Space.{0, 0} source) :
    ∀ (length : Nat) {random : Ω → Fin length → elements.Carrier},
      (∀ index, elements.Random fun seed => random seed index) →
      TreeRandom (signature := vector) (vectorSpaces elements) length
        fun seed => vectorOfFnAt elements length (random seed)
  | 0, _, _ => (QuasiBorel.Space.tree (vectorSpaces elements) 0).constant (vectorOfFnAt elements 0 Fin.elim0)
  | length + 1, _, accepted =>
      TreeRandom.node (fields := vectorSpaces elements) (Signature.Vector.Ctor.cons length) (accepted 0)
        fun _ => vectorOfFnAt_random elements length fun index => accepted index.succ

/-- A uniform family of morphisms from tuples to vectors of each length. -/
def vectorOfFn (elements : QuasiBorel.Space.{0, 0} source) (length : Nat) :
    Hom (QuasiBorel.Space.pi fun _ : Fin length => elements)
      (QuasiBorel.Space.tree (vectorSpaces elements) length) where
  toFun := vectorOfFnAt elements length
  map_random := fun accepted => vectorOfFnAt_random elements length accepted

end VectorSampler

/-! ## Simply typed terms -/

/-- `λx. x : b ⇒ b`, over one base type `b` in the empty context. -/
def identityTerm : Tree (term Unit) (fun _ _ => Unit) ([], .arrow (.base ()) (.base ())) :=
  .node Signature.Term.Ctor.lam () fun _ => .node (Signature.Term.Ctor.var 0 rfl) () fun index => Fin.elim0 index

/-- `(λy. y) x : b` in the context `x : b`. -/
def appliedTerm : Tree (term Unit) (fun _ _ => Unit) ([.base ()], .base ()) :=
  .node (Signature.Term.Ctor.app (.base ())) () fun index =>
    match index with
    | ⟨0, _⟩ => .node Signature.Term.Ctor.lam () fun _ =>
        .node (Signature.Term.Ctor.var 0 rfl) () fun index => Fin.elim0 index
    | ⟨_ + 1, _⟩ => .node (Signature.Term.Ctor.var 0 rfl) () fun index => Fin.elim0 index

/-- Base values are naturals, and function types denote functions. -/
def denote : Ty Unit → Type
  | .base _ => Nat
  | .arrow domain codomain => denote domain → denote codomain

/-- A value for every position of a context. -/
def Env (context : List (Ty Unit)) : Type :=
  ∀ (index : Nat) (type : Ty Unit), context[index]? = some type → denote type

def Env.extend {domain : Ty Unit} {context : List (Ty Unit)} (value : denote domain) (env : Env context) :
    Env (domain :: context)
  | 0, _, found => Option.some.inj found ▸ value
  | index + 1, type, found => env index type found

/-- Evaluation in an environment, one constructor at a time. -/
def evaluateLayer : ∀ sort : List (Ty Unit) × Ty Unit,
    Tree.Layer (term Unit) (fun _ _ => Unit) (fun sort : List (Ty Unit) × Ty Unit => Env sort.1 → denote sort.2) sort →
      Env sort.1 → denote sort.2
  | _, ⟨@Signature.Term.Ctor.var _ _ type index found, _, _⟩, env => env index type found
  | _, ⟨@Signature.Term.Ctor.app _ _ _ _, _, children⟩, env =>
      children ⟨0, Nat.zero_lt_two⟩ env (children ⟨1, Nat.one_lt_two⟩ env)
  | _, ⟨@Signature.Term.Ctor.lam _ _ _ _, _, children⟩, env =>
      fun value => children ⟨0, Nat.zero_lt_one⟩ (env.extend value)

/-- Evaluation is a fold whose result type depends on the sort. -/
def evaluate {sort : List (Ty Unit) × Ty Unit} : Tree (term Unit) (fun _ _ => Unit) sort → Env sort.1 → denote sort.2 :=
  Tree.fold (Result := fun sort : List (Ty Unit) × Ty Unit => Env sort.1 → denote sort.2) evaluateLayer

def emptyEnv : Env [] := fun _ _ found => nomatch found

example : evaluate identityTerm emptyEnv (5 : Nat) = (5 : Nat) := rfl

example : evaluate appliedTerm (emptyEnv.extend (domain := .base ()) (7 : Nat)) = (7 : Nat) := rfl

example : size identityTerm = 2 ∧ size appliedTerm = 4 := by decide

/-! ## Uncountably many sorts -/

/-- Bit streams as sorts. A sort stops, or continues at its shifted stream. -/
abbrev streams : Signature (Nat → Bool) where
  Ctor := fun _ => Bool
  arity := fun _ continues => if continues then 1 else 0
  childSort := fun sort _ _ => fun index => sort (index + 1)

noncomputable def streamsCode : streams.FibreCode where
  code := fun _ continues => if continues then 1 else 0
  code_injective := by
    intro _ left right same
    cases left <;> cases right <;> first | rfl | cases same

/-- The sorts are uncountable: a code of bit streams would decode to every
stream, the diagonal among them. -/
theorem streams_uncountable : ¬∃ code : (Nat → Bool) → Nat, Function.Injective code := by
  rintro ⟨code, injective⟩
  classical
  let decode : Nat → Nat → Bool := fun position =>
    if found : ∃ stream, code stream = position then Classical.choose found else fun _ => false
  have decode_code : ∀ stream, decode (code stream) = stream := by
    intro stream
    have found : ∃ other, code other = code stream := ⟨stream, rfl⟩
    show (if found : ∃ other, code other = code stream then Classical.choose found else fun _ => false) = stream
    rw [dite_eq_left found]
    exact injective (Classical.choose_spec found)
  exact Countable.no_onto_function_space not (fun bit => by cases bit <;> decide)
    ⟨decode, fun stream => ⟨code stream, decode_code stream⟩⟩

/-- Each sort's trees are standard Borel from the fibre code alone. The
observations of all sorts together are not: they sum over uncountably many
sorts. -/
noncomputable example (sort : Nat → Bool) :
    StandardBorel (Space.tree (signature := streams) (fun _ _ => Space.discrete Unit) sort) :=
  StandardBorel.tree streamsCode (fun _ _ => StandardBorel.unit) sort

/-! ## Lifted fields -/

section Lifted

open Probability.Domain Probability.QuasiBorel.SFinite Probability.QuasiBorel.Domain.Predomain

/-- Binary trees whose fields may fail. -/
noncomputable abbrev liftedFields (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) :
    ∀ sort, binary.Ctor sort → Probability.QuasiBorel.Domain.Predomain realSource :=
  fun _ _ => lift D

/-- A field that fails at the first stage and is `x` afterwards. -/
noncomputable def risingField (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) (x : D.space.Carrier) :
    Nat → (lift D).space.Carrier
  | 0 => Sum.inl ()
  | _ + 1 => Sum.inr x

/-- A leaf with the rising field. -/
noncomputable def risingLeaf (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) (x : D.space.Carrier) :
    Nat → Tree binary (fun sort ctor => (liftedFields D sort ctor).space.Carrier) () :=
  fun stage => .node (0 : Fin 2) (risingField D x stage) fun index => Fin.elim0 index

/-- The rising leaf's supremum is the leaf with `x`: the tree order is not
equality. -/
theorem risingLeaf_sup (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) (x : D.space.Carrier)
    (increasing : (treeOrder (liftedFields D) ()).Chain (risingLeaf D x)) :
    (treeOrder (liftedFields D) ()).sup (risingLeaf D x) increasing =
      .node (0 : Fin 2) (Sum.inr x) (fun index => Fin.elim0 index) := by
  have fieldChain : (lift D).order.Chain (risingField D x) := by
    intro first second below
    cases first with
    | zero => exact True.intro
    | succ first =>
        cases second with
        | zero => exact absurd below (Nat.not_succ_le_zero first)
        | succ second => exact D.order.refl x
  have value : (lift D).order.sup (risingField D x) fieldChain = Sum.inr x :=
    (lift D).order.antisymm
      ((lift D).order.sup_least _ _ _ fun stage => match stage with
        | 0 => True.intro
        | _ + 1 => D.order.refl x)
      ((lift D).order.below_sup (risingField D x) fieldChain 1)
  refine (tree_sup_node (Field := liftedFields D) (0 : Fin 2) (risingField D x)
    (fun _ index => Fin.elim0 index) fieldChain
    (fun index => index.elim0) increasing).trans ?_
  rw [value]
  exact congrArg (Tree.node (signature := binary) (Field := fun sort ctor => (liftedFields D sort ctor).space.Carrier)
    (0 : Fin 2) (Sum.inr x)) (funext fun index => Fin.elim0 index)

example (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) (x : D.space.Carrier) :
    treeUnroll (liftedFields D) () (risingLeaf D x 1) = ⟨(0 : Fin 2), Sum.inr x, fun index => Fin.elim0 index⟩ :=
  rfl

/-- Unroll is continuous, so it carries the rising leaf's supremum to the
supremum of the unrolled layers. -/
example (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) (x : D.space.Carrier)
    (increasing : (treeOrder (liftedFields D) ()).Chain (risingLeaf D x)) :
    treeUnroll (liftedFields D) () ((treeOrder (liftedFields D) ()).sup (risingLeaf D x) increasing) =
      (treeLayer (liftedFields D) (treePredomain (liftedFields D)) ()).order.sup
        (fun stage => treeUnroll (liftedFields D) () (risingLeaf D x stage))
        fun first second below => (treeUnroll (liftedFields D) ()).property.monotone (increasing first second below) :=
  (treeUnroll (liftedFields D) ()).property.preserves _ increasing

/-- Folding with the roll algebra copies the tree, by uniqueness of the fold. -/
theorem treeFold_roll_copies (D : Probability.QuasiBorel.Domain.Predomain.{0, 0} realSource) (sort : Unit) :
    first (treePredomain (liftedFields D) sort) (terminal realSource) =
      treeFold (liftedFields D)
        (fun sort => Probability.QuasiBorel.Domain.Hom.comp (treeRoll (liftedFields D) sort) (first _ _)) sort :=
  treeFold_unique _ (fun sort => first (treePredomain (liftedFields D) sort) (terminal realSource))
    (fun _ => Probability.QuasiBorel.Domain.Hom.ext fun _ => rfl) sort

end Lifted

end Probability.TreeExample
