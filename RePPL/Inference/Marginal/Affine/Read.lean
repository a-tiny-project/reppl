module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.Marginal.Affine.Meaning
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Reading a term over the nodes

`read` gives a term its meaning by one recursion over its direct subterms. A
sum, a difference, a negation and a product with one side whose form has no
term are read as forms. Every unary and binary operation reads its operands
first, and one the reader does not interpret becomes a row over its operands'
rows when each operand has a row; it is refused otherwise. The remaining
constructs are lowered whole, as one row, when every variable under them has
a row.

- A list read `match zs with | [] => a | z :: rest => b` is read as `b`, with
  `z` the part's first entry and `rest` the part past it. It is accepted when
  the forms of `a` and `b` are the same offset row and the same ordered terms
  once the terms on the empty part are removed, which `zeroFill` checks. The
  test is of the rows, not of the values: `[] => 2` against
  `z :: rest => (1 + 1) + z` is refused.
- `dropAlong`, `takeAlong` and `dot` applied to a part are a part and a form.
- `read_spec` is the law: at every reading of the rows the pass left, the
  meaning denotes the term's value.
-/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Affine.Read

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.Marginal.Affine.Table
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul neg sub zero one)
open Probability.Analysis.Gaussian (dot dot_nil_left dot_nil_right)
open Probability.Real
open RePPL.Distributions.Functions.List (dotFn dotFn_eval rat_zero realList reals reals_realList realList_reals
  takeAlongFn dropAlongFn takeAlongFn_eval dropAlongFn_eval)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode)

variable {context : Ctx}

/-! ### The empty part -/

/-- Whether `other` reads nothing when `part` is empty: the same rulers, and
at least as many entries passed. -/
def _root_.RePPL.Inference.Marginal.Affine.Form.Part.masks (part other : Form.Part) : Bool :=
  decide (other.skip = part.skip ∧ other.cut = part.cut ∧ part.taken ≤ other.taken)

/-- The terms that still read a node when `part` is empty. -/
def maskTerms (part : Form.Part) : List (Form.Part × Nat) → List (Form.Part × Nat)
  | [] => []
  | term :: rest => if part.masks term.1 then maskTerms part rest else term :: maskTerms part rest

/-- A form without its terms on the empty `part`. -/
def _root_.RePPL.Inference.Marginal.Affine.Form.mask (part : Form.Part) (form : Form) : Form :=
  ⟨form.offset, maskTerms part form.terms⟩

/-- What the empty branch of a refused list read should have been, when it is
a short constant. -/
def defaultText (table : Table context) (wanted : Form) : String :=
  let general := "the cons branch with the bound entry and the rest's entries replaced by `0`"
  match wanted.terms, wanted.offset with
  | [], none => "`0`"
  | [], some row =>
      match table.rows[table.count - 1 - row]? with
      | some (.leaf [] _ _ (.literal (.real _) value) _ _) =>
          if value.val.num.natAbs < 1000000000000 ∧ value.val.den < 1000000000000 then
            s!"`{value.val}`"
          else general
      | _ => general
  | _ :: _, _ => general

/-- The row of the literal `0`. -/
def zeroRow : Row context :=
  .leaf [] .nil (.real .all) (ch% 0 : Val ([] ++ context) (.real .all)) rfl rfl

/-- A form whose offset is the row `zero` of the literal `0`, written with no
offset. -/
def _root_.RePPL.Inference.Marginal.Affine.Form.zeroed (zero : Option Nat) (form : Form) : Form :=
  match form.offset, zero with
  | some row, some zeroAt => if row = zeroAt then ⟨none, form.terms⟩ else form
  | _, _ => form

/-- The cons branch of a list read, when the empty branch is the cons branch
with the part's entries at zero. An offset that is the row of the literal `0`
is no offset. -/
def zeroFillForms (part : Form.Part) (empty full : Form) : Form.M context (Meaning (.real .all)) :=
  fun table =>
    let zero := find zeroRow table.rows table.count
    if (full.mask part).zeroed zero = (empty.mask part).zeroed zero then .ok (.form full, table)
    else .error (.notZeroFilled (defaultText table (full.mask part)))

def zeroFill : {ty : Ty} → Form.Part → Meaning ty → Meaning ty → Form.M context (Meaning ty)
  | _, part, .form empty, .form full => zeroFillForms part empty full
  | _, _, _, _ => Form.refuse (.notRead "a list read that is not a real")

/-- A part's first entry and the part past it. -/
def cell (part : Form.Part) :
    Form.M context (Meaning (.product (.real .all) (.list (.real .all)))) := do
  let unitRow ← Meaning.leaf [] .nil (ch% [1] : Val ([] ++ context) (.list (.real .all)))
  pure (.pair (.form ⟨none, [(part, unitRow)]⟩) (.part { part with taken := part.taken + 1 })
    (some none))

/-- A value of a declared type unrolled one layer: a part as empty or as its
first entry and the rest, and a row as a row of the layer. -/
def view :
    {children : Children} →
      {fields : Fields children} →
      {sort : Nat} →
      {layer : Ty} →
      Meaning (.data children fields sort) →
      PLift (Ty.layer children fields sort = layer) →
      Form.M context (Meaning layer)
  | _, _, _, _, .part part, ⟨rfl⟩ => pure (.view part)
  | children, fields, sort, layer, .held row, same =>
      do
        let viewed ← Meaning.leaf [.data children fields sort] (.cons row .nil)
          (Phrase.unroll (.var .head) same : Val ([.data children fields sort] ++ context) layer)
        pure (Meaning.ofRow layer viewed)

/-- The part a case reads, the row of the empty branch's payload and the
meaning of the cons branch's payload, when the scrutinee is a viewed part. -/
def payloads :
    {left right : Ty} →
      Meaning (.sum left right) →
      Form.M context (Option (Form.Part × Nat × Meaning right))
  | _, _, .view part =>
      do
        let unitRow ← Meaning.leaf [] .nil (ch% () : Val ([] ++ context) .unit)
        let bound ← cell part
        pure (some (part, unitRow, bound))
  | _, _, _ => pure none

/-! ### Operations -/

/-- A product of two forms, one of which has no term. -/
def _root_.RePPL.Inference.Marginal.Affine.Form.product (left right : Form) : Form.M context Form :=
  match left.terms, right.terms with
  | [], _ =>
      match left.offset with
      | some factor => right.scale factor
      | none => pure ⟨none, []⟩
  | _ :: _, [] =>
      match right.offset with
      | some factor => left.scale factor
      | none => pure ⟨none, []⟩
  | _ :: _, _ :: _ => Form.refuse (.notRead "a product of two reads of the nodes")

/-- A form scaled by minus one. -/
def _root_.RePPL.Inference.Marginal.Affine.Form.negate (form : Form) : Form.M context Form := do
  let minus ← Meaning.leaf [] .nil (ch% -1 : Val ([] ++ context) (.real .all))
  form.scale minus

/-- An operation the reader does not interpret, as a row over its operands'
rows. -/
def binaryLeaf {left right result : Ty} (op : BinaryOp left right result) (first : Meaning left)
    (second : Meaning right) : Form.M context (Meaning result) := do
  let firstRow ← first.row?
  let secondRow ← second.row?
  match firstRow, secondRow with
  | some one, some other =>
      do
        let row ← Meaning.leaf [left, right] (.cons one (.cons other .nil))
          (Phrase.binary op (.var .head) (.var (.tail .head)) : Val ([left, right] ++ context)
            result)
        pure (Meaning.ofRow result row)
  | _, _ => Form.refuse (.notRead "an operation on a read of the nodes")

def binary :
    {left right result : Ty} →
      BinaryOp left right result →
      Meaning left →
      Meaning right →
      Form.M context (Meaning result)
  | _, _, _, .add (d := d) (e := e) (r := r) row, first, second =>
      if all : d = .all ∧ e = .all ∧ r = .all then
        match d, e, r, all, row, first, second with
        | _, _, _, ⟨rfl, rfl, rfl⟩, _, first, second =>
            do
              let sum ← first.asForm.add second.asForm
              pure (.form sum)
      else binaryLeaf (.add row) first second
  | _, _, _, .sub, first, second =>
      do
        let negated ← second.asForm.negate
        let difference ← first.asForm.add negated
        pure (.form difference)
  | _, _, _, .mul (d := d) (e := e) (r := r) row, first, second =>
      if all : d = .all ∧ e = .all ∧ r = .all then
        match d, e, r, all, row, first, second with
        | _, _, _, ⟨rfl, rfl, rfl⟩, _, first, second =>
            do
              let product ← first.asForm.product second.asForm
              pure (.form product)
      else binaryLeaf (.mul row) first second
  | _, _, _, op, first, second => binaryLeaf op first second

def unaryLeaf {operand result : Ty} (op : UnaryOp operand result) (child : Meaning operand) :
    Form.M context (Meaning result) := do
  let childRow ← child.row?
  match childRow with
  | some row =>
      do
        let made ← Meaning.leaf [operand] (.cons row .nil)
          (Phrase.unary op (.var .head) : Val ([operand] ++ context) result)
        pure (Meaning.ofRow result made)
  | none => Form.refuse (.notRead "an operation on a read of the nodes")

def unary :
    {operand result : Ty} →
      UnaryOp operand result →
      Meaning operand →
      Form.M context (Meaning result)
  | _, _, .neg, child =>
      do
        let negated ← child.asForm.negate
        pure (.form negated)
  | _, _, op, child => unaryLeaf op child

/-- A list function applied to a ruler and a part. -/
def alongSpecial {scope : Ctx}
    (function : Val scope
      (.arrow (.list Form.Ruler) (.arrow (.list (.real .all)) (.list (.real .all)))))
    (ruler : Nat) (part : Form.Part) : Option (Meaning (.list (.real .all))) :=
  if Ch.Syntax.Walk.Same.sameFold function dropAlongFn = true ∧ part = ⟨none, none, 0⟩ then
    some (.part ⟨some ruler, none, 0⟩)
  else if Ch.Syntax.Walk.Same.sameFold function takeAlongFn = true ∧ part.cut = none ∧ part.taken = 0 then
    some (.part ⟨part.skip, some ruler, 0⟩)
  else none

/-- `dot` applied to coefficients and a part, in either order. -/
def dotSpecial {scope : Ctx}
    (function : Val scope (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.real .all))))
    (coefficients : Nat) (part : Form.Part) : Option (Meaning (.real .all)) :=
  if Ch.Syntax.Walk.Same.sameFold function dotFn = true then some (.form ⟨none, [(part, coefficients)]⟩) else none

/-- A list function applied to a ruler or coefficients and a part. The
function's types are compared with the three folds' types, and only those
folds are recognized. -/
def special {scope : Ctx} :
    {first second result : Ty} →
      Val scope (.arrow first (.arrow second result)) →
      Meaning first →
      Meaning second →
      Option (Meaning result)
  | first, _, result, function, .held stored, .part part =>
      if along : first = .list Form.Ruler ∧ result = .list (.real .all) then
        match first, result, along, function with
        | _, _, ⟨rfl, rfl⟩, function => alongSpecial function stored part
      else if dotted : first = .list (.real .all) ∧ result = .real .all then
        match first, result, dotted, function with
        | _, _, ⟨rfl, rfl⟩, function => dotSpecial function stored part
      else none
  | _, second, result, function, .part part, .held stored =>
      if dotted : second = .list (.real .all) ∧ result = .real .all then
        match second, result, dotted, function with
        | _, _, ⟨rfl, rfl⟩, function => dotSpecial function stored part
      else none
  | _, _, _, _, _, _ => none

/-- A function applied to a read argument and the next one, when the two are
read together. -/
def shortcut {scope : Ctx} :
    {first result final : Ty} →
      Val scope (.arrow first result) →
      Meaning first →
      Meaning.Args result final →
      Option (Form.M context (Meaning final))
  | _, _, _, function, value, .cons second rest =>
      (special function value second).map fun meaning => Meaning.finish meaning rest
  | _, _, _, _, _, .nil => none

/-- A term that is not interpreted, as a row whole. -/
def fallback {scope : Ctx} {ty final : Ty} (term : Val scope ty)
    (lowering : Meaning.Lowering context scope) (arguments : Meaning.Args ty final) :
    Form.M context (Meaning final) := do
  let meaning ← Meaning.lowerLeaf term lowering
  Meaning.finish meaning arguments

/-! ### The scope -/

/-- The meanings of a scope's variables: the nodes and the context, then one
meaning for each binder passed. -/
inductive Scope (context : Ctx) : Ctx → Type where
  | start : Scope context (.list (.real .all) :: context)
  | push {scope : Ctx} {bound : Ty} : Meaning bound → Scope context scope →
      Scope context (bound :: scope)

def Scope.lookup :
    {scope : Ctx} → {ty : Ty} → Scope context scope → Var scope ty → Form.M context (Meaning ty)
  | _, _, .start, .head => pure (.part ⟨none, none, 0⟩)
  | _, ty, .start, .tail boundVar =>
      do
        let row ← Meaning.leaf [] .nil (Phrase.var boundVar : Val ([] ++ context) ty)
        pure (Meaning.ofRow ty row)
  | _, _, .push meaning _, .head => pure meaning
  | _, _, .push _ below, .tail boundVar => below.lookup boundVar

/-- The context's variables as themselves. -/
def _root_.RePPL.Inference.Marginal.Affine.Meaning.Lowering.root :
    Meaning.Lowering context context where
  args := []
  refs := .nil
  lower := fun boundVar => some boundVar
  back := fun _ image => image
  inverse := fun _ _ held => (Option.some.inj held).symm

/-- The nodes have no row, and the context's variables are themselves. -/
def _root_.RePPL.Inference.Marginal.Affine.Meaning.Lowering.start :
    Meaning.Lowering context (.list (.real .all) :: context) :=
  Meaning.Lowering.root.skip

/-! ### The pass -/

/-- A literal: a real literal is a form, its row when it is not zero, and any
other literal is a row whole. -/
def readLiteral {scope : Ctx} {ty final : Ty} (form : LiteralForm .top ty) (value : form.Carrier)
    (lowering : Meaning.Lowering context scope) (arguments : Meaning.Args ty final) :
    Form.M context (Meaning final) :=
  match ty, form, value, arguments with
  | _, .real d, value, arguments =>
      if all : d = .all then
        match d, all, value, arguments with
        | _, rfl, value, arguments =>
            if value.val = 0 then Meaning.finish (.form ⟨none, []⟩) arguments
            else do
              let row ← Meaning.leaf [] .nil
                (Phrase.rat .all value : Val ([] ++ context) (.real .all))
              Meaning.finish (.form ⟨some row, []⟩) arguments
      else fallback (.literal (.real d) value) lowering arguments
  | _, .bool, value, arguments => fallback (.literal .bool value) lowering arguments
  | _, .nat, value, arguments => fallback (.literal .nat value) lowering arguments
  | _, .index shape, value, arguments => fallback (.literal (.index shape) value) lowering arguments
  | _, .tensor shape element, value, arguments =>
      fallback (.literal (.tensor shape element) value) lowering arguments
  | _, .atom, value, arguments => fallback (.literal .atom value) lowering arguments

/-- What reading a phrase gives: for a value, its meaning at the arguments it
is applied to. -/
@[reducible] def Reading (context : Ctx) : Judgment → Type
  | .val ty => (final : Ty) → Meaning.Args ty final → Form.M context (Meaning final)
  | .code _ _ => Unit
  | .args _ => Unit

def read :
    {scope : Ctx} →
      {judgment : Judgment} →
      Phrase scope judgment →
      Scope context scope →
      Meaning.Lowering context scope →
      Reading context judgment
  | _, _, .var boundVar, frame, _ =>
      fun _ arguments => do
        let meaning ← frame.lookup boundVar
        Meaning.finish meaning arguments
  | _, _, .pair left right, frame, lowering =>
      fun _ arguments => do
        let first ← read left frame lowering _ .nil
        let second ← read right frame lowering _ .nil
        let both ← Meaning.pairOf first second
        Meaning.finish both arguments
  | _, _, .projectFirst child, frame, lowering =>
      fun _ arguments => do
        let both ← read child frame lowering _ .nil
        let first ← both.first
        Meaning.finish first arguments
  | _, _, .projectSecond child, frame, lowering =>
      fun _ arguments => do
        let both ← read child frame lowering _ .nil
        let second ← both.second
        Meaning.finish second arguments
  | _, _, .binary op left right, frame, lowering =>
      fun _ arguments => do
        let first ← read left frame lowering _ .nil
        let second ← read right frame lowering _ .nil
        let result ← binary op first second
        Meaning.finish result arguments
  | _, _, .unary op child, frame, lowering =>
      fun _ arguments => do
        let operand ← read child frame lowering _ .nil
        let result ← unary op operand
        Meaning.finish result arguments
  | _, _, .lam (argument := bound) body, frame, lowering =>
      fun _ arguments =>
        match arguments with
        | .cons argument rest =>
            do
              let argumentRow ← argument.row?
              match argumentRow with
              | some row =>
                  read body (.push (Meaning.ofRow bound row) frame) (lowering.keep row) _ rest
              | none => read body (.push argument frame) lowering.skip _ rest
        | .nil => fallback (.lam body) lowering .nil
  | _, _, .app function argument, frame, lowering =>
      fun _ arguments => do
        let value ← read argument frame lowering _ .nil
        match shortcut function value arguments with
        | some step => step
        | none => read function frame lowering _ (.cons value arguments)
  | _, _, .valueSumCases scrutinee onLeft onRight, frame, lowering =>
      fun _ arguments => do
        let scrutineeMeaning ← read scrutinee frame lowering _ .nil
        let found ← payloads scrutineeMeaning
        match found with
        | some (part, unitRow, bound) =>
            do
              let empty ← read onLeft (.push (.held unitRow) frame) (lowering.keep unitRow) _
                arguments
              let full ← read onRight (.push bound frame) lowering.skip _ arguments
              zeroFill part empty full
        | none => fallback (.valueSumCases scrutinee onLeft onRight) lowering arguments
  | _, _, .unit, _, lowering => fun _ arguments => fallback .unit lowering arguments
  | _, _, .atomEq left right, _, lowering =>
      fun _ arguments => fallback (.atomEq left right) lowering arguments
  | _, _, .indexEq left right, _, lowering =>
      fun _ arguments => fallback (.indexEq left right) lowering arguments
  | _, _, .indexArith op left right, _, lowering =>
      fun _ arguments => fallback (.indexArith op left right) lowering arguments
  | _, _, .literal form value, _, lowering =>
      fun _ arguments => readLiteral form value lowering arguments
  | _, _, .inl child, _, lowering => fun _ arguments => fallback (.inl child) lowering arguments
  | _, _, .inr child, _, lowering => fun _ arguments => fallback (.inr child) lowering arguments
  | _, _, .ite condition left right, _, lowering =>
      fun _ arguments => fallback (.ite condition left right) lowering arguments
  | _, _, .nullary op, _, lowering => fun _ arguments => fallback (.nullary op) lowering arguments
  | _, _, .reduce op numeric tensor, _, lowering =>
      fun _ arguments => fallback (.reduce op numeric tensor) lowering arguments
  | _, _, .tabulate body, _, lowering =>
      fun _ arguments => fallback (.tabulate body) lowering arguments
  | _, _, .tensorIndex tensor index, _, lowering =>
      fun _ arguments => fallback (.tensorIndex tensor index) lowering arguments
  | _, _, .dotGeneral spec numeric valid lhs rhs, _, lowering =>
      fun _ arguments => fallback (Phrase.dotGeneral spec numeric valid lhs rhs) lowering arguments
  | _, _, .scatterAdd numeric baseTensor indices updates, _, lowering =>
      fun _ arguments => fallback (Phrase.scatterAdd numeric baseTensor indices updates) lowering arguments
  | _, _, .roll child, _, lowering => fun _ arguments => fallback (.roll child) lowering arguments
  | _, _, .unroll child same, frame, lowering =>
      fun _ arguments => do
        let data ← read child frame lowering _ .nil
        let viewed ← view data same
        Meaning.finish viewed arguments
  | _, _, .fold algebra tree same, _, lowering =>
      fun _ arguments => fallback (.fold algebra tree same) lowering arguments
  | _, _, .thunk code, _, lowering => fun _ arguments => fallback (.thunk code) lowering arguments
  | _, _, .argsNil, _, _ => ()
  | _, _, .argsCons _ _, _, _ => ()
  | _, _, .ret _, _, _ => ()
  | _, _, .prim _ _, _, _ => ()
  | _, _, .lift _, _, _ => ()
  | _, _, .bind _ _, _, _ => ()
  | _, _, .score _, _, _ => ()
  | _, _, .sumCases _ _ _, _, _ => ()
  | _, _, .superpose _ _, _, _ => ()
  | _, _, .mem _ _, _, _ => ()
  | _, _, .memRec _ _ _ _, _, _ => ()
  | _, _, .vmap _ _, _, _ => ()
  | _, _, .force _, _, _ => ()
  | _, _, .promote _, _, _ => ()
  | _, _, .fail, _, _ => ()
  | _, _, .fix _ _, _, _ => ()
  | _, _, .rankFix _ _ _ _, _, _ => ()
  | _, _, .foldM _ _ _, _, _ => ()
  | _, _, .normalizeTotal _, _, _ => ()

noncomputable section

/-! ### The laws of the empty part -/

theorem realLiteral_minus : base.rat (-1) = neg one :=
  (Construction.Dedekind.ofRat_neg 1).trans (congrArg neg Construction.Dedekind.ofRat_one)

theorem dot_comm : ∀ left right : List Carrier, dot left right = dot right left
  | [], right => by rw [dot_nil_left, dot_nil_right]
  | _ :: _, [] => rfl
  | first :: left, second :: right => by
      show add (mul first second) (dot left right) = add (mul second first) (dot right left)
      rw [dot_comm left right]
      real_grind

theorem _root_.RePPL.Inference.Marginal.Affine.Form.Part.slice_whole (values : Lookup)
    (nodes : List Carrier) : Form.Part.slice values nodes ⟨none, none, 0⟩ = some nodes :=
  rfl

/-- Where a part is empty, every part it masks is empty. -/
theorem _root_.RePPL.Inference.Marginal.Affine.Form.Part.slice_masked {values : Lookup}
    {nodes : List Carrier} {part other : Form.Part} (masked : part.masks other = true)
    (empty : part.slice values nodes = some []) {slice : List Carrier}
    (held : other.slice values nodes = some slice) : slice = [] := by
  obtain ⟨sameSkip, sameCut, later⟩ := of_decide_eq_true masked
  have sameBlock : other.block values nodes = part.block values nodes := by
    unfold Form.Part.block
    rw [sameSkip, sameCut]
  unfold Form.Part.slice at empty held
  rw [sameBlock] at held
  cases found : part.block values nodes with
  | none =>
      rw [found] at empty
      cases empty
  | some block =>
      rw [found] at empty held
      have short : block.drop part.taken = [] := Option.some.inj empty
      have read : block.drop other.taken = slice := Option.some.inj held
      rw [← read]
      exact List.drop_eq_nil_of_le (Nat.le_trans (List.drop_eq_nil_iff.mp short) later)

theorem offsetDenotes_unique {values : Lookup} :
    ∀ (offset : Option Nat) (first second : Carrier),
      Form.offsetDenotes values offset first →
        Form.offsetDenotes values offset second →
        first = second
  | none, _, _, firstHeld, secondHeld => (firstHeld : _ = zero).trans (secondHeld : _ = zero).symm
  | some _, _, _, firstHeld, secondHeld =>
      congrArg Subtype.val (Option.some.inj (firstHeld.symm.trans secondHeld))

theorem termsDenote_unique {values : Lookup} {nodes : List Carrier} :
    ∀ (terms : List (Form.Part × Nat)) (first second : Carrier),
      Form.termsDenote values nodes terms first →
        Form.termsDenote values nodes terms second →
        first = second
  | [], _, _, firstHeld, secondHeld => (firstHeld : _ = zero).trans (secondHeld : _ = zero).symm
  | _ :: rest, _, _, firstHeld, secondHeld => by
      obtain ⟨coefficients, slice, others, rowHeld, sliceHeld, restHeld, rfl⟩ := firstHeld
      obtain ⟨coefficients', slice', others', rowHeld', sliceHeld', restHeld', rfl⟩ := secondHeld
      have sameRow := congrArg reals (Option.some.inj (rowHeld.symm.trans rowHeld'))
      rw [reals_realList, reals_realList] at sameRow
      cases sameRow
      cases Option.some.inj (sliceHeld.symm.trans sliceHeld')
      rw [termsDenote_unique rest others others' restHeld restHeld']

/-- A form is one real at a reading. -/
theorem _root_.RePPL.Inference.Marginal.Affine.Form.denotes_unique {values : Lookup}
    {nodes : List Carrier} (form : Form) {first second : Carrier}
    (firstHeld : form.Denotes values nodes first) (secondHeld : form.Denotes values nodes second) :
    first = second := by
  obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := firstHeld
  obtain ⟨offset', sum', offsetHeld', sumHeld', rfl⟩ := secondHeld
  rw [offsetDenotes_unique form.offset offset offset' offsetHeld offsetHeld',
    termsDenote_unique form.terms sum sum' sumHeld sumHeld']

theorem maskTerms_denote {values : Lookup} {nodes : List Carrier} (part : Form.Part)
    (empty : part.slice values nodes = some []) :
    ∀ (terms : List (Form.Part × Nat)) (real : Carrier),
      Form.termsDenote values nodes terms real →
        Form.termsDenote values nodes (maskTerms part terms) real
  | [], _, held => held
  | term :: rest, _, held => by
      obtain ⟨coefficients, slice, others, rowHeld, sliceHeld, restHeld, rfl⟩ := held
      have below := maskTerms_denote part empty rest others restHeld
      unfold maskTerms
      split
      · next masked =>
        have none := Form.Part.slice_masked masked empty sliceHeld
        rw [none, dot_nil_right, Form.zero_add]
        exact below
      · exact ⟨coefficients, slice, others, rowHeld, sliceHeld, below, rfl⟩

/-- Where a part is empty, a form is the real its mask is. -/
theorem _root_.RePPL.Inference.Marginal.Affine.Form.mask_denotes {values : Lookup}
    {nodes : List Carrier} (part : Form.Part) (empty : part.slice values nodes = some [])
    (form : Form) (real : Carrier) (held : form.Denotes values nodes real) :
    (form.mask part).Denotes values nodes real := by
  obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := held
  exact ⟨offset, sum, offsetHeld, maskTerms_denote part empty form.terms sum sumHeld, rfl⟩

/-- The row of the literal `0`, where the table has it, is read at zero. -/
theorem _root_.RePPL.Inference.Marginal.Affine.Form.zeroed_denotes {env : Env base context}
    {table : Table context} {values : Lookup} {nodes : List Carrier}
    (above : Form.Above env table values) (form : Form) (real : Carrier)
    (held : form.Denotes values nodes real) :
    (form.zeroed (find zeroRow table.rows table.count)).Denotes values nodes real := by
  obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := held
  unfold Form.zeroed
  split
  · next row zeroAt offsetIs zeroIs =>
    split
    · next same =>
      subst same
      obtain ⟨ρ, valued, le⟩ := above
      have found : find zeroRow table.rows table.rows.length = some row := by
        rw [← table.counted]
        exact zeroIs
      obtain ⟨wanted, valueIs, read⟩ := find_reads env zeroRow table.rows row ρ found valued
      have isZero : wanted = Carrier.Stock.Real.realLift zero := by
        have evaluated := Option.some.inj valueIs
        rw [← evaluated]
        refine Subtype.ext ?_
        simp only [phrase_eval, LiteralForm.denote]
        exact rat_zero
      have stored : values row (.real .all) = some wanted := by
        refine le row (.real .all) wanted ?_
        show lookup (types table.rows) table.count ρ row (.real .all) = some wanted
        rw [table.counted]
        exact read
      rw [offsetIs] at offsetHeld
      have isOffset : offset = zero :=
        congrArg Subtype.val ((Option.some.inj ((offsetHeld : values row (.real .all) =
          some (Carrier.Stock.Real.realLift offset)).symm.trans stored)).trans isZero)
      subst isOffset
      exact ⟨zero, sum, rfl, sumHeld, rfl⟩
    · exact ⟨offset, sum, offsetHeld, sumHeld, rfl⟩
  · exact ⟨offset, sum, offsetHeld, sumHeld, rfl⟩

/-- A read list read is its cons branch, and where the part is empty its two
branches are one value. -/
theorem zeroFill_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {ty : Ty} (part : Form.Part) (empty full : Meaning ty),
      Form.Spec env (zeroFill part empty full) fun out values =>
        out = full ∧
          (part.slice values nodes = some [] →
            ∀ first second : ty.denote base,
              empty.Denotes values nodes first → full.Denotes values nodes second → first = second)
  | _, part, .form empty, .form full => by
      intro table result grown ran
      change zeroFillForms part empty full table = .ok (result, grown) at ran
      unfold zeroFillForms at ran
      dsimp only at ran
      split at ran
      · next same =>
        cases ran
        refine ⟨fun _ above => above, fun values above =>
          ⟨rfl, fun isEmpty first second emptyHeld fullHeld => ?_⟩⟩
        have emptyMasked := Form.zeroed_denotes above _ first.val
          (Form.mask_denotes part isEmpty empty first.val emptyHeld)
        have fullMasked := Form.zeroed_denotes above _ second.val
          (Form.mask_denotes part isEmpty full second.val fullHeld)
        rw [same] at fullMasked
        exact Subtype.ext (Form.denotes_unique _ emptyMasked fullMasked)
      · cases ran
  | _, _, .form _, .held _ => Form.Spec.refuse _
  | _, _, .part _, _ => Form.Spec.refuse _
  | _, _, .pair _ _ _, _ => Form.Spec.refuse _
  | _, _, .view _, _ => Form.Spec.refuse _
  | _, _, .held _, _ => Form.Spec.refuse _

theorem cell_spec (env : Env base context) (nodes : List Carrier) (part : Form.Part) :
    Form.Spec env (cell part) fun bound values =>
      ∀ list,
        part.slice values nodes = some list →
          bound.Denotes values nodes
            (Carrier.Stock.Real.realLift (list.headD zero), realList list.tail) := by
  unfold cell
  refine Form.Spec.bind _ (Meaning.leaf_spec env [] .nil _) fun unitRow =>
    Form.Spec.pure _ fun values read list held => ?_
  obtain ⟨pure, read⟩ := read
  have unitHeld : values unitRow (.list (.real .all)) = some (realList [one]) := by
    refine (read env rfl).trans (congrArg some ?_)
    refine (Surface.Derived.ListLaw.eval_consValue base pure env).trans ?_
    rw [Surface.Derived.ListLaw.eval_nilValue, denoteDecode_encode]
    simp only [phrase_eval, LiteralForm.denote]
    exact congrArg (fun real => denoteEncode base (.real .all) [real])
      (Subtype.ext Construction.Dedekind.ofRat_one)
  refine ⟨⟨zero, _, rfl, ⟨_, list, zero, unitHeld, held, rfl, rfl⟩, ?_⟩, ?_,
    fun _ same => by cases same⟩
  · cases list with
    | nil =>
        show zero = add zero (add (dot [one] []) zero)
        rw [dot_nil_right]
        real_grind
    | cons head tail =>
        show head = add zero (add (add (mul one head) (dot [] tail)) zero)
        rw [dot_nil_left]
        real_grind
  · unfold Form.Part.slice at held
    show (part.block values nodes).map (fun (block : List Carrier) => block.drop (part.taken + 1)) =
      some (reals (realList list.tail))
    rw [reals_realList]
    cases found : part.block values nodes with
    | none =>
        rw [found] at held
        cases held
    | some block =>
        rw [found] at held
        have read : block.drop part.taken = list := Option.some.inj held
        rw [← read]
        exact congrArg some List.tail_drop.symm

theorem viewOf_realList (list : List Carrier) :
    Meaning.viewOf (realList list) =
      match list with
      | [] => .inl ()
      | head :: tail => .inr (Carrier.Stock.Real.realLift head, realList tail) := by
  unfold Meaning.viewOf realList
  rw [denoteDecode_encode]
  cases list <;> rfl

/-- A viewed meaning denotes the unrolled value. -/
theorem view_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {children : Children} {fields : Fields children} {sort : Nat} {layer : Ty}
      (meaning : Meaning (.data children fields sort))
      (same : PLift (Ty.layer children fields sort = layer)),
      Form.Spec env (view meaning same) fun out values =>
        ∀ {scope : Ctx} (child : Val scope (.data children fields sort))
          (pure : Pure (Phrase.unroll child same)) (σ : Env base scope),
          meaning.Denotes values nodes (child.eval base (Pure.right pure) σ) →
            out.Denotes values nodes ((Phrase.unroll child same).eval base pure σ)
  | _, _, _, _, .part part, ⟨rfl⟩ => by
      simp only [view]
      refine Form.Spec.pure _ fun values scope child pure σ held => ⟨_, held, ?_⟩
      rw [realList_reals]
      refine (Surface.Derived.ListLaw.eval_viewValue base pure σ).trans ?_
      unfold Meaning.viewOf
      cases denoteDecode base (.real .all) (child.eval base (Pure.right pure) σ) <;> rfl
  | children, fields, sort, layer, .held row, same => by
      simp only [view]
      refine Form.Spec.bind _ (Meaning.leaf_spec env _ _ _) fun viewed =>
        Form.Spec.pure _ fun values read scope child pure σ held => ?_
      obtain ⟨leafPure, read⟩ := read
      have got := read (child.eval base (Pure.right pure) σ, env) (by
        show ((values row (.data children fields sort)).bind fun head =>
            (some env).bind fun below => some (head, below)) = _
        rw [held]
        rfl)
      refine Meaning.ofRow_denotes layer viewed _ (got.trans (congrArg some ?_))
      simp only [phrase_eval, Var.get]

/-- A viewed part's payloads: where the part is empty the empty branch's
payload is the unit row and the cons branch's payload still has a value, and
elsewhere the cons branch's payload is the first entry and the rest. -/
theorem payloads_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {left right : Ty} (meaning : Meaning (.sum left right)),
      Form.Spec env (payloads meaning) fun found values =>
        ∀ part unitRow bound,
          found = some (part, unitRow, bound) →
            ∀ value : left.denote base ⊕ right.denote base,
              meaning.Denotes values nodes value →
                (∃ payload,
                    value = .inl payload ∧
                      values unitRow left = some payload ∧
                      part.slice values nodes = some [] ∧
                      ∃ filled : right.denote base, bound.Denotes values nodes filled) ∨
                  ∃ payload, value = .inr payload ∧ bound.Denotes values nodes payload
  | _, _, .view part => by
      simp only [payloads]
      refine Form.Spec.bind _ (Meaning.leaf_spec env [] .nil _) fun unitRow =>
        Form.Spec.bind _ (cell_spec env nodes part) fun bound =>
          Form.Spec.pure _ fun values cellStep read part' unitRow' bound' same value held => ?_
      cases same
      obtain ⟨pure, read⟩ := read
      obtain ⟨list, sliceHeld, rfl⟩ := held
      cases list with
      | nil =>
          exact .inl ⟨(), viewOf_realList [], read env rfl, sliceHeld, _, cellStep [] sliceHeld⟩
      | cons head tail =>
          exact .inr ⟨(Carrier.Stock.Real.realLift head, realList tail),
            viewOf_realList (head :: tail), cellStep (head :: tail) sliceHeld⟩
  | _, _, .held _ => by
      simp only [payloads]
      exact Form.Spec.pure _ fun values part unitRow bound same => by cases same

/-! ### The laws of the operations -/

theorem _root_.RePPL.Inference.Marginal.Affine.Form.product_spec (env : Env base context)
    (nodes : List Carrier) (left right : Form) :
    Form.Spec env (left.product right) fun form values =>
      ∀ first second,
        left.Denotes values nodes first →
          right.Denotes values nodes second →
          form.Denotes values nodes (mul first second) := by
  obtain ⟨leftOffset, leftTerms⟩ := left
  obtain ⟨rightOffset, rightTerms⟩ := right
  cases leftTerms with
  | nil =>
      cases leftOffset with
      | some factor =>
          simp only [Form.product]
          refine Form.Spec.weaken (Form.scale_spec env nodes factor _)
            fun form values step first second leftHeld rightHeld => ?_
          obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := leftHeld
          have isZero : sum = zero := sumHeld
          rw [isZero, Meaning.add_zero]
          exact step offset second offsetHeld rightHeld
      | none =>
          simp only [Form.product]
          refine Form.Spec.pure _ fun values first second leftHeld rightHeld => ?_
          obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := leftHeld
          have offsetZero : offset = zero := offsetHeld
          have sumZero : sum = zero := sumHeld
          rw [offsetZero, sumZero]
          exact ⟨zero, zero, rfl, rfl, by real_grind⟩
  | cons term rest =>
      cases rightTerms with
      | nil =>
          cases rightOffset with
          | some factor =>
              simp only [Form.product]
              refine Form.Spec.weaken (Form.scale_spec env nodes factor _)
                fun form values step first second leftHeld rightHeld => ?_
              obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := rightHeld
              have isZero : sum = zero := sumHeld
              have swap : mul first (Probability.Real.Construction.Dedekind.add offset sum) =
                  mul offset first := by
                rw [isZero]
                real_grind
              rw [swap]
              exact step offset first offsetHeld leftHeld
          | none =>
              simp only [Form.product]
              refine Form.Spec.pure _ fun values first second leftHeld rightHeld => ?_
              obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := rightHeld
              have offsetZero : offset = zero := offsetHeld
              have sumZero : sum = zero := sumHeld
              rw [offsetZero, sumZero]
              exact ⟨zero, zero, rfl, rfl, by real_grind⟩
      | cons _ _ =>
          simp only [Form.product]
          exact Form.Spec.refuse _

theorem _root_.RePPL.Inference.Marginal.Affine.Form.negate_spec (env : Env base context)
    (nodes : List Carrier) (form : Form) :
    Form.Spec env form.negate fun negated values =>
      ∀ real, form.Denotes values nodes real → negated.Denotes values nodes (neg real) := by
  unfold Form.negate
  refine Form.Spec.bind _ (Meaning.leaf_spec env [] .nil _) fun minus =>
    Form.Spec.weaken (Form.scale_spec env nodes minus form)
      fun negated values step read real held => ?_
  obtain ⟨pure, read⟩ := read
  have minusHeld : values minus (.real .all) = some (Carrier.Stock.Real.realLift (neg one)) := by
    refine (read env rfl).trans (congrArg some (Subtype.ext ?_))
    simp only [phrase_eval, LiteralForm.denote]
    exact realLiteral_minus
  have same : neg real = mul (neg one) real := by real_grind
  rw [same]
  exact step (neg one) real minusHeld held

theorem binaryLeaf_spec (env : Env base context) (nodes : List Carrier) {left right result : Ty}
    (op : BinaryOp left right result) (first : Meaning left) (second : Meaning right) :
    Form.Spec env (binaryLeaf op first second) fun out values =>
      ∀ one other,
        first.Denotes values nodes one →
          second.Denotes values nodes other →
          out.Denotes values nodes (op.eval base one other) := by
  simp only [binaryLeaf]
  refine Form.Spec.bind _ (Meaning.row?_spec env nodes first) fun firstRow =>
    Form.Spec.bind _ (Meaning.row?_spec env nodes second) fun secondRow => ?_
  split
  · next firstStored secondStored =>
    refine Form.Spec.bind _ (Meaning.leaf_spec env _ _ _) fun row =>
      Form.Spec.pure _ fun values read secondStep firstStep one other firstHeld secondHeld => ?_
    obtain ⟨pure, read⟩ := read
    refine Meaning.ofRow_denotes result row _
      ((read (one, (other, env)) ?_).trans (by simp only [phrase_eval, Var.get]))
    show ((values firstStored left).bind fun head =>
      ((values secondStored right).bind fun next =>
        (some env).bind fun below => some (next, below)).bind
          fun below => some (head, below)) = _
    rw [firstStep one firstHeld firstStored rfl, secondStep other secondHeld secondStored rfl]
    rfl
  · exact Form.Spec.refuse _

theorem binary_spec (env : Env base context) (nodes : List Carrier) {left right result : Ty}
    (op : BinaryOp left right result) (first : Meaning left) (second : Meaning right) :
    Form.Spec env (binary op first second) fun out values =>
      ∀ one other,
        first.Denotes values nodes one →
          second.Denotes values nodes other →
          out.Denotes values nodes (op.eval base one other) := by
  cases op with
  | add row =>
      simp only [binary]
      split
      · next all =>
        obtain ⟨rfl, rfl, rfl⟩ := all
        exact Form.Spec.bind _ (Form.add_spec env nodes _ _) fun sum =>
          Form.Spec.pure _ fun values step one other firstHeld secondHeld =>
            step one.val other.val (Meaning.asForm_denotes first one firstHeld)
              (Meaning.asForm_denotes second other secondHeld)
      · exact binaryLeaf_spec env nodes _ first second
  | sub =>
      simp only [binary]
      refine Form.Spec.bind _ (Form.negate_spec env nodes _) fun negated =>
        Form.Spec.bind _ (Form.add_spec env nodes _ _) fun difference =>
          Form.Spec.pure _ fun values addStep negateStep one other firstHeld secondHeld => ?_
      have summed := addStep one.val (neg other.val) (Meaning.asForm_denotes first one firstHeld)
        (negateStep other.val (Meaning.asForm_denotes second other secondHeld))
      have same : sub one.val other.val = add one.val (neg other.val) := by real_grind
      show difference.Denotes values nodes (sub one.val other.val)
      rw [same]
      exact summed
  | mul row =>
      simp only [binary]
      split
      · next all =>
        obtain ⟨rfl, rfl, rfl⟩ := all
        exact Form.Spec.bind _ (Form.product_spec env nodes _ _) fun product =>
          Form.Spec.pure _ fun values step one other firstHeld secondHeld =>
            step one.val other.val (Meaning.asForm_denotes first one firstHeld)
              (Meaning.asForm_denotes second other secondHeld)
      · exact binaryLeaf_spec env nodes _ first second
  | _ => exact binaryLeaf_spec env nodes _ first second

theorem unaryLeaf_spec (env : Env base context) (nodes : List Carrier) {operand result : Ty}
    (op : UnaryOp operand result) (child : Meaning operand) :
    Form.Spec env (unaryLeaf op child) fun out values =>
      ∀ value,
        child.Denotes values nodes value → out.Denotes values nodes (op.eval base value) := by
  simp only [unaryLeaf]
  refine Form.Spec.bind _ (Meaning.row?_spec env nodes child) fun childRow => ?_
  split
  · next stored =>
    refine Form.Spec.bind _ (Meaning.leaf_spec env _ _ _) fun made =>
      Form.Spec.pure _ fun values read childStep value held => ?_
    obtain ⟨pure, read⟩ := read
    refine Meaning.ofRow_denotes result made _
      ((read (value, env) ?_).trans (by simp only [phrase_eval, Var.get]))
    show ((values stored operand).bind fun head =>
      (some env).bind fun below => some (head, below)) = _
    rw [childStep value held stored rfl]
    rfl
  · exact Form.Spec.refuse _

theorem unary_spec (env : Env base context) (nodes : List Carrier) {operand result : Ty}
    (op : UnaryOp operand result) (child : Meaning operand) :
    Form.Spec env (unary op child) fun out values =>
      ∀ value,
        child.Denotes values nodes value → out.Denotes values nodes (op.eval base value) := by
  cases op with
  | neg =>
      simp only [unary]
      exact Form.Spec.bind _ (Form.negate_spec env nodes _) fun negated =>
        Form.Spec.pure _ fun values step value held =>
          step value.val (Meaning.asForm_denotes child value held)
  | _ => exact unaryLeaf_spec env nodes _ child

/-! ### The laws of the list functions -/

theorem _root_.RePPL.Inference.Marginal.Affine.Form.Part.slice_skip {values : Lookup}
    {nodes : List Carrier} {ruler : Nat} {lengths : (Ty.list Form.Ruler).denote base}
    (held : values ruler (.list Form.Ruler) = some lengths) :
    Form.Part.slice values nodes ⟨some ruler, none, 0⟩ =
      some (nodes.drop (denoteDecode base Form.Ruler lengths).length) := by
  show (((values ruler (.list Form.Ruler)).map fun (ruler : (Ty.list Form.Ruler).denote base) =>
          nodes.drop (denoteDecode base Form.Ruler ruler).length).bind
        fun past => some past).map
      (fun (block : List Carrier) => block.drop 0) = _
  rw [held]
  rfl

theorem _root_.RePPL.Inference.Marginal.Affine.Form.Part.slice_cut {values : Lookup}
    {nodes : List Carrier} {ruler : Nat} {lengths : (Ty.list Form.Ruler).denote base}
    (held : values ruler (.list Form.Ruler) = some lengths) (skip : Option Nat)
    {list : List Carrier} (read : Form.Part.slice values nodes ⟨skip, none, 0⟩ = some list) :
    Form.Part.slice values nodes ⟨skip, some ruler, 0⟩ =
      some (list.take (denoteDecode base Form.Ruler lengths).length) := by
  cases skip with
  | none =>
      cases (Option.some.inj read : nodes = list)
      show ((some nodes).bind fun past =>
            (values ruler (.list Form.Ruler)).map fun (ruler : (Ty.list Form.Ruler).denote base) =>
              past.take (denoteDecode base Form.Ruler ruler).length).map
          (fun (block : List Carrier) => block.drop 0) = _
      rw [held]
      rfl
  | some skipped =>
      have unfolded :
          (((values skipped (.list Form.Ruler)).map
                    fun (ruler : (Ty.list Form.Ruler).denote base) =>
                      nodes.drop (denoteDecode base Form.Ruler ruler).length).bind
                  fun past => some past).map
                (fun (block : List Carrier) => block.drop 0) = some list := read
      show (((values skipped (.list Form.Ruler)).map
              fun (ruler : (Ty.list Form.Ruler).denote base) =>
                nodes.drop (denoteDecode base Form.Ruler ruler).length).bind
            fun past =>
              (values ruler (.list Form.Ruler)).map
                fun (ruler : (Ty.list Form.Ruler).denote base) =>
                  past.take (denoteDecode base Form.Ruler ruler).length).map
          (fun (block : List Carrier) => block.drop 0) = _
      cases found : values skipped (.list Form.Ruler) with
      | none =>
          rw [found] at unfolded
          cases unfolded
      | some passed =>
          rw [found] at unfolded
          cases (Option.some.inj unfolded : nodes.drop (denoteDecode base Form.Ruler passed).length = list)
          rw [held]
          rfl

theorem alongSpecial_sound {values : Lookup} {nodes : List Carrier} {scope : Ctx}
    (function : Val scope
      (.arrow (.list Form.Ruler) (.arrow (.list (.real .all)) (.list (.real .all)))))
    (ruler : Nat) (part : Form.Part) (out : Meaning (.list (.real .all)))
    (found : alongSpecial function ruler part = some out) (σ : Env base scope)
    (pure : Pure function) (left : (Ty.list Form.Ruler).denote base)
    (right : (Ty.list (.real .all)).denote base)
    (leftHeld : values ruler (.list Form.Ruler) = some left)
    (rightHeld : part.slice values nodes = some (reals right)) :
    out.Denotes values nodes (function.eval base pure σ left right) := by
  unfold alongSpecial at found
  split at found
  · next isDrop =>
    cases Option.some.inj found
    cases Ch.Syntax.Walk.Same.sameFold_sound _ _ isDrop.1
    have whole := rightHeld
    rw [isDrop.2] at whole
    have nodesIs : nodes = reals right := Option.some.inj whole
    show Form.Part.slice values nodes ⟨some ruler, none, 0⟩ = some (reals _)
    rw [Form.Part.slice_skip leftHeld, nodesIs]
    unfold reals
    rw [dropAlongFn_eval, List.map_drop]
  · split at found
    · next isTake =>
      cases Option.some.inj found
      cases Ch.Syntax.Walk.Same.sameFold_sound _ _ isTake.1
      obtain ⟨skip, cut, taken⟩ := part
      cases (isTake.2.1 : cut = none)
      cases (isTake.2.2 : taken = 0)
      show Form.Part.slice values nodes ⟨skip, some ruler, 0⟩ = some (reals _)
      rw [Form.Part.slice_cut leftHeld skip rightHeld]
      unfold reals
      rw [takeAlongFn_eval, List.map_take]
    · cases found

theorem dotSpecial_sound {values : Lookup} {nodes : List Carrier} {scope : Ctx}
    (function : Val scope (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.real .all))))
    (coefficients : Nat) (part : Form.Part) (out : Meaning (.real .all))
    (found : dotSpecial function coefficients part = some out) (σ : Env base scope)
    (pure : Pure function) (stored sliced : (Ty.list (.real .all)).denote base)
    (storedHeld : values coefficients (.list (.real .all)) = some stored)
    (slicedHeld : part.slice values nodes = some (reals sliced)) :
    out.Denotes values nodes (function.eval base pure σ stored sliced) ∧
      out.Denotes values nodes (function.eval base pure σ sliced stored) := by
  unfold dotSpecial at found
  split at found
  · next isDot =>
    cases Option.some.inj found
    cases Ch.Syntax.Walk.Same.sameFold_sound _ _ isDot
    have coefficientsHeld : values coefficients (.list (.real .all)) =
        some (realList (reals stored)) := by
      rw [realList_reals]
      exact storedHeld
    refine ⟨?_, ?_⟩
    · show Form.Denotes values nodes ⟨none, [(part, coefficients)]⟩
        (dotFn.eval base pure σ stored sliced).val
      rw [← realList_reals stored, ← realList_reals sliced, dotFn_eval]
      exact ⟨zero, _, rfl, ⟨reals stored, reals sliced, zero, coefficientsHeld, slicedHeld, rfl, rfl⟩,
        by real_grind⟩
    · show Form.Denotes values nodes ⟨none, [(part, coefficients)]⟩
        (dotFn.eval base pure σ sliced stored).val
      rw [← realList_reals stored, ← realList_reals sliced, dotFn_eval, dot_comm]
      exact ⟨zero, _, rfl, ⟨reals stored, reals sliced, zero, coefficientsHeld, slicedHeld, rfl, rfl⟩,
        by real_grind⟩
  · cases found

/-- A list function read on a part is the function's value. -/
theorem special_sound {values : Lookup} {nodes : List Carrier} {scope : Ctx} :
    ∀ {first second result : Ty} (function : Val scope (.arrow first (.arrow second result)))
      (one : Meaning first) (other : Meaning second) (out : Meaning result),
      special function one other = some out →
        ∀ (σ : Env base scope) (pure : Pure function) (left : first.denote base)
          (right : second.denote base),
          one.Denotes values nodes left →
            other.Denotes values nodes right →
            out.Denotes values nodes (function.eval base pure σ left right) := by
  intro first second result function one other out found σ pure left right leftHeld rightHeld
  unfold special at found
  split at found
  · next stored part =>
    split at found
    · next along =>
      obtain ⟨rfl, rfl⟩ := along
      exact alongSpecial_sound function stored part out found σ pure left right leftHeld rightHeld
    · split at found
      · next dotted =>
        obtain ⟨rfl, rfl⟩ := dotted
        exact (dotSpecial_sound function stored part out found σ pure left right leftHeld
          rightHeld).1
      · cases found
  · next part stored =>
    split at found
    · next dotted =>
      obtain ⟨rfl, rfl⟩ := dotted
      exact (dotSpecial_sound function stored part out found σ pure right left rightHeld
        leftHeld).2
    · cases found
  · cases found

theorem shortcut_spec (env : Env base context) (nodes : List Carrier) {scope : Ctx} :
    ∀ {first result final : Ty} (function : Val scope (.arrow first result)) (value : Meaning first)
      (arguments : Meaning.Args result final) (step : Form.M context (Meaning final)),
      shortcut function value arguments = some step → Form.Spec env step fun out values =>
        ∀ (σ : Env base scope) (pure : Pure function) (argument : first.denote base),
          value.Denotes values nodes argument →
            ∀ answer,
              arguments.Denotes values nodes (function.eval base pure σ argument) answer →
                out.Denotes values nodes answer
  | _, _, _, _, _, .nil, _, found => by cases found
  | _, _, _, function, value, .cons second rest, step, found => by
      simp only [shortcut] at found
      cases read : special function value second with
      | none =>
          rw [read] at found
          cases found
      | some meaning =>
          rw [read] at found
          cases Option.some.inj found
          refine Form.Spec.weaken (Meaning.finish_spec env nodes meaning rest)
            fun out values finished σ pure argument held answer applies => ?_
          obtain ⟨next, nextHeld, restHeld⟩ := applies
          exact finished _ answer
            (special_sound function value second meaning read σ pure argument next held nextHeld)
            restHeld

/-! ### The law of the scope -/

/-- The scope's meanings denote an environment's values. -/
def Scope.Holds (values : Lookup) (nodes : List Carrier) (env : Env base context) :
    {scope : Ctx} → Scope context scope → Env base scope → Prop
  | _, .start, σ => σ = (realList nodes, env)
  | _, .push meaning below, σ =>
      meaning.Denotes values nodes σ.1 ∧ Scope.Holds values nodes env below σ.2

theorem Scope.lookup_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {scope : Ctx} {ty : Ty} (frame : Scope context scope) (boundVar : Var scope ty),
      Form.Spec env (frame.lookup boundVar) fun meaning values =>
        ∀ σ, frame.Holds values nodes env σ → meaning.Denotes values nodes (boundVar.get base σ)
  | _, _, .start, .head => by
      refine Form.Spec.pure _ fun values σ holds => ?_
      cases (holds : σ = (realList nodes, env))
      show Form.Part.slice values nodes ⟨none, none, 0⟩ = some (reals (realList nodes))
      rw [reals_realList]
      exact Form.Part.slice_whole values nodes
  | _, ty, .start, .tail boundVar => by
      refine Form.Spec.bind _ (Meaning.leaf_spec env [] .nil _) fun row =>
        Form.Spec.pure _ fun values read σ holds => ?_
      obtain ⟨pure, read⟩ := read
      cases (holds : σ = (realList nodes, env))
      have held := read env rfl
      simp only [phrase_eval] at held
      exact Meaning.ofRow_denotes ty row _ held
  | _, _, .push meaning _, .head => by
      simp only [Scope.lookup]
      exact Form.Spec.pure _ fun values σ holds => holds.1
  | _, _, .push _ below, .tail boundVar => by
      simp only [Scope.lookup]
      exact Form.Spec.weaken (Scope.lookup_spec env nodes below boundVar)
        fun meaning values step σ holds => step σ.2 holds.2

theorem _root_.RePPL.Inference.Marginal.Affine.Meaning.Lowering.root_agrees (values : Lookup)
    (env : Env base context) :
    (Meaning.Lowering.root : Meaning.Lowering context context).Agrees values env env := by
  show some env = some (Renaming.eval base (asRenaming fun _ image => image) env)
  refine congrArg some ?_
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate, asRenaming]

theorem _root_.RePPL.Inference.Marginal.Affine.Meaning.Lowering.start_agrees (values : Lookup)
    (env : Env base context) (nodes : List Carrier) :
    (Meaning.Lowering.start : Meaning.Lowering context (.list (.real .all) :: context)).Agrees
      values env (realList nodes, env) :=
  Meaning.Lowering.skip_agrees (bound := .list (.real .all)) Meaning.Lowering.root (realList nodes)
    (Meaning.Lowering.root_agrees values env)

/-! ### The law of the pass -/

/-- The arguments of a function value have a result at any other function. -/
theorem _root_.RePPL.Inference.Marginal.Affine.Meaning.Args.total {values : Lookup}
    {nodes : List Carrier} :
    ∀ {ty final : Ty} (arguments : Meaning.Args ty final) (function other : ty.denote base)
      (result : final.denote base),
      arguments.Denotes values nodes function result →
        ∃ answer, arguments.Denotes values nodes other answer
  | _, _, .nil, _, other, _, _ => ⟨other, rfl⟩
  | _, _, .cons _ rest, function, other, result, held => by
      obtain ⟨value, valueHeld, restHeld⟩ := held
      obtain ⟨answer, answerHeld⟩ := Meaning.Args.total rest (function value) (other value) result restHeld
      exact ⟨answer, value, valueHeld, answerHeld⟩

/-- What a read's meaning is: the term's value at the arguments, at every
environment the scope's meanings and the lowering's rows denote. -/
def Reads (env : Env base context) (nodes : List Carrier) {scope : Ctx} {ty final : Ty}
    (term : Val scope ty) (frame : Scope context scope) (lowering : Meaning.Lowering context scope)
    (arguments : Meaning.Args ty final) (out : Meaning final) (values : Lookup) : Prop :=
  ∀ (σ : Env base scope) (pure : Pure term),
    frame.Holds values nodes env σ →
      lowering.Agrees values env σ →
      ∀ result,
        arguments.Denotes values nodes (term.eval base pure σ) result →
          out.Denotes values nodes result

/-- A term read at no argument is its value. -/
theorem Reads.value {env : Env base context} {nodes : List Carrier} {scope : Ctx} {ty : Ty}
    {term : Val scope ty} {frame : Scope context scope} {lowering : Meaning.Lowering context scope}
    {out : Meaning ty} {values : Lookup}
    (reads : Reads env nodes term frame lowering .nil out values) (σ : Env base scope)
    (pure : Pure term) (holds : frame.Holds values nodes env σ)
    (agrees : lowering.Agrees values env σ) : out.Denotes values nodes (term.eval base pure σ) :=
  reads σ pure holds agrees _ (by
    show term.eval base pure σ = term.eval base pure σ
    rfl)

theorem fallback_spec (env : Env base context) (nodes : List Carrier) {scope : Ctx} {ty final : Ty}
    (term : Val scope ty) (frame : Scope context scope) (lowering : Meaning.Lowering context scope)
    (arguments : Meaning.Args ty final) :
    Form.Spec env (fallback term lowering arguments)
      (Reads env nodes term frame lowering arguments) := by
  unfold fallback
  exact Form.Spec.bind _ (Meaning.lowerLeaf_spec env nodes term lowering) fun meaning =>
    Form.Spec.weaken (Meaning.finish_spec env nodes meaning arguments)
      fun out values finished lowered σ pure _ agrees result applies =>
        finished _ result (lowered σ pure agrees) applies

/-- A literal read is the literal's value. -/
theorem readLiteral_spec (env : Env base context) (nodes : List Carrier) {scope : Ctx}
    {ty final : Ty} (form : LiteralForm .top ty) (value : form.Carrier)
    (frame : Scope context scope) (lowering : Meaning.Lowering context scope)
    (arguments : Meaning.Args ty final) :
    Form.Spec env (readLiteral form value lowering arguments)
      (Reads env nodes (.literal form value) frame lowering arguments) := by
  cases form with
  | real d =>
      unfold readLiteral
      dsimp only
      split
      · next all =>
        subst all
        dsimp only
        split
        · next isZero =>
          refine Form.Spec.weaken (Meaning.finish_spec env nodes _ arguments)
            fun out values finished σ pure holds agrees result applies =>
              finished (LiteralForm.denote base (.real .all) value) result ?_
                (by simp only [phrase_eval] at applies; exact applies)
          show Form.Denotes values nodes ⟨none, []⟩ (base.rat value.val)
          rw [isZero, rat_zero]
          exact ⟨zero, zero, rfl, rfl, (Meaning.add_zero zero).symm⟩
        · refine Form.Spec.bind _ (Meaning.leaf_spec env [] .nil _) fun row =>
            Form.Spec.weaken (Meaning.finish_spec env nodes _ arguments)
              fun out values finished read σ pure holds agrees result applies =>
                finished (LiteralForm.denote base (.real .all) value) result ?_
                  (by simp only [phrase_eval] at applies; exact applies)
          obtain ⟨leafPure, read⟩ := read
          have held := read env rfl
          simp only [phrase_eval] at held
          exact ⟨_, zero, held, rfl, (Meaning.add_zero _).symm⟩
      · exact fallback_spec env nodes _ frame lowering arguments
  | bool | nat | index _ | tensor _ _ | atom =>
      exact fallback_spec env nodes _ frame lowering arguments

/-- The law of `read` at a judgment. -/
@[reducible] def Law (env : Env base context) (nodes : List Carrier) {scope : Ctx} :
    {judgment : Judgment} →
      Phrase scope judgment →
      Scope context scope →
      Meaning.Lowering context scope →
      Prop
  | .val _, term, frame, lowering =>
      ∀ (final : Ty) (arguments : Meaning.Args _ final),
        Form.Spec env (read term frame lowering final arguments)
          (Reads env nodes term frame lowering arguments)
  | .code _ _, _, _, _ => True
  | .args _, _, _, _ => True

/-- A read's meaning denotes the term's value. -/
theorem read_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {scope : Ctx} {judgment : Judgment} (term : Phrase scope judgment)
      (frame : Scope context scope) (lowering : Meaning.Lowering context scope),
      Law env nodes term frame lowering
  | _, _, .var boundVar, frame, lowering => by
      intro final arguments
      simp only [read]
      exact Form.Spec.bind _ (Scope.lookup_spec env nodes frame boundVar) fun meaning =>
        Form.Spec.weaken (Meaning.finish_spec env nodes meaning arguments)
          fun out values finished looked σ pure holds agrees result applies =>
            finished _ result (looked σ holds)
              (by simp only [phrase_eval] at applies; exact applies)
  | _, _, .pair left right, frame, lowering => by
      intro final arguments
      have leftLaw := read_spec env nodes left frame lowering _ .nil
      have rightLaw := read_spec env nodes right frame lowering _ .nil
      simp only [read]
      exact Form.Spec.bind _ leftLaw fun first =>
        Form.Spec.bind _ rightLaw fun second =>
          Form.Spec.bind _ (Meaning.pairOf_spec env nodes first second) fun both =>
            Form.Spec.weaken (Meaning.finish_spec env nodes both arguments)
              fun out values finished paired rightRead leftRead σ pure holds agrees result applies =>
                finished (left.eval base (Pure.left pure) σ, right.eval base (Pure.right pure) σ)
                  result
                  (paired _
                    ⟨Reads.value leftRead σ (Pure.left pure) holds agrees,
                      Reads.value rightRead σ (Pure.right pure) holds agrees,
                      fun _ same => by cases same⟩)
                  (by simp only [phrase_eval] at applies; exact applies)
  | _, _, .projectFirst child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Form.Spec.bind _ childLaw fun both =>
        Form.Spec.bind _ (Meaning.first_spec env nodes both) fun first =>
          Form.Spec.weaken (Meaning.finish_spec env nodes first arguments)
            fun out values finished projected childRead σ pure holds agrees result applies =>
              finished _ result
                (projected _ (Reads.value childRead σ (Pure.right (Pure.right pure)) holds agrees))
                (by simp only [phrase_eval] at applies; exact applies)
  | _, _, .projectSecond child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Form.Spec.bind _ childLaw fun both =>
        Form.Spec.bind _ (Meaning.second_spec env nodes both) fun second =>
          Form.Spec.weaken (Meaning.finish_spec env nodes second arguments)
            fun out values finished projected childRead σ pure holds agrees result applies =>
              finished _ result
                (projected _ (Reads.value childRead σ (Pure.right (Pure.right pure)) holds agrees))
                (by simp only [phrase_eval] at applies; exact applies)
  | _, _, .binary op left right, frame, lowering => by
      intro final arguments
      have leftLaw := read_spec env nodes left frame lowering _ .nil
      have rightLaw := read_spec env nodes right frame lowering _ .nil
      simp only [read]
      exact Form.Spec.bind _ leftLaw fun first =>
        Form.Spec.bind _ rightLaw fun second =>
          Form.Spec.bind _ (binary_spec env nodes op first second) fun made =>
            Form.Spec.weaken (Meaning.finish_spec env nodes made arguments)
              fun out values finished applied rightRead leftRead σ pure holds agrees result applies =>
                finished _ result
                  (applied _ _ (Reads.value leftRead σ (Pure.left pure) holds agrees)
                    (Reads.value rightRead σ (Pure.right pure) holds agrees))
                  (by simp only [phrase_eval] at applies; exact applies)
  | _, _, .unary op child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Form.Spec.bind _ childLaw fun operand =>
        Form.Spec.bind _ (unary_spec env nodes op operand) fun made =>
          Form.Spec.weaken (Meaning.finish_spec env nodes made arguments)
            fun out values finished applied childRead σ pure holds agrees result applies =>
              finished _ result (applied _ (Reads.value childRead σ pure holds agrees))
                (by simp only [phrase_eval] at applies; exact applies)
  | _, _, .lam (argument := bound) body, frame, lowering => by
      intro final arguments
      have keptLaw := fun (row : Nat) (rest : Meaning.Args _ final) =>
        read_spec env nodes body (.push (Meaning.ofRow bound row) frame) (lowering.keep row) _ rest
      have skippedLaw := fun (argument : Meaning bound) (rest : Meaning.Args _ final) =>
        read_spec env nodes body (.push argument frame) lowering.skip _ rest
      cases arguments with
      | nil =>
          simp only [read]
          exact fallback_spec env nodes _ frame lowering .nil
      | cons argument rest =>
          simp only [read]
          refine Form.Spec.bind _ (Meaning.row?_spec env nodes argument) fun argumentRow => ?_
          split
          · next row =>
            refine Form.Spec.weaken (keptLaw row rest)
              fun out values bodyRead rowRead σ pure holds agrees result applies => ?_
            obtain ⟨value, valueHeld, restHeld⟩ := applies
            have stored := rowRead value valueHeld row rfl
            exact bodyRead (value, σ) (Pure.right (Pure.right pure))
              ⟨Meaning.ofRow_denotes bound row value stored, holds⟩
              (lowering.keep_agrees row value agrees stored) result
              (by simp only [phrase_eval] at restHeld; exact restHeld)
          · refine Form.Spec.weaken (skippedLaw argument rest)
              fun out values bodyRead rowRead σ pure holds agrees result applies => ?_
            obtain ⟨value, valueHeld, restHeld⟩ := applies
            exact bodyRead (value, σ) (Pure.right (Pure.right pure)) ⟨valueHeld, holds⟩
              (lowering.skip_agrees value agrees) result
              (by simp only [phrase_eval] at restHeld; exact restHeld)
  | _, _, .app function argument, frame, lowering => by
      intro final arguments
      have argumentLaw := read_spec env nodes argument frame lowering _ .nil
      have functionLaw := fun value =>
        read_spec env nodes function frame lowering _ (.cons value arguments)
      simp only [read]
      refine Form.Spec.bind _ argumentLaw fun value => ?_
      split
      · next step found =>
        exact Form.Spec.weaken (shortcut_spec env nodes function value arguments step found)
          fun out values short argumentRead σ pure holds agrees result applies =>
            short σ (Pure.left pure) _ (Reads.value argumentRead σ (Pure.right pure) holds agrees)
              result (by simp only [phrase_eval] at applies; exact applies)
      · exact Form.Spec.weaken (functionLaw value)
          fun out values functionRead argumentRead σ pure holds agrees result applies =>
            functionRead σ (Pure.left pure) holds agrees result
              ⟨_, Reads.value argumentRead σ (Pure.right pure) holds agrees,
                by simp only [phrase_eval] at applies; exact applies⟩
  | _, _, .valueSumCases scrutinee onLeft onRight, frame, lowering => by
      intro final arguments
      have scrutineeLaw := read_spec env nodes scrutinee frame lowering _ .nil
      have emptyLaw := fun (unitRow : Nat) =>
        read_spec env nodes onLeft (.push (.held unitRow) frame) (lowering.keep unitRow) _ arguments
      have fullLaw := fun bound =>
        read_spec env nodes onRight (.push bound frame) lowering.skip _ arguments
      simp only [read]
      refine Form.Spec.bind _ scrutineeLaw fun scrutineeMeaning =>
        Form.Spec.bind _ (payloads_spec env nodes scrutineeMeaning) fun found => ?_
      split
      · next part unitRow bound =>
        refine Form.Spec.bind _ (emptyLaw unitRow) fun empty =>
          Form.Spec.bind _ (fullLaw bound) fun full =>
            Form.Spec.weaken (zeroFill_spec env nodes part empty full)
              fun out values filled fullRead emptyRead payloadRead scrutineeRead σ pure holds
                agrees result applies => ?_
        obtain ⟨rfl, same⟩ := filled
        have scrutineeHeld := Reads.value scrutineeRead σ (Pure.left pure) holds agrees
        rw [Val.eval_sumCases] at applies
        rcases payloadRead part unitRow bound rfl _ scrutineeHeld with
          ⟨payload, isLeft, unitHeld, isEmpty, zeroed, zeroedHeld⟩ | ⟨payload, isRight, boundHeld⟩
        · rw [isLeft] at applies
          have emptyHeld := emptyRead (payload, σ) (Pure.left (Pure.right pure))
            ⟨unitHeld, holds⟩ (lowering.keep_agrees unitRow payload agrees unitHeld) result
            applies
          obtain ⟨answer, answerHeld⟩ := Meaning.Args.total arguments _
            (onRight.eval base (Pure.right (Pure.right pure)) (zeroed, σ)) result applies
          have fullHeld := fullRead (zeroed, σ) (Pure.right (Pure.right pure))
            ⟨zeroedHeld, holds⟩ (lowering.skip_agrees zeroed agrees) answer answerHeld
          rw [same isEmpty result answer emptyHeld fullHeld]
          exact fullHeld
        · rw [isRight] at applies
          exact fullRead (payload, σ) (Pure.right (Pure.right pure)) ⟨boundHeld, holds⟩
            (lowering.skip_agrees payload agrees) result applies
      · exact Form.Spec.weaken (fallback_spec env nodes _ frame lowering arguments)
          fun out values reads _ _ => reads
  | _, _, .unit, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .atomEq _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .indexEq _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .indexArith _ _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .literal form value, frame, lowering => by
      intro final arguments
      simp only [read]
      exact readLiteral_spec env nodes form value frame lowering arguments
  | _, _, .inl _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .inr _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .ite _ _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .nullary _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .reduce _ _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .tabulate _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .tensorIndex _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .dotGeneral _ _ _ _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .scatterAdd _ _ _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .unroll child same, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Form.Spec.bind _ childLaw fun data =>
        Form.Spec.bind _ (view_spec env nodes data same) fun viewed =>
          Form.Spec.weaken (Meaning.finish_spec env nodes viewed arguments)
            fun out values finished seen childRead σ pure holds agrees result applies =>
              finished _ result
                (seen child pure σ (Reads.value childRead σ (Pure.right pure) holds agrees)) applies
  | _, _, .roll _, frame, lowering | _, _, .fold _ _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .thunk _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .argsNil, _, _ => trivial
  | _, _, .argsCons _ _, _, _ => trivial
  | _, _, .ret _, _, _ => trivial
  | _, _, .prim _ _, _, _ => trivial
  | _, _, .lift _, _, _ => trivial
  | _, _, .bind _ _, _, _ => trivial
  | _, _, .score _, _, _ => trivial
  | _, _, .sumCases _ _ _, _, _ => trivial
  | _, _, .superpose _ _, _, _ => trivial
  | _, _, .mem _ _, _, _ => trivial
  | _, _, .memRec _ _ _ _, _, _ => trivial
  | _, _, .vmap _ _, _, _ => trivial
  | _, _, .force _, _, _ => trivial
  | _, _, .promote _, _, _ => trivial
  | _, _, .fail, _, _ => trivial
  | _, _, .fix _ _, _, _ => trivial
  | _, _, .rankFix _ _ _ _, _, _ => trivial
  | _, _, .foldM _ _ _, _, _ => trivial
  | _, _, .normalizeTotal _, _, _ => trivial

end

end RePPL.Inference.Marginal.Affine.Read

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
