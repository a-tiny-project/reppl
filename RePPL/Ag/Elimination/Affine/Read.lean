import RePPL.Ag.Elimination.Affine.Meaning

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

namespace RePPL.Ag.Elimination.Affine

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag.Elimination.Table
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add mul neg sub zero one)
open Problib.Analysis.Gaussian (dot dot_nil_left dot_nil_right)
open Problib.Real
open RePPL.Functions (dotFn dotFn_eval realLiteral_zero)
open RePPL.Distributions.GaussianVector
  (takeAlongFn dropAlongFn takeAlongFn_eval dropAlongFn_eval realLiteral_one)

variable {context : Ctx}

/-! ### The empty part -/

/-- Whether `other` reads nothing when `part` is empty: the same rulers, and
at least as many entries passed. -/
def Part.masks (part other : Part) : Bool :=
  decide (other.skip = part.skip ∧ other.cut = part.cut ∧ part.taken ≤ other.taken)

/-- The terms that still read a node when `part` is empty. -/
def maskTerms (part : Part) : List (Part × Nat) → List (Part × Nat)
  | [] => []
  | term :: rest =>
      if part.masks term.1 then maskTerms part rest else term :: maskTerms part rest

/-- A form without its terms on the empty `part`. -/
def Form.mask (part : Part) (form : Form) : Form :=
  ⟨form.offset, maskTerms part form.terms⟩

/-- What the empty branch of a refused list read should have been, when it is
a short constant. -/
def defaultText (table : Table context) (wanted : Form) : String :=
  let general := "the cons branch with the bound entry and the rest's entries replaced by `0`"
  match wanted.terms, wanted.offset with
  | [], none => "`0`"
  | [], some row =>
      match table.rows[table.count - 1 - row]? with
      | some (.leaf [] _ .real (.real value) _ _) =>
          if value.num.natAbs < 1000000000000 ∧ value.den < 1000000000000 then s!"`{value}`"
          else general
      | _ => general
  | _ :: _, _ => general

/-- The cons branch of a list read, when the empty branch is the cons branch
with the part's entries at zero. -/
def zeroFill : {ty : Ty} → Part → Meaning ty → Meaning ty → M context (Meaning ty)
  | _, part, .form empty, .form full =>
      if full.mask part = empty.mask part then pure (.form full)
      else refuseWith fun table => .notZeroFilled (defaultText table (full.mask part))
  | _, _, _, _ => refuse (.notRead "a list read that is not a real")

/-- A part's first entry and the part past it. -/
def cell (part : Part) : M context (Meaning (.product .real (.list .real))) := do
  let unitRow ← leaf [] .nil
    (Phrase.listCons (.real 1) .listNil : Val ([] ++ context) (.list .real))
  pure (.pair (.form ⟨none, [(part, unitRow)]⟩) (.part { part with taken := part.taken + 1 })
    (some none))

/-- A list as empty or as its first entry and the rest. -/
def view : {element : Ty} → Meaning (.list element) →
    M context (Meaning (.sum .unit (.product element (.list element))))
  | _, .part part => pure (.view part)
  | element, .held row => do
      let viewed ← leaf [.list element] (.cons row .nil)
        (Phrase.listView (.var .head) :
          Val ([.list element] ++ context) (.sum .unit (.product element (.list element))))
      pure (.held viewed)

/-- The part a case reads, the row of the empty branch's payload and the
meaning of the cons branch's payload, when the scrutinee is a viewed part. -/
def payloads : {left right : Ty} → Meaning (.sum left right) →
    M context (Option (Part × Nat × Meaning right))
  | _, _, .view part => do
      let unitRow ← leaf [] .nil (Phrase.unit : Val ([] ++ context) .unit)
      let bound ← cell part
      pure (some (part, unitRow, bound))
  | _, _, _ => pure none

/-! ### Operations -/

/-- A product of two forms, one of which has no term. -/
def Form.product (left right : Form) : M context Form :=
  match left.terms, right.terms with
  | [], _ =>
      match left.offset with
      | some factor => right.scale factor
      | none => pure ⟨none, []⟩
  | _ :: _, [] =>
      match right.offset with
      | some factor => left.scale factor
      | none => pure ⟨none, []⟩
  | _ :: _, _ :: _ => refuse (.notRead "a product of two reads of the nodes")

/-- A form scaled by minus one. -/
def Form.negate (form : Form) : M context Form := do
  let minus ← leaf [] .nil (Phrase.real (-1) : Val ([] ++ context) .real)
  form.scale minus

/-- An operation the reader does not interpret, as a row over its operands'
rows. -/
def binaryLeaf {left right result : Ty} (op : BinaryOp left right result)
    (first : Meaning left) (second : Meaning right) : M context (Meaning result) := do
  let firstRow ← first.row?
  let secondRow ← second.row?
  match firstRow, secondRow with
  | some one, some other => do
      let row ← leaf [left, right] (.cons one (.cons other .nil))
        (Phrase.binary op (.var .head) (.var (.tail .head)) :
          Val ([left, right] ++ context) result)
      pure (Meaning.ofRow result row)
  | _, _ => refuse (.notRead "an operation on a read of the nodes")

def binary : {left right result : Ty} → BinaryOp left right result →
    Meaning left → Meaning right → M context (Meaning result)
  | _, _, _, .realAdd, first, second => do
      let sum ← first.asForm.add second.asForm
      pure (.form sum)
  | _, _, _, .realSub, first, second => do
      let negated ← second.asForm.negate
      let difference ← first.asForm.add negated
      pure (.form difference)
  | _, _, _, .realMul, first, second => do
      let product ← first.asForm.product second.asForm
      pure (.form product)
  | _, _, _, op, first, second => binaryLeaf op first second

def unaryLeaf {operand result : Ty} (op : UnaryOp operand result) (child : Meaning operand) :
    M context (Meaning result) := do
  let childRow ← child.row?
  match childRow with
  | some row => do
      let made ← leaf [operand] (.cons row .nil)
        (Phrase.unary op (.var .head) : Val ([operand] ++ context) result)
      pure (Meaning.ofRow result made)
  | none => refuse (.notRead "an operation on a read of the nodes")

def unary : {operand result : Ty} → UnaryOp operand result → Meaning operand →
    M context (Meaning result)
  | _, _, .realNeg, child => do
      let negated ← child.asForm.negate
      pure (.form negated)
  | _, _, op, child => unaryLeaf op child

/-- A list function applied to a ruler or coefficients and a part. -/
def special {scope : Ctx} : {first second result : Ty} →
    Val scope (.arrow first (.arrow second result)) → Meaning first → Meaning second →
    Option (Meaning result)
  | .list (.product .real (.product (.list .real) .positive)), .list .real, .list .real,
      function, .held ruler, .part part =>
      if sameFold function dropAlongFn = true ∧ part = ⟨none, none, 0⟩ then
        some (.part ⟨some ruler, none, 0⟩)
      else if sameFold function takeAlongFn = true ∧ part.cut = none ∧ part.taken = 0 then
        some (.part ⟨part.skip, some ruler, 0⟩)
      else none
  | .list .real, .list .real, .real, function, .held coefficients, .part part =>
      if sameFold function dotFn = true then some (.form ⟨none, [(part, coefficients)]⟩)
      else none
  | .list .real, .list .real, .real, function, .part part, .held coefficients =>
      if sameFold function dotFn = true then some (.form ⟨none, [(part, coefficients)]⟩)
      else none
  | _, _, _, _, _, _ => none

/-- A function applied to a read argument and the next one, when the two are
read together. -/
def shortcut {scope : Ctx} : {first result final : Ty} → Val scope (.arrow first result) →
    Meaning first → Args result final → Option (M context (Meaning final))
  | _, _, _, function, value, .cons second rest =>
      (special function value second).map fun meaning => finish meaning rest
  | _, _, _, _, _, .nil => none

/-- A term that is not interpreted, as a row whole. -/
def fallback {scope : Ctx} {ty final : Ty} (term : Val scope ty)
    (lowering : Lowering context scope) (arguments : Args ty final) :
    M context (Meaning final) := do
  let meaning ← lowerLeaf term lowering
  finish meaning arguments

/-! ### The scope -/

/-- The meanings of a scope's variables: the nodes and the context, then one
meaning for each binder passed. -/
inductive Scope (context : Ctx) : Ctx → Type where
  | start : Scope context (.list .real :: context)
  | push {scope : Ctx} {bound : Ty} : Meaning bound → Scope context scope →
      Scope context (bound :: scope)

def Scope.lookup : {scope : Ctx} → {ty : Ty} → Scope context scope → Var scope ty →
    M context (Meaning ty)
  | _, _, .start, .head => pure (.part ⟨none, none, 0⟩)
  | _, ty, .start, .tail boundVar => do
      let row ← leaf [] .nil (Phrase.var boundVar : Val ([] ++ context) ty)
      pure (Meaning.ofRow ty row)
  | _, _, .push meaning _, .head => pure meaning
  | _, _, .push _ below, .tail boundVar => below.lookup boundVar

/-- The context's variables as themselves. -/
def Lowering.root : Lowering context context where
  args := []
  refs := .nil
  lower := fun boundVar => some boundVar
  back := fun _ image => image
  inverse := fun _ _ held => (Option.some.inj held).symm

/-- The nodes have no row, and the context's variables are themselves. -/
def Lowering.start : Lowering context (.list .real :: context) :=
  Lowering.root.skip

/-! ### The pass -/

/-- What reading a phrase gives: for a value, its meaning at the arguments it
is applied to. -/
@[reducible] def Reading (context : Ctx) : Judgment → Type
  | .val ty => (final : Ty) → Args ty final → M context (Meaning final)
  | .code _ _ => Unit
  | .args _ => Unit

def read : {scope : Ctx} → {judgment : Judgment} → Phrase scope judgment →
    Scope context scope → Lowering context scope → Reading context judgment
  | _, _, .var boundVar, frame, _ => fun _ arguments => do
      let meaning ← frame.lookup boundVar
      finish meaning arguments
  | _, _, .real value, _, _ => fun _ arguments =>
      if value = 0 then finish (.form ⟨none, []⟩) arguments
      else do
        let row ← leaf [] .nil (Phrase.real value : Val ([] ++ context) .real)
        finish (.form ⟨some row, []⟩) arguments
  | _, _, .pair left right, frame, lowering => fun _ arguments => do
      let first ← read left frame lowering _ .nil
      let second ← read right frame lowering _ .nil
      let both ← Meaning.pairOf first second
      finish both arguments
  | _, _, .projectFirst child, frame, lowering => fun _ arguments => do
      let both ← read child frame lowering _ .nil
      let first ← both.first
      finish first arguments
  | _, _, .projectSecond child, frame, lowering => fun _ arguments => do
      let both ← read child frame lowering _ .nil
      let second ← both.second
      finish second arguments
  | _, _, .binary op left right, frame, lowering => fun _ arguments => do
      let first ← read left frame lowering _ .nil
      let second ← read right frame lowering _ .nil
      let result ← binary op first second
      finish result arguments
  | _, _, .unary op child, frame, lowering => fun _ arguments => do
      let operand ← read child frame lowering _ .nil
      let result ← unary op operand
      finish result arguments
  | _, _, .listView child, frame, lowering => fun _ arguments => do
      let list ← read child frame lowering _ .nil
      let viewed ← view list
      finish viewed arguments
  | _, _, .lam (argument := bound) body, frame, lowering => fun _ arguments =>
      match arguments with
      | .cons argument rest => do
          let argumentRow ← argument.row?
          match argumentRow with
          | some row =>
              read body (.push (Meaning.ofRow bound row) frame) (lowering.keep row) _ rest
          | none => read body (.push argument frame) lowering.skip _ rest
      | .nil => fallback (.lam body) lowering .nil
  | _, _, .app function argument, frame, lowering => fun _ arguments => do
      let value ← read argument frame lowering _ .nil
      match shortcut function value arguments with
      | some step => step
      | none => read function frame lowering _ (.cons value arguments)
  | _, _, .valueSumCases scrutinee onLeft onRight, frame, lowering => fun _ arguments => do
      let scrutineeMeaning ← read scrutinee frame lowering _ .nil
      let found ← payloads scrutineeMeaning
      match found with
      | some (part, unitRow, bound) => do
          let empty ← read onLeft (.push (.held unitRow) frame) (lowering.keep unitRow) _
            arguments
          let full ← read onRight (.push bound frame) lowering.skip _ arguments
          zeroFill part empty full
      | none => fallback (.valueSumCases scrutinee onLeft onRight) lowering arguments
  | _, _, .unit, _, lowering => fun _ arguments => fallback .unit lowering arguments
  | _, _, .bool value, _, lowering => fun _ arguments => fallback (.bool value) lowering arguments
  | _, _, .atom value, _, lowering => fun _ arguments => fallback (.atom value) lowering arguments
  | _, _, .atomEq left right, _, lowering => fun _ arguments =>
      fallback (.atomEq left right) lowering arguments
  | _, _, .indexEq left right, _, lowering => fun _ arguments =>
      fallback (.indexEq left right) lowering arguments
  | _, _, .indexArith op left right, _, lowering => fun _ arguments =>
      fallback (.indexArith op left right) lowering arguments
  | _, _, .nat value, _, lowering => fun _ arguments => fallback (.nat value) lowering arguments
  | _, _, .nnrat value, _, lowering => fun _ arguments =>
      fallback (.nnrat value) lowering arguments
  | _, _, .positive value, _, lowering => fun _ arguments =>
      fallback (.positive value) lowering arguments
  | _, _, .interval value, _, lowering => fun _ arguments =>
      fallback (.interval value) lowering arguments
  | _, _, .literal form value, _, lowering => fun _ arguments =>
      fallback (.literal form value) lowering arguments
  | _, _, .inl child, _, lowering => fun _ arguments => fallback (.inl child) lowering arguments
  | _, _, .inr child, _, lowering => fun _ arguments => fallback (.inr child) lowering arguments
  | _, _, .ite condition left right, _, lowering => fun _ arguments =>
      fallback (.ite condition left right) lowering arguments
  | _, _, .nullary op, _, lowering => fun _ arguments => fallback (.nullary op) lowering arguments
  | _, _, .reduce op numeric tensor, _, lowering => fun _ arguments =>
      fallback (.reduce op numeric tensor) lowering arguments
  | _, _, .tabulate body, _, lowering => fun _ arguments =>
      fallback (.tabulate body) lowering arguments
  | _, _, .tensorIndex tensor index, _, lowering => fun _ arguments =>
      fallback (.tensorIndex tensor index) lowering arguments
  | _, _, .listNil, _, lowering => fun _ arguments => fallback .listNil lowering arguments
  | _, _, .listCons head tail, _, lowering => fun _ arguments =>
      fallback (.listCons head tail) lowering arguments
  | _, _, .listFold step initial values, _, lowering => fun _ arguments =>
      fallback (.listFold step initial values) lowering arguments
  | _, _, .thunk code, _, lowering => fun _ arguments => fallback (.thunk code) lowering arguments
  | _, _, .argsNil, _, _ => ()
  | _, _, .argsCons _ _, _, _ => ()
  | _, _, .ret _, _, _ => ()
  | _, _, .realFn _ _, _, _ => ()
  | _, _, .prim _ _, _, _ => ()
  | _, _, .lift _, _, _ => ()
  | _, _, .bind _ _, _, _ => ()
  | _, _, .score _, _, _ => ()
  | _, _, .normalize _, _, _ => ()
  | _, _, .sumCases _ _ _, _, _ => ()
  | _, _, .superpose _ _, _, _ => ()
  | _, _, .mem _ _, _, _ => ()
  | _, _, .vmap _ _, _, _ => ()
  | _, _, .force _, _, _ => ()
  | _, _, .recur _, _, _ => ()

noncomputable section

/-! ### The laws of the empty part -/

theorem realLiteral_minus : base.realLiteral (-1) = neg one :=
  (Construction.Dedekind.ofRat_neg 1).trans (congrArg neg Construction.Dedekind.ofRat_one)

theorem dot_comm : ∀ left right : List Carrier, dot left right = dot right left
  | [], right => by rw [dot_nil_left, dot_nil_right]
  | _ :: _, [] => rfl
  | first :: left, second :: right => by
      show add (mul first second) (dot left right) = add (mul second first) (dot right left)
      rw [dot_comm left right]
      real_grind

theorem Part.slice_whole (values : Lookup) (nodes : List Carrier) :
    Part.slice values nodes ⟨none, none, 0⟩ = some nodes :=
  rfl

/-- Where a part is empty, every part it masks is empty. -/
theorem Part.slice_masked {values : Lookup} {nodes : List Carrier} {part other : Part}
    (masked : part.masks other = true) (empty : part.slice values nodes = some [])
    {slice : List Carrier} (held : other.slice values nodes = some slice) : slice = [] := by
  obtain ⟨sameSkip, sameCut, later⟩ := of_decide_eq_true masked
  have sameBlock : other.block values nodes = part.block values nodes := by
    unfold Part.block
    rw [sameSkip, sameCut]
  unfold Part.slice at empty held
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
    ∀ (offset : Option Nat) (first second : Carrier), offsetDenotes values offset first →
      offsetDenotes values offset second → first = second
  | none, _, _, firstHeld, secondHeld =>
      (firstHeld : _ = zero).trans (secondHeld : _ = zero).symm
  | some _, _, _, firstHeld, secondHeld => Option.some.inj (firstHeld.symm.trans secondHeld)

theorem termsDenote_unique {values : Lookup} {nodes : List Carrier} :
    ∀ (terms : List (Part × Nat)) (first second : Carrier),
      termsDenote values nodes terms first → termsDenote values nodes terms second →
      first = second
  | [], _, _, firstHeld, secondHeld =>
      (firstHeld : _ = zero).trans (secondHeld : _ = zero).symm
  | _ :: rest, _, _, firstHeld, secondHeld => by
      obtain ⟨coefficients, slice, others, rowHeld, sliceHeld, restHeld, rfl⟩ := firstHeld
      obtain ⟨coefficients', slice', others', rowHeld', sliceHeld', restHeld', rfl⟩ := secondHeld
      cases Option.some.inj (rowHeld.symm.trans rowHeld')
      cases Option.some.inj (sliceHeld.symm.trans sliceHeld')
      rw [termsDenote_unique rest others others' restHeld restHeld']

/-- A form is one real at a reading. -/
theorem Form.denotes_unique {values : Lookup} {nodes : List Carrier} (form : Form)
    {first second : Carrier} (firstHeld : form.Denotes values nodes first)
    (secondHeld : form.Denotes values nodes second) : first = second := by
  obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := firstHeld
  obtain ⟨offset', sum', offsetHeld', sumHeld', rfl⟩ := secondHeld
  rw [offsetDenotes_unique form.offset offset offset' offsetHeld offsetHeld',
    termsDenote_unique form.terms sum sum' sumHeld sumHeld']

theorem maskTerms_denote {values : Lookup} {nodes : List Carrier} (part : Part)
    (empty : part.slice values nodes = some []) :
    ∀ (terms : List (Part × Nat)) (real : Carrier), termsDenote values nodes terms real →
      termsDenote values nodes (maskTerms part terms) real
  | [], _, held => held
  | term :: rest, _, held => by
      obtain ⟨coefficients, slice, others, rowHeld, sliceHeld, restHeld, rfl⟩ := held
      have below := maskTerms_denote part empty rest others restHeld
      unfold maskTerms
      split
      · next masked =>
        have none := Part.slice_masked masked empty sliceHeld
        rw [none, dot_nil_right, zero_add]
        exact below
      · exact ⟨coefficients, slice, others, rowHeld, sliceHeld, below, rfl⟩

/-- Where a part is empty, a form is the real its mask is. -/
theorem Form.mask_denotes {values : Lookup} {nodes : List Carrier} (part : Part)
    (empty : part.slice values nodes = some []) (form : Form) (real : Carrier)
    (held : form.Denotes values nodes real) : (form.mask part).Denotes values nodes real := by
  obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := held
  exact ⟨offset, sum, offsetHeld, maskTerms_denote part empty form.terms sum sumHeld, rfl⟩

/-- A read list read is its cons branch, and where the part is empty its two
branches are one value. -/
theorem zeroFill_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {ty : Ty} (part : Part) (empty full : Meaning ty),
      Spec env (zeroFill part empty full) fun out values =>
        out = full ∧ (part.slice values nodes = some [] → ∀ first second : ty.denote base,
          empty.Denotes values nodes first → full.Denotes values nodes second → first = second)
  | _, part, .form empty, .form full => by
      simp only [zeroFill]
      split
      · next same =>
        refine Spec.pure _ fun values => ⟨rfl, fun isEmpty first second emptyHeld fullHeld => ?_⟩
        have emptyMasked := Form.mask_denotes part isEmpty empty first emptyHeld
        have fullMasked := Form.mask_denotes part isEmpty full second fullHeld
        rw [same] at fullMasked
        exact Form.denotes_unique _ emptyMasked fullMasked
      · exact Spec.refuseWith _
  | _, _, .form _, .held _ => Spec.refuse _
  | _, _, .part _, _ => Spec.refuse _
  | _, _, .pair _ _ _, _ => Spec.refuse _
  | _, _, .view _, _ => Spec.refuse _
  | _, _, .held _, _ => Spec.refuse _

theorem cell_spec (env : Env base context) (nodes : List Carrier) (part : Part) :
    Spec env (cell part) fun bound values =>
      ∀ list, part.slice values nodes = some list →
        bound.Denotes values nodes (list.headD zero, list.tail) := by
  unfold cell
  refine Spec.bind _ (leaf_spec env [] .nil _) fun unitRow =>
    Spec.pure _ fun values read list held => ?_
  obtain ⟨pure, read⟩ := read
  have unitHeld : values unitRow (.list .real) = some [base.realLiteral 1] := read env rfl
  refine ⟨⟨zero, _, rfl, ⟨_, list, zero, unitHeld, held, rfl, rfl⟩, ?_⟩, ?_, fun _ same => by cases same⟩
  · rw [realLiteral_one]
    cases list with
    | nil =>
        show zero = add zero (add (dot [one] []) zero)
        rw [dot_nil_right]
        real_grind
    | cons head tail =>
        show head = add zero (add (add (mul one head) (dot [] tail)) zero)
        rw [dot_nil_left]
        real_grind
  · unfold Part.slice at held
    show (part.block values nodes).map (fun (block : List Carrier) =>
      block.drop (part.taken + 1)) = some list.tail
    cases found : part.block values nodes with
    | none =>
        rw [found] at held
        cases held
    | some block =>
        rw [found] at held
        have read : block.drop part.taken = list := Option.some.inj held
        rw [← read]
        exact congrArg some List.tail_drop.symm

theorem eval_listView {scope : Ctx} {element : Ty} (child : Val scope (.list element))
    (pure : Pure (Phrase.listView child)) (σ : Env base scope) :
    (Phrase.listView child).eval base pure σ = viewOf (child.eval base pure σ) := by
  simp only [Phrase.eval]
  cases child.eval base pure σ <;> rfl

theorem view_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {element : Ty} (meaning : Meaning (.list element)),
      Spec env (view meaning) fun out values =>
        ∀ list, meaning.Denotes values nodes list → out.Denotes values nodes (viewOf list)
  | _, .part part => by
      simp only [view]
      exact Spec.pure _ fun values list held => ⟨list, held, rfl⟩
  | element, .held row => by
      simp only [view]
      refine Spec.bind _ (leaf_spec env _ _ _) fun viewed =>
        Spec.pure _ fun values read list held => ?_
      obtain ⟨pure, read⟩ := read
      have got := read (list, env) (by
        show ((values row (.list element)).bind fun head =>
          (some env).bind fun below => some (head, below)) = _
        rw [held]
        rfl)
      rw [eval_listView] at got
      exact got

/-- A viewed part's payloads: where the part is empty the empty branch's
payload is the unit row and the cons branch's payload still has a value, and
elsewhere the cons branch's payload is the first entry and the rest. -/
theorem payloads_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {left right : Ty} (meaning : Meaning (.sum left right)),
      Spec env (payloads meaning) fun found values =>
        ∀ part unitRow bound, found = some (part, unitRow, bound) →
          ∀ value : left.denote base ⊕ right.denote base, meaning.Denotes values nodes value →
            (∃ payload, value = .inl payload ∧ values unitRow left = some payload ∧
              part.slice values nodes = some [] ∧
              ∃ filled : right.denote base, bound.Denotes values nodes filled) ∨
            ∃ payload, value = .inr payload ∧ bound.Denotes values nodes payload
  | _, _, .view part => by
      simp only [payloads]
      refine Spec.bind _ (leaf_spec env [] .nil _) fun unitRow =>
        Spec.bind _ (cell_spec env nodes part) fun bound =>
          Spec.pure _ fun values cellStep read part' unitRow' bound' same value held => ?_
      cases same
      obtain ⟨pure, read⟩ := read
      obtain ⟨list, sliceHeld, rfl⟩ := held
      cases list with
      | nil => exact .inl ⟨(), rfl, read env rfl, sliceHeld, _, cellStep [] sliceHeld⟩
      | cons head tail => exact .inr ⟨(head, tail), rfl, cellStep (head :: tail) sliceHeld⟩
  | _, _, .held _ => by
      simp only [payloads]
      exact Spec.pure _ fun values part unitRow bound same => by cases same

/-! ### The laws of the operations -/

theorem Form.product_spec (env : Env base context) (nodes : List Carrier) (left right : Form) :
    Spec env (left.product right) fun form values =>
      ∀ first second, left.Denotes values nodes first → right.Denotes values nodes second →
        form.Denotes values nodes (mul first second) := by
  obtain ⟨leftOffset, leftTerms⟩ := left
  obtain ⟨rightOffset, rightTerms⟩ := right
  cases leftTerms with
  | nil =>
      cases leftOffset with
      | some factor =>
          simp only [Form.product]
          refine Spec.weaken (Form.scale_spec env nodes factor _)
            fun form values step first second leftHeld rightHeld => ?_
          obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := leftHeld
          have isZero : sum = zero := sumHeld
          rw [isZero, add_zero]
          exact step offset second offsetHeld rightHeld
      | none =>
          simp only [Form.product]
          refine Spec.pure _ fun values first second leftHeld rightHeld => ?_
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
              refine Spec.weaken (Form.scale_spec env nodes factor _)
                fun form values step first second leftHeld rightHeld => ?_
              obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := rightHeld
              have isZero : sum = zero := sumHeld
              have swap : mul first (Problib.Real.Construction.Dedekind.add offset sum) =
                  mul offset first := by
                rw [isZero]
                real_grind
              rw [swap]
              exact step offset first offsetHeld leftHeld
          | none =>
              simp only [Form.product]
              refine Spec.pure _ fun values first second leftHeld rightHeld => ?_
              obtain ⟨offset, sum, offsetHeld, sumHeld, rfl⟩ := rightHeld
              have offsetZero : offset = zero := offsetHeld
              have sumZero : sum = zero := sumHeld
              rw [offsetZero, sumZero]
              exact ⟨zero, zero, rfl, rfl, by real_grind⟩
      | cons _ _ =>
          simp only [Form.product]
          exact Spec.refuse _

theorem Form.negate_spec (env : Env base context) (nodes : List Carrier) (form : Form) :
    Spec env form.negate fun negated values =>
      ∀ real, form.Denotes values nodes real → negated.Denotes values nodes (neg real) := by
  unfold Form.negate
  refine Spec.bind _ (leaf_spec env [] .nil _) fun minus =>
    Spec.weaken (Form.scale_spec env nodes minus form)
      fun negated values step read real held => ?_
  obtain ⟨pure, read⟩ := read
  have minusHeld : values minus .real = some (neg one) := by
    rw [← realLiteral_minus]
    exact read env rfl
  have same : neg real = mul (neg one) real := by real_grind
  rw [same]
  exact step (neg one) real minusHeld held

theorem binaryLeaf_spec (env : Env base context) (nodes : List Carrier) {left right result : Ty}
    (op : BinaryOp left right result) (first : Meaning left) (second : Meaning right) :
    Spec env (binaryLeaf op first second) fun out values =>
      ∀ one other, first.Denotes values nodes one → second.Denotes values nodes other →
        out.Denotes values nodes (op.eval base one other) := by
  simp only [binaryLeaf]
  refine Spec.bind _ (Meaning.row?_spec env nodes first) fun firstRow =>
    Spec.bind _ (Meaning.row?_spec env nodes second) fun secondRow => ?_
  split
  · next firstStored secondStored =>
    refine Spec.bind _ (leaf_spec env _ _ _) fun row =>
      Spec.pure _ fun values read secondStep firstStep one other firstHeld secondHeld => ?_
    obtain ⟨pure, read⟩ := read
    refine Meaning.ofRow_denotes result row _ (read (one, (other, env)) ?_)
    show ((values firstStored left).bind fun head =>
      ((values secondStored right).bind fun next =>
        (some env).bind fun below => some (next, below)).bind
          fun below => some (head, below)) = _
    rw [firstStep one firstHeld firstStored rfl, secondStep other secondHeld secondStored rfl]
    rfl
  · exact Spec.refuse _

theorem binary_spec (env : Env base context) (nodes : List Carrier) {left right result : Ty}
    (op : BinaryOp left right result) (first : Meaning left) (second : Meaning right) :
    Spec env (binary op first second) fun out values =>
      ∀ one other, first.Denotes values nodes one → second.Denotes values nodes other →
        out.Denotes values nodes (op.eval base one other) := by
  cases op with
  | realAdd =>
      simp only [binary]
      exact Spec.bind _ (Form.add_spec env nodes _ _) fun sum =>
        Spec.pure _ fun values step one other firstHeld secondHeld =>
          step one other (Meaning.asForm_denotes first one firstHeld)
            (Meaning.asForm_denotes second other secondHeld)
  | realSub =>
      simp only [binary]
      refine Spec.bind _ (Form.negate_spec env nodes _) fun negated =>
        Spec.bind _ (Form.add_spec env nodes _ _) fun difference =>
          Spec.pure _ fun values addStep negateStep one other firstHeld secondHeld => ?_
      have summed := addStep one (neg other) (Meaning.asForm_denotes first one firstHeld)
        (negateStep other (Meaning.asForm_denotes second other secondHeld))
      have same : sub one other = add one (neg other) := by real_grind
      show difference.Denotes values nodes (sub one other)
      rw [same]
      exact summed
  | realMul =>
      simp only [binary]
      exact Spec.bind _ (Form.product_spec env nodes _ _) fun product =>
        Spec.pure _ fun values step one other firstHeld secondHeld =>
          step one other (Meaning.asForm_denotes first one firstHeld)
            (Meaning.asForm_denotes second other secondHeld)
  | _ => exact binaryLeaf_spec env nodes _ first second

theorem unaryLeaf_spec (env : Env base context) (nodes : List Carrier) {operand result : Ty}
    (op : UnaryOp operand result) (child : Meaning operand) :
    Spec env (unaryLeaf op child) fun out values =>
      ∀ value, child.Denotes values nodes value →
        out.Denotes values nodes (op.eval base value) := by
  simp only [unaryLeaf]
  refine Spec.bind _ (Meaning.row?_spec env nodes child) fun childRow => ?_
  split
  · next stored =>
    refine Spec.bind _ (leaf_spec env _ _ _) fun made =>
      Spec.pure _ fun values read childStep value held => ?_
    obtain ⟨pure, read⟩ := read
    refine Meaning.ofRow_denotes result made _ (read (value, env) ?_)
    show ((values stored operand).bind fun head =>
      (some env).bind fun below => some (head, below)) = _
    rw [childStep value held stored rfl]
    rfl
  · exact Spec.refuse _

theorem unary_spec (env : Env base context) (nodes : List Carrier) {operand result : Ty}
    (op : UnaryOp operand result) (child : Meaning operand) :
    Spec env (unary op child) fun out values =>
      ∀ value, child.Denotes values nodes value →
        out.Denotes values nodes (op.eval base value) := by
  cases op with
  | realNeg =>
      simp only [unary]
      exact Spec.bind _ (Form.negate_spec env nodes _) fun negated =>
        Spec.pure _ fun values step value held =>
          step value (Meaning.asForm_denotes child value held)
  | _ => exact unaryLeaf_spec env nodes _ child

/-! ### The laws of the list functions -/

theorem Part.slice_skip {values : Lookup} {nodes : List Carrier} {ruler : Nat}
    {lengths : List (Ruler.denote base)} (held : values ruler (.list Ruler) = some lengths) :
    Part.slice values nodes ⟨some ruler, none, 0⟩ = some (nodes.drop lengths.length) := by
  show (((values ruler (.list Ruler)).map fun (ruler : List (Ruler.denote base)) =>
    nodes.drop ruler.length).bind fun past => some past).map
      (fun (block : List Carrier) => block.drop 0) = _
  rw [held]
  rfl

theorem Part.slice_cut {values : Lookup} {nodes : List Carrier} {ruler : Nat}
    {lengths : List (Ruler.denote base)} (held : values ruler (.list Ruler) = some lengths)
    (skip : Option Nat) {list : List Carrier}
    (read : Part.slice values nodes ⟨skip, none, 0⟩ = some list) :
    Part.slice values nodes ⟨skip, some ruler, 0⟩ = some (list.take lengths.length) := by
  cases skip with
  | none =>
      cases (Option.some.inj read : nodes = list)
      show ((some nodes).bind fun past =>
        (values ruler (.list Ruler)).map fun (ruler : List (Ruler.denote base)) =>
          past.take ruler.length).map (fun (block : List Carrier) => block.drop 0) = _
      rw [held]
      rfl
  | some skipped =>
      have unfolded : (((values skipped (.list Ruler)).map
          fun (ruler : List (Ruler.denote base)) => nodes.drop ruler.length).bind
            fun past => some past).map (fun (block : List Carrier) => block.drop 0) =
          some list := read
      show (((values skipped (.list Ruler)).map
        fun (ruler : List (Ruler.denote base)) => nodes.drop ruler.length).bind fun past =>
          (values ruler (.list Ruler)).map fun (ruler : List (Ruler.denote base)) =>
            past.take ruler.length).map (fun (block : List Carrier) => block.drop 0) = _
      cases found : values skipped (.list Ruler) with
      | none =>
          rw [found] at unfolded
          cases unfolded
      | some passed =>
          rw [found] at unfolded
          cases (Option.some.inj unfolded : nodes.drop passed.length = list)
          rw [held]
          rfl

/-- A list function read on a part is the function's value. -/
theorem special_sound {values : Lookup} {nodes : List Carrier} {scope : Ctx} :
    ∀ {first second result : Ty} (function : Val scope (.arrow first (.arrow second result)))
      (one : Meaning first) (other : Meaning second) (out : Meaning result),
      special function one other = some out →
      ∀ (σ : Env base scope) (pure : Pure function) (left : first.denote base)
        (right : second.denote base), one.Denotes values nodes left →
        other.Denotes values nodes right →
        out.Denotes values nodes (function.eval base pure σ left right) := by
  intro first second result function one other out found σ pure left right leftHeld rightHeld
  unfold special at found
  split at found
  · next function ruler part =>
    split at found
    · next isDrop =>
      cases Option.some.inj found
      cases sameFold_sound _ _ isDrop.1
      have whole : Part.slice values nodes part = some right := rightHeld
      rw [isDrop.2] at whole
      cases (Option.some.inj whole : nodes = right)
      show Part.slice values nodes ⟨some ruler, none, 0⟩ = _
      rw [dropAlongFn_eval]
      exact Part.slice_skip leftHeld
    · split at found
      · next isTake =>
        cases Option.some.inj found
        cases sameFold_sound _ _ isTake.1
        obtain ⟨skip, cut, taken⟩ := part
        cases (isTake.2.1 : cut = none)
        cases (isTake.2.2 : taken = 0)
        show Part.slice values nodes ⟨skip, some ruler, 0⟩ = _
        rw [takeAlongFn_eval]
        exact Part.slice_cut leftHeld skip rightHeld
      · cases found
  · next function coefficients part =>
    split at found
    · next isDot =>
      cases Option.some.inj found
      cases sameFold_sound _ _ isDot
      show Form.Denotes values nodes ⟨none, [(part, coefficients)]⟩ _
      rw [dotFn_eval]
      exact ⟨zero, _, rfl, ⟨left, right, zero, leftHeld, rightHeld, rfl, rfl⟩, by real_grind⟩
    · cases found
  · next function part coefficients =>
    split at found
    · next isDot =>
      cases Option.some.inj found
      cases sameFold_sound _ _ isDot
      show Form.Denotes values nodes ⟨none, [(part, coefficients)]⟩ _
      rw [dotFn_eval, dot_comm]
      exact ⟨zero, _, rfl, ⟨right, left, zero, rightHeld, leftHeld, rfl, rfl⟩, by real_grind⟩
    · cases found
  · cases found

theorem shortcut_spec (env : Env base context) (nodes : List Carrier) {scope : Ctx} :
    ∀ {first result final : Ty} (function : Val scope (.arrow first result))
      (value : Meaning first) (arguments : Args result final)
      (step : M context (Meaning final)), shortcut function value arguments = some step →
      Spec env step fun out values =>
        ∀ (σ : Env base scope) (pure : Pure function) (argument : first.denote base),
          value.Denotes values nodes argument → ∀ answer,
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
          refine Spec.weaken (finish_spec env nodes meaning rest)
            fun out values finished σ pure argument held answer applies => ?_
          obtain ⟨next, nextHeld, restHeld⟩ := applies
          exact finished _ answer
            (special_sound function value second meaning read σ pure argument next held nextHeld)
            restHeld

/-! ### The law of the scope -/

/-- The scope's meanings denote an environment's values. -/
def Scope.Holds (values : Lookup) (nodes : List Carrier) (env : Env base context) :
    {scope : Ctx} → Scope context scope → Env base scope → Prop
  | _, .start, σ => σ = (nodes, env)
  | _, .push meaning below, σ =>
      meaning.Denotes values nodes σ.1 ∧ Scope.Holds values nodes env below σ.2

theorem Scope.lookup_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {scope : Ctx} {ty : Ty} (frame : Scope context scope) (boundVar : Var scope ty),
      Spec env (frame.lookup boundVar) fun meaning values =>
        ∀ σ, frame.Holds values nodes env σ →
          meaning.Denotes values nodes (boundVar.get base σ)
  | _, _, .start, .head => by
      simp only [Scope.lookup]
      refine Spec.pure _ fun values σ holds => ?_
      cases (holds : σ = (nodes, env))
      exact Part.slice_whole values nodes
  | _, ty, .start, .tail boundVar => by
      simp only [Scope.lookup]
      refine Spec.bind _ (leaf_spec env [] .nil _) fun row =>
        Spec.pure _ fun values read σ holds => ?_
      obtain ⟨pure, read⟩ := read
      cases (holds : σ = (nodes, env))
      exact Meaning.ofRow_denotes ty row _ (read env rfl)
  | _, _, .push meaning _, .head => by
      simp only [Scope.lookup]
      exact Spec.pure _ fun values σ holds => holds.1
  | _, _, .push _ below, .tail boundVar => by
      simp only [Scope.lookup]
      exact Spec.weaken (Scope.lookup_spec env nodes below boundVar)
        fun meaning values step σ holds => step σ.2 holds.2

theorem Lowering.root_agrees (values : Lookup) (env : Env base context) :
    (Lowering.root : Lowering context context).Agrees values env env := by
  show some env = some (Renaming.eval base (asRenaming fun _ image => image) env)
  refine congrArg some ?_
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate, asRenaming]

theorem Lowering.start_agrees (values : Lookup) (env : Env base context)
    (nodes : List Carrier) :
    (Lowering.start : Lowering context (.list .real :: context)).Agrees values env
      (nodes, env) :=
  Lowering.skip_agrees (bound := .list .real) Lowering.root nodes
    (Lowering.root_agrees values env)

/-! ### The law of the pass -/

/-- The arguments of a function value have a result at any other function. -/
theorem Args.total {values : Lookup} {nodes : List Carrier} :
    ∀ {ty final : Ty} (arguments : Args ty final) (function other : ty.denote base)
      (result : final.denote base), arguments.Denotes values nodes function result →
      ∃ answer, arguments.Denotes values nodes other answer
  | _, _, .nil, _, other, _, _ => ⟨other, rfl⟩
  | _, _, .cons _ rest, function, other, result, held => by
      obtain ⟨value, valueHeld, restHeld⟩ := held
      obtain ⟨answer, answerHeld⟩ := Args.total rest (function value) (other value) result restHeld
      exact ⟨answer, value, valueHeld, answerHeld⟩

/-- What a read's meaning is: the term's value at the arguments, at every
environment the scope's meanings and the lowering's rows denote. -/
def Reads (env : Env base context) (nodes : List Carrier) {scope : Ctx} {ty final : Ty}
    (term : Val scope ty) (frame : Scope context scope) (lowering : Lowering context scope)
    (arguments : Args ty final) (out : Meaning final) (values : Lookup) : Prop :=
  ∀ (σ : Env base scope) (pure : Pure term), frame.Holds values nodes env σ →
    lowering.Agrees values env σ → ∀ result,
    arguments.Denotes values nodes (term.eval base pure σ) result →
    out.Denotes values nodes result

/-- A term read at no argument is its value. -/
theorem Reads.value {env : Env base context} {nodes : List Carrier} {scope : Ctx} {ty : Ty}
    {term : Val scope ty} {frame : Scope context scope} {lowering : Lowering context scope}
    {out : Meaning ty} {values : Lookup}
    (reads : Reads env nodes term frame lowering .nil out values) (σ : Env base scope)
    (pure : Pure term) (holds : frame.Holds values nodes env σ)
    (agrees : lowering.Agrees values env σ) :
    out.Denotes values nodes (term.eval base pure σ) :=
  reads σ pure holds agrees _ (by
    show term.eval base pure σ = term.eval base pure σ
    rfl)

theorem fallback_spec (env : Env base context) (nodes : List Carrier) {scope : Ctx}
    {ty final : Ty} (term : Val scope ty) (frame : Scope context scope)
    (lowering : Lowering context scope) (arguments : Args ty final) :
    Spec env (fallback term lowering arguments)
      (Reads env nodes term frame lowering arguments) := by
  unfold fallback
  exact Spec.bind _ (lowerLeaf_spec env nodes term lowering) fun meaning =>
    Spec.weaken (finish_spec env nodes meaning arguments)
      fun out values finished lowered σ pure _ agrees result applies =>
        finished _ result (lowered σ pure agrees) applies

/-- The law of `read` at a judgment. -/
@[reducible] def Law (env : Env base context) (nodes : List Carrier) {scope : Ctx} :
    {judgment : Judgment} → Phrase scope judgment → Scope context scope →
    Lowering context scope → Prop
  | .val _, term, frame, lowering => ∀ (final : Ty) (arguments : Args _ final),
      Spec env (read term frame lowering final arguments)
        (Reads env nodes term frame lowering arguments)
  | .code _ _, _, _, _ => True
  | .args _, _, _, _ => True

/-- A read's meaning denotes the term's value. -/
theorem read_spec (env : Env base context) (nodes : List Carrier) :
    ∀ {scope : Ctx} {judgment : Judgment} (term : Phrase scope judgment)
      (frame : Scope context scope) (lowering : Lowering context scope),
      Law env nodes term frame lowering
  | _, _, .var boundVar, frame, lowering => by
      intro final arguments
      simp only [read]
      exact Spec.bind _ (Scope.lookup_spec env nodes frame boundVar) fun meaning =>
        Spec.weaken (finish_spec env nodes meaning arguments)
          fun out values finished looked σ pure holds agrees result applies =>
            finished _ result (looked σ holds) applies
  | _, _, .real value, frame, lowering => by
      intro final arguments
      simp only [read]
      split
      · next isZero =>
        refine Spec.weaken (finish_spec env nodes _ arguments)
          fun out values finished σ pure holds agrees result applies =>
            finished _ result ?_ applies
        show Form.Denotes values nodes ⟨none, []⟩ (base.realLiteral value)
        rw [isZero, realLiteral_zero]
        exact ⟨zero, zero, rfl, rfl, (add_zero zero).symm⟩
      · refine Spec.bind _ (leaf_spec env [] .nil _) fun row =>
          Spec.weaken (finish_spec env nodes _ arguments)
            fun out values finished read σ pure holds agrees result applies =>
              finished _ result ?_ applies
        obtain ⟨leafPure, read⟩ := read
        exact ⟨_, zero, read env rfl, rfl, (add_zero _).symm⟩
  | _, _, .pair left right, frame, lowering => by
      intro final arguments
      have leftLaw := read_spec env nodes left frame lowering _ .nil
      have rightLaw := read_spec env nodes right frame lowering _ .nil
      simp only [read]
      exact Spec.bind _ leftLaw fun first => Spec.bind _ rightLaw fun second =>
        Spec.bind _ (Meaning.pairOf_spec env nodes first second) fun both =>
        Spec.weaken (finish_spec env nodes both arguments)
          fun out values finished paired rightRead leftRead σ pure holds agrees result applies =>
            finished _ result
              (paired _ ⟨Reads.value leftRead σ (Pure.left pure) holds agrees,
                Reads.value rightRead σ (Pure.right pure) holds agrees,
                fun _ same => by cases same⟩) applies
  | _, _, .projectFirst child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Spec.bind _ childLaw fun both =>
        Spec.bind _ (Meaning.first_spec env nodes both) fun first =>
          Spec.weaken (finish_spec env nodes first arguments)
            fun out values finished projected childRead σ pure holds agrees result applies =>
              finished _ result
                (projected _ (Reads.value childRead σ (Pure.right (Pure.right pure)) holds agrees))
                applies
  | _, _, .projectSecond child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Spec.bind _ childLaw fun both =>
        Spec.bind _ (Meaning.second_spec env nodes both) fun second =>
          Spec.weaken (finish_spec env nodes second arguments)
            fun out values finished projected childRead σ pure holds agrees result applies =>
              finished _ result
                (projected _ (Reads.value childRead σ (Pure.right (Pure.right pure)) holds agrees))
                applies
  | _, _, .binary op left right, frame, lowering => by
      intro final arguments
      have leftLaw := read_spec env nodes left frame lowering _ .nil
      have rightLaw := read_spec env nodes right frame lowering _ .nil
      simp only [read]
      exact Spec.bind _ leftLaw fun first => Spec.bind _ rightLaw fun second =>
        Spec.bind _ (binary_spec env nodes op first second) fun made =>
          Spec.weaken (finish_spec env nodes made arguments)
            fun out values finished applied rightRead leftRead σ pure holds agrees result
              applies =>
              finished _ result
                (applied _ _ (Reads.value leftRead σ (Pure.left pure) holds agrees)
                  (Reads.value rightRead σ (Pure.right pure) holds agrees)) applies
  | _, _, .unary op child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      exact Spec.bind _ childLaw fun operand =>
        Spec.bind _ (unary_spec env nodes op operand) fun made =>
          Spec.weaken (finish_spec env nodes made arguments)
            fun out values finished applied childRead σ pure holds agrees result applies =>
              finished _ result (applied _ (Reads.value childRead σ pure holds agrees)) applies
  | _, _, .listView child, frame, lowering => by
      intro final arguments
      have childLaw := read_spec env nodes child frame lowering _ .nil
      simp only [read]
      refine Spec.bind _ childLaw fun list =>
        Spec.bind _ (view_spec env nodes list) fun viewed =>
          Spec.weaken (finish_spec env nodes viewed arguments)
            fun out values finished seen childRead σ pure holds agrees result applies => ?_
      rw [eval_listView] at applies
      exact finished _ result (seen _ (Reads.value childRead σ pure holds agrees)) applies
  | _, _, .lam (argument := bound) body, frame, lowering => by
      intro final arguments
      have keptLaw := fun (row : Nat) (rest : Args _ final) =>
        read_spec env nodes body (.push (Meaning.ofRow bound row) frame) (lowering.keep row)
          _ rest
      have skippedLaw := fun (argument : Meaning bound) (rest : Args _ final) =>
        read_spec env nodes body (.push argument frame) lowering.skip _ rest
      cases arguments with
      | nil =>
          simp only [read]
          exact fallback_spec env nodes _ frame lowering .nil
      | cons argument rest =>
          simp only [read]
          refine Spec.bind _ (Meaning.row?_spec env nodes argument) fun argumentRow => ?_
          split
          · next row =>
            refine Spec.weaken (keptLaw row rest)
              fun out values bodyRead rowRead σ pure holds agrees result applies => ?_
            obtain ⟨value, valueHeld, restHeld⟩ := applies
            have stored := rowRead value valueHeld row rfl
            exact bodyRead (value, σ) (Pure.right (Pure.right pure))
              ⟨Meaning.ofRow_denotes bound row value stored, holds⟩
              (lowering.keep_agrees row value agrees stored) result restHeld
          · refine Spec.weaken (skippedLaw argument rest)
              fun out values bodyRead rowRead σ pure holds agrees result applies => ?_
            obtain ⟨value, valueHeld, restHeld⟩ := applies
            exact bodyRead (value, σ) (Pure.right (Pure.right pure)) ⟨valueHeld, holds⟩
              (lowering.skip_agrees value agrees) result restHeld
  | _, _, .app function argument, frame, lowering => by
      intro final arguments
      have argumentLaw := read_spec env nodes argument frame lowering _ .nil
      have functionLaw := fun value =>
        read_spec env nodes function frame lowering _ (.cons value arguments)
      simp only [read]
      refine Spec.bind _ argumentLaw fun value => ?_
      split
      · next step found =>
        exact Spec.weaken (shortcut_spec env nodes function value arguments step found)
          fun out values short argumentRead σ pure holds agrees result applies =>
            short σ (Pure.left pure) _ (Reads.value argumentRead σ (Pure.right pure) holds agrees)
              result applies
      · exact Spec.weaken (functionLaw value)
          fun out values functionRead argumentRead σ pure holds agrees result applies =>
            functionRead σ (Pure.left pure) holds agrees result
              ⟨_, Reads.value argumentRead σ (Pure.right pure) holds agrees, applies⟩
  | _, _, .valueSumCases scrutinee onLeft onRight, frame, lowering => by
      intro final arguments
      have scrutineeLaw := read_spec env nodes scrutinee frame lowering _ .nil
      have emptyLaw := fun (unitRow : Nat) =>
        read_spec env nodes onLeft (.push (.held unitRow) frame) (lowering.keep unitRow) _
          arguments
      have fullLaw := fun bound =>
        read_spec env nodes onRight (.push bound frame) lowering.skip _ arguments
      simp only [read]
      refine Spec.bind _ scrutineeLaw fun scrutineeMeaning =>
        Spec.bind _ (payloads_spec env nodes scrutineeMeaning) fun found => ?_
      split
      · next part unitRow bound =>
        refine Spec.bind _ (emptyLaw unitRow) fun empty =>
          Spec.bind _ (fullLaw bound) fun full =>
            Spec.weaken (zeroFill_spec env nodes part empty full)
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
          obtain ⟨answer, answerHeld⟩ := Args.total arguments _
            (onRight.eval base (Pure.right (Pure.right pure)) (zeroed, σ)) result applies
          have fullHeld := fullRead (zeroed, σ) (Pure.right (Pure.right pure))
            ⟨zeroedHeld, holds⟩ (lowering.skip_agrees zeroed agrees) answer answerHeld
          rw [same isEmpty result answer emptyHeld fullHeld]
          exact fullHeld
        · rw [isRight] at applies
          exact fullRead (payload, σ) (Pure.right (Pure.right pure)) ⟨boundHeld, holds⟩
            (lowering.skip_agrees payload agrees) result applies
      · exact Spec.weaken (fallback_spec env nodes _ frame lowering arguments)
          fun out values reads _ _ => reads
  | _, _, .unit, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .bool _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .atom _, frame, lowering => by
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
  | _, _, .nat _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .nnrat _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .positive _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .interval _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .literal _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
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
  | _, _, .listNil, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .listCons _ _, frame, lowering => by
      intro final arguments
      simp only [read]
      exact fallback_spec env nodes _ frame lowering arguments
  | _, _, .listFold _ _ _, frame, lowering => by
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
  | _, _, .realFn _ _, _, _ => trivial
  | _, _, .prim _ _, _, _ => trivial
  | _, _, .lift _, _, _ => trivial
  | _, _, .bind _ _, _, _ => trivial
  | _, _, .score _, _, _ => trivial
  | _, _, .normalize _, _, _ => trivial
  | _, _, .sumCases _ _ _, _, _ => trivial
  | _, _, .superpose _ _, _, _ => trivial
  | _, _, .mem _ _, _, _ => trivial
  | _, _, .vmap _ _, _, _ => trivial
  | _, _, .force _, _, _ => trivial
  | _, _, .recur _, _, _ => trivial

end

end RePPL.Ag.Elimination.Affine
