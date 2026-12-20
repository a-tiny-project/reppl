module
import Probability.Real.Grind

public import RePPL.Inference.Marginal.Affine.Table

@[expose] public section

/-! # Affine forms over a list of nodes

A reader of a real term over a list of real nodes answers with an affine form:
an offset and, for each part of the list the term reads, a list of
coefficients. Offsets and coefficients are rows of a `Table`, so a form is a
few row numbers.

- A `Part` is the nodes past a ruler's length, cut to a second ruler's length,
  past a count of entries already taken.
- A `Form` is an offset row and coefficient rows keyed by part. `Form.Denotes`
  says which real it is at a reading of the rows and a list of nodes.
- The reader runs in `M`, a table and a refusal. `Spec` is the law of a step:
  the step changes no earlier row's value, and its result is what the law says
  at every reading of the rows it leaves.
- `Form.add_spec` and `Form.scale_spec` are the laws of a form's sum and of
  its scaling by a real row.
-/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Affine.Form

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.Marginal.Affine.Table
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul zero)
open Probability.Analysis.Gaussian (dot)
open Probability.Real
open Distributions.GaussianVector.Update (addPadded dot_addPadded dot_scale)
open RePPL.Distributions.Functions.List (realList reals reals_realList)
open Surface.Derived.ListLaw (denoteDecode)

variable {context : Ctx}

/-! ### The reader's steps -/

/-- Why a term is not read: an operation the reader does not read, a list read
whose empty branch is not its cons branch at zero, or an answer the reader
could not write after a read. -/
inductive Refusal where
  | notRead (what : String)
  | notZeroFilled (wanted : String)
  | notWritten

/-- A step of the reader: it may add rows, and it may refuse. -/
def M (context : Ctx) (α : Type) : Type := Table context → Except Refusal (α × Table context)

def M.pure {α : Type} (value : α) : M context α := fun table => .ok (value, table)

def M.bind {α β : Type} (first : M context α) (next : α → M context β) : M context β :=
  fun table =>
    match first table with
    | .ok (value, grown) => next value grown
    | .error refusal => .error refusal

instance : Monad (M context) where
  pure := M.pure
  bind := M.bind

def refuse {α : Type} (refusal : Refusal) : M context α := fun _ => .error refusal

/-- A refusal whose text reads the table. -/
def refuseWith {α : Type} (refusal : Table context → Refusal) : M context α :=
  fun table => .error (refusal table)

def intern (row : Row context) : M context Nat := fun table => .ok (table.intern row)

theorem M.bind_ok {α β : Type} {first : M context α} {next : α → M context β}
    {table grown : Table context} {result : β} :
    M.bind first next table = .ok (result, grown) ↔
      ∃ value middle,
        first table = .ok (value, middle) ∧ next value middle = .ok (result, grown) := by
  unfold M.bind
  cases first table with
  | error refusal =>
      constructor
      · intro ran
        cases ran
      · rintro ⟨_, _, ran, _⟩
        cases ran
  | ok pair =>
      obtain ⟨value, middle⟩ := pair
      constructor
      · intro ran
        exact ⟨value, middle, rfl, ran⟩
      · rintro ⟨_, _, same, ran⟩
        cases same
        exact ran

noncomputable section

/-- The table's rows read by number at a valuation. -/
abbrev reading (table : Table context) (ρ : Env base (types table.rows ++ context)) : Lookup :=
  lookup (types table.rows) table.count ρ

/-- A reading that has every row of the table at its value. -/
def Above (env : Env base context) (table : Table context) (values : Lookup) : Prop :=
  ∃ ρ : Env base (types table.rows ++ context),
    Valued env table.rows ρ ∧ Lookup.le (reading table ρ) values

/-- The law of a step at an environment. A reading above the table the step
leaves is above the table it started from, and `after` holds of the result at
every such reading. What a step needs of its inputs is a premise inside
`after`, at the same reading. -/
def Spec {α : Type} (env : Env base context) (step : M context α) (after : α → Lookup → Prop) :
    Prop :=
  ∀ (table : Table context) (result : α) (grown : Table context),
    step table = .ok (result, grown) →
      (∀ values, Above env grown values → Above env table values) ∧
        ∀ values, Above env grown values → after result values

theorem Spec.pure {α : Type} {env : Env base context} (value : α) {after : α → Lookup → Prop}
    (holds : ∀ values, after value values) : Spec env (Pure.pure value : M context α) after := by
  intro table result grown ran
  have same : (Except.ok (value, table) : Except Refusal (α × Table context)) =
      .ok (result, grown) := ran
  cases same
  exact ⟨fun _ above => above, fun values _ => holds values⟩

theorem Spec.refuse {α : Type} {env : Env base context} (refusal : Refusal)
    {after : α → Lookup → Prop} : Spec env (refuse refusal : M context α) after := by
  intro table result grown ran
  have absurd : (Except.error refusal : Except Refusal (α × Table context)) = .ok (result, grown) :=
    ran
  cases absurd

theorem Spec.refuseWith {α : Type} {env : Env base context} (refusal : Table context → Refusal)
    {after : α → Lookup → Prop} : Spec env (refuseWith refusal : M context α) after := by
  intro table result grown ran
  have absurd : (Except.error (refusal table) : Except Refusal (α × Table context)) =
      .ok (result, grown) := ran
  cases absurd

theorem Spec.bind {α β : Type} {env : Env base context} {first : M context α}
    {next : α → M context β} (between : α → Lookup → Prop) {after : β → Lookup → Prop}
    (firstSpec : Spec env first between)
    (nextSpec : ∀ value,
      Spec env (next value) fun result values => between value values → after result values) :
    Spec env (first >>= next) after := by
  intro table result grown ran
  obtain ⟨value, middle, firstRan, nextRan⟩ := M.bind_ok.mp ran
  obtain ⟨below₁, holds₁⟩ := firstSpec table value middle firstRan
  obtain ⟨below₂, holds₂⟩ := nextSpec value middle result grown nextRan
  exact ⟨fun values above => below₁ values (below₂ values above),
    fun values above => holds₂ values above (holds₁ values (below₂ values above))⟩

theorem Spec.weaken {α : Type} {env : Env base context} {step : M context α}
    {after weaker : α → Lookup → Prop} (spec : Spec env step after)
    (out : ∀ result values, after result values → weaker result values) : Spec env step weaker := by
  intro table result grown ran
  obtain ⟨below, holds⟩ := spec table result grown ran
  exact ⟨below, fun values above => out _ _ (holds values above)⟩

/-- An interned row has a value and its number is read at it. -/
theorem Spec.intern {env : Env base context} (row : Row context) :
    Spec env (intern row) fun index values =>
      ∃ wanted, row.value? values env = some wanted ∧ values index row.ty = some wanted := by
  intro table index grown ran
  have interned : table.intern row = (index, grown) := Except.ok.inj ran
  constructor
  · rintro values ⟨ρ', held, le⟩
    obtain ⟨ρ, held₀, le₀, -⟩ := intern_spec env table row interned ρ' held
    exact ⟨ρ, held₀, fun index ty found read => le index ty found (le₀ index ty found read)⟩
  · rintro values ⟨ρ', held, le⟩
    obtain ⟨wanted, valued, read⟩ := intern_reads env table row interned ρ' held
    exact ⟨wanted, Row.value?_mono le env row wanted valued, le _ _ _ read⟩

theorem value_add {env : Env base context} {values : Lookup} {left right : Nat}
    {first second : Carrier}
    (leftHeld : values left (.real .all) = some (Carrier.Stock.Real.realLift first))
    (rightHeld : values right (.real .all) = some (Carrier.Stock.Real.realLift second)) :
    (Row.add left right : Row context).value? values env =
      some (Carrier.Stock.Real.realLift (Construction.Dedekind.add first second)) := by
  show ((values left (.real .all)).bind fun first =>
      (values right (.real .all)).map fun second =>
        Carrier.Stock.Real.realLift (Construction.Dedekind.add first.val second.val)) = _
  rw [leftHeld, rightHeld]
  rfl

theorem value_mul {env : Env base context} {values : Lookup} {left right : Nat}
    {first second : Carrier}
    (leftHeld : values left (.real .all) = some (Carrier.Stock.Real.realLift first))
    (rightHeld : values right (.real .all) = some (Carrier.Stock.Real.realLift second)) :
    (Row.mul left right : Row context).value? values env =
      some (Carrier.Stock.Real.realLift (mul first second)) := by
  show ((values left (.real .all)).bind fun first =>
      (values right (.real .all)).map fun second =>
        Carrier.Stock.Real.realLift (mul first.val second.val)) = _
  rw [leftHeld, rightHeld]
  rfl

theorem value_scale {env : Env base context} {values : Lookup} {factor list : Nat} {first : Carrier}
    {second : List Carrier}
    (factorHeld : values factor (.real .all) = some (Carrier.Stock.Real.realLift first))
    (listHeld : values list (.list (.real .all)) = some (realList second)) :
    (Row.scale factor list : Row context).value? values env =
      some (realList (second.map (mul first))) := by
  show ((values factor (.real .all)).bind fun first =>
      (values list (.list (.real .all))).map fun second =>
        realList ((reals second).map (mul first.val))) = _
  rw [factorHeld, listHeld]
  show some (realList ((reals (realList second)).map (mul first))) = _
  rw [reals_realList]

theorem value_addPadded {env : Env base context} {values : Lookup} {left right : Nat}
    {first second : List Carrier}
    (leftHeld : values left (.list (.real .all)) = some (realList first))
    (rightHeld : values right (.list (.real .all)) = some (realList second)) :
    (Row.addPadded left right : Row context).value? values env =
      some (realList (addPadded first second)) := by
  show ((values left (.list (.real .all))).bind fun first =>
      (values right (.list (.real .all))).map fun second =>
        realList (addPadded (reals first) (reals second))) = _
  rw [leftHeld, rightHeld]
  show some (realList (addPadded (reals (realList first)) (reals (realList second)))) = _
  rw [reals_realList, reals_realList]

/-! ### Parts and forms -/

/-- The type of a ruler's entries. Only a ruler's length is read. -/
abbrev Ruler : Ty := .product (.real .all) (.product (.list (.real .all)) (.real .positive))

end

/-- A part of the nodes: past the length of ruler `skip`, cut to the length of
ruler `cut`, past `taken` entries. An absent ruler skips or cuts nothing. -/
structure Part where
  skip : Option Nat
  cut : Option Nat
  taken : Nat
  deriving DecidableEq

/-- An order on parts, for keeping a form's terms sorted. -/
def Part.before (left right : Part) : Bool :=
  let leftSkip := left.skip.elim 0 (· + 1)
  let rightSkip := right.skip.elim 0 (· + 1)
  let leftCut := left.cut.elim 0 (· + 1)
  let rightCut := right.cut.elim 0 (· + 1)
  leftSkip < rightSkip ||
    (leftSkip == rightSkip &&
      (leftCut < rightCut || (leftCut == rightCut && left.taken < right.taken)))

/-- An offset row, absent for zero, and coefficient rows keyed by part. -/
structure _root_.RePPL.Inference.Marginal.Affine.Form where
  offset : Option Nat
  terms : List (Part × Nat)
  deriving DecidableEq

noncomputable section

/-- The nodes past the length of a ruler row, all of them when it is absent. -/
def skipped (values : Lookup) (nodes : List Carrier) : Option Nat → Option (List Carrier)
  | none => some nodes
  | some row =>
      (values row (.list Ruler)).map fun ruler => nodes.drop (denoteDecode base Ruler ruler).length

/-- Nodes cut to the length of a ruler row, all of them when it is absent. -/
def cutTo (values : Lookup) (past : List Carrier) : Option Nat → Option (List Carrier)
  | none => some past
  | some row =>
      (values row (.list Ruler)).map fun ruler => past.take (denoteDecode base Ruler ruler).length

/-- The nodes between a part's rulers, before its taken entries are passed. -/
def Part.block (values : Lookup) (nodes : List Carrier) (part : Part) : Option (List Carrier) :=
  (skipped values nodes part.skip).bind fun past => cutTo values past part.cut

/-- The nodes a part reads. -/
def Part.slice (values : Lookup) (nodes : List Carrier) (part : Part) : Option (List Carrier) :=
  (part.block values nodes).map fun (block : List Carrier) => block.drop part.taken

/-- An offset row's real, zero when absent. -/
def offsetDenotes (values : Lookup) : Option Nat → Carrier → Prop
  | none, real => real = zero
  | some row, real => values row (.real .all) = some (Carrier.Stock.Real.realLift real)

/-- The sum of the terms: each coefficient row against its part's nodes. -/
def termsDenote (values : Lookup) (nodes : List Carrier) : List (Part × Nat) → Carrier → Prop
  | [], real => real = zero
  | term :: rest, real =>
      ∃ coefficients slice others,
        values term.2 (.list (.real .all)) = some (realList coefficients) ∧
          term.1.slice values nodes = some slice ∧
          termsDenote values nodes rest others ∧
          real = Construction.Dedekind.add (dot coefficients slice) others

/-- The real a form is at a reading of the rows and a list of nodes. -/
def Denotes (values : Lookup) (nodes : List Carrier) (form : Form) (real : Carrier) : Prop :=
  ∃ offset sum,
    offsetDenotes values form.offset offset ∧
      termsDenote values nodes form.terms sum ∧
      real = add offset sum

theorem zero_add (real : Carrier) : Construction.Dedekind.add zero real = real := by
  real_grind

/-! ### Sums and scalings of forms -/

end

def addOffset : Option Nat → Option Nat → M context (Option Nat)
  | none, offset => pure offset
  | some left, none => pure (some left)
  | some left, some right =>
      do
        let row ← intern (.add left right)
        pure (some row)

/-- One term into terms ordered by part. A term on a part already present adds
its coefficients to that part's. -/
def insertTerm (term : Part × Nat) : List (Part × Nat) → M context (List (Part × Nat))
  | [] => pure [term]
  | head :: rest =>
      if head.1 = term.1 then do
        let row ← intern (.addPadded head.2 term.2)
        pure ((head.1, row) :: rest)
      else if term.1.before head.1 then pure (term :: head :: rest)
      else do
        let inserted ← insertTerm term rest
        pure (head :: inserted)

def insertTerms : List (Part × Nat) → List (Part × Nat) → M context (List (Part × Nat))
  | [], into => pure into
  | term :: rest, into =>
      do
        let next ← insertTerm term into
        insertTerms rest next

def add (left right : Form) : M context Form := do
  let offset ← addOffset left.offset right.offset
  let terms ← insertTerms right.terms left.terms
  pure ⟨offset, terms⟩

def scaleOffset (factor : Nat) : Option Nat → M context (Option Nat)
  | none => pure none
  | some row =>
      do
        let scaled ← intern (.mul factor row)
        pure (some scaled)

def scaleTerms (factor : Nat) : List (Part × Nat) → M context (List (Part × Nat))
  | [] => pure []
  | term :: rest =>
      do
        let row ← intern (.scale factor term.2)
        let others ← scaleTerms factor rest
        pure ((term.1, row) :: others)

def scale (factor : Nat) (form : Form) : M context Form := do
  let offset ← scaleOffset factor form.offset
  let terms ← scaleTerms factor form.terms
  pure ⟨offset, terms⟩

noncomputable section

theorem addOffset_spec (env : Env base context) (left right : Option Nat) :
    Spec env (addOffset left right) fun offset values =>
      ∀ first second,
        offsetDenotes values left first →
          offsetDenotes values right second →
          offsetDenotes values offset (Construction.Dedekind.add first second) := by
  cases left with
  | none =>
      simp only [addOffset]
      refine Spec.pure _ fun values first second leftHeld rightHeld => ?_
      have isZero : first = zero := leftHeld
      rw [isZero, zero_add]
      exact rightHeld
  | some left =>
      cases right with
      | none =>
          simp only [addOffset]
          refine Spec.pure _ fun values first second leftHeld rightHeld => ?_
          have isZero : second = zero := rightHeld
          have same : Construction.Dedekind.add first second = first := by rw [isZero]; real_grind
          rw [same]
          exact leftHeld
      | some right =>
          simp only [addOffset]
          refine Spec.bind _ (Spec.intern (.add left right)) fun row =>
            Spec.pure _ fun values read first second leftHeld rightHeld => ?_
          obtain ⟨wanted, valued, found⟩ := read
          have agree := Option.some.inj (valued.symm.trans (value_add leftHeld rightHeld))
          subst agree
          exact found

theorem insertTerm_spec (env : Env base context) (nodes : List Carrier) (term : Part × Nat) :
    ∀ terms : List (Part × Nat),
      Spec env (insertTerm term terms) fun result values =>
        ∀ coefficients slice sum,
          values term.2 (.list (.real .all)) = some (realList coefficients) →
            term.1.slice values nodes = some slice →
            termsDenote values nodes terms sum →
            termsDenote values nodes result (Construction.Dedekind.add (dot coefficients slice) sum)
  | [] => by
      simp only [insertTerm]
      exact Spec.pure _ fun values coefficients slice sum rowHeld sliceHeld termsHeld =>
        ⟨coefficients, slice, sum, rowHeld, sliceHeld, termsHeld, rfl⟩
  | head :: rest => by
      simp only [insertTerm]
      split
      · next same =>
        refine Spec.bind _ (Spec.intern (.addPadded head.2 term.2)) fun row =>
          Spec.pure _ fun values read coefficients slice sum rowHeld sliceHeld termsHeld => ?_
        obtain ⟨headRow, headSlice, others, headHeld, headSliceHeld, restHeld, rfl⟩ := termsHeld
        obtain ⟨wanted, valued, found⟩ := read
        have agree := Option.some.inj (valued.symm.trans (value_addPadded headHeld rowHeld))
        subst agree
        have moved := headSliceHeld
        rw [same] at moved
        have sameSlice := Option.some.inj (moved.symm.trans sliceHeld)
        subst sameSlice
        refine ⟨_, headSlice, others, found, headSliceHeld, restHeld, ?_⟩
        rw [dot_addPadded]
        real_grind
      · split
        · exact Spec.pure _ fun values coefficients slice sum rowHeld sliceHeld termsHeld =>
            ⟨coefficients, slice, sum, rowHeld, sliceHeld, termsHeld, rfl⟩
        · refine Spec.bind _ (insertTerm_spec env nodes term rest) fun inserted =>
            Spec.pure _ fun values step coefficients slice sum rowHeld sliceHeld termsHeld => ?_
          obtain ⟨headRow, headSlice, others, headHeld, headSliceHeld, restHeld, rfl⟩ :=
            termsHeld
          refine ⟨headRow, headSlice, _, headHeld, headSliceHeld,
            step coefficients slice others rowHeld sliceHeld restHeld, ?_⟩
          real_grind

theorem insertTerms_spec (env : Env base context) (nodes : List Carrier) :
    ∀ terms into : List (Part × Nat),
      Spec env (insertTerms terms into) fun result values =>
        ∀ first second,
          termsDenote values nodes terms first →
            termsDenote values nodes into second →
            termsDenote values nodes result (Construction.Dedekind.add first second)
  | [], into => by
      simp only [insertTerms]
      refine Spec.pure _ fun values first second termsHeld intoHeld => ?_
      have isZero : first = zero := termsHeld
      rw [isZero, zero_add]
      exact intoHeld
  | term :: rest, into => by
      simp only [insertTerms]
      refine Spec.bind _ (insertTerm_spec env nodes term into) fun next =>
        Spec.weaken (insertTerms_spec env nodes rest next)
          fun result values others step first second termsHeld intoHeld => ?_
      obtain ⟨coefficients, slice, sum, rowHeld, sliceHeld, restHeld, rfl⟩ := termsHeld
      have same : Construction.Dedekind.add (Construction.Dedekind.add (dot coefficients slice) sum)
            second =
          Construction.Dedekind.add sum
            (Construction.Dedekind.add (dot coefficients slice) second) := by real_grind
      rw [same]
      exact others sum _ restHeld (step coefficients slice second rowHeld sliceHeld intoHeld)

/-- The sum of two forms is the sum of their reals. -/
theorem add_spec (env : Env base context) (nodes : List Carrier) (left right : Form) :
    Spec env (left.add right) fun form values =>
      ∀ first second,
        left.Denotes values nodes first →
          right.Denotes values nodes second →
          form.Denotes values nodes (Probability.Real.Construction.Dedekind.add first second) := by
  simp only [Form.add]
  refine Spec.bind _ (addOffset_spec env left.offset right.offset) fun offset =>
    Spec.bind _ (insertTerms_spec env nodes right.terms left.terms) fun terms =>
      Spec.pure _ fun values termsStep offsetStep first second leftHeld rightHeld => ?_
  obtain ⟨leftOffset, leftSum, leftOffsetHeld, leftTermsHeld, rfl⟩ := leftHeld
  obtain ⟨rightOffset, rightSum, rightOffsetHeld, rightTermsHeld, rfl⟩ := rightHeld
  refine ⟨_, _, offsetStep leftOffset rightOffset leftOffsetHeld rightOffsetHeld,
    termsStep rightSum leftSum rightTermsHeld leftTermsHeld, ?_⟩
  real_grind

theorem scaleOffset_spec (env : Env base context) (factor : Nat) (offset : Option Nat) :
    Spec env (scaleOffset factor offset) fun scaled values =>
      ∀ scalar real,
        values factor (.real .all) = some (Carrier.Stock.Real.realLift scalar) →
          offsetDenotes values offset real →
          offsetDenotes values scaled (mul scalar real) := by
  cases offset with
  | none =>
      simp only [scaleOffset]
      refine Spec.pure _ fun values scalar real _ offsetHeld => ?_
      have isZero : real = zero := offsetHeld
      show mul scalar real = zero
      rw [isZero]
      real_grind
  | some row =>
      simp only [scaleOffset]
      refine Spec.bind _ (Spec.intern (.mul factor row)) fun scaled =>
        Spec.pure _ fun values read scalar real factorHeld offsetHeld => ?_
      obtain ⟨wanted, valued, found⟩ := read
      have agree := Option.some.inj (valued.symm.trans (value_mul factorHeld offsetHeld))
      subst agree
      exact found

theorem scaleTerms_spec (env : Env base context) (nodes : List Carrier) (factor : Nat) :
    ∀ terms : List (Part × Nat),
      Spec env (scaleTerms factor terms) fun result values =>
        ∀ scalar sum,
          values factor (.real .all) = some (Carrier.Stock.Real.realLift scalar) →
            termsDenote values nodes terms sum →
            termsDenote values nodes result (mul scalar sum)
  | [] => by
      simp only [scaleTerms]
      refine Spec.pure _ fun values scalar sum _ termsHeld => ?_
      have isZero : sum = zero := termsHeld
      show mul scalar sum = zero
      rw [isZero]
      real_grind
  | term :: rest => by
      simp only [scaleTerms]
      refine Spec.bind _ (Spec.intern (.scale factor term.2)) fun row =>
        Spec.bind _ (scaleTerms_spec env nodes factor rest) fun others =>
          Spec.pure _ fun values step read scalar sum factorHeld termsHeld => ?_
      obtain ⟨coefficients, slice, restSum, rowHeld, sliceHeld, restHeld, rfl⟩ := termsHeld
      obtain ⟨wanted, valued, found⟩ := read
      have agree := Option.some.inj (valued.symm.trans (value_scale factorHeld rowHeld))
      subst agree
      refine ⟨_, slice, _, found, sliceHeld, step scalar restSum factorHeld restHeld, ?_⟩
      rw [dot_scale]
      real_grind

/-- A form scaled by a real row is the product of their reals. -/
theorem scale_spec (env : Env base context) (nodes : List Carrier) (factor : Nat) (form : Form) :
    Spec env (form.scale factor) fun scaled values =>
      ∀ scalar real,
        values factor (.real .all) = some (Carrier.Stock.Real.realLift scalar) →
          form.Denotes values nodes real →
          scaled.Denotes values nodes (mul scalar real) := by
  simp only [Form.scale]
  refine Spec.bind _ (scaleOffset_spec env factor form.offset) fun offset =>
    Spec.bind _ (scaleTerms_spec env nodes factor form.terms) fun terms =>
      Spec.pure _ fun values termsStep offsetStep scalar real factorHeld formHeld => ?_
  obtain ⟨offsetReal, sum, offsetHeld, termsHeld, rfl⟩ := formHeld
  refine ⟨_, _, offsetStep scalar offsetReal factorHeld offsetHeld,
    termsStep scalar sum factorHeld termsHeld, ?_⟩
  real_grind

end

end RePPL.Inference.Marginal.Affine.Form
