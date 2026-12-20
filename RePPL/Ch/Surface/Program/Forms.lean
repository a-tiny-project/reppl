module
import RePPL.Ch.Registry.Provenance

public import RePPL.Ch.Surface.Notation

@[expose] public section

/-! The surface forms a program can write, one row per form, and the two checks
that hold this table and the elaborator's marks (`RePPL.Ch.Registry.Provenance.formMarks`)
together: a mark no row names, and a row nothing marks. Only those checks read
the table, so `RePPL.Ch.Surface` does not import it and pays for none of it.

A form is what a user writes. Typed readings of one spelling are one row, and two
spellings that build one tree are two. A head that names no row is a Lean term the
surface took: it reads as `spliceHead`, never as an unregistered form. -/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Forms

open Lean Registry.Provenance

/-- A surface form and its one-line gloss. -/
structure _root_.RePPL.Ch.Surface.Core.Forms.Form where
  key : FormKey
  gloss : String
  deriving Inhabited

/-- A form a syntax kind alone names. -/
def _root_.RePPL.Ch.Surface.Core.Forms.byKind (position : FormPosition) (kind : Name)
    (gloss : String) : Core.Forms.Form :=
  { key := { position, kind }, gloss }

/-- A form an identifier or an application of one names. -/
def _root_.RePPL.Ch.Surface.Core.Forms.byHead (position : FormPosition) (head : Name) (arity : Nat)
    (gloss : String) : Core.Forms.Form :=
  let kind := if arity == 0 then `ident else ``Parser.Term.app
  { key := { position, kind, head, arity }, gloss }

/-- The forms a position reads by a binder, a declared program, or a Lean term,
written bare or applied. -/
def _root_.RePPL.Ch.Surface.Core.Forms.references (position : FormPosition) :
    Array Core.Forms.Form :=
  #[(FormKey.declaredHead, "a declared program"), (FormKey.spliceHead, "a Lean term")].flatMap
    fun (head, gloss) =>
      #[{ key := { position, kind := `ident, head }, gloss },
        { key := { position, kind := ``Parser.Term.app, head }, gloss := s!"{gloss}, applied" }]

/-- The forms a value position reads. -/
def _root_.RePPL.Ch.Surface.Core.Forms.values : Array Core.Forms.Form :=
  Core.Forms.references .value ++
    #[
      { key := { position := .value, kind := `ident, head := FormKey.binderHead },
        gloss := "a variable" },
      { key := { position := .value, kind := ``Parser.Term.app, head := FormKey.binderHead },
        gloss := "a variable, applied" },
      { key := { position := .value, kind := ``Parser.Term.app },
        gloss := "an application of a value" },
      Core.Forms.byHead .value `roll 1 "a declared data value built from one layer",
      Core.Forms.byHead .value `unroll 1 "one layer of a declared data value",
      Core.Forms.byHead .value `listView 1 "a list viewed as empty or head and tail",
      Core.Forms.byHead .value `toReal 1 "inclusion into ℝ",
      Core.Forms.byHead .value `toNNReal 1 "inclusion or clamp into ℝ≥0",
      Core.Forms.byHead .value `natFloor 1 "the floor of a real, as a natural",
      Core.Forms.byHead .value `lgamma 1 "log Γ on ℝ>0",
      Core.Forms.byHead .value `toNonzero? 1 "classify a real as nonzero",
      Core.Forms.byHead .value `toAboveMinusOne? 1 "classify a real as above -1",
      Core.Forms.byHead .value `toNNReal? 1 "classify a real as nonnegative",
      Core.Forms.byHead .value `toUnitInterval? 1 "classify a real as in the unit interval",
      Core.Forms.byHead .value `reduce 2 "reduce a tensor by a host operation",
      Core.Forms.byHead .value `toNonzero 1 "a positive as a nonzero",
      Core.Forms.byHead .value `log1p 1 "log (1 + x) on ℝ>-1",
      Core.Forms.byHead .value `sin 1 "sine",
      Core.Forms.byHead .value `cos 1 "cosine",
      Core.Forms.byHead .value `atan 1 "arctangent",
      Core.Forms.byHead .value `normalCdf 1 "the standard normal CDF",
      Core.Forms.byHead .value `logNormalCdf 1 "log of the standard normal CDF",
      Core.Forms.byHead .value `tanh 1 "hyperbolic tangent",
      Core.Forms.byHead .value `logistic 1 "logistic sigmoid",
      Core.Forms.byHead .value `toPositive? 1 "classify a real as positive",
      Core.Forms.byHead .value `sqrt 1 "the root of ℝ≥0 or ℝ>0",
      Core.Forms.byHead .value `log 1 "the logarithm of ℝ>0",
      Core.Forms.byHead .value `exp 1 "the exponential at ℝ>0",
      Core.Forms.byHead .value `sum 1 "sum a tensor",
      Core.Forms.byHead .value `product 1 "multiply a tensor",
      Core.Forms.byHead .value `maximum 1 "the greatest entry of a tensor",
      Core.Forms.byHead .value `minimum 1 "the least entry of a tensor",
      Core.Forms.byHead .value `mean 1 "the mean of a tensor",
      Core.Forms.byHead .value `recompute 1 "a checkpointing boundary for reverse-mode recomputation",
      Core.Forms.byHead .value `dotGeneral 3 "a batched tensor contraction",
      Core.Forms.byHead .value `scatterAdd 3 "a sparse additive tensor update",
      Core.Forms.byHead .value `inl 1 "the left injection",
      Core.Forms.byHead .value `inr 1 "the right injection",
      Core.Forms.byHead .value `thunk 1 "suspend a computation",
      Core.Forms.byHead .value `tabulate 1 "a tensor from its entries",
      Core.Forms.byHead .value `wrap 1 "wrap a checked index",
      Core.Forms.byHead .value `clamp 1 "clamp a checked index",
      Core.Forms.byHead .value `abs 1 "absolute value",
      Core.Forms.byHead .value `some 1 "a present option",
      Core.Forms.byHead .value `foldr 3 "a list fold",
      Core.Forms.byHead .value `range 1 "the indices of a static extent or shape",
      Core.Forms.byHead .value `tensorIndex 2 "read a tensor at an index",
      Core.Forms.byHead .value `min 2 "the lesser of two",
      Core.Forms.byHead .value `max 2 "the greater of two",
      Core.Forms.byHead .value `true 0 "true",
      Core.Forms.byHead .value `false 0 "false",
      Core.Forms.byHead .value `none 0 "an absent option",
      Core.Forms.byHead .value `π 0 "π at ℝ>0",
      Core.Forms.byKind .value ``Parser.Term.paren "parentheses",
      Core.Forms.byKind .value ``Parser.Term.tuple "a tuple, or unit",
      Core.Forms.byKind .value ``Parser.Term.typeAscription "a type ascription",
      Core.Forms.byKind .value ``Parser.Term.anonymousCtor "a tabulation",
      Core.Forms.byKind .value ``Parser.Term.fun "a function",
      Core.Forms.byKind .value ``Expand.mapsTo "a function written with ↦",
      Core.Forms.byKind .value ``Parser.Term.let "a value let",
      Core.Forms.byKind .value ``Parser.Term.match "a match on a sum or a declared value",
      { key := { position := .value, kind := `ident, head := FormKey.constructorHead },
        gloss := "a declared constructor" },
      { key := { position := .value, kind := ``Parser.Term.app, head := FormKey.constructorHead },
        gloss := "a declared constructor, applied" },
      Core.Forms.byHead .value `fold 2 "a fold over a declared value",
      Core.Forms.byHead .value `layer 1 "a constructor layer with child seeds",
      Core.Forms.byKind .value ``Parser.Term.proj "a pair or record projection",
      Core.Forms.byKind .value ``Parser.Term.structInst "a record literal or update",
      Core.Forms.byKind .value ``Parser.Term.show "a Lean `show` taken as data",
      Core.Forms.byKind .value `str "a Lean string taken as an atom",
      Core.Forms.byKind .value `Rat.«term_/._» "a Lean rational, `a /. b`",
      Core.Forms.byKind .value `«term-_» "negation",
      Core.Forms.byKind .value `«term[_]» "a list literal",
      Core.Forms.byKind .value `«term_::_» "list cons",
      Core.Forms.byKind .value `«term_++_» "list append",
      Core.Forms.byKind .value `«term_+_» "addition",
      Core.Forms.byKind .value `«term_-_» "subtraction",
      Core.Forms.byKind .value `«term_*_» "multiplication",
      Core.Forms.byKind .value `«term_/_» "division",
      Core.Forms.byKind .value `«term_<_» "less than",
      Core.Forms.byKind .value `«term_==_» "equality",
      Core.Forms.byKind .value `«term_^_» "a power",
      Core.Forms.byKind .value `«term__[_]» "a tensor index",
      Core.Forms.byKind .value `termIfThenElse "a value branch",
      Core.Forms.byKind .value `«term_≤_» "at most",
      Core.Forms.byKind .value `«term_≥_» "at least",
      Core.Forms.byKind .value `«term_∧_» "and",
      Core.Forms.byKind .value `«term_∨_» "or",
      Core.Forms.byKind .value `«term_&&_» "boolean and",
      Core.Forms.byKind .value `«term_||_» "boolean or",
      Core.Forms.byKind .value `«term¬_» "not",
      Core.Forms.byKind .value `«term!_» "boolean not",
      Core.Forms.byKind .value ``Expand.squared "x²",
      Core.Forms.byKind .value ``Expand.squareRoot "√x",
      Core.Forms.byKind .value ``Expand.absoluteValue "|x|",
      Core.Forms.byKind .value ``Expand.readAlong "t[i, j]",
      Core.Forms.byKind .value ``RePPL.bigSum "∑ over a tensor",
      Core.Forms.byKind .value ``RePPL.bigProduct "∏ over a tensor",
      Core.Forms.byKind .value ``RePPL.bigSupremum "⨆ over a tensor",
      Core.Forms.byKind .value ``RePPL.bigInfimum "⨅ over a tensor",
      Core.Forms.byKind .value ``RePPL.bigSumOver "∑ over a list",
      Core.Forms.byKind .value ``RePPL.bigProductOver "∏ over a list",
      Core.Forms.byKind .value `«term∃_,_» "∃ over an index",
      Core.Forms.byKind .value ``Parser.Term.forall "∀ over an index",
      Core.Forms.byKind .value `literal "a numeral spelling"]

/-- The forms a computation position reads. -/
def _root_.RePPL.Ch.Surface.Core.Forms.computations : Array Core.Forms.Form :=
  Core.Forms.references .computation ++
    #[
      Core.Forms.byKind .computation ``Parser.Term.app "an application yielding a computation",
      Core.Forms.byKind .computation ``Parser.Term.proj "a projection yielding a computation",
      Core.Forms.byKind .computation ``Parser.Term.termReturn "return a value",
      Core.Forms.byKind .computation `«term_&&_» "short-circuit boolean and",
      Core.Forms.byKind .computation `«term_||_» "short-circuit boolean or",
      Core.Forms.byHead .computation `prim 1 "a primitive call",
      { key := { position := .computation, kind := ``Parser.Term.app, head := FormKey.drawHead },
        gloss := "a registered draw, applied" },
      Core.Forms.byHead .computation `exp 1 "the exponential at ℝ",
      Core.Forms.byHead .computation `log 1 "the logarithm, returned",
      Core.Forms.byHead .computation `sqrt 1 "the root, returned",
      Core.Forms.byHead .computation `pure 1 "return a value",
      Core.Forms.byHead .computation `score 1 "weigh by a nonnegative",
      Core.Forms.byHead .computation `promote 1 "promote an sfin computation to prob",
      Core.Forms.byHead .computation `normalize 1 "normalize an sfin computation",
      Core.Forms.byHead .computation `normalizeOk 1 "normalize without the failure case",
      Core.Forms.byHead .computation `lift 1 "a prob computation at sfin",
      Core.Forms.byHead .computation `force 1 "run a thunk",
      Core.Forms.byHead .computation `retry 1 "retry until it succeeds",
      Core.Forms.byHead .computation `loop 1 "loop until it stops",
      Core.Forms.byHead .computation `superpose 1 "superpose over a countable type",
      Core.Forms.byHead .computation `mem 1 "memoize over a key",
      Core.Forms.byHead .computation `mem 2 "memoize over a key with explicit evidence",
      Core.Forms.byHead .computation `normalizeTotal 1 "the total normalizer",
      Core.Forms.byHead .computation `vmap 2 "map over a tensor shape",
      Core.Forms.byHead .computation `fix 2 "general recursion",
      Core.Forms.byHead .computation `retryWithin 2 "retry within fuel",
      Core.Forms.byHead .computation `generateWithin 4
        "generate declared data within a staged depth bound",
      Core.Forms.byHead .computation `attemptWithin 4
        "attempt declared-data generation, returning none at the depth bound",
      Core.Forms.byHead .computation `retry 2 "retry with named state",
      Core.Forms.byHead .computation `π 0 "π at ℝ",
      Core.Forms.byHead .computation `uniform 0 "a uniform draw on 𝕀",
      Core.Forms.byHead .computation `fail 0 "the empty measure",
      Core.Forms.byKind .computation ``Parser.Term.paren "parentheses",
      Core.Forms.byKind .computation ``Parser.Term.do "a block",
      Core.Forms.byKind .computation ``Parser.Term.match "a match on a sum or a declared value",
      Core.Forms.byHead .computation `fold 2
        "a fold over a declared value, each node's computation run \
      after its children's",
      Core.Forms.byKind .computation `termIfThenElse "a computation branch",
      Core.Forms.byKind .computation ``Expand.squareRoot "√x, returned",
      Core.Forms.byKind .computation ``RePPL.bigSum "∑ superposing over a type",
      Core.Forms.byKind .computation ``Expand.mapsTo "mem (k : τ) ↦ m",
      Core.Forms.byKind .computation ``Expand.observeDraw "score an observation under a draw",
      Core.Forms.byKind .computation ``Expand.collectRows "collect a computation per list element in order",
      Core.Forms.byKind .computation ``Expand.choose "one of several values, drawn by weight",
      Core.Forms.byKind .computation ``Expand.memRecRankTuple
        "a ranked recursive memo over a tuple key",
      Core.Forms.byKind .computation ``Expand.memRecStructuralTuple
        "a recursive memo over a tuple key"]

/-- The forms a statement position reads. -/
def _root_.RePPL.Ch.Surface.Core.Forms.statements : Array Core.Forms.Form := #[
  Core.Forms.byKind .statement ``Expand.memBind "a named memo table",
  Core.Forms.byKind .statement ``Expand.memRecBind "a named recursive memo table",
  { key := { position := .statement, kind := ``Parser.Term.doExpr, head := .anonymous },
    gloss := "a bare computation" },
  { key := { position := .statement, kind := ``Parser.Term.doReturn, head := .anonymous },
    gloss := "return" },
  { key := { position := .statement, kind := ``Parser.Term.doFor, head := .anonymous },
    gloss := "a loop" },
  { key := { position := .statement, kind := ``Parser.Term.doIf, head := .anonymous },
    gloss := "a branch of blocks" },
  { key := { position := .statement, kind := ``Parser.Term.doMatch, head := .anonymous },
    gloss := "a match of blocks" },
  { key := { position := .statement, kind := ``Parser.Term.doReassign, head := .anonymous },
    gloss := "reassign to a value" },
  { key := { position := .statement, kind := ``Parser.Term.doReassignArrow, head := .anonymous },
    gloss := "reassign to a computation" },
  { key := { position := .statement, kind := ``Parser.Term.doLet, head := ``Parser.Term.letIdDecl },
    gloss := "let x := v" },
  { key :=
      { position := .statement, kind := ``Parser.Term.doLet, head := ``Parser.Term.letPatDecl },
    gloss := "let (a, b) := v" },
  { key :=
      { position := .statement,
        kind := ``Parser.Term.doLet,
        head := `mut ++ ``Parser.Term.letIdDecl },
    gloss := "let mut x := v" },
  { key :=
      { position := .statement, kind := ``Parser.Term.doLetArrow, head := ``Parser.Term.doIdDecl },
    gloss := "let x ← m" },
  { key :=
      { position := .statement, kind := ``Parser.Term.doLetArrow, head := ``Parser.Term.doPatDecl },
    gloss := "let (a, b) ← m" },
  { key :=
      { position := .statement,
        kind := ``Parser.Term.doLetArrow,
        head := `mut ++ ``Parser.Term.doIdDecl },
    gloss := "let mut x ← m" }]

/-- Every surface form. -/
def _root_.RePPL.Ch.Surface.Core.Forms.table : Array Core.Forms.Form :=
  Core.Forms.values ++ Core.Forms.computations ++ Core.Forms.statements

/-- The keys of `table`. -/
def _root_.RePPL.Ch.Surface.Core.Forms.keys : Std.HashSet FormKey :=
  Core.Forms.table.foldl (fun keys form => keys.insert form.key) {}

/-- The form a mark's key names. `prim` takes any number of arguments. A head no
row names is a Lean term the surface took. A syntax kind a test declares is a
test's own macro, which expands to forms of its own. -/
def _root_.RePPL.Ch.Surface.Core.Forms.read (key : FormKey) : FormKey :=
  if key.head == `prim && key.position == .computation then { key with arity := 1 }
  else if (`Tests).isPrefixOf key.kind then
    { key with kind := `ident, head := FormKey.spliceHead, arity := 0 }
  else if Core.Forms.keys.contains key || key.head.isAnonymous || key.position == .statement then
    key
  else { key with head := FormKey.spliceHead, arity := 0 }

/-- Every mark an imported module left, with that module. -/
def _root_.RePPL.Ch.Surface.Core.Forms.marks (env : Environment) : Array (Name × FormMark) :=
  Id.run do
    let mut marks := #[]
    for index in [0:env.header.moduleNames.size] do
      for mark in formMarks.getModuleEntries env index do
        marks := marks.push (env.header.moduleNames[index]!, mark)
    return marks

/-- The marks in `env` that no row names: syntax the elaborator handled and the
table does not list. -/
def _root_.RePPL.Ch.Surface.Core.Forms.unregistered (env : Environment) : Array (Name × FormMark) :=
  (Core.Forms.marks env).filter fun (_, mark) =>
    !Core.Forms.keys.contains (Core.Forms.read mark.key)

/-- The rows no mark in `env` names: a form nothing the environment holds writes,
so nothing shows it still works. -/
def _root_.RePPL.Ch.Surface.Core.Forms.unmarked (env : Environment) : Array Core.Forms.Form :=
  let found := (Core.Forms.marks env).foldl
    (fun found (_, mark) => found.insert (Core.Forms.read mark.key)) ({} : Std.HashSet FormKey)
  Core.Forms.table.filter (!found.contains ·.key)

end RePPL.Ch.Surface.Forms
