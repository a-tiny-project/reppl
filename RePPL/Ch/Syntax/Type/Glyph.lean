module
public meta import Lean.Elab.Term.TermElabM

public import RePPL.Ch.Syntax.Type
public import Lean.Elab.Term
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Parser.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type.Glyph

/-- Nonnegative real numbers (`x ≥ 0`), used for likelihood weights, densities,
and unnormalized scale parameters in `λCh` models (`Ty.real .nonneg`). -/
syntax (name := nnrealGlyph) "ℝ≥0" : term

/-- Strictly positive real numbers (`x > 0`), used for standard deviations,
variances, rates, and shape parameters in `λCh` models (`Ty.real .positive`). -/
syntax (name := positiveGlyph) "ℝ>0" : term

/-- Nonzero real numbers (`x ≠ 0`), used for safe divisors in `λCh` models
(`Ty.real .nonzero`). -/
syntax (name := nonzeroGlyph) "ℝ≠0" : term

/-- Real numbers strictly above `-1` (`x > -1`), the domain of `log1p` in `λCh`
models (`Ty.real .aboveMinusOne`). -/
syntax (name := aboveMinusOneGlyph) "ℝ>-1" : term

/-- Quote a mathematical surface type expression into a `λCh` `Ty` value (for
example, `ty% (ℝ × 𝕀)` builds `.product (.real .all) (.real .unitInterval)`). -/
syntax:lead (name := tyTerm) "ty% " term : term

syntax recordTypeField := ident " : " term

syntax (name := recordType) "{" recordTypeField,+ "}" : term

abbrev named (_fields : List String) (ty : Ty) : Ty := ty

/-- `ty_argument% a` is an argument of a type spelled with `ty%`: the Church type `a`
spells where the argument is a `Ty`, and `a` itself where it is any other term. -/
syntax:lead (name := tyArgument) "ty_argument% " term:max : term

/-- `ty_local% w church own` is a word the reader maps to a Church type, read at
elaboration as Lean reads a name: `own`, the author's local named `w`, where one
is in scope, and `church` otherwise. -/
syntax:lead (name := tyLocal) "ty_local% " ident ppSpace term:max ppSpace term:max : term

/-- `ty_lean% τ` reads `τ`, whose head word is already decided to be Lean's own
type. -/
syntax:lead (name := tyLean) "ty_lean% " term:max : term

/-- The deepest type the reader descends into. Descent is bounded by this
constant rather than by Lean's recursion depth. -/
def depthLimit : Nat := 64

/-- The Church base types by the names that spell them. -/
def baseTypes : List (Lean.Name × Lean.Name) :=
  [(`Unit, ``Ty.unit), (`Bool, ``Ty.bool), (`𝔹, ``Ty.bool), (`Nat, ``Ty.nat), (`ℕ, ``Ty.nat),
    (`String, ``Ty.atom)]

def realTypes : List (Lean.Name × Lean.Name) :=
  [(`Real, ``Domain.all), (`ℝ, ``Domain.all), (`NNReal, ``Domain.nonneg),
    (`UnitInterval, ``Domain.unitInterval), (`𝕀, ``Domain.unitInterval)]

/-- Glyphs that name Lean types and never Church ones. -/
def foreignTypes : List Lean.Name := [`ℚ, `ℤ, `ℂ, `Rat, `Int, `Float]

/-- The words above that are names of Lean's own types, each beside the
constant it names. The reader maps such a word only where Lean's name
resolution reads it as that constant; symbols are reserved outright. -/
def leanTypeNames : List (Lean.Name × Lean.Name) :=
  [(`Unit, `Unit), (`Bool, `Bool), (`Nat, `Nat), (`String, `String), (`Real, `Real),
    (`NNReal, `Probability.Real.NNReal),
    (`UnitInterval, `Probability.Measure.Real.UnitInterval), (`Rat, `Rat), (`Int, `Int),
    (`Float, `Float), (`List, `List), (`Option, `Option), (`Fin, `Fin), (`Sum, `Sum),
    (`Thunk, `Thunk)]

/-- Whether the word at `stx` means the Lean type the reader maps it from. It
does when every declaration Lean resolves it to is that type, or when none is.
When only the author's own declaration resolves, the word is that declaration;
when both resolve at one level, the word is ambiguous. -/
def leanReading (stx : Lean.Syntax) (leanType : Lean.Name) : Lean.MacroM Bool := do
  let word := stx.getId.eraseMacroScopes
  let candidates := (← Lean.Macro.resolveGlobalName stx.getId).filterMap fun (name, fields) =>
    if fields.isEmpty then some name else none
  let others := candidates.filter (· != leanType)
  if others.isEmpty then return true
  unless candidates.contains leanType do return false
  let spelled := ", ".intercalate (others.map fun name => s!"`{name}`")
  Lean.Macro.throwErrorAt stx s!"`{word}` is ambiguous here: it names Lean's `{leanType}`, which \
    the surface reads as a Church type, and {spelled}. Qualify the declaration you mean."

@[noinline] def otherTypeSyntax
    (readRecord : Lean.Syntax → Array Lean.Syntax → Nat → Lean.MacroM (Lean.TSyntax `term))
    (stx : Lean.Syntax) (fuel : Nat) (decided : Bool := false) :
    Lean.MacroM (Lean.TSyntax `term) := do
  if stx.getKind == ``recordType then return ← readRecord stx stx[1].getSepArgs fuel
  if stx.getKind == Lean.choiceKind then
    if let some record := stx.getArgs.find? (·.getKind == ``recordType) then
      return ← readRecord record record[1].getSepArgs fuel
  if stx.isIdent then
    let name := stx.getId.eraseMacroScopes
    if let some leanType := leanTypeNames.lookup name then
      unless decided do
        unless ← leanReading stx leanType do return ⟨stx⟩
        let word : Lean.Ident := ⟨stx⟩
        return ← `(ty_local% $word (ty_lean% $word) $word)
    for (spelling, constructor) in baseTypes do
      if name == spelling then return Lean.mkCIdentFrom stx constructor (canonical := true)
    for (spelling, domain) in realTypes do
      if name == spelling then
        let domain : Lean.TSyntax `term := Lean.mkCIdentFrom stx domain
        return ← `(RePPL.Ch.Syntax.Type.Ty.real $domain)
    if foreignTypes.contains name then
      Lean.Macro.throwErrorAt stx s!"`{name}` is not a Church type. The base types are \
        `Unit`, `𝔹`, `ℕ`, `ℝ`, `ℝ≥0`, `ℝ>0`, `ℝ≠0`, `ℝ>-1`, `𝕀`, and `String`."
  if stx.getKind == `Lean.Parser.Term.app && stx[0].isIdent then
    let arguments ← stx[1].getArgs.mapM fun argument =>
      if argument.getKind == ``Lean.Parser.Term.namedArgument then pure argument
      else (·.raw) <$> `(ty_argument% $(⟨argument⟩))
    return ⟨stx.setArg 1 (stx[1].setArgs arguments)⟩
  return ⟨stx⟩

/-- Why `Fin` over a list of other than one extent is not a type: an index
names one axis, and a tensor with several is read one axis at a time. -/
def axesRefusal (axes : Nat) : String :=
  let written := if axes == 0 then "`Fin []` names no axis" else "`Fin [m, n]` names several axes"
  s!"{written}, and an index names one. A tensor `A^[m, n]` is `(A^[n])^[m]`, read one axis at \
    a time: bind an index per axis, as in `⟨i j ↦ e⟩` or `∑ i, ∑ j, e`, and read `t[i, j]`."

/-- Read a Church type spelling as a term of type `Ty`. A spelling this reader
does not know is returned unchanged, so an expression of type `Ty` remains an
escape: `.real .all`, `pointType`, or a bound variable. -/
partial def typeSyntax (stx : Lean.Syntax) (fuel : Nat := depthLimit)
    (decided : Bool := false) :
    Lean.MacroM (Lean.TSyntax `term) := do
  match fuel with
  | 0 => Lean.Macro.throwErrorAt stx "Church type nesting exceeds the surface depth limit"
  | fuel + 1 =>
      if !decided && stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent then
        if let some leanType := leanTypeNames.lookup stx[0].getId.eraseMacroScopes then
          let own ← otherTypeSyntax recordSyntax stx fuel
          unless ← leanReading stx[0] leanType do return own
          let head : Lean.Ident := ⟨stx[0]⟩
          return ← `(ty_local% $head (ty_lean% $(⟨stx⟩)) $own)
      match stx with
      | `(($inner)) => typeSyntax inner fuel
      | `(ℝ≥0) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.nonneg)
      | `(ℝ ≥ 0) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.nonneg)
      | `(ℝ>0) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.positive)
      | `(ℝ > 0) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.positive)
      | `(ℝ≠0) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.nonzero)
      | `(ℝ ≠ 0) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.nonzero)
      | `(ℝ>-1) => `(RePPL.Ch.Syntax.Type.Ty.real RePPL.Ch.Syntax.Type.Domain.aboveMinusOne)
      | `(List $element) =>
          `($(Lean.mkCIdent `RePPL.Ch.Syntax.Type.Ty.list) $(← typeSyntax element fuel))
      | `(Option $element) =>
          `(RePPL.Ch.Syntax.Type.Ty.sum RePPL.Ch.Syntax.Type.Ty.unit $(← typeSyntax element fuel))
      | `(Fin [$extent]) => `(RePPL.Ch.Syntax.Type.Ty.index [$extent])
      | `(Fin [$extents,*]) => Lean.Macro.throwErrorAt stx (axesRefusal extents.getElems.size)
      | `(Fin $shape) => `(RePPL.Ch.Syntax.Type.Ty.index $shape)
      | `($element ^ [$extents,*]) =>
          extents.getElems.foldrM (init := ← typeSyntax element fuel) fun extent inner =>
            `(RePPL.Ch.Syntax.Type.Ty.tensor [$extent] $inner)
      | `($element ^ $shape) =>
          `(RePPL.Ch.Syntax.Type.Ty.tensor $shape $(← typeSyntax element fuel))
      | `(Thunk $body) =>
          let some (grade, result) ← (computationType? body fuel).run
            | Lean.Macro.throwErrorAt body
                "a thunk suspends a computation. Write `Thunk (Prob τ)` or `Thunk (Measure τ)`."
          `(RePPL.Ch.Syntax.Type.Ty.thunk $grade $result)
      | `($left → $right) =>
          `(RePPL.Ch.Syntax.Type.Ty.arrow $(← typeSyntax left fuel) $(← typeSyntax right fuel))
      | `($left × $right) =>
          `(RePPL.Ch.Syntax.Type.Ty.product $(← typeSyntax left fuel) $(← typeSyntax right fuel))
      | `($left ⊕ $right) =>
          `(RePPL.Ch.Syntax.Type.Ty.sum $(← typeSyntax left fuel) $(← typeSyntax right fuel))
      | `(Sum $left $right) =>
          `(RePPL.Ch.Syntax.Type.Ty.sum $(← typeSyntax left fuel) $(← typeSyntax right fuel))
      | `(Prob $_) | `(Measure $_) =>
          Lean.Macro.throwErrorAt stx "this is a computation type. It belongs after `⊢`, as in \
        `Γ ⊢ Prob τ`, or inside a thunk, as in `Thunk (Prob τ)`."
      | _ => otherTypeSyntax recordSyntax stx fuel decided
where
  recordSyntax (stx : Lean.Syntax) (fields : Array Lean.Syntax) (fuel : Nat) :
      Lean.MacroM (Lean.TSyntax `term) := do
    let mut names : Array String := #[]
    let mut types : Array (Lean.TSyntax `term) := #[]
    for field in fields do
      let name := field[0]
      let written := name.getId.eraseMacroScopes
      unless written.isAtomic do
        Lean.Macro.throwErrorAt name s!"a field is named by one identifier, not `{written}`"
      let written := written.toString (escape := false)
      if names.contains written then
        Lean.Macro.throwErrorAt name s!"this record type has two fields named `{written}`"
      names := names.push written
      types := types.push (← typeSyntax field[2] fuel)
    let some last := types.back?
      | Lean.Macro.throwErrorAt stx "a record type has at least one field"
    let product ← types.pop.foldrM (init := last) fun left right =>
      `(RePPL.Ch.Syntax.Type.Ty.product $left $right)
    let spelled := names.map fun name => Lean.Syntax.mkStrLit name
    `(RePPL.Ch.Syntax.Type.Glyph.named [$spelled,*] $product)
  /-- `Prob τ` and `Measure τ`, as a grade and a result type. -/
  computationType? (stx : Lean.Syntax) (fuel : Nat) :
      OptionT Lean.MacroM (Lean.TSyntax `term × Lean.TSyntax `term) := do
    match stx with
    | `(($inner)) => computationType? inner fuel
    | `(Prob $result) => return (← `(RePPL.Ch.Syntax.Type.Grade.prob), ← typeSyntax result fuel)
    | `(Measure $result) => return (← `(RePPL.Ch.Syntax.Type.Grade.sfin), ← typeSyntax result fuel)
    | _ => failure

macro_rules
  | `(ty% $ty) => typeSyntax ty

macro_rules
  | `(ty_lean% $ty) => typeSyntax ty (decided := true)

/-- An argument is read as a Church type when the head expects a `Ty` there, and
elaborated as written otherwise: a Lean type, a number, or any other term. -/
@[term_elab tyArgument] meta def elabTyArgument : Lean.Elab.Term.TermElab := fun stx expected? => do
  Lean.Elab.Term.tryPostponeIfNoneOrMVar expected?
  let argument := stx[1]
  if let some expected := expected? then
    let expected ← Lean.Meta.whnfR (← Lean.instantiateMVars expected)
    if expected.isConstOf ``RePPL.Ch.Syntax.Type.Ty then
      return ← Lean.Elab.Term.elabTerm (← Lean.Elab.liftMacroM (typeSyntax argument)) expected
  Lean.Elab.Term.elabTerm argument expected?

/-- Which reading of a `ty_local%` stands: the author's local where one named by
its word is in scope, and the Church type otherwise. -/
def localReading (stx : Lean.Syntax) : Lean.Elab.TermElabM Lean.Syntax := do
  if ((← Lean.getLCtx).findFromUserName? stx[1].getId).isSome then return stx[3]
  return stx[2]

@[term_elab tyLocal] meta def elabTyLocal : Lean.Elab.Term.TermElab := fun stx expected? => do
  Lean.Elab.Term.elabTerm (← localReading stx) expected?

/-- The reader's output with its head settled: a `ty_local%` read against the
local context and a `ty_lean%` expanded, so a consumer that inspects the head
sees the term elaboration reads. -/
partial def settledReading (stx : Lean.Syntax) : Lean.Elab.TermElabM Lean.Syntax := do
  if stx.getKind == ``tyLocal then return ← settledReading (← localReading stx)
  if stx.getKind == ``tyLean then
    return ← settledReading (← Lean.Elab.liftMacroM (typeSyntax stx[1] (decided := true)))
  return stx

end RePPL.Ch.Syntax.Type.Glyph

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
