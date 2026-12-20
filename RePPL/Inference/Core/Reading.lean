module

public import Lean.Meta.Basic
public import Lean.Data.Json
public import Lean.PrettyPrinter
public import Lean.Widget.TaggedText
public meta import Lean.Meta.Basic
public meta import Lean.Data.Json
public meta import Lean.PrettyPrinter
public meta import Lean.Widget.TaggedText
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # A proposition as a reader writes it

A request's answer proves a proposition about quasi-Borel maps and encodings.
A reader who knows probability writes the same proposition with a measure for
each program and a bound parameter: `∀ θ, ⟦sampler θ⟧ = ⟦program θ⟧`. `read`
produces both that text and a nested semantic span tree (`Span[]`) from the
proposition itself, so the text and its interactive annotations follow the
proposition when a definition changes.

A rule reads the applications of one constant. `read` reads a term by its
atoms, its bound variables, the connectives it knows, and the rules registered
for its head, and fails where none applies. A proposition with a part no rule
reads therefore has no reading, and its reader is shown the proposition as
Lean prints it. A module registers a rule with
`meta initialize registerRule ``head rule`. -/

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Core.Reading

open Lean Meta

/-- Merge adjacent plain text nodes and drop empty strings from a span array. -/
def compactSpans (spans : Array Json) : Array Json := Id.run do
  let mut out : Array Json := #[]
  for span in spans do
    match span with
    | .str "" => pure ()
    | .str text =>
        match out.back? with
        | some (.str prev) => out := out.set! (out.size - 1) (.str (prev ++ text))
        | _ => out := out.push (.str text)
    | other => out := out.push other
  return out

/-- Extract the plain rendered text of a `Span` node. -/
partial def spanPlainText (span : Json) : String :=
  match span with
  | .str s => s
  | .obj _ =>
      match span.getObjValAs? String "text" with
      | .ok s => s
      | .error _ =>
          match span.getObjValAs? (Array Json) "parts" with
          | .ok parts => String.join (parts.toList.map spanPlainText)
          | .error _ => ""
  | _ => ""

/-- Extract the plain rendered text of a `Span[]` array. -/
def spansPlainText (spans : Array Json) : String :=
  String.join (spans.toList.map spanPlainText)

/-- A plain text span node. -/
def spanText (text : String) : Json :=
  Json.str text

/-- A leaf span referencing a library Lean constant. -/
def spanRef (ref : Name) (text : String) (label? : Option String := none) : Json :=
  let fields : List (String × Json) := [("text", Json.str text), ("ref", Json.str ref.toString)]
  Json.mkObj (match label? with | some label => fields ++ [("label", Json.str label)] | none => fields)

/-- A nested span referencing a library Lean constant while preserving inner interactive spans. -/
def spanRefParts (ref : Name) (parts : Array Json) (label? : Option String := none) : Json :=
  let parts := compactSpans parts
  if parts.isEmpty then spanRef ref "" label?
  else
    let base : List (String × Json) :=
      match parts with
      | #[.str s] => [("text", Json.str s), ("ref", Json.str ref.toString)]
      | _ => [("parts", Json.arr parts), ("ref", Json.str ref.toString)]
    Json.mkObj (match label? with | some label => base ++ [("label", Json.str label)] | none => base)

/-- A leaf span referencing a user or notebook declaration by local name. -/
def spanLocal (localName : String) (text : String := localName) (label? : Option String := none) : Json :=
  let fields : List (String × Json) := [("text", Json.str text), ("local", Json.str localName)]
  Json.mkObj (match label? with | some label => fields ++ [("label", Json.str label)] | none => fields)

/-- A nested span referencing a user or notebook declaration while preserving inner spans. -/
def spanLocalParts (localName : String) (parts : Array Json) (label? : Option String := none) : Json :=
  let parts := compactSpans parts
  if parts.isEmpty then spanLocal localName "" label?
  else
    let base : List (String × Json) :=
      match parts with
      | #[.str s] => [("text", Json.str s), ("local", Json.str localName)]
      | _ => [("parts", Json.arr parts), ("local", Json.str localName)]
    Json.mkObj (match label? with | some label => base ++ [("label", Json.str label)] | none => base)

/-- Turn a local atom name (such as `track` or `filter.residual`) into semantic spans. -/
def localAtomSpans (name : String) : Array Json :=
  match name.splitOn "." with
  | [base, field] =>
      let fieldRef? : Option Name := match field with
        | "residual" => some `RePPL.Inference.Marginal.Frame.Collapsed.residual
        | "readback" => some `RePPL.Inference.Marginal.Frame.Collapsed.readback
        | "program" => some `RePPL.Inference.Marginal.Frame.Collapsed.program
        | "exhibit" => some `RePPL.Inference.Core.Answer.exhibit
        | _ => none
      match fieldRef? with
      | some ref => #[spanLocal base base, spanText ".", spanRef ref field]
      | none => #[spanLocal base base, spanText s!".{field}"]
  | _ => #[spanLocal name name]

/-- A term as read, carrying both plain text and a nested semantic span tree.
`tight` says the text stands as an argument without parentheses. -/
structure Read where
  text : String
  spans : Array Json := #[Json.str text]
  tight : Bool := true
  deriving Inhabited

/-- The text as an argument. -/
def Read.argument (read : Read) : String :=
  if read.tight then read.text else s!"({read.text})"

/-- The spans as an argument, adding parentheses when the reading is not tight. -/
def Read.argSpans (read : Read) : Array Json :=
  if read.tight then read.spans else #[spanText "("] ++ read.spans ++ #[spanText ")"]

/-- Construct a `Read` referencing a single library constant. -/
def Read.ofRef (ref : Name) (text : String) (tight : Bool := true) : Read :=
  { text, spans := #[spanRef ref text], tight }

/-- Construct a `Read` referencing a user or notebook atom. -/
def Read.ofLocal (name : String) (tight : Bool := true) : Read :=
  { text := name, spans := localAtomSpans name, tight }

/-- The names a reading uses: `atoms` for the terms the reader already knows by
a name, and `bound` for the variables bound so far. -/
structure Context where
  atoms : Array (Expr × String) := #[]
  bound : List (FVarId × String) := []

abbrev ReadM := ReaderT Context MetaM

/-- A rule reads an application of the constant it is registered for, and
fails on one it does not read. -/
abbrev Rule := Expr → ReadM Read

initialize rules : IO.Ref (Array (Name × Rule)) ← IO.mkRef #[]

def registerRule (head : Name) (rule : Rule) : IO Unit :=
  rules.modify (·.push (head, rule))

/-- Pick a readable binder name for an inner quantifier without colliding with bound names. -/
def freshBinderName (hint : Name) (used : List String) : String :=
  let raw := hint.eraseMacroScopes.getString!
  let base := if raw.isEmpty || raw == "_" || raw.startsWith "_" then "x" else raw
  let candidates := [base, "x", "y", "z", "v", "w", "μ", "ν", "k"]
  match candidates.find? (!used.contains ·) with
  | some picked => picked
  | none => s!"{base}{used.length}"

/-- Read a term, or fail where it has a part nothing reads. The outermost
bound variable is the parameters, written `θ`. -/
partial def read (term : Expr) : ReadM Read := do
  let term := (← instantiateMVars term).consumeMData.headBeta
  let context ← readThe Context
  if let some (_, name) := context.atoms.find? (·.1 == term) then
    return Read.ofLocal name
  if let .fvar bound := term then
    if let some name := context.bound.lookup bound then
      return { text := name, spans := #[spanText name] }
  if let .forallE name domain body info := term then
    if !body.hasLooseBVars then
      let premise ← read domain
      let conclusion ← read body
      return {
        text := s!"{premise.argument} → {conclusion.text}"
        spans := compactSpans (premise.argSpans ++ #[spanText " → "] ++ conclusion.spans)
        tight := false }
    let binderName :=
      if context.bound.isEmpty then "θ"
      else freshBinderName name (context.bound.map (·.2))
    return ← withLocalDecl name info domain fun local_ =>
      withReader (fun (context : Context) =>
          { context with bound := (local_.fvarId!, binderName) :: context.bound }) do
        let body ← read (body.instantiate1 local_)
        return ({
          text := s!"∀ {binderName}, {body.text}"
          spans := compactSpans (#[spanText s!"∀ {binderName}, "] ++ body.spans)
          tight := false } : Read)
  match term.getAppFnArgs with
  | (``Eq, #[_, left, right]) =>
      let l ← read left
      let r ← read right
      return {
        text := s!"{l.text} = {r.text}"
        spans := compactSpans (l.spans ++ #[spanText " = "] ++ r.spans)
        tight := false }
  | (``Iff, #[left, right]) =>
      let l ← read left
      let r ← read right
      return {
        text := s!"{l.argument} ↔ {r.argument}"
        spans := compactSpans (l.argSpans ++ #[spanText " ", spanRef ``Iff "↔", spanText " "] ++ r.argSpans)
        tight := false }
  | (``And, #[left, right]) =>
      let l ← read left
      let r ← read right
      return {
        text := s!"{l.argument} ∧ {r.argument}"
        spans := compactSpans (l.argSpans ++ #[spanText " ∧ "] ++ r.argSpans)
        tight := false }
  | (``LE.le, #[_, _, left, right]) =>
      let l ← read left
      let r ← read right
      return {
        text := s!"{l.text} ≤ {r.text}"
        spans := compactSpans (l.spans ++ #[spanText " ", spanRef ``LE.le "≤", spanText " "] ++ r.spans)
        tight := false }
  | (``LT.lt, #[_, _, left, right]) =>
      let l ← read left
      let r ← read right
      return {
        text := s!"{l.text} < {r.text}"
        spans := compactSpans (l.spans ++ #[spanText " ", spanRef ``LT.lt "<", spanText " "] ++ r.spans)
        tight := false }
  | (``Exists, #[domain, .lam name _ body info]) =>
      let binderName := freshBinderName name (context.bound.map (·.2))
      return ← withLocalDecl name info domain fun local_ =>
        withReader (fun (context : Context) =>
            { context with bound := (local_.fvarId!, binderName) :: context.bound }) do
          let body ← read (body.instantiate1 local_)
          return ({
            text := s!"∃ {binderName}, {body.text}"
            spans := compactSpans (#[spanRef ``Exists "∃", spanText s!" {binderName}, "] ++ body.spans)
            tight := false } : Read)
  | (``Prod.fst, #[_, _, pair]) =>
      if let some (_, name) := context.atoms.find? (·.1 == term) then
        return Read.ofLocal name
      let p ← read pair
      return {
        text := s!"{p.argument}.1"
        spans := compactSpans (p.argSpans ++ #[spanText ".", spanRef ``Prod.fst "1"])
        tight := true }
  | (``Prod.snd, #[_, _, pair]) =>
      if let some (_, name) := context.atoms.find? (·.1 == term) then
        return Read.ofLocal name
      let p ← read pair
      return {
        text := s!"{p.argument}.2"
        spans := compactSpans (p.argSpans ++ #[spanText ".", spanRef ``Prod.snd "2"])
        tight := true }
  | _ => pure ()
  if let some head := term.getAppFn.constName? then
    for (registered, rule) in ← rules.get do
      if registered == head then
        let found? ← try some <$> rule term catch _ => pure none
        if let some found := found? then return found
  if let .app function argument := term then
    if context.atoms.any (·.1 == function) then
      let f ← read function
      let a ← read argument
      return {
        text := s!"{f.text} {a.argument}"
        spans := compactSpans (f.spans ++ #[spanText " "] ++ a.argSpans)
        tight := false }
    if let .fvar bound := function then
      if context.bound.lookup bound |>.isSome then
        let f ← read function
        let a ← read argument
        return {
          text := s!"{f.text} {a.argument}"
          spans := compactSpans (f.spans ++ #[spanText " "] ++ a.argSpans)
          tight := false }
  failure

/-- The reading of a proposition with the given names for its atoms, if every
part of it is read. -/
def reading? (proposition : Expr) (atoms : Array (Expr × String)) : MetaM (Option String) :=
  try
    return some (← (read proposition).run { atoms }).text
  catch _ => return none

/-- The reading and semantic span tree of a proposition with the given names for
its atoms, if every part of it is read. -/
def readingWithSpans? (proposition : Expr) (atoms : Array (Expr × String)) :
    MetaM (Option (String × Array Json)) :=
  try
    let result ← (read proposition).run { atoms }
    return some (result.text, compactSpans result.spans)
  catch _ => return none

def isLibraryRoot (name : Name) : Bool :=
  match name.getRoot with
  | `RePPL | `Church | `Init | `Std | `Lean | `Nat | `Int | `Float | `Bool | `String | `Char
  | `List | `Array | `Option | `Prod | `Sum | `Unit | `PUnit | `Fin | `Subtype | `Sigma | `PSigma
  | `Eq | `HEq | `And | `Or | `Not | `Iff | `Exists | `True | `False | `LE | `LT | `GE | `GT
  | `Ne | `Rat | `IO | `Except | `Id | `NeZero => true
  | _ => false

/-- Built-in `λCh` type glyphs and keywords mapped to their Lean constant names. -/
def churchGlyphRefs : Array (String × Name) := #[
  ("ℝ>-1", `RePPL.Ch.Syntax.Type.Domain.aboveMinusOne),
  ("ℝ>0", `RePPL.Ch.Syntax.Type.Domain.positive),
  ("ℝ≥0", `RePPL.Ch.Syntax.Type.Domain.nonneg),
  ("ℝ≠0", `RePPL.Ch.Syntax.Type.Domain.nonzero),
  ("ℝ", `RePPL.Ch.Syntax.Type.Domain.all),
  ("𝕀", `RePPL.Ch.Syntax.Type.Domain.unitInterval),
  ("ℕ", `RePPL.Ch.Syntax.Type.Ty.nat),
  ("𝔹", `RePPL.Ch.Syntax.Type.Ty.bool)
]

/-- Built-in `λCh` surface identifier keywords mapped to their Lean constant names. -/
def churchIdentRef? (ident : String) : Option Name :=
  match ident with
  | "Prob" => some `RePPL.Ch.Syntax.Type.Grade.prob
  | "Measure" => some `RePPL.Ch.Syntax.Type.Grade.sfin
  | "score" => some `RePPL.Ch.Syntax.Core.Code.score
  | "mem" => some `RePPL.Ch.Syntax.Core.Code.mem
  | "tabulate" => some `RePPL.Ch.Syntax.Core.Val.tabulate
  | "force" => some `RePPL.Ch.Syntax.Core.Code.force
  | "thunk" => some `RePPL.Ch.Syntax.Core.Val.thunk
  | "normal" => some `RePPL.Distributions.Prelude.Normal.normal
  | "bernoulli" => some `RePPL.Distributions.Prelude.Bernoulli.bernoulli
  | "uniform" => some `RePPL.Distributions.Prelude.Uniform.uniform
  | "categorical" => some `RePPL.Distributions.Prelude.Categorical.categorical
  | "beta" => some `RePPL.Distributions.Beta.Code.beta
  | "gamma" => some `RePPL.Distributions.Gamma.Code.gamma
  | "geometric" => some `RePPL.Distributions.Geometric.Code.geometric
  | "normalDensity" => some `RePPL.Distributions.Normal.Likelihood.normalDensity
  | "List" => some ``List
  | "Option" => some ``Option
  | "Prod" => some ``Prod
  | "Unit" => some ``Unit
  | "Nat" => some ``Nat
  | "Float" => some ``Float
  | "Bool" => some ``Bool
  | _ => none

def isAsciiIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

def isAsciiIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

def charsMatchAt (chars : Array Char) (idx : Nat) (needle : Array Char) : Bool :=
  if idx + needle.size > chars.size then false
  else Id.run do
    for k in [:needle.size] do
      if chars[idx + k]! != needle[k]! then return false
    return true

/-- Annotate pretty-printed `λCh` code or type text with `ref` spans for callees,
domain glyphs (`ℝ>0`, `ℝ≥0`, `𝕀`, `ℝ`), and built-in operators, plus `local` spans
for notebook identifiers. Every character of `text` is preserved verbatim. -/
def annotateChurchSpans (env : Environment) (text : String)
    (callees : Array (String × Name) := #[]) (locals : Array String := #[]) : Array Json := Id.run do
  let chars := text.toList.toArray
  let glyphs := churchGlyphRefs.map fun (g, n) => (g, g.toList.toArray, n)
  let mut out : Array Json := #[]
  let mut i : Nat := 0
  while i < chars.size do
    let mut matchedGlyph : Option (String × Nat × Name) := none
    for (gStr, gChars, gRef) in glyphs do
      if matchedGlyph.isNone && charsMatchAt chars i gChars then
        if env.contains gRef then
          matchedGlyph := some (gStr, gChars.size, gRef)
    if let some (gStr, gLen, gRef) := matchedGlyph then
      out := out.push (spanRef gRef gStr)
      i := i + gLen
    else if isAsciiIdentStart chars[i]! then
      let start := i
      i := i + 1
      while i < chars.size && isAsciiIdentCont chars[i]! do
        i := i + 1
      let tok := String.ofList (chars.extract start i).toList
      if let some (_, ref) := callees.find? (fun p => p.1 == tok) then
        if env.contains ref && (isLibraryRoot ref || (env.getModuleIdxFor? ref).isSome) then
          out := out.push (spanRef ref tok)
        else
          out := out.push (spanLocal tok tok)
      else if let some ref := churchIdentRef? tok then
        if env.contains ref then
          out := out.push (spanRef ref tok)
        else
          out := out.push (spanText tok)
      else if locals.contains tok then
        out := out.push (spanLocal tok tok)
      else
        out := out.push (spanText tok)
    else
      out := out.push (spanText (String.singleton chars[i]!))
      i := i + 1
  return compactSpans out

/-- Collect all `(shortName, fullName)` callees referenced inside a `λCh` expression
(via `chCall` metadata marks and constant heads). -/
partial def collectChurchCallees (e : Expr) : Array (String × Name) :=
  (go e #[]).qsort (fun a b => a.1 < b.1)
where
  addName (acc : Array (String × Name)) (n : Name) : Array (String × Name) :=
    if n.isAnonymous || n.isInternal || isPrivateName n then acc
    else
      let short := n.getString!
      if short.isEmpty || acc.any (fun p => p.1 == short) then acc
      else acc.push (short, n)
  go (e : Expr) (acc : Array (String × Name)) : Array (String × Name) :=
    match e with
    | .mdata data inner =>
        let acc := match data.find `chCall with
          | some (.ofName callee) => addName acc callee
          | _ => acc
        go inner acc
    | .const n _ => addName acc n
    | .app f a => go a (go f acc)
    | .lam _ d b _ => go b (go d acc)
    | .forallE _ d b _ => go b (go d acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .proj _ _ s => go s acc
    | _ => acc

def hasInteractiveSpan (spans : Array Json) : Bool :=
  spans.any fun s => match s with | .obj _ => true | _ => false

def childHasRef (spans : Array Json) (ref : String) : Bool :=
  spans.any fun s =>
    match s.getObjValAs? String "ref" with
    | .ok r => r == ref
    | .error _ => false

def isLocalNotebookDecl (env : Environment) (name : Name) : Bool :=
  !isLibraryRoot name && (env.getModuleIdxFor? name).isNone

def infoExpr? : Elab.Info → Option Expr
  | .ofDelabTermInfo ti => some ti.expr
  | .ofTermInfo ti => some ti.expr
  | _ => none

/-- Convert Lean's `TaggedText` and delaborator `PosMap` into a `Span[]` JSON array
preserving exact text while attaching `ref` on library constants and `local` on
user atoms and notebook declarations. -/
partial def taggedToSpans (env : Environment) (infos : SubExpr.PosMap Elab.Info)
    (locals : Array (Expr × String)) (localNames : Array String)
    (callees : Array (String × Name)) : Widget.TaggedText (Nat × Nat) → Array Json
  | .text s =>
      if s.isEmpty then #[]
      else #[spanText s]
  | .append arr =>
      compactSpans (arr.foldl (init := #[]) fun acc child =>
        acc ++ taggedToSpans env infos locals localNames callees child)
  | .tag (pos, _) inner =>
      let children := taggedToSpans env infos locals localNames callees inner
      let plain := inner.stripTags
      if plain.isEmpty then #[]
      else
        match infos.get? pos >>= infoExpr? with
        | none => children
        | some rawExpr =>
            let expr := rawExpr.consumeMData
            if let some (_, localName) := locals.find? (fun (atom, _) =>
                atom.consumeMData == expr ||
                  (expr.isConst && atom.consumeMData.constName? == expr.constName?)) then
              if hasInteractiveSpan children then
                #[spanLocalParts localName children]
              else
                #[spanLocal localName plain]
            else if let .const constName _ := expr then
              if constName.isAnonymous || constName.isInternal then children
              else if isLocalNotebookDecl env constName then
                let short := constName.getString!
                if hasInteractiveSpan children then #[spanLocalParts short children]
                else #[spanLocal short plain]
              else
                if hasInteractiveSpan children then #[spanRefParts constName children]
                else #[spanRef constName plain]
            else if let some headName := expr.getAppFn.constName? then
              if headName == `RePPL.Ch.Syntax.Core.Phrase ||
                  headName == `RePPL.Ch.Syntax.Core.Code ||
                  headName == `RePPL.Ch.Syntax.Core.Val ||
                  headName == `RePPL.Ch.Syntax.Type.Ty ||
                  headName == `RePPL.Ch.Syntax.Type.Ty.real then
                if !hasInteractiveSpan children then
                  let localCallees := collectChurchCallees expr ++ callees
                  annotateChurchSpans env plain localCallees localNames
                else children
              else if !hasInteractiveSpan children && !headName.isInternal && !isPrivateName headName then
                if isLocalNotebookDecl env headName then
                  #[spanLocal headName.getString! plain]
                else
                  #[spanRef headName plain]
              else if !childHasRef children headName.toString &&
                  !headName.isInternal && !isPrivateName headName &&
                  (headName == ``Eq || headName == ``Iff || headName == ``LE.le ||
                   headName == ``LT.lt || headName == ``Prod ||
                   headName.getRoot == `RePPL || headName.getRoot == `Church) then
                if isLocalNotebookDecl env headName then
                  #[spanLocalParts headName.getString! children]
                else
                  #[spanRefParts headName children]
              else children
            else children

/-- Pretty-print a Lean expression with nested semantic spans attaching `ref` on
library constants and `local` on user atoms and notebook declarations. -/
def exprSpans (e : Expr) (locals : Array (Expr × String) := #[]) (width : Nat := 100) :
    MetaM (String × Array Json) := do
  let e ← instantiateMVars e
  let env ← getEnv
  let ⟨fmt, infos⟩ ← PrettyPrinter.ppExprWithInfos e
  let tt := Widget.TaggedText.prettyTagged fmt 0 width
  let text := tt.stripTags
  let localNames := locals.map (·.2)
  let callees := collectChurchCallees e
  let rawSpans := taggedToSpans env infos locals localNames callees tt
  let spans :=
    if !hasInteractiveSpan rawSpans then
      annotateChurchSpans env text callees localNames
    else
      compactSpans rawSpans
  return (text, spans)

/-- Pretty-print a `λCh` program expression with full callee and glyph semantic spans. -/
def churchProgramSpans (e : Expr) (locals : Array String := #[]) (width : Nat := 100) :
    MetaM (String × Array Json) := do
  let e ← instantiateMVars e
  let env ← getEnv
  let text := (← Meta.ppExpr e).pretty width
  let callees := collectChurchCallees e
  let spans := annotateChurchSpans env text callees locals
  return (text, spans)

end RePPL.Inference.Core.Reading

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
