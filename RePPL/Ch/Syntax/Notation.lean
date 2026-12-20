module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Type.Glyph
public meta import RePPL.Ch.Syntax.Type.Glyph
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.AutoDecl
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.AutoDecl
import all Lean.SubExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.SubExpr
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Mathematical spellings for Church types and judgments.

`Γ ⊢ τ` is `Val Γ τ`, `Γ ⊢ Prob τ` is `Code Γ .prob τ`, and `Γ ⊢ Measure τ`
is `Code Γ .sfin τ`. A bare `⊢ τ` has the empty context. `ty% τ` is the `Ty`
that `τ` spells. Inside these forms the glyphs `ℝ`, `ℕ`, `𝔹`, `𝕀`, `ℝ≥0`, `ℝ>0`,
`ℝ≠0`, and `ℝ>-1` name Church base types, and `×`, `⊕`, `→`, `Option`, `List`, `Thunk`, `Fin`,
and `τ^shape` build compound ones. They name nothing outside these forms, so
Lean's own universe gains no Church alias.

`ℝ`, `ℕ`, `𝔹`, and `𝕀` are letter-like, so Lean reads them as identifiers and
`typeSyntax` matches them by name. `ℝ≥0`, `ℝ>0`, `ℝ≠0`, and `ℝ>-1` are declared
as single tokens so that they print and read back without spaces; `ℝ ≥ 0`,
`ℝ > 0`, and `ℝ ≠ 0` with spaces still read.

Every form here is a macro, and this module imports no `Lean` module, so a
module on the `RePPL.lean` path may import it without loading the compiler.
The spellings `Val Γ τ` and `Code Γ .prob τ` keep working.

A context in a judgment is written as a textbook writes it, outermost first:
`[𝕀, ℕ] ⊢ τ` is `Val [.nat, .real .unitInterval] τ`, whose innermost entry `ℕ` is the
`Ctx` head. `(Γ, 𝔹, ℕ) ⊢ τ` extends a Lean `Ctx` named `Γ` by `𝔹` and then `ℕ`.
Any other term in context position is taken as a Lean `Ctx`, head first.
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Notation

/-- Type of an open `λCh` model or expression parameterized by inputs in `Γ`:
write `Γ ⊢ Prob τ` for a normalized distribution, `Γ ⊢ Measure τ` for a scored
unnormalized model, and `Γ ⊢ τ` for a deterministic value expression.

Expands `Γ ⊢ Prob τ` to `Code Γ .prob τ`, `Γ ⊢ Measure τ` to `Code Γ .sfin τ`,
and `Γ ⊢ τ` to `Val Γ τ`. Inside `[τ₁, …, τₖ] ⊢ …`, parameters are written
outermost first and reversed into `Ctx`. -/
syntax:20 (name := judgment) term:21 " ⊢ " term:20 : term

/-- Type of a closed `λCh` model or expression with no free parameters:
`⊢ Prob τ` for a closed distribution, `⊢ Measure τ` for a closed scored model,
and `⊢ τ` for a closed deterministic value.

Expands to the same `Code [] …` or `Val [] …` judgment as `[] ⊢ …`. -/
syntax:20 (name := closedJudgment) "⊢ " term:20 : term

/-- The tokens of a term, in source order. -/
partial def tokens : Lean.Syntax → List String
  | .atom _ text => [text]
  | .ident _ _ name _ => [name.eraseMacroScopes.toString]
  | .node _ _ args => args.toList.flatMap tokens
  | .missing => []

/-- A term's source text rebuilt from its tokens, spaced as a person spaces it.
This module imports no `Lean` module, so `Syntax.reprint` is out of reach. -/
def spelled (stx : Lean.Syntax) : String :=
  let opens := ["(", "[", "⟨"]
  let closes := [")", "]", "⟩", ","]
  let (text, _) := (tokens stx).foldl (init := ("", true)) fun (text, glued) token =>
    let text := if glued || closes.contains token then text ++ token else text ++ " " ++ token
    (text, opens.contains token)
  text

/-- The glyph spelling of a dotted `Ty` term such as `.product .nat .real`, and
whether it needs parentheses as an operand. -/
partial def glyphText? (stx : Lean.Syntax) (fuel : Nat := Type.Glyph.depthLimit) :
    Option (String × Bool) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let operand (stx : Lean.Syntax) : Option String := do
        let (text, compound) ← glyphText? stx fuel
        return if compound then s!"({text})" else text
      let shape (stx : Lean.Syntax) : Option String := do
        guard (stx.getKind == `«term[_]»)
        let extents ← stx[1].getSepArgs.toList.mapM (·.isNatLit?)
        return s!"[{", ".intercalate (extents.map toString)}]"
      if stx.getKind == `Lean.Parser.Term.paren then glyphText? stx[1] fuel
      else if stx.getKind == ``Type.Glyph.tyTerm then
        let text := spelled stx[1]
        some (text, text.contains ' ')
      else if stx.isIdent then some (stx.getId.eraseMacroScopes.toString, false)
      else if stx.getKind == `Lean.Parser.Term.dotIdent then
        match stx[1].getId with
        | `unit => some ("Unit", false)
        | `bool => some ("𝔹", false)
        | `nat => some ("ℕ", false)
        | `atom => some ("String", false)
        | `real => some ("ℝ", false)
        | `nnreal => some ("ℝ≥0", false)
        | `positive => some ("ℝ>0", false)
        | `nonzero => some ("ℝ≠0", false)
        | `aboveMinusOne => some ("ℝ>-1", false)
        | `unitInterval => some ("𝕀", false)
        | _ => none
      else if stx.getKind == `Lean.Parser.Term.app &&
          stx[0].getKind == `Lean.Parser.Term.dotIdent then
        match stx[0][1].getId, stx[1].getArgs.toList with
        | `real, [domain] =>
            do
              guard (domain.getKind == `Lean.Parser.Term.dotIdent)
              let read ← match domain[1].getId with
                | `all => some Type.Domain.all
                | `nonneg => some Type.Domain.nonneg
                | `positive => some Type.Domain.positive
                | `nonzero => some Type.Domain.nonzero
                | `aboveMinusOne => some Type.Domain.aboveMinusOne
                | `unitInterval => some Type.Domain.unitInterval
                | _ => none
              some (read.glyph, false)
        | `product, [left, right] => do some (s!"{← operand left} × {← operand right}", true)
        | `sum, [left, right] => do some (s!"{← operand left} ⊕ {← operand right}", true)
        | `arrow, [left, right] => do some (s!"{← operand left} → {← operand right}", true)
        | `list, [element] => do some (s!"List {← operand element}", true)
        | `index, [extents] => do some (s!"Fin {← shape extents}", true)
        | `tensor, [extents, element] => do some (s!"{← operand element}^{← shape extents}", false)
        | `thunk, [grade, result] =>
            do
              let computation ← match grade.getKind, grade[1].getId with
                | `Lean.Parser.Term.dotIdent, `prob => some "Prob"
                | `Lean.Parser.Term.dotIdent, `sfin => some "Measure"
                | _, _ => none
              some (s!"Thunk ({computation} {← operand result})", true)
        | _, _ => none
      else none

/-- Whether a context entry is spelled as a `Ty` term, with a dotted constructor or
with `ty%`, as a printed head-first `Ctx` spells it. -/
def dotted (stx : Lean.Syntax) : Bool :=
  stx.getKind == `Lean.Parser.Term.dotIdent ||
    stx.getKind == ``Type.Glyph.tyTerm ||
    (stx.getKind == `Lean.Parser.Term.app && stx[0].getKind == `Lean.Parser.Term.dotIdent)

/-- Read a context. A list literal reads its entries as Church types, outermost
first, and a tuple `(Γ, τ, …)` extends the context `Γ`. Any other term is a
Lean `Ctx`.

A list of dotted constructors, such as `[.nat, .unitInterval]`, or of `ty%`
entries, such as `[ty% ℕ, ty% 𝕀]`, is how a head-first `Ctx` is spelled and
printed. Read outermost first it would name the reverse
context, silently whenever the entries read the same both ways, so it fails
with the glyph list in the judgment's order. -/
partial def contextSyntax (stx : Lean.Syntax) (fuel : Nat := Type.Glyph.depthLimit) :
    Lean.MacroM (Lean.TSyntax `term) := do
  match fuel with
  | 0 => Lean.Macro.throwErrorAt stx "Church context nesting exceeds the surface depth limit"
  | fuel + 1 =>
      match stx with
      | `(($inner)) => contextSyntax inner fuel
      | `([$entries,*]) =>
          if entries.getElems.any (dotted ·.raw) then
            let written := entries.getElems.reverse.toList.mapM (glyphText? ·.raw |>.map (·.1))
            let advice := match written with
              | some texts => s!"Write `[{", ".intercalate texts}] ⊢ …`."
              | none => "Write its entries as glyph types, outermost first."
            Lean.Macro.throwErrorAt stx s!"a judgment lists its context outermost first, and \
          this list is spelled as a head-first `Ctx`. {advice}"
          let mut types : Array (Lean.TSyntax `term) := #[]
          for entry in entries.getElems do
            if let `(($_ : $_)) := entry then
              Lean.Macro.throwErrorAt entry "a context lists types, outermost first. Names belong \
            to `ch% x, y ⊢` and to `ch def` parameters."
            types := types.push (← Type.Glyph.typeSyntax entry)
          `(([$types.reverse,*] : RePPL.Ch.Syntax.Core.Ctx))
      | `(($outer, $entries,*)) =>
          let mut context ← contextSyntax outer fuel
          for entry in entries.getElems do
            context ← `((List.cons $(← Type.Glyph.typeSyntax entry) $context : RePPL.Ch.Syntax.Core.Ctx))
          return context
      | `($_ :: $_) =>
          -- A cons reads innermost first, the reverse of every other context here.
          Lean.Macro.throwErrorAt stx "a context lists types outermost first. Extend a context `Γ` \
        as `(Γ, τ) ⊢ …`, whose innermost entry is `τ`."
      | _ => return ⟨stx⟩

/-- The judgment type of a phrase in `context` whose result `result` spells. -/
def judgmentSyntax (context : Lean.TSyntax `term) (result : Lean.Syntax) :
    Lean.MacroM (Lean.TSyntax `term) := do
  match result with
  | `(Prob $ty) =>
      `(RePPL.Ch.Syntax.Core.Code $context RePPL.Ch.Syntax.Type.Grade.prob $(← Type.Glyph.typeSyntax ty))
  | `(Measure $ty) =>
      `(RePPL.Ch.Syntax.Core.Code $context RePPL.Ch.Syntax.Type.Grade.sfin $(← Type.Glyph.typeSyntax ty))
  | `(Prob) | `(Measure) =>
      Lean.Macro.throwErrorAt result "`Prob` and `Measure` take one Church result type"
  | _ => `(RePPL.Ch.Syntax.Core.Val $context $(← Type.Glyph.typeSyntax result))

syntax:max (name := contextTerm) "ctx% " term:max : term

macro_rules
  | `(ctx% $context) => contextSyntax context
  | `($context ⊢ $result) => do judgmentSyntax (← contextSyntax context) result
  | `(⊢ $result) => do judgmentSyntax (← `(([] : RePPL.Ch.Syntax.Core.Ctx))) result

end RePPL.Ch.Syntax.Notation

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
