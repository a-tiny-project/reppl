module

public import RePPL.Ch.Syntax.Notation
public meta import RePPL.Ch.Syntax.Notation
public meta import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.NotationExtra
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.NotationExtra
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Ch.Surface.Expand

@[run_parser_attribute_hooks] meta def memKeyword : Lean.Parser.Parser :=
  Lean.Parser.nonReservedSymbol "mem" true

syntax (name := memBind) (priority := high)
  atomic(memKeyword ident " (" term " : " term ")" " ← ") term : doElem

syntax (name := memRecBind) (priority := high)
  atomic(memKeyword "rec" ident " (" term " : " term ")" (" by " term:27)? " ← ") term : doElem

syntax (name := memRecRank) atomic(memKeyword "rec") ident " (" ident " : " term ")" " by " term:27 " ↦ " term:25 : term
syntax (name := memRecStructural) atomic(memKeyword "rec") ident " (" ident " : " term ")" " ↦ " term:25 : term
syntax (name := memRecRankTuple) atomic(memKeyword "rec") ident " (" "(" term,+ ")" " : " term ")" " by " term:27 " ↦ " term:25 : term
syntax (name := memRecStructuralTuple) atomic(memKeyword "rec") ident " (" "(" term,+ ")" " : " term ")" " ↦ " term:25 : term

open Lean

syntax (name := valueNotation) "ch_value_notation% " term : term

syntax (name := codeNotation) "ch_code_notation% " term : term

syntax (name := statementNotation) "ch_statement_notation% " doElem : term

def heldByBinder : Name := `_ch_held

def isHeldByBinder (name : Name) : Bool :=
  name.hasMacroScopes && name.components.contains heldByBinder

end RePPL.Ch.Surface.Expand

namespace RePPL.Ch.Surface.Expand

open Lean

syntax:max (name := squared) term:max noWs "²" : term

syntax:max (name := squareRoot) "√" term:max : term

syntax:max (name := absoluteValue) atomic("|" noWs) term noWs "|" : term

syntax:25 (name := mapsTo) term:26 " ↦ " term:25 : term

syntax:max (name := readAlong) term:max noWs "[" withoutPosition(term ", " term,+) "]" : term

@[run_parser_attribute_hooks] meta def observeKeyword : Lean.Parser.Parser :=
  Lean.Parser.nonReservedSymbol "observe" true

syntax:lead (name := observeDraw) atomic(observeKeyword ppSpace term:max " ~ ") term : term

@[run_parser_attribute_hooks] meta def collectKeyword : Lean.Parser.Parser :=
  Lean.Parser.nonReservedSymbol "collect" true

syntax:lead (name := collectRows) atomic(collectKeyword ppSpace term:max " in ") termBeforeDo " do " doSeq : term

@[run_parser_attribute_hooks] meta def chooseKeyword : Lean.Parser.Parser :=
  Lean.Parser.nonReservedSymbol "choose" true

syntax chooseArm := ppLine "| " term " => " term

/-- `choose | w₁ => v₁ | … | wₙ => vₙ` draws `vᵢ` with probability `wᵢ / ∑ w`,
from one uniform draw. Weights are `ℝ≥0` and arms are values. At total zero
every arm has probability `1 / n`, as a categorical draw does. -/
syntax (name := choose) chooseKeyword chooseArm+ : term

end RePPL.Ch.Surface.Expand

/-! The big operators are scoped to `RePPL`, so they are in force inside every
`RePPL` namespace and after `open scoped RePPL`, and a Lean proof outside them
keeps Mathlib's `∑ x ∈ s, f`. -/

namespace RePPL

scoped syntax:lead (name := bigSum) "∑ " ident (" : " term)? ", " term : term

scoped syntax:lead (name := bigProduct) "∏ " ident (" : " term)? ", " term : term

scoped syntax:lead (name := bigSupremum) "⨆ " ident (" : " term)? ", " term : term

scoped syntax:lead (name := bigInfimum) "⨅ " ident (" : " term)? ", " term : term

scoped syntax:lead (name := bigSumOver) "∑ " ident " ∈ " term ", " term : term

scoped syntax:lead (name := bigProductOver) "∏ " ident " ∈ " term ", " term : term

end RePPL

namespace RePPL.Ch.Surface.Expand

open Lean

def depthLimit : Nat := Syntax.Type.Glyph.depthLimit

def generated (base : Name) (index : Nat) : Ident := mkIdent (.num base index)

def doBlock (statements : Array (TSyntax `doElem)) : Syntax :=
  let items := statements.map fun statement =>
    Syntax.node .none ``Parser.Term.doSeqItem #[statement, mkNullNode]
  Syntax.node .none ``Parser.Term.do
    #[mkAtom "do", Syntax.node .none ``Parser.Term.doSeqIndent #[mkNullNode items]]

def withResultHead : SyntaxNodeKind := `RePPL.Ch.Surface.Expand.withResultHead

def applyWithResult (written : Ident) (callee : Term) (arguments : Array Term) (result : Term) : Term :=
  Syntax.mkApp ⟨mkNode withResultHead #[callee, written]⟩ (arguments.push result)

def omittedElse : SyntaxNodeKind := `RePPL.Ch.Surface.Expand.omittedElse

def branchOn (condition onTrue onFalse : Term) : MacroM Term :=
  `(match (if $condition then inl () else inr () : Unit ⊕ Unit) with
    | inl $(generated `yes 0) => $onTrue
    | inr $(generated `no 0) => $onFalse)

def optionCases (option onNone : Term) (payload : Ident) (onSome : Term) : MacroM Term :=
  `(match $option:term with
    | inl $(generated `none 0) => $onNone
    | inr $payload:ident => $onSome)

def hoistable? (stx : Syntax) : Option (Name × Syntax × Option Syntax) :=
  if stx.isIdent &&
      stx.getId.eraseMacroScopes == `π &&
      !RePPL.Ch.Surface.Expand.isHeldByBinder stx.getId then
    some (`π, stx, none)
  else if stx.getKind == ``Parser.Term.app &&
      stx[0].isIdent &&
      stx[1].getNumArgs == 1 &&
      stx[0].getId.eraseMacroScopes == `exp &&
      !RePPL.Ch.Surface.Expand.isHeldByBinder stx[0].getId then
    some (`exp, stx[0], some stx[1][0])
  else none

def spelling (function : Name) : String × String × String :=
  if function == `π then ("π", "Code.ret (Val.widen … Val.pi)", "π")
  else (function.toString, s!"Code.ret (Val.widen … (Val.{function} …))", s!"{function}…")

def hoistedCall (head : Syntax) (operand? : Option Syntax) : Term :=
  match operand? with
  | some operand => Syntax.mkApp ⟨head⟩ #[⟨operand⟩]
  | none => ⟨head⟩

def tupleParts? (pattern : Syntax) : Option (Array Syntax) :=
  match pattern with
  | `(($first, $rest,*)) => some (#[first.raw] ++ rest.getElems.map (·.raw))
  | _ => none

/-- The bindings a pattern makes of `source`: a name binds it, `_` binds
nothing, and a tuple `(p₁, …, pₙ)` binds `source` once and each `pᵢ` to its
component, nesting to the right as `×` does. -/
partial def patternLets (pattern : Syntax) (source : Term) (fresh : Nat := 0) :
    MacroM (Array (Ident × Term) × Nat) := do
  if pattern.isIdent then return (#[(⟨pattern⟩, source)], fresh)
  if pattern.getKind == ``Parser.Term.hole then return (#[], fresh)
  let pattern := if pattern.getKind == ``Parser.Term.paren then pattern[1] else pattern
  let some parts := tupleParts? pattern
    | Macro.throwErrorAt pattern "a binding pattern is a name, `_`, or a tuple of patterns"
  let uses := parts.toList.reverse.dropWhile (·.isOfKind ``Parser.Term.hole)
  let reuse := source.raw.isIdent && !(uses.drop 1).any fun part =>
    (part.find? fun id =>
      id.isIdent && id.getId.eraseMacroScopes == source.raw.getId.eraseMacroScopes).isSome
  let (whole, lets, fresh) ← if reuse then pure (source, #[], fresh)
    else
      let whole := generated `pair fresh
      pure ((whole : Term), #[(whole, source)], fresh + 1)
  let mut lets := lets
  let mut fresh := fresh
  let mut rest := whole
  for h : position in [0:parts.size] do
    let component ← if position + 1 == parts.size then pure rest else `(($rest).1)
    let (inner, next) ← patternLets parts[position] component fresh
    lets := lets ++ inner
    fresh := next
    rest ← `(($rest).2)
  return (lets, fresh)

def patternStatements (pattern : Syntax) (source : Term) : MacroM (Array (TSyntax `doElem)) := do
  let (lets, _) ← patternLets pattern source
  lets.mapM fun (name, value) => `(doElem| let $name:ident := $value:term)

macro_rules
  | `(ch_value_notation% let $pattern:term := $value:term; $body:term) => do
    if (tupleParts? pattern).isNone then Macro.throwUnsupported
    let (lets, _) ← patternLets pattern value
    let bound ← lets.foldrM (β := Term) (init := body) fun (name, value) body =>
      `(let $name:ident := $value:term; $body)
    return bound.raw
  | `(ch_value_notation% $x:term²) => `($x * $x)
  | `(ch_value_notation% $left ≤ $right) => `(if $right < $left then false else true)
  | `(ch_value_notation% $left ≥ $right) => `(if $left < $right then false else true)
  | `(ch_value_notation% $left ∧ $right) => `(if $left then $right else false)
  | `(ch_value_notation% $left && $right) => `(if $left then $right else false)
  | `(ch_value_notation% $left ∨ $right) => `(if $left then true else $right)
  | `(ch_value_notation% $left || $right) => `(if $left then true else $right)
  | `(ch_value_notation% ¬ $operand) => `(if $operand then false else true)
  | `(ch_value_notation% ! $operand) => `(if $operand then false else true)
  | `(ch_value_notation% min $left $right) => `(if $left < $right then $left else $right)
  | `(ch_value_notation% max $left $right) => `(if $left < $right then $right else $left)
  | `(ch_value_notation% |$operand|) => `(if $operand < 0 then -$operand else $operand)
  | `(ch_value_notation% abs $operand) => `(if $operand < 0 then -$operand else $operand)

macro_rules
  | `(ch_value_notation% match $checked:term with
      | inside $i:ident => $onInside | below $b:ident => $onBelow | above $a:ident => $onAbove) => do
    let outside := generated `outside 0
    let branches ← `(match $(outside):ident with | inl $b => $onBelow | inr $a => $onAbove)
    `(match $checked:term with | inl $(outside):ident => $branches | inr $i => $onInside)
  | `(ch_value_notation% match $checked:term with
      | below $b:ident => $onBelow | above $a:ident => $onAbove | inside $i:ident => $onInside) => do
    let outside := generated `outside 0
    let branches ← `(match $(outside):ident with | inl $b => $onBelow | inr $a => $onAbove)
    `(match $checked:term with | inl $(outside):ident => $branches | inr $i => $onInside)
  | `(ch_value_notation% match $checked:term with
      | inside $i:ident => $onInside | outside $o:ident => $onOutside) =>
    `(match $checked:term with | inl $o => $onOutside | inr $i => $onInside)
  | `(ch_value_notation% match $checked:term with
      | outside $o:ident => $onOutside | inside $i:ident => $onInside) =>
    `(match $checked:term with | inl $o => $onOutside | inr $i => $onInside)
  | `(ch_value_notation% match $checked:term with
      | inside $i:ident => $onInside | outside _ => $onOutside) => do
    let outside := generated `outside 0
    `(match $checked:term with | inl $(outside):ident => $onOutside | inr $i => $onInside)

macro_rules
  | `(ch_code_notation% match $checked:term with
      | inside $i:ident => $onInside | below $b:ident => $onBelow | above $a:ident => $onAbove) => do
    let outside := generated `outside 0
    let branches ← `(match $(outside):ident with | inl $b => $onBelow | inr $a => $onAbove)
    `(match $checked:term with | inl $(outside):ident => $branches | inr $i => $onInside)
  | `(ch_code_notation% match $checked:term with
      | below $b:ident => $onBelow | above $a:ident => $onAbove | inside $i:ident => $onInside) => do
    let outside := generated `outside 0
    let branches ← `(match $(outside):ident with | inl $b => $onBelow | inr $a => $onAbove)
    `(match $checked:term with | inl $(outside):ident => $branches | inr $i => $onInside)
  | `(ch_code_notation% match $checked:term with
      | inside $i:ident => $onInside | outside $o:ident => $onOutside) =>
    `(match $checked:term with | inl $o => $onOutside | inr $i => $onInside)
  | `(ch_code_notation% match $checked:term with
      | outside $o:ident => $onOutside | inside $i:ident => $onInside) =>
    `(match $checked:term with | inl $o => $onOutside | inr $i => $onInside)
  | `(ch_code_notation% match $checked:term with
      | inside $i:ident => $onInside | outside _ => $onOutside) => do
    let outside := generated `outside 0
    `(match $checked:term with | inl $(outside):ident => $onOutside | inr $i => $onInside)

macro_rules
  | `(ch_value_notation% none) => `(inl ())
  | `(ch_value_notation% some $payload) => `(inr $payload)
  | `(ch_value_notation% match $option:term with
      | none => $onNone | some $payload:ident => $onSome) =>
    optionCases option onNone payload onSome
  | `(ch_value_notation% match $option:term with
      | some $payload:ident => $onSome | none => $onNone) =>
    optionCases option onNone payload onSome
  | `(ch_value_notation% match $option:term with
      | none => $onNone | some _ => $onSome) =>
    optionCases option onNone (generated `some 0) onSome
  | `(ch_value_notation% match $option:term with
      | some _ => $onSome | none => $onNone) =>
    optionCases option onNone (generated `some 0) onSome
  | `(ch_value_notation% ⟨_ ↦ $body⟩) => `(tabulate fun _ => $body)
  | `(ch_value_notation% ⟨$index:ident ↦ $body⟩) => `(tabulate fun $index => $body)
  | `(ch_value_notation% ⟨$index:ident $rest:ident* ↦ $body⟩) => do
    let inner ← rest.foldrM (fun name inner => `(tabulate fun $name => $inner)) body
    `(tabulate fun $index => $inner)
  | `(ch_value_notation% ⟨(_ : $shape) ↦ $body⟩) =>
    `(tabulate fun (_ : $shape) => $body)
  | `(ch_value_notation% ⟨($index:ident : $shape) ↦ $body⟩) =>
    `(tabulate fun ($index : $shape) => $body)

macro_rules
  | `(ch_code_notation% match $option:term with
      | none => $onNone | some $payload:ident => $onSome) =>
    optionCases option onNone payload onSome
  | `(ch_code_notation% match $option:term with
      | some $payload:ident => $onSome | none => $onNone) =>
    optionCases option onNone payload onSome
  | `(ch_code_notation% match $option:term with
      | none => $onNone | some _ => $onSome) =>
    optionCases option onNone (generated `some 0) onSome
  | `(ch_code_notation% match $option:term with
      | some _ => $onSome | none => $onNone) =>
    optionCases option onNone (generated `some 0) onSome

macro_rules
  | `(ch_code_notation% ∑ $index:ident : $domain, $body) =>
    `(superpose fun ($index : $domain) => $body)
  | `(ch_code_notation% ∑ $_index:ident, $_body) =>
    Macro.throwError "`∑` over measures reads its index type from an annotation, as in \
      `∑ x : 𝔹, m`"
  | `(ch_value_notation% observe $_:term ~ $_:term) =>
    Macro.throwError "`observe` scores a computation. Write it as a statement in a `do` block."
  | `(ch_code_notation% mem ($key:term : $domain) ↦ $body) =>
    `(mem fun ($key:term : $domain) => $body)
  | `(ch_code_notation% if $condition then $onTrue else $onFalse) =>
    branchOn condition onTrue onFalse

def reduction (operation : Ident) (index : Ident) (domain? : Option Term)
    (body : Term) : MacroM Term :=
  match domain? with
  | some domain => `($operation (tabulate fun ($index : $domain) => $body))
  | none => `($operation (tabulate fun $index => $body))

macro_rules
  | `(ch_value_notation% ∑ $index:ident $[: $domain?]?, $body) =>
    reduction (mkIdent `sum) index domain? body
  | `(ch_value_notation% ∏ $index:ident $[: $domain?]?, $body) =>
    reduction (mkIdent `product) index domain? body
  | `(ch_value_notation% ⨆ $index:ident $[: $domain?]?, $body) =>
    reduction (mkIdent `maximum) index domain? body
  | `(ch_value_notation% ⨅ $index:ident $[: $domain?]?, $body) =>
    reduction (mkIdent `minimum) index domain? body

/-- `∃ i, p` holds when `p` does at some index: `0 < ⨆ i, if p then 1 else 0`.
A tensor with no entries reduces to zero, so no index gives `false`. -/
def existsAt (index : Ident) (domain? : Option Term) (body : Term) : MacroM Term := do
  let indicator ← `(if $body then (1 : ℝ) else 0)
  `(0 < $(← reduction (mkIdent `maximum) index domain? indicator))

macro_rules
  | `(ch_value_notation% ∃ $index:ident, $body) => existsAt index none body
  | `(ch_value_notation% ∃ $index:ident : $domain, $body) => existsAt index (some domain) body
  | `(ch_value_notation% ∀ $index:ident, $body) => do
    `(!$(← existsAt index none (← `(!$body))))
  | `(ch_value_notation% ∀ $index:ident : $domain, $body) => do
    `(!$(← existsAt index (some domain) (← `(!$body))))

def suspended (stx : Syntax) : Bool :=
  stx.getKind == ``Parser.Term.do || stx.getKind == ``collectRows ||
    (stx.getKind == ``Parser.Term.app && stx[0].isIdent && stx[0].getId.eraseMacroScopes == `thunk)

def isFunction (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.fun || stx.isOfKind ``mapsTo

partial def containsNestedAction (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.nestedAction || stx.getArgs.any containsNestedAction

partial def nestedEffectPath? (stx : Syntax) (fuel : Nat) : Option (List Nat) := do
  let fuel + 1 := fuel | none
  if stx.isOfKind ``Parser.Term.nestedAction then return []
  guard (!(isFunction stx || stx.isOfKind ``Parser.Term.let ||
      stx.isOfKind ``Parser.Term.match || suspended stx))
  guard (containsNestedAction stx)
  match stx with
  | `(if $_ then $onTrue else $onFalse) =>
    if (nestedEffectPath? onTrue fuel).isSome || (nestedEffectPath? onFalse fuel).isSome then
      return []
  | `($_ && $_) | `($_ || $_) => return []
  | _ => pure ()
  for index in [:stx.getArgs.size] do
    if let some path := nestedEffectPath? (stx.getArg index) fuel then
      return index :: path
  none

def branchStatement (test onTrue onFalse : Term) : MacroM Syntax := do
  if (nestedEffectPath? test depthLimit).isSome then
    let name := generated `condition 0
    let draw ← `(doElem| let $name:ident ← do return $test)
    let branch ← branchOn name onTrue onFalse
    return doBlock #[draw, ← `(doElem| $branch:term)]
  let branch ← branchOn test onTrue onFalse
  return doBlock #[← `(doElem| $branch:term)]

def barrier? (stx : Syntax) : Option (String × String) :=
  match stx.getKind with
  | ``Parser.Term.fun => some ("`fun`", "whose body is a value")
  | ``Parser.Term.let => some ("`let`", "whose body is a value")
  | ``Parser.Term.anonymousCtor => some ("tabulation", "whose body is a value")
  | ``mapsTo | ``RePPL.bigSum | ``RePPL.bigProduct | ``RePPL.bigSupremum | ``RePPL.bigInfimum
  | ``RePPL.bigSumOver | ``RePPL.bigProductOver | `«term∃_,_» | ``Parser.Term.forall =>
      some ("binder", "whose body is a value")
  | `termIfThenElse => some ("`if`", "whose branches are values")
  | ``Parser.Term.match => some ("`match`", "whose branches are values")
  | _ => none

def bindsExp (stx : Syntax) : Bool :=
  let binders := match stx.getKind with
    | ``Parser.Term.fun => stx[1][0]
    | ``mapsTo => stx[0]
    | ``Parser.Term.let => stx[1][0][0]
    | _ => .missing
  (binders.find? fun part => part.isIdent && part.getId.eraseMacroScopes == `exp).isSome

partial def findHoistable? (stx : Syntax) (fuel : Nat) (held := false) : Option Syntax :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      let isHeld := match hoistable? stx with
        | some (`exp, _, _) => held
        | _ => false
      if (hoistable? stx).isSome && !isHeld then some stx
      else if suspended stx then none
      else
        let held := held || bindsExp stx
        stx.getArgs.findSome? (findHoistable? · fuel held)

abbrev HoistM := StateT (Array (TSyntax `doElem)) MacroM

partial def hoistWithin (stx : Syntax) (fuel : Nat) : HoistM Syntax := do
  match fuel with
  | 0 => Macro.throwErrorAt stx s!"this statement nests more than {depthLimit} forms deep"
  | fuel + 1 =>
      if let some (function, head, operand?) := hoistable? stx then
        let operand? ← operand?.mapM (hoistWithin · fuel)
        let bound := generated (hoistedName function) ((← get).size + 1)
        let bind ← `(doElem| let $bound:ident ← $(hoistedCall head operand?):term)
        modify (·.push bind)
        return bound
      if suspended stx then return stx
      if let some (form, holds) := barrier? stx then
        if let some inner := findHoistable? stx fuel then
          let function := ((hoistable? inner).map (·.1)).getD `exp
          let (written, core, bound) := spelling function
          Macro.throwErrorAt inner s!"`{written}` is a computation (`{core}`) and cannot run \
          inside this {form}, {holds}. Bind it first: `let r ← {bound}`."
        return stx
      match stx with
      | .node info kind arguments => return .node info kind (← arguments.mapM (hoistWithin · fuel))
      | _ => return stx
where
  hoistedName : Name → Name
    | `π => `pi
    | _ => `exponential

def codeHeads : List Name :=
  [`lift, `normalize, `normalizeOk, `promote, `loop, `retry, `retryWithin, `superpose, `mem, `vmap,
    `prim]

partial def hoistAction (action : Syntax) (fuel : Nat) : HoistM Syntax := do
  if action.getKind == ``Parser.Term.paren then
    return action.setArg 1 (← hoistAction action[1] fuel)
  if action.getKind == ``squareRoot then return action.setArg 1 (← hoistWithin action[1] fuel)
  if action.getKind == ``Parser.Term.app &&
      action[0].isIdent &&
      !codeHeads.contains action[0].getId.eraseMacroScopes then
    return action.setArg 1 (mkNullNode (← action[1].getArgs.mapM (hoistWithin · fuel)))
  return action

def hoistStatement (statement : TSyntax `doElem) : MacroM (Option (Array (TSyntax `doElem))) := do
  let tail? (value : Syntax) : Option (Name × Syntax × Option Syntax) :=
    hoistable? (if value.getKind == ``Parser.Term.paren then value[1] else value)
  let becomeTail (head : Syntax) (operand? : Option Syntax) : HoistM (TSyntax `doElem) := do
    let operand? ← operand?.mapM (hoistWithin · depthLimit)
    `(doElem| $(hoistedCall head operand?):term)
  let ((final?, tailed), hoisted) ← (show HoistM (Option (TSyntax `doElem) × Bool)
      from do
        match statement with
        | `(doElem| return $value:term) =>
            if let some (_, head, operand) := tail? value then
              return (some (← becomeTail head operand), true)
            return (some (← `(doElem| return $(⟨← hoistWithin value depthLimit⟩):term)), false)
        | `(doElem| pure $value:term) =>
            if let some (_, head, operand) := tail? value then
              return (some (← becomeTail head operand), true)
            return (some (← `(doElem| pure $(⟨← hoistWithin value depthLimit⟩):term)), false)
        | `(doElem| let $name:ident := $value:term) =>
            let value : Term := ⟨← hoistWithin value depthLimit⟩
            return (some (← `(doElem| let $name:ident := $value)), false)
        | `(doElem| let $name:ident : $ty := $value:term) =>
            let value : Term := ⟨← hoistWithin value depthLimit⟩
            return (some (← `(doElem| let $name:ident : $ty := $value)), false)
        | `(doElem| let $name:ident ← $action:term) =>
            let action : Term := ⟨← hoistAction action depthLimit⟩
            return (some (← `(doElem| let $name:ident ← $action:term)), false)
        | `(doElem| let $name:ident : $ty ← $action:term) =>
            let action : Term := ⟨← hoistAction action depthLimit⟩
            return (some (← `(doElem| let $name:ident : $ty ← $action:term)), false)
        | `(doElem| $action:term) =>
            return (some (← `(doElem| $(⟨← hoistAction action depthLimit⟩):term)), false)
        | _ => return (none, false)).run #[]
  let some final := final? | return none
  if hoisted.isEmpty && !tailed then return none
  return some (hoisted.push final)

macro_rules
  | `(ch_statement_notation% do $body:doSeq) => do
    return doBlock #[← `(doElem| (do $body))]
  | `(ch_statement_notation% mem $table:ident ($key:term : $domain) ← $draw:term) => do
    return doBlock #[← `(doElem| let $table:ident ← mem ($key:term : $domain) ↦ $draw)]
  | `(ch_statement_notation% let $pattern:term ← $action:term) => do
    if (tupleParts? pattern).isNone then Macro.throwUnsupported
    let whole := generated `whole 0
    return doBlock (#[← `(doElem| let $whole:ident ← $action:term)] ++
      (← patternStatements pattern whole))
  | `(ch_statement_notation% let $pattern:term := $value:term) => do
    if (tupleParts? pattern).isNone then Macro.throwUnsupported
    return doBlock (← patternStatements pattern value)
  | `(ch_statement_notation% if $condition:term then $onTrue:doSeq else $onFalse:doSeq) => do
    branchStatement condition (← `(do $onTrue)) (← `(do $onFalse))
  | `(ch_statement_notation% if $condition:term then $onTrue:doSeq) => do
    branchStatement condition (← `(do $onTrue)) ⟨mkNode omittedElse #[]⟩
  | `(ch_statement_notation% $statement:doElem) => do
    let some statements ← hoistStatement statement | Macro.throwUnsupported
    return doBlock statements

/-- An `else if` chain, as the `if` whose `else` is the rest of the chain. -/
macro_rules
  | `(ch_statement_notation% if $condition:term then $onTrue:doSeq
        else if $next:term then $onNext:doSeq $[else if $conditions:term then $branches:doSeq]*
        $[else $onFalse?:doSeq]?) => do
    let rest : TSyntax `doElem ← `(doElem| if $next:term then $onNext:doSeq
      $[else if $conditions:term then $branches:doSeq]* $[else $onFalse?:doSeq]?)
    branchStatement condition (← `(do $onTrue)) (← `(do $rest:doElem))

/-- A `match` of blocks, as the `match` of computations whose arms are those
blocks. The two share their layout, so the arms are all that changes. -/
partial def blockTerm (block : Syntax) : MacroM Syntax := do
  let items := if block.isOfKind ``Parser.Term.doSeqIndent then block[0].getArgs else #[]
  match items with
  | #[item] =>
    if item[0].isOfKind ``Parser.Term.doExpr then return item[0][0]
    if item[0].isOfKind ``Parser.Term.doNested then return ← blockTerm item[0][1]
    `((do $(⟨block⟩):doSeq))
  | _ => `((do $(⟨block⟩):doSeq))

def matchOfBlocks (statement : Syntax) : MacroM Syntax := do
  unless statement.getNumArgs == 7 && statement[1].getNumArgs == 0 do Macro.throwUnsupported
  let alternatives ← statement[6][0].getArgs.mapM fun alternative => do
    return alternative.setArg 3 (← blockTerm alternative[3])
  let arms := statement[6].setArg 0 (mkNullNode alternatives)
  return Syntax.node statement.getHeadInfo ``Parser.Term.match
    #[statement[0], statement[2], statement[3], statement[4], statement[5], arms]

macro_rules
  | `(ch_statement_notation% $statement:doElem) => do
    unless statement.raw.isOfKind ``Parser.Term.doMatch do Macro.throwUnsupported
    return doBlock #[← `(doElem| $(⟨← matchOfBlocks statement.raw⟩):term)]

macro_rules
  | `(ch_value_notation% $computation) => do
    unless computation.raw.getKind == ``squareRoot do Macro.throwUnsupported
    withRef computation `(sqrt $(⟨computation.raw[1]⟩):term)

def chooseArms (stx : Syntax) : Array (Term × Term) :=
  stx[1].getArgs.map fun arm => (⟨arm[1]⟩, ⟨arm[3]⟩)

def chooseLadder (arms : Array (Term × Term)) (below : Nat → MacroM Term) : MacroM Term := do
  let some (_, last) := arms.back? | Macro.throwError "`choose` takes at least one arm"
  let mut ladder := last
  for position in (List.range (arms.size - 1)).reverse do
    ladder ← `(if $(← below position) then $(arms[position]!.2) else $ladder)
  return ladder

def chooseLiteral (draw : Ident) (arms : Array (Term × Term)) : MacroM Syntax := do
  let mut kept := #[]
  for (weight, value) in arms do
    let some count := weight.raw.isNatLit? | Macro.throwUnsupported
    if count != 0 then kept := kept.push (count, value)
  let total := kept.foldl (· + ·.1) 0
  if total == 0 then Macro.throwError "every weight of this `choose` is zero"
  let mut cumulative := #[]
  let mut running := 0
  for (count, _) in kept do
    running := running + count
    cumulative := cumulative.push running
  let ladder ← chooseLadder (kept.map fun (_, value) => ((⟨mkNullNode⟩ : Term), value))
    fun position => do
      let part := cumulative[position]!
      let common := Nat.gcd part total
      `(toReal $draw:ident < $(Syntax.mkNumLit (toString (part / common))) /
        $(Syntax.mkNumLit (toString (total / common))))
  return doBlock #[← `(doElem| let $draw:ident ← uniform), ← `(doElem| return $ladder:term)]

def chooseWeighted (draw : Ident) (arms : Array (Term × Term)) : MacroM Syntax := do
  let bound := fun position => generated `choiceBound position
  let mut statements := #[← `(doElem| let $draw:ident ← uniform)]
  for h : position in [0:arms.size] do
    let weight := arms[position].1
    let part ← `(toReal ($weight : ℝ≥0))
    let value ← if position == 0 then pure part
      else `($(bound (position - 1)) + $part)
    statements := statements.push (← `(doElem| let $(bound position):ident := $value:term))
  let total := bound (arms.size - 1)
  let target := generated `choiceTarget 0
  if arms.any fun (weight, _) => weight.raw.isNatLit?.any (· != 0) then
    statements := statements.push (← `(doElem| let $target:ident := (toReal $draw:ident) * $total))
    let ladder ← chooseLadder arms fun position => `($target < $(bound position))
    return doBlock (statements.push (← `(doElem| return $ladder:term)))
  let positive := generated `choicePositive 0
  statements := statements.push (← `(doElem| let $positive:ident := 0 < $total))
  statements := statements.push (← `(doElem| let $target:ident :=
    (toReal $draw:ident) * (if $positive then $total else $(Syntax.mkNumLit (toString arms.size)))))
  let ladder ← chooseLadder arms fun position =>
    `($target < (if $positive then $(bound position) else $(Syntax.mkNumLit (toString (position + 1)))))
  return doBlock (statements.push (← `(doElem| return $ladder:term)))

macro_rules
  | `(ch_code_notation% $computation) => do
    unless computation.raw.getKind == ``choose do Macro.throwUnsupported
    let arms := chooseArms computation
    let draw := generated `choiceDraw 0
    if arms.all (·.1.raw.isNatLit?.isSome) then chooseLiteral draw arms
    else chooseWeighted draw arms
  | `(ch_value_notation% $computation) => do
    unless computation.raw.getKind == ``choose do Macro.throwUnsupported
    Macro.throwErrorAt computation "`choose` draws, so it is a computation. Bind it, as in \
      `let x ← choose | …`."

def recursiveMemo (table : Ident) (pattern annotation : Term) (rank? : Option Term)
    (draw : Term) : MacroM Term := do
  let key : Ident := if pattern.raw.isIdent then ⟨pattern.raw⟩ else generated `key 0
  let body ← if pattern.raw.isIdent then pure draw else do
    pure (⟨doBlock ((← patternStatements pattern key).push (← `(doElem| $draw:term)))⟩ : Term)
  if let some rank := rank? then
    let rank ← if pattern.raw.isIdent then pure rank else `(let $pattern:term := $key; $rank)
    `(mem rec $table ($key : $annotation) by ($rank) ↦ $body)
  else `(mem rec $table ($key : $annotation) ↦ $body)

def memRecTuple (stx : Syntax) (ranked : Bool) : MacroM Syntax := do
  let table : Ident := ⟨stx[2]⟩
  let parts : Array Term := stx[5].getSepArgs.map (⟨·⟩)
  unless parts.size ≥ 2 do
    Macro.throwErrorAt stx[5] "a key named by one binder is written `(key : τ)`"
  let pattern ← `(($(parts[0]!), $(parts.extract 1 parts.size),*))
  let annotation : Term := ⟨stx[8]⟩
  let rank := if ranked then some (⟨stx[11]⟩ : Term) else none
  return (← recursiveMemo table pattern annotation rank ⟨stx[if ranked then 13 else 11]⟩).raw

macro_rules
  | `(ch_statement_notation% mem rec $table:ident ($key:term : $domain) $[by $rank]? ← $draw:term) => do
    let action ← recursiveMemo table key domain rank draw
    return doBlock #[← `(doElem| let $table:ident ← $action:term)]
  | `(ch_code_notation% $computation) => do
    if computation.raw.isOfKind ``memRecRankTuple then return ← memRecTuple computation true
    if computation.raw.isOfKind ``memRecStructuralTuple then return ← memRecTuple computation false
    Macro.throwUnsupported

macro_rules
  | `(ch_code_notation% return $value:term) => return doBlock #[← `(doElem| return $value:term)]

macro_rules
  | `(ch_code_notation% $computation) => do
    unless computation.raw.getKind == ``squareRoot do Macro.throwUnsupported
    let operand := computation.raw[1]
    if (findHoistable? operand depthLimit).isSome then
      return doBlock #[← `(doElem| return $computation:term)]
    `(sqrt $(⟨operand⟩):term)

end RePPL.Ch.Surface.Expand

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
