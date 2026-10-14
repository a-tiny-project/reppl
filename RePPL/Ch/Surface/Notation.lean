import RePPL.Ch.Surface

/-! The mathematical notation for Church programs.

Each form is a macro on one of the surface's three position kinds, a value, a
computation, or a `do` statement. A form therefore expands only inside `ch%`
and `ch def`, and only where the elaborator reads that position. Every
expansion is a core surface form, so a form builds exactly the tree its core
spelling builds, and `Tests/Notation.lean` checks each one by `rfl`.

`√e`, `exp e`, `log e`, and the constant `π` are computations. Inside a
statement they are hoisted, as Lean hoists `(← e)`: each binds just before the
statement that contains it, innermost first and left to right, and the
statement reads the bound variable. A statement that returns exactly one of
them becomes that computation. A hoist never leaves a value binder or a branch.
The hoist reads `π` by name, so no binder may be named `π`.

`√e` of an `ℝ>0` operand is the positive root, `exp e` where `ℝ>0` is
expected is the positive exponential, `log e` of an `ℝ>0` operand is its real
logarithm, and `π` where `ℝ>0` is expected is the positive constant. Each is a
value, and a statement that returns one returns the value. A hoisted `√` or
`log` keeps its operand's reading. A hoisted `exp` or `π` has no expected type,
so it is the computation at `ℝ`.

A binder a form introduces has a numeric name component, as in `pair.1`. The
surface erases macro scopes from binder names, and no source identifier has a
numeric component, so a generated binder never captures a program's variable.

Nothing on the `RePPL.lean` path imports this module.
-/

set_option autoImplicit false

namespace RePPL.Ch.Notation

open Lean

/-- `x²` is `x * x`. -/
syntax:max (name := squared) term:max noWs "²" : term
/-- `√x` is the square root, a computation. -/
syntax:max (name := squareRoot) "√" term:max : term
/-- `|x|` is the absolute value. -/
syntax:max (name := absoluteValue) atomic("|" noWs) term noWs "|" : term
/-- `k ↦ body` is the body of a binding form, as in `mem (k : τ) ↦ m` and `⟨i ↦ v⟩`. -/
syntax:25 (name := mapsTo) term:26 " ↦ " term:25 : term
/-- `∑ x : τ, m` superposes a computation over a countable type, and
`∑ i : Fin s, e` sums the entries of a tensor of shape `s`. -/
syntax:lead (name := bigSum) "∑ " ident (" : " term)? ", " term : term
/-- `∏ i : Fin s, e` multiplies the entries of a tensor, and is 1 over an empty
shape. -/
syntax:lead (name := bigProduct) "∏ " ident (" : " term)? ", " term : term
/-- `⨆ i : Fin s, e` is the greatest entry of a tensor, and is 0 over an empty
shape, as `Reduction.max` is. `max` stays the binary `max a b`, since a word
Lean does not reserve cannot head a binder form. -/
syntax:lead (name := bigSupremum) "⨆ " ident (" : " term)? ", " term : term
/-- `⨅ i : Fin s, e` is the least entry of a tensor, and is 0 over an empty
shape, as `Reduction.min` is. -/
syntax:lead (name := bigInfimum) "⨅ " ident (" : " term)? ", " term : term

/-- The deepest syntax a hoist descends into, as for the surface itself. -/
def depthLimit : Nat := TypeNotation.depthLimit

/-- A binder only the notation can write. -/
def generated (base : Name) (index : Nat) : Ident := mkIdent (.num base index)

/-- A `do` block of `statements`, the shape a statement rule returns. -/
def doBlock (statements : Array (TSyntax `doElem)) : Syntax :=
  let items := statements.map fun statement =>
    Syntax.node .none ``Parser.Term.doSeqItem #[statement, mkNullNode]
  Syntax.node .none ``Parser.Term.do
    #[mkAtom "do", Syntax.node .none ``Parser.Term.doSeqIndent #[mkNullNode items]]

/-! ## Operators -/

/-- `if c then m₁ else m₂` over computations cases on a unit sum. -/
def branchOn (condition onTrue onFalse : Term) : MacroM Term :=
  `(match (if $condition then inl () else inr () : Unit ⊕ Unit) with
    | inl $(generated `yes 0) => $onTrue
    | inr $(generated `no 0) => $onFalse)

/-- `match o with | none => a | some x => b` over `Unit ⊕ τ`. -/
def optionCases (option onNone : Term) (payload : Ident) (onSome : Term) : MacroM Term :=
  `(match $option:term with
    | inl $(generated `none 0) => $onNone
    | inr $payload:ident => $onSome)

/-- The computation `√e`, `exp e`, `log e`, or `π`, by the surface name it
binds under, with its operand. The constant `π` has none. -/
def hoistable? (stx : Syntax) : Option (Name × Option Syntax) :=
  if stx.getKind == ``squareRoot then some (`sqrt, some stx[1])
  else if stx.isIdent && stx.getId.eraseMacroScopes == `π then some (`π, none)
  else if stx.getKind == ``Parser.Term.app && stx[0].isIdent && stx[1].getNumArgs == 1 then
    let name := stx[0].getId.eraseMacroScopes
    if name == `sqrt || name == `exp || name == `log then some (name, some stx[1][0]) else none
  else none

/-- How a hoistable computation is written, the core form it builds, and how a
message shows binding it. -/
def spelling (stx : Syntax) (function : Name) : String × String × String :=
  if function == `π then ("π", "Code.realFn .pi", "π") else
  let written := if stx.getKind == ``squareRoot then "√" else function.toString
  (written, s!"Code.realFn .{function}", s!"{written}…")

/-- The computation a hoist binds: the call on its hoisted operand, or `π`. -/
def hoistedCall (function : Name) (operand? : Option Syntax) : MacroM Term :=
  match operand? with
  | some operand => `($(mkIdent function):ident $(⟨operand⟩):term)
  | none => pure (mkIdent function)

macro_rules
  | `(ch_value_notation% $x:term²) => `($x * $x)
  | `(ch_value_notation% $x ^ $power) => do
    unless power.raw.isNatLit? == some 2 do
      Macro.throwErrorAt power "λCh has no power. `x^2` is `x * x`."
    `($x * $x)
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

/-! ## Checked index patterns -/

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

/-! ## Data -/

macro_rules
  | `(ch_value_notation% none) => `(inl ())
  | `(ch_value_notation% some $payload) => `(inr $payload)
  | `(ch_value_notation% match $option:term with
      | none => $onNone | some $payload:ident => $onSome) =>
    optionCases option onNone payload onSome
  | `(ch_value_notation% match $option:term with
      | some $payload:ident => $onSome | none => $onNone) =>
    optionCases option onNone payload onSome
  | `(ch_value_notation% ⟨$index:ident ↦ $body⟩) => `(tabulate fun $index => $body)
  | `(ch_value_notation% ⟨($index:ident : $shape) ↦ $body⟩) =>
    `(tabulate fun ($index : $shape) => $body)

macro_rules
  | `(ch_code_notation% match $option:term with
      | none => $onNone | some $payload:ident => $onSome) =>
    optionCases option onNone payload onSome
  | `(ch_code_notation% match $option:term with
      | some $payload:ident => $onSome | none => $onNone) =>
    optionCases option onNone payload onSome

/-! ## Binders -/

macro_rules
  | `(ch_code_notation% ∑ $index:ident : $domain, $body) =>
    `(superpose fun ($index : $domain) => $body)
  | `(ch_code_notation% ∑ $_index:ident, $_body) =>
    Macro.throwError "`∑` over measures reads its index type from an annotation, as in \
      `∑ x : 𝔹, m`"
  | `(ch_code_notation% mem ($key:ident : $domain) ↦ $body) =>
    `(mem fun ($key : $domain) => $body)
  | `(ch_code_notation% if $condition then $onTrue else $onFalse) =>
    branchOn condition onTrue onFalse

/-- The reduction of a tensor binder, built over the tabulation its index
annotation shapes. Nothing else fixes the shape, since a reduction reads its
tensor without an expected type. -/
def reduction (glyph : String) (operation : Ident) (index : Ident) (domain? : Option Term)
    (body : Term) : MacroM Term := do
  let some domain := domain?
    | Macro.throwError s!"`{glyph} {index.getId}, e` reads its shape from the index, so \
        annotate it, as in `{glyph} {index.getId} : Fin [3], e`"
  `($operation (tabulate fun ($index : $domain) => $body))

macro_rules
  | `(ch_value_notation% ∑ $index:ident $[: $domain?]?, $body) =>
    reduction "∑" (mkIdent `sum) index domain? body
  | `(ch_value_notation% ∏ $index:ident $[: $domain?]?, $body) =>
    reduction "∏" (mkIdent `product) index domain? body
  | `(ch_value_notation% ⨆ $index:ident $[: $domain?]?, $body) =>
    reduction "⨆" (mkIdent `maximum) index domain? body
  | `(ch_value_notation% ⨅ $index:ident $[: $domain?]?, $body) =>
    reduction "⨅" (mkIdent `minimum) index domain? body

/-! ## Hoisting -/

/-- A form whose inside is read later, as a computation of its own. A hoist
leaves it whole, since its statements hoist within it. -/
def suspended (stx : Syntax) : Bool :=
  stx.getKind == ``Parser.Term.do ||
    (stx.getKind == ``Parser.Term.app && stx[0].isIdent &&
      stx[0].getId.eraseMacroScopes == `thunk)

/-- A form that binds a value variable or chooses a branch, by how a message
names it and what it holds. A computation inside one cannot move out, since it
would run outside the binder or on both branches. -/
def barrier? (stx : Syntax) : Option (String × String) :=
  match stx.getKind with
  | ``Parser.Term.fun => some ("`fun`", "whose body is a value")
  | ``Parser.Term.let => some ("`let`", "whose body is a value")
  | ``Parser.Term.anonymousCtor => some ("tabulation", "whose body is a value")
  | ``mapsTo | ``bigSum | ``bigProduct | ``bigSupremum | ``bigInfimum =>
    some ("binder", "whose body is a value")
  | `termIfThenElse => some ("`if`", "whose branches are values")
  | ``Parser.Term.match => some ("`match`", "whose branches are values")
  | _ => none

/-- The first hoistable computation inside `stx`, outside any opaque form. -/
partial def findHoistable? (stx : Syntax) (fuel : Nat) : Option Syntax :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if (hoistable? stx).isSome then some stx
    else if suspended stx then none
    else stx.getArgs.findSome? (findHoistable? · fuel)

/-- The binds a statement's hoist has collected, in order. -/
abbrev HoistM := StateT (Array (TSyntax `doElem)) MacroM

/-- Bind the hoistable computations inside the value `stx`, innermost first,
and return the value that reads their variables. -/
partial def hoistWithin (stx : Syntax) (fuel : Nat) : HoistM Syntax := do
  match fuel with
  | 0 => Macro.throwErrorAt stx s!"this statement nests more than {depthLimit} forms deep"
  | fuel + 1 =>
    if let some (function, operand?) := hoistable? stx then
      let operand? ← operand?.mapM (hoistWithin · fuel)
      let bound := generated (hoistedName function) ((← get).size + 1)
      let bind ← `(doElem| let $bound:ident ← $(← hoistedCall function operand?):term)
      modify (·.push bind)
      return bound
    if suspended stx then return stx
    if let some (form, holds) := barrier? stx then
      if let some inner := findHoistable? stx fuel then
        let function := ((hoistable? inner).map (·.1)).getD `sqrt
        let (written, core, bound) := spelling inner function
        Macro.throwErrorAt inner s!"`{written}` is a computation (`{core}`) and cannot run \
          inside this {form}, {holds}. Bind it first: `let r ← {bound}`."
      return stx
    match stx with
    | .node info kind arguments => return .node info kind (← arguments.mapM (hoistWithin · fuel))
    | _ => return stx
where
  hoistedName : Name → Name
    | `sqrt => `root
    | `exp => `exponential
    | `π => `pi
    | _ => `logarithm

/-- The computation forms whose operands are values a hoist may read. Any other
application is a call of a declared program, whose arguments are values too. -/
def codeHeads : List Name :=
  [`lift, `normalize, `loop, `retry, `superpose, `mem, `recur, `vmap, `prim]

/-- Hoist within the value operands of the computation `action`. -/
partial def hoistAction (action : Syntax) (fuel : Nat) : HoistM Syntax := do
  if action.getKind == ``Parser.Term.paren then
    return action.setArg 1 (← hoistAction action[1] fuel)
  if action.getKind == ``squareRoot then
    return action.setArg 1 (← hoistWithin action[1] fuel)
  if action.getKind == ``Parser.Term.app && action[0].isIdent &&
      !codeHeads.contains action[0].getId.eraseMacroScopes then
    return action.setArg 1 (mkNullNode (← action[1].getArgs.mapM (hoistWithin · fuel)))
  return action

/-- The statements that replace `statement` once its computations are hoisted,
or `none` when it holds none. -/
def hoistStatement (statement : TSyntax `doElem) : MacroM (Option (Array (TSyntax `doElem))) := do
  -- A statement that returns one hoistable computation becomes that computation.
  let tail? (value : Syntax) : Option (Name × Option Syntax) :=
    hoistable? (if value.getKind == ``Parser.Term.paren then value[1] else value)
  let becomeTail (function : Name) (operand? : Option Syntax) : HoistM (TSyntax `doElem) := do
    let operand? ← operand?.mapM (hoistWithin · depthLimit)
    `(doElem| $(← hoistedCall function operand?):term)
  let ((final?, tailed), hoisted) ← (show HoistM (Option (TSyntax `doElem) × Bool) from do
    match statement with
    | `(doElem| return $value:term) =>
      if let some (function, operand) := tail? value then
        return (some (← becomeTail function operand), true)
      return (some (← `(doElem| return $(⟨← hoistWithin value depthLimit⟩):term)), false)
    | `(doElem| pure $value:term) =>
      if let some (function, operand) := tail? value then
        return (some (← becomeTail function operand), true)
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

/-! ## Statements -/

macro_rules
  | `(ch_statement_notation% let ($left:ident, $right:ident) ← $action:term) => do
    let pair := generated `pair 0
    return doBlock #[← `(doElem| let $pair:ident ← $action:term),
      ← `(doElem| let $left:ident := ($pair).1), ← `(doElem| let $right:ident := ($pair).2)]
  | `(ch_statement_notation% let ($left:ident, $right:ident) := $value:term) => do
    let pair := generated `pair 0
    return doBlock #[← `(doElem| let $pair:ident := $value:term),
      ← `(doElem| let $left:ident := ($pair).1), ← `(doElem| let $right:ident := ($pair).2)]
  | `(ch_statement_notation% if $condition:term then $onTrue:doSeq else $onFalse:doSeq) => do
    let branched ← branchOn condition (← `(do $onTrue)) (← `(do $onFalse))
    return doBlock #[← `(doElem| $branched:term)]
  | `(ch_statement_notation% if $_condition:term then $_onTrue:doSeq) =>
    Macro.throwError "a computation-level `if` needs an `else`. Write `else pure ()`, or \
      `else lift (pure ())` under `Measure`."
  | `(ch_statement_notation% match $scrutinee:term with
      | $left:term => $onLeft:doSeq
      | $right:term => $onRight:doSeq) => do
    let cases ← `(match $scrutinee:term with
      | $left:term => (do $onLeft)
      | $right:term => (do $onRight))
    return doBlock #[← `(doElem| $cases:term)]
  | `(ch_statement_notation% $statement:doElem) => do
    let some statements ← hoistStatement statement | Macro.throwUnsupported
    return doBlock statements

/-- A hoistable computation that reaches a value position. -/
def valueComputation (stx : Syntax) (function : Name) : MacroM Syntax := do
  let (written, core, bound) := spelling stx function
  Macro.throwErrorAt stx s!"`{written}` is a computation (`{core}`), and this is a value. \
    Bind it first: `let r ← {bound}`."

macro_rules
  | `(ch_value_notation% $computation) => do
    let some (function, operand?) := hoistable? computation | Macro.throwUnsupported
    -- A root, `exp`, `log` and `π` have a value reading at `ℝ>0`, which only
    -- the surface can check. It reads them, and its refusal names both readings.
    if function == `exp || function == `log || function == `π then Macro.throwUnsupported
    if let (`sqrt, some operand) := (function, operand?) then
      if computation.raw.getKind == ``squareRoot then
        return ← withRef computation `(sqrt $(⟨operand⟩):term)
      Macro.throwUnsupported
    valueComputation computation function

macro_rules
  | `(ch_code_notation% $computation) => do
    let some (function, some operand) := hoistable? computation | Macro.throwUnsupported
    if (findHoistable? operand depthLimit).isSome then
      return doBlock #[← `(doElem| return $computation:term)]
    if computation.raw.getKind == ``squareRoot then
      return ← `($(mkIdent function):ident $(⟨operand⟩):term)
    Macro.throwUnsupported

end RePPL.Ch.Notation
