module
public import Lean.Meta.Reduce

public import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Reflect
public import RePPL.Ch.Registry.Arguments
public import RePPL.Ch.Surface.Print.Options
public import RePPL.Ch.Surface.Marks
public import RePPL.Ch.Surface.Call
public meta import Lean.PrettyPrinter.Delaborator.Builtins
public meta import RePPL.Ch.Surface
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Ch.Surface.Print.Options
public meta import RePPL.Ch.Surface.Marks
public meta import RePPL.Ch.Surface.Call
public meta import RePPL.Ch.Surface.Strengthen.ListFold
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.AutoDecl
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.AutoDecl
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
import all Lean.PrettyPrinter.Delaborator.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Print `Phrase` trees back in the surface notation.

Binder names come from the metadata `ch%` leaves on binding bodies,
and are invented where a tree was written by hand. A delaborator sits at the
metadata node itself, so a goal that has taken a `bind` apart still shows the
name the program gave the bound variable.

Every recursion here is over `Expr`. Nothing recurses over `Phrase`, so this
module adds no motive and no termination obligation.

A call to a parameterized computation or value prints the Lean callee with
its indices and host data, followed by the Church arguments read from its
substitution. `pp.church.inline` prints the program the call stands for instead.
Reduction consumes the binder marks inside that program, so the inlined view
invents binder names.

A node this printer does not spell falls back to the plain Lean term, which the
elaborator reads back as a splice of that same term. The round trip therefore
holds for a tree that is only partly in the notation.

Types print in the glyphs `typeTerm?` spells. A judgment type such as
`Val [.nat, .real .unitInterval] .bool` prints as `[𝕀, ℕ] ⊢ 𝔹`, outermost first, and
any other reified type prints as `ty% τ`. These read back wherever the surface
does.

Importing this module registers its delaborators for the whole file. The
derivation trace imports it, so `import RePPL` prints Church programs and
judgments this way.

A computed program carries no view names such as `Code.bind`: `#eval` reflects
it through [`Reflect`](Reflect.lean) as `Phrase` constructors. So each view key
has its constructor's key beside it, and `#eval` prints in the notation too.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Print

open Lean PrettyPrinter Delaborator SubExpr
open Lean.Parser.Term (matchAltExpr matchAlt)

export Marks (phraseApp? foldParts? readFoldMark mutableBinder)

def operationApp? (e : Expr) : MetaM (Option (String × Array Expr)) := do
  for (constructor, operands) in
      [(``Syntax.Core.Phrase.binary, [`leftOperand, `rightOperand]), (``Syntax.Core.Phrase.unary, [`operand]),
        (``Syntax.Core.Phrase.nullary, [])] do
    let some arguments ← Registry.Arguments.argumentsNamed? constructor e | continue
    let read (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
    let some op := read `op | return none
    let some context := read `context | return none
    let .const (.str _ name) _ := op.consumeMData.getAppFn | return none
    let extra := if name == "widen" then (arguments.find? (·.1 == `result)).toList.map (·.2)
      else if name == "classify" || name == "positions" then op.consumeMData.getAppArgs.toList else []
    return some (name, (context :: extra ++ operands.filterMap read).toArray)
  return none

/-- `phraseApp?`, with a scalar operation read as its view. -/
def phraseView? (e : Expr) : MetaM (Option (String × Array Expr)) := do
  let scalar :=
    ["rat", "widen", "clamp", "classify", "sqrt", "exp", "log", "log1p", "natToReal", "natFloor",
      "neg", "lgamma", "sin", "cos", "atan", "normalCdf", "logNormalCdf", "tanh", "logistic", "pi", "add", "mul", "sub",
      "div", "lt", "natEq", "natAdd", "natSub", "natMul", "natDiv", "natMod", "natLt"]
  let e ← if (phraseApp? e).any (fun (name, _) => scalar.contains name) then Meta.whnfR e
  else pure e
  if let some view ← operationApp? e then return some view
  return phraseApp? e

/-- The de Bruijn index a `Var` chain names. -/
partial def varIndex? (e : Expr) : Option Nat :=
  match e.consumeMData.getAppFnArgs with
  | (``Syntax.Core.Var.head, _) => some 0
  | (``Syntax.Core.Var.tail, #[_, _, _, inner]) => (· + 1) <$> varIndex? inner
  | _ => none

/-- Delaborate a subterm as the plain Lean term it is. -/
def delabPlain (e : Expr) : DelabM Term := do
  if e == (← getExpr) && (← getPPOption getPPNotation) then failure
  withTheReader SubExpr (fun position => { position with expr := e }) delab

def delabFallback (e : Expr) : DelabM Term :=
  withOptions
    (fun options =>
      ((options.setBool `pp.notation false).setBool `pp.proofs true).setBool `pp.explicit true)
    (delabPlain e)

/-- A type in the glyphs. Where `typeTerm?` cannot spell it, the printer
declines and Lean prints the term. -/
def spellType (ty : Expr) : DelabM Term := do
  let some term ← Core.typeTerm? ty | failure
  return term

/-- The callee and the argument values of a marked call, in the order the
callee declares its parameters. A binder's own mark may sit above the call's,
so the search reads through metadata that carries another key. -/
partial def callMark? (e : Expr) (fuel : Nat := Core.depthLimit) : Option (Name × Array Expr) :=
  match fuel, e with
  | 0, _ => none
  | fuel + 1, .mdata data inner =>
      match data.find Core.callKey with
      | some (DataValue.ofName callee) =>
          do
            let call ← Call.read? inner.consumeMData
            return (callee, ← call.declared?)
      | _ => callMark? inner fuel
  | _, _ => none

/-- Read the Lean callee separately from the Church arguments. Even
after a rewrite has removed a call mark, a declared family still names
a program. An arbitrary constructor under substitution does not. -/
def callShown? (e : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let some call := Call.read? e.consumeMData | return none
  let callee := call.callee.consumeMData
  if let some name := callee.getAppFn.constName? then
    if callee.isConst || Registry.Provenance.chDeclaredAttribute.hasTag (← getEnv) name then
      return call.declared?.map (callee, ·)
  return (callMark? e).map fun (name, arguments) =>
    (if callee.isAppOf name then callee else Core.const name, arguments)

/-- Reduce a variable to its chain of `head` and `tail`, which a renaming
leaves as an application. -/
partial def inlineVar (e : Expr) (fuel : Nat) : MetaM Expr := do
  match fuel with
  | 0 => return e
  | fuel + 1 =>
      let reduced ← Meta.whnf e
      match reduced.getAppFnArgs with
      | (``Syntax.Core.Var.tail, #[context, bound, other, inner]) =>
          return mkAppN reduced.getAppFn #[context, bound, other, ← inlineVar inner fuel]
      | _ => return reduced

/-- Reduce a substituted phrase to the tree of constructors it denotes. Binder
names ride on metadata, which reduction consumes, so the result prints with
invented names. -/
partial def inlineCall (e : Expr) (fuel : Nat) : MetaM Expr := do
  match fuel with
  | 0 => return e
  | fuel + 1 =>
      let reduced ← Meta.whnf e
      if (phraseApp? reduced).isNone then return reduced
      let function := reduced.getAppFn
      let mut arguments := reduced.getAppArgs
      for index in [0:arguments.size] do
        let argument := arguments[index]!
        let ty ← Meta.whnfR (← Meta.inferType argument)
        if (← Core.viewType ty).isSome then
          arguments := arguments.set! index (← inlineCall argument fuel)
        else if ty.isAppOf ``Syntax.Core.Var then
          arguments := arguments.set! index (← inlineVar argument fuel)
      return mkAppN function arguments

def literals : List String := ["bool", "nat", "atom"]

def gradedHead? (e : Expr) : MetaM (Option Expr) := do
  let app := e.consumeMData
  match app.getAppFn.constName? with
  | some ``Derived.Fold.seq | some ``Derived.Fold.unit | some ``Syntax.Core.Code.seq => pure ()
  | some ``Syntax.Core.Code.atGrade =>
      let #[_, _, grade, inner] := app.getAppArgs | return none
      if (← Meta.whnf grade).isConstOf ``Syntax.Type.Grade.prob then return some inner
  | _ => return none
  let reduced ← Meta.whnf e
  match (phraseApp? reduced).map Prod.fst with
  | some "bind" | some "lift" | some "ret" => return some reduced
  | _ => return none

/-- The name a recursive table's handle is bound under while its body prints:
the table's name with `?`, which is how a masked read is written. -/
def maskedName (table : Name) : Name := Name.mkSimple (table.toString ++ "?")

/-- The table a masked handle name belongs to, which is how a certified direct
read is written. -/
def directName (handle : Name) : Name :=
  let spelled := handle.toString
  if spelled.endsWith "?" then Name.mkSimple (String.ofList spelled.toList.dropLast) else handle

/-- Whether a context already speaks for a name: a binder has it, or a recursive
table does, whose handle is bound under the masked spelling. -/
def taken (names : List Name) (name : Name) : Bool :=
  names.contains name || names.contains (maskedName name)

/-- Name the binder a node introduces, preferring the metadata the elaborator
left and otherwise inventing one that no enclosing binder uses. A binder that
hoisting generates, such as `logarithm.1`, prints as its root `logarithm`, since
the check against `names` already keeps it from capturing a program variable. -/
def binderName (names : List Name) (body : Expr) (anonymous : Bool) : Name := Id.run do
  let hint := ((Marks.displayName? body).getD .anonymous).getRoot
  if !hint.isAnonymous && hint != `_ && !taken names hint then return hint
  if hint == `_ || (hint.isAnonymous && anonymous) then return `_
  -- At most `names.length` candidates can already occur in the context.
  for index in [:names.length + 1] do
    let candidate := Name.mkSimple s!"x{index}"
    if !taken names candidate then return candidate
  return Name.mkSimple s!"x{names.length}"

def useMathematicalNotation : CoreM Bool := return Options.pp.church.notation.get (← getOptions)

def notationNode (kind : String) (arguments : Array Syntax) : Term :=
  ⟨Syntax.node .none (Name.mkStr `RePPL.Ch.Surface.Expand kind) arguments⟩

/-- `k ↦ body`. -/
def mapsTo (binder body : Term) : Term := notationNode "mapsTo" #[binder, mkAtom "↦", body]

/-- A big-operator binder `glyph x : domain, body`. -/
def bigOperator (kind : SyntaxNodeKind) (glyph : String) (index : Name) (domain body : Term) :
    Term :=
  ⟨Syntax.node .none kind
    #[mkAtom glyph, mkIdent index, mkNullNode #[mkAtom ":", domain], mkAtom ",", body]⟩

/-- The de Bruijn index of a value that is a variable. -/
def boundIndex? (e : Expr) : Option Nat :=
  match phraseApp? e with
  | some ("var", #[_, _, var]) => varIndex? var
  | _ => none

/-- The natural a printed numeral spells, through parentheses and an ascription. -/
partial def numeral? (term : Term) : Option Nat :=
  match term with
  | `(($inner)) => numeral? inner
  | `(($inner : $_)) => numeral? inner
  | _ => term.raw.isNatLit?

/-- Whether a value is the Boolean literal `value`. -/
def isBool (value : Bool) (e : Expr) : Bool := Id.run do
  let literal ← match phraseApp? e with
    | some ("bool", #[_, literal]) => pure literal
    | some ("literal", #[_, _, form, literal]) =>
        if form.isAppOf ``Syntax.Core.LiteralForm.bool then pure literal else return false
    | _ => return false
  return literal.consumeMData.isConstOf (if value then ``Bool.true else ``Bool.false)

def isUnitLiteral (e : Expr) : Bool := (phraseApp? e).any (·.1 == "unit")

def isNaturalLiteral (e : Expr) : Bool :=
  match phraseApp? e with
  | some ("nat", _) => true
  | some ("literal", #[_, _, form, _]) => form.isAppOf ``Syntax.Core.LiteralForm.nat
  | _ => false

def ascribeNatural (left right : Expr) (printed : Term) : DelabM Term :=
  if isNaturalLiteral left && isNaturalLiteral right then `(($printed : $(mkIdent `ℕ))) else pure printed

/-- Whether a value is the real literal `0`. -/
def isZero (e : Expr) : Bool := Id.run do
  let literal ← match phraseApp? e with
    | some ("rat", #[_, _, literal]) => pure literal
    | some ("literal", #[_, _, form, literal]) =>
        if form.isAppOf ``Syntax.Core.LiteralForm.real then pure literal else return false
    | _ => return false
  let literal := literal.consumeMData
  unless literal.isAppOfArity ``Subtype.mk 4 do return false
  let value := literal.appFn!.appArg!.consumeMData
  return value.isAppOfArity ``OfNat.ofNat 3 && value.appFn!.appArg!.rawNatLit? == some 0

/-- The conses above a context's tail, and that tail, read without unfolding. -/
partial def ctxSpine (context : Expr) (fuel : Nat := Core.depthLimit) : List Expr × Expr :=
  match fuel, context.consumeMData.getAppFnArgs with
  | fuel + 1, (``List.cons, #[_, ty, rest]) =>
      let (entries, tail) := ctxSpine rest fuel
      (ty :: entries, tail)
  | _, _ => ([], context.consumeMData)

/-- Whether the variable `index` places out from the head of the context of the
phrase `e` may occur in `e`. A part this cannot read counts as an occurrence,
so `false` is exact. -/
partial def mayMention (index : Nat) (e : Expr) (fuel : Nat := Core.depthLimit) : MetaM Bool := do
  match fuel with
  | 0 => return true
  | fuel + 1 =>
      let e ← instantiateMVars e
      let some (context, _) ← Core.viewType (← Meta.inferType e) | return true
      if let some (_, arguments) := callMark? e then
        return ← arguments.anyM (mayMention index · fuel)
      if let (``Syntax.Core.checkedRead, #[_, _, _, _, _, _, _, key, _, _, handle, fallback]) :=
          e.consumeMData.getAppFnArgs then
        return ← #[key, handle, fallback].anyM (mayMention index · fuel)
      if let some ("var", #[_, _, var]) := phraseApp? e then
        return (varIndex? var).all (· == index)
      let context ← Meta.whnfR context
      let (outer, tail) := ctxSpine context
      for argument in e.consumeMData.getAppArgs do
        match ← Core.viewType (← Meta.inferType argument) with
        | some (inner, _) =>
          let (innerOuter, innerTail) := ctxSpine (← Meta.whnfR inner)
          unless innerTail == tail do return true
          -- A weakened phrase cannot see the variable at all.
          if innerOuter.length + index < outer.length then continue
          if ← mayMention (innerOuter.length + index - outer.length) argument fuel then
            return true
        | none =>
          if (argument.find? fun part => (phraseApp? part).any (·.1 == "var")).isSome then
            return true
      return false

/-! ## Loops -/

/-- `name` where no binder in `names` takes it, and a fresh `xᵢ` otherwise. -/
def freshName (names : List Name) (name : Name) : Name := Id.run do
  if !taken names name then return name
  for index in [:names.length + 1] do
    let candidate := Name.mkSimple s!"x{index}"
    if !taken names candidate then return candidate
  return Name.mkSimple s!"x{names.length}"

/-- The value a loop body's closing return returns: `ret v` or `lift (ret v)`. -/
def closingValue? (e : Expr) : Option Expr :=
  match phraseApp? e with
  | some ("ret", #[_, _, value]) => some value
  | some ("lift", #[_, _, inner]) =>
      match phraseApp? inner with
      | some ("ret", #[_, _, value]) => some value
      | _ => none
  | _ => none

/-- The components of a state of `count` variables: a right-nested pair. -/
def stateParts? (value : Expr) : Nat → Option (List Expr)
  | 0 => some []
  | 1 => some [value]
  | count + 1 =>
      do
        let some ("pair", #[_, _, _, left, right]) := phraseApp? value | none
        return left :: (← stateParts? right count)

/-- Whether `value` reads component `position` of a state of `count` variables
held by the variable at `index`. -/
def isStateComponent (value : Expr) (index position count : Nat) : Bool := Id.run do
  let mut e := value
  if position + 1 < count then
    let some ("fst", #[_, _, _, inner]) := phraseApp? e | return false
    e := inner
  for _ in [:position] do
    let some ("snd", #[_, _, _, inner]) := phraseApp? e | return false
    e := inner
  let some ("var", #[_, _, var]) := phraseApp? e | return false
  return varIndex? var == some index

/-- The bindings a state of several variables opens with, one per variable,
each its component of the state variable at `index`, skipped: the names they
bind, and what follows them. -/
def skipUnpack? (state : List Name) (names : List Name) (index : Nat) (e : Expr) :
    Option (List Name × Expr) := do
  if state.length < 2 then return (names, e)
  let mut names := names
  let mut e := e
  for (name, position) in state.zipIdx do
    let some ("bind", #[_, _, _, _, _, source, body]) := phraseApp? e | none
    let some ("ret", #[_, _, value]) := phraseApp? source | none
    guard (isStateComponent value (index + position) position state.length)
    names := name :: names
    e := body
  return (names, e)

/-- The name the variable `part` prints with, when that name reaches it. -/
def currentName? (names : List Name) (part : Expr) : Option Name := do
  let some ("var", #[_, _, var]) := phraseApp? part | none
  let index ← varIndex? var
  let name ← names[index]?
  guard (names.idxOf? name == some index)
  return name

/-- The Lean type a literal of `form` is written in where the escape reads it:
`Rat` for an entry of `ℝ`, which the escape lifts to `RatIn .all`, `RatIn d`
for an entry of another domain, and curried `Fin` functions for a tensor.
`none` for a shape that is not a list of numerals. -/
partial def leanCarrier? (form : Expr) : MetaM (Option Expr) := do
  match form.consumeMData.getAppFnArgs with
  | (``Syntax.Core.LiteralForm.real, #[_, domain]) =>
      if domain.consumeMData.isConstOf ``Syntax.Type.Domain.all then return some (mkConst ``Rat)
      return some (mkApp (mkConst ``Syntax.Type.Domain.RatIn) domain)
  | (``Syntax.Core.LiteralForm.tensor, #[_, shape, _, element]) =>
      let some (_, extents) := (← instantiateMVars shape).listLit? | return none
      let some entry ← leanCarrier? element | return none
      return some (extents.foldr (fun extent body =>
        .forallE `i (mkApp (mkConst ``Fin) extent) body .default) entry)
  | (``Syntax.Core.LiteralForm.product, #[_, _, left, right]) =>
      let some left ← leanCarrier? left | return none
      let some right ← leanCarrier? right | return none
      return some (mkApp2 (mkConst ``Prod [.zero, .zero]) left right)
  | (``Syntax.Core.LiteralForm.index, #[_, shape]) =>
      return some (← Meta.reduceAll (mkApp (mkConst ``Syntax.Type.Shape.Index) shape))
  | (``Syntax.Core.LiteralForm.bool, _) => return some (mkConst ``Bool)
  | (``Syntax.Core.LiteralForm.nat, _) => return some (mkConst ``Nat)
  | (``Syntax.Core.LiteralForm.atom, _) => return some (mkConst ``String)
  | _ => return none

partial def literalEntry? (context ty form value : Expr) : Option Expr := do
  let (head, args) := form.consumeMData.getAppFnArgs
  if head == ``Syntax.Core.LiteralForm.product then
    let #[left, right, leftForm, rightForm] := args | none
    let (``Prod.mk, #[_, _, first, second]) := value.consumeMData.getAppFnArgs | none
    return mkApp5 (mkConst ``Syntax.Core.Val.pair) context left right
      (← literalEntry? context left leftForm first) (← literalEntry? context right rightForm second)
  guard <| [``Syntax.Core.LiteralForm.bool, ``Syntax.Core.LiteralForm.nat, ``Syntax.Core.LiteralForm.real,
    ``Syntax.Core.LiteralForm.index, ``Syntax.Core.LiteralForm.tensor].contains head
  let top := mkAppN (mkConst head) (args.set! 0 (mkConst ``Syntax.Core.LiteralPlace.top))
  return mkApp4 (mkConst ``Syntax.Core.Val.literal) context ty top value

partial def literalRow? (context form value : Expr) : MetaM (Option (Array Expr)) := do
  let (``Syntax.Core.LiteralForm.tensor, #[_, shape, element, elementForm]) := form.consumeMData.getAppFnArgs
    | return none
  let value := if value.isAppOfArity ``id 2 then value.appArg!.consumeMData else value
  let (``Syntax.Type.Shape.row, #[_, entries]) := value.getAppFnArgs | return none
  let (``List.cons, #[_, _, rest]) := (← Meta.whnfR shape).getAppFnArgs | return none
  let some entries := read entries #[] | return none
  let (ty, form) := if (← Meta.whnfR rest).isAppOf ``List.nil then (element, elementForm) else
    (mkApp2 (mkConst ``Syntax.Type.Ty.tensor) rest element,
      mkApp4 (mkConst ``Syntax.Core.LiteralForm.tensor) (mkConst ``Syntax.Core.LiteralPlace.top)
        rest element elementForm)
  return entries.mapM (literalEntry? context ty form)
where
  read (list : Expr) (found : Array Expr) : Option (Array Expr) := do
    let list := list.consumeMData
    match list.getAppFnArgs with
    | (``List.append, #[_, left, right]) => read right (← read left found)
    | (``List.nil, _) => return found
    | (``List.cons, #[_, entry, rest]) => read rest (found.push entry)
    | _ => none

/-- Coordinates built by the surface from in-bounds numerals. The reader
can supply the bound proofs again when it reads the tensor. -/
def coordinates? (index : Expr) : Option (Array Term) := do
  let some ("literal", #[_, _, form, packed]) := phraseApp? index | none
  let (``Syntax.Core.LiteralForm.index, #[_, shape]) := form.consumeMData.getAppFnArgs | none
  let (_, extents) ← shape.consumeMData.listLit?
  guard (!extents.isEmpty)
  let mut rest := packed
  let mut entries := #[]
  for extent in extents do
    let (``Prod.mk, #[_, _, coordinate, tail]) := rest.consumeMData.getAppFnArgs | none
    let (``Fin.mk, #[_, value, _]) := coordinate.consumeMData.getAppFnArgs | none
    let bound ← extent.nat? <|> extent.rawNatLit?
    let n ← value.nat?
    guard (n < bound && value == toExpr n)
    entries := entries.push (⟨(Syntax.mkNumLit (toString n)).raw⟩ : Term)
    rest := tail
  guard (rest.consumeMData.isConstOf ``Unit.unit)
  return entries

/-- A literal's data as the escape reads it: an entry of `ℝ` is its rational. -/
def leanReading (value : Expr) : Expr :=
  value.replace fun sub =>
    match sub.getAppFnArgs with
    | (``Subtype.mk, #[_, predicate, entry, _]) =>
        if (predicate.find? (·.isConstOf ``Syntax.Type.Domain.all)).isSome then some entry else none
    | _ => none

/-- A value printed with a type, a variable or a marked call reads back at its own type.
A projection, weakening or renaming preserves this property. -/
def selfTyped (value : Expr) (fuel : Nat := Core.depthLimit) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
      (callMark? value).isSome ||
        match phraseApp? value with
        | some ("var", _) | some ("exp", _) | some ("pi", _) => true
        | some ("fst", #[_, _, _, inner]) | some ("snd", #[_, _, _, inner])
        | some ("projectFirst", #[_, _, _, inner]) | some ("projectSecond", #[_, _, _, inner])
        | some ("weaken", #[_, _, _, inner]) | some ("rename", #[_, _, inner, _, _]) =>
            selfTyped inner fuel
        | _ => false

/-- The index of the binder a reassignment's binding body rebinds. -/
def reassignsTarget? (body : Expr) : Option Nat :=
  match body with
  | .mdata data _ =>
      match data.find Core.reassignsKey with
      | some (DataValue.ofNat index) => some index
      | _ => none
  | _ => none

open Meta in
/-- Whether the surface reads a registered draw written at these values as `e`:
the constant applied to them, its other arguments found as `elabSurfaceDraw`
finds them, with none left undetermined. -/
def surfaceDrawRebuilds (constant : Name) (values : Array Expr) (e : Expr) : MetaM Bool :=
  withNewMCtxDepth do
    try
      let callee ← mkConstWithFreshMVarLevels constant
      let (binders, infos, _) ← forallMetaTelescopeReducing (← inferType callee)
      let positions ← Core.surfaceDrawValues binders infos
      unless positions.size == values.size do return false
      for (index, value) in positions.zip values do
        unless ← isDefEq (← inferType binders[index]!) (← inferType value) do return false
        unless ← isDefEq binders[index]! value do return false
      for index in [0:binders.size] do
        if infos[index]!.isInstImplicit then
          let instance_ ← synthInstance (← instantiateMVars (← inferType binders[index]!))
          unless ← isDefEq binders[index]! instance_ do return false
      let term ← instantiateMVars (mkAppN callee binders)
      if term.hasMVar then return false
      isDefEq term e
    catch _ => return false

open Meta in
/-- A full application of a registered draw's constant, as its surface name and
the values the surface writes, its explicit value arguments. Only an
application the surface reads back as itself is written this way. -/
def surfaceDrawCall? (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  let .const constant _ := e.getAppFn | return none
  let some surface ← Draw.printedSurface? constant | return none
  let arguments := e.getAppArgs
  let values? ← forallTelescopeReducing (← inferType e.getAppFn) fun binders _ => do
    unless binders.size == arguments.size do return none
    let mut values := #[]
    for (binder, argument) in binders.zip arguments do
      if (← binder.fvarId!.getBinderInfo).isExplicit then
        if let some (_, .val _) ← Core.viewType (← inferType binder) then
          values := values.push argument
    return some values
  let some values := values? | return none
  unless ← surfaceDrawRebuilds constant values e do return none
  return some (surface, values)

/-- The name an unnamed binder stands under while its body is printed. No
program writes it, so the printed body holds it exactly where it reads the
binder. -/
def unreadName : Name := Name.mkSimple "unread✝"

/-- The identifiers of a piece of syntax, each by its root. -/
partial def identRoots (stx : Syntax) (found : Array Name := #[]) : Array Name :=
  match stx with
  | .ident _ _ name _ => found.push name.getRoot
  | .node _ _ arguments => arguments.foldl (fun found argument => identRoots argument found) found
  | _ => found

partial def renameRoots (renames : Std.HashMap Name Name) : Syntax → Syntax
  | stx@(.ident info _ name preresolved) =>
      match renames[name.getRoot]? with
      | some chosen =>
          let renamed := name.replacePrefix name.getRoot chosen
          .ident info (toString renamed).toRawSubstring renamed preresolved
      | none => stx
  | .node info kind args => .node info kind (args.map (renameRoots renames))
  | stx => stx

def bindStatement (name : Ident) (action : Term) : DelabM (TSyntax `doElem) := do
  let recursive (table : Ident) (key domain rank body : Term) : DelabM (TSyntax `doElem) := do
    let fromName := table.getId
    let toName := name.getId
    let bound := identRoots key
    let used := identRoots body
    if !(toName matches .str .anonymous _) || bound.contains toName || bound.contains (maskedName toName) ||
        (fromName != toName && (used.contains toName || used.contains (maskedName toName))) then
      return ← `(doElem| let $name:ident ← $action:term)
    let renames := (∅ : Std.HashMap Name Name).insert fromName toName
    let body : Term := ⟨renameRoots (renames.insert (maskedName fromName) (maskedName toName)) body⟩
    if domain.raw.isIdent && domain.raw.getId == `ℕ && rank.raw.isIdent && key.raw.isIdent &&
        rank.raw.getId == key.raw.getId then
      return ← `(doElem| mem rec $name:ident ($key:term : $domain) ← $body)
    `(doElem| mem rec $name:ident ($key:term : $domain) by $rank ← $body)
  match action with
  | `(mem ($key:term : $domain) ↦ $body) =>
    `(doElem| mem $name:ident ($key:term : $domain) ← $body)
  | `(mem rec $table:ident ($key:ident : $domain) by $rank ↦ $body) =>
    recursive table key domain rank body
  | `(mem rec $table:ident (($parts,*) : $domain) by $rank ↦ $body) =>
    let fields := parts.getElems
    let some first := fields[0]? | failure
    let rest := fields.extract 1 fields.size
    recursive table (← `(($first, $rest,*))) domain rank body
  | _ => `(doElem| let $name:ident ← $action:term)

def skipsElse (code : Expr) : Bool := Id.run do
  let some ("sumCases", #[_, _, _, _, _, _, _, no]) := phraseApp? code | return false
  let some ("atGrade", #[_, _, _, skip]) := phraseApp? no | return false
  let some ("ret", #[_, _, value]) := phraseApp? skip | return false
  return isUnitLiteral value

def actionStatement (code : Expr) (action : Term) : DelabM (TSyntax `doElem) := do
  if skipsElse code then
    if let `(if $test then $yes else $_) := Core.unparen action then
      if let `(do $body:doSeq) := yes then
        return ← `(doElem| if $test then $body:doSeq)
      return ← `(doElem| if $test then $yes:term)
  `(doElem| $action:term)

def pendingBindingKind : Name := `RePPL.Ch.Surface.Print.pendingBinding

def pendingBinding (name : Name) (bare named : TSyntax `doElem) : TSyntax `doElem :=
  ⟨.node .none pendingBindingKind #[mkIdent name, bare.raw, named.raw]⟩

def nameBindings (names : List Name) (statements : Array (TSyntax `doElem)) :
    Array (TSyntax `doElem) := Id.run do
  unless statements.any (·.raw.getKind == pendingBindingKind) do return statements
  let mut used := Std.HashSet.ofList names
  for statement in statements do
    let stx := statement.raw
    if stx.getKind == pendingBindingKind then
      let binder := stx[0].getId
      for root in identRoots stx[2] do
        if root != binder then used := used.insert root
    else
      for root in identRoots stx do used := used.insert root
  let mut renames : Std.HashMap Name Name := {}
  let mut next := 0
  let mut chosen := #[]
  for statement in statements do
    let stx := statement.raw
    if stx.getKind != pendingBindingKind then
      chosen := chosen.push stx
    else if used.contains stx[0].getId then
      let mut name := Name.mkSimple s!"x{next}"
      while used.contains name || used.contains (maskedName name) do
        next := next + 1
        name := Name.mkSimple s!"x{next}"
      next := next + 1
      renames := renames.insert stx[0].getId name
      chosen := chosen.push stx[2]
    else
      chosen := chosen.push stx[1]
  if renames.isEmpty then return chosen.map (⟨·⟩)
  return chosen.map fun stx => ⟨renameRoots renames stx⟩

/-- A rational in the kernel's normal form, as its numerator and denominator. -/
def ratNormal? (value : Expr) : Option (Int × Nat) := do
  let (``Rat.mk', #[numerator, denominator, _, _]) := value.consumeMData.getAppFnArgs | none
  let natural (e : Expr) : Option Nat := e.consumeMData.nat? <|> e.consumeMData.rawNatLit?
  let denominator ← natural denominator
  match numerator.consumeMData.getAppFnArgs with
  | (``Int.ofNat, #[magnitude]) => return (Int.ofNat (← natural magnitude), denominator)
  | (``Int.negSucc, #[magnitude]) => return (Int.negSucc (← natural magnitude), denominator)
  | _ => none

/-- The spelling of a rational: a numeral, a fraction of two, or one negated. -/
def spellRat (numerator : Int) (denominator : Nat) : DelabM Term := do
  let magnitude : Term := ⟨(Syntax.mkNumLit (toString numerator.natAbs)).raw⟩
  let whole ← if numerator < 0 then `(-$magnitude) else pure magnitude
  if denominator == 1 then return whole
  let denominator : Term := ⟨(Syntax.mkNumLit (toString denominator)).raw⟩
  `($whole / $denominator)

/-- Whether a declared type's fields are a list's: at its one sort, a
constructor of the unit and a constructor of an element and a child. -/
def listFields? (fields : Expr) : Bool := Id.run do
  if fields.consumeMData.isAppOf ``Syntax.Type.Ty.list.fields ||
      fields.consumeMData.isAppOf ``Syntax.List.Declaration.fields then
    return true
  let (``Syntax.Type.Fields.cons, #[constructors, _, sort, rest]) := fields.consumeMData.getAppFnArgs
    | return false
  unless constructors == toExpr (Syntax.Type.Ty.list.children.ctors 0) &&
      rest.consumeMData.isAppOf ``Syntax.Type.Fields.nil do return false
  let (``Syntax.Type.FieldList.cons, #[_, _, empty, more]) := sort.consumeMData.getAppFnArgs
    | return false
  unless empty.consumeMData.isConstOf ``Syntax.Type.Ty.unit do return false
  let (``Syntax.Type.FieldList.cons, #[_, _, _, last]) := more.consumeMData.getAppFnArgs
    | return false
  return last.consumeMData.isAppOf ``Syntax.Type.FieldList.nil

def declaredCaseHead? (fields e : Expr) : MetaM (Option Expr) := do
  unless listFields? fields do return none
  let step ← Meta.withTransparency .default (Meta.whnf e)
  return if (phraseApp? step).isSome then some step else none

def listLayer? (layer : Expr) : MetaM (Option (Expr × Bool)) := do
  let some ("unroll", #[_, children, fields, sort, _, tree, _]) := phraseApp? layer | return none
  unless listFields? fields do return none
  let ty := mkApp3 (mkConst ``Syntax.Type.Ty.data) children fields sort
  unless (← Meta.withNewMCtxDepth (Core.listElement? ty)).isSome do return none
  return some (tree, fields.consumeMData.isAppOf ``Syntax.Type.Fields.cons)

/-- Whether a phrase is the variable `index` places out from the head. -/
def isVarAt (e : Expr) (index : Nat) : Bool := boundIndex? e == some index

/-- A pure `let` at either judgment and the body under its binder. -/
def letParts? (e : Expr) : Option (Expr × Expr) := do
  match phraseApp? e with
  | some ("app", #[_, _, _, function, value]) =>
      let some ("lam", #[_, _, _, body]) := phraseApp? function | none
      return (value, body)
  | some ("bind", #[_, _, _, _, _, source, body]) =>
      let some ("ret", #[_, _, value]) := phraseApp? source | none
      return (value, body)
  | _ => none

def projectionSource? (e : Expr) (first : Bool) : Option Expr := do
  let some (constructor, #[_, _, _, pair]) := phraseApp? e | none
  guard (if first then constructor == "fst" || constructor == "projectFirst"
    else constructor == "snd" || constructor == "projectSecond")
  return pair

partial def projectsVariable (e : Expr) : Bool :=
  match phraseApp? e with
  | some ("var", _) => true
  | some ("unroll", #[_, _, _, _, _, tree, _]) => projectsVariable tree
  | _ => (projectionSource? e true <|> projectionSource? e false).any projectsVariable

def inferredLet (argument body : Expr) : Bool :=
  (Marks.binderMark? body).isNone && projectsVariable argument

def projectedPair? (e : Expr) (first : Bool) : Option (Expr × Nat) := do
  let pair ← projectionSource? e first
  return (pair, ← boundIndex? pair)

def afterProjections? (e : Expr) (index : Nat) (path : List Bool) : Option Expr := do
  let (value, body) ← letParts? e
  guard (isVarAt (← path.reverse.foldlM projectionSource? value) index)
  return body

def afterProjection? (e : Expr) (index : Nat) (first : Bool) : Option Expr :=
  afterProjections? e index [first]

def tuplePosition? (value : Expr) (index : Nat) : Option (Nat × Bool) := do
  let first := (projectionSource? value true).isSome
  let mut pair ← projectionSource? value first
  for depth in [:Core.depthLimit] do
    if isVarAt pair index then return (if first then depth else depth + 1, !first)
    pair ← projectionSource? pair false
  none

def consParts? (layer : Expr) : Option (Expr × Expr) := do
  let some ("inr", #[_, _, _, cell]) := phraseApp? layer | none
  let some ("pair", #[_, _, _, head, tail]) := phraseApp? cell | none
  return (head, tail)

/-- A list written as rolled layers: the heads it conses, and its tail where
the tail is not the empty list. -/
partial def rolledList? (e : Expr) (heads : Array Expr := #[]) : Option (Array Expr × Option Expr) :=
  let rest := if heads.isEmpty then none else some (heads, some e)
  match phraseApp? e with
  | some ("roll", #[_, _, fields, _, layer]) =>
      if !listFields? fields then rest else
      if let some (head, tail) := consParts? layer then rolledList? tail (heads.push head)
      else if let some ("inl", #[_, _, _, value]) := phraseApp? layer then
        if isUnitLiteral value then some (heads, none) else rest
      else rest
  | _ => rest

partial def needsResultType (value : Expr) : Bool :=
  match phraseApp? value with
  | some ("inl", _) | some ("inr", _) | some ("listNil", _) => true
  | some ("roll", #[_, _, fields, _, layer]) =>
      !listFields? fields || (consParts? layer).all (fun (first, _) => needsResultType first)
  | some ("pair", #[_, _, _, a, b]) => needsResultType a || needsResultType b
  | some ("ite", #[_, _, _, first, _]) | some ("listCons", #[_, _, first, _])
  | some ("lam", #[_, _, _, first]) | some ("tabulate", #[_, _, _, first])
  | some ("weaken", #[_, _, _, first]) | some ("rename", #[_, _, first, _, _])
  | some ("valueSumCases", #[_, _, _, _, _, first, _])
  | some ("sumCases", #[_, _, _, _, _, first, _]) => needsResultType first
  | none => Id.run do
      let (``Derived.Declared.Term.cases, #[_, _, fields, _, _, _, arms]) :=
        value.consumeMData.getAppFnArgs | return false
      let (``Derived.Declared.Term.Arms.cons, #[_, _, _, _, _, first, _]) :=
        arms.consumeMData.getAppFnArgs | return false
      return listFields? fields && needsResultType first
  | _ => isNaturalLiteral value || (letParts? value).any (fun (_, body) => needsResultType body)

def ascribeResult (ty value : Expr) (printed : Term) : DelabM Term := do
  unless needsResultType value do return printed
  let some ty ← Core.typeTerm? ty | return printed
  `(($printed : $ty))

meta def delabIndexed : Delab := do
  let e ← getExpr
  let kinds ← getParamKinds e.getAppFn e.getAppArgs
  let mut options := (← read).optionsPerPos
  for kind in kinds, i in [:e.getAppNumArgs] do
    if kind.bInfo.isImplicit then
      let pos ← withNaryArg i getPos
      options := options.insertAt pos `pp.analysis.namedArg true
  withReader (fun ctx => { ctx with optionsPerPos := options }) delabApp

meta section

mutual

/-- Print a value. `names` names the context, innermost first. -/
partial def printVal (names : List Name) (e : Expr) : DelabM Term := do
  if let some (callee, arguments) ← callShown? e then
    if Options.pp.church.inline.get (← getOptions) then
      return ← printVal names (← inlineCall e.consumeMData Core.depthLimit)
    return ← printCall names callee arguments
  match e.consumeMData.getAppFnArgs with
  | (``Syntax.Core.checkedRead, #[context, _, result, _, _, _, _, requested, _, _, handle, fallback]) =>
      let handle ← printVal names handle
      let table : Term :=
        if handle.raw.isIdent then ⟨(mkIdent (directName handle.raw.getId)).raw⟩ else handle
      let key ← printVal names requested
      if let some canonical ← Recursive.canonicalFallback? context result then
        if ← Meta.withNewMCtxDepth (Meta.isDefEq fallback canonical) then return ← `($table $key)
      return ← `($table $key ($(mkIdent `otherwise):ident := $(← printVal names fallback)))
  | (``Derived.Declared.Term.cases, #[_, children, fields, sort, _, tree, arms]) =>
      if let some step ← declaredCaseHead? fields e then return ← printVal names step
      let ty := mkApp3 (mkConst ``Syntax.Type.Ty.data) children fields sort
      if let some matched ← printDeclaredMatch? names ty tree arms printVal then return matched
  | (``Derived.Recompute.recompute, #[_, _, value]) =>
      return ← `($(mkIdent `recompute) $(← printVal names value))
  | _ => pure ()
  match ← phraseView? e with
  | some ("var", #[_, _, var]) =>
      match (varIndex? var).bind (names[·]?) with
      | some name => if name == `_ then delabPlain e else return mkIdent name
      | none => delabPlain e
  | some ("unit", #[_]) => `(())
  | some ("positions", #[_, shape]) =>
      if let (``List.cons, #[_, n, rest]) := (← Meta.whnfR shape).getAppFnArgs then
        if (← Meta.whnfR rest).isAppOf ``List.nil then
          return ← `($(mkIdent `range) $(← delabPlain n))
      `($(mkIdent `range) $(← delabPlain shape))
  | some ("listNil", #[_, _]) => `([])
  | some ("listCons", #[_, _, head, tail]) =>
      `($(← printVal names head) :: $(← printVal names tail))
  | some ("listView", #[_, _, values]) => `($(mkIdent `listView) $(← printDiscriminant names values))
  | some ("listFold", #[_, _, _, step, initial, values]) =>
      if ← useMathematicalNotation then
        if let some readback ← printListNotation? names step initial values then return readback
      `($(mkIdent `foldr) $(← printVal names step) $(← printVal names initial)
        $(← printListInput names values))
  | some ("roll", #[_, _, _, _, layer]) =>
      match rolledList? e with
      | some (heads, none) =>
          let heads ← heads.mapM (printVal names)
          `([$heads,*])
      | some (heads, some tail) =>
          let mut printed ← printVal names tail
          for head in heads.reverse do
            printed ← `($(← printVal names head) :: $printed)
          return printed
      | none => `($(mkIdent `roll) $(← printVal names layer))
  | some ("unroll", #[_, _, _, _, _, tree, _]) =>
      if (← listLayer? e).isSome then
        return ← `($(mkIdent `listView) $(← printDiscriminant names tree))
      `($(mkIdent `unroll) $(← printVal names tree))
  | some ("fold", #[_, _, _, _, _, _, algebra, tree, _]) =>
      `($(mkIdent `fold) $(← printVal names algebra) $(← printVal names tree))
  | some ("atomEq", #[_, left, right]) => `($(← printVal names left) == $(← printVal names right))
  | some ("wrap", #[_, _, child]) => `($(mkIdent `wrap) $(← printVal names child))
  | some ("clampIndex", #[_, _, _, child]) => `($(mkIdent `clamp) $(← printVal names child))
  | some ("indexArith", #[_, _, _, op, left, right]) =>
      let left ← printVal names left
      let right ← printVal names right
      if op.isConstOf ``Syntax.Core.IndexArith.add then `($left + $right)
      else if op.isConstOf ``Syntax.Core.IndexArith.sub then `($left - $right)
      else failure
  | some ("indexEq", #[_, _, left, right]) => `($(← printVal names left) == $(← printVal names right))
  | some ("natEq", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) == $(← printVal names right))
  | some ("natAdd", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) + $(← printVal names right))
  | some ("natSub", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) - $(← printVal names right))
  | some ("natMul", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) * $(← printVal names right))
  | some ("natDiv", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) / $(← printVal names right))
  | some ("natMod", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) % $(← printVal names right))
  | some ("natLt", #[_, left, right]) =>
      `($(← ascribeNatural left right (← printVal names left)) < $(← printVal names right))
  | some ("ite", #[_, _, cond, left, right]) =>
      if ← useMathematicalNotation then
        if let some form ← printOperator names cond left right then return form
      let cond ← printVal names cond
      let left ← printVal names left
      let right ← printVal names right
      `(if $cond then $left else $right)
  | some ("natToReal", #[_, child]) => `($(mkIdent `toReal) $(← printVal names child))
  | some ("natFloor", #[_, child]) => `($(mkIdent `natFloor) $(← printVal names child))
  | some ("lgamma", #[_, child]) => `($(mkIdent `lgamma) $(← printVal names child))
  | some ("sin", #[_, child]) => `($(mkIdent `sin) $(← printVal names child))
  | some ("cos", #[_, child]) => `($(mkIdent `cos) $(← printVal names child))
  | some ("atan", #[_, child]) => `($(mkIdent `atan) $(← printVal names child))
  | some ("normalCdf", #[_, child]) => `($(mkIdent `normalCdf) $(← printVal names child))
  | some ("logNormalCdf", #[_, child]) => `($(mkIdent `logNormalCdf) $(← printVal names child))
  | some ("tanh", #[_, child]) => `($(mkIdent `tanh) $(← printVal names child))
  | some ("logistic", #[_, child]) => `($(mkIdent `logistic) $(← printVal names child))
  | some ("widen", #[_, target, child]) =>
      let ty ← Meta.whnfR target
      let some (_, .val source) ← Core.viewType (← Meta.inferType child) | failure
      let sourceTy ← Meta.whnfR source
      if ← Meta.isDefEq sourceTy ty then return ← delabFallback e
      let printed ← printVal names child
      let child ← if selfTyped child then pure printed
        else `(( $printed : $(← spellType source) ))
      if Leaf.hasDomain ty .all then `($(mkIdent `toReal) $child)
      else if Leaf.hasDomain ty .nonneg && Leaf.hasDomain sourceTy .positive then
        `($(mkIdent `toNNReal) $child)
      else if Leaf.hasDomain ty .nonneg && Leaf.hasDomain sourceTy .unitInterval then
        `(($child : ℝ≥0))
      else if Leaf.hasDomain ty .nonzero && Leaf.hasDomain sourceTy .positive then
        `($(mkIdent `toNonzero) $child)
      else delabFallback e
  | some ("clamp", #[_, child]) => `($(mkIdent `toNNReal) $(← printVal names child))
  | some ("classify", #[_, domain, child]) =>
      let name ← match domain.constName? with
        | some ``Syntax.Type.Domain.nonzero => pure `toNonzero?
        | some ``Syntax.Type.Domain.unitInterval => pure `toUnitInterval?
        | some ``Syntax.Type.Domain.aboveMinusOne => pure `toAboveMinusOne?
        | some ``Syntax.Type.Domain.nonneg => pure `toNNReal?
        | some ``Syntax.Type.Domain.positive => pure `toPositive?
        | _ => return ← delabFallback e
      `($(mkIdent name) $(← printVal names child))
  | some ("log1p", #[_, child]) => `($(mkIdent `log1p) $(← printVal names child))
  | some ("sqrt", #[_, child]) => `($(mkIdent `sqrt) $(← printVal names child))
  | some ("reduce", #[_, _, _, op, _, tensor]) =>
      let (name, kind, glyph) ← match op.consumeMData.getAppFnArgs with
        | (``Syntax.Core.Reduction.sum, _) => pure (`sum, ``RePPL.bigSum, "∑")
        | (``Syntax.Core.Reduction.prod, _) => pure (`product, ``RePPL.bigProduct, "∏")
        | (``Syntax.Core.Reduction.max, _) => pure (`maximum, ``RePPL.bigSupremum, "⨆")
        | (``Syntax.Core.Reduction.min, _) => pure (`minimum, ``RePPL.bigInfimum, "⨅")
        | _ => return ← `($(mkIdent `reduce) $(← delabPlain op) $(← printVal names tensor))
      if ← useMathematicalNotation then
        if let some ("tabulate", #[_, shape, _, body]) := phraseApp? tensor then
          let index := binderName names body false
          let domain ← spellType (mkApp (mkConst ``Syntax.Type.Ty.index) shape)
          return bigOperator kind glyph index domain (← printVal (index :: names) body)
      `($(mkIdent name) $(← printVal names tensor))
  | some ("mean", #[_, _, _, _, tensor]) => `($(mkIdent `mean) $(← printVal names tensor))
  | some ("lt", #[_, left, right]) =>
      let some (_, .val operandTy) ← Core.viewType (← Meta.inferType left) | failure
      if (Leaf.comparisonDomain? (← Meta.whnfR operandTy)).isNone then return ← delabFallback e
      `($(← printVal names left) < $(← printVal names right))
  | some ("add", #[_, left, right]) => `($(← printVal names left) + $(← printVal names right))
  | some ("mul", #[_, left, right]) => printProduct names left right
  | some ("sub", #[_, left, right]) => `($(← printVal names left) - $(← printVal names right))
  | some ("neg", #[_, child]) => `(-$(← printVal names child))
  | some ("div", #[_, left, right]) => `($(← printVal names left) / $(← printVal names right))
  | some ("exp", #[_, child]) => `(($(mkIdent `exp) $(← printVal names child) : ℝ>0))
  | some ("log", #[_, child]) => `($(mkIdent `log) $(← printVal names child))
  | some ("pi", #[_]) => `(($(mkIdent `π) : ℝ>0))
  | some ("pair", #[_, _, _, left, right]) =>
      `(($(← printVal names left), $(← printVal names right)))
  | some ("projectFirst", #[_, _, _, child]) => `($(← printVal names child).1)
  | some ("fst", #[_, _, _, child]) => `($(← printVal names child).1)
  | some ("projectSecond", #[_, _, _, child]) => `($(← printVal names child).2)
  | some ("snd", #[_, _, _, child]) => `($(← printVal names child).2)
  | some ("inl", #[_, _, _, child]) =>
      if (← useMathematicalNotation) && isUnitLiteral child then return mkIdent `none
      `($(mkIdent `inl) $(← printVal names child))
  | some ("inr", #[_, left, _, child]) =>
      if (← useMathematicalNotation) && (← Meta.whnfR left).isConstOf ``Syntax.Type.Ty.unit then
        return ← `($(mkIdent `some) $(← printVal names child))
      `($(mkIdent `inr) $(← printVal names child))
  | some ("valueSumCases", #[_, left, _, _, scrutinee, onLeft, onRight])
  | some ("sumCases", #[_, left, _, _, scrutinee, onLeft, onRight]) =>
      printSumCases names left scrutinee onLeft onRight (value := true)
  | some ("lam", #[_, argument, _, body]) =>
      let (pattern, inner, body) ← parameterPattern names argument body
      let argument ← spellType argument
      let body ← printVal inner body
      `(fun ($pattern:term : $argument) => $body)
  | some ("app", #[_, _, _, function, argument]) =>
      if !e.hasMVar && (letParts? function).isSome then
        if let some folded ← Strengthen.listFold? e then return ← printVal names folded
      match phraseApp? function with
      | some ("lam", #[_, domain, _, body]) =>
          let name := binderName names body false
          let infer := inferredLet argument body
          let argument ← printVal names argument
          let body ← printVal (name :: names) body
          if infer then `(let $(mkIdent name):ident := $argument; $body)
          else `(let $(mkIdent name):ident : $(← spellType domain) := $argument; $body)
      | _ => `($(← printVal names function) $(← printVal names argument))
  | some ("tabulate", #[_, shape, _, body]) =>
      let name := binderName names body false
      let domain ← spellType (mkApp (mkConst ``Syntax.Type.Ty.index) shape)
      let body ← printVal (name :: names) body
      if ← useMathematicalNotation then
        return ← `(⟨$(mapsTo (← `(($(mkIdent name) : $domain))) body)⟩)
      `($(mkIdent `tabulate) fun ($(mkIdent name) : $domain) => $body)
  | some ("tensorIndex", #[_, _, _, tensor, index]) => do
      let tensor ← printVal names tensor
      if let some indices := coordinates? index then
        if indices.size == 1 then return ← `($tensor[$(indices[0]!)])
        let rest := indices.extract 1 indices.size
        return ← `($tensor[$(indices[0]!), $rest,*])
      `($tensor[$(← printVal names index)])
  | some ("dotGeneral", #[_, _, _, _, _, spec, _, _, lhs, rhs]) =>
      `($(mkIdent `dotGeneral) $(← delabPlain spec) $(← printVal names lhs)
        $(← printVal names rhs))
  | some ("scatterAdd", #[_, _, _, _, _, baseTensor, indices, updates]) =>
      `($(mkIdent `scatterAdd) $(← printVal names baseTensor) $(← printVal names indices)
        $(← printVal names updates))
  | some ("literal", #[context, ty, form, value]) =>
      -- The same Lean carrier can have different Church tensor shapes. Keep the
      -- Church type when printing a literal inside an untyped expression, such
      -- as the tensor operand of an index operation.
      let value := value.consumeMData
      if form.isAppOf ``Syntax.Core.LiteralForm.bool ||
          form.isAppOf ``Syntax.Core.LiteralForm.nat ||
          form.isConstOf ``Syntax.Core.LiteralForm.atom then
        let raw ← delabPlain value
        if value.isConstOf ``Bool.true ||
            value.isConstOf ``Bool.false ||
            raw.raw.isStrLit?.isSome ||
            (Numeral.numberSpelling? raw).isSome then
          return raw
      if form.isAppOf ``Syntax.Core.LiteralForm.real && value.isAppOfArity ``Subtype.mk 4 then
        let raw ← match ratNormal? value.appFn!.appArg! with
          | some (numerator, denominator) => spellRat numerator denominator
          | none => delabPlain value.appFn!.appArg!
        if (Numeral.numberSpelling? raw).isSome then
          if Leaf.hasDomain (← Meta.whnfR ty) .all then return raw
          let churchType ← spellType ty
          return ← `(($raw : $churchType))
      let churchType ← spellType ty
      if let some entries ← literalRow? context form value then
        let entries ← entries.mapM (printVal names)
        return ← `(([$entries,*] : $churchType))
      if let (``Syntax.Type.Ty.index, #[shape]) := (← Meta.whnfR ty).getAppFnArgs then
        if value.isAppOfArity ``Prod.mk 4 && value.appArg!.consumeMData.isConstOf ``Unit.unit then
          if let some extent ← Core.rankOne? shape then
            let carrier ← delabPlain (mkApp (mkConst ``Fin) extent)
            let coordinate ← withOptions (fun options => options.setBool `pp.proofs true)
              (delabPlain value.appFn!.appArg!)
            let leanValue ← `(show $carrier from $coordinate)
            return ← `(($leanValue : $churchType))
      if let some carrier ← leanCarrier? form then
        let carrier ← delabPlain carrier
        let raw ← withOptions (fun options => options.setBool `pp.proofs true)
          (delabPlain (leanReading value))
        let leanValue ← `(show $carrier from $raw)
        return ← `(($leanValue : $churchType))
      let carrier ← withOptions
        (fun options => (options.setBool `pp.notation false).setBool `pp.explicit true)
        (delabPlain (mkApp3 (mkConst ``Syntax.Core.LiteralForm.Carrier)
          (mkConst ``Syntax.Core.LiteralPlace.top) ty form))
      let raw ← withOptions
        (fun options =>
          ((options.setBool `pp.proofs true).setBool `pp.notation false).setBool `pp.explicit true)
        (delabPlain value)
      let leanValue ← `(show $carrier from $raw)
      `(($leanValue : $churchType))
  | some ("thunk", #[_, _, _, body]) =>
      `($(mkIdent `thunk) $(← printCode names body (expected := false)))
  | some ("weaken", #[_, _, _, inner]) => printVal (names.drop 1) inner
  | some ("rename", #[_, _, inner, _, rename]) =>
      match Core.weakeningDepth? rename with
      | some depth => printVal (names.drop depth) inner
      | none => delabPlain e
  | some ("rat", _) => printVal names (← Meta.whnf e)
  | some (constructor, #[_, _]) =>
      if literals.contains constructor then printVal names (← Meta.whnf e) else delabPlain e
  | _ => delabPlain e

/-- Print a fold input that must tell the reader its element type before the step is read. -/
partial def printListInput (names : List Name) (values : Expr) : DelabM Term :=
  if needsResultType values then printDiscriminant names values else printVal names values

/-- A list fold whose step is one a list notation builds, read back as that
notation: `xs ++ ys`, `xs.map f`, `xs.length`, `∑ x ∈ xs, e` or `∏ x ∈ xs, e`.
Which notation is `Derived.listNotation?`'s to say, beside the builders. The
step's body is printed with its accumulator named `Derived.accumulatorName`,
which no source identifier writes, and a body that mentions it is no
notation's. -/
partial def printListNotation? (names : List Name) (step initial values : Expr) :
    DelabM (Option Term) := do
  let some ("lam", #[_, _, _, restStep]) := phraseApp? step | return none
  let natural (e : Expr) : DelabM (Option Nat) := do return numeral? (← printVal names e)
  let some form ← Derived.listNotation? (fun e => phraseView? e) boundIndex? natural step
    initial | return none
  let element := binderName names restStep false
  let accumulator := Derived.accumulatorName
  let inner := accumulator :: element :: names
  let free (term : Term) (name : Name) : Bool :=
    (term.raw.find? fun part => part.isIdent && part.getId == name).isNone
  let receiver ← printListInput names values
  let parenthesized ←
    if receiver.raw.isOfKind ``Parser.Term.typeAscription then pure receiver else `(($receiver))
  let method (name : Name) : Term :=
    if receiver.raw.isIdent then mkIdent (receiver.raw.getId ++ name)
    else ⟨Syntax.node .none ``Parser.Term.proj #[parenthesized.raw, mkAtom ".", mkIdent name]⟩
  let bigOperator (kind : SyntaxNodeKind) (glyph : String) (term : Expr) :
      DelabM (Option Term) := do
    let term ← printVal inner term
    unless free term accumulator do return none
    return some ⟨Syntax.node .none kind
      #[mkAtom glyph, mkIdent element, mkAtom "∈", receiver, mkAtom ",", term]⟩
  match form with
  | .append => return some (← `($receiver ++ $(← printVal names initial)))
  | .map head =>
      let image ← printVal inner head
      unless free image accumulator do return none
      if let some ("app", #[_, _, _, function, argument]) := phraseApp? head then
        if boundIndex? argument == some 1 then
          let function ← printVal inner function
          if free function accumulator && free function element then
            return some (← `($(method `map) $function))
      return some (← `($(method `map) fun $(mkIdent element) => $image))
  | .length => return some (method `length)
  | .sum term => bigOperator ``RePPL.bigSumOver "∑" term
  | .product term => bigOperator ``RePPL.bigProductOver "∏" term

partial def printProduct (names : List Name) (left right : Expr) : DelabM Term := do
  if (← useMathematicalNotation) && left == right then
    return notationNode "squared" #[← printVal names left, mkAtom "²"]
  `($(← printVal names left) * $(← printVal names right))

/-- The operator a value `if` spells, when its shape is one a notation form
builds: `≤`, `min`, `max`, `|x|`, `¬`, `∧`, or `∨`. -/
partial def printOperator (names : List Name) (cond left right : Expr) : DelabM (Option Term) := do
  let comparison? ← match ← phraseView? cond with
    | some ("lt", #[_, first, second]) =>
        do
          let some (_, .val ty) ← Core.viewType (← Meta.inferType first) | pure none
          pure ((Leaf.comparisonDomain? (← Meta.whnfR ty)).map fun _ => (first, second))
    | some ("natLt", #[_, first, second]) => pure (some (first, second))
    | _ => pure none
  if let some (first, second) := comparison? then
    if isBool false left && isBool true right then
      return some (← `($(← ascribeNatural first second (← printVal names second)) ≤ $(← printVal names first)))
    if left == first && right == second then
      return some (← `($(mkIdent `min) $(← ascribeNatural first second (← printVal names first)) $(← printVal names second)))
    if left == second && right == first then
      return some (← `($(mkIdent `max) $(← ascribeNatural first second (← printVal names first)) $(← printVal names second)))
    if let some ("neg", #[_, negated]) := (← phraseView? left) then
      if negated == first && right == first && isZero second then
        return some (notationNode "absoluteValue" #[mkAtom "|", ← printVal names first, mkAtom "|"])
  if isBool false left && isBool true right then return some (← `(¬$(← printVal names cond)))
  if isBool false right then return some (← `($(← printVal names cond) ∧ $(← printVal names left)))
  if isBool true left then return some (← `($(← printVal names cond) ∨ $(← printVal names right)))
  return none

partial def printDeclaredMatch? (names : List Name) (ty tree arms : Expr)
    (print : List Name → Expr → DelabM Term) : DelabM (Option Term) := do
  let some declared ← Derived.declaredType? ty | return none
  let some constructors := declared.block.constructors[declared.sort]? | return none
  let mut arms := arms
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for constructor in constructors do
    let (head, args) := arms.consumeMData.getAppFnArgs
    let some last := args.back? | return none
    let mut body := last
    match head with
    | ``Derived.Declared.Term.Arms.cons | ``Derived.Declared.Term.CodeArms.cons =>
        let some arm := args[args.size - 2]? | return none
        body := arm
        arms := last
    | ``Derived.Declared.Term.Arms.last | ``Derived.Declared.Term.CodeArms.last => pure ()
    | _ => return none
    let hidden := List.replicate (constructor.index + 1) unreadName ++ names
    let mut inner := hidden
    let mut patterns : Array Term := #[]
    for path in Derived.declaredPaths constructor do
      if let some rest := afterProjections? body (inner.length - hidden.length) path then
        let name := binderName inner rest false
        patterns := patterns.push ⟨(mkIdent name).raw⟩
        inner := name :: inner
        body := rest
        continue
      patterns := patterns.push (← `(_))
    let result ← print inner body
    if (identRoots result.raw).contains unreadName then return none
    let name ← unresolveNameGlobal constructor.name (← getPPOption getPPFullNames)
    let pattern : Term ← if patterns.isEmpty then pure ⟨(mkIdent name).raw⟩
      else `($(mkIdent name) $patterns*)
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pattern:term => $result))
  let scrutinee ← printDiscriminant names tree
  return some (← `(match $scrutinee:term with $alts:matchAlt*))

/-- A `match` on a list, including the head and tail projections for named
fields. The two payload binders are private to the declaration. -/
partial def printListMatch? (names : List Name) (layer onEmpty onEntry : Expr)
    (print : List Name → Expr → DelabM Term) : DelabM (Option Term) := do
  let some (tree, anonymous) ← listLayer? layer | return none
  let onEntry ← match onEntry.consumeMData.getAppFn.constName? with
    | some ``Derived.Declared.Term.Arms.select | some ``Derived.Declared.Term.CodeArms.select =>
        Meta.withTransparency .default (Meta.whnf onEntry)
    | _ => pure onEntry
  let some (entry, body) := letParts? onEntry | return none
  unless isVarAt entry 0 do return none
  let hidden := unreadName :: unreadName :: names
  let read (names : List Name) (body : Expr) (first : Bool) :
      DelabM (Term × List Name × Expr) := do
    let some rest := afterProjection? body (names.length - hidden.length) first
      | return (← `(_), names, body)
    let name := binderName names rest false
    return (mkIdent name, name :: names, rest)
  let (head, inner, body) ← read hidden body true
  let (tail, inner, body) ← read inner body false
  let empty ← print (unreadName :: names) onEmpty
  let rest ← print inner body
  if (identRoots rest.raw (identRoots empty.raw)).contains unreadName then return none
  let list ← printDiscriminant names tree anonymous
  return some (← `(match $list:term with
    | [] => $empty
    | $head:term :: $tail:term => $rest))

/-- A computed scrutinee retains its actual type. An injection needs the
expected sum, and a closed boolean might otherwise be read as a Lean term. -/
partial def printDiscriminant (names : List Name) (scrutinee : Expr) (ascribe := false) :
    DelabM Term := do
  let term ← printVal names scrutinee
  if !ascribe && (phraseApp? scrutinee).any (fun (name, _) => name == "var" || name == "unroll") then
    return term
  let some (_, .val ty) ← Meta.withTransparency .default (Core.viewType (← Meta.inferType scrutinee))
    | failure
  `(($term : $(← spellType ty)))

/-- Print a `match` on a sum, at either judgment. Over `Option τ`,
whose left binder the `none` branch leaves unused, it matches `none` and `some x`. -/
partial def printSumCases (names : List Name) (left scrutinee onLeft onRight : Expr)
    (value : Bool) (expected := true) : DelabM Term := do
  if let some branch ← printBranch? names scrutinee onLeft onRight value expected then return branch
  let print (names : List Name) (body : Expr) : DelabM Term :=
    if value then printVal names body else printCode names body expected
  if let some matched ← printListMatch? names scrutinee onLeft onRight print then return matched
  let scrutineeTerm ← printDiscriminant names scrutinee
  let rightName := binderName names onRight false
  let rightBody ← print (rightName :: names) onRight
  if (← useMathematicalNotation) &&
      (← Meta.whnfR left).isConstOf ``Syntax.Type.Ty.unit &&
      !(← mayMention 0 onLeft) then
    let leftBody ← print (`_ :: names) onLeft
    return ← `(match $scrutineeTerm:term with
      | $(mkIdent `none) => $leftBody
      | $(mkIdent `some) $(mkIdent rightName) => $rightBody)
  let leftName := binderName names onLeft false
  let leftBody ← print (leftName :: names) onLeft
  `(match $scrutineeTerm:term with
    | $(mkIdent `inl) $(mkIdent leftName) => $leftBody
    | $(mkIdent `inr) $(mkIdent rightName) => $rightBody)

/-- A boolean case on `if c then inl () else inr ()` with unused unit binders.
Computations spell it `if` and values spell it `match`. -/
partial def printBranch? (names : List Name) (scrutinee onTrue onFalse : Expr) (value := false)
    (expected := true) : DelabM (Option Term) := do
  unless ← useMathematicalNotation do return none
  let some ("ite", #[_, _, cond, yes, no]) := phraseApp? scrutinee | return none
  let unitOf (e : Expr) (injection : String) : Bool :=
    match phraseApp? e with
    | some (constructor, #[_, _, _, payload]) =>
      constructor == injection && isUnitLiteral payload
    | _ => false
  unless unitOf yes "inl" && unitOf no "inr" do return none
  if (← mayMention 0 onTrue) || (← mayMention 0 onFalse) then return none
  if value then
    let test ← printDiscriminant names cond
    let yes ← printVal (`_ :: names) onTrue
    let no ← printVal (`_ :: names) onFalse
    return some (← `(match $test:term with
      | $(mkIdent `true) => $yes
      | $(mkIdent `false) => $no))
  let test ← printVal names cond
  let onTrue ← printCode (`_ :: names) onTrue expected
  let onFalse ← printCode (`_ :: names) onFalse expected
  return some (← `(if $test then $onTrue else $onFalse))

partial def printRealComputation? (names : List Name) (value : Expr) : DelabM (Option Term) := do
  let some ("widen", #[_, target, child]) ← phraseView? value | return none
  unless Leaf.hasDomain (← Meta.whnfR target) .all do return none
  match ← phraseView? child with
  | some ("exp", #[_, operand]) =>
    if names.contains `exp then return none
    return some (← `($(mkIdent `exp) $(← printVal names operand)))
  | some ("pi", #[_]) => return some (mkIdent `π)
  | _ => return none

partial def printBoundCode (names : List Name) (code : Expr) (acceptsDo := false) : DelabM Term := do
  let action ← printCode names code (expected := false)
  if action.raw.isOfKind ``termIfThenElse || action.raw.isOfKind ``Parser.Term.match ||
      (!acceptsDo && action.raw.isOfKind ``Parser.Term.do) then
    `(($action))
  else pure action

partial def tupleBinders? (names : List Name) (first body : Expr) :
    DelabM (Option (Term × List Name × Expr)) := do
  unless ← useMathematicalNotation do return none
  if (letParts? body).isNone then return none
  unless (← Meta.whnfR first).isAppOf ``Syntax.Type.Ty.product do return none
  let mut inner := binderName names body false :: names
  let mut parts : Array Term := #[]
  let mut rest := body
  let mut complete := false
  for _ in [:Core.depthLimit] do
    let some (value, next) := letParts? rest | break
    let index := inner.length - names.length - 1
    let some (position, last) := tuplePosition? value index | break
    if position < parts.size then break
    if mutableBinder next || Marks.reassignment next then return none
    if Marks.binderMark? next == some `_ then return none
    let some (_, .val ty) ← Core.viewType (← Meta.inferType value) | return none
    let (part, bound, after) ← parameterPattern inner ty next
    for _ in [parts.size:position] do parts := parts.push (← `(_))
    parts := parts.push part
    inner := bound
    rest := after
    if last then
      complete := true
      break
  if parts.isEmpty then return none
  if ← mayMention (inner.length - names.length - 1) rest then return none
  unless complete do parts := parts.push (← `(_))
  let tail := parts.extract 1 parts.size
  return some (← `(($(parts[0]!), $tail,*)), inner, rest)

partial def parameterPattern (names : List Name) (ty body : Expr) :
    DelabM (Term × List Name × Expr) := do
  if let some pattern ← tupleBinders? names ty body then return pattern
  let name := binderName names body false
  if name == `_ then return (← `(_), name :: names, body)
  return (mkIdent name, name :: names, body)

partial def printTuple? (names : List Name) (first source body : Expr) :
    DelabM (Option (TSyntax `doElem × List Name × Expr)) := do
  if mutableBinder body || Marks.reassignment body then return none
  let some (pattern, inner, rest) ← tupleBinders? names first body | return none
  let statement ← match phraseApp? source with
    | some ("ret", #[_, _, value]) =>
      let named := (phraseApp? value).any (·.1 == "var")
      let value ← ascribeResult first value (← printVal names value)
      if named then
        let source ← `($(mkIdent `pure) $value)
        `(doElem| let $pattern:term ← $source:term)
      else `(doElem| let $pattern:term := $value)
    | _ =>
      let source ← printBoundCode names source
      `(doElem| let $pattern:term ← $source:term)
  return some (statement, inner, rest)

/-- `let (x, y) := v`, where `v` is a name: two lets that project it in place.
Returns the statement and the rest. -/
partial def printProjections? (names : List Name) (source body : Expr) :
    DelabM (Option (TSyntax `doElem × List Name × Expr)) := do
  unless ← useMathematicalNotation do return none
  let some ("ret", #[_, _, value]) := phraseApp? source | return none
  let some (whole, index) := projectedPair? value true | return none
  let some rest := afterProjection? body (index + 1) false | return none
  if mutableBinder body || mutableBinder rest || (reassignsTarget? body).isSome ||
      (reassignsTarget? rest).isSome then
    return none
  let leftName := binderName names body false
  let rightName := binderName (leftName :: names) rest false
  if leftName == `_ || rightName == `_ then return none
  let whole ← printVal names whole
  unless whole.raw.isIdent do return none
  let statement ← `(doElem| let ($(mkIdent leftName), $(mkIdent rightName)) := $whole)
  return some (statement, rightName :: leftName :: names, rest)

/-- The return that closes a loop body, as the reassignment it was written
with: none when the state is returned unchanged, and one variable's otherwise. -/
partial def printClosing? (names state : List Name) (value : Expr) :
    DelabM (Option (Array (TSyntax `doElem))) := do
  let some parts := stateParts? value state.length | return none
  let changed := (state.zip parts).filter fun (name, part) =>
    match phraseApp? part with
    | some ("var", #[_, _, var]) => varIndex? var != names.idxOf? name
    | _ => true
  match changed with
  | [] => return some #[]
  | [(name, part)] =>
    return some #[← `(doElem| $(mkIdent name):ident := $(← printVal names part))]
  | _ => return none

partial def printLoopContinuation (names mutable state : List Name) (rest : Expr)
    (closing : Option (List Name)) : DelabM (Array (TSyntax `doElem)) := do
  let statements ← printStatements names rest (state ++ mutable) closing
  let #[last] := statements | return statements
  unless Core.returnsExactly state last do return statements
  let `(doElem| return $value:term) := last | failure
  if names.contains `pure then
    let some (_, .code _ ty) ← Core.viewType (← Meta.inferType rest) | failure
    return #[← `(doElem| return ($value : $(← spellType ty)))]
  let action ← `($(mkIdent `pure) $value)
  return #[← `(doElem| $action:term)]

/-- A fold the surface wrote, read back as the loop it was written as: the
`let mut` declarations that are its initial code, `for`, and then `rest?`, the
body that reads the state the fold returns, or the state's return when the fold
ends the block. A fold whose parts do not have the shapes its mark names prints
plainly. -/
partial def printLoop? (names mutable : List Name) (e : Expr) (rest? : Option Expr)
    (closing : Option (List Name) := none) : DelabM (Option (Array (TSyntax `doElem))) := do
  let some (mark, initial, step, ys) := foldParts? e | return none
  if (rest?.bind Marks.writtenBinder?).isSome then return none
  let some (declared, lifted, element, state) := readFoldMark mark | return none
  let initial ← if lifted then
      match phraseApp? initial with
      | some ("lift", #[_, _, inner]) => pure inner
      | _ => return none
    else pure initial
  let mut statements := #[]
  let mut state := state
  if declared then
    let some declarations ← printDeclarations? names state initial | return none
    statements := declarations
  else
    -- The state's variables print as the names their current values reach.
    let some value := closingValue? initial | return none
    let some parts := stateParts? value state.length | return none
    let some current := parts.mapM (currentName? names) | return none
    unless current.eraseDups.length == current.length do return none
    state := current
  let stateName := if state.length == 1 then state.head! else `_
  let elementName := freshName (state ++ names) element
  let some (bodyNames, body) := skipUnpack? state (elementName :: stateName :: names) 1 step
    | return none
  let body ← printStatements bodyNames body state (closing := some state)
  if body.isEmpty then return none
  let items ← body.mapM fun statement => `(Parser.Term.doSeqItem| $statement:doElem)
  let ys ← printListInput names ys
  -- Declarations that are the initial code come before the list is read, so a
  -- list that reads their names would not read back as this fold.
  if declared && Core.mentionsAny state ys then return none
  statements := statements.push
    (← `(doElem| for $(mkIdent elementName):ident in $ys do $items*))
  match rest? with
  | none =>
    match state with
    | [] => return some statements
    | [name] => return some (statements.push (← `(doElem| return $(mkIdent name):ident)))
    | first :: others =>
      let others := others.toArray.map fun name => (⟨mkIdent name⟩ : Term)
      return some (statements.push
        (← `(doElem| return ($(mkIdent first):ident, $others,*))))
  | some rest =>
    let some (names, rest) := skipUnpack? state (stateName :: names) 0 rest | return none
    return some (statements ++ (← printLoopContinuation names mutable state rest closing))

/-- A fold that carries no mark, as a loop over one mutable variable: its
initial code, `for`, and then `rest?` reading that variable, or its return
when the fold ends the block. -/
partial def printPlainLoop? (names mutable : List Name) (e : Expr) (rest? : Option Expr)
    (closing : Option (List Name) := none) : DelabM (Option (Array (TSyntax `doElem))) := do
  if (foldParts? e).isSome then return none
  let some ("foldM", #[_, _, _, grade, initial, step, ys]) := phraseApp? e | return none
  let rec closesAtGrade (tail : Expr) : MetaM Bool := do
    if let some reduced ← gradedHead? tail then return ← closesAtGrade reduced
    if let some ("bind", #[_, _, _, _, _, _, rest]) := phraseApp? tail then
      return ← closesAtGrade rest
    let some _ := closingValue? tail | return false
    let some (_, .code returned _) ← Core.viewType (← Meta.inferType tail) | return false
    Meta.withNewMCtxDepth (Meta.isDefEq grade returned)
  unless ← closesAtGrade step do return none
  let hinted := match rest? with
    | some rest => binderName names rest false
    | none => binderName names e false
  let stateName := if hinted == `_ then freshName names `state else hinted
  let hinted := binderName (stateName :: names) step false
  let elementName := if hinted == `_ then freshName (stateName :: names) `each else hinted
  let declared ← `(doElem| let mut $(mkIdent stateName):ident ← $(← printBoundCode names initial):term)
  let body ← printStatements (elementName :: stateName :: names) step (stateName :: mutable)
    (closing := some [stateName])
  if body.isEmpty then return none
  let items ← body.mapM fun statement => `(Parser.Term.doSeqItem| $statement:doElem)
  let loop ← `(doElem| for $(mkIdent elementName):ident in $(← printListInput names ys) do $items*)
  match rest? with
  | none => return some #[declared, loop, ← `(doElem| return $(mkIdent stateName):ident)]
  | some rest =>
    return some (#[declared, loop] ++
      (← printLoopContinuation (stateName :: names) mutable [stateName] rest closing))

/-- The `let mut` declarations a fold's initial code was written as, one per
variable of its state. -/
partial def printDeclarations? (names state : List Name) (initial : Expr) :
    DelabM (Option (Array (TSyntax `doElem))) := do
  let declaration (names : List Name) (name : Name) (source : Expr) (ty : Expr) : DelabM
      (TSyntax `doElem) := do
    if let some ("ret", #[_, _, value]) := phraseApp? source then
      if let some computation ← printRealComputation? names value then
        return ← `(doElem| let mut $(mkIdent name):ident ← $computation:term)
    match phraseApp? source with
    | some ("ret", #[_, _, value]) =>
        `(doElem| let mut $(mkIdent name):ident : $(← spellType ty) := $(← printVal names value))
    | _ => `(doElem| let mut $(mkIdent name):ident ← $(← printBoundCode names source):term)
  match state with
  | [name] =>
      let some (_, .code _ ty) ← Core.viewType (← Meta.inferType initial) | return none
      return some #[← declaration names name initial ty]
  | _ =>
      let mut names := names
      let mut e := initial
      let mut statements := #[]
      for name in state do
        let some ("bind", #[_, first, _, _, _, source, body]) := phraseApp? e | return none
        statements := statements.push (← declaration names name source first)
        names := name :: names
        e := body
      let some _ := closingValue? e | return none
      return some statements

/-- Print the statements of a `do` block, flattening the `bind` spine.
`mutable` are the variables a statement may reassign, and `closing` the state
of the loop body these statements are, if they are one. -/
partial def printStatements (names : List Name) (e : Expr) (mutable : List Name := [])
    (closing : Option (List Name) := none) : DelabM (Array (TSyntax `doElem)) := do
  return nameBindings names (← printStatementParts names e mutable closing #[])

partial def printStatementParts (names : List Name) (e : Expr) (mutable : List Name)
    (closing : Option (List Name)) (printed : Array (TSyntax `doElem)) :
    DelabM (Array (TSyntax `doElem)) := do
  if let some step ← gradedHead? e then
    return ← printStatementParts names step mutable closing printed
  if let some loop ← printLoop? names mutable e none then return printed ++ loop
  if let some loop ← printPlainLoop? names mutable e none then return printed ++ loop
  if let some state := closing then
    if let some value := closingValue? e then
      if let some statements ← printClosing? names state value then
        unless statements.isEmpty do return printed ++ statements
        let assigned := printed.foldl (fun seen item => Core.reassignedIn state item.raw seen) {}
        if let [name] := state.filter (!assigned.contains ·) then
          return printed.push (← `(doElem| $(mkIdent name):ident := $(mkIdent name):ident))
        if let some (target, rhs, true) := printed.back?.bind (Core.reassignment? ·.raw) then
          let action ← if taken names `pure then `((do return $(⟨rhs⟩):term))
            else `($(mkIdent `pure) $(⟨rhs⟩):term)
          return printed.pop.push (← `(doElem| $(⟨target⟩):ident ← $action:term))
        return printed
  match phraseApp? e with
  | some ("seq", #[_, first, _, _, source, body]) =>
      let name := binderName names body (anonymous := first.isConstOf ``Syntax.Type.Ty.unit)
      let action ← printBoundCode names source (acceptsDo := true)
      let statement ← `(doElem| let $(mkIdent name):ident ← $action:term)
      let rest := match phraseApp? body with
        | some ("atGrade", #[_, _, _, inner]) => inner
        | _ => body
      return ← printStatementParts (name :: names) rest mutable closing (printed.push statement)
  | some ("bind", #[_, first, _, _, _, source, body]) =>
      if let some loop ← printLoop? names mutable source (some body) closing then return printed ++ loop
      if let some loop ← printPlainLoop? names mutable source (some body) closing then return printed ++ loop
      if let some (statement, inner, rest) ← printTuple? names first source body then
        return ← printStatementParts inner rest mutable closing (printed.push statement)
      if let some (statement, inner, rest) ← printProjections? names source body then
        return ← printStatementParts inner rest mutable closing (printed.push statement)
      -- A reassignment prints as one when the name its target prints with
      -- reaches that binder and is mutable here.
      let reassigned? := (reassignsTarget? body).bind fun index => do
        let target ← names[index]?
        guard (mutable.contains target && names.idxOf? target == some index)
        return target
      let reassigns := reassigned?.isSome
      let mut chosen := reassigned?
      if mutableBinder body && !Marks.reassignment body then
        if let some hint := Marks.writtenBinder? body then
          if let some index := names.idxOf? hint then
            if mutable.contains hint && !(← mayMention (index + 1) body) then chosen := some hint
      let name := chosen.getD
        (binderName names body (anonymous := first.isConstOf ``Syntax.Type.Ty.unit))
      let computation? ← match phraseApp? source with
        | some ("ret", #[_, _, value]) => printRealComputation? names value
        | _ => pure none
      let isMutable := mutableBinder body
      let pending := name == `_ && !reassigns && !isMutable
      let name ← if pending then
        pure <| Name.num .anonymous (← withFreshMacroScope getCurrMacroScope)
      else pure name
      let statement ← match phraseApp? source, computation? with
        | some ("ret", #[_, _, expr]), none =>
            let value ← printVal names expr
            let ty ← spellType first
            if reassigns then `(doElem| $(mkIdent name):ident := $value)
            else if isMutable then `(doElem| let mut $(mkIdent name):ident : $ty := $value)
            else
              let named ← if inferredLet expr body then
                  `(doElem| let $(mkIdent name):ident := $value)
                else `(doElem| let $(mkIdent name):ident : $ty := $value)
              if pending then
                let bare ← `($(mkIdent `pure) $(← ascribeResult first expr value))
                pure (pendingBinding name (← `(doElem| $bare:term)) named)
              else pure named
        | _, _ =>
            let action ← match computation? with
              | some computation => pure computation
              | none => printBoundCode names source (acceptsDo := !reassigns && !isMutable)
            if reassigns then `(doElem| $(mkIdent name):ident ← $action:term)
            else if isMutable then `(doElem| let mut $(mkIdent name):ident ← $action:term)
            else
              let named ← bindStatement (mkIdent name) action
              if pending then pure (pendingBinding name (← actionStatement source action) named)
              else pure named
      let mutable := if isMutable then name :: mutable.erase name else mutable.erase name
      printStatementParts (name :: names) body mutable closing (printed.push statement)
  | some ("ret", #[_, ty, value]) =>
      if let some computation ← printRealComputation? names value then
        return printed.push (← `(doElem| $computation:term))
      let value ← ascribeResult ty value (← printVal names value)
      return printed.push (← `(doElem| return $value))
  | _ => return printed.push (← actionStatement e (← printCode names e (expected := false)))

/-- Print a call by the name it was written with, and its arguments where the
caller's binders now stand. -/
partial def printCall (names : List Name) (callee : Expr) (arguments : Array Expr) :
    DelabM Term := do
  let head ← if callee.isApp then
      withTheReader SubExpr (fun position => { position with expr := callee }) delabIndexed
    else delabPlain callee
  let values ← arguments.mapM (printVal names ·)
  let some (name, indices) := Core.appParts? head | return Syntax.mkApp head values
  return Syntax.mkApp ⟨name⟩ (indices.map (⟨·⟩) ++ values)

/-- `mem (k : τ) ↦ m` where the notation is in scope, and `mem fun` elsewhere. -/
partial def printMem (names : List Name) (key body : Expr) : DelabM Term := do
  let (pattern, inner, body) ← parameterPattern names key body
  let key ← spellType key
  let body ← printCode inner body (expected := false)
  if ← useMathematicalNotation then
    return mapsTo (← `($(mkIdent `mem) ($pattern:term : $key))) body
  `($(mkIdent `mem) fun ($pattern:term : $key) => $body)

/-- `mem rec f (k : τ) by rank ↦ m`. The body binds the key, then the table's
handle under its masked spelling `f?`: a masked read prints as `f? k`, and a
certified direct read as `f k`. -/
partial def printMemRec (names : List Name) (key rank body : Expr) : DelabM Term := do
  let keyName := binderName names body false
  let table := binderName (keyName :: names) (.bvar 0) false
  let keyType ← spellType key
  if let some (pattern, inner, tail) ← tupleBinders? (maskedName table :: names) key body then
    if let some (rankPattern, keys, formula) ← tupleBinders? [] key rank then
      if pattern.raw == rankPattern.raw then
        if let some parts := Expand.tupleParts? pattern then
          let fields : Array Term := parts.map (⟨·⟩)
          let rank ← printVal keys formula
          let body ← printCode inner tail (expected := false)
          return ← `(mem rec $(mkIdent table) (($fields,*) : $keyType) by $rank ↦ $body)
  let rank ← printVal [keyName] rank
  let body ← printCode (keyName :: maskedName table :: names) body (expected := false)
  return notationNode "memRecRank" #[mkAtom "mem", mkAtom "rec", mkIdent table, mkAtom "(",
    mkIdent keyName, mkAtom ":", keyType, mkAtom ")", mkAtom "by", rank, mkAtom "↦", body]

/-- Print a computation. -/
partial def printCode (names : List Name) (e : Expr) (expected := true) : DelabM Term := do
  if let some (callee, arguments) ← callShown? e then
    if Options.pp.church.inline.get (← getOptions) then
      return ← printCode names (← inlineCall e.consumeMData Core.depthLimit) expected
    return ← printCall names callee arguments
  if let some step ← gradedHead? e then return ← printCode names step expected
  if let (``Derived.List.collectM, #[_, item, _, _, items, step]) := e.consumeMData.getAppFnArgs then
    unless ← mayMention 1 step do
      let (pattern, inner, step) ← parameterPattern (`_ :: names) item step
      let items ← printVal names items
      let statements ← printStatements inner step
      let body ← statements.mapM fun statement => `(Parser.Term.doSeqItem| $statement:doElem)
      return ← `(collect $pattern:term in $items:term do $body*)
  -- Finite-key `mem` elaborates to a desugaring, not a `Phrase` constructor,
  -- so the printer reads it back by name before the constructor dispatch.
  if let (``Derived.Memo.FiniteKey.memo, #[key, _, _, _, body]) := e.consumeMData.getAppFnArgs then
    return ← printMem names key body
  if let some (surface, values) ← surfaceDrawCall? e.consumeMData then
    let printed ← values.mapM (printVal names)
    return ← `($(mkIdent surface) $printed*)
  -- Canonical retry builders print by name, before any generic fix unfolding.
  match e.consumeMData.getAppFnArgs with
  | (``Derived.Declared.Term.casesCode, #[_, children, fields, sort, _, _, tree, arms]) =>
      if let some step ← declaredCaseHead? fields e then return ← printCode names step expected
      let ty := mkApp3 (mkConst ``Syntax.Type.Ty.data) children fields sort
      if let some matched ← printDeclaredMatch? names ty tree arms
          (fun names body => printCode names body expected) then return matched
  | (``Derived.Retry.retry, #[_, _, attempt]) =>
      return ← `($(mkIdent `retry) $(← printCode names attempt expected))
  | (``Derived.RetryWithin.retryWithin, #[_, _, fuel, attempt]) =>
      return ← `($(mkIdent `retryWithin) $(← printVal names fuel) $(← printCode names attempt expected))
  | _ => pure ()
  if (foldParts? e).isSome then
    if let some statements ← printLoop? names [] e none then
      let items ← statements.mapM fun statement => `(Parser.Term.doSeqItem| $statement:doElem)
      return ← `(do $items*)
  if let some statements ← printPlainLoop? names [] e none then
    let items ← statements.mapM fun statement => `(Parser.Term.doSeqItem| $statement:doElem)
    return ← `(do $items*)
  match phraseApp? e with
  | some ("bind", _) | some ("seq", _) =>
      let statements ← printStatements names e
      let items ← statements.mapM fun statement => `(Parser.Term.doSeqItem| $statement:doElem)
      `(do $items*)
  | some ("ret", #[_, ty, value]) =>
      if let some computation ← printRealComputation? names value then return computation
      let shown ← printVal names value
      let result ← if expected then pure shown else ascribeResult ty value shown
      `($(mkIdent `pure) $result)
  | some ("score", #[_, weight]) => `($(mkIdent `score) $(← printVal names weight))
  | some ("normalizeOk", #[_, _, body]) =>
      `($(mkIdent `normalizeOk) $(← printCode names body expected))
  | some ("normalizeTotal", #[_, _, body]) =>
      `($(mkIdent `normalizeTotal) $(← printCode names body expected))
  | some ("promote", #[_, _, body]) => `($(mkIdent `promote) $(← printCode names body expected))
  | some ("fail", #[_, _]) => return mkIdent `fail
  | some ("lift", #[_, _, body]) => `($(mkIdent `lift) $(← printCode names body expected))
  | some ("prim", #[_, primitive, tuple]) =>
      match ← printArgs names tuple with
      | none => delabPlain e
      | some arguments =>
          let primitive ← delabPlain primitive
          if arguments.isEmpty then `($(mkIdent `prim) $primitive)
          else `($(mkIdent `prim) $primitive $arguments*)
  | some ("sumCases", #[_, left, _, _, _, scrutinee, onLeft, onRight]) =>
      printSumCases names left scrutinee onLeft onRight false expected
  | some ("superpose", #[_, index, _, _, body]) =>
      let name := binderName names body false
      let index ← spellType index
      let body ← printCode (name :: names) body (expected := false)
      if ← useMathematicalNotation then return bigOperator ``RePPL.bigSum "∑" name index body
      `($(mkIdent `superpose) fun ($(mkIdent name) : $index) => $body)
  | some ("mem", #[_, key, _, _, body]) => printMem names key body
  | some ("memRec", #[_, key, _, _, _, _, rank, body]) => printMemRec names key rank body
  | some ("vmap", #[_, _, argument, _, _, values, body]) =>
      let values ← printVal names values
      let (pattern, inner, body) ← parameterPattern names argument body
      let body ← printCode inner body (expected := false)
      if ← useMathematicalNotation then
        return ← `($(mkIdent `vmap) $values ($(mapsTo pattern body)))
      let argument ← spellType argument
      `($(mkIdent `vmap) $values fun ($pattern:term : $argument) => $body)
  | some ("force", #[_, _, _, value]) => `($(mkIdent `force) $(← printVal names value))
  | some ("fix", #[_, _, _, initial, body]) => printFix names initial body
  | some ("rankFix", #[_, _, _, _, _, _, rank, initial, body]) =>
      printRankFix names rank initial body
  | some ("foldM", #[_, elementTy, _, _, initial, step, ys]) =>
      let state := binderName names e false
      let element := binderName (state :: names) step false
      let fold ← unresolveNameGlobal ``Syntax.Core.Code.foldM (← getPPOption getPPFullNames)
        (filter := fun name => do
          return !names.any (·.isPrefixOf name) && (← resolveLocalName name).isNone)
      let initial ← printCode names initial expected
      let body ← printCode (element :: state :: names) step
      let ys ← printVal names ys
      let step ← match ← Core.typeTerm? elementTy with
        | some ty => `(fun $(mkIdent state) ($(mkIdent element) : $ty) => $body)
        | none => `(fun $(mkIdent state) $(mkIdent element) => $body)
      `($(mkIdent fold) $initial ($step) $ys)
  | some ("weaken", #[_, _, _, inner]) => printCode (names.drop 1) inner expected
  | some ("rename", #[_, _, inner, _, rename]) =>
      match Core.weakeningDepth? rename with
      | some depth => printCode (names.drop depth) inner expected
      | none => delabPlain e
  | _ => delabPlain e

/-- `fix` binds the state, then `again`, in its body. -/
partial def printFix (names : List Name) (initial body : Expr) : DelabM Term := do
  let state := binderName names body false
  let again := binderName (state :: names) (.bvar 0) false
  let initial ← printVal names initial
  let body ← printCode (state :: again :: names) body (expected := false)
  `($(mkIdent `fix) $initial fun $(mkIdent state) $(mkIdent again) => $body)

/-- `rankFix` prints its rank over the state binder and binds the state and
handle in its body. -/
partial def printRankFix (names : List Name) (rank initial body : Expr) : DelabM Term := do
  let state := binderName names body false
  let again := binderName (state :: names) (.bvar 0) false
  let rank ← printVal [state] rank
  let initial ← printVal names initial
  let body ← printCode (state :: again :: names) body (expected := false)
  `($(mkIdent ``Syntax.Core.Code.rankFix) _ (fun $(mkIdent state) => $rank) $initial
    (fun $(mkIdent state) $(mkIdent again) => $body))

/-- Print a primitive's argument tuple, first argument first. A tuple that is
not a literal chain has no argument list, and its `prim` prints plainly. -/
partial def printArgs (names : List Name) (e : Expr) : DelabM (Option (Array Term)) := do
  match phraseApp? e with
  | some ("argsNil", #[_]) => return some #[]
  | some ("argsCons", #[_, _, _, first, rest]) =>
      let some rest ← printArgs names rest | return none
      return some (#[← printVal names first] ++ rest)
  | _ => return none

end

end

/-- Invent names for a literal outer context, head first. Fails on an abstract one. -/
partial def outerNames (context : Expr) : DelabM (List Name) := do
  match (← Meta.whnfR context).getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, _, rest]) =>
      let rest ← outerNames rest
      return Name.mkSimple s!"x{rest.length}" :: rest
  | _ => failure

/-- Wrap a printed body in `ch%`, naming the declared context when it has one.
`names` runs head first, and `ch%` lists names outermost first. -/
def wrap (names : List Name) (body : Term) : DelabM Term := do
  if names.isEmpty then `(ch% $body)
  else
    let names ← names.reverse.toArray.mapM fun name => `(Core.chName| $(mkIdent name):ident)
    `(ch% $names,* ⊢ $body)

syntax returnLayout := "return" (ppHardSpace term)?
run_cmd modifyEnv (Parser.addSyntaxNodeKind · ``returnLayout)

@[formatter RePPL.Ch.Surface.Print.returnLayout] meta def formatReturnLayout : Formatter := do
  (← Formatter.interpretParserDescr' returnLayout)

open Lean.Syntax.MonadTraverser in
@[formatter RePPL.Ch.Surface.Core.chTerm] meta def formatChTerm : Formatter := do
  setCur <| (← getCur).rewriteBottomUp fun stx =>
    if stx.isOfKind ``Parser.Term.doReturn then stx.setKind ``returnLayout else stx
  (← Formatter.interpretParserDescr' Core.chTerm)

@[delab app.RePPL.Ch.Syntax.Core.Code.bind, delab app.RePPL.Ch.Surface.Derived.Declared.Term.casesCode,
  delab app.RePPL.Ch.Surface.Derived.Fold.seq, delab app.RePPL.Ch.Surface.Derived.Fold.unit,
  delab app.RePPL.Ch.Surface.Derived.List.collectM,
  delab app.RePPL.Ch.Syntax.Core.Code.normalizeOk,
  delab app.RePPL.Ch.Syntax.Core.Code.seq, delab app.RePPL.Ch.Syntax.Core.Code.atGrade,
  delab app.RePPL.Ch.Syntax.Core.Code.lift, delab app.RePPL.Ch.Syntax.Core.Code.score,
  delab app.RePPL.Ch.Syntax.Core.Code.ret, delab app.RePPL.Ch.Syntax.Core.Code.sumCases,
  delab app.RePPL.Ch.Syntax.Core.Code.superpose, delab app.RePPL.Ch.Surface.Derived.Memo.FiniteKey.memo,
  delab app.RePPL.Ch.Syntax.Core.Code.mem, delab app.RePPL.Ch.Syntax.Core.Code.memRec,
  delab app.RePPL.Ch.Syntax.Core.Code.vmap, delab app.RePPL.Ch.Syntax.Core.Code.force,
  delab app.RePPL.Ch.Syntax.Core.Code.prim,
  delab app.RePPL.Ch.Surface.Derived.Retry.retry, delab app.RePPL.Ch.Surface.Derived.RetryWithin.retryWithin,
  delab app.RePPL.Ch.Syntax.Core.Code.promote, delab app.RePPL.Ch.Syntax.Core.Code.fail,
  delab app.RePPL.Ch.Syntax.Core.Code.fix, delab app.RePPL.Ch.Syntax.Core.Code.rankFix,
  delab app.RePPL.Ch.Syntax.Core.Code.normalizeTotal,
  delab app.RePPL.Ch.Syntax.Core.Code.foldM, delab app.RePPL.Ch.Syntax.Core.Phrase.foldM,
  delab app.RePPL.Ch.Syntax.Core.Phrase.bind,
  delab app.RePPL.Ch.Syntax.Core.Phrase.lift, delab app.RePPL.Ch.Syntax.Core.Phrase.score,
  delab app.RePPL.Ch.Syntax.Core.Phrase.ret, delab app.RePPL.Ch.Syntax.Core.Phrase.sumCases,
  delab app.RePPL.Ch.Syntax.Core.Phrase.superpose, delab app.RePPL.Ch.Syntax.Core.Phrase.mem,
  delab app.RePPL.Ch.Syntax.Core.Phrase.memRec,
  delab app.RePPL.Ch.Syntax.Core.Phrase.vmap, delab app.RePPL.Ch.Syntax.Core.Phrase.force,
  delab app.RePPL.Ch.Syntax.Core.Phrase.prim, delab app.RePPL.Ch.Syntax.Core.Phrase.promote,
  delab app.RePPL.Ch.Syntax.Core.Phrase.fail, delab app.RePPL.Ch.Syntax.Core.Phrase.fix,
  delab app.RePPL.Ch.Syntax.Core.Phrase.rankFix,
  delab app.RePPL.Ch.Syntax.Core.Phrase.normalizeTotal]
meta def delabCode : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .code ..) ← Meta.withTransparency .default (Core.viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printCode names e)

/-- A family can have an index that no Church argument determines. Keep
the indices on the Lean application and let Lean print its ordinary data
and synthesize its instances. -/
@[delab app]
meta def delabFamily : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some name := e.getAppFn.constName? | failure
  guard (Registry.Provenance.chDeclaredAttribute.hasTag (← getEnv) name)
  delabIndexed

/-- A registered draw's application prints as the surface writes it. -/
@[delab app]
meta def delabSurfaceDraw : Delab := do
  unless (← surfaceDrawCall? (← getExpr)).isSome do failure
  delabCode

@[delab app.RePPL.Ch.Surface.Derived.Declared.Term.cases,
  delab app.RePPL.Ch.Syntax.Core.Val.literal, delab app.RePPL.Ch.Syntax.Core.Phrase.literal,
  delab app.RePPL.Ch.Syntax.Core.Val.rat, delab app.RePPL.Ch.Syntax.Core.Phrase.rat,
  delab app.RePPL.Ch.Syntax.Core.Val.ite, delab app.RePPL.Ch.Syntax.Core.Val.lt, delab app.RePPL.Ch.Syntax.Core.Val.add,
  delab app.RePPL.Ch.Syntax.Core.Val.mul, delab app.RePPL.Ch.Syntax.Core.Val.sub,
  delab app.RePPL.Ch.Syntax.Core.Val.neg,
  delab app.RePPL.Ch.Syntax.Core.Val.natToReal, delab app.RePPL.Ch.Syntax.Core.Val.natFloor,
  delab app.RePPL.Ch.Syntax.Core.Val.lgamma,
  delab app.RePPL.Ch.Syntax.Core.Val.sin, delab app.RePPL.Ch.Syntax.Core.Val.cos, delab app.RePPL.Ch.Syntax.Core.Val.atan,
  delab app.RePPL.Ch.Syntax.Core.Val.normalCdf, delab app.RePPL.Ch.Syntax.Core.Val.logNormalCdf,
  delab app.RePPL.Ch.Syntax.Core.Val.tanh, delab app.RePPL.Ch.Syntax.Core.Val.logistic,
  delab app.RePPL.Ch.Syntax.Core.Val.widen,
  delab app.RePPL.Ch.Syntax.Core.Val.clamp,
  delab app.RePPL.Ch.Syntax.Core.Val.classify,
  delab app.RePPL.Ch.Syntax.Core.Val.log1p, delab app.RePPL.Ch.Syntax.Core.Val.sqrt,
  delab app.RePPL.Ch.Syntax.Core.Val.div,
  delab app.RePPL.Ch.Syntax.Core.Val.reduce,
  delab app.RePPL.Ch.Syntax.Core.Val.mean,
  delab app.RePPL.Ch.Syntax.Core.Val.natEq, delab app.RePPL.Ch.Syntax.Core.Val.natAdd,
  delab app.RePPL.Ch.Syntax.Core.Val.natSub, delab app.RePPL.Ch.Syntax.Core.Val.natMul, delab app.RePPL.Ch.Syntax.Core.Val.natDiv, delab app.RePPL.Ch.Syntax.Core.Val.natMod, delab app.RePPL.Ch.Syntax.Core.Val.natLt, delab app.RePPL.Ch.Syntax.Core.Val.exp,
  delab app.RePPL.Ch.Syntax.Core.Val.pi, delab app.RePPL.Ch.Syntax.Core.Val.log,
  delab app.RePPL.Ch.Syntax.Core.Val.pair, delab app.RePPL.Ch.Syntax.Core.Val.atomEq,
  delab app.RePPL.Ch.Syntax.Core.Val.indexEq, delab app.RePPL.Ch.Syntax.Core.Val.indexArith, delab app.RePPL.Ch.Syntax.Core.Val.wrap, delab app.RePPL.Ch.Syntax.Core.Val.clampIndex,
  delab app.RePPL.Ch.Syntax.Core.Val.sumCases, delab app.RePPL.Ch.Syntax.Core.Val.lam,
  delab app.RePPL.Ch.Syntax.Core.Val.app, delab app.RePPL.Ch.Syntax.Core.Val.tabulate,
  delab app.RePPL.Ch.Syntax.Core.Val.tensorIndex, delab app.RePPL.Ch.Syntax.Core.Val.thunk,
  delab app.RePPL.Ch.Syntax.Core.Val.fst, delab app.RePPL.Ch.Syntax.Core.Val.snd,
  delab app.RePPL.Ch.Syntax.Core.Val.inl, delab app.RePPL.Ch.Syntax.Core.Val.inr,
  delab app.RePPL.Ch.Syntax.Core.Val.listNil, delab app.RePPL.Ch.Syntax.Core.Val.listCons,
  delab app.RePPL.Ch.Syntax.Core.Val.roll, delab app.RePPL.Ch.Syntax.Core.Val.unroll,
  delab app.RePPL.Ch.Syntax.Core.Val.listView, delab app.RePPL.Ch.Syntax.Core.Val.listFold,
  delab app.RePPL.Ch.Syntax.Core.Phrase.ite, delab app.RePPL.Ch.Syntax.Core.Phrase.lt, delab app.RePPL.Ch.Syntax.Core.Phrase.add,
  delab app.RePPL.Ch.Syntax.Core.Phrase.mul, delab app.RePPL.Ch.Syntax.Core.Phrase.sub,
  delab app.RePPL.Ch.Syntax.Core.Phrase.neg,
  delab app.RePPL.Ch.Syntax.Core.Phrase.natToReal, delab app.RePPL.Ch.Syntax.Core.Phrase.natFloor,
  delab app.RePPL.Ch.Syntax.Core.Phrase.lgamma,
  delab app.RePPL.Ch.Syntax.Core.Phrase.sin, delab app.RePPL.Ch.Syntax.Core.Phrase.cos, delab app.RePPL.Ch.Syntax.Core.Phrase.atan,
  delab app.RePPL.Ch.Syntax.Core.Phrase.normalCdf, delab app.RePPL.Ch.Syntax.Core.Phrase.logNormalCdf,
  delab app.RePPL.Ch.Syntax.Core.Phrase.tanh, delab app.RePPL.Ch.Syntax.Core.Phrase.logistic,
  delab app.RePPL.Ch.Syntax.Core.Phrase.widen,
  delab app.RePPL.Ch.Syntax.Core.Phrase.clamp,
  delab app.RePPL.Ch.Syntax.Core.Phrase.classify,
  delab app.RePPL.Ch.Syntax.Core.Phrase.log1p, delab app.RePPL.Ch.Syntax.Core.Phrase.sqrt,
  delab app.RePPL.Ch.Syntax.Core.Phrase.div,
  delab app.RePPL.Ch.Syntax.Core.Phrase.reduce,
  delab app.RePPL.Ch.Syntax.Core.Phrase.natEq, delab app.RePPL.Ch.Syntax.Core.Phrase.natAdd,
  delab app.RePPL.Ch.Syntax.Core.Phrase.natSub, delab app.RePPL.Ch.Syntax.Core.Phrase.natMul, delab app.RePPL.Ch.Syntax.Core.Phrase.natDiv, delab app.RePPL.Ch.Syntax.Core.Phrase.natMod, delab app.RePPL.Ch.Syntax.Core.Phrase.natLt, delab app.RePPL.Ch.Syntax.Core.Phrase.exp,
  delab app.RePPL.Ch.Syntax.Core.Phrase.log,
  delab app.RePPL.Ch.Syntax.Core.Phrase.pair, delab app.RePPL.Ch.Syntax.Core.Phrase.atomEq,
  delab app.RePPL.Ch.Syntax.Core.Phrase.indexEq, delab app.RePPL.Ch.Syntax.Core.Phrase.indexArith,
  delab app.RePPL.Ch.Syntax.Core.Phrase.valueSumCases, delab app.RePPL.Ch.Syntax.Core.Phrase.lam,
  delab app.RePPL.Ch.Syntax.Core.Phrase.app, delab app.RePPL.Ch.Syntax.Core.Phrase.tabulate,
  delab app.RePPL.Ch.Syntax.Core.Phrase.tensorIndex, delab app.RePPL.Ch.Syntax.Core.Phrase.thunk,
  delab app.RePPL.Ch.Syntax.Core.Phrase.projectFirst, delab app.RePPL.Ch.Syntax.Core.Phrase.projectSecond,
  delab app.RePPL.Ch.Syntax.Core.Phrase.inl, delab app.RePPL.Ch.Syntax.Core.Phrase.inr,
  delab app.RePPL.Ch.Syntax.Core.Phrase.listNil, delab app.RePPL.Ch.Syntax.Core.Phrase.listCons,
  delab app.RePPL.Ch.Syntax.Core.Phrase.listView, delab app.RePPL.Ch.Syntax.Core.Phrase.listFold,
  delab app.RePPL.Ch.Syntax.Core.Phrase.roll, delab app.RePPL.Ch.Syntax.Core.Phrase.unroll,
  delab app.RePPL.Ch.Syntax.Core.Phrase.fold,
  delab app.RePPL.Ch.Syntax.Core.Phrase.pi, delab app.RePPL.Ch.Syntax.Core.Phrase.nullary,
  delab app.RePPL.Ch.Syntax.Core.Phrase.unary, delab app.RePPL.Ch.Syntax.Core.Phrase.binary,
  delab app.RePPL.Ch.Syntax.Core.Phrase.dotGeneral, delab app.RePPL.Ch.Syntax.Core.Phrase.scatterAdd]
meta def delabVal : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .val _) ← Meta.withTransparency .default (Core.viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printVal names e)

/-- A call names the computation or the value it calls. -/
@[delab mdata.chCall]
meta def delabChCall : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  match ← Meta.withTransparency .default (Core.viewType (← Meta.inferType e)) with
  | some (context, .code ..) => wrap (← outerNames context) (← printCode (← outerNames context) e)
  | some (context, .val _) => wrap (← outerNames context) (← printVal (← outerNames context) e)
  | _ => failure

/-- The names a context prints over when its newest entries are a declaration's
parameters: each parameter's declared name, and the invented one where the
author wrote `_` or a newer parameter already has the name. Both lists run head
first. -/
def declaredNames (declared invented : List Name) : List Name :=
  let outer := invented.drop declared.length
  let chosen := (declared.zip invented).foldl (init := []) fun chosen (given, fallback) =>
    chosen ++ [if given == `_ || chosen.contains given || outer.contains given then fallback else given]
  chosen ++ outer

meta def delabNamedScope (key : Name) : Delab := whenPPOption getPPNotation do
  let .mdata data inner ← getExpr | failure
  let declared := (data.getName key).components.reverse
  let some (context, view) ← Meta.withTransparency .default (Core.viewType (← Meta.inferType inner))
    | failure
  let invented ← outerNames context
  guard (declared.length ≤ invented.length)
  let names := declaredNames declared invented
  match view with
  | .code .. => wrap names (← printCode names inner)
  | .val _ => wrap names (← printVal names inner)
  | _ => failure

/-- A program under a declaration's parameter mark prints over the names its
author gave the parameters, with invented names for any outer context beneath
them. A mark that names more parameters than the context has is not this
program's, and the program prints as it would unmarked. -/
@[delab mdata.chParameters]
meta def delabParameters : Delab := delabNamedScope Core.parameterKey

@[delab mdata.chScope]
meta def delabScope : Delab := delabNamedScope `chScope

/-- A fold the surface wrote prints as the loop it was written as. -/
@[delab mdata.chFold]
meta def delabFold : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .code ..) ← Meta.withTransparency .default (Core.viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printCode names e)

/-- A `bind` continuation carries its binder's name. A goal that has taken the
`bind` apart shows the name the program gave the variable, instead of an
invented one. -/
@[delab mdata.chBinder, delab mdata.chParameterName]
meta def delabBoundContinuation : Delab := whenPPOption getPPNotation do
  let .mdata data inner ← getExpr | failure
  guard (Marks.displayName? (.mdata data inner)).isSome
  let some (context, view) ← Meta.withTransparency .default (Core.viewType (← Meta.inferType inner))
    | failure
  let rest ← match (← Meta.whnfR context).getAppFnArgs with
    | (``List.cons, #[_, _, rest]) => outerNames rest
    | _ => failure
  let names := binderName rest (.mdata data inner) false :: rest
  match view with
  | .code .. => wrap names (← printCode names inner)
  | .val _ => wrap names (← printVal names inner)
  | _ => failure

/-- A context as a judgment spells it, outermost first: a list of glyph types,
or a tuple `(Γ, τ, …)` that extends a context `Γ` that is not a literal list.
The empty context is `none`, for the bare `⊢ τ`. -/
def contextTerm (context : Expr) : DelabM (Option Term) := do
  let (entries, tail) := ctxSpine (← instantiateMVars context)
  let entries ← entries.reverse.toArray.mapM (spellType ·)
  if tail.isAppOf ``List.nil then
    if entries.isEmpty then return none
    return some (← `([$entries,*]))
  let tail ← delabPlain tail
  if entries.isEmpty then return some tail
  return some (← `(($tail, $entries,*)))

/-- A judgment type prints as `Γ ⊢ τ`, `Γ ⊢ Prob τ`, or `Γ ⊢ Measure τ`. A
grade that is neither literal keeps the constructor spelling. -/
@[delab app.RePPL.Ch.Syntax.Core.Val, delab app.RePPL.Ch.Syntax.Core.Code, delab app.RePPL.Ch.Syntax.Core.Phrase]
meta def delabJudgment : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let arity := if e.isAppOf ``Syntax.Core.Code then 3 else 2
  guard (e.getAppNumArgs == arity)
  let some (context, view) ← Core.viewType e | failure
  let result ← match view with
    | .val ty => spellType ty
    | .code grade ty =>
      let computation ← match (← Meta.whnf grade).constName? with
        | some ``Syntax.Type.Grade.prob => pure `Prob
        | some ``Syntax.Type.Grade.sfin => pure `Measure
        | _ => failure
      `($(mkIdent computation) $(← spellType ty))
    | _ => failure
  match ← contextTerm context with
  | some context => `($context ⊢ $result)
  | none => `(⊢ $result)

/-- The arity of each `Ty` constructor. -/
def tyArity : List (Name × Nat) :=
  [(``Syntax.Type.Ty.unit, 0), (``Syntax.Type.Ty.bool, 0), (``Syntax.Type.Ty.nat, 0),
    (``Syntax.Type.Ty.atom, 0), (``Syntax.Type.Ty.real, 1), (``Syntax.Type.Ty.index, 1),
    (``Syntax.Type.Ty.product, 2), (``Syntax.Type.Ty.sum, 2), (``Syntax.Type.Ty.arrow, 2),
    (``Syntax.Type.Ty.tensor, 2), (``Syntax.Type.Ty.list, 1), (``Syntax.Type.Ty.thunk, 2)]

/-- A reified type prints as `ty% τ`, which reads it back. -/
@[delab app.RePPL.Ch.Syntax.Type.Ty.unit, delab app.RePPL.Ch.Syntax.Type.Ty.bool, delab app.RePPL.Ch.Syntax.Type.Ty.nat,
  delab app.RePPL.Ch.Syntax.Type.Ty.atom, delab app.RePPL.Ch.Syntax.Type.Ty.real,

   delab app.RePPL.Ch.Syntax.Type.Ty.index,
  delab app.RePPL.Ch.Syntax.Type.Ty.product, delab app.RePPL.Ch.Syntax.Type.Ty.sum, delab app.RePPL.Ch.Syntax.Type.Ty.arrow,
  delab app.RePPL.Ch.Syntax.Type.Ty.tensor, delab app.RePPL.Ch.Syntax.Type.Ty.list, delab app.RePPL.Ch.Syntax.Type.Ty.thunk]
meta def delabTy : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some constructor := e.getAppFn.constName? | failure
  guard ((tyArity.lookup constructor).any (· == e.getAppNumArgs))
  `(ty% $(← spellType e))

end RePPL.Ch.Surface.Print

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
