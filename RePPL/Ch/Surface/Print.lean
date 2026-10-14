import RePPL.Ch.Surface
import RePPL.Ch.Surface.Reflect
import RePPL.Ch.Arguments

/-! Print `Phrase` trees back in the surface notation.

Binder names come from the metadata `ch%` leaves on binding bodies,
and are invented where a tree was written by hand. A delaborator sits at the
metadata node itself, so a goal that has taken a `bind` apart still shows the
name the program gave the bound variable.

Every recursion here is over `Expr`. Nothing recurses over `Phrase`, so this
module adds no motive and no termination obligation.

A call to a parameterized computation or value prints as `name a₁ … aₙ`. The callee's
name comes from the `chCall` mark the elaborator leaves, and the arguments come
from the substitution under it, so the printed call reads back as the same
term. `pp.church.inline` prints the program the call stands for instead.
Reduction consumes the binder marks inside that program, so the inlined view
invents binder names.

A node this printer does not spell falls back to the plain Lean term, which the
elaborator reads back as a splice of that same term. The round trip therefore
holds for a tree that is only partly in the notation.

Types print in the glyphs `typeTerm` spells. A judgment type such as
`Val [.nat, .unitInterval] .bool` prints as `[𝕀, ℕ] ⊢ 𝔹`, outermost first, and
any other reified type prints as `ty% τ`. These read back wherever the surface
does.

A tree of the shape a notation form builds prints as that form: `x * x` as `x²`,
`if b < a then false else true` as `a ≤ b`, a reduction of a tabulation as
`∑ i : Fin s, e`, and so on. A form reads back only where the notation is
imported, so the printer contracts only there. Elsewhere the same tree prints in
the core surface. A form that drops a binder, such as a computation `if`, is
printed only when that binder is unused, and a part the check cannot read
counts as a use.

Importing this module registers its delaborators for the whole file. The
derivation trace imports it, so `import RePPL` prints Church programs and
judgments this way.

A computed program carries no view names such as `Code.bind`: `#eval` reflects
it through [`Reflect`](Reflect.lean) as `Phrase` constructors. So each view key
has its constructor's key beside it, and `#eval` prints in the notation too.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface

open Lean PrettyPrinter Delaborator SubExpr

/-- `Family.constructor args`, for the `Code`, `Val`, and `Phrase` spellings alike. -/
def phraseApp? (e : Expr) : Option (String × Array Expr) :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const (.str (.str (.str (.str .anonymous "RePPL") "Ch") family) constructor) _ =>
    if family == "Code" || family == "Val" || family == "Phrase" then
      some (constructor, e.getAppArgs)
    else none
  | _ => none

/-- A scalar operation read as the view that spells it: `Phrase.binary .realAdd
l r` reads as `("realAdd", #[context, l, r])`, as `Phrase.realAdd l r` does. The
operation, context and operands are read by binder name. -/
def operationApp? (e : Expr) : MetaM (Option (String × Array Expr)) := do
  for (constructor, operands) in
      [(``Phrase.binary, [`leftOperand, `rightOperand]), (``Phrase.unary, [`operand]),
        (``Phrase.nullary, [])] do
    let some arguments ← argumentsNamed? constructor e | continue
    let read (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
    let some op := read `op | return none
    let some context := read `context | return none
    let .const (.str _ name) _ := op.consumeMData.getAppFn | return none
    return some (name, (context :: operands.filterMap read).toArray)
  return none

/-- `phraseApp?`, with a scalar operation read as its view. -/
def phraseView? (e : Expr) : MetaM (Option (String × Array Expr)) := do
  if let some view ← operationApp? e then return some view
  return phraseApp? e

/-- The de Bruijn index a `Var` chain names. -/
partial def varIndex? (e : Expr) : Option Nat :=
  match e.consumeMData.getAppFnArgs with
  | (``Var.head, _) => some 0
  | (``Var.tail, #[_, _, _, inner]) => (· + 1) <$> varIndex? inner
  | _ => none

/-- Delaborate a subterm as the plain Lean term it is. -/
def delabPlain (e : Expr) : DelabM Term :=
  withTheReader SubExpr (fun position => { position with expr := e }) delab

/-- Print the program a Church call inlines, instead of the call itself. -/
register_option pp.church.inline : Bool := {
  defValue := false
  descr := "print the program a Church call inlines instead of `name a₁ … aₙ`"
}

/-- The values a call's substitution replaces its callee's parameters by, in
declaration order. The chain is the one `callSubstitution` builds. -/
partial def substitutionArguments? (substitution : Expr) (fuel : Nat) : Option (Array Expr) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match substitution.getAppFnArgs with
    | (``Substitution.comp, #[_, _, _, lifted, replacement]) =>
      match lifted.getAppFnArgs, replacement.getAppFnArgs with
      | (``Substitution.lift, #[_, _, _, inner]),
        (``Substitution.single, #[_, _, value]) =>
        (substitutionArguments? inner fuel).map (·.push value)
      | _, _ => none
    | _ => some #[]

/-- The callee and the argument values of a marked call. A binder's own mark
may sit above the call's, so the search reads through metadata that carries
another key. -/
partial def callMark? (e : Expr) (fuel : Nat := depthLimit) : Option (Name × Array Expr) :=
  match fuel, e with
  | 0, _ => none
  | fuel + 1, .mdata data inner =>
    match data.find callKey with
    | some (DataValue.ofName callee) => do
      let body := inner.consumeMData
      guard (body.getAppFn.isConstOf ``Phrase.subst)
      let arguments := body.getAppArgs
      guard (arguments.size == 5)
      let values ← substitutionArguments? arguments[4]! depthLimit
      return (callee, values)
    | _ => callMark? inner fuel
  | _, _ => none

/-- Reduce a variable to its chain of `head` and `tail`, which a renaming
leaves as an application. -/
partial def inlineVar (e : Expr) (fuel : Nat) : MetaM Expr := do
  match fuel with
  | 0 => return e
  | fuel + 1 =>
    let reduced ← Meta.whnf e
    match reduced.getAppFnArgs with
    | (``Var.tail, #[context, bound, other, inner]) =>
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
      if (← viewType ty).isSome then
        arguments := arguments.set! index (← inlineCall argument fuel)
      else if ty.isAppOf ``Var then
        arguments := arguments.set! index (← inlineVar argument fuel)
    return mkAppN function arguments

/-- The six value constructors that carry a Lean literal. A positive literal
carries one too, and prints as its value (`printVal`). -/
def literals : List String := ["bool", "nat", "real", "nnrat", "interval", "atom"]

/-- Name the binder a node introduces, preferring the metadata the elaborator
left and otherwise inventing one that no enclosing binder uses. A binder that
hoisting generates, such as `logarithm.1`, prints as its root `logarithm`, since
the check against `names` already keeps it from capturing a program variable. -/
def binderName (names : List Name) (body : Expr) (anonymous : Bool) : Name := Id.run do
  let hint := match body with
    | .mdata data _ => (data.getName binderKey).getRoot
    | _ => .anonymous
  if !hint.isAnonymous && hint != `_ && !names.contains hint then return hint
  if hint == `_ || (hint.isAnonymous && anonymous) then return `_
  -- At most `names.length` candidates can already occur in the context.
  for index in [:names.length + 1] do
    let candidate := Name.mkSimple s!"x{index}"
    if !names.contains candidate then return candidate
  return Name.mkSimple s!"x{names.length}"

/-- Whether the notation's forms are in scope here, so that a contracted form
reads back in the file that prints it. -/
def notationInScope : CoreM Bool :=
  return (← getEnv).contains `RePPL.Ch.Notation.squared

/-- A node of a notation form, by its syntax kind. The printer does not import
the notation, so it builds these nodes by kind rather than by quotation. -/
def notationNode (kind : String) (arguments : Array Syntax) : Term :=
  ⟨Syntax.node .none (Name.mkStr `RePPL.Ch.Notation kind) arguments⟩

/-- `k ↦ body`. -/
def mapsTo (binder body : Term) : Term := notationNode "mapsTo" #[binder, mkAtom "↦", body]

/-- A big-operator binder `glyph x : domain, body`. -/
def bigOperator (kind glyph : String) (index : Name) (domain body : Term) : Term :=
  notationNode kind #[mkAtom glyph, mkIdent index, mkNullNode #[mkAtom ":", domain],
    mkAtom ",", body]

/-- Whether a value is the Boolean literal `value`. -/
def isBool (value : Bool) (e : Expr) : Bool :=
  match phraseApp? e with
  | some ("bool", #[_, literal]) =>
    literal.consumeMData.isConstOf (if value then ``Bool.true else ``Bool.false)
  | _ => false

/-- Whether a value is the real literal `0`. -/
def isZero (e : Expr) : Bool :=
  match phraseApp? e with
  | some ("real", #[_, literal]) =>
    let literal := literal.consumeMData
    literal.isAppOfArity ``OfNat.ofNat 3 && literal.appFn!.appArg!.rawNatLit? == some 0
  | _ => false

/-- The conses above a context's tail, and that tail, read without unfolding. -/
partial def ctxSpine (context : Expr) (fuel : Nat := depthLimit) : List Expr × Expr :=
  match fuel, context.consumeMData.getAppFnArgs with
  | fuel + 1, (``List.cons, #[_, ty, rest]) =>
    let (entries, tail) := ctxSpine rest fuel
    (ty :: entries, tail)
  | _, _ => ([], context.consumeMData)

/-- Whether the variable `index` places out from the head of the context of the
phrase `e` may occur in `e`. A part this cannot read counts as an occurrence,
so `false` is exact. -/
partial def mayMention (index : Nat) (e : Expr) (fuel : Nat := depthLimit) : MetaM Bool := do
  match fuel with
  | 0 => return true
  | fuel + 1 =>
    let e ← instantiateMVars e
    let some (context, _) ← viewType (← Meta.inferType e) | return true
    if let some (_, arguments) := callMark? e then
      return ← arguments.anyM (mayMention index · fuel)
    if let some ("var", #[_, _, var]) := phraseApp? e then
      return (varIndex? var).all (· == index)
    let context ← Meta.whnfR context
    let (outer, tail) := ctxSpine context
    for argument in e.consumeMData.getAppArgs do
      match ← viewType (← Meta.inferType argument) with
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

/-- A fold the surface wrote: its mark, then the initial code, the step and the
list. -/
partial def foldParts? (e : Expr) : Option (Name × Expr × Expr × Expr) :=
  match e with
  | .mdata data inner =>
    match data.find foldKey with
    | some (DataValue.ofName mark) =>
      match inner.consumeMData.getAppFnArgs with
      | (``HigherOrder.foldM, #[_, _, _, _, initial, step, ys]) =>
        some (mark, initial, step, ys)
      | _ => none
    | _ => foldParts? inner
  | _ => none

/-- A fold's mark read back: whether the declarations before the loop are its
initial code, whether the elaborator lifted that code, the element's name, and
the state's variables. -/
def readFoldMark (mark : Name) : Option (Bool × Bool × Name × List Name) :=
  match mark.components.map (·.toString (escape := false)) with
  | mode :: lifted :: element :: state =>
    some (mode == "declared", lifted == "lifted", element.toName, state.map String.toName)
  | _ => none

/-- Whether a binding body's binder was declared `let mut` or reassigned. -/
def mutableBinder (body : Expr) : Bool :=
  match body with
  | .mdata data _ => data.getBool mutableKey
  | _ => false

/-- `name` where no binder in `names` takes it, and a fresh `xᵢ` otherwise. -/
def freshName (names : List Name) (name : Name) : Name := Id.run do
  if !names.contains name then return name
  for index in [:names.length + 1] do
    let candidate := Name.mkSimple s!"x{index}"
    if !names.contains candidate then return candidate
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
  | count + 1 => do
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

/-- The index of the binder a reassignment's binding body rebinds. -/
def reassignsTarget? (body : Expr) : Option Nat :=
  match body with
  | .mdata data _ =>
    match data.find reassignsKey with
    | some (DataValue.ofNat index) => some index
    | _ => none
  | _ => none

mutual

/-- Print a value. `names` names the context, innermost first. -/
partial def printVal (names : List Name) (e : Expr) : DelabM Term := do
  if let some (callee, arguments) := callMark? e then
    if pp.church.inline.get (← getOptions) then
      return ← printVal names (← inlineCall e.consumeMData depthLimit)
    return ← printCall names callee arguments
  match ← phraseView? e with
  | some ("var", #[_, _, var]) =>
    match (varIndex? var).bind (names[·]?) with
    | some name => if name == `_ then delabPlain e else return mkIdent name
    | none => delabPlain e
  | some ("unit", #[_]) => `(())
  | some ("listNil", #[_, _]) => `([])
  | some ("listCons", #[_, _, head, tail]) =>
    `($(← printVal names head) :: $(← printVal names tail))
  | some ("listView", #[_, _, values]) =>
    `($(mkIdent `listView) $(← printVal names values))
  | some ("listFold", #[_, _, _, step, initial, values]) =>
    `($(mkIdent `foldr) $(← printVal names step) $(← printVal names initial)
      $(← printVal names values))
  | some ("atomEq", #[_, left, right]) =>
    `($(← printVal names left) == $(← printVal names right))
  | some ("wrap", #[_, _, child]) => `($(mkIdent `wrap) $(← printVal names child))
  | some ("clamp", #[_, _, _, child]) => `($(mkIdent `clamp) $(← printVal names child))
  | some ("indexArith", #[_, _, _, op, left, right]) =>
    let left ← printVal names left
    let right ← printVal names right
    if op.isConstOf ``IndexArith.add then `($left + $right)
    else if op.isConstOf ``IndexArith.sub then `($left - $right)
    else failure
  | some ("indexEq", #[_, left, right]) =>
    `($(← printVal names left) == $(← printVal names right))
  | some ("natEq", #[_, left, right]) =>
    `($(← printVal names left) == $(← printVal names right))
  | some ("natAdd", #[_, left, right]) =>
    `($(← printVal names left) + $(← printVal names right))
  | some ("natSub", #[_, left, right]) =>
    `($(← printVal names left) - $(← printVal names right))
  | some ("natLt", #[_, left, right]) =>
    `($(← printVal names left) < $(← printVal names right))
  | some ("ite", #[_, _, cond, left, right]) =>
    if ← notationInScope then
      if let some form ← printOperator names cond left right then return form
    let cond ← printVal names cond
    let left ← printVal names left
    let right ← printVal names right
    `(if $cond then $left else $right)
  | some ("natToReal", #[_, child]) =>
    `($(mkIdent `toReal) $(← printVal names child))
  | some ("natFloor", #[_, child]) =>
    `($(mkIdent `natFloor) $(← printVal names child))
  | some ("lgamma", #[_, child]) =>
    `($(mkIdent `lgamma) $(← printVal names child))
  | some ("log1p", #[_, child]) =>
    `($(mkIdent `log1p) $(← printVal names child))
  | some ("sin", #[_, child]) =>
    `($(mkIdent `sin) $(← printVal names child))
  | some ("cos", #[_, child]) =>
    `($(mkIdent `cos) $(← printVal names child))
  | some ("atan", #[_, child]) =>
    `($(mkIdent `atan) $(← printVal names child))
  | some ("normalCdf", #[_, child]) =>
    `($(mkIdent `normalCdf) $(← printVal names child))
  | some ("logNormalCdf", #[_, child]) =>
    `($(mkIdent `logNormalCdf) $(← printVal names child))
  | some ("intervalToReal", #[_, child]) =>
    `($(mkIdent `toReal) $(← printVal names child))
  | some ("toNNReal", #[_, child]) =>
    `($(mkIdent `toNNReal) $(← printVal names child))
  | some ("nnrealToReal", #[_, child]) =>
    `($(mkIdent `toReal) $(← printVal names child))
  | some ("positiveToReal", #[_, child]) =>
    `($(mkIdent `toReal) $(← printVal names child))
  | some ("positiveToNNReal", #[_, child]) =>
    `($(mkIdent `toNNReal) $(← printVal names child))
  | some ("intervalToNNReal", #[_, child]) =>
    `(($(← printVal names child) : ℝ≥0))
  | some ("toPositive", #[_, child]) =>
    `($(mkIdent `toPositive?) $(← printVal names child))
  | some ("reduce", #[_, _, _, op, _, tensor]) =>
    let (name, kind, glyph) ← match op.consumeMData.getAppFnArgs with
      | (``Reduction.sum, _) => pure (`sum, "bigSum", "∑")
      | (``Reduction.prod, _) => pure (`product, "bigProduct", "∏")
      | (``Reduction.max, _) => pure (`maximum, "bigSupremum", "⨆")
      | (``Reduction.min, _) => pure (`minimum, "bigInfimum", "⨅")
      | _ => failure
    if ← notationInScope then
      if let some ("tabulate", #[_, shape, _, body]) := phraseApp? tensor then
        let index := binderName names body false
        let domain ← `($(mkIdent `Fin) $(← shapeTerm shape))
        return bigOperator kind glyph index domain (← printVal (index :: names) body)
    `($(mkIdent name) $(← printVal names tensor))
  | some ("mean", #[_, _, _, _, tensor]) =>
    `($(mkIdent `mean) $(← printVal names tensor))
  | some ("intervalLt", #[_, left, right]) =>
    `($(← printVal names left) < $(← printVal names right))
  | some ("realLt", #[_, left, right]) =>
    `($(← printVal names left) < $(← printVal names right))
  | some ("realAdd", #[_, left, right]) =>
    `($(← printVal names left) + $(← printVal names right))
  | some ("realMul", #[_, left, right]) => printProduct names left right
  | some ("realSub", #[_, left, right]) =>
    `($(← printVal names left) - $(← printVal names right))
  | some ("realDiv", #[_, left, right]) =>
    `($(← printVal names left) / $(← printVal names right))
  | some ("realNeg", #[_, child]) => `(-$(← printVal names child))
  | some ("nnrealAdd", #[_, left, right]) =>
    `($(← printVal names left) + $(← printVal names right))
  | some ("nnrealMul", #[_, left, right]) => printProduct names left right
  | some ("positiveAdd", #[_, left, right]) | some ("positiveAddNNReal", #[_, left, right]) =>
    `($(← printVal names left) + $(← printVal names right))
  | some ("positiveMul", #[_, left, right]) => printProduct names left right
  | some ("positiveDiv", #[_, left, right]) | some ("realDivPositive", #[_, left, right]) =>
    `($(← printVal names left) / $(← printVal names right))
  | some ("positiveSqrt", #[_, child]) => `($(mkIdent `sqrt) $(← printVal names child))
  | some ("expPositive", #[_, child]) => `($(mkIdent `exp) $(← printVal names child))
  | some ("logPositive", #[_, child]) => `($(mkIdent `log) $(← printVal names child))
  | some ("positivePi", #[_]) => return mkIdent `π
  | some ("pair", #[_, _, _, left, right]) =>
    `(($(← printVal names left), $(← printVal names right)))
  | some ("projectFirst", #[_, _, _, child]) => `($(← printVal names child).1)
  | some ("fst", #[_, _, _, child]) => `($(← printVal names child).1)
  | some ("projectSecond", #[_, _, _, child]) => `($(← printVal names child).2)
  | some ("snd", #[_, _, _, child]) => `($(← printVal names child).2)
  | some ("inl", #[_, left, _, child]) =>
    if (← notationInScope) && (← Meta.whnfR left).isConstOf ``Ty.unit then
      return mkIdent `none
    `($(mkIdent `inl) $(← printVal names child))
  | some ("inr", #[_, left, _, child]) =>
    if (← notationInScope) && (← Meta.whnfR left).isConstOf ``Ty.unit then
      return ← `($(mkIdent `some) $(← printVal names child))
    `($(mkIdent `inr) $(← printVal names child))
  | some ("valueSumCases", #[_, left, _, _, scrutinee, onLeft, onRight]) =>
    printSumCases names left scrutinee onLeft onRight (value := true)
  | some ("sumCases", #[_, left, _, _, scrutinee, onLeft, onRight]) =>
    printSumCases names left scrutinee onLeft onRight (value := true)
  | some ("lam", #[_, argument, _, body]) =>
    let name := binderName names body false
    let argument ← typeTerm argument
    let body ← printVal (name :: names) body
    `(fun ($(mkIdent name) : $argument) => $body)
  | some ("app", #[_, _, _, function, argument]) =>
    match phraseApp? function with
    | some ("lam", #[_, domain, _, body]) =>
      let name := binderName names body false
      let domain ← typeTerm domain
      let argument ← printVal names argument
      let body ← printVal (name :: names) body
      `(let $(mkIdent name):ident : $domain := $argument; $body)
    | _ => `($(← printVal names function) $(← printVal names argument))
  | some ("tabulate", #[_, shape, _, body]) =>
    let name := binderName names body false
    let domain ← `($(mkIdent `Fin) $(← shapeTerm shape))
    let body ← printVal (name :: names) body
    if ← notationInScope then
      return ← `(⟨$(mapsTo (← `(($(mkIdent name) : $domain))) body)⟩)
    `($(mkIdent `tabulate) fun ($(mkIdent name) : $domain) => $body)
  | some ("tensorIndex", #[_, _, _, tensor, index]) =>
    `($(← printVal names tensor)[$(← printVal names index)])
  | some ("literal", #[_, ty, form, value]) =>
    -- The same Lean carrier can have different Church tensor shapes. Keep the
    -- Church type when printing a literal inside an untyped expression, such
    -- as the tensor operand of an index operation.
    let value := value.consumeMData
    let churchType ← typeTerm ty
    if let (``Ty.index, #[shape]) := (← Meta.whnfR ty).getAppFnArgs then
      if value.isAppOfArity ``Prod.mk 4 &&
          value.appArg!.consumeMData.isConstOf ``Unit.unit then
        if let some extent ← rankOne? shape then
          let carrier ← delabPlain (mkApp (mkConst ``Fin) extent)
          let coordinate ← delabPlain value.appFn!.appArg!
          let leanValue ← `(show $carrier from $coordinate)
          return ← `(($leanValue : $churchType))
    let kind := mkApp2 (mkConst ``LiteralForm.kind) ty form
    let carrier ← delabPlain (← Meta.reduceAll (mkApp2 (mkConst ``LiteralType.Carrier) ty kind))
    let raw ← delabPlain value
    let leanValue ← `(show $carrier from $raw)
    `(($leanValue : $churchType))
  | some ("thunk", #[_, _, _, body]) =>
    `($(mkIdent `thunk) $(← printCode names body))
  | some ("weaken", #[_, _, _, inner]) => printVal (names.drop 1) inner
  | some ("rename", #[_, _, inner, _, rename]) =>
    match weakeningDepth? rename with
    | some depth => printVal (names.drop depth) inner
    | none => delabPlain e
  | some ("positive", #[_, literal]) =>
    -- A reflected positive literal is `positiveRat value proof`. Its value is
    -- the numeral the surface reads back at `ℝ>0`.
    if literal.consumeMData.isAppOfArity ``positiveRat 2 then
      delabPlain literal.consumeMData.appFn!.appArg!
    else delabPlain literal
  | some (constructor, #[_, literal]) =>
    if literals.contains constructor then delabPlain literal else delabPlain e
  | _ => delabPlain e

/-- `x * y`, or `x²` when the notation is in scope and both factors are one tree. -/
partial def printProduct (names : List Name) (left right : Expr) : DelabM Term := do
  if (← notationInScope) && left == right then
    return notationNode "squared" #[← printVal names left, mkAtom "²"]
  `($(← printVal names left) * $(← printVal names right))

/-- The operator a value `if` spells, when its shape is one a notation form
builds: `≤`, `min`, `max`, `|x|`, `¬`, `∧`, or `∨`. -/
partial def printOperator (names : List Name) (cond left right : Expr) :
    DelabM (Option Term) := do
  let comparison? := match ← phraseView? cond with
    | some ("realLt", #[_, first, second]) => some (first, second)
    | some ("intervalLt", #[_, first, second]) => some (first, second)
    | some ("natLt", #[_, first, second]) => some (first, second)
    | _ => none
  if let some (first, second) := comparison? then
    if isBool false left && isBool true right then
      return some (← `($(← printVal names second) ≤ $(← printVal names first)))
    if left == first && right == second then
      return some (← `($(mkIdent `min) $(← printVal names first) $(← printVal names second)))
    if left == second && right == first then
      return some (← `($(mkIdent `max) $(← printVal names first) $(← printVal names second)))
    if let some ("realNeg", #[_, negated]) := (← phraseView? left) then
      if negated == first && right == first && isZero second then
        return some (notationNode "absoluteValue" #[mkAtom "|", ← printVal names first, mkAtom "|"])
  if isBool false left && isBool true right then
    return some (← `(¬$(← printVal names cond)))
  if isBool false right then
    return some (← `($(← printVal names cond) ∧ $(← printVal names left)))
  if isBool true left then
    return some (← `($(← printVal names cond) ∨ $(← printVal names right)))
  return none

/-- Print a `match` on a sum, at either judgment. Over `Option τ`, whose left
binder the `none` branch leaves unused, it matches `none` and `some x`. -/
partial def printSumCases (names : List Name) (left scrutinee onLeft onRight : Expr)
    (value : Bool) : DelabM Term := do
  let print (names : List Name) (body : Expr) : DelabM Term :=
    if value then printVal names body else printCode names body
  let rightName := binderName names onRight false
  let rightBody ← print (rightName :: names) onRight
  if (← notationInScope) && (← Meta.whnfR left).isConstOf ``Ty.unit &&
      !(← mayMention 0 onLeft) then
    let scrutinee ← printVal names scrutinee
    let leftBody ← print (`_ :: names) onLeft
    return ← `(match $scrutinee:term with
      | $(mkIdent `none) => $leftBody
      | $(mkIdent `some) $(mkIdent rightName) => $rightBody)
  let scrutinee ← printVal names scrutinee
  let leftName := binderName names onLeft false
  let leftBody ← print (leftName :: names) onLeft
  `(match $scrutinee:term with
    | $(mkIdent `inl) $(mkIdent leftName) => $leftBody
    | $(mkIdent `inr) $(mkIdent rightName) => $rightBody)

/-- A computation `if`: a case on `if c then inl () else inr ()` whose branches
leave their unit binders unused. -/
partial def printBranch? (names : List Name) (scrutinee onTrue onFalse : Expr) :
    DelabM (Option Term) := do
  unless ← notationInScope do return none
  let some ("ite", #[_, _, cond, yes, no]) := phraseApp? scrutinee | return none
  let unitOf (e : Expr) (injection : String) : Bool :=
    match phraseApp? e with
    | some (constructor, #[_, _, _, payload]) =>
      constructor == injection && (phraseApp? payload).any (·.1 == "unit")
    | _ => false
  unless unitOf yes "inl" && unitOf no "inr" do return none
  if (← mayMention 0 onTrue) || (← mayMention 0 onFalse) then return none
  let cond ← printVal names cond
  let onTrue ← printCode (`_ :: names) onTrue
  let onFalse ← printCode (`_ :: names) onFalse
  return some (← `(if $cond then $onTrue else $onFalse))

/-- `let (x, y) ← m`: a bind whose continuation projects the pair into two
binders and never reads the pair again. Returns the statement and the rest. -/
partial def printPair? (names : List Name) (first source body : Expr) :
    DelabM (Option (TSyntax `doElem × List Name × Expr)) := do
  unless ← notationInScope do return none
  unless (← Meta.whnfR first).isAppOf ``Ty.product do return none
  let projection? (e : Expr) (index : Nat) (firstHalf : Bool) : Option Expr := do
    let some ("bind", #[_, _, _, _, _, bound, rest]) := phraseApp? e | none
    let some ("ret", #[_, _, projected]) := phraseApp? bound | none
    let some (constructor, #[_, _, _, pair]) := phraseApp? projected | none
    guard (if firstHalf then constructor == "fst" || constructor == "projectFirst"
      else constructor == "snd" || constructor == "projectSecond")
    let some ("var", #[_, _, var]) := phraseApp? pair | none
    guard (varIndex? var == some index)
    return rest
  let some second := projection? body 0 true | return none
  let some rest := projection? second 1 false | return none
  if ← mayMention 2 rest then return none
  let pairName := binderName names body false
  let leftName := binderName (pairName :: names) second false
  let rightName := binderName (leftName :: pairName :: names) rest false
  let (left, right) := (mkIdent leftName, mkIdent rightName)
  let statement ← match phraseApp? source with
    | some ("ret", #[_, _, value]) =>
      `(doElem| let ($left, $right) := $(← printVal names value))
    | _ =>
      let source ← printCode names source
      `(doElem| let ($left, $right) ← $source:term)
  return some (statement, rightName :: leftName :: pairName :: names, rest)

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

/-- A fold the surface wrote, read back as the loop it was written as: the
`let mut` declarations that are its initial code, `for`, and then `rest?`, the
body that reads the state the fold returns, or the state's return when the fold
ends the block. A fold whose parts do not have the shapes its mark names prints
plainly. -/
partial def printLoop? (names mutable : List Name) (e : Expr) (rest? : Option Expr) :
    DelabM (Option (Array (TSyntax `doElem))) := do
  let some (mark, initial, step, ys) := foldParts? e | return none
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
  let ys ← printVal names ys
  -- Declarations that are the initial code come before the list is read, so a
  -- list that reads their names would not read back as this fold.
  if declared && mentionsAny state ys then return none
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
    return some (statements ++ (← printStatements names rest (state ++ mutable)))

/-- The `let mut` declarations a fold's initial code was written as, one per
variable of its state. -/
partial def printDeclarations? (names state : List Name) (initial : Expr) :
    DelabM (Option (Array (TSyntax `doElem))) := do
  let declaration (names : List Name) (name : Name) (source : Expr) (ty : Expr) :
      DelabM (TSyntax `doElem) := do
    match phraseApp? source with
    | some ("ret", #[_, _, value]) =>
      `(doElem| let mut $(mkIdent name):ident : $(← typeTerm ty) := $(← printVal names value))
    | _ => `(doElem| let mut $(mkIdent name):ident ← $(← printCode names source):term)
  match state with
  | [name] =>
    let some (_, .code _ ty) ← viewType (← Meta.inferType initial) | return none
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
  if let some loop ← printLoop? names mutable e none then return loop
  if let some state := closing then
    if let some value := closingValue? e then
      if let some statements ← printClosing? names state value then return statements
  match phraseApp? e with
  | some ("bind", #[_, first, _, _, _, source, body]) =>
    if let some loop ← printLoop? names mutable source (some body) then return loop
    if let some (statement, inner, rest) ← printPair? names first source body then
      return #[statement] ++ (← printStatements inner rest mutable closing)
    -- A reassignment prints as one when the name its target prints with
    -- reaches that binder and is mutable here.
    let reassigned? := (reassignsTarget? body).bind fun index => do
      let target ← names[index]?
      guard (mutable.contains target && names.idxOf? target == some index)
      return target
    let reassigns := reassigned?.isSome
    let name := reassigned?.getD (binderName names body (anonymous := first.isConstOf ``Ty.unit))
    let statement ← match phraseApp? source with
      | some ("ret", #[_, _, value]) =>
        let value ← printVal names value
        let ty ← typeTerm first
        if reassigns then `(doElem| $(mkIdent name):ident := $value)
        else if mutableBinder body then `(doElem| let mut $(mkIdent name):ident : $ty := $value)
        else if name == `_ then
          let source ← `($(mkIdent `pure) $value)
          `(doElem| $source:term)
        else `(doElem| let $(mkIdent name):ident : $ty := $value)
      | _ =>
        let source ← printCode names source
        if reassigns then `(doElem| $(mkIdent name):ident ← $source:term)
        else if mutableBinder body then `(doElem| let mut $(mkIdent name):ident ← $source:term)
        else if name == `_ then `(doElem| $source:term)
        else `(doElem| let $(mkIdent name):ident ← $source:term)
    let mutable := if mutableBinder body then name :: mutable.erase name else mutable.erase name
    return #[statement] ++ (← printStatements (name :: names) body mutable closing)
  | some ("ret", #[_, _, value]) =>
    let value ← printVal names value
    return #[← `(doElem| return $value)]
  | _ => return #[← `(doElem| $(← printCode names e):term)]

/-- Print a call by the name it was written with, and its arguments where the
caller's binders now stand. -/
partial def printCall (names : List Name) (callee : Name) (arguments : Array Expr) :
    DelabM Term := do
  let head ← delabPlain (const callee)
  return Syntax.mkApp head (← arguments.mapM (printVal names ·))

/-- `mem (k : τ) ↦ m` where the notation is in scope, and `mem fun` elsewhere. -/
partial def printMem (names : List Name) (key body : Expr) : DelabM Term := do
  let name := binderName names body false
  let key ← typeTerm key
  let body ← printCode (name :: names) body
  if ← notationInScope then
    return mapsTo (← `($(mkIdent `mem) ($(mkIdent name) : $key))) body
  `($(mkIdent `mem) fun ($(mkIdent name) : $key) => $body)

/-- Print a computation. -/
partial def printCode (names : List Name) (e : Expr) : DelabM Term := do
  if let some (callee, arguments) := callMark? e then
    if pp.church.inline.get (← getOptions) then
      return ← printCode names (← inlineCall e.consumeMData depthLimit)
    return ← printCall names callee arguments
  -- Finite-key `mem` elaborates to a desugaring, not a `Phrase` constructor,
  -- so the printer reads it back by name before the constructor dispatch.
  if let (``FiniteKey.memo, #[key, _, _, _, body]) := e.consumeMData.getAppFnArgs then
    return ← printMem names key body
  if (foldParts? e).isSome then
    if let some statements ← printLoop? names [] e none then
      let items ← statements.mapM fun statement =>
        `(Parser.Term.doSeqItem| $statement:doElem)
      return ← `(do $items*)
  match phraseApp? e with
  | some ("bind", _) =>
    let statements ← printStatements names e
    let items ← statements.mapM fun statement =>
      `(Parser.Term.doSeqItem| $statement:doElem)
    `(do $items*)
  | some ("ret", #[_, _, value]) => `($(mkIdent `pure) $(← printVal names value))
  | some ("realFn", #[_, function, argument]) =>
    -- π is printed only at the operand the surface writes, so no term hides.
    if function.getAppFn.constName? == some ``RealFunction.pi then
      if isZero argument then return mkIdent `π
      failure
    let name ← match function.getAppFn.constName? with
      | some ``RealFunction.exp => pure `exp
      | some ``RealFunction.log => pure `log
      | some ``RealFunction.sqrt => pure `sqrt
      | _ => failure
    `($(mkIdent name) $(← printVal names argument))
  | some ("score", #[_, weight]) => `($(mkIdent `score) $(← printVal names weight))
  | some ("normalize", #[_, _, body]) => `($(mkIdent `normalize) $(← printCode names body))
  | some ("lift", #[_, _, body]) => `($(mkIdent `lift) $(← printCode names body))
  | some ("loop", #[_, _, attempt]) => `($(mkIdent `loop) $(← printCode names attempt))
  | some ("retry", #[_, _, attempt, count]) =>
    `($(mkIdent `retry) $(← delabPlain count) $(← printCode names attempt))
  | some ("prim", #[_, primitive, tuple]) =>
    match ← printArgs names tuple with
    | none => delabPlain e
    | some arguments =>
      let primitive ← delabPlain primitive
      if arguments.isEmpty then `($(mkIdent `prim) $primitive)
      else `($(mkIdent `prim) $primitive $arguments*)
  | some ("sumCases", #[_, left, _, _, _, scrutinee, onLeft, onRight]) =>
    if let some branch ← printBranch? names scrutinee onLeft onRight then return branch
    printSumCases names left scrutinee onLeft onRight (value := false)
  | some ("superpose", #[_, index, _, _, body]) =>
    let name := binderName names body false
    let index ← typeTerm index
    let body ← printCode (name :: names) body
    if ← notationInScope then return bigOperator "bigSum" "∑" name index body
    `($(mkIdent `superpose) fun ($(mkIdent name) : $index) => $body)
  | some ("mem", #[_, key, _, _, body]) => printMem names key body
  | some ("vmap", #[_, _, argument, _, _, values, body]) =>
    let name := binderName names body false
    let values ← printVal names values
    let argument ← typeTerm argument
    let body ← printCode (name :: names) body
    `($(mkIdent `vmap) $values fun ($(mkIdent name) : $argument) => $body)
  | some ("force", #[_, _, _, value]) =>
    `($(mkIdent `force) $(← printVal names value))
  | some ("recur", #[_, _, _, body]) => printRecur names body
  | some ("rec", #[_, _, _, body]) => printRecur names body
  | some ("weaken", #[_, _, _, inner]) => printCode (names.drop 1) inner
  | some ("rename", #[_, _, inner, _, rename]) =>
    match weakeningDepth? rename with
    | some depth => printCode (names.drop depth) inner
    | none => delabPlain e
  | _ => delabPlain e

/-- `recur` binds the thunk of its own body. -/
partial def printRecur (names : List Name) (body : Expr) : DelabM Term := do
  let name := binderName names body false
  let body ← printCode (name :: names) body
  `($(mkIdent `recur) fun $(mkIdent name) => $body)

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
    let names ← names.reverse.toArray.mapM fun name => `(chName| $(mkIdent name):ident)
    `(ch% $names,* ⊢ $body)

@[delab app.RePPL.Ch.Code.bind, delab app.RePPL.Ch.Code.normalize,
  delab app.RePPL.Ch.Code.lift, delab app.RePPL.Ch.Code.score,
  delab app.RePPL.Ch.Code.ret, delab app.RePPL.Ch.Code.sumCases,
  delab app.RePPL.Ch.Code.superpose, delab app.RePPL.Ch.FiniteKey.memo,
  delab app.RePPL.Ch.Code.mem,
  delab app.RePPL.Ch.Code.vmap, delab app.RePPL.Ch.Code.force,
  delab app.RePPL.Ch.Code.rec, delab app.RePPL.Ch.Code.realFn, delab app.RePPL.Ch.Code.prim,
  delab app.RePPL.Ch.Code.loop, delab app.RePPL.Ch.Code.retry,
  delab app.RePPL.Ch.Phrase.bind, delab app.RePPL.Ch.Phrase.normalize,
  delab app.RePPL.Ch.Phrase.lift, delab app.RePPL.Ch.Phrase.score,
  delab app.RePPL.Ch.Phrase.ret, delab app.RePPL.Ch.Phrase.sumCases,
  delab app.RePPL.Ch.Phrase.superpose, delab app.RePPL.Ch.Phrase.mem,
  delab app.RePPL.Ch.Phrase.vmap, delab app.RePPL.Ch.Phrase.force,
  delab app.RePPL.Ch.Phrase.recur, delab app.RePPL.Ch.Phrase.realFn,
  delab app.RePPL.Ch.Phrase.prim]
def delabCode : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .code ..) ← Meta.withTransparency .default (viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printCode names e)

@[delab app.RePPL.Ch.Val.ite, delab app.RePPL.Ch.Val.intervalLt,
  delab app.RePPL.Ch.Val.realLt, delab app.RePPL.Ch.Val.realAdd,
  delab app.RePPL.Ch.Val.realMul, delab app.RePPL.Ch.Val.realSub,
  delab app.RePPL.Ch.Val.realDiv, delab app.RePPL.Ch.Val.realNeg,
  delab app.RePPL.Ch.Val.natToReal, delab app.RePPL.Ch.Val.natFloor,
  delab app.RePPL.Ch.Val.lgamma, delab app.RePPL.Ch.Val.log1p,
  delab app.RePPL.Ch.Val.sin, delab app.RePPL.Ch.Val.cos, delab app.RePPL.Ch.Val.atan,
  delab app.RePPL.Ch.Val.normalCdf, delab app.RePPL.Ch.Val.logNormalCdf,
  delab app.RePPL.Ch.Val.intervalToReal,
  delab app.RePPL.Ch.Val.toNNReal, delab app.RePPL.Ch.Val.nnrealToReal,
  delab app.RePPL.Ch.Val.positiveToReal, delab app.RePPL.Ch.Val.positiveToNNReal,
  delab app.RePPL.Ch.Val.intervalToNNReal,
  delab app.RePPL.Ch.Val.toPositive,
  delab app.RePPL.Ch.Val.reduce,
  delab app.RePPL.Ch.Val.mean,
  delab app.RePPL.Ch.Val.nnrealAdd, delab app.RePPL.Ch.Val.nnrealMul,
  delab app.RePPL.Ch.Val.positiveAdd, delab app.RePPL.Ch.Val.positiveAddNNReal,
  delab app.RePPL.Ch.Val.positiveMul,
  delab app.RePPL.Ch.Val.positiveDiv, delab app.RePPL.Ch.Val.realDivPositive,
  delab app.RePPL.Ch.Val.natEq, delab app.RePPL.Ch.Val.natAdd,
  delab app.RePPL.Ch.Val.natSub, delab app.RePPL.Ch.Val.natLt,
  delab app.RePPL.Ch.Val.positiveSqrt, delab app.RePPL.Ch.Val.expPositive,
  delab app.RePPL.Ch.Val.positivePi, delab app.RePPL.Ch.Val.logPositive,
  delab app.RePPL.Ch.Val.pair, delab app.RePPL.Ch.Val.atomEq,
  delab app.RePPL.Ch.Val.indexEq, delab app.RePPL.Ch.Val.indexArith, delab app.RePPL.Ch.Val.wrap,
  delab app.RePPL.Ch.Val.clamp,
  delab app.RePPL.Ch.Val.sumCases, delab app.RePPL.Ch.Val.lam,
  delab app.RePPL.Ch.Val.app, delab app.RePPL.Ch.Val.tabulate,
  delab app.RePPL.Ch.Val.tensorIndex, delab app.RePPL.Ch.Val.thunk,
  delab app.RePPL.Ch.Val.fst, delab app.RePPL.Ch.Val.snd,
  delab app.RePPL.Ch.Val.inl, delab app.RePPL.Ch.Val.inr,
  delab app.RePPL.Ch.Val.listNil, delab app.RePPL.Ch.Val.listCons,
  delab app.RePPL.Ch.Val.listView, delab app.RePPL.Ch.Val.listFold,
  delab app.RePPL.Ch.Phrase.ite, delab app.RePPL.Ch.Phrase.intervalLt,
  delab app.RePPL.Ch.Phrase.realLt, delab app.RePPL.Ch.Phrase.realAdd,
  delab app.RePPL.Ch.Phrase.realMul, delab app.RePPL.Ch.Phrase.realSub,
  delab app.RePPL.Ch.Phrase.realDiv, delab app.RePPL.Ch.Phrase.realNeg,
  delab app.RePPL.Ch.Phrase.natToReal, delab app.RePPL.Ch.Phrase.natFloor,
  delab app.RePPL.Ch.Phrase.lgamma, delab app.RePPL.Ch.Phrase.log1p,
  delab app.RePPL.Ch.Phrase.sin, delab app.RePPL.Ch.Phrase.cos, delab app.RePPL.Ch.Phrase.atan,
  delab app.RePPL.Ch.Phrase.normalCdf, delab app.RePPL.Ch.Phrase.logNormalCdf,
  delab app.RePPL.Ch.Phrase.intervalToReal,
  delab app.RePPL.Ch.Phrase.toNNReal, delab app.RePPL.Ch.Phrase.nnrealToReal,
  delab app.RePPL.Ch.Phrase.positiveToReal, delab app.RePPL.Ch.Phrase.positiveToNNReal,
  delab app.RePPL.Ch.Phrase.intervalToNNReal,
  delab app.RePPL.Ch.Phrase.toPositive,
  delab app.RePPL.Ch.Phrase.reduce,
  delab app.RePPL.Ch.Phrase.nnrealAdd, delab app.RePPL.Ch.Phrase.nnrealMul,
  delab app.RePPL.Ch.Phrase.positiveAdd, delab app.RePPL.Ch.Phrase.positiveAddNNReal,
  delab app.RePPL.Ch.Phrase.positiveMul,
  delab app.RePPL.Ch.Phrase.positiveDiv, delab app.RePPL.Ch.Phrase.realDivPositive,
  delab app.RePPL.Ch.Phrase.natEq, delab app.RePPL.Ch.Phrase.natAdd,
  delab app.RePPL.Ch.Phrase.natSub, delab app.RePPL.Ch.Phrase.natLt,
  delab app.RePPL.Ch.Phrase.positiveSqrt, delab app.RePPL.Ch.Phrase.expPositive,
  delab app.RePPL.Ch.Phrase.logPositive,
  delab app.RePPL.Ch.Phrase.pair, delab app.RePPL.Ch.Phrase.atomEq,
  delab app.RePPL.Ch.Phrase.indexEq, delab app.RePPL.Ch.Phrase.indexArith,
  delab app.RePPL.Ch.Phrase.valueSumCases, delab app.RePPL.Ch.Phrase.lam,
  delab app.RePPL.Ch.Phrase.app, delab app.RePPL.Ch.Phrase.tabulate,
  delab app.RePPL.Ch.Phrase.tensorIndex, delab app.RePPL.Ch.Phrase.thunk,
  delab app.RePPL.Ch.Phrase.projectFirst, delab app.RePPL.Ch.Phrase.projectSecond,
  delab app.RePPL.Ch.Phrase.inl, delab app.RePPL.Ch.Phrase.inr,
  delab app.RePPL.Ch.Phrase.listNil, delab app.RePPL.Ch.Phrase.listCons,
  delab app.RePPL.Ch.Phrase.listView, delab app.RePPL.Ch.Phrase.listFold,
  delab app.RePPL.Ch.Phrase.positivePi, delab app.RePPL.Ch.Phrase.nullary,
  delab app.RePPL.Ch.Phrase.unary, delab app.RePPL.Ch.Phrase.binary]
def delabVal : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .val _) ← Meta.withTransparency .default (viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printVal names e)

/-- A call names the computation it calls. -/
@[delab mdata.chCall]
def delabChCall : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .code ..) ← Meta.withTransparency .default (viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printCode names e)

/-- A fold the surface wrote prints as the loop it was written as. -/
@[delab mdata.chFold]
def delabFold : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some (context, .code ..) ← Meta.withTransparency .default (viewType (← Meta.inferType e))
    | failure
  let names ← outerNames context
  wrap names (← printCode names e)

/-- A `bind` continuation carries its binder's name. A goal that has taken the
`bind` apart shows the name the program gave the variable, instead of an
invented one. -/
@[delab mdata.chBinder]
def delabBoundContinuation : Delab := whenPPOption getPPNotation do
  let .mdata data inner ← getExpr | failure
  let head := data.getName binderKey
  guard !head.isAnonymous
  let some (context, view) ← Meta.withTransparency .default (viewType (← Meta.inferType inner))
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
  let entries ← entries.reverse.toArray.mapM (typeTerm ·)
  if tail.isAppOf ``List.nil then
    if entries.isEmpty then return none
    return some (← `([$entries,*]))
  let tail ← delabPlain tail
  if entries.isEmpty then return some tail
  return some (← `(($tail, $entries,*)))

/-- A judgment type prints as `Γ ⊢ τ`, `Γ ⊢ Prob τ`, or `Γ ⊢ Measure τ`. A
grade that is neither literal keeps the constructor spelling. -/
@[delab app.RePPL.Ch.Val, delab app.RePPL.Ch.Code, delab app.RePPL.Ch.Phrase]
def delabJudgment : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let arity := if e.isAppOf ``Code then 3 else 2
  guard (e.getAppNumArgs == arity)
  let some (context, view) ← viewType e | failure
  let result ← match view with
    | .val ty => typeTerm ty
    | .code grade ty =>
      let computation ← match (← Meta.whnf grade).constName? with
        | some ``Grade.prob => pure `Prob
        | some ``Grade.sfin => pure `Measure
        | _ => failure
      `($(mkIdent computation) $(← typeTerm ty))
    | _ => failure
  match ← contextTerm context with
  | some context => `($context ⊢ $result)
  | none => `(⊢ $result)

/-- The arity of each `Ty` constructor. -/
def tyArity : List (Name × Nat) :=
  [(``Ty.unit, 0), (``Ty.bool, 0), (``Ty.nat, 0), (``Ty.atom, 0), (``Ty.real, 0),
   (``Ty.nnreal, 0), (``Ty.positive, 0), (``Ty.unitInterval, 0), (``Ty.index, 1), (``Ty.product, 2),
   (``Ty.sum, 2), (``Ty.arrow, 2), (``Ty.tensor, 2), (``Ty.list, 1), (``Ty.thunk, 2)]

/-- A reified type prints as `ty% τ`, which reads it back. -/
@[delab app.RePPL.Ch.Ty.unit, delab app.RePPL.Ch.Ty.bool, delab app.RePPL.Ch.Ty.nat,
  delab app.RePPL.Ch.Ty.atom, delab app.RePPL.Ch.Ty.real, delab app.RePPL.Ch.Ty.nnreal,
  delab app.RePPL.Ch.Ty.positive,
  delab app.RePPL.Ch.Ty.unitInterval, delab app.RePPL.Ch.Ty.index,
  delab app.RePPL.Ch.Ty.product, delab app.RePPL.Ch.Ty.sum, delab app.RePPL.Ch.Ty.arrow,
  delab app.RePPL.Ch.Ty.tensor, delab app.RePPL.Ch.Ty.list, delab app.RePPL.Ch.Ty.thunk]
def delabTy : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let some constructor := e.getAppFn.constName? | failure
  guard ((tyArity.lookup constructor).any (· == e.getAppNumArgs))
  `(ty% $(← typeTerm e))

end RePPL.Ch.Surface
