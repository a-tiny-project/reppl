import RePPL.Ch.Countable
import Lean
import RePPL.Ch.HigherOrder.Fold.Code
import RePPL.Ch.Index
import RePPL.Ch.Memo
import RePPL.Ch.Retry
import RePPL.Ch.Spelling
import RePPL.Ch.TypeNotation
import RePPL.Ch.Surface.Reflect

/-! A term elaborator that reads Lean's own `do` syntax and produces a plain
`Phrase` tree.

`ch% do …` reuses Lean's parser. Nothing here elaborates a monad: every `do`
element is reinterpreted as a λCh construct, named binders become de Bruijn
variables, and object-level types and grades are checked here so that a
mismatch is reported in λCh terms at the offending token.

The kernel checks the tree this builds, exactly as it checks a hand-written
one, so the elaborator adds nothing to the trusted base. The `rfl` canaries in
`Tests/Surface.lean` guard the correspondence construct by construct.

`ch def` declares a named program and registers its equation as a spelling
(`RePPL.Ch.Spelling`), so a `derive` rule match may take it once. A declaration
whose result is `Prob` or `Measure` and whose parameters are value binders
declares a computation in the context of those parameters, and applying it
inside another program substitutes the argument values for them. Every such
call carries its provenance:

* the outer `Expr.mdata` node holds the single key `chCall`, whose value is the
  callee's name;
* the inner node holds `chCallArity`, whose value is the number of arguments;
* beneath them sits `Phrase.subst body substitution`, which reduces to the
  callee's body with the arguments in place.

Both marks are transparent to the kernel and to `isDefEq`, so a call is the
program it denotes and nothing more. A consumer that matches Church terms
strips them with `Expr.consumeMData`. It may cut at the named callee's
registered summary instead of descending, and `whnf` exposes the head
constructor of the substituted body where it descends instead.

This module imports `Lean`, and library modules may import it and its notation,
`RePPL.Ch.Surface.Notation`. `RePPL.lean` reaches it through the polar
proposal and through the derivation trace, which imports the printer, so
`import RePPL` loads this elaborator and the printer. `RePPL.Axioms` audits
both. The printer lives in `RePPL.Ch.Surface.Print` and is imported only where
its delaborators are wanted.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface

open Lean Elab Term Meta

/-- The deepest λCh form the elaborator reads. Descent is bounded by this
constant rather than by Lean's recursion depth, so an over-deep program is
refused by name instead of by stack exhaustion. -/
def depthLimit : Nat := 64

/-- A named binder of the surface program. `ty` is an `Expr` of type `Ty`. -/
structure Binder where
  name : Name
  ty : Expr
  ref : Syntax
  /-- The mutable variable this binder holds a value of: the level of its
  `let mut`, which every reassignment keeps. -/
  slot : Option Nat := none
  deriving Inhabited

/-- What a loop body ends with: its state's variables and type, the fold's grade
while it is still open, and the hole its closing return leaves. -/
structure FoldTail where
  names : List Name
  /-- The slots of the state's variables, in the order of `names`. -/
  slots : List Nat
  stateTy : Expr
  grade : Expr
  hole : IO.Ref (Option (Expr × Expr))

/-- Named binders, innermost first, over an outer context (`Expr` of type `Ctx`). -/
structure Scope where
  binders : List Binder := []
  base : Expr
  depth : Nat := 0
  /-- The variables declared `let mut`, innermost first. -/
  mutable : List Name := []
  /-- Mutable variables of an enclosing block, which a nested computation reads
  but may not reassign. -/
  frozen : List Name := []
  /-- Whether these statements are a loop's body. -/
  loopBody : Bool := false
  /-- The return the loop body whose statements these are ends with. -/
  foldTail : Option FoldTail := none

/-- Metadata key under which a binding body remembers its binder's name. -/
def binderKey : Name := `chBinder

/-- Metadata key under which a binding body remembers that its binder was
declared `let mut` or reassigned, so the printer writes it back that way. -/
def mutableKey : Name := `chMutable

/-- Metadata key under which a reassignment's binding body remembers the index
of the binder it reassigns, so the printer writes it back as that variable's
reassignment. -/
def reassignsKey : Name := `chReassigns

/-- Metadata key under which a call remembers the computation it calls. Its
value is the callee's name. -/
def callKey : Name := `chCall

/-- Metadata key under which a call remembers how many arguments it passed.
Its value is that count. -/
def callArityKey : Name := `chCallArity

/-- Metadata key under which a parameterized computation remembers the names of
its parameters. Its value is one name whose components are those names, in
declaration order. -/
def parameterKey : Name := `chParameters

/-- `Lean.mkConst`, named apart from `Term.mkConst`. -/
def const (name : Name) (levels : List Level := []) : Expr := Lean.mkConst name levels

def tyConst : Expr := const ``RePPL.Ch.Ty
def gradeConst : Expr := const ``RePPL.Ch.Grade

/-! ## Printing λCh objects

Every diagnostic names types in the glyphs a λCh program spells them with:
`𝔹`, not `Ty.bool`, and a context outermost first, `[𝕀, ℕ]`, as a judgment
reads it. The printer spells types with the same `typeTerm`.
-/

/-- Print a grade. `Grade.join` is unfolded, because a derived grade is never
what the program wrote. -/
partial def ppGrade (grade : Expr) : MetaM MessageData := do
  let grade ← whnf (← instantiateMVars grade)
  match grade.getAppFnArgs with
  | (``Grade.prob, _) => return m!"prob"
  | (``Grade.sfin, _) => return m!"sfin"
  | _ => return m!"{grade}"

/-- A tensor shape as a list literal of extents, or as Lean prints it. -/
partial def shapeTerm (shape : Expr) : MetaM Term := do
  let rec extents (shape : Expr) (fuel : Nat) : MetaM (Option (Array Nat)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      match (← whnfR (← instantiateMVars shape)).getAppFnArgs with
      | (``List.nil, _) => return some #[]
      | (``List.cons, #[_, extent, rest]) =>
        let some extent := (← instantiateMVars extent).rawNatLit? <|>
            (← instantiateMVars extent).nat? | return none
        return (← extents rest fuel).map (#[extent] ++ ·)
      | _ => return none
  match ← extents shape depthLimit with
  | some extents =>
    let extents := extents.map fun extent => (Syntax.mkNumLit (toString extent) : Term)
    `([$extents,*])
  | none => PrettyPrinter.delab shape

/-- The glyph spelling of a reified type, which `typeSyntax` reads back as the
same type. A part that is not a constructor, such as a variable, is spelled as
Lean prints it, and reads back as an escape. -/
partial def typeTerm (ty : Expr) (fuel : Nat := depthLimit) : MetaM Term := do
  let ty ← whnfR (← instantiateMVars ty)
  match fuel with
  | 0 => PrettyPrinter.delab ty
  | fuel + 1 =>
    match ty.getAppFnArgs with
    | (``Ty.unit, _) => return mkIdent `Unit
    | (``Ty.bool, _) => return mkIdent `𝔹
    | (``Ty.nat, _) => return mkIdent `ℕ
    | (``Ty.atom, _) => return mkIdent `String
    | (``Ty.real, _) => return mkIdent `ℝ
    | (``Ty.nnreal, _) => `(ℝ≥0)
    | (``Ty.positive, _) => `(ℝ>0)
    | (``Ty.unitInterval, _) => return mkIdent `𝕀
    | (``Ty.list, #[element]) => `($(mkIdent `List) $(← typeTerm element fuel))
    | (``Ty.index, #[shape]) => `($(mkIdent `Fin) $(← shapeTerm shape))
    | (``Ty.tensor, #[shape, element]) => `($(← typeTerm element fuel) ^ $(← shapeTerm shape))
    | (``Ty.product, #[left, right]) => `($(← typeTerm left fuel) × $(← typeTerm right fuel))
    | (``Ty.arrow, #[left, right]) => `($(← typeTerm left fuel) → $(← typeTerm right fuel))
    | (``Ty.sum, #[left, right]) =>
      if (← whnfR left).isConstOf ``Ty.unit then
        `($(mkIdent `Option) $(← typeTerm right fuel))
      else `($(← typeTerm left fuel) ⊕ $(← typeTerm right fuel))
    | (``Ty.thunk, #[grade, result]) =>
      let computation ← match (← whnf grade).constName? with
        | some ``Grade.prob => pure `Prob
        | some ``Grade.sfin => pure `Measure
        | _ => return ← PrettyPrinter.delab ty
      `($(mkIdent `Thunk) ($(mkIdent computation) $(← typeTerm result fuel)))
    | _ => PrettyPrinter.delab ty

/-- Print a reified type in the glyphs. -/
def ppTy (ty : Expr) : MetaM MessageData := do
  return m!"{← PrettyPrinter.ppTerm (← typeTerm ty)}"

/-- The entries of a context, head first. A context that is not a literal list,
or one longer than `depthLimit`, has none. -/
partial def ctxEntries? (context : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (List Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    match (← whnfR (← instantiateMVars context)).getAppFnArgs with
    | (``List.nil, _) => return some []
    | (``List.cons, #[_, ty, rest]) =>
      let some rest ← ctxEntries? rest fuel | return none
      return some (ty :: rest)
    | _ => return none

/-- Print a context as a judgment spells it, outermost first. -/
def ppCtx (context : Expr) : MetaM MessageData := do
  match ← ctxEntries? context with
  | some entries =>
    return m!"[{MessageData.joinSep (← entries.reverse.mapM (ppTy ·)) ", "}]"
  | none => return m!"{context}"

/-- Read Church type spellings without adding aliases to Lean's type universe.
`RePPL.Ch.TypeNotation` owns the reader, so a judgment type and a binder
annotation read the same glyphs. Existing expressions of type `Ty` remain
available as escapes. -/
def typeSyntax (stx : Syntax) (fuel : Nat := depthLimit) : MacroM Term :=
  TypeNotation.typeSyntax stx fuel

def elabValueType (annotation : Syntax) : TermElabM Expr := do
  elabTermEnsuringType (← liftMacroM (typeSyntax annotation)) (some tyConst)

/-! ## Contexts and variables -/

def consCtx (ty rest : Expr) : Expr :=
  mkApp3 (const ``List.cons [Level.zero]) tyConst ty rest

def ctxOf (binders : List Binder) (base : Expr) : Expr :=
  binders.foldr (fun binder rest => consCtx binder.ty rest) base

def Scope.ctx (scope : Scope) : Expr := ctxOf scope.binders scope.base

/-- `π` names the constant, and the notation's hoist reads it by name, so no
binder may take it. -/
def refuseReserved (name : Name) (ref : Syntax) : TermElabM Unit := do
  if name.eraseMacroScopes == `π then
    throwErrorAt ref "`π` is the constant π (`Code.realFn .pi`), so it cannot name a binder. \
      Choose another name."

/-- Bind a name. A binder that is not declared `let mut` shadows a mutable
variable of the same name, which is then no longer mutable. -/
def Scope.push (scope : Scope) (name : Name) (ty : Expr) (ref : Syntax) (mutable : Bool := false)
    (slot : Option Nat := none) : TermElabM Scope := do
  refuseReserved name ref
  let name := name.eraseMacroScopes
  let others := scope.mutable.erase name
  return { scope with
    binders := { name, ty, ref, slot } :: scope.binders
    mutable := if mutable then name :: others else others
    frozen := scope.frozen.erase name }

/-- The index of the innermost binder that holds a value of `slot`. -/
def Scope.slotIndex? (scope : Scope) (slot : Nat) : Option Nat :=
  scope.binders.findIdx? (·.slot == some slot)

/-- The scope of a computation nested in a statement: it reads the block's
mutable variables, may not reassign them, and is no loop's body. -/
def Scope.nested (scope : Scope) : Scope :=
  { scope with frozen := scope.mutable, loopBody := false, foldTail := none }

/-- Enter one λCh form. The depth bound is `depthLimit`. -/
def Scope.descend (scope : Scope) (ref : Syntax) : TermElabM Scope := do
  if scope.depth ≥ depthLimit then
    throwErrorAt ref "this program nests {depthLimit} λCh forms deep, which is the \
      limit `RePPL.Ch.Surface.depthLimit` sets. Name a subprogram and splice it."
  return { scope with depth := scope.depth + 1 }

def Scope.describe (scope : Scope) : MetaM MessageData := do
  let named := scope.binders.filter (·.name != `_)
  if named.isEmpty then return m!"no λCh variable is in scope here"
  let entries ← named.mapM fun binder => do return m!"{binder.name} : {← ppTy binder.ty}"
  return m!"in scope: {MessageData.joinSep entries ", "}"

/-- The de Bruijn variable for the binder at `index`, with every implicit spelled. -/
def mkVar (scope : Scope) (index : Nat) : MetaM (Expr × Expr) := do
  let binder := scope.binders[index]!
  let below := ctxOf (scope.binders.drop (index + 1)) scope.base
  let mut var := mkApp2 (const ``Var.head) below binder.ty
  let mut context := consCtx binder.ty below
  for outer in (scope.binders.take index).reverse do
    var := mkApp4 (const ``Var.tail) context binder.ty outer.ty var
    context := consCtx outer.ty context
  return (← mkAppM ``Val.var #[var], binder.ty)

inductive View where
  | val (ty : Expr)
  | code (grade ty : Expr)
  | args (types : Expr)
  | other

/-- Read `Phrase context judgment` off a Lean type. -/
def viewType (type : Expr) : MetaM (Option (Expr × View)) := do
  let type ← whnfR (← instantiateMVars type)
  match type.getAppFnArgs with
  | (``Phrase, #[context, judgment]) =>
    let judgment ← whnfR judgment
    match judgment.getAppFnArgs with
    | (``Judgment.val, #[ty]) => return some (context, .val ty)
    | (``Judgment.code, #[grade, ty]) => return some (context, .code grade ty)
    | (``Judgment.args, #[types]) => return some (context, .args types)
    | _ => return some (context, .other)
  | _ => return none

def mkCodeType (context grade ty : Expr) : Expr :=
  mkApp2 (const ``Phrase) context (mkApp2 (const ``Judgment.code) grade ty)

def freshTy : MetaM Expr := mkFreshExprMVar (some tyConst)
def freshGrade : MetaM Expr := mkFreshExprMVar (some gradeConst)

/-- Move a spliced phrase from an outer part of the scope to the whole scope.
Every binder crossed joins one renaming, as an open call reads its callee, so a
reduction renames each of the phrase's variables once rather than once per
binder. A single binder stays `Phrase.weaken`. -/
def weakenInto (scope : Scope) (ref : Syntax) (phrase context : Expr) : MetaM Expr := do
  if ← isDefEq context scope.ctx then return phrase
  for dropped in [1:scope.binders.length + 1] do
    if ← isDefEq context (ctxOf (scope.binders.drop dropped) scope.base) then
      let mut rename : Option Expr := none
      let mut target := context
      for binder in (scope.binders.take dropped).reverse do
        rename := some (← match rename with
          | none => mkAppOptM ``Renaming.weaken #[target, binder.ty]
          | some inner => mkAppOptM ``Renaming.skip #[context, target, binder.ty, inner])
        target := consCtx binder.ty target
      let some built := rename | return phrase
      if built.isAppOfArity ``Renaming.weaken 2 then
        return ← mkAppM ``Phrase.weaken #[built.appArg!, phrase]
      return ← mkAppM ``Phrase.rename #[phrase, built]
  throwErrorAt ref "this phrase lives in context {← ppCtx context}, which is not an outer \
    part of the context here, {← ppCtx scope.ctx}"

/-- The number of binders a renaming `weakenInto` builds moves a phrase beneath:
`Renaming.weaken` under `n - 1` skips, read through eta. Any other renaming has
no depth. -/
partial def weakeningDepth? (rename : Expr) : Option Nat :=
  let rename := rename.consumeMData.eta
  if rename.isAppOfArity ``Renaming.weaken 2 then some 1
  else if rename.isAppOfArity ``Renaming.skip 4 then
    (weakeningDepth? rename.appArg!).map (· + 1)
  else none

/-! ## Calls to parameterized computations

A parameterized computation lives in the context of its parameters, innermost
last. A call replaces every parameter at once, through the hygienic
substitution of `RePPL.Ch.Substitution`, and leaves the result where the caller
stands. The substitution is built from the empty one by consing an argument
under each parameter, so nothing here repeats what `Phrase.subst` already does.
-/

/-- The one substitution out of the empty context. `Var [] ty` is uninhabited,
so the map has no case, and every call's substitution extends this one. It
belongs beside the other combinators of `RePPL.Ch.Substitution`; it is declared
here because this elaborator owns nothing in that module. Naming it keeps every
call's substitution the same tree, which a syntactic matcher relies on. -/
def closedSubstitution {target : Ctx} : Substitution [] target := fun parameter =>
  nomatch parameter

/-- The closed substitution has no variable to send anywhere, so it admits. -/
theorem closedSubstitution_admits {target : Ctx} :
    Substitution.Admits (closedSubstitution (target := target)) := by
  intro ty boundVar
  nomatch boundVar

/-- The empty context, as a reified `Ctx`. -/
def nilCtx : Expr := mkApp (const ``List.nil [Level.zero]) tyConst

/-- Replace a callee's parameters by a call's argument values. `parameters`
lists the callee's context head first, so its last entry is the first
parameter, and `arguments` runs in that declaration order. -/
def callSubstitution (target : Expr) (parameters : List Expr) (arguments : Array Expr) :
    MetaM Expr := do
  let mut substitution ← mkAppOptM ``closedSubstitution #[some target]
  let mut source := nilCtx
  for index in [0:arguments.size] do
    let bound := parameters[parameters.length - 1 - index]!
    let lifted ← mkAppOptM ``Substitution.lift
      #[some source, some target, some bound, some substitution]
    let replacement ← mkAppM ``Substitution.single #[arguments[index]!]
    substitution ← mkAppOptM ``Substitution.comp
      #[some (consCtx bound source), some (consCtx bound target), some target,
        some lifted, some replacement]
    source := consCtx bound source
  return substitution

/-- The parameter names `ch def` recorded on a parameterized computation. A
callee declared some other way has none. -/
def parameterNames? (callee : Expr) : MetaM (Option (List Name)) := do
  let some name := callee.getAppFn.constName? | return none
  let some info := (← getEnv).find? name | return none
  let some value := info.value? | return none
  let rec peel (value : Expr) (fuel : Nat) : Option Name :=
    match fuel, value with
    | 0, _ => none
    | fuel + 1, .mdata data inner =>
      match data.find parameterKey with
      | some (DataValue.ofName names) => some names
      | _ => peel inner fuel
    | _, _ => none
  match peel value depthLimit with
  | some names => return some names.components
  | none => return none

/-- Name one parameter for a diagnostic: the name the declaration gave it, and
otherwise its position and type. -/
def describeParameter (parameters : List Expr) (names : Option (List Name)) (index : Nat) :
    MetaM MessageData := do
  let ty ← ppTy parameters[parameters.length - 1 - index]!
  match names.bind (fun names => names[index]?) with
  | some name => return m!"`{name} : {ty}`"
  | none => return m!"the parameter at position {index + 1}, of type `{ty}`"

/-! ## Literals and syntactic evidence -/

/-- The Lean type whose terms are literals at an object type. -/
def literalType? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR ty).getAppFnArgs with
  | (``Ty.bool, _) => return some (const ``Bool)
  | (``Ty.nat, _) => return some (const ``Nat)
  | (``Ty.real, _) => return some (const ``Rat)
  | (``Ty.nnreal, _) => return some (const ``Problib.Probability.NNRat)
  | (``Ty.positive, _) => return some (const ``PosRat)
  | (``Ty.unitInterval, _) => return some (const ``IntervalLiteral)
  | (``Ty.atom, _) => return some (const ``String)
  | _ => return none

def literalInjections : List (Name × Name) :=
  [(``Bool, ``Val.bool), (``Nat, ``Val.nat), (``Rat, ``Val.real),
   (``Problib.Probability.NNRat, ``Val.nnrat), (``IntervalLiteral, ``Val.interval),
   (``String, ``Val.atom)]

/-- The `LiteralType` of an object type whose values Lean data can supply as
tensor entries, or `none`. -/
partial def literalTypeOf? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Ty.bool, _) => return some (const ``LiteralType.bool)
  | (``Ty.nat, _) => return some (const ``LiteralType.nat)
  | (``Ty.real, _) => return some (const ``LiteralType.real)
  | (``Ty.nnreal, _) => return some (const ``LiteralType.nnreal)
  | (``Ty.positive, _) => return some (const ``LiteralType.positive)
  | (``Ty.unitInterval, _) => return some (const ``LiteralType.unitInterval)
  | (``Ty.index, #[shape]) => return some (mkApp (const ``LiteralType.index) shape)
  | (``Ty.product, #[left, right]) =>
    let some left ← literalTypeOf? left | return none
    let some right ← literalTypeOf? right | return none
    return some (← mkAppM ``LiteralType.product #[left, right])
  | (``Ty.tensor, #[shape, element]) =>
    let some element ← literalTypeOf? element | return none
    return some (← mkAppM ``LiteralType.tensor #[shape, element])
  | _ => return none

/-- The `LiteralType` whose carrier is the Lean type `type`, or `none`. A
function whose leading arguments are `Fin` indices is a tensor over all of
them, so `Fin h → Fin w → Rat` reads as `ℝ^[h, w]`. -/
partial def literalTypeOfLean? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← instantiateMVars type)
  for (leanType, kind) in [(``Bool, ``LiteralType.bool), (``Nat, ``LiteralType.nat),
      (``Rat, ``LiteralType.real), (``Problib.Probability.NNRat, ``LiteralType.nnreal),
      (``IntervalLiteral, ``LiteralType.unitInterval)] do
    if type.isConstOf leanType then return some (const kind)
  if ← withReducible (isDefEq type (const ``PosRat)) then
    return some (const ``LiteralType.positive)
  match type.getAppFnArgs with
  | (``Shape.Index, #[shape]) => return some (mkApp (const ``LiteralType.index) shape)
  | (``Prod, #[left, right]) =>
    let some left ← literalTypeOfLean? left | return none
    let some right ← literalTypeOfLean? right | return none
    return some (← mkAppM ``LiteralType.product #[left, right])
  | _ =>
    let mut extents : Array Expr := #[]
    let mut entry := type
    while entry.isArrow do
      let (``Fin, #[extent]) := (← whnfR entry.bindingDomain!).getAppFnArgs | break
      extents := extents.push extent
      entry ← whnfR entry.bindingBody!
    if extents.isEmpty then return none
    let some element ← literalTypeOfLean? entry | return none
    let shape ← mkListLit (const ``Nat) extents.toList
    return some (← mkAppM ``LiteralType.tensor #[shape, element])

/-- Build the `Countable` witness a reified type admits. `superpose` needs one,
and every countable type has exactly one syntactic derivation. -/
partial def countableEvidence? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Ty.unit, _) => return some (const ``Countable.unit)
  | (``Ty.bool, _) => return some (const ``Countable.bool)
  | (``Ty.nat, _) => return some (const ``Countable.nat)
  | (``Ty.index, #[shape]) => return some (mkApp (const ``Countable.index) shape)
  | (``Ty.product, #[left, right]) =>
    let some left ← countableEvidence? left | return none
    let some right ← countableEvidence? right | return none
    return some (← mkAppM ``Countable.product #[left, right])
  | (``Ty.sum, #[left, right]) =>
    let some left ← countableEvidence? left | return none
    let some right ← countableEvidence? right | return none
    return some (← mkAppM ``Countable.sum #[left, right])
  | (``Ty.tensor, #[shape, element]) =>
    let some element ← countableEvidence? element | return none
    return some (← mkAppOptM ``Countable.tensor #[some shape, none, some element])
  | _ => return none

/-- Whether a reified type is first order, case for case with `FirstOrder`.
The leaves are `Unit`, `𝔹`, `String`, `ℕ`, the real carriers, and indices.
Products, sums, tensors, and lists of first-order types are first order, and so
is a table from a countable key to a first-order type. A countable-key memo
table holds exactly these results. -/
partial def firstOrderType (ty : Expr) : MetaM Bool := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Ty.unit, _) | (``Ty.bool, _) | (``Ty.atom, _) | (``Ty.nat, _) | (``Ty.real, _)
  | (``Ty.nnreal, _) | (``Ty.positive, _) | (``Ty.unitInterval, _) | (``Ty.index, _) =>
    return true
  | (``Ty.product, #[left, right]) | (``Ty.sum, #[left, right]) =>
    return (← firstOrderType left) && (← firstOrderType right)
  | (``Ty.tensor, #[_, element]) | (``Ty.list, #[element]) => firstOrderType element
  | (``Ty.arrow, #[key, result]) =>
    return (← countableEvidence? key).isSome && (← firstOrderType result)
  | _ => return false

/-- Build the `FiniteKey` witness a reified type admits. The finite-key
expansion draws each entry eagerly. The continuous core memoizer also admits
`nat` and finite-shaped tensors of countable elements. -/
partial def finiteKeyEvidence? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Ty.unit, _) => return some (const ``FiniteKey.unit)
  | (``Ty.bool, _) => return some (const ``FiniteKey.bool)
  | (``Ty.index, #[shape]) => return some (mkApp (const ``FiniteKey.index) shape)
  | (``Ty.product, #[left, right]) =>
    let some left ← finiteKeyEvidence? left | return none
    let some right ← finiteKeyEvidence? right | return none
    return some (← mkAppM ``FiniteKey.product #[left, right])
  | (``Ty.sum, #[left, right]) =>
    let some left ← finiteKeyEvidence? left | return none
    let some right ← finiteKeyEvidence? right | return none
    return some (← mkAppM ``FiniteKey.sum #[left, right])
  | _ => return none

/-! ## Guards -/

/-- A Lean term cannot mention a λCh variable: say so at the variable. -/
partial def rejectSurfaceNames (scope : Scope) (stx : Syntax) : TermElabM Unit := do
  if stx.isIdent then
    if let some binder := scope.binders.find? (·.name == stx.getId.eraseMacroScopes) then
      throwErrorAt stx "`{binder.name}` is a λCh variable of type `{← ppTy binder.ty}`. The Lean \
        expression around it is evaluated when the program is built, before `{binder.name}` \
        has a value. Only λCh forms may mention it."
  for child in stx.getArgs do rejectSurfaceNames scope child

partial def mentionsSurfaceName (scope : Scope) (stx : Syntax) : Bool :=
  (stx.isIdent && scope.binders.any (·.name == stx.getId.eraseMacroScopes)) ||
    stx.getArgs.any (mentionsSurfaceName scope)

def expectTy (ref : Syntax) (what : MessageData) (actual expected : Expr) : MetaM Unit := do
  unless ← isDefEq actual expected do
    throwErrorAt ref "{what} has type `{← ppTy actual}`, but `{← ppTy expected}` is \
      needed here"

def rejectBranching (statement : Syntax) : TermElabM Unit := do
  if statement.getKind == ``Parser.Term.doIf || statement.getKind == ``Parser.Term.doUnless then
    throwErrorAt statement "λCh has no computation-level `if`. Branch inside a value, as in \
      `return if c then a else b`, or case on a sum."

/-! ## Syntax shapes the elaborator reads

Lean's parser supplies every form. These helpers take apart the three shapes
whose quotations are awkward to write as patterns.
-/

/-- The statements of a `doSeq`, bracketed or indented. -/
def doElems (seq : Syntax) : List Syntax :=
  if seq.getKind == ``Parser.Term.doSeqBracketed then
    seq[1].getArgs.toList.map (·[0])
  else seq[0].getArgs.toList.map (·[0])

/-- The head and arguments of an application. -/
def appParts? (stx : Syntax) : Option (Syntax × Array Syntax) :=
  if stx.getKind == ``Parser.Term.app then some (stx[0], stx[1].getArgs) else none

/-- A one-binder `fun`, with its optional type annotation. -/
def funParts? (stx : Syntax) : Option (Syntax × Option Syntax × Syntax) :=
  match stx with
  | `(fun ($name:ident : $annotation) => $body) => some (name, some annotation, body)
  | `(fun $name:ident => $body) => some (name, none, body)
  | _ => none

/-- The scrutinee and the two named sum alternatives of a `match`, in the shape
`match s with | inl x => … | inr y => …`. A leading dot on the constructor and
a qualified `Sum.inl` are both read. -/
def sumMatchParts? (stx : Syntax) : Option (Syntax × Name × Syntax × Name × Syntax) := do
  guard (stx.getKind == ``Parser.Term.match)
  let discriminants := stx[3].getSepArgs
  guard (discriminants.size == 1)
  let discriminant := discriminants[0]!
  guard discriminant[0].isNone
  let alternatives := stx[5][0].getArgs
  guard (alternatives.size == 2)
  let alternative (alternative : Syntax) : Option (Name × Syntax × Syntax) := do
    let groups := alternative[1].getSepArgs
    guard (groups.size == 1)
    let patterns := groups[0]!.getSepArgs
    guard (patterns.size == 1)
    let (head, arguments) ← appParts? patterns[0]!
    guard (arguments.size == 1)
    let name ←
      if head.isIdent then some head.getId.eraseMacroScopes.getString!.toName
      else if head.getKind == ``Parser.Term.dotIdent then some head[1].getId
      else none
    guard arguments[0]!.isIdent
    return (name, arguments[0]!, alternative[3])
  let (leftName, leftBinder, leftBody) ← alternative alternatives[0]!
  let (rightName, rightBinder, rightBody) ← alternative alternatives[1]!
  guard (leftName == `inl && rightName == `inr)
  return (discriminant[1], leftBinder.getId, leftBody, rightBinder.getId, rightBody)

/-- List patterns reuse the existing sum and pair eliminators. Fresh binders
keep the generated branch payload separate from user names. -/
def expandListMatch? (stx : Syntax) (value : Bool) : TermElabM (Option Syntax) := do
  match stx with
  | `(match $xs:term with | [] => $empty | $head:ident :: $tail:ident => $nonempty) =>
    let ignored := mkIdent (← mkFreshUserName `nil)
    let pair := mkIdent (← mkFreshUserName `cons)
    let branch ← if value then
      `(let $head := $pair.1; let $tail := $pair.2; $nonempty)
    else
      `(do let $head := $pair.1; let $tail := $pair.2; $nonempty:term)
    return some (← `(match listView $xs with | inl $ignored => $empty | inr $pair => $branch))
  | _ => return none

/-! ## The notation hook

A notation form is a macro on one of three position kinds: a value, a
computation, or a `do` statement. The elaborator wraps each node it is about to
read in the kind of its position and asks Lean's macro expander for a rule.
Lean's own macros never match these kinds, so `+` is never turned into
`binop%` here. A form headed by an identifier yields to a λCh variable of the
same name. With no rule, elaboration continues as if the hook were absent.
-/

/-- The value-position kind the notation's macros match. -/
syntax (name := valueNotation) "ch_value_notation% " term : term
/-- The computation-position kind the notation's macros match. -/
syntax (name := codeNotation) "ch_code_notation% " term : term
/-- The statement-position kind. A rule returns `do` with the statements that
replace the one it read. -/
syntax (name := statementNotation) "ch_statement_notation% " doElem : term

/-- The name a form is headed by, when it is an identifier or an application of one. -/
def headName? (stx : Syntax) : Option Name :=
  if stx.isIdent then some stx.getId.eraseMacroScopes
  else if stx.getKind == ``Parser.Term.app && stx[0].isIdent then
    some stx[0].getId.eraseMacroScopes
  else none

/-- Expand `stx` by a notation rule for the position `kind`. -/
def expandNotation? (scope : Scope) (kind : SyntaxNodeKind) (stx : Syntax) :
    TermElabM (Option Syntax) := do
  if let some name := headName? stx then
    if scope.binders.any (·.name == name) then return none
  let keyword := match kind with
    | ``valueNotation => "ch_value_notation% "
    | ``codeNotation => "ch_code_notation% "
    | _ => "ch_statement_notation% "
  let wrapped := Syntax.node (SourceInfo.fromRef stx) kind #[mkAtom keyword, stx]
  withRef stx <| liftMacroM (expandMacro? wrapped)

/-- The statements a statement rule puts in place of `statement`. -/
def expandStatement? (scope : Scope) (statement : Syntax) : TermElabM (Option (List Syntax)) := do
  let some expanded ← expandNotation? scope ``statementNotation statement | return none
  unless expanded.getKind == ``Parser.Term.do do
    throwErrorAt statement "a statement rule must return a `do` block"
  return some (doElems expanded[1])

/-- The Church type an ascription `(v : τ)` names, with the ascribed value. An
annotation that is not a Church type makes the whole term a Lean ascription,
such as `(-3 : Rat)`, which the literal escape reads. -/
def ascription? (stx : Syntax) : TermElabM (Option (Syntax × Expr)) := do
  unless stx.getKind == ``Parser.Term.typeAscription && stx[3].getNumArgs == 1 do return none
  let some ty ← observing? (elabValueType stx[3][0]) | return none
  return some (stx[1], ty)

/-- The operand of a negation `-x` that mentions a λCh variable. A negated Lean
term is a literal, so `-2` stays `Val.real (-2)`. -/
def negationOperand? (scope : Scope) (stx : Syntax) : Option Syntax :=
  if stx.getKind == `«term-_» && mentionsSurfaceName scope stx[1] then some stx[1] else none

def negation (ref : Syntax) (value ty : Expr) : TermElabM (Expr × Expr) := do
  unless ← isDefEq ty (const ``Ty.real) do
    throwErrorAt ref "λCh negates at `{← ppTy (const ``Ty.real)}` only, not at `{← ppTy ty}`"
  return (← mkAppM ``Val.realNeg #[value], ty)

/-- `loop m` retries the elaborated attempt `m` until it succeeds, and
`retry n m` at most `n` times. Both build the library combinator itself,
`Code.loop m` or `Code.retry m n`, so the printer reads them back by constant. -/
def loopOf (scope : Scope) (attempt : Syntax) (budget? : Option Syntax)
    (term grade ty : Expr) : TermElabM (Expr × Expr × Expr) := do
  let keyword := if budget?.isSome then "retry" else "loop"
  unless ← isDefEq grade (const ``Grade.prob) do
    throwErrorAt attempt "`{keyword}` retries a `prob` attempt, and this one is `{← ppGrade grade}`"
  let payload ← mkFreshExprMVar (some tyConst)
  unless ← isDefEq ty (mkApp2 (const ``Ty.sum) (const ``Ty.unit) payload) do
    throwErrorAt attempt "`{keyword}` retries an attempt that returns `Option τ`, whose \
      `none` is a failed attempt, and this one returns `{← ppTy ty}`"
  match budget? with
  | none => return (← mkAppM ``Code.loop #[term], const ``Grade.prob, ← instantiateMVars payload)
  | some budget =>
    if let some binder := scope.binders.find? (fun binder =>
        mentionsSurfaceName { scope with binders := [binder] } budget) then
      throwErrorAt budget "the retry budget is fixed when the program is built, and \
        `{binder.name}` is a λCh variable"
    let count ← elabTermEnsuringType budget (some (const ``Nat))
    return (← mkAppM ``Code.retry #[term, count], const ``Grade.prob, ty)

/-- The parameters of a program whose context extends `base`, head first: the
entries above `base`. A context that does not end in `base` has none. -/
partial def openEntries? (context base : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (List Expr)) := do
  if ← isDefEq context base then return some []
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    match (← whnfR (← instantiateMVars context)).getAppFnArgs with
    | (``List.cons, #[_, ty, rest]) =>
      let some rest ← openEntries? rest base fuel | return none
      return some (ty :: rest)
    | _ => return none

/-- A call of a program whose context is this program's outer context extended
by its parameters, such as a template premise's code. Each argument is a λCh
variable, so the call reads the callee through a renaming. The renaming is the
identity when the arguments are the scope's variables in order, which leaves
the callee itself, and lifts and skips when the arguments keep their order.
Otherwise each parameter is sent to its argument by `Renaming.extend`. -/
def elabOpenCall (scope : Scope) (head : Syntax) (callee : Expr) (parameters : List Expr)
    (arguments : Array Syntax) : TermElabM Expr := do
  let count := parameters.length
  unless arguments.size == count do
    throwErrorAt head "`{callee}` takes {count} \
      {if count == 1 then "parameter" else "parameters"} above this program's outer context, \
      and {arguments.size} {if arguments.size == 1 then "argument is" else "arguments are"} \
      written here"
  let mut indices : Array Nat := #[]
  for index in [0:count] do
    let written := arguments[index]!
    let parameter := parameters[count - 1 - index]!
    let found := if written.isIdent then
        scope.binders.findIdx? (·.name == written.getId.eraseMacroScopes)
      else none
    let some position := found
      | throwErrorAt written "`{callee}` is read in this program's outer context, so each of \
          its arguments is a λCh variable"
    let binder := scope.binders[position]!
    unless ← isDefEq binder.ty parameter do
      throwErrorAt written "`{binder.name}` has type `{← ppTy binder.ty}`, and `{callee}` \
        takes `{← ppTy parameter}` here"
    indices := indices.push position
  let ordered := (List.range count).all fun index =>
    index + 1 ≥ count || indices[index]! > indices[index + 1]!
  let depth := scope.binders.length
  let mut rename : Option Expr := none
  let mut source := scope.base
  let mut target := scope.base
  for offset in [0:depth] do
    let index := depth - 1 - offset
    let binder := scope.binders[index]!
    if ordered && indices.contains index then
      if let some inner := rename then
        rename := some (← mkAppOptM ``Renaming.lift #[source, target, binder.ty, inner])
      source := consCtx binder.ty source
    else
      rename := some (← match rename with
        | none => mkAppOptM ``Renaming.weaken #[target, binder.ty]
        | some inner => mkAppOptM ``Renaming.skip #[source, target, binder.ty, inner])
    target := consCtx binder.ty target
  unless ordered do
    for index in [0:count] do
      let (argumentVar, _) ← mkVar scope indices[index]!
      let parameter := parameters[count - 1 - index]!
      let some inner := rename | unreachable!
      rename := some (← mkAppOptM ``Renaming.extend
        #[source, target, parameter, inner, argumentVar.appArg!])
      source := consCtx parameter source
  match rename with
  | none => return callee
  | some built =>
    if built.isAppOfArity ``Renaming.weaken 2 then
      return ← mkAppM ``Phrase.weaken #[built.appArg!, callee]
    mkAppM ``Phrase.rename #[callee, built]

/-- The written arguments as one right-nested tuple, `(a, (b, c))`, when the
parameter type is a product with at least that many components along its
right spine. The tuple is elaborated as written, so the call builds the tree
the tuple spelling builds. -/
def pairedArguments? (parameter : Expr) (arguments : Array Syntax) :
    MetaM (Option Syntax) := do
  let mut spine ← whnfR parameter
  for _ in [0:arguments.size - 1] do
    let (``Ty.product, #[_, right]) := spine.getAppFnArgs | return none
    spine ← whnfR right
  let mut tuple : Term := ⟨arguments.back!⟩
  for index in [0:arguments.size - 1] do
    let component : Term := ⟨arguments[arguments.size - 2 - index]!⟩
    tuple ← `(($component, $tuple))
  return some tuple

/-- Record `term`, a Lean term the surface keeps in a program, under the
declaration being elaborated, so a check can read what was taken from Lean
(`RePPL.Ch.Provenance`). Only kept terms are recorded: an attempt that fails
restores the environment, and its record with it. -/
def recordTaken (term : Expr) : TermElabM Unit := do
  if let some declaration ← getDeclName? then
    let term ← instantiateMVars term
    modifyEnv (Provenance.takenTerms.addEntry · (declaration, term))

/-- A call of a declared program in the context of its parameters, a value when
`value` holds and a computation otherwise. The callee is the head together with
as few of the written arguments as give it such a type in a literal context,
or in this program's outer context extended by its parameters (`elabOpenCall`).
The rest are its arguments, which are always values and never computations, and
`argument` elaborates each against its parameter's type. A callee whose one
parameter is a product takes its components as separate arguments, paired into
the tuple a caller would write (`pairedArguments?`). A program applied to
no argument is a splice rather than a call, so this reads nothing and the splice
takes it. -/
def elabCallWith? (scope : Scope) (head : Syntax) (arguments : Array Syntax) (value : Bool)
    (argument : Syntax → Expr → TermElabM Expr) : TermElabM (Option (Expr × View)) := do
  if arguments.size > depthLimit then
    throwErrorAt head "Church call exceeds the surface argument limit ({depthLimit})"
  if head.isIdent && scope.binders.any (·.name == head.getId.eraseMacroScopes) then
    return none
  for taken in [0:arguments.size] do
    let applied := Syntax.mkApp ⟨head⟩ ((arguments.extract 0 taken).map (⟨·⟩))
    if mentionsSurfaceName scope applied then return none
    let some callee ← observing? (withoutErrToSorry (elabTerm applied none)) | continue
    let callee ← instantiateMVars callee
    let some (context, view) ← viewType (← inferType callee) | continue
    let wanted := match view with
      | .val _ => value
      | .code .. => !value
      | _ => false
    unless wanted do continue
    let literal ← ctxEntries? context
    if literal.isNone then
      let some parameters ← openEntries? context scope.base | continue
      if parameters.isEmpty then return none
      recordTaken callee
      let called ← elabOpenCall scope head callee parameters (arguments.extract taken arguments.size)
      return some (called, view)
    let some parameters := literal | continue
    if parameters.isEmpty then return none
    let some name := callee.getAppFn.constName? | continue
    let given := arguments.size - taken
    let count := parameters.length
    -- A callee whose one parameter is a product takes its components as
    -- separate arguments: `gaussian μ 2` is the call `gaussian (μ, 2)`.
    if count == 1 && given ≥ 2 then
      if let some tuple ← pairedArguments? parameters[0]! (arguments.extract taken arguments.size)
      then
        recordTaken callee
        let substitution ← callSubstitution scope.ctx parameters
          #[← argument tuple parameters[0]!]
        let body ← mkAppM ``Phrase.subst #[callee, substitution]
        let arity := mkMData (KVMap.empty.setNat callArityKey 1) body
        return some (mkMData (KVMap.empty.setName callKey name) arity, view)
    unless given == count do
      let names ← parameterNames? callee
      if given < count then
        let mut missing : Array MessageData := #[]
        for index in [given:count] do
          missing := missing.push (← describeParameter parameters names index)
        throwErrorAt head "`{callee}` takes {count} parameters, and {given} \
          {if given == 1 then "argument is" else "arguments are"} written here. \
          {MessageData.joinSep missing.toList " and "} \
          {if count - given == 1 then "has" else "have"} no argument."
      throwErrorAt head "`{callee}` takes {count} \
        {if count == 1 then "parameter" else "parameters"}, and {given} arguments are \
        written here"
    let mut values : Array Expr := #[]
    for index in [0:given] do
      values := values.push (← argument arguments[taken + index]! parameters[count - 1 - index]!)
    recordTaken callee
    let substitution ← callSubstitution scope.ctx parameters values
    let body ← mkAppM ``Phrase.subst #[callee, substitution]
    let arity := mkMData (KVMap.empty.setNat callArityKey given) body
    return some (mkMData (KVMap.empty.setName callKey name) arity, view)
  return none

/-! ## The elaborator -/

/-- The three computation forms that bind one variable and read no value. -/
inductive BindingForm where
  | superpose
  | mem
  | recur

def BindingForm.keyword : BindingForm → String
  | .superpose => "superpose"
  | .mem => "mem"
  | .recur => "recur"

/-- The reduction a surface name spells. `mean` is not a reduction of its own; it
is spelled here because it elaborates from the same tensor argument. -/
def reductionOf? : Name → Option Name
  | `sum => some ``Reduction.sum
  | `product => some ``Reduction.prod
  | `maximum => some ``Reduction.max
  | `minimum => some ``Reduction.min
  | `mean => some ``Reduction.sum
  | _ => none

/-- Build the reduction a surface name spells over an elaborated tensor. The
carrier is the tensor's element type, which has to be real or nonnegative. -/
def elabReduction (stx : Syntax) (name : Name) (tensor : Expr × Expr) :
    TermElabM (Expr × Expr) := do
  let (tensor, tensorTy) := tensor
  let some op := reductionOf? name
    | throwErrorAt stx "`{name}` is not a reduction"
  let (``Ty.tensor, #[_, element]) := (← whnfR tensorTy).getAppFnArgs
    | throwErrorAt stx "`{name}` needs a tensor, not `{← ppTy tensorTy}`"
  let numeric ← match (← whnfR element).getAppFnArgs with
    | (``Ty.real, _) => pure (const ``Numeric.real)
    | (``Ty.nnreal, _) => pure (const ``Numeric.nnreal)
    | _ => throwErrorAt stx "`{name}` reduces reals or nonnegative reals, not `{← ppTy element}`"
  if name == `mean then
    return (← mkAppM ``Val.mean #[numeric, tensor], element)
  return (← mkAppM ``Val.reduce #[const op, numeric, tensor], element)

/-- The recursive entry points a helper calls back into. A helper that takes
them as values compiles on its own, outside the mutual block, so no single
declaration's compile grows with every surface form, and the file needs no
heartbeat override.

A syntax-quotation `match` copies its catch-all arm into every point where a
pattern fails. So `elabValWith` and `elabCodeWith` keep that arm to one call,
`elabValOther` or `elabCodeOther`, and a new form that has no syntax pattern of
its own belongs there. With the catch-all inline, the mutual block needed 440000
compiler heartbeats. Split this way, no declaration in this file needs more than
21875 of the default 200000. -/
structure Elaborators where
  val : Scope → Syntax → Option Expr → TermElabM (Expr × Expr)
  code : Scope → Syntax → (expected? : Option Expr := none) → TermElabM (Expr × Expr × Expr)
  seq : Scope → List Syntax → (expected? : Option Expr := none) → TermElabM (Expr × Expr × Expr)

/-- The attempt of a `loop` or `retry`, read against the `Option τ` its result
type fixes, so an injection such as `some x` inside it needs no ascription. An
attempt that fails against that type is read again without it, so `loopOf` can
say that an attempt must return an option. If that also fails, the first error
stands. -/
def elabAttempt (elabs : Elaborators) (scope : Scope) (attempt : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr × Expr) := do
  let some expected := expected? | elabs.code scope attempt
  let saved ← saveState
  try elabs.code scope attempt (some expected)
  catch error =>
    saved.restore
    let some elaborated ← observing? (elabs.code scope attempt) | throw error
    return elaborated

/-- A value where a wider number is expected, read through λCh's inclusion:
`𝕀` and `ℝ≥0` widen to `ℝ`, and `𝕀` widens to `ℝ≥0`. Narrowing stays written as
`toNNReal`, and `ℝ>0` widens only by a written `toReal`, so its refusal
stands. -/
def widened? (value actual expected : Expr) : MetaM (Option (Expr × Expr)) := do
  let expected ← whnfR expected
  let actual ← whnfR actual
  if expected.isConstOf ``Ty.nnreal && actual.isConstOf ``Ty.unitInterval then
    return some (← mkAppM ``Val.intervalToNNReal #[value], const ``Ty.nnreal)
  unless expected.isConstOf ``Ty.real do return none
  if actual.isConstOf ``Ty.unitInterval then
    return some (← mkAppM ``Val.intervalToReal #[value], const ``Ty.real)
  if actual.isConstOf ``Ty.nnreal then
    return some (← mkAppM ``Val.nnrealToReal #[value], const ``Ty.real)
  return none

/-- Elaborate the two operands of an infix arithmetic form.

An expected arithmetic result type guides both operands. Otherwise the type
comes from whichever side carries one: a variable or a splice fixes it, and
the other side is then elaborated against it, which is what lets a bare literal stand on either side
of the operator. A side whose own type is not an arithmetic type carries
nothing -- an unhinted `0` is a `Nat`, and there is no arithmetic at `nat` --
so the other side is asked before the left one's answer is taken as final.
When neither side carries a type the left one is elaborated again without a
hint, so the error names the left operand rather than this helper. Sides
that carry `𝕀` or `ℝ≥0` meet each other and `ℝ` at `ℝ`, each read through its
inclusion, so `u * w < r` needs no `toReal`. An operand
that carries `ℝ>0` where the other carries `ℝ` or `ℝ≥0` is refused by name:
arithmetic does not mix carriers, and `toReal` or `toNNReal` reads it at the
other's. The one mixed row, `ℝ>0 + ℝ≥0`, is read before this helper is asked. -/
def elabOperands (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (expected? : Option Expr := none) (left? : Option (Expr × Expr) := none) :
    TermElabM (Expr × Expr × Expr) := do
  let inferred? (stx : Syntax) (known? : Option (Expr × Expr)) :=
    match known? with
    | some result => pure (some result)
    | none => observing? (elabs.val scope stx none)
  let carried? (stx : Syntax) (known? : Option (Expr × Expr) := none) :
      TermElabM (Option Expr) := do
    let some (_, ty) ← inferred? stx known? | return none
    match (← whnfR ty).getAppFnArgs with
    | (``Ty.real, _) | (``Ty.nnreal, _) | (``Ty.positive, _) | (``Ty.unitInterval, _) =>
      return some ty
    | _ => return none
  -- A left side at `𝕀` or `ℝ≥0` meets a right side at `ℝ`, or at the other
  -- of the two, at `ℝ`. A numeral takes the other side's type, so it joins
  -- nothing.
  let numeral (stx : Syntax) := stx.isNatLit?.isSome || stx.isScientificLit?.isSome
  let joined (leftTy : Expr) : TermElabM Expr := do
    let leftCarrier ← whnfR leftTy
    unless leftCarrier.isConstOf ``Ty.unitInterval || leftCarrier.isConstOf ``Ty.nnreal do
      return leftTy
    if numeral left || numeral right then return leftTy
    let some rightTy ← carried? right | return leftTy
    let rightCarrier ← whnfR rightTy
    if rightCarrier.isConstOf ``Ty.real then return const ``Ty.real
    if (rightCarrier.isConstOf ``Ty.unitInterval || rightCarrier.isConstOf ``Ty.nnreal) &&
        !(← isDefEq leftCarrier rightCarrier) then
      return const ``Ty.real
    return leftTy
  let hint? ← match expected? with
    | some ty =>
      match (← whnfR ty).getAppFnArgs with
      | (``Ty.real, _) | (``Ty.nnreal, _) | (``Ty.positive, _) => pure (some ty)
      | _ => pure none
    | none => pure none
  let ty ← if let some ty := hint? then pure ty else
    match ← carried? left left? with
    | some ty => joined ty
    | none =>
      match ← carried? right with
      | some ty => pure ty
      | none =>
        match left? with
        | some (_, ty) => pure ty
        | none => pure (← elabs.val scope left none).2
  let operand (stx : Syntax) (known? : Option (Expr × Expr) := none) : TermElabM Expr := do
    if let some (term, actual) := known? then
      if (← isDefEq actual ty) then return term
    try return (← elabs.val scope stx (some ty)).1
    catch error =>
      let some carried ← carried? stx known? | throw error
      unless (← whnfR carried).isConstOf ``Ty.positive do throw error
      let inclusion := if (← whnfR ty).isConstOf ``Ty.nnreal then "toNNReal" else "toReal"
      throwErrorAt stx "this operand is `ℝ>0` and the other is `{← ppTy ty}`. Arithmetic does \
        not mix carriers, so read it at `{← ppTy ty}` with `{inclusion}`"
  return (← operand left left?, ← operand right, ty)

/-- Rank-one checked arithmetic keeps the left extent. A numeral offset
uses its smallest index type, so an offset can span several copies of the
left extent. B3 will provide separately bounded unchecked arithmetic. -/
def elabIndexArith? (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (op : IndexArith) (expected? : Option Expr) :
    TermElabM (Option (Expr × Expr) × Option (Expr × Expr)) := do
  -- Scalar expectations already rule out a checked result. Avoid probing
  -- their left subtree, and retain other successful probes for the fallback.
  if let some expected := expected? then
    match (← whnfR expected).getAppFnArgs with
    | (``Ty.real, _) | (``Ty.nnreal, _) | (``Ty.positive, _) | (``Ty.unitInterval, _) =>
      return (none, none)
    | _ => pure ()
  let some (leftTerm, leftTy) ← observing? (elabs.val scope left none) | return (none, none)
  let (``Ty.index, #[shape]) := (← whnfR leftTy).getAppFnArgs
    | return (none, some (leftTerm, leftTy))
  let (``List.cons, #[_, n, rest]) := (← whnfR shape).getAppFnArgs
    | throwErrorAt left "checked index arithmetic needs a rank-one index"
  unless (← whnfR rest).isAppOf ``List.nil do
    throwErrorAt left "checked index arithmetic needs a rank-one index"
  let (rightTerm, rightTy) ← if let some offset := right.isNatLit? then do
      let shape ← Term.elabTerm (← `([$(quote (offset + 1))])) (some (const ``Shape))
      elabs.val scope right (some (mkApp (const ``Ty.index) shape))
    else elabs.val scope right none
  let (``Ty.index, #[rightShape]) := (← whnfR rightTy).getAppFnArgs
    | throwErrorAt right "checked index arithmetic needs an index offset"
  let (``List.cons, #[_, _, rightRest]) := (← whnfR rightShape).getAppFnArgs
    | throwErrorAt right "checked index arithmetic needs a rank-one offset"
  unless (← whnfR rightRest).isAppOf ``List.nil do
    throwErrorAt right "checked index arithmetic needs a rank-one offset"
  return (some (← mkAppM ``Val.indexArith #[toExpr op, leftTerm, rightTerm],
    mkApp (const ``Checked) n), none)

/-- A real divided by a positive, when the divisor carries `ℝ>0` and the
dividend `ℝ`, or the expected type is `ℝ`. The quotient is real, and the
divisor needs no premise because it is never zero. -/
def elabRealOverPositive? (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (expected? : Option Expr) : TermElabM (Option (Expr × Expr)) := do
  let some (rightTerm, rightTy) ← observing? (elabs.val scope right none) | return none
  unless (← whnfR rightTy).isConstOf ``Ty.positive do return none
  let realExpected ← match expected? with
    | some ty => pure ((← whnfR ty).isConstOf ``Ty.real)
    | none => pure false
  let realDividend ← if realExpected then pure true else
    match ← observing? (elabs.val scope left none) with
    | some (_, ty) => pure ((← whnfR ty).isConstOf ``Ty.real)
    | none => pure false
  unless realDividend do return none
  let (leftTerm, _) ← elabs.val scope left (some (const ``Ty.real))
  return some (leftTerm, rightTerm)

/-- A positive plus a nonnegative, when one side carries `ℝ>0` and the other
`ℝ≥0`, in either order, and no carrier but `ℝ>0` is expected. The sum is
positive. The positive is the row's first operand, so `w + x` reads as
`x + w`. -/
def elabPositivePlusWeight? (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (expected? : Option Expr) : TermElabM (Option (Expr × Expr)) := do
  if let some ty := expected? then
    unless (← whnfR ty).isConstOf ``Ty.positive do return none
  let some (leftTerm, leftTy) ← observing? (elabs.val scope left none) | return none
  let leftCarrier ← whnfR leftTy
  unless leftCarrier.isConstOf ``Ty.positive || leftCarrier.isConstOf ``Ty.nnreal do
    return none
  let some (rightTerm, rightTy) ← observing? (elabs.val scope right none) | return none
  let rightCarrier ← whnfR rightTy
  if leftCarrier.isConstOf ``Ty.positive && rightCarrier.isConstOf ``Ty.nnreal then
    return some (leftTerm, rightTerm)
  if leftCarrier.isConstOf ``Ty.nnreal && rightCarrier.isConstOf ``Ty.positive then
    return some (rightTerm, leftTerm)
  return none

/-- A λCh application, when the function is a λCh variable or a spliced value of
arrow type. A Lean function applied here is not one, so it falls through to the
escape, which names the λCh variable the Lean term may not mention. -/
def elabValApp? (elabs : Elaborators) (scope : Scope) (head : Syntax) (arguments : Array Syntax) :
    TermElabM (Option (Expr × Expr)) := do
  if arguments.size > depthLimit then
    throwErrorAt head "Church application exceeds the surface argument limit ({depthLimit})"
  let some (function, functionTy) ← observing? (elabs.val scope head none) | return none
  -- A Lean function read as a tensor literal is not a Church function. Its
  -- application is Lean's, which the escape reads whole.
  if function.isAppOf ``Val.literal then return none
  let mut function := function
  let mut functionTy := functionTy
  for argument in arguments do
    match (← whnfR functionTy).getAppFnArgs with
    | (``Ty.arrow, #[domain, result]) =>
      let (argument, _) ← elabs.val scope argument (some domain)
      function ← mkAppM ``Val.app #[function, argument]
      functionTy := result
    | _ =>
      throwErrorAt head "this Church application has a value of type `{← ppTy functionTy}`, \
        which is not a function type"
  return some (function, functionTy)

/-- `inl v` and `inr v` at a known sum type. -/
def elabInjection (elabs : Elaborators) (scope : Scope) (ref : Syntax) (name : Name)
    (argument : Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let (left, right) ←
    match expected? with
    | some expected =>
      match (← whnfR expected).getAppFnArgs with
      | (``Ty.sum, #[left, right]) => pure (left, right)
      | _ =>
        throwErrorAt ref "`{name}` builds a value of a sum type, and `{← ppTy expected}` is \
          needed here"
    | none =>
      throwErrorAt ref "`{name}` does not say which sum type it builds. Ascribe the value, \
        as in `(inr 7 : 𝔹 ⊕ ℕ)`, or name the branch type at a binder."
  let injected := if name == `inl then left else right
  let (value, _) ← elabs.val scope argument (some injected)
  let injection := if name == `inl then ``Val.inl else ``Val.inr
  let term ← mkAppOptM injection #[some scope.ctx, some left, some right, some value]
  return (term, mkApp2 (const ``Ty.sum) left right)

/-- `tabulate fun i => v` at a known tensor type, or at the shape its index
annotation names, as in `tabulate fun (i : Fin [3]) => v`. -/
def elabTabulate (elabs : Elaborators) (scope : Scope) (ref : Syntax) (body : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let some (name, annotation?, body) := funParts? body
    | throwErrorAt ref "`tabulate` takes one function of the tensor's index, as in \
        `tabulate fun i => …`"
  let (shape, element?) ←
    match expected?, annotation? with
    | some expected, _ =>
      match (← whnfR expected).getAppFnArgs with
      | (``Ty.tensor, #[shape, element]) => pure (shape, some element)
      | _ =>
        throwErrorAt ref "`tabulate` builds a tensor, and `{← ppTy expected}` is needed here"
    | none, some annotation =>
      let declared ← elabValueType annotation
      match (← whnfR declared).getAppFnArgs with
      | (``Ty.index, #[shape]) => pure (shape, none)
      | _ =>
        throwErrorAt annotation "`{name.getId}` indexes a tensor, so its type is a `Fin` \
          of a shape, as in `Fin [3]`, not `{← ppTy declared}`"
    | none, none =>
      throwErrorAt ref "`tabulate` does not say which shape it builds. Ascribe the value, \
        as in `(ch% … : Val [] (.tensor [2] .bool))`."
  let index := mkApp (const ``Ty.index) shape
  if let some annotation := annotation? then
    let declared ← elabValueType annotation
    expectTy annotation m!"`{name.getId}`" index declared
  let (body, element) ← elabs.val (← scope.push name.getId index name) body element?
  return (← mkAppM ``Val.tabulate #[body], mkApp2 (const ``Ty.tensor) shape element)

/-- `match s with | inl x => … | inr y => …`, at the value level and at the
computation level. The computation level returns the grade of both branches. -/
def elabSumCases (elabs : Elaborators) (scope : Scope) (ref discriminant : Syntax)
    (leftName : Name) (leftBody : Syntax) (rightName : Name) (rightBody : Syntax)
    (expected? : Option Expr) (value : Bool) : TermElabM (Expr × Expr) := do
  let (scrutinee, scrutineeTy) ← elabs.val scope discriminant none
  let (left, right) ←
    match (← whnfR scrutineeTy).getAppFnArgs with
    | (``Ty.sum, #[left, right]) => pure (left, right)
    | _ =>
      throwErrorAt discriminant "a λCh `match` cases on a sum, and this value has type \
        `{← ppTy scrutineeTy}`"
  if value then
    let (leftTerm, resultTy) ← elabs.val (← scope.push leftName left discriminant) leftBody expected?
    let (rightTerm, _) ←
      elabs.val (← scope.push rightName right discriminant) rightBody (some resultTy)
    return (← mkAppM ``Val.sumCases #[scrutinee, leftTerm, rightTerm], resultTy)
  else
    let (leftTerm, leftGrade, resultTy) ←
      elabs.code (← scope.push leftName left discriminant) leftBody expected?
    let (rightTerm, rightGrade, rightTy) ←
      elabs.code (← scope.push rightName right discriminant) rightBody (some resultTy)
    expectTy rightBody m!"this branch's result" rightTy resultTy
    unless ← isDefEq leftGrade rightGrade do
      throwErrorAt ref "the branches of this `match` have grades `{← ppGrade leftGrade}` and \
        `{← ppGrade rightGrade}`. Write `lift` in front of the `prob` one."
    return (← mkAppM ``Code.sumCases #[scrutinee, leftTerm, rightTerm], leftGrade)

/-- The value of a numeral written in the source: a natural or a decimal. -/
def numeralValue? (stx : Syntax) : Option Rat :=
  match stx.isNatLit? with
  | some value => some value
  | none => stx.isScientificLit?.map fun (mantissa, sign, exponent) =>
      OfScientific.ofScientific mantissa sign exponent

/-- A numeral at `ℝ>0` is a positive literal. It is read from the source, so no
Lean arithmetic runs, and a numeral that is not positive is refused rather than
coerced. -/
def elabPositiveNumeral? (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Option (Expr × Expr)) := do
  let some expected := expected? | return none
  unless (← whnfR expected).isConstOf ``Ty.positive do return none
  let some value := numeralValue? stx | return none
  if positive : 0 < value then
    let literal : PosRat := ⟨value, positive⟩
    return some (← mkAppOptM ``Val.positive #[some scope.ctx, some (toExpr literal)],
      const ``Ty.positive)
  throwErrorAt stx "`{stx}` is not a positive real; `ℝ>0` excludes it"

/-- The one extent of a rank-one shape. -/
def rankOne? (shape : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars shape)).getAppFnArgs with
  | (``List.cons, #[_, extent, rest]) =>
    if (← whnfR rest).isAppOf ``List.nil then return some extent else return none
  | _ => return none

/-- The Lean type a literal at an index or tensor type is written in: a
coordinate `Fin n` for a rank-one index, `Shape.Index` for any other, and the
curried entries for a tensor. -/
def literalHint? (expected : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars expected)).getAppFnArgs with
  | (``Ty.index, #[shape]) =>
    if let some extent ← rankOne? shape then return some (mkApp (const ``Fin) extent)
    return some (mkApp (const ``Shape.Index) shape)
  | (``Ty.tensor, _) =>
    let some kind ← literalTypeOf? expected | return none
    return some (← whnfR (mkApp2 (const ``LiteralType.Carrier) expected kind))
  | _ => return none

/-- A numeral where a rank-one index is expected is a coordinate, and it must
lie below the extent. The check reads the source, so `(4 : Fin 4)` is refused
rather than wrapped to `0`. -/
def checkIndexNumeral (stx : Syntax) (expected : Expr) : MetaM Unit := do
  let some coordinate := stx.isNatLit? | return
  let (``Ty.index, #[shape]) := (← whnfR (← instantiateMVars expected)).getAppFnArgs | return
  let some extent ← rankOne? shape | return
  let some extent ← evalNat (← instantiateMVars extent) | return
  unless coordinate < extent do
    throwErrorAt stx "`{coordinate}` is not an index of `{← ppTy expected}`"

/-- The literal `form value` at `ty`, when `value`'s Lean type is the form's
carrier. -/
def literalOf? (scope : Scope) (form value type ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let carrier := mkApp2 (const ``LiteralType.Carrier) ty (mkApp2 (const ``LiteralForm.kind) ty form)
  unless ← isDefEq type carrier do return none
  return some (← mkAppOptM ``Val.literal #[some scope.ctx, some ty, some form, some value], ty)

/-- Lean data as a literal at an index or tensor type. A rank-one index is
written as its coordinate `Fin n`. -/
def literalAt? (scope : Scope) (term type expected : Expr) : MetaM (Option (Expr × Expr)) := do
  let expected ← whnfR (← instantiateMVars expected)
  match expected.getAppFnArgs with
  | (``Ty.index, #[shape]) =>
    let form := mkApp (const ``LiteralForm.index) shape
    if (← whnfR type).isAppOf ``Fin then
      if (← rankOne? shape).isNone then return none
      let value ← mkAppM ``Prod.mk #[term, const ``Unit.unit]
      return ← literalOf? scope form value (← inferType value) expected
    literalOf? scope form term type expected
  | (``Ty.tensor, #[shape, element]) =>
    let some entries ← literalTypeOf? element | return none
    literalOf? scope (← mkAppM ``LiteralForm.tensor #[shape, entries]) term type expected
  | _ => return none

/-- Lean data as a literal of its Lean type's reading, where no object type is
expected: a coordinate `Fin n` is an index of `Fin [n]`, and a function over
`Fin` coordinates is a tensor. -/
def literalOfLean? (scope : Scope) (term type : Expr) : MetaM (Option (Expr × Expr)) := do
  if let (``Fin, #[extent]) := (← whnfR type).getAppFnArgs then
    let shape ← mkListLit (const ``Nat) [extent]
    return ← literalAt? scope term type (mkApp (const ``Ty.index) shape)
  let some kind ← literalTypeOfLean? type | return none
  match kind.getAppFnArgs with
  | (``LiteralType.index, #[shape]) => literalAt? scope term type (mkApp (const ``Ty.index) shape)
  | (``LiteralType.tensor, #[shape, element, _]) =>
    literalAt? scope term type (mkApp2 (const ``Ty.tensor) shape element)
  | _ => return none

/-- A Lean term inside a value: a spliced `Val`, or a literal picked by its Lean type. -/
def elabEscape (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  rejectSurfaceNames scope stx
  if let some literal ← elabPositiveNumeral? scope stx expected? then return literal
  if let some expected := expected? then checkIndexNumeral stx expected
  let hint? ← match expected? with
    | some expected => do pure ((← literalType? expected) <|> (← literalHint? expected))
    | none => pure none
  let missingName (failure : Exception) : TermElabM Expr := do
    if stx.isIdent then
      throwErrorAt stx "`{stx.getId}` is neither a λCh variable nor a Lean name; \
        {← scope.describe}"
    else throw failure
  let term ←
    match hint? with
    | none =>
      match ← Term.observing (withoutErrToSorry (elabTerm stx none)) with
      | result@(.ok ..) => applyResult result
      | .error failure _ => missingName failure
    | some hint =>
      match ← Term.observing (withoutErrToSorry (elabTerm stx (some hint))) with
      | result@(.ok ..) => applyResult result
      | .error hinted _ =>
        -- A `Val` of the expected object type is not a literal of the Lean type
        -- the hint names, so a failed hint is retried without one.
        match ← Term.observing (withoutErrToSorry (elabTerm stx none)) with
        | result@(.ok ..) => applyResult result
        | .error .. => missingName hinted
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let type ← whnfR (← inferType term)
  if let some (context, view) ← viewType type then
    match view with
    | .val ty =>
      recordTaken term
      return (← weakenInto scope stx term context, ty)
    | _ => throwErrorAt stx "a value is needed here, but this is a computation. Bind it first: \
        `let x ← …`"
  -- At an index or tensor type the expected type picks the reading, so a
  -- `Rat` at `ℝ^[]` is a rank-zero tensor and not a real.
  if let some expected := expected? then
    if let some literal ← literalAt? scope term type expected then return literal
  for (leanType, injection) in literalInjections do
    if type.isConstOf leanType then
      let value ← mkAppOptM injection #[some scope.ctx, some term]
      let some (_, .val ty) ← viewType (← inferType value) | unreachable!
      return (value, ty)
  -- `PosRat` is a subtype, so its reducible head is `Subtype` and not a constant.
  if ← withReducible (isDefEq type (const ``PosRat)) then
    return (← mkAppOptM ``Val.positive #[some scope.ctx, some term], const ``Ty.positive)
  if let some literal ← literalOfLean? scope term type then return literal
  throwErrorAt stx "a Lean term of type `{type}` has no λCh literal form. Literals are `Bool`, \
    `Nat`, `Rat`, `NNRat`, `PosRat`, `IntervalLiteral` and `String`, an index `Fin n`, and a \
    tensor `Fin n → …` of them."

/-- The three computation forms that bind one variable and read no value. -/
def elabBinding (elabs : Elaborators) (scope : Scope) (ref body : Syntax) (form : BindingForm) :
    TermElabM (Expr × Expr × Expr) := do
  let some (name, annotation?, body) := funParts? body
    | throwErrorAt ref "`{form.keyword}` takes one function of its bound variable, as in \
        `{form.keyword} fun x => …`"
  match form with
  | .recur =>
    let grade ← freshGrade
    let result ← freshTy
    let bound := mkApp2 (const ``Ty.thunk) grade result
    if let some annotation := annotation? then
      let declared ← elabValueType annotation
      expectTy annotation m!"`{name.getId}`" bound declared
    let (term, bodyGrade, bodyTy) ← elabs.code (← scope.push name.getId bound name) body
    unless ← isDefEq bodyGrade grade do
      throwErrorAt body "`recur` binds a thunk of the grade its body has. The body is \
        `{← ppGrade bodyGrade}` and the thunk is `{← ppGrade grade}`."
    expectTy body m!"this body's result" bodyTy result
    return (← mkAppM ``Code.rec #[term], ← instantiateMVars grade, ← instantiateMVars result)
  | .superpose =>
    let some annotation := annotation?
      | throwErrorAt ref "`superpose` reads its index type from an annotation, as in \
          `superpose fun (x : 𝔹) => …`. Nothing else names it."
    let bound ← elabValueType annotation
    let some evidence ← countableEvidence? bound
      | throwErrorAt annotation "`superpose` ranges over a countable type, and \
          `{← ppTy bound}` is not one. Countable types are `Unit`, `𝔹`, `ℕ`, an index, \
          and products, sums, and tensors of them."
    let (term, grade, ty) ← elabs.code (← scope.push name.getId bound name) body
    unless ← isDefEq grade (const ``Grade.sfin) do
      throwErrorAt body "`superpose` sums `sfin` computations, and this body is \
        `{← ppGrade grade}`. Write `lift` in front of it."
    return (← mkAppM ``Code.superpose #[evidence, term], const ``Grade.sfin, ty)
  | .mem =>
    let some annotation := annotation?
      | throwErrorAt ref "`mem` reads its key type from an annotation, as in \
          `mem fun (k : 𝔹) => …`. Nothing else names it."
    let bound ← elabValueType annotation
    let (term, grade, ty) ← elabs.code (← scope.push name.getId bound name) body
    unless ← isDefEq grade (const ``Grade.prob) do
      throwErrorAt body "`mem` memoizes a `prob` computation, and this body is \
        `{← ppGrade grade}`."
    if let some evidence ← finiteKeyEvidence? bound then
      return (← mkAppM ``FiniteKey.memo #[evidence, term], const ``Grade.prob,
        mkApp2 (const ``Ty.arrow) bound ty)
    let some countable ← countableEvidence? bound
      | throwErrorAt annotation "`mem` keys its table by a countable type, and \
          `{← ppTy bound}` is not one. Countable types are `Unit`, `𝔹`, `ℕ`, an index, \
          and products, sums, and tensors of them."
    unless ← firstOrderType ty do
      throwErrorAt body "`mem` at a countable key tabulates first-order results, and \
        `{← ppTy ty}` is not first order."
    let evidence ← mkAppM ``Countable.key #[countable]
    return (← mkAppM ``Code.mem #[evidence, term], const ``Grade.prob,
      mkApp2 (const ``Ty.arrow) bound ty)

/-- `vmap values fun x => …` maps a computation across a tensor of values. -/
def elabVmap (elabs : Elaborators) (scope : Scope) (ref values body : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  let some (name, annotation?, body) := funParts? body
    | throwErrorAt ref "`vmap` takes a tensor and one function of its element, as in \
        `vmap t fun x => …`"
  let (values, valuesTy) ← elabs.val scope values none
  let (shape, argument) ←
    match (← whnfR valuesTy).getAppFnArgs with
    | (``Ty.tensor, #[shape, argument]) => pure (shape, argument)
    | _ =>
      throwErrorAt ref "`vmap` maps across a tensor, and this value has type `{← ppTy valuesTy}`"
  if let some annotation := annotation? then
    let declared ← elabValueType annotation
    expectTy annotation m!"`{name.getId}`" argument declared
  let (term, grade, ty) ← elabs.code (← scope.push name.getId argument name) body
  return (← mkAppM ``Code.vmap #[values, term], grade,
    mkApp2 (const ``Ty.tensor) shape ty)

/-- `prim p a₁ … aₙ` applies a primitive to an argument tuple. The telescope
`p.parameters` fixes the count and the type of every argument. -/
def elabPrim (elabs : Elaborators) (scope : Scope) (ref : Syntax) (arguments : Array Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  if arguments.isEmpty then
    throwErrorAt ref "`prim` names a primitive, as in `prim .uniform`"
  let primitive ← elabTermEnsuringType arguments[0]! (some (const ``Prim))
  let primitive ← instantiateMVars primitive
  let mut telescope ← whnfR (mkApp (const ``Prim.parameters) primitive)
  let mut types : Array Expr := #[]
  for _ in [0:depthLimit] do
    match telescope.getAppFnArgs with
    | (``List.cons, #[_, ty, rest]) =>
      types := types.push ty
      telescope ← whnfR rest
    | _ => break
  let given := arguments.size - 1
  unless given == types.size do
    throwErrorAt ref "this primitive takes {types.size} \
      {if types.size == 1 then "argument" else "arguments"}, and {given} \
      {if given == 1 then "is" else "are"} written here"
  let mut values : Array Expr := #[]
  for position in [0:types.size] do
    let (value, _) ← elabs.val scope arguments[position + 1]! (some types[position]!)
    values := values.push value
  let mut tuple ← mkAppOptM ``Phrase.argsNil #[some scope.ctx]
  for value in values.reverse do
    tuple ← mkAppM ``Phrase.argsCons #[value, tuple]
  let term ← mkAppM ``Code.prim #[primitive, tuple]
  let grade ← whnfR (mkApp (const ``Prim.grade) primitive)
  let result ← whnfR (mkApp (const ``Prim.result) primitive)
  return (term, grade, result)

/-- A Lean term inside a computation: a `Code` from the library or the file. -/
def elabSplice (elabs : Elaborators) (scope : Scope) (stx : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  if mentionsSurfaceName scope stx then
    if let some (_, ty) ← observing? (elabs.val scope stx none) then
      throwErrorAt stx "a computation is needed here, but this is a value of type \
        `{← ppTy ty}`. Write `return …` to make it one."
  rejectSurfaceNames scope stx
  let hint := mkCodeType scope.ctx (← freshGrade) (← freshTy)
  let term ← elabTerm stx (some hint)
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let type ← inferType term
  match ← viewType type with
  | some (context, .code grade ty) =>
    recordTaken term
    return (← weakenInto scope stx term context, grade, ty)
  | some (_, .val ty) =>
    throwErrorAt stx "a computation is needed here, but this is a value of type \
      `{← ppTy ty}`. Write `return …` to make it one."
  | _ => throwErrorAt stx "a computation is needed here, but this Lean term has type{indentExpr type}"

/-- A value application: a named value form such as `toReal` or `foldr`, a
Church call, or a λCh application. The caller checks the result against the
expected type. -/
def elabValApplication? (elabs : Elaborators) (scope : Scope) (stx head : Syntax)
    (arguments : Array Syntax) (expected? : Option Expr) :
    TermElabM (Option (Expr × Expr)) := do
  if head.isIdent && arguments.size == 1 then
    let name := head.getId.eraseMacroScopes
    if name == `listView then
      let (child, ty) ← elabs.val scope arguments[0]! none
      match (← whnfR ty).getAppFnArgs with
      | (``Ty.list, #[element]) =>
        return some (← mkAppM ``Val.listView #[child],
          mkApp2 (const ``Ty.sum) (const ``Ty.unit)
            (mkApp2 (const ``Ty.product) element ty))
      | _ => throwErrorAt stx "`listView` needs a list, not `{← ppTy ty}`"
    if name == `toReal then
      -- `toReal` embeds naturals and includes every bounded carrier in `ℝ`.
      -- An operand that carries `ℝ≥0` takes the weight inclusion, and one that carries `ℝ>0` the
      -- positive inclusion. Any other operand is read at `𝕀`, so an interval
      -- literal keeps its meaning and its error.
      if let some (child, ty) ← observing? (elabs.val scope arguments[0]! none) then
        let ty ← whnfR ty
        if ty.isConstOf ``Ty.nat then
          return some (← mkAppM ``Val.natToReal #[child], const ``Ty.real)
        if ty.isConstOf ``Ty.nnreal then
          return some (← mkAppM ``Val.nnrealToReal #[child], const ``Ty.real)
        if ty.isConstOf ``Ty.positive then
          return some (← mkAppM ``Val.positiveToReal #[child], const ``Ty.real)
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.unitInterval))
      return some (← mkAppM ``Val.intervalToReal #[child], const ``Ty.real)
    if name == `toNNReal then
      -- An operand that carries `ℝ>0` is read as a weight with no clamp. Any
      -- other operand is read at `ℝ` and clamped at zero.
      if let some (child, ty) ← observing? (elabs.val scope arguments[0]! none) then
        if (← whnfR ty).isConstOf ``Ty.positive then
          return some (← mkAppM ``Val.positiveToNNReal #[child], const ``Ty.nnreal)
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      return some (← mkAppM ``Val.toNNReal #[child], const ``Ty.nnreal)
    if name == `natFloor then
      -- The floor reads an `ℝ` operand and answers a natural, zero below zero.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      return some (← mkAppM ``Val.natFloor #[child], const ``Ty.nat)
    if name == `lgamma then
      -- `log Γ` reads an `ℝ>0` operand and answers a real.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.positive))
      return some (← mkAppM ``Val.lgamma #[child], const ``Ty.real)
    if name == `log1p then
      -- `log (1 + x)` reads an `ℝ` operand and answers a real, zero where
      -- `1 + x` is not positive.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      return some (← mkAppM ``Val.log1p #[child], const ``Ty.real)
    if name == `sin || name == `cos || name == `atan then
      -- The sine, cosine and arctangent read an `ℝ` operand and answer a real.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      let row := if name == `sin then ``Val.sin else if name == `cos then ``Val.cos else ``Val.atan
      return some (← mkAppM row #[child], const ``Ty.real)
    if name == `normalCdf then
      -- Φ reads an `ℝ` operand and answers a probability in `𝕀`.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      return some (← mkAppM ``Val.normalCdf #[child], const ``Ty.unitInterval)
    if name == `logNormalCdf then
      -- `log Φ` reads an `ℝ` operand and answers a real.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      return some (← mkAppM ``Val.logNormalCdf #[child], const ``Ty.real)
    if name == `toPositive? then
      -- The guard reads an `ℝ` operand and answers `inr` of it as an `ℝ>0`
      -- where it is positive, and `inl ()` elsewhere.
      let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
      return some (← mkAppM ``Val.toPositive #[child],
        mkApp2 (const ``Ty.sum) (const ``Ty.unit) (const ``Ty.positive))
    if name == `sqrt then
      -- The root of an `ℝ>0` operand is a value. On `ℝ` it is the computation.
      if let some (child, ty) ← observing? (elabs.val scope arguments[0]! none) then
        if (← whnfR ty).isConstOf ``Ty.positive then
          return some (← mkAppM ``Val.positiveSqrt #[child], const ``Ty.positive)
      throwErrorAt stx "`sqrt` is a value on an `ℝ>0` operand. On `ℝ` it is the computation \
        `sqrt`, which a `let x ← sqrt …` binds"
    if name == `log then
      -- The logarithm of an `ℝ>0` operand is a real value. On `ℝ` it is the computation.
      if let some (child, ty) ← observing? (elabs.val scope arguments[0]! none) then
        if (← whnfR ty).isConstOf ``Ty.positive then
          return some (← mkAppM ``Val.logPositive #[child], const ``Ty.real)
      throwErrorAt stx "`log` is a value on an `ℝ>0` operand. On `ℝ` it is the computation \
        `log`, which a `let x ← log …` binds"
    if name == `exp then
      -- `exp` is read by the expected type: a value at `ℝ>0`, and the
      -- computation at `ℝ`.
      if let some expected := expected? then
        if (← whnfR expected).isConstOf ``Ty.positive then
          let (child, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
          return some (← mkAppM ``Val.expPositive #[child], const ``Ty.positive)
      throwErrorAt stx "`exp` is a value where `ℝ>0` is expected, and the computation `exp` at \
        `ℝ`, which a `let x ← exp …` binds. Here neither reading applies"
    if (reductionOf? name).isSome then
      return some (← elabReduction stx name (← elabs.val scope arguments[0]! none))
    if name == `inl || name == `inr then
      return some (← elabInjection elabs scope stx name arguments[0]! expected?)
    if name == `thunk then
      let (code, grade, ty) ← elabs.code scope arguments[0]!
      return some (← mkAppM ``Val.thunk #[code], mkApp2 (const ``Ty.thunk) grade ty)
    if name == `tabulate then
      return some (← elabTabulate elabs scope stx arguments[0]! expected?)
  if head.isIdent && arguments.size == 3 && head.getId.eraseMacroScopes == `foldr then
    let (values, listTy) ← elabs.val scope arguments[2]! none
    let (``Ty.list, #[element]) := (← whnfR listTy).getAppFnArgs
      | throwErrorAt arguments[2]! "`foldr` needs a list, not `{← ppTy listTy}`"
    let (initial, result) ← elabs.val scope arguments[1]! expected?
    let stepTy := mkApp2 (const ``Ty.arrow) element (mkApp2 (const ``Ty.arrow) result result)
    let (step, _) ← elabs.val scope arguments[0]! (some stepTy)
    return some (← mkAppM ``Val.listFold #[step, initial, values], result)
  if head.isIdent && arguments.size == 1 &&
      (head.getId.eraseMacroScopes == `wrap || head.getId.eraseMacroScopes == `clamp) then
    let (value, ty) ← elabs.val scope arguments[0]! none
    let reduced ← whnfR ty
    let (``Ty.sum, #[outside, inside]) := reduced.getAppFnArgs
      | throwErrorAt arguments[0]! "`wrap` and `clamp` need a checked index result"
    let (``Ty.index, #[shape]) := (← whnfR inside).getAppFnArgs
      | throwErrorAt arguments[0]! "`wrap` and `clamp` need a checked index result"
    let (``List.cons, #[_, n, rest]) := (← whnfR shape).getAppFnArgs
      | throwErrorAt arguments[0]! "`wrap` and `clamp` need a rank-one checked index result"
    unless (← whnfR rest).isAppOf ``List.nil &&
        (← isDefEq outside (mkApp2 (const ``Ty.sum) inside inside)) do
      throwErrorAt arguments[0]! "`wrap` and `clamp` need a rank-one checked index result"
    let wrapped ← if head.getId.eraseMacroScopes == `wrap then
        mkAppM ``Val.wrap #[value]
      else
        try mkAppM ``Val.clamp #[value]
        catch _ => throwErrorAt stx "`clamp` needs a nonempty index extent, but `{n}` is not known to be positive"
    return some (wrapped, inside)
  if head.isIdent && arguments.size == 2 && head.getId.eraseMacroScopes == `tensorIndex then
    let (tensor, tensorTy) ← elabs.val scope arguments[0]! none
    match (← whnfR tensorTy).getAppFnArgs with
    | (``Ty.tensor, #[shape, element]) =>
      let (index, _) ← elabs.val scope arguments[1]! (some (mkApp (const ``Ty.index) shape))
      return some (← mkAppM ``Val.tensorIndex #[tensor, index], element)
    | _ =>
      throwErrorAt arguments[0]! "this value has type `{← ppTy tensorTy}`, \
        which is not a tensor type"
  let argument (stx : Syntax) (ty : Expr) := return (← elabs.val scope stx (some ty)).1
  if let some (term, .val result) ←
      elabCallWith? scope head arguments (value := true) argument then
    return some (term, result)
  elabValApp? elabs scope head arguments

/-- A value that no syntax arm of `elabValWith` matches: a sum `match`, a pair
projection, an application, a λCh variable, or a Lean escape. The caller checks
the result against the expected type. -/
def elabValOther (elabs : Elaborators) (scope : Scope) (stx : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  if let some (discriminant, leftName, leftBody, rightName, rightBody) := sumMatchParts? stx then
    return ← elabSumCases elabs scope stx discriminant leftName leftBody rightName rightBody
      expected? (value := true)
  if stx.getKind == ``Parser.Term.proj then
    let (child, childTy) ← elabs.val scope stx[0] none
    let field := stx[2]
    match (← whnfR childTy).getAppFnArgs, field.isOfKind `fieldIdx with
    | (``Ty.product, #[left, right]), true =>
      match field[0].getAtomVal with
      | "1" => return (← mkAppM ``Val.fst #[child], left)
      | "2" => return (← mkAppM ``Val.snd #[child], right)
      | _ => throwErrorAt field "a λCh pair has the fields `.1` and `.2`"
    | _, _ =>
      throwErrorAt stx "this projection reads a value of type `{← ppTy childTy}`, \
        which is not a pair type"
  if let some (head, arguments) := appParts? stx then
    if let some result ← elabValApplication? elabs scope stx head arguments expected? then
      return result
  if stx.isIdent then
    if let some index := scope.binders.findIdx? (·.name == stx.getId.eraseMacroScopes) then
      return ← mkVar scope index
    if stx.getId.eraseMacroScopes == `π then
      -- `π` is read by the expected type: a value at `ℝ>0`, and the
      -- computation at `ℝ`.
      if let some expected := expected? then
        if (← whnfR expected).isConstOf ``Ty.positive then
          return (← mkAppOptM ``Val.positivePi #[some scope.ctx], const ``Ty.positive)
      throwErrorAt stx "`π` is a value where `ℝ>0` is expected, and the computation `π` at \
        `ℝ`, which a `let x ← π` binds. Here neither reading applies"
  elabEscape scope stx expected?

/-- Elaborate a value. Returns the term and its object type. -/
def elabValWith (elabs : Elaborators) (outer : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := withRef stx do
  let scope ← outer.descend stx
  let check (result : Expr × Expr) : TermElabM (Expr × Expr) := do
    if let some expected := expected? then
      unless ← isDefEq result.2 expected do
        if let some widened ← widened? result.1 result.2 expected then return widened
        expectTy stx m!"this value" result.2 expected
    return result
  let checkedResult (result : Expr × Expr) : TermElabM (Expr × Expr) := do
    if let some expected := expected? then
      if (← whnfR expected).isAppOf ``Ty.index then
        throwErrorAt stx "checked index arithmetic returns `below`, `above`, or `inside`. \
          Match on it, or use `wrap` or `clamp`."
    check result
  if let some expanded ← expandNotation? scope ``valueNotation stx then
    return ← elabs.val scope expanded expected?
  if let some (value, ty) ← ascription? stx then
    return ← check ((← elabs.val scope value (some ty)).1, ty)
  if let some operand := negationOperand? scope stx then
    let (value, ty) ← elabs.val scope operand none
    return ← check (← negation stx value ty)
  match stx with
  | `(($inner)) => elabs.val scope inner expected?
  | `([$entries,*]) =>
    let elementHint ← match expected? with
      | some ty =>
        match (← whnfR ty).getAppFnArgs with
        | (``Ty.list, #[element]) => pure (some element)
        | _ => throwErrorAt stx "a list literal needs a list type, not `{← ppTy ty}`"
      | none => pure none
    if entries.getElems.size > depthLimit then
      throwErrorAt stx "Church list literal exceeds the surface element limit ({depthLimit})"
    let mut element? := elementHint
    let mut values : Array Expr := #[]
    for entry in entries.getElems do
      let (value, ty) ← elabs.val scope entry element?
      element? := some ty
      values := values.push value
    let some element := element?
      | throwErrorAt stx "an empty Church list needs an element type, such as `List Bool`"
    let mut result ← mkAppOptM ``Val.listNil #[some scope.ctx, some element]
    for value in values.reverse do
      result ← mkAppM ``Val.listCons #[value, result]
    check (result, mkApp (const ``Ty.list) element)
  | `($head :: $tail) =>
    let element? ← match expected? with
      | some ty =>
        match (← whnfR ty).getAppFnArgs with
        | (``Ty.list, #[element]) => pure (some element)
        | _ => pure none
      | none => pure none
    let (head, element) ← elabs.val scope head element?
    let ty := mkApp (const ``Ty.list) element
    let (tail, _) ← elabs.val scope tail (some ty)
    check (← mkAppM ``Val.listCons #[head, tail], ty)
  | `(()) => check (← mkAppOptM ``Val.unit #[some scope.ctx], const ``Ty.unit)
  | `(if $cond then $left else $right) =>
    let (cond, _) ← elabs.val scope cond (some (const ``Ty.bool))
    let (left, ty) ← elabs.val scope left expected?
    let (right, _) ← elabs.val scope right (some ty)
    return (← mkAppM ``Val.ite #[cond, left, right], ty)
  | `($left < $right) =>
    let operands ← elabOperands elabs scope left right
    -- λCh has no `<` at `ℝ≥0`, so weights compare through `ℝ`.
    let (leftTerm, rightTerm, ty) ← if (← whnfR operands.2.2).isConstOf ``Ty.nnreal then
        elabOperands elabs scope left right (some (const ``Ty.real))
      else pure operands
    let comparison ←
      match (← whnfR ty).getAppFnArgs with
      | (``Ty.unitInterval, _) => pure ``Val.intervalLt
      | (``Ty.real, _) => pure ``Val.realLt
      | (``Ty.nat, _) => pure ``Val.natLt
      | _ => throwErrorAt stx "λCh compares with `<` at `ℝ`, `𝕀` and `ℕ`, \
          not at `{← ppTy ty}`"
    check (← mkAppM comparison #[leftTerm, rightTerm], const ``Ty.bool)
  | `($left + $right) =>
    let (checked?, left?) ← elabIndexArith? elabs scope left right .add expected?
    if let some result := checked? then
      return ← checkedResult result
    if let some (positive, weight) ← elabPositivePlusWeight? elabs scope left right expected? then
      return ← check (← mkAppM ``Val.positiveAddNNReal #[positive, weight], const ``Ty.positive)
    let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected? left?
    let addition ←
      match (← whnfR ty).getAppFnArgs with
      | (``Ty.real, _) => pure ``Val.realAdd
      | (``Ty.nnreal, _) => pure ``Val.nnrealAdd
      | (``Ty.positive, _) => pure ``Val.positiveAdd
      | (``Ty.nat, _) => pure ``Val.natAdd
      | _ => throwErrorAt stx "λCh adds at `ℝ`, `ℝ≥0`, `ℝ>0` and `ℕ`, not at `{← ppTy ty}`"
    check (← mkAppM addition #[leftTerm, rightTerm], ty)
  | `($left * $right) =>
    let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected?
    let multiplication ←
      match (← whnfR ty).getAppFnArgs with
      | (``Ty.real, _) => pure ``Val.realMul
      | (``Ty.nnreal, _) => pure ``Val.nnrealMul
      | (``Ty.positive, _) => pure ``Val.positiveMul
      | _ => throwErrorAt stx "λCh multiplies at `ℝ`, `ℝ≥0` and `ℝ>0`, \
          not at `{← ppTy ty}`"
    check (← mkAppM multiplication #[leftTerm, rightTerm], ty)
  | `($left - $right) =>
    let (checked?, left?) ← elabIndexArith? elabs scope left right .sub expected?
    if let some result := checked? then
      return ← checkedResult result
    let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected? left?
    match (← whnfR ty).getAppFnArgs with
    | (``Ty.real, _) => check (← mkAppM ``Val.realSub #[leftTerm, rightTerm], ty)
    -- At `ℕ` the difference truncates at zero, as `Nat.sub` does.
    | (``Ty.nat, _) => check (← mkAppM ``Val.natSub #[leftTerm, rightTerm], ty)
    | _ => throwErrorAt stx "λCh subtracts at `ℝ` and `ℕ`, not at `{← ppTy ty}`. \
        A difference of nonnegative rationals need not be nonnegative."
  | `($left / $right) =>
    if let some (leftTerm, rightTerm) ← elabRealOverPositive? elabs scope left right expected? then
      return ← check (← mkAppM ``Val.realDivPositive #[leftTerm, rightTerm], const ``Ty.real)
    let operands ← elabOperands elabs scope left right expected?
    -- λCh has no `/` at `ℝ≥0`, so weights divide through `ℝ` and the quotient
    -- is real. Where `ℝ≥0` is expected, the refusal below names the carriers.
    let weightExpected ← match expected? with
      | some ty => pure ((← whnfR ty).isConstOf ``Ty.nnreal)
      | none => pure false
    let (leftTerm, rightTerm, ty) ←
      if (← whnfR operands.2.2).isConstOf ``Ty.nnreal && !weightExpected then
        elabOperands elabs scope left right (some (const ``Ty.real))
      else pure operands
    match (← whnfR ty).getAppFnArgs with
    | (``Ty.real, _) => check (← mkAppM ``Val.realDiv #[leftTerm, rightTerm], ty)
    | (``Ty.positive, _) => check (← mkAppM ``Val.positiveDiv #[leftTerm, rightTerm], ty)
    | _ => throwErrorAt stx "λCh divides at `ℝ` and `ℝ>0`, not at `{← ppTy ty}`"
  | `($left == $right) =>
    -- A left side at `ℕ` compares naturals, and any other compares atoms.
    let saved ← saveState
    if let some (leftTerm, leftTy) ← observing? (elabs.val scope left none) then
      if (← whnfR leftTy).isConstOf ``Ty.nat then
        let (rightTerm, _) ← elabs.val scope right (some leftTy)
        return ← check (← mkAppM ``Val.natEq #[leftTerm, rightTerm], const ``Ty.bool)
    saved.restore
    let atom := const ``Ty.atom
    let (left, _) ← elabs.val scope left (some atom)
    let (right, _) ← elabs.val scope right (some atom)
    check (← mkAppM ``Val.atomEq #[left, right], const ``Ty.bool)
  | `(($left, $right)) =>
    let (leftExpected, rightExpected) ←
      match expected? with
      | some expected =>
        match (← whnfR expected).getAppFnArgs with
        | (``Ty.product, #[left, right]) => pure (some left, some right)
        | _ => pure (none, none)
      | none => pure (none, none)
    let (left, leftTy) ← elabs.val scope left leftExpected
    let (right, rightTy) ← elabs.val scope right rightExpected
    check (← mkAppM ``Val.pair #[left, right], mkApp2 (const ``Ty.product) leftTy rightTy)
  | `(($first, $second, $rest,*)) =>
    -- A longer tuple nests to the right, as Lean reads it and as `×` nests.
    elabs.val scope (← `(($first, ($second, $rest,*)))) expected?
  | `(let $name:ident := $value; $body) =>
    let (value, argument) ← elabs.val scope value none
    let (body, result) ← elabs.val (← scope.push name.getId argument name) body expected?
    let body := mkMData (KVMap.empty.setName binderKey name.getId.eraseMacroScopes) body
    let function ← mkAppM ``Val.lam #[body]
    check (← mkAppM ``Val.app #[function, value], result)
  | `(let $name:ident : $annotation := $value; $body) =>
    let argument ← elabValueType annotation
    let (value, _) ← elabs.val scope value (some argument)
    let (body, result) ← elabs.val (← scope.push name.getId argument name) body expected?
    let body := mkMData (KVMap.empty.setName binderKey name.getId.eraseMacroScopes) body
    let function ← mkAppM ``Val.lam #[body]
    check (← mkAppM ``Val.app #[function, value], result)
  | `(fun ($name:ident : $annotation) => $body) =>
    let argument ← elabValueType annotation
    let resultExpected ← match expected? with
      | some expected =>
        match (← whnfR expected).getAppFnArgs with
        | (``Ty.arrow, #[domain, codomain]) =>
          expectTy annotation m!"this function's argument" argument domain
          pure (some codomain)
        | _ => pure none
      | none => pure none
    let (body, result) ← elabs.val (← scope.push name.getId argument name) body resultExpected
    let body := mkMData (KVMap.empty.setName binderKey name.getId.eraseMacroScopes) body
    check (← mkAppM ``Val.lam #[body], mkApp2 (const ``Ty.arrow) argument result)
  | `($tensor[$index]) =>
    let (tensor, tensorTy) ← elabs.val scope tensor none
    match (← whnfR tensorTy).getAppFnArgs with
    | (``Ty.tensor, #[shape, element]) =>
      let (index, _) ← elabs.val scope index (some (mkApp (const ``Ty.index) shape))
      check (← mkAppM ``Val.tensorIndex #[tensor, index], element)
    | _ =>
      throwErrorAt stx "`{tensor}` has type `{← ppTy tensorTy}`, which is not a tensor type"
  | _ =>
    if let some expanded ← expandListMatch? stx true then
      return ← elabs.val scope expanded expected?
    check (← elabValOther elabs scope stx expected?)

/-- A computation that no syntax arm of `elabCodeWith` matches: a sum `match`, a
named computation form, a Church call, or a Lean splice. -/
def elabCodeOther (elabs : Elaborators) (scope : Scope) (stx : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr × Expr) := do
  if let some (discriminant, leftName, leftBody, rightName, rightBody) := sumMatchParts? stx then
    let (term, _) ← elabSumCases elabs scope stx discriminant leftName leftBody rightName rightBody
      expected? (value := false)
    let some (_, .code grade ty) ← viewType (← inferType term) | unreachable!
    return (term, grade, ty)
  if let some (head, arguments) := appParts? stx then
    if head.isIdent then
      let name := head.getId.eraseMacroScopes
      if name == `prim then
        return ← elabPrim elabs scope stx arguments
      if arguments.size == 1 then
        match name with
        | `exp | `log | `sqrt =>
          -- The root and logarithm of a positive operand, and the exponential at
          -- `ℝ>0`, are values, returned. Elsewhere each is the library call at `ℝ`.
          let positive ← match expected? with
            | some ty => pure ((← whnfR ty).isConstOf ``Ty.positive)
            | none => pure false
          if name == `exp && positive then
            let (argument, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
            return (← mkAppM ``Code.ret #[← mkAppM ``Val.expPositive #[argument]],
              const ``Grade.prob, const ``Ty.positive)
          if name == `sqrt || name == `log then
            if let some (argument, ty) ← observing? (elabs.val scope arguments[0]! none) then
              if (← whnfR ty).isConstOf ``Ty.positive then
                let (row, ty) := if name == `sqrt then (``Val.positiveSqrt, ``Ty.positive)
                  else (``Val.logPositive, ``Ty.real)
                return (← mkAppM ``Code.ret #[← mkAppM row #[argument]], const ``Grade.prob,
                  const ty)
          let (argument, _) ← elabs.val scope arguments[0]! (some (const ``Ty.real))
          let function := if name == `exp then const ``RealFunction.exp
            else if name == `log then const ``RealFunction.log else const ``RealFunction.sqrt
          return (← mkAppM ``Code.realFn #[function, argument], const ``Grade.prob, const ``Ty.real)
        | `pure =>
          let (value, ty) ← elabs.val scope arguments[0]! expected?
          return (← mkAppM ``Code.ret #[value], const ``Grade.prob, ty)
        | `score =>
          let (weight, _) ← elabs.val scope arguments[0]! (some (const ``Ty.nnreal))
          return (← mkAppM ``Code.score #[weight], const ``Grade.sfin, const ``Ty.unit)
        | `normalize =>
          let (body, grade, ty) ← elabs.code scope arguments[0]! expected?
          unless ← isDefEq grade (const ``Grade.sfin) do
            throwErrorAt arguments[0]! "`normalize` takes an `sfin` computation, and this one \
              is `{← ppGrade grade}`. It is already normalized. Drop `normalize`, or write \
              `lift` inside."
          return (← mkAppM ``Code.normalize #[body], const ``Grade.prob, ty)
        | `lift =>
          let (body, grade, ty) ← elabs.code scope arguments[0]! expected?
          unless ← isDefEq grade (const ``Grade.prob) do
            throwErrorAt arguments[0]! "`lift` takes a `prob` computation, and this one is \
              already `{← ppGrade grade}`. Drop `lift`."
          return (← mkAppM ``Code.lift #[body], const ``Grade.sfin, ty)
        | `force =>
          let (value, ty) ← elabs.val scope arguments[0]! none
          match (← whnfR ty).getAppFnArgs with
          | (``Ty.thunk, #[grade, result]) =>
            return (← mkAppM ``Code.force #[value], grade, result)
          | _ =>
            throwErrorAt arguments[0]! "`force` runs a thunk, and this value has type \
              `{← ppTy ty}`"
        | `loop =>
          let attempt? := expected?.map (mkApp2 (const ``Ty.sum) (const ``Ty.unit))
          let (term, grade, ty) ← elabAttempt elabs scope arguments[0]! attempt?
          return ← loopOf scope arguments[0]! none term grade ty
        | `superpose => return ← elabBinding elabs scope stx arguments[0]! .superpose
        | `mem => return ← elabBinding elabs scope stx arguments[0]! .mem
        | `recur => return ← elabBinding elabs scope stx arguments[0]! .recur
        | _ => pure ()
      if arguments.size == 2 && name == `vmap then
        return ← elabVmap elabs scope stx arguments[0]! arguments[1]!
      if arguments.size == 2 && name == `retry then
        let (term, grade, ty) ← elabAttempt elabs scope arguments[1]! expected?
        return ← loopOf scope arguments[1]! (some arguments[0]!) term grade ty
    let argument (stx : Syntax) (ty : Expr) := return (← elabs.val scope stx (some ty)).1
    if let some (term, .code grade result) ←
        elabCallWith? scope head arguments (value := false) argument then
      return (term, grade, result)
  elabSplice elabs scope stx

/-! ## Loops

`let mut x := v` declares a variable the block may reassign, and
`for y in ys do body` runs `body` once per element of the runtime list `ys`.
The loop is the library fold itself, `HigherOrder.foldM initial step ys`, as
`loop` builds `Code.loop`. Its state is the mutable variables the body
reassigns, in declaration order: one variable is the state, several are a
right-nested pair, and none is `Unit`. The step reads the element at the head
of its context and the state beneath it, and ends by returning the state.

The fold has one grade. It is `sfin` when the initial code or the step scores
or lifts, and `prob` otherwise. The step's closing return is elaborated as a
hole whose grade is decided once the body is read: `ret` at `prob`, and
`lift (ret ·)` at `sfin`. A body that ends by reassigning returns that value.

The `let mut` declarations directly before a loop, when they declare exactly
its state, are its initial code. Otherwise the initial code returns the
state's current values. A block that ends by returning its state after the loop
is the fold itself, with no bind.

The fold node carries the mark `chFold`, whose value names the element, then
the state's variables, then whether the declarations are the initial code. The
printer reads the loop back from it. Like every mark, it is invisible to the
kernel, to `isDefEq` and to `whnfR`.
-/

/-- Metadata key under which a fold remembers how it was written. -/
def foldKey : Name := `chFold

/-- The statement that ends a loop body: the state, returned at the fold's
grade. With an assignment, that variable's component is the assigned value. -/
syntax (name := foldReturn) "ch_fold_return%" (ppSpace ident " := " term)? : doElem

/-- A mutable variable bound to one component of a loop's state. -/
syntax (name := stateComponent) "ch_state% " ident num " := " term : doElem

/-- The variable a reassignment rebinds, with its value or computation, and
whether it is a value. -/
def reassignment? (statement : Syntax) : Option (Syntax × Syntax × Bool) :=
  match statement with
  | `(doElem| $name:ident := $value:term) => some (name, value, true)
  | `(doElem| $name:ident ← $action:term) => some (name, action, false)
  | _ => none

/-- The names among `candidates` that `stx` reassigns anywhere inside it. -/
partial def reassignedIn (candidates : List Name) (stx : Syntax) (found : NameSet := {}) : NameSet :=
  let found := match reassignment? stx with
    | some (name, _, _) =>
      let name := name.getId.eraseMacroScopes
      if candidates.contains name then found.insert name else found
    | none => found
  stx.getArgs.foldl (fun found child => reassignedIn candidates child found) found

/-- A loop's state: the candidates its body reassigns, in declaration order. -/
def loopState (candidates : List Name) (body : Syntax) : List Name :=
  let found := reassignedIn candidates body
  candidates.filter found.contains

/-- `let mut` declarations, with the declared name, the optional annotation,
the value or computation, and whether it is a value. -/
def mutableDeclaration? (statement : Syntax) :
    Option (Syntax × Option Syntax × Syntax × Bool) :=
  match statement with
  | `(doElem| let mut $name:ident := $value:term) => some (name, none, value, true)
  | `(doElem| let mut $name:ident : $annotation := $value:term) =>
    some (name, some annotation, value, true)
  | `(doElem| let mut $name:ident ← $action:term) => some (name, none, action, false)
  | `(doElem| let mut $name:ident : $annotation ← $action:term) =>
    some (name, some annotation, action, false)
  | _ => none

/-- Any `let mut`, including the forms `mutableDeclaration?` refuses. -/
def declaresMutable (statement : Syntax) : Bool :=
  (statement.getKind == ``Parser.Term.doLet || statement.getKind == ``Parser.Term.doLetArrow) &&
    !statement[1].isNone

/-- The parts of `for x in xs do body`: the binder pattern, the list, the body. -/
def forParts? (statement : Syntax) : TermElabM (Option (Syntax × Syntax × Syntax)) := do
  unless statement.getKind == ``Parser.Term.doFor do return none
  let declarations := statement[1].getSepArgs
  unless declarations.size == 1 do
    throwErrorAt statement "a λCh loop runs over one list. Pair the lists first and loop \
      over the pairs."
  let declaration := declarations[0]!
  unless declaration[0].isNone do
    throwErrorAt declaration[0] "λCh has no proofs. Write `for x in xs`, without `h :`."
  unless statement[2].isNone do
    throwErrorAt statement[2] "λCh has no proofs, so a loop carries no invariant. Drop it."
  return some (declaration[1], declaration[3], statement[4])

/-- The names of a `return` of exactly the variables `names`, in order: `return x`
for one, `return (a, b, c)` for several. -/
def returnsExactly (names : List Name) (statement : Syntax) : Bool :=
  match statement with
  | `(doElem| return $value:term) =>
    match value with
    | `($single:ident) => names == [single.getId.eraseMacroScopes]
    | `(($first:ident, $others:ident,*)) =>
      (first :: others.getElems.toList).map (·.getId.eraseMacroScopes) == names
    | _ => false
  | _ => false

/-- Refuse a reassignment of `name` that this block may not make. -/
def checkReassignable (scope : Scope) (ref : Syntax) (name : Name) : TermElabM Unit := do
  if scope.frozen.contains name then
    throwErrorAt ref "only a statement of a loop body or of the block that declares \
      `{name}` may reassign it. Choose the value here and reassign once: \
      `{name} ← if c then m else pure {name}`."
  unless scope.mutable.contains name do
    if scope.binders.any (fun binder => binder.name == name && binder.slot.isSome) then
      throwErrorAt ref "`{name}` here is a `let` or a loop's element that shadows the mutable \
        `{name}`, so it cannot be reassigned. Name one of them differently."
    throwErrorAt ref "`{name}` is not mutable. Declare it `let mut {name} := …`, or \
      bind a new name."

/-- The refusals of the forms a fold cannot express. -/
def refuseLoopForm (scope : Scope) (statement : Syntax) : TermElabM Unit := do
  match statement with
  | `(doElem| break) =>
    throwErrorAt statement "λCh loops run once per element and have no `break`. Keep a flag \
      in the state, as in `done := done || c`, and let each step read it."
  | `(doElem| continue) =>
    throwErrorAt statement "λCh has no `continue`. Choose the step's new value in a value, \
      as in `x := if c then x else e`."
  | `(doElem| while $_ do $_) | `(doElem| repeat $_) =>
    throwErrorAt statement "λCh loops only over a runtime list. To retry until an attempt \
      succeeds, write `loop` with an `Option` attempt."
  | _ => pure ()
  if declaresMutable statement && (mutableDeclaration? statement).isNone then
    throwErrorAt statement "declare one mutable variable per `let mut`, by name."
  if let some (name, _, _) := reassignment? statement then
    checkReassignable scope statement name.getId.eraseMacroScopes

/-- The type of a state of `types`: a right-nested product, or `Unit`. -/
def stateType : List Expr → Expr
  | [] => const ``Ty.unit
  | [ty] => ty
  | ty :: rest => mkApp2 (const ``Ty.product) ty (stateType rest)

/-- The state's value: its components, right-nested, or `()`. -/
def stateValue (context : Expr) : List Expr → MetaM Expr
  | [] => mkAppOptM ``Val.unit #[some context]
  | [value] => return value
  | value :: rest => do mkAppM ``Val.pair #[value, ← stateValue context rest]

/-- The binder a loop's state takes: the variable itself, `state.0` for
several, and `_` for none. -/
def stateBinder : List Name → Name
  | [] => `_
  | [name] => name
  | _ => .num `state 0

/-- The statements that bind each mutable variable to its component of the
state `state`, the first component first, each at its slot. -/
def stateStatements (state : Name) (names : List Name) (slots : List Nat) :
    MacroM (List Syntax) := do
  if names.length < 2 then return []
  let mut statements := []
  let mut remaining : Term := ⟨mkIdent state⟩
  for ((name, slot), index) in (names.zip slots).zipIdx do
    let component ← if index + 1 == names.length then pure remaining else `(($remaining).1)
    let slot := Syntax.mkNumLit (toString slot)
    statements := statements ++
      [← `(doElem| ch_state% $(mkIdent name):ident $slot:num := $component)]
    remaining ← `(($remaining).2)
  return statements.map (·.raw)

/-- The mark a fold carries: whether the declarations are its initial code,
whether its initial code was lifted to the fold's grade, its element, and its
state's variables. -/
def foldMark (declared lifted : Bool) (element : Name) (names : List Name) : Name :=
  names.foldl (fun mark name => .str mark (name.toString (escape := false)))
    (.str (.str (.str .anonymous (if declared then "declared" else "current"))
      (if lifted then "lifted" else "kept")) (element.toString (escape := false)))

/-- A binding body, with its binder's name, whether that binder is mutable, and
the index of the binder it reassigns, if it is a reassignment. -/
def bindingBody (name : Name) (mutable : Bool) (body : Expr) (reassigns? : Option Nat := none) :
    Expr :=
  let data := KVMap.empty.setName binderKey name.eraseMacroScopes
  let data := if mutable then data.setBool mutableKey true else data
  mkMData (match reassigns? with | some index => data.setNat reassignsKey index | none => data) body

/-- The names a loop's element pattern binds: its identifiers, each whole. -/
partial def patternNames (pattern : Syntax) : List Name :=
  if pattern.isIdent then [pattern.getId.eraseMacroScopes]
  else pattern.getArgs.toList.flatMap patternNames

/-- Whether `stx` mentions any of `names`, as a name or a name's prefix. -/
partial def mentionsAny (names : List Name) (stx : Syntax) : Bool :=
  (stx.isIdent && names.any (·.isPrefixOf stx.getId.eraseMacroScopes)) ||
    stx.getArgs.any (mentionsAny names)

/-- The statements of a loop body, closed by the return of its state. A body
that ends by reassigning returns that value. -/
def closeBody (statements : List Syntax) : MacroM (List Syntax) := do
  if let some last := statements.getLast? then
    if let some (name, value, true) := reassignment? last then
      return statements.dropLast ++
        [(← `(doElem| ch_fold_return% $(⟨name⟩):ident := $(⟨value⟩))).raw]
  return statements ++ [(← `(doElem| ch_fold_return%)).raw]

/-- Whether `grade` is `prob`, assigning nothing. -/
def isProb (grade : Expr) : MetaM Bool :=
  withNewMCtxDepth (isDefEq grade (const ``Grade.prob))

/-- The closing return of a loop body: a hole at the fold's open grade, filled
once the body is read. With an assignment, that variable's component is the
assigned value. -/
def elabFoldReturn (elabs : Elaborators) (scope : Scope) (statement : Syntax)
    (assigned? : Option (Syntax × Syntax)) : TermElabM (Expr × Expr × Expr) := do
  let some tail := scope.foldTail |
    throwErrorAt statement "`ch_fold_return%` closes a loop body, and is not one"
  -- The assignment rebinds the variable its name reaches here. Every other
  -- component is the state variable's current value, found by its slot, so a
  -- `let` that shadows the variable's name does not change what is carried.
  let assigned ← assigned?.mapM fun (ident, value) => do
    let name := ident.getId.eraseMacroScopes
    checkReassignable scope statement name
    let some binder := scope.binders.find? (·.name == name) | unreachable!
    let (value, ty) ← elabs.val scope.nested value (some binder.ty)
    expectTy ident m!"`{name}`" ty binder.ty
    return (binder.slot, value)
  let values ← tail.slots.mapM fun slot => do
    if let some (some assignedSlot, value) := assigned then
      if assignedSlot == slot then return value
    let some index := scope.slotIndex? slot | unreachable!
    return (← mkVar scope index).1
  let value ← stateValue scope.ctx values
  let hole ← mkFreshExprMVar (some (mkApp3 (const ``Code) scope.ctx tail.grade tail.stateTy))
  tail.hole.set (some (hole, value))
  return (hole, tail.grade, tail.stateTy)

/-- The fold `for pattern in ys do body` builds, followed by `rest`.
`declarations` are the `let mut` statements that are its initial code, or none,
when the initial code returns the state's current values. -/
def elabLoop (elabs : Elaborators) (scope : Scope) (statement : Syntax)
    (declarations rest : List Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr × Expr) := do
  let some (pattern, list, body) ← forParts? statement | unreachable!
  -- Each variable of the state keeps its slot: the slot its name reaches here,
  -- or, for declarations that are the initial code, a fresh one per variable.
  let (names, slots, initial, initialGrade, stateTy) ← if declarations.isEmpty then do
      let candidates := scope.mutable.reverse.filter (!scope.frozen.contains ·)
      let names := loopState candidates body
      let slots ← names.mapM fun name => do
        let some slot := (scope.binders.find? (·.name == name)).bind (·.slot) |
          throwErrorAt statement "`{name}` is mutable but holds no variable's slot"
        pure slot
      let values ← names.mapM fun name => elabs.val scope (mkIdent name) none
      let value ← stateValue scope.ctx (values.map (·.1))
      pure (names, slots, ← mkAppM ``Code.ret #[value], const ``Grade.prob,
        stateType (values.map (·.2)))
    else do
      let parts := declarations.filterMap mutableDeclaration?
      let names := parts.map (·.1.getId.eraseMacroScopes)
      let slots := (List.range names.length).map (scope.binders.length + ·)
      let (initial, grade, ty) ← match parts with
        | [(name, annotation?, source, valueBinding)] => do
          let declared? ← annotation?.mapM elabValueType
          let (initial, grade, ty) ← if valueBinding then do
              let (value, ty) ← elabs.val scope.nested source declared?
              pure (← mkAppM ``Code.ret #[value], const ``Grade.prob, ty)
            else elabs.code scope.nested source declared?
          if let some declared := declared? then
            expectTy (annotation?.getD name) m!"`{name.getId}`" ty declared
          pure (initial, grade, ty)
        | _ => do
          let statements ← parts.mapM fun (name, annotation?, source, valueBinding) => do
            let name : Ident := ⟨name⟩
            let source : Term := ⟨source⟩
            match annotation?, valueBinding with
            | none, true => `(doElem| let $name:ident := $source:term)
            | some annotation, true => `(doElem| let $name:ident : $(⟨annotation⟩) := $source:term)
            | none, false => `(doElem| let $name:ident ← $source:term)
            | some annotation, false => `(doElem| let $name:ident : $(⟨annotation⟩) ← $source:term)
          let variables : Array Term := parts.toArray.map (⟨·.1⟩)
          let tuple ← `(doElem| return ($(variables[0]!), $(variables.extract 1),*))
          elabs.seq scope.nested (statements.map (·.raw) ++ [tuple.raw]) none
      pure (names, slots, initial, grade, ty)
  let (ys, listTy) ← elabs.val scope.nested list none
  let element ← mkFreshExprMVar (some tyConst)
  unless ← isDefEq listTy (mkApp (const ``Ty.list) element) do
    throwErrorAt list "`for` runs over a runtime list, and this value has type \
      `{← ppTy listTy}`. Over a tensor, map with `vmap`."
  let element ← instantiateMVars element
  -- The step: the element over the state over this block's context.
  let grade ← mkFreshExprMVar (some gradeConst)
  let hole ← IO.mkRef (none : Option (Expr × Expr))
  let stateName := stateBinder names
  -- The step unpacks the state after binding the element, so an element that
  -- binds a state variable's name would be shadowed by it.
  if let some name := names.find? (patternNames pattern).contains then
    throwErrorAt pattern "the loop's element binds `{name}`, which the loop also carries as \
      state, so the body could not reassign it. Name the element differently."
  let tail : FoldTail :=
    { names := names, slots := slots, stateTy := stateTy, grade := grade, hole := hole }
  let base : Scope := { scope with mutable := [], loopBody := true, foldTail := some tail }
  let stepScope ← base.push stateName stateTy statement (mutable := names.length == 1)
    (slot := if names.length == 1 then slots.head? else none)
  let (elementName, unpack) ← if pattern.isIdent then
      pure (pattern.getId.eraseMacroScopes, [])
    else if pattern.getKind == ``Parser.Term.hole then pure (`_, [])
    else do
      let elementName := Name.num `element 0
      pure (elementName,
        [(← `(doElem| let $(⟨pattern⟩):term := $(mkIdent elementName):ident)).raw])
  let stepScope ← stepScope.push elementName element pattern
  let statements := unpack ++ (← liftMacroM (stateStatements stateName names slots)) ++
    (← liftMacroM (closeBody (doElems body)))
  let (step, stepGrade, _) ← elabs.seq stepScope statements none
  let some (hole, value) ← hole.get | unreachable!
  -- The fold's grade, decided once: `prob` when nothing in it scores or lifts.
  let initialProb ← isProb initialGrade
  let saved ← saveState
  let prob ← pure initialProb <&&> isDefEq grade (const ``Grade.prob) <&&> isProb stepGrade
  unless prob do
    saved.restore
    unless ← isDefEq grade (const ``Grade.sfin) do
      throwErrorAt statement "this loop's grade is `{← ppGrade grade}`, not `prob` or `sfin`"
  let returned ← mkAppM ``Code.ret #[value]
  unless ← isDefEq hole (← if prob then pure returned else mkAppM ``Code.lift #[returned]) do
    throwErrorAt statement "this loop body does not return its state"
  let initial ← if !prob && initialProb then mkAppM ``Code.lift #[initial] else pure initial
  let grade := const (if prob then ``Grade.prob else ``Grade.sfin)
  let fold ← mkAppOptM ``HigherOrder.foldM
    #[none, some grade, none, none, some initial, some (← instantiateMVars step), some ys]
  let element := if elementName.isNum then `element else elementName
  let fold := mkMData (KVMap.empty.setName foldKey
    (foldMark (!declarations.isEmpty) (!prob && initialProb) element names)) fold
  -- What follows reads the state the fold returns.
  match rest with
  | [] =>
    unless names.isEmpty do
      throwErrorAt statement "a block cannot end in a loop that has a state. Return the state \
        after it, as in `return {names.head!}`."
    return (fold, grade, stateTy)
  | [last] => if returnsExactly names last then return (fold, grade, stateTy)
  | _ => pure ()
  let after ← scope.push stateName stateTy statement (mutable := names.length == 1)
    (slot := if names.length == 1 then slots.head? else none)
  let statements := (← liftMacroM (stateStatements stateName names slots)) ++ rest
  let (body, right, result) ← elabs.seq after statements expected?
  let body := bindingBody stateName (names.length == 1) body
  return (← mkAppM ``Code.bind #[fold, body], mkApp2 (const ``Grade.join) grade right, result)

/-- Elaborate a computation. Returns the term, its grade, and its result type. -/
def elabCodeWith (elabs : Elaborators) (outer : Scope) (stx : Syntax)
    (expected? : Option Expr := none) : TermElabM (Expr × Expr × Expr) :=
  withRef stx do
  let scope ← outer.descend stx
  if let some expanded ← expandNotation? scope ``codeNotation stx then
    return ← elabs.code scope expanded expected?
  if stx.isIdent && stx.getId.eraseMacroScopes == `π then
    -- At `ℝ>0` π is the value, returned. Elsewhere it is the library call at `ℝ`.
    if let some expected := expected? then
      if (← whnfR expected).isConstOf ``Ty.positive then
        return (← mkAppM ``Code.ret #[← mkAppOptM ``Val.positivePi #[some scope.ctx]],
          const ``Grade.prob, const ``Ty.positive)
    let zero ← mkAppOptM ``Val.real #[some scope.ctx, some (← mkNumeral (const ``Rat) 0)]
    return (← mkAppM ``Code.realFn #[const ``RealFunction.pi, zero], const ``Grade.prob,
      const ``Ty.real)
  if stx.isIdent && stx.getId.eraseMacroScopes == `uniform &&
      !(scope.binders.any (·.name == `uniform)) then
    return (← mkAppOptM ``Uniform #[some scope.ctx], const ``Grade.prob, const ``Ty.unitInterval)
  match stx with
  | `(($inner)) => elabs.code scope inner expected?
  | `(do $seq) => elabs.seq scope (doElems seq) expected?
  | `(if $_ then $_ else $_) =>
    throwErrorAt stx "λCh has no computation-level `if`. Branch inside a value, as in \
      `return if c then a else b`, or case on a sum."
  | _ =>
    if let some expanded ← expandListMatch? stx false then
      return ← elabs.code scope expanded expected?
    elabCodeOther elabs scope stx expected?

/-- A statement sequence. Every statement but the last binds. -/
def elabSeqWith (elabs : Elaborators) (scope : Scope) (statements : List Syntax)
    (expected? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) := match statements with
  | [] => throwError "an empty block has no result"
  | [last] => withRef last do
    refuseLoopForm scope last
    match last with
    | `(doElem| ch_fold_return%) => return ← elabFoldReturn elabs scope last none
    | `(doElem| ch_fold_return% $name:ident := $value) =>
      return ← elabFoldReturn elabs scope last (some (name, value))
    | _ => pure ()
    if (← forParts? last).isSome then
      return ← elabLoop elabs scope last [] [] expected?
    if let some replaced ← expandStatement? scope last then
      return ← elabs.seq scope replaced expected?
    rejectBranching last
    match last with
    | `(doElem| return $value:term) =>
      let (value, ty) ← elabs.val scope.nested value expected?
      return (← mkAppM ``Code.ret #[value], const ``Grade.prob, ty)
    | `(doElem| $action:term) => elabs.code scope.nested action expected?
    | _ =>
      if (reassignment? last).isSome then
        throwErrorAt last "a reassignment binds for the statements after it, and none \
          follow. End the block with `return` of the value."
      throwErrorAt last "a block must end in a computation or `return`"
  | statement :: rest => withRef statement do
    refuseLoopForm scope statement
    let bindTo (name : Name) (ref : Syntax) (annotation? : Option Syntax) (action : Syntax)
        (valueBinding : Bool := false) (mutable : Bool := false)
        (fixed? : Option Expr := none) (slot : Option Nat := none)
        (reassigns? : Option Nat := none) : TermElabM (Expr × Expr × Expr) := do
      let declared? ← match annotation? with
        | some annotation => some <$> elabValueType annotation
        | none => pure fixed?
      let (source, left, first) ← if valueBinding then do
          let (value, ty) ← elabs.val scope.nested action declared?
          pure (← mkAppM ``Code.ret #[value], const ``Grade.prob, ty)
        else elabs.code scope.nested action declared?
      if let some declared := declared? then
        expectTy (annotation?.getD ref) m!"`{name}`" first declared
      let (body, right, result) ← elabs.seq (← scope.push name first ref mutable slot) rest expected?
      -- The binder's name rides along as metadata. The kernel and `isDefEq` ignore it.
      let body := bindingBody name mutable body reassigns?
      return (← mkAppM ``Code.bind #[source, body], mkApp2 (const ``Grade.join) left right, result)
    if (← forParts? statement).isSome then
      return ← elabLoop elabs scope statement [] rest expected?
    if let some (name, annotation?, source, valueBinding) := mutableDeclaration? statement then
      -- A run of `let mut` that declares exactly the next loop's state is its
      -- initial code, unless the loop's list reads a declared name: the list is
      -- elaborated before the declarations, so it must not need them.
      let run := statements.takeWhile (mutableDeclaration? · |>.isSome)
      if let loop :: following := statements.drop run.length then
        if let some (_, list, body) ← forParts? loop then
          let declared := run.filterMap mutableDeclaration? |>.map (·.1.getId.eraseMacroScopes)
          let candidates := scope.mutable.reverse.filter (!scope.frozen.contains ·) ++ declared
          if loopState candidates body == declared && !mentionsAny declared list then
            return ← elabLoop elabs scope loop run following expected?
      return ← bindTo name.getId name annotation? source valueBinding (mutable := true)
        (slot := some scope.binders.length)
    if let some (name, source, valueBinding) := reassignment? statement then
      let some index := scope.binders.findIdx? (·.name == name.getId.eraseMacroScopes) |
        unreachable!
      let binder := scope.binders[index]!
      return ← bindTo binder.name name none source valueBinding (mutable := true)
        (fixed? := some binder.ty) (slot := binder.slot) (reassigns? := some index)
    if let `(doElem| ch_state% $name:ident $slot:num := $value) := statement then
      return ← bindTo name.getId name none value (valueBinding := true) (mutable := true)
        (slot := some slot.getNat)
    if let some replaced ← expandStatement? scope statement then
      return ← elabs.seq scope (replaced ++ rest) expected?
    rejectBranching statement
    match statement with
    | `(doElem| let $name:ident ← do $seq) => bindTo name.getId name none (← `(do $seq))
    | `(doElem| let $name:ident : $annotation ← do $seq) =>
      bindTo name.getId name (some annotation) (← `(do $seq))
    | `(doElem| let $name:ident ← $action:term) => bindTo name.getId name none action
    | `(doElem| let $name:ident : $annotation ← $action:term) =>
      bindTo name.getId name (some annotation) action
    | `(doElem| let $name:ident := $value) =>
      bindTo name.getId name none value (valueBinding := true)
    | `(doElem| let $name:ident : $annotation := $value) =>
      bindTo name.getId name (some annotation) value (valueBinding := true)
    | `(doElem| return $_) =>
      if scope.loopBody then
        throwErrorAt statement "a loop body has no `return`: each step's result is its state. \
          Reassign the state, and return after the loop."
      throwErrorAt statement "`return` ends a block. λCh has no early exit."
    | `(doElem| $action:term) => bindTo `_ statement none action
    | _ => throwErrorAt statement "this `do` form is not part of λCh. A block is a sequence of \
        `let x := v`, `let x ← c`, and `c`, ending in a computation or `return v`."

mutual

/-- Tie the knot: each entry point runs its body with all three entry points as
callbacks. The lambdas restore the defaulted argument that a function value drops. -/
partial def elabVal (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) :=
  elabValWith ⟨elabVal, fun s x e => elabCode s x e, fun s x e => elabSeq s x e⟩
    scope stx expected?

partial def elabCode (scope : Scope) (stx : Syntax) (expected? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) :=
  elabCodeWith ⟨elabVal, fun s x e => elabCode s x e, fun s x e => elabSeq s x e⟩
    scope stx expected?

partial def elabSeq (scope : Scope) (statements : List Syntax) (expected? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) :=
  elabSeqWith ⟨elabVal, fun s x e => elabCode s x e, fun s x e => elabSeq s x e⟩
    scope statements expected?

end

/-! ## The term syntax -/

syntax chName := ident <|> "_"
syntax chNames := "[" chName,* "]"
/-- `ch% program` elaborates Lean `do` syntax to a `Phrase`. `ch% x, y ⊢ program`
names the innermost entries of the declared context, outermost first, as a
textbook writes `Γ, x : σ, y : τ ⊢`.

The bracketed list `[y, x] ⊢` after `ch%` named the context innermost first.
It stays in the grammar only so that it fails with the reordered form instead
of changing meaning. Both prefixes are inline sequences that begin with a token
or a name, so a quoted `ch% $body` never reads its antiquotation as a name list. -/
syntax (name := chTerm) "ch% " (atomic(chNames " ⊢ ") <|> atomic(chName,+ " ⊢ "))? term : term

/-- A name as a `ch%` list writes it. -/
def chNameText (name : Syntax) : String :=
  if name[0].isIdent then name[0].getId.eraseMacroScopes.toString else "_"

def gradeAdvice (actual expected : Expr) : MetaM MessageData := do
  let actual ← whnf actual
  let expected ← whnf expected
  if actual.isConstOf ``Grade.sfin && expected.isConstOf ``Grade.prob then
    return m!"This block scores or lifts, so its grade is `sfin`, and the declared type asks \
      for `prob`. `normalize` turns an `sfin` block into a `prob` one."
  if actual.isConstOf ``Grade.prob && expected.isConstOf ``Grade.sfin then
    return m!"This block has grade `prob`, and the declared type asks for `sfin`. Write `lift` \
      in front of it."
  return m!"This block has grade `{← ppGrade actual}`, and the declared type asks for \
    `{← ppGrade expected}`."

/-- `ch%` read through the given recursive elaborators. A module that adds
value forms passes elaborators that fall back to these for every other form,
so the context and type rules stay here. -/
def elabChTermWith (elabs : Elaborators) : TermElab := fun stx expectedType? => do
  tryPostponeIfNoneOrMVar expectedType?
  let some expectedType := expectedType?
    | throwError "`ch%` reads its context from the expected type. Ascribe one: \
        `(ch% … : Code [] .prob .bool)`."
  let some (context, view) ← viewType expectedType
    | throwError "`ch%` builds a `Val` or a `Code`, but the expected type is{indentExpr expectedType}"
  -- The names are written outermost first. Binding walks the context from its head.
  let names ←
    if stx[1].isNone then pure #[]
    else
      -- The prefix is a group of the list and the turnstile.
      let form := stx[1][0][0]
      if form.getKind == ``chNames then
        let written := form[1].getSepArgs.reverse.map chNameText
        throwErrorAt form "λCh names a context outermost first, without brackets. Write \
          `ch% {", ".intercalate written.toList} ⊢ …`."
      pure form.getSepArgs.reverse
  let mut base ← whnfR context
  let mut outer : Array Binder := #[]
  for name in names do
    match base.getAppFnArgs with
    | (``List.cons, #[_, ty, rest]) =>
      let id := if name[0].isIdent then name[0].getId else `_
      refuseReserved id name
      outer := outer.push { name := id, ty, ref := name }
      base ← whnfR rest
    | _ => throwErrorAt name "the declared context {← ppCtx context} has \
        {if outer.size == 1 then "one entry" else s!"{outer.size} entries"}, so `{name}` names \
        nothing"
  let scope : Scope := { binders := outer.toList, base }
  let body := stx[2]
  match view with
  | .val ty =>
    let (value, _) ← elabs.val scope body (some ty)
    ensureHasType expectedType value
  | .code grade ty =>
    let (code, actualGrade, actualTy) ← elabs.code scope body (some ty)
    expectTy body m!"this block's result" actualTy ty
    unless ← isDefEq actualGrade grade do
      throwErrorAt body (← gradeAdvice actualGrade grade)
    ensureHasType expectedType code
  | .args _ =>
    throwError "`ch%` builds a `Val` or a `Code`. An argument tuple is written inside `prim`."
  | .other => throwError "`ch%` builds a `Val` or a `Code`, not an argument tuple"

@[term_elab chTerm] def elabChTerm : TermElab :=
  elabChTermWith ⟨elabVal, fun s x e => elabCode s x e, fun s x e => elabSeq s x e⟩

/-! ## Named declarations -/

syntax chParameter := "(" ident " : " term ")"

/-- `ch def` writes this around a parameterized computation's body. It records
the declared parameter names on the elaborated term, so a call that leaves a
parameter without an argument can name it. The mark is transparent to the
kernel, as every mark the elaborator leaves is. -/
syntax (name := chParameters) "ch_parameters% " chNames term : term

@[term_elab chParameters] def elabChParameters : TermElab := fun stx expectedType? => do
  let mut declared := Name.anonymous
  for name in stx[1][1].getSepArgs do
    declared := Name.mkStr declared
      (if name[0].isIdent then name[0].getId.eraseMacroScopes.toString else "_")
  return mkMData (KVMap.empty.setName parameterKey declared)
    (← elabTerm stx[2] expectedType?)

/-- A named Church declaration. Parameters are object-language value binders.

`ch def f (x : τ) : σ := v` declares the closed function `⊢ τ → σ`, and with no
parameters `ch def f : Prob σ := m` declares a closed computation. `⊢` declares
a term in the context of its parameters, outermost first: `ch def f (x : τ) ⊢ σ`
is the open value `[τ] ⊢ σ`, and `ch def f (x : τ) ⊢ Prob σ` the open
computation `[τ] ⊢ Prob σ`, which a call substitutes into. λCh has no function
into a computation, so a `:` before `Prob σ` after parameters fails with its `⊢`
form.
Lean declaration modifiers and doc comments pass through to the generated
ordinary definition, which is registered as a spelling: a `derive` rule match
may take its equation once. It is also tagged `chDeclared`, so a check can tell
a program written in the surface from a tree built by hand. -/
syntax (name := chDeclaration) declModifiers "ch" "def" ident
  chParameter* " : " term " := " term : command

/-- `ch def f (x : τ) ⊢ σ := v` declares a term in the context of its parameters. -/
syntax (name := chOpenDeclaration) declModifiers "ch" "def" ident
  chParameter* " ⊢ " term " := " term : command

/-- The grade and result type that `Prob σ` or `Measure σ` names. -/
def computationResult? (result : Term) : MacroM (Option (Term × Term)) := do
  let some (head, arguments) := appParts? result | return none
  unless head.isIdent && (head.getId == `Prob || head.getId == `Measure) do return none
  unless arguments.size == 1 do
    Macro.throwErrorAt result "`Prob` and `Measure` take one Church result type"
  let grade ← if head.getId == `Prob then `(RePPL.Ch.Grade.prob) else `(RePPL.Ch.Grade.sfin)
  return some (grade, ⟨arguments[0]!⟩)

/-- The written modifiers with `@[chDeclared, spelling]` added to their
attributes, so the declared program is tagged as declared by `ch def`
(`RePPL.Ch.Provenance`) and registered as a spelling, which a rule match may
take once (`RePPL.Ch.Spelling`). The tag comes first, so the spelling is not
recorded as one a user registered. A declaration that fails to elaborate
registers nothing. -/
def withDeclarationTags (modifiers : TSyntax ``Parser.Command.declModifiers) :
    MacroM (TSyntax ``Parser.Command.declModifiers) := do
  let tags := #[← `(Parser.Term.attrInstance| chDeclared),
    ← `(Parser.Term.attrInstance| spelling)]
  let written := modifiers.raw[1]
  let attributes ← if written.getNumArgs == 0 then
      `(Parser.Term.attributes| @[$tags,*])
    else
      let `(Parser.Term.attributes| @[$instances,*]) := written[0] | Macro.throwUnsupported
      `(Parser.Term.attributes| @[$(instances.getElems ++ tags),*])
  return ⟨modifiers.raw.setArg 1 (mkNullNode #[attributes])⟩

/-- A declaration in the context of its parameters, outermost first. Its body
reads them as ordinary variables. -/
def openDeclaration (modifiers : TSyntax ``Parser.Command.declModifiers) (name : Ident)
    (parameters : Array (TSyntax ``chParameter)) (result body : Term) : MacroM Syntax := do
  if parameters.size > depthLimit then
    Macro.throwErrorAt name "Church declaration exceeds the surface parameter limit"
  let mut entries : Array Term := #[]
  let mut declared : Array (TSyntax ``chName) := #[]
  for parameter in parameters do
    let `(chParameter| ($argument:ident : $annotation)) := parameter
      | Macro.throwUnsupported
    entries := entries.push (← typeSyntax annotation)
    declared := declared.push (← `(chName| $argument:ident))
  -- A `Ctx` runs head first, so the last parameter is its head.
  let context ← `(([$entries.reverse,*] : RePPL.Ch.Ctx))
  let judgment ← match ← computationResult? result with
    | some (grade, ty) => `(RePPL.Ch.Code $context $grade $(← typeSyntax ty))
    | none => `(RePPL.Ch.Val $context $(← typeSyntax result))
  if parameters.isEmpty then
    return ← `($modifiers:declModifiers def $name : $judgment := ch% $body)
  `($modifiers:declModifiers def $name : $judgment :=
    ch_parameters% [$declared,*] (ch% $declared,* ⊢ $body))

@[macro chOpenDeclaration] def expandOpenDeclaration : Macro := fun stx => do
  match stx with
  | `($modifiers:declModifiers ch def $name:ident $parameters:chParameter* ⊢ $result := $body) =>
    openDeclaration (← withDeclarationTags modifiers) name parameters result body
  | _ => Macro.throwUnsupported

@[macro chDeclaration] def expandDeclaration : Macro := fun stx => do
  match stx with
  | `($modifiers:declModifiers ch def $name:ident $parameters:chParameter* : $result := $body) =>
    let modifiers ← withDeclarationTags modifiers
    if parameters.size > depthLimit then
      Macro.throwErrorAt name "Church declaration exceeds the surface parameter limit"
    if let some (grade, ty) ← computationResult? result then
      unless parameters.isEmpty do
        let written (part : Syntax) : String := (part.reprint.getD "…").trimAscii.toString
        let header := " ".intercalate (parameters.toList.map (written ·.raw))
        Macro.throwErrorAt stx[5] s!"a `:` after parameters declares a closed function, and \
          λCh has no function into a computation. Declare the computation in the context of \
          its parameters: `ch def {name.getId} {header} ⊢ {written result}`."
      return ← `($modifiers:declModifiers def $name : RePPL.Ch.Code [] $grade $(← typeSyntax ty) :=
        ch% $body)
    let mut ty ← typeSyntax result
    let mut value := body
    for parameter in parameters.reverse do
      let `(chParameter| ($argument:ident : $annotation)) := parameter
        | Macro.throwUnsupported
      let domain ← typeSyntax annotation
      ty ← `(RePPL.Ch.Ty.arrow $domain $ty)
      value ← `(fun ($argument : $domain) => $value)
    `($modifiers:declModifiers def $name : RePPL.Ch.Val [] $ty := ch% $value)
  | _ => Macro.throwUnsupported

end RePPL.Ch.Surface
