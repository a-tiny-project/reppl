import RePPL.Ag.Templates.Requests
import RePPL.Ag.Continuous.Encoding
import RePPL.Ag.Continuous.Estimate
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Presentation
import RePPL.Ch.Arguments
import RePPL.Ch.Surface

/-! The `template` command, and the requests templates and user goals share.

A template is a derivation rule whose conclusion is a fixed Church program with
holes. The author writes its five parts, and the command expands them into the
definition `cut_with` applies:

```lean
template mh {X} {model : X} : InvariantSampler model where
  parameters  (proposal : X ⊢ Prob X) {reference : Measure X}
  premises    (targetDensity : Density model reference)
              (proposalDensity : Density proposal reference)
  obligations (referenceFinite : ∀ parameter, Measure.SFinite (reference parameter))
  body        x ⊢ do
                let y ← proposal x
                …
```

* **The subject.** Every template is about programs in one outer context,
  read at parameters through one encoding. The command binds that plumbing
  implicitly, under the names `α`, `source`, `context`, `environment` and
  `encoding`, which a contract's proof may read. A judgment in a
  template omits the outer context: `X ⊢ Prob X` is `(context, X) ⊢ Prob X`,
  `K, B ⊢ Prob B` is `(context, K, B) ⊢ Prob B`, and `⊢ Measure C` is
  `context ⊢ Measure C`.
* **Carriers and header programs.** A type variable `{X}` is a Church type with a measurable
  carrier. The carrier is a proof (`FirstOrder X`), bound hygienically as
  `XType`, so the author never names it, and `⌊τ⌋` is the carrier of any type built from type variables. A
  carrier no binder's type mentions is dropped, since no caller could supply
  it.
  A header binder `{model : X}` is a computation of type `X` at an inferred
  grade. Its grade is implicit, so one template applies to both `Prob` and
  `Measure` models.
* **Requests.** A premise's type is a request of a program: `InvariantSampler
  p`, `WeightedSampler p`, `Move p p' (count := n)`, `Density p ν`,
  `ExactSampler p` and `Interpreted p`. `WeightedSampler p (count := n)` asks
  for a population of `n` lanes. A request is asked under the program's own
  bound values: a program in `(context, K)` is read at a parameter together
  with a `K` (`Encoding.extend`). A reference declared at fewer bound values
  is read through the first projection. `Density p (law q)` takes `q`'s law as
  the reference, from an `Interpreted q` premise. The same names are goal types
  outside a template, where the subject is the program's closed context read
  at itself. The names are constants in `RePPL.Ag.Templates`, not keywords.
* **References.** A parameter `{reference : Measure X}` is a kernel from the
  parameters to `X`, and `{reference : K → Measure B}` one from the
  parameters and a `K`.
* **The body.** The body is a Church program in which a premise's name stands
  for its code. It is written as `ch%` reads a program, without the `ch%`:
  `x ⊢ do …` names the conclusion's bound values, and `do …` binds none. That
  code is the premise's hole, filled when `derive` answers the premise. The
  command declares the body as `<name>.body`, over the parameters and the
  holes alone.
* **The contract.** `contract by tac` proves that the body answers the
  conclusion whenever the premises are answered and the obligations hold. It
  is declared as the theorem `<name>.contract`. `contract from t` takes the
  answer `t` built from other templates, and without a `body` the template is
  that answer. A contract whose proof needs lemmas about `<name>.body` is
  written after them as a separate `contract <name> by tac` command.

The generated definition binds, in order: the subject, the type variables and
their carriers, the header's programs, the parameters, the premises and the
obligations, under the names written. `cut_with` tags each open binder by that
name. Its ledger appends the premises' ledgers in declaration order.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates.Command

open Lean Elab Term Meta Command
open RePPL.Ch RePPL.Ch.Semantics

/-! ### Carriers -/

/-- The carrier of a Church type: a hypothesis for a type variable, the
constructor for a type built from carriers, and a decision for a closed type. -/
partial def carrierOf (ty : Expr) : TermElabM Expr := do
  let ty ← instantiateMVars ty
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← instantiateMVars declaration.type
    if type.isAppOfArity ``FirstOrder 1 then
      if ← withNewMCtxDepth (isDefEq type.appArg! ty) then
        return declaration.toExpr
  match (← whnfR ty).getAppFnArgs with
  | (``Ty.product, #[left, right]) =>
    mkAppM ``FirstOrder.product #[← carrierOf left, ← carrierOf right]
  | (``Ty.sum, #[left, right]) => mkAppM ``FirstOrder.sum #[← carrierOf left, ← carrierOf right]
  | (``Ty.list, #[element]) => mkAppM ``FirstOrder.list #[← carrierOf element]
  | (``Ty.tensor, #[shape, element]) =>
    mkAppM ``FirstOrder.tensor #[shape, ← carrierOf element]
  | _ =>
    let tySyntax ← exprToSyntax ty
    let evidence ← elabTermEnsuringType
      (← `((RePPL.Ch.Semantics.FirstOrder.of_isSome rfl : RePPL.Ch.Semantics.FirstOrder $tySyntax)))
      none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars evidence

/-- `carrier% τ` is the carrier of the Church type `τ`. -/
syntax (name := carrierTerm) "carrier% " term:max : term

/-- `⌊τ⌋` is the carrier of the Church type `τ`, as a contract's proof writes it. -/
syntax:max (name := carrierBrackets) "⌊" term "⌋" : term

@[term_elab carrierTerm, term_elab carrierBrackets]
def elabCarrier : TermElab := fun stx _ => do
  let ty ← elabTermEnsuringType (← `(ty% $(⟨stx[1]⟩))) (some (Lean.mkConst ``Ty))
  carrierOf ty

/-! ### The subject -/

/-- Parameters, their encoding into a context, and the carriers of that
context: the plumbing every request states. -/
structure Subject where
  source : Expr
  context : Expr
  environment : Expr
  encoding : Expr
  deriving Inhabited

/-- The template's subject, from the binders the command introduced by name. -/
def templateSubject? : TermElabM (Option Subject) := do
  let context := (← getLCtx)
  let find (name : Name) := context.findFromUserName? name
  let some source := find `source | return none
  let some outer := find `context | return none
  let some environment := find `environment | return none
  let some encoding := find `encoding | return none
  unless ← isDefEq outer.type (Lean.mkConst ``Ctx) do return none
  return some ⟨source.toExpr, outer.toExpr, environment.toExpr, encoding.toExpr⟩

/-- The subject of a closed user goal: the empty context, read at itself. -/
def closedSubject (context : Expr) : TermElabM Subject := do
  let some entries ← Surface.ctxEntries? context
    | throwError "a request outside a template reads its program's context from the \
        program, and{indentExpr context}\nis not a literal context"
  let mut built := mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``Ty)
  let mut environment ← mkExpectedTypeHint (Lean.mkConst ``True.intro)
    (mkApp (Lean.mkConst ``FirstOrderContext) built)
  for entry in entries.reverse do
    environment ← mkAppOptM ``FirstOrderContext.cons
      #[some built, some entry, some (← carrierOf entry), some environment]
    built := Surface.consCtx entry built
  let source ← mkAppOptM ``FirstOrderContext.space #[some context, some environment]
  let encoding ← mkAppOptM ``RePPL.Ag.Continuous.Encoding.closed #[some context, some environment]
  return ⟨source, context, environment, encoding⟩

/-- The subject one bound value deeper: parameters paired with a value of
`ty`, and the context extended by it, through `Encoding.extend`. -/
def Subject.extend (subject : Subject) (ty : Expr) : TermElabM Subject := do
  let carrier ← carrierOf ty
  let source ← mkAppM ``Problib.Measure.Space.product
    #[subject.source, ← mkAppM ``FirstOrder.space #[carrier]]
  let environment ← mkAppM ``FirstOrderContext.cons #[carrier, subject.environment]
  let encoding ← mkAppOptM ``RePPL.Ag.Continuous.Encoding.extend
    #[none, some subject.source, some subject.context, some subject.environment, some ty,
      some carrier, some subject.encoding]
  return ⟨source, Surface.consCtx ty subject.context, environment, encoding⟩

/-- The subjects a request about a program in `context` is asked at: the
template's subject, then one deeper for each bound value the program's context
adds, ending at the program's own. Outside a template the chain starts at the
empty context. -/
def subjectsFor (context : Expr) : TermElabM (Array Subject) := do
  let (subject, entries) ← match ← templateSubject? with
    | none =>
      let some entries ← Surface.ctxEntries? context
        | throwError "a request outside a template reads its program's context from the \
            program, and{indentExpr context}\nis not a literal context"
      pure (← closedSubject (mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``Ty)),
        entries)
    | some subject =>
      let some entries ← Surface.openEntries? context subject.context
        | throwError "this program's context{indentExpr context}\ndoes not extend the \
            template's outer context{indentExpr subject.context}"
      pure (subject, entries)
  let mut subjects := #[subject]
  for entry in entries.reverse do
    subjects := subjects.push (← subjects.back!.extend entry)
  return subjects

/-! ### Requests

The request names are ordinary constants in `RePPL.Ag.Templates`, so they
reserve no keyword and a local of the same name shadows them. Applied to
programs, they elaborate to the request's answer type (`elabRequest`), and an
answer type prints as the request it answers (`delabRequest`). -/

/-- The type of a request name. A name is a constant of this type, and the
catalog (`catalog`) gives each name its rows. -/
structure RequestName where

/-- `InvariantSampler p`: a Markov step, as Church code over `p`'s value, that
leaves `p`'s measure invariant at every parameter. -/
def _root_.RePPL.Ag.Templates.InvariantSampler : RequestName := {}

/-- `WeightedSampler p`: weighted draws properly weighted for `p`'s unnormalized
measure at every parameter. `WeightedSampler p (count := n)`: `n` weighted
lanes whose expected empirical measure is `p`'s unnormalized measure. -/
def _root_.RePPL.Ag.Templates.WeightedSampler : RequestName := {}

/-- `Move p p' (count := n)`: a program on populations of `n` lanes that
carries every population invariant for `p` to one for `p'`. -/
def _root_.RePPL.Ag.Templates.Move : RequestName := {}

/-- `Density p`: Church code for a finite density against the result type's
stock. `Density p ν` states a reference explicitly.
`Density p (law q)` takes `q`'s law as the reference. -/
def _root_.RePPL.Ag.Templates.Density : RequestName := {}

/-- `DensityEstimate p` uses the result type's stock; `DensityEstimate p ν`
states a reference. Both ask for random code, read at a point, whose mean
there is a density of `p` against `ν`. `DensityEstimate p (law q)` takes `q`'s
law as the reference. -/
def _root_.RePPL.Ag.Templates.DensityEstimate : RequestName := {}

/-- `ReciprocalSampler p ν`: weighted draws properly weighted for `ν` restricted
to where `p`'s density against it is positive, with that density finite at
almost every point of `ν`. -/
def _root_.RePPL.Ag.Templates.ReciprocalSampler : RequestName := {}

/-- `Mass p`: Church code for `p`'s mass, the integral of 1 under its measure,
at every parameter. -/
def _root_.RePPL.Ag.Templates.Mass : RequestName := {}

/-- `ExactSampler p`: a Church sampler whose law is `p`'s. -/
def _root_.RePPL.Ag.Templates.ExactSampler : RequestName := {}

/-- `NormalizedSampler p`: a Church sampler, given `p`'s mass as one more
parameter, whose law is `p`'s measure divided by that mass. Where the mass is
not finite and nonzero, its draws are unconstrained. -/
def _root_.RePPL.Ag.Templates.NormalizedSampler : RequestName := {}

/-- `Interpreted p`: `p` has a measurable interpretation. A template states it
to name `p`'s kernel, and `derive` supplies it. -/
def _root_.RePPL.Ag.Templates.Interpreted : RequestName := {}

/-- The class form a request elaborates to, and the binders of that form that
hold the request's programs, its reference and its lane count. -/
structure RequestForm where
  answer : Name
  programs : Array Name
  reference? : Option Name := none
  count? : Option Name := none
  /-- Whether the request elaborates to `Nonempty` of its form, as
  `Interpreted p` does. -/
  nonempty : Bool := false

/-- A program, its context, its grade and its result type. -/
def elabProgram (stx : Syntax) : TermElabM (Expr × Expr × Expr × Expr) := do
  let program ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let program ← instantiateMVars program
  let some (context, .code grade ty) ← Surface.viewType (← inferType program)
    | throwErrorAt stx "a request is about a Church computation, and this has type{indentExpr
        (← inferType program)}"
  return (program, context, grade, ty)

/-- Apply a request family's class form to a subject, a carrier and further
arguments, all as explicit syntax. The encoding is the last explicit argument. -/
def requestAt (family : Name) (subject : Subject) (arguments : Array Expr) : TermElabM Expr := do
  let source ← exprToSyntax subject.source
  let environment ← exprToSyntax subject.environment
  let encoding ← exprToSyntax subject.encoding
  let rest ← arguments.mapM exprToSyntax
  let head := mkIdent family
  let elaborated ← elabTerm (← `($head $source $environment $rest* $encoding))
    (some (mkSort Level.one))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-- `InvariantSampler p`, `WeightedSampler p` and `ExactSampler p`. -/
def elabSampler (family : Name) (program : Syntax) : TermElabM Expr := do
  let (program, context, _, ty) ← elabProgram program
  let subject := (← subjectsFor context).back!
  requestAt family subject #[← carrierOf ty, program]

/-- `Mass p` and `NormalizedSampler p`, whose class forms take the program's
grade. -/
def elabGraded (family : Name) (program : Syntax) : TermElabM Expr := do
  let (program, context, grade, ty) ← elabProgram program
  let subject := (← subjectsFor context).back!
  requestAt family subject #[← carrierOf ty, grade, program]

/-- `Interpreted p`. -/
def elabInterpreted (program : Syntax) : TermElabM Expr := do
  let (program, context, _, ty) ← elabProgram program
  let subject := (← subjectsFor context).back!
  let interpretation ← mkAppM ``Interpretation #[subject.environment, ← carrierOf ty, program]
  mkAppM ``Nonempty #[interpretation]

/-- `WeightedSampler p (count := n)`, whose class form is `answer`. -/
def elabPopulationSampler (answer : Name) (program count : Syntax) : TermElabM Expr := do
  let (program, context, _, ty) ← elabProgram program
  let subject := (← subjectsFor context).back!
  let count ← elabTermEnsuringType count (some (Lean.mkConst ``Nat))
  let source ← exprToSyntax subject.source
  let environment ← exprToSyntax subject.environment
  let encoding ← exprToSyntax subject.encoding
  let carrier ← exprToSyntax (← carrierOf ty)
  let count ← exprToSyntax count
  let program ← exprToSyntax program
  let elaborated ← elabTerm (← `($(mkIdent answer)
    $source $environment $carrier $count $program $encoding)) (some (mkSort Level.one))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-- `Move p p' (count := n)`, whose class form is `answer`. -/
def elabMove (answer : Name) (first second count : Syntax) : TermElabM Expr := do
  let (first, context, _, firstTy) ← elabProgram first
  let (second, _, _, secondTy) ← elabProgram second
  let subject := (← subjectsFor context).back!
  let count ← elabTermEnsuringType count (some (Lean.mkConst ``Nat))
  let source ← exprToSyntax subject.source
  let environment ← exprToSyntax subject.environment
  let encoding ← exprToSyntax subject.encoding
  let firstCarrier ← exprToSyntax (← carrierOf firstTy)
  let secondCarrier ← exprToSyntax (← carrierOf secondTy)
  let count ← exprToSyntax count
  let first ← exprToSyntax first
  let second ← exprToSyntax second
  let elaborated ← elabTerm (← `($(mkIdent answer) $source $environment
    $firstCarrier $secondCarrier $count $first $second $encoding))
    (some (mkSort Level.one))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-- The `Interpreted q` premise in scope for the program `q`. -/
def interpretedPremise (program : Expr) : TermElabM Expr := do
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars declaration.type)
    if type.isAppOfArity ``Nonempty 1 then
      let inner ← whnfR type.appArg!
      if inner.isAppOf ``Interpretation then
        if ← withNewMCtxDepth (isDefEq inner.appArg! program) then
          return declaration.toExpr
  throwError "`law` reads a program's law from an `Interpreted` premise, and none is in \
    scope for{indentExpr program}"

/-- Read a reference at a deeper subject through the first projection, once
for each bound value it lacks. A reference whose input is left open, such as
`lebesgue`, is read at the program's own parameters. -/
def readReference (subjects : Array Subject) (reference : Expr) : TermElabM Expr := do
  let type ← whnfR (← instantiateMVars (← inferType reference))
  let some kernelSource := (if type.isAppOf ``Problib.Measure.Kernel then
      some type.getAppArgs[2]! else none)
    | throwError "a reference is a kernel from the parameters, and this has type{indentExpr type}"
  if (← instantiateMVars kernelSource).getAppFn.isMVar then
    unless ← isDefEq kernelSource subjects.back!.source do
      throwError "this reference is a kernel from{indentExpr kernelSource}\nwhich cannot be \
        read at the program's parameters{indentExpr subjects.back!.source}"
    return ← instantiateMVars reference
  let mut depth? : Option Nat := none
  for index in [0:subjects.size] do
    if depth?.isNone then
      if ← withNewMCtxDepth (isDefEq kernelSource subjects[index]!.source) then
        depth? := some index
  let some depth := depth?
    | throwError "this reference is a kernel from{indentExpr kernelSource}\nwhich is not the \
        parameters of the program or of any context it extends"
  let mut read := reference
  for index in [depth:subjects.size - 1] do
    let outer := subjects[index]!
    let (``List.cons, #[_, entry, _]) := (← whnfR subjects[index + 1]!.context).getAppFnArgs
      | throwError "a deeper subject extends its context by one entry"
    let readSyntax ← exprToSyntax read
    let outerSource ← exprToSyntax outer.source
    let carrier ← exprToSyntax (← carrierOf entry)
    read ← elabTerm (← `(Problib.Measure.Kernel.precomp $readSyntax (fun (pair : _ × _) => pair.1)
      (Problib.Measure.Space.first_measurable $outerSource
        (RePPL.Ch.Semantics.FirstOrder.space $carrier)))) none
    synthesizeSyntheticMVarsNoPostponing
    read ← instantiateMVars read
  return read

/-- The program `q` of a reference written `(law q)`. -/
def lawOf? (reference : Syntax) : Option Syntax := do
  guard (reference.getKind == ``Lean.Parser.Term.paren)
  let inner := reference[1]
  guard (inner.getKind == ``Lean.Parser.Term.app)
  guard (inner[0].isIdent && inner[0].getId == `law && inner[1].getNumArgs == 1)
  return inner[1][0]

/-- `Density p ν` and `Density p (law q)`, and the requests of the same shape,
whose answer is `family`. -/
def elabDensity (family : Name) (program : Syntax) (reference? : Option Syntax) :
    TermElabM Expr := do
  let (program, context, grade, ty) ← elabProgram program
  let subjects ← subjectsFor context
  let reference ← match reference? with
    | none => Continuous.StockElab.reference subjects.back!.source ty
    | some reference =>
      if let some lawProgram := lawOf? reference then do
        let (lawOf, _, _, _) ← elabProgram lawProgram
        let premise ← interpretedPremise lawOf
        let outer := subjects[0]!
        let premiseSyntax ← exprToSyntax premise
        let encoding ← exprToSyntax outer.encoding
        let kernel ← elabTerm (← `(⟦RePPL.Ag.Continuous.chosen $premiseSyntax⟧.precomp
          (RePPL.Ag.Continuous.Encoding.encode (self := $encoding))
          (RePPL.Ag.Continuous.Encoding.measurable (self := $encoding)))) none
        synthesizeSyntheticMVarsNoPostponing
        readReference subjects (← instantiateMVars kernel)
      else do
        let reference ← elabTerm reference none
        synthesizeSyntheticMVarsNoPostponing
        readReference subjects (← instantiateMVars reference)
  requestAt family subjects.back! #[← carrierOf ty, grade, program, reference]

/-- What a request is written with: its programs, a reference, and a lane
count. -/
structure RequestArguments where
  programs : Array Syntax
  reference? : Option Syntax
  count? : Option Syntax

/-- One request: the constant that names it, its class form, whether its
reference may be left to the result type's stock, and how it elaborates to
its class form, given the form's name. -/
structure CatalogRow where
  constant : Name
  form : RequestForm
  referenceOptional : Bool := false
  elaborate : Name → RequestArguments → TermElabM Expr

/-- The arguments a row is written with besides its lane count: its programs
and its reference. -/
def CatalogRow.arity (row : CatalogRow) : Nat :=
  row.form.programs.size + if row.form.reference?.isSome then 1 else 0

/-- The request catalog. A name may own several rows, told apart by whether
they take a lane count: `WeightedSampler p` and `WeightedSampler p (count :=
n)`. The forms of `WeightedSampler p (count := n)`, `Move` and
`NormalizedSampler` are declared downstream of this file, so their names are
not quoted hygienically: they resolve where the request is written. -/
def catalog : Array CatalogRow := #[
  { constant := ``RePPL.Ag.Templates.InvariantSampler
    form := { answer := ``Encoded.ChurchInvariantAnswer, programs := #[`target] }
    elaborate := fun answer written => elabSampler answer written.programs[0]! },
  { constant := ``RePPL.Ag.Templates.WeightedSampler
    form := { answer := ``Encoded.ChurchWeightedSamplerAnswer, programs := #[`target] }
    elaborate := fun answer written => elabSampler answer written.programs[0]! },
  { constant := ``RePPL.Ag.Templates.WeightedSampler
    form := { answer := `RePPL.Ag.Templates.Encoded.ChurchWeightedPopulationAnswer
              programs := #[`target], count? := some `count }
    elaborate := fun answer written =>
      elabPopulationSampler answer written.programs[0]! written.count?.get! },
  { constant := ``RePPL.Ag.Templates.Move
    form := { answer := `RePPL.Ag.Templates.Encoded.MoveAnswer, programs := #[`first, `second]
              count? := some `count }
    elaborate := fun answer written =>
      elabMove answer written.programs[0]! written.programs[1]! written.count?.get! },
  { constant := ``RePPL.Ag.Templates.Density
    form := { answer := ``RePPL.Ag.Continuous.Encoded.ChurchDensityCodeAnswer
              programs := #[`program], reference? := some `reference }
    referenceOptional := true
    elaborate := fun answer written => elabDensity answer written.programs[0]! written.reference? },
  { constant := ``RePPL.Ag.Templates.DensityEstimate
    form := { answer := ``RePPL.Ag.Continuous.ChurchDensityEstimateAnswer
              programs := #[`program], reference? := some `reference }
    referenceOptional := true
    elaborate := fun answer written => elabDensity answer written.programs[0]! written.reference? },
  { constant := ``RePPL.Ag.Templates.ReciprocalSampler
    form := { answer := ``RePPL.Ag.Continuous.ChurchReciprocalAnswer
              programs := #[`program], reference? := some `reference }
    elaborate := fun answer written => elabDensity answer written.programs[0]! written.reference? },
  { constant := ``RePPL.Ag.Templates.Mass
    form := { answer := ``RePPL.Ag.Continuous.Encoded.ChurchMassAnswer, programs := #[`program] }
    elaborate := fun answer written => elabGraded answer written.programs[0]! },
  { constant := ``RePPL.Ag.Templates.ExactSampler
    form := { answer := ``RePPL.Ag.Continuous.Encoded.ChurchSampleAnswer, programs := #[`program] }
    elaborate := fun answer written => elabSampler answer written.programs[0]! },
  { constant := ``RePPL.Ag.Templates.NormalizedSampler
    form := { answer := `RePPL.Ag.Templates.Encoded.ChurchNormalizedAnswer
              programs := #[`program] }
    elaborate := fun answer written => elabGraded answer written.programs[0]! },
  { constant := ``RePPL.Ag.Templates.Interpreted
    form := { answer := ``Interpretation, programs := #[`source], nonempty := true }
    elaborate := fun _ written => elabInterpreted written.programs[0]! }]

/-- The request constant an application's head names: one in scope that no
local shadows. -/
def requestOf? (head : Syntax) : TermElabM (Option Name) := do
  unless head.isIdent do return none
  let written := head.getId
  -- Most applications are not requests, so compare the last component first.
  let .str _ last := written.eraseMacroScopes | return none
  unless catalog.any (·.constant.getString! == last) do return none
  if (← getLCtx).findFromUserName? written |>.isSome then return none
  let resolved ← try resolveGlobalName written catch _ => pure []
  for (constant, fields) in resolved do
    if fields.isEmpty && catalog.any (·.constant == constant) then
      return some constant
  return none

/-- A request applied to programs, as a goal type or a template's premise. -/
@[term_elab app] def elabRequest : TermElab := fun stx _ => do
  let some constant ← requestOf? stx[0] | throwUnsupportedSyntax
  addConstInfo stx[0] constant
  let mut positional : Array Syntax := #[]
  let mut count? : Option Syntax := none
  for argument in stx[1].getArgs do
    if argument.getKind == ``Lean.Parser.Term.namedArgument then
      unless argument[1].getId == `count do
        throwErrorAt argument "a request's only named argument is `count`"
      count? := some argument[3]
    else
      positional := positional.push argument
  let name := constant.getString!
  -- A lane count picks among a name's rows, as it turns a weighted sampler
  -- into a weighted population.
  let some row := catalog.find? fun row =>
      row.constant == constant && row.form.count?.isSome == count?.isSome
    | if count?.isSome then throwErrorAt stx "`{name}` takes no lane count"
      else throwErrorAt stx "`{name}` takes the lane count as `(count := n)`"
  let arity := row.arity
  unless positional.size == arity || (row.referenceOptional && positional.size + 1 == arity) do
    throwErrorAt stx "`{name}` takes {arity} program{if arity == 1 then "" else "s"}"
  let programs := positional.extract 0 row.form.programs.size
  let reference? := if row.form.reference?.isSome then positional[row.form.programs.size]? else none
  row.elaborate row.form.answer { programs, reference?, count? }

/-! ### Printing

A goal or premise prints its request as the request is written. A type that
`WeightedSampler p` elaborates to prints as `WeightedSampler p`, whether it
is stated by the request, by its class form, or by the `Answer` the class form
unfolds to, as a template's premise often is. The subject, the parameters and
their encoding, does not print, as an instance argument does not. A density
request's reference prints as it was written, before `readReference` read it
at the program's parameters, and a law read from an `Interpreted q` premise
prints as `(law q)`. An integral request prints as `Mass p` when its integrand
is the constant 1.

A type is read as a request by unifying it, at reducible transparency, with the
request's class form applied to fresh metavariables. A type that unifies is
that request at some encoding. One that does not, such as a properly weighted
request for code of another grade, prints in full, as every form does under
`pp.notation false` or `pp.explicit`. -/

section Printing

open PrettyPrinter Delaborator SubExpr

/-- The arguments, by binder name, at which `form` is reducibly defeq to
`type`, or `none` when there are none or `form` is not declared here. Only
fresh metavariables are assigned. -/
def formArguments? (form : Name) (type : Expr) : MetaM (Option (Array (Name × Expr))) := do
  unless (← getEnv).contains form do
    return none
  withNewMCtxDepth do
    let function ← mkConstWithFreshMVarLevels form
    let formType ← inferType function
    let (arguments, _, _) ← forallMetaTelescope formType
    unless ← withReducible (isDefEq (mkAppN function arguments) type) do
      return none
    let mut read := #[]
    for name in binderNames formType #[], argument in arguments do
      let argument ← instantiateMVars argument
      -- A binder unification left open is one the type does not fix.
      unless ← hasAssignableMVar argument do
        read := read.push (name, argument)
    return some read

/-- Run `x` on `part`, at `part`'s own position when it is an argument of the
term being printed, so that it keeps its hover. -/
def withPart (part : Expr) (x : Delab) : Delab := do
  match (← getExpr).getAppArgs.findIdx? (· == part) with
  | some index => withNaryArg index x
  | none => withTheReader SubExpr (fun position => { position with expr := part }) x

/-- Delaborate `part`, at its own position when it has one. -/
def delabPart (part : Expr) : Delab :=
  withPart part delab

/-- Whether `function` is the first projection of a pair, as `readReference`
reads a reference through it. -/
def isFirstProjection (function : Expr) : Bool :=
  match function.consumeMData with
  | .lam _ _ body _ =>
    let body := body.consumeMData
    body.isAppOfArity ``Prod.fst 3 && body.appArg! == .bvar 0
  | function => function.isAppOfArity ``Prod.fst 2

/-- The program `q` when `kernel` precomposed with `function` is the law
`elabDensity` reads from an `Interpreted q` premise at `encoding`. -/
def lawProgram? (kernel function encoding : Expr) : MetaM (Option Expr) := do
  let some interpretation ← argumentNamed? ``Interpretation.kernel `interpretation kernel
    | return none
  let some program ← argumentNamed? ``RePPL.Ag.Continuous.chosen `program interpretation
    | return none
  let encode ← mkAppM ``RePPL.Ag.Continuous.Encoding.encode #[encoding]
  unless ← withNewMCtxDepth (withReducible (isDefEq function encode)) do
    return none
  return some program

/-- A density request's reference as written. `readReference` read it through
one first projection for each value the program's context binds beyond the
reference's, and this peels them off, each one `Encoding.extend` off the
request's `encoding?`. A law `law q` read from an `Interpreted q` premise, at
the encoding the projections lead back to, prints as `(law q)`. -/
partial def delabReference (encoding? : Option Expr) : Delab := do
  let some arguments ← argumentsNamed? ``Problib.Measure.Kernel.precomp (← getExpr) | delab
  let read (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
  let (some kernel, some function) := (read `kernel, read `function) | delab
  if isFirstProjection function then
    let inner? ← match encoding? with
      | some encoding => argumentNamed? ``RePPL.Ag.Continuous.Encoding.extend `inner encoding
      | none => pure none
    return ← withPart kernel (delabReference inner?)
  let some encoding := encoding? | delab
  let some program ← lawProgram? kernel function encoding | delab
  `(($(mkIdent `law) $(← delabPart program)))

/-- An answer type, printed as the request it answers. -/
@[delab app.RePPL.Ag.Answer,
  delab app.RePPL.Ag.Templates.ChurchInvariantAnswer,
  delab app.RePPL.Ag.Templates.Encoded.ChurchInvariantAnswer,
  delab app.RePPL.Ag.Templates.ChurchWeightedSamplerAnswer,
  delab app.RePPL.Ag.Templates.Encoded.ChurchWeightedSamplerAnswer,
  delab app.RePPL.Ag.Templates.ChurchWeightedPopulationAnswer,
  delab app.RePPL.Ag.Templates.Encoded.ChurchWeightedPopulationAnswer,
  delab app.RePPL.Ag.Templates.MoveAnswer,
  delab app.RePPL.Ag.Templates.Encoded.MoveAnswer,
  delab app.RePPL.Ag.Continuous.ChurchSampleAnswer,
  delab app.RePPL.Ag.Continuous.Encoded.ChurchSampleAnswer,
  delab app.RePPL.Ag.Continuous.ChurchIntegralAnswer,
  delab app.RePPL.Ag.Continuous.Encoded.ChurchIntegralAnswer,
  delab app.RePPL.Ag.Continuous.Encoded.ChurchMassAnswer,
  delab app.RePPL.Ag.Templates.Encoded.ChurchNormalizedAnswer,
  delab app.RePPL.Ag.Continuous.ChurchDensityCodeAnswer,
  delab app.RePPL.Ag.Continuous.Encoded.ChurchDensityCodeAnswer,
  delab app.RePPL.Ag.Continuous.ChurchDensityEstimateAnswer,
  delab app.RePPL.Ag.Continuous.ChurchReciprocalAnswer]
def delabRequest : Delab := whenPPOption getPPNotation <| whenNotPPOption getPPExplicit do
  let type ← getExpr
  for row in catalog do
    let form := row.form
    if form.nonempty then
      continue
    let some arguments ← formArguments? form.answer type | continue
    let argument (binder : Name) : DelabM Expr := do
      let some (_, part) := arguments.find? (·.1 == binder) | failure
      return part
    let head ← delabPart (mkConst row.constant)
    let programs ← form.programs.mapM fun binder => do delabPart (← argument binder)
    if let some binder := form.reference? then
      -- A density request's class form takes its encoding last, as `encoding`.
      let encoding? := (arguments.find? (·.1 == `encoding)).map (·.2)
      let reference ← withPart (← argument binder) (delabReference encoding?)
      return ← `($head $programs* $reference)
    if let some binder := form.count? then
      let count ← delabPart (← argument binder)
      return ← `($head $programs* ($(mkIdent `count) := $count))
    return ← `($head $programs*)
  failure

/-- `Nonempty` of a program's interpretation, printed as `Interpreted p`. -/
@[delab app.Nonempty]
def delabInterpreted : Delab := whenPPOption getPPNotation <| whenNotPPOption getPPExplicit do
  let type ← getExpr
  guard (type.getAppNumArgs == 1)
  let some form := catalog.findSome? fun row => if row.form.nonempty then some row.form else none
    | failure
  let some program ← argumentNamed? form.answer form.programs[0]! type.appArg! | failure
  let head ← delabPart (mkConst ``RePPL.Ag.Templates.Interpreted)
  `($head $(← withAppArg (delabPart program)))

end Printing

/-! ### The command -/

/-- `template` is a keyword once this file is imported. The `@[template]`
attribute, which registers a template for `derive`, keeps its spelling
through this syntax: an attribute's name is its syntax kind's last
component. -/
syntax (name := template) "template" (ppSpace (prio <|> ident))? : attr

/-- A template binder's type: a judgment whose context omits the template's
outer context (`X ⊢ Prob X`, `K, B ⊢ Prob B`, `⊢ Measure C`), a reference
(`Measure X`, `K → Measure B`), a request, or a proposition. -/
syntax templateType := (atomic(sepBy1(term:21, ", ") " ⊢ ") <|> "⊢ ")? term

/-- A template binder: explicit, determined by unification, or found by
instance search. -/
syntax templateBinder := ("(" ident " : " templateType ")") <|> ("{" ident " : " templateType "}")
  <|> ("[" ident " : " templateType "]")

/-- A contract: a proof, or an answer built from other templates. -/
syntax templateContract := ("by " tacticSeq) <|> ("from " term)

/-- `template name {X …} (programs) : request where parameters … premises …
obligations … body … contract …` declares a template. -/
syntax (name := templateCommand) (docComment)? "template " ident
  (ppSpace atomic("{" ident+ "}"))? (ppSpace templateBinder)* " : " term " where"
  (ppLine &"parameters" (ppSpace templateBinder)+)?
  (ppLine &"premises" (ppSpace templateBinder)+)?
  (ppLine &"obligations" (ppSpace templateBinder)+)?
  (ppLine &"body" ppSpace
    (atomic(RePPL.Ch.Surface.chNames " ⊢ ") <|> atomic(RePPL.Ch.Surface.chName,+ " ⊢ "))? term)?
  (ppLine &"contract" ppSpace templateContract)? : command

/-- `contract name by tac` proves a template declared without a contract, after
the lemmas its proof needs. -/
syntax (name := contractCommand) (docComment)? "contract " ident " by " tacticSeq : command

/-- A body as the author writes it, `x ⊢ do …` or `do …`, read as `ch%` reads
it. The optional names parse with `ch%`'s own combinators, so the node is the
one `ch% x ⊢ do …` builds. A body already written with `ch%` is kept. -/
def churchBody (names program : Syntax) : Term :=
  if names.isNone && program.getKind == ``RePPL.Ch.Surface.chTerm then ⟨program⟩
  else ⟨mkNode ``RePPL.Ch.Surface.chTerm #[mkAtom "ch% ", names, program]⟩

/-- One written binder: its name, its opening bracket, and its type. -/
structure WrittenBinder where
  name : Ident
  bracket : String
  type : Syntax

/-- The template's outer context, as a binder names it. -/
def contextIdent : Ident := mkIdent `context

/-- The Lean type a template binder's type stands for. -/
partial def binderType (stx : Syntax) : CommandElabM Term := do
  let prefixPart := stx[0]
  let body : Term := ⟨stx[1]⟩
  if !prefixPart.isNone then
    let form := prefixPart[0]
    unless form.getKind == groupKind do
      return ← `($contextIdent ⊢ $body)
    let entries : Array Term := form[0].getSepArgs.map (⟨·⟩)
    return ← `(($contextIdent, $entries,*) ⊢ $body)
  -- `Measure τ` and `σ₁ → … → Measure τ` are references.
  let rec reference (term : Term) (depth : Array Term) : CommandElabM (Option Term) := do
    match term with
    | `(Measure $result) =>
      let mut source : Term := mkIdent `source
      for entry in depth do
        source ← `(Problib.Measure.Space.product $source (carrier% $entry).space)
      return some (← `(Problib.Measure.Kernel $source (carrier% $result).space))
    | `($entry → $rest) => reference rest (depth.push entry)
    | _ => return none
  if let some kernel ← reference body #[] then
    return kernel
  return body

/-- Read the binders of one clause. -/
def writtenBinders (clause : Syntax) : Array WrittenBinder :=
  if clause.isNone then #[]
  else clause[1].getArgs.map fun binder =>
    let form := binder[0]
    WrittenBinder.mk ⟨form[1]⟩ form[0].getAtomVal form[3]

/-- The binder syntax of the generated definition, with an already translated
type. -/
def bracketedAs (binder : WrittenBinder) (type : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) := do
  match binder.bracket with
  | "(" => `(bracketedBinder| ($binder.name : $type))
  | "[" => `(bracketedBinder| [$binder.name : $type])
  | _ => `(bracketedBinder| {$binder.name : $type})

/-- Translate a written binder and keep its explicitness. -/
def bracketed (binder : WrittenBinder) : CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) := do
  bracketedAs binder (← binderType binder.type)

/-- The subject's binders, under the names a contract reads. -/
def subjectBinders : CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let alpha := mkIdent `α
  let source := mkIdent `source
  let context := mkIdent `context
  let environment := mkIdent `environment
  let encoding := mkIdent `encoding
  return #[← `(bracketedBinder| {$alpha : Type}),
    ← `(bracketedBinder| {$source : Problib.Measure.Space $alpha}),
    ← `(bracketedBinder| {$context : RePPL.Ch.Ctx}),
    ← `(bracketedBinder| {$environment : RePPL.Ch.Semantics.FirstOrderContext $context}),
    ← `(bracketedBinder| {$encoding : RePPL.Ag.Continuous.Encoding $source $environment})]

/-- A template the command has read, before its contract. -/
structure Pending where
  command : Syntax
  doc : Option (TSyntax ``Lean.Parser.Command.docComment)
  name : Ident
  declName : Name
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  conclusion : Term
  exhibit : Term
  ledger : Term
  deriving Inhabited

initialize pendingTemplates : EnvExtension (NameMap Pending) ←
  registerEnvExtension (pure {})

/-- The code type a request's answer delivers: its exhibit's type, reduced to
a judgment. -/
def exhibitType (answerType : Expr) : TermElabM (Option Expr) := do
  let answerType ← whnfR (← instantiateMVars answerType)
  unless answerType.isAppOfArity ``Answer 4 do return none
  let request := answerType.getAppArgs[2]!
  let exhibit ← whnf (← mkAppM ``RequestExh #[request])
  let mut reduced := exhibit
  for _ in [0:8] do
    if reduced.isAppOf ``Phrase then break
    reduced ← whnf reduced
  return some reduced

/-- The free variables an expression needs, closed under their types, in
context order. -/
def neededVariables (expressions : Array Expr) : TermElabM (Array Expr) := do
  let mut pending := expressions
  let mut seen : FVarIdSet := {}
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    let current ← instantiateMVars current
    for found in (collectFVars {} current).fvarIds do
      unless seen.contains found do
        seen := seen.insert found
        pending := pending.push (← found.getType)
  let context ← getLCtx
  let mut ordered : Array Expr := #[]
  for declaration in context do
    if seen.contains declaration.fvarId then
      ordered := ordered.push declaration.toExpr
  return ordered

/-- Declare `<name>.body`, the body over the parameters and the holes, and
return the syntax that applies it to the template's binders. -/
def declareBody (name : Name) (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (premises : Array Ident) (conclusion : Term) (body : Term) : CommandElabM Term := do
  -- The binders are elaborated again for the definition; only the body's
  -- elaboration here is shown to the user.
  liftTermElabM <| withEnableInfoTree false do
    elabBinders binders fun _ => do
      let conclusionType ← elabType conclusion
      let some resultType ← exhibitType conclusionType
        | throwErrorAt conclusion "a template concludes in a request, and this is{indentExpr
            conclusionType}"
      let mut holes : Array (Name × Expr) := #[]
      for premise in premises do
        let some declaration := (← getLCtx).findFromUserName? premise.getId | continue
        if let some code ← exhibitType declaration.type then
          holes := holes.push (premise.getId, code)
      let rec withHoles (index : Nat) (bound : Array Expr) : TermElabM Term := do
        if h : index < holes.size then
          let (hole, code) := holes[index]
          withLocalDeclD hole code fun holeVariable => withHoles (index + 1) (bound.push holeVariable)
        else
          let value ← withEnableInfoTree true do
            let value ← elabTermEnsuringType body resultType
            synthesizeSyntheticMVarsNoPostponing
            pure value
          -- The error is already logged; a body of `sorry` would only hide it.
          if value.hasSyntheticSorry then throwAbortCommand
          let value ← instantiateMVars value
          let needed ← neededVariables #[value, resultType]
          let declared ← instantiateMVars (← mkLambdaFVars needed value)
          let type ← instantiateMVars (← mkForallFVars needed resultType)
          let bodyName := name ++ `body
          addAndCompile (.defnDecl
            (mkDefinitionValEx bodyName [] type declared (.regular 0) .safe [bodyName]))
          let mut arguments : Array Term := #[]
          for needs in needed do
            let userName := (← needs.fvarId!.getDecl).userName
            if bound.contains needs then
              arguments := arguments.push (mkIdent (userName ++ `exhibit))
            else
              arguments := arguments.push (mkIdent userName)
          `(@$(mkIdent bodyName) $arguments*)
      withHoles 0 #[]

/-- The premises' ledgers, appended in declaration order. -/
def ledgerTerm (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (premises : Array Ident) : CommandElabM Term := do
  let answers ← liftTermElabM <| withEnableInfoTree false do
    elabBinders binders fun _ => do
      let mut answers : Array Ident := #[]
      for premise in premises do
        let some declaration := (← getLCtx).findFromUserName? premise.getId | continue
        if (← whnfR (← instantiateMVars declaration.type)).isAppOfArity ``Answer 4 then
          answers := answers.push premise
      return answers
  if answers.isEmpty then return ← `(RePPL.Ag.Ledger.nil)
  let ledgerOf (premise : Ident) : Ident := mkIdent (premise.getId ++ `ledger)
  let mut ledger : Term := ledgerOf answers[0]!
  for answer in answers.toList.drop 1 do
    ledger ← `(RePPL.Ag.Ledger.append $ledger $(ledgerOf answer))
  return ledger

/-- Declare `<name>.contract`, the proof that the body answers the conclusion,
and the template's definition. The definition is assembled from the same
expressions as the contract's statement, so it needs no unification. -/
def declareTemplate (pending : Pending) (proof : TSyntax ``Lean.Parser.Tactic.tacticSeq)
    (contractDoc : Option (TSyntax ``Lean.Parser.Command.docComment) := none) :
    CommandElabM Unit := do
  let declName := pending.declName
  let contractName := declName ++ `contract
  liftTermElabM do
    elabBinders pending.binders fun bound => do
      let conclusion ← elabType pending.conclusion
      let conclusionType ← whnfR conclusion
      unless conclusionType.isAppOfArity ``Answer 4 do
        throwErrorAt pending.conclusion "a template concludes in a request"
      let exhibit ← elabTerm pending.exhibit none
      let ledger ← elabTerm pending.ledger (some (Lean.mkConst ``Ledger))
      synthesizeSyntheticMVarsNoPostponing
      let exhibit ← instantiateMVars exhibit
      let ledger ← instantiateMVars ledger
      let arguments := conclusionType.getAppArgs
      let constructor := Lean.mkConst ``Answer.mk conclusionType.getAppFn.constLevels!
      let constructorType ← instantiateForall (← inferType constructor)
        (arguments ++ #[exhibit, ledger])
      let .forallE _ statement _ _ := constructorType
        | throwError "unreachable: an answer's third field is its proof"
      let statement ← instantiateMVars statement
      let value ← elabTermEnsuringType (← `(by $proof)) statement
      synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      let contractType ← instantiateMVars (← mkForallFVars bound statement)
      let contractValue ← instantiateMVars (← mkLambdaFVars bound value)
      if contractType.hasMVar || contractValue.hasMVar then
        throwErrorAt proof "the contract's statement or proof is not determined:{indentExpr
          contractType}"
      let levelParams := (collectLevelParams {} contractType).params.toList
      addDecl (.thmDecl (mkTheoremValEx contractName levelParams contractType contractValue []))
      addDocString' contractName .missing contractDoc
      let holds := mkAppN (Lean.mkConst contractName (levelParams.map Level.param)) bound
      let answer := mkAppN constructor (arguments ++ #[exhibit, ledger, holds])
      let type ← instantiateMVars (← mkForallFVars bound conclusion)
      let value ← instantiateMVars (← mkLambdaFVars bound answer)
      let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
      addAndCompile (.defnDecl
        (mkDefinitionValEx declName levelParams type value (.regular 0) .safe [declName]))
      addDeclarationRangesFromSyntax declName pending.command pending.name
      addTermInfo' pending.name (Lean.mkConst declName (levelParams.map Level.param))
        (isBinder := true) |> discard
      addDocString' declName (mkNullNode pending.binders) pending.doc
      applyAttributes declName #[{ name := `macro_inline }]

/-- Drop the carriers no binder type and not the conclusion mentions: a type
variable read only through programs, like the prefix `π` of `mhBlock`, has no
carrier a caller could supply. The pass elaborates the binders once more and
discards its messages; the definition reports them. -/
def dropUnusedCarriers (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (carriers : Array Nat) (conclusion : Term) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  if carriers.isEmpty then return binders
  let messages := (← get).messages
  let unused ← try
      liftTermElabM <| withEnableInfoTree false do
        elabBinders binders fun bound => do
          let conclusionType ← instantiateMVars (← elabType conclusion)
          carriers.filterM fun index => do
            let carrier := bound[index]!.fvarId!
            let mut mentioned := conclusionType.containsFVar carrier
            for later in bound[index + 1:] do
              let type ← instantiateMVars (← inferType later)
              mentioned := mentioned || type.containsFVar carrier
            return !mentioned
    catch _ => pure #[]
  modify fun state => { state with messages }
  return (binders.zipIdx.filter fun (_, index) => !unused.contains index).map (·.1)

@[command_elab templateCommand] def elabTemplate : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let name : Ident := ⟨stx[2]⟩
  let typeVariables : Array Ident :=
    if stx[3].isNone then #[] else stx[3][1].getArgs.map (⟨·⟩)
  let programs : Array WrittenBinder := stx[4].getArgs.map fun binder =>
    let form := binder[0]
    WrittenBinder.mk ⟨form[1]⟩ form[0].getAtomVal form[3]
  let conclusion : Term := ⟨stx[6]⟩
  let parameters := writtenBinders stx[8]
  let premises := writtenBinders stx[9]
  let obligations := writtenBinders stx[10]
  let body : Option Term := if stx[11].isNone then none else some (churchBody stx[11][1] stx[11][2])
  let contractClause := stx[12]
  let declName := (← getCurrNamespace) ++ name.getId
  let mut binders ← subjectBinders
  let mut carriers : Array Nat := #[]
  for typeVariable in typeVariables do
    binders := binders.push (← `(bracketedBinder| {$typeVariable : RePPL.Ch.Ty}))
    let carrier := mkIdent (← MonadQuotation.addMacroScope (typeVariable.getId.appendAfter "Type"))
    carriers := carriers.push binders.size
    binders := binders.push
      (← `(bracketedBinder| {$carrier : RePPL.Ch.Semantics.FirstOrder $typeVariable}))
  for binder in programs do
    let type := binder.type
    if type[0].isNone && type[1].isIdent &&
        typeVariables.any (·.getId == type[1].getId) then
      let grade : Ident ← withFreshMacroScope `(grade)
      let result : Term := ⟨type[1]⟩
      let context := mkIdent `context
      binders := binders.push (← `(bracketedBinder| {$grade : RePPL.Ch.Grade}))
      binders := binders.push (← bracketedAs binder
        (← `(RePPL.Ch.Code $context $grade $result)))
    else
      binders := binders.push (← bracketed binder)
  for binder in parameters ++ premises ++ obligations do
    binders := binders.push (← bracketed binder)
  binders ← dropUnusedCarriers binders carriers conclusion
  let premiseNames := premises.map (·.name)
  let (composed, proof) : Option Term × Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
    if contractClause.isNone then (none, none)
    else
      let form := contractClause[1][0]
      if form[0].getAtomVal == "from" then (some ⟨form[1]⟩, none)
      else (none, some ⟨form[1]⟩)
  if let some answer := composed then
    -- The answer is elaborated against the conclusion, which fixes the
    -- subject its own templates leave implicit.
    let typed ← `(($answer : $conclusion))
    match body with
    | none =>
      elabCommand (← `(command| $[$doc:docComment]? @[macro_inline] def $name $binders* :
        $conclusion := $typed))
    | some body =>
      let exhibit ← declareBody declName binders premiseNames conclusion body
      elabCommand (← `(command| $[$doc:docComment]? @[macro_inline] def $name $binders* :
          $conclusion where
        exhibit := $exhibit
        ledger := ($typed).ledger
        holds := ($typed).holds))
    return
  let some body := body
    | throwErrorAt stx "a template needs a `body`, or a `contract from` whose answer supplies one"
  let exhibit ← declareBody declName binders premiseNames conclusion body
  let ledger ← ledgerTerm binders premiseNames
  let pending : Pending :=
    { command := stx, doc, name, declName, binders, conclusion, exhibit, ledger }
  match proof with
  | some proof => declareTemplate pending proof
  | none =>
    modifyEnv fun environment => pendingTemplates.modifyState environment
      (·.insert name.getId pending)

@[command_elab contractCommand] def elabContract : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let name : Ident := ⟨stx[2]⟩
  let resolved ← liftCoreM do
    let current ← getCurrNamespace
    pure (current ++ name.getId)
  let table := pendingTemplates.getState (← getEnv)
  let some pending := table.find? name.getId <|> table.find? resolved
    | throwErrorAt name "`{name.getId}` is not a template waiting for its contract"
  declareTemplate pending ⟨stx[4]⟩ doc
  modifyEnv fun environment => pendingTemplates.modifyState environment (·.erase name.getId)

end RePPL.Ag.Templates.Command
