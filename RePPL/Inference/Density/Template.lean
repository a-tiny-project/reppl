module
public meta import Lean.PrettyPrinter.Delaborator.Builtins
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Core.RequestMetadata.State
public import RePPL.Inference.Exact.Stock
public import Lean.Elab.Command

public import RePPL.Inference.Density.Registry
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Exact.Presentation
public import RePPL.Ch.Registry.Arguments
public import RePPL.Ch.Surface
public import RePPL.Inference.Core.Interpreted
public import RePPL.Inference.Density.Template.Pending
public meta import RePPL.Inference.Density.Registry
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Inference.Density.Template.Pending

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The `template` command, and the requests templates and user goals share.

A template is a derivation rule whose conclusion is a fixed Church program with
holes. The author writes its five parts, and the command expands them into the
definition `apply_rule` applies:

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
  carrier. The carrier is a proof (`FirstOrder X`), bound as `XType`. The
  author never names it. `derive` reads it from the type, and a caller writing
  the application names it (`(XType := by first_order)`) only where neither
  the conclusion nor a premise they supply fixes it. `⌊τ⌋` is the carrier of
  any type built from type variables. A carrier no binder's type mentions is
  dropped, since no caller could supply it.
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
  at itself. The names are constants in `RePPL.Inference.Core.Interpreted`, not keywords.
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
obligations, under the names written. `apply_rule` tags each open binder by that
name.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Template

open Lean Elab Term Meta Command
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Registry.Arguments RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

/-! ### Carriers -/

/-- `carrierOf` with the carriers built so far, by type. A type read again,
as a pair type's two equal children are, gets the carrier already built, so
the work and the carrier are linear in the type's distinct subterms. -/
partial def carrierIn (built : IO.Ref (Std.HashMap Expr Expr)) (ty : Expr) : TermElabM Expr := do
  let ty ← instantiateMVars ty
  if let some carrier := (← built.get)[ty]? then return carrier
  let carrier ← do
    if let some hypothesis ← carrierHypothesis? ty then pure hypothesis
    else
      match (← whnfR ty).getAppFnArgs with
      | (``Ty.product, #[left, right]) =>
          mkAppM ``FirstOrder.product #[← carrierIn built left, ← carrierIn built right]
      | (``Ty.sum, #[left, right]) =>
          mkAppM ``FirstOrder.sum #[← carrierIn built left, ← carrierIn built right]
      | (``Ty.list, #[element]) => mkAppM ``FirstOrder.list #[← carrierIn built element]
      | (``Ty.tensor, #[shape, element]) =>
          mkAppM ``FirstOrder.tensor #[shape, ← carrierIn built element]
      | _ =>
          let tySyntax ← exprToSyntax ty
          let evidence ← elabTermEnsuringType (← `((RePPL.Ch.Syntax.FirstOrder.of_isSome rfl :
            RePPL.Ch.Syntax.FirstOrder $tySyntax))) none
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars evidence
  built.modify (·.insert ty carrier)
  return carrier
where
  /-- A hypothesis `FirstOrder ty` in the local context. -/
  carrierHypothesis? (ty : Expr) : TermElabM (Option Expr) := do
    for declaration in ← getLCtx do
      if declaration.isImplementationDetail then continue
      let type ← instantiateMVars declaration.type
      if type.isAppOfArity ``FirstOrder 1 then
        if ← withNewMCtxDepth (isDefEq type.appArg! ty) then
          return some declaration.toExpr
    return none

/-- The carrier of a Church type: a hypothesis for a type variable, the
constructor for a type built from carriers, and a decision for a closed type. -/
def carrierOf (ty : Expr) : TermElabM Expr := do
  carrierIn (← IO.mkRef {}) ty

/-- `carrier% τ` is the carrier of the Church type `τ`. -/
syntax (name := carrierTerm) "carrier% " term:max : term

/-- `⌊τ⌋` is the carrier of the Church type `τ`, as a contract's proof writes it. -/
syntax:max (name := carrierBrackets) "⌊" term "⌋" : term

@[term_elab carrierTerm, term_elab carrierBrackets]
meta def elabCarrier : TermElab := fun stx _ => do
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

def localSubject? (context : Expr) : TermElabM (Option Subject) := do
  let mut found : Option Subject := none
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars declaration.type)
    unless type.isAppOfArity ``RePPL.Inference.Exact.Encoded.Encoding 4 do continue
    let arguments := type.getAppArgs
    let outer := arguments[2]!
    let applicable ← withNewMCtxDepth do return (← Surface.Core.openEntries? context outer).isSome
    unless applicable do continue
    if found.isSome then throwError "a request has multiple applicable local encodings"
    found := some ⟨arguments[1]!, outer, arguments[3]!, declaration.toExpr⟩
  return found

/-- The subject of a closed user goal: the empty context, read at itself. -/
def closedSubject (context : Expr) : TermElabM Subject := do
  let some entries ← Surface.Core.ctxEntries? context
    | throwError "a request outside a template reads its program's context from the \
        program, and{indentExpr context}\nis not a literal context"
  let mut built := mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``Ty)
  let mut environment ← mkExpectedTypeHint (Lean.mkConst ``True.intro)
    (mkApp (Lean.mkConst ``FirstOrderContext) built)
  for entry in entries.reverse do
    environment ← mkAppOptM ``FirstOrderContext.cons
      #[some built, some entry, some (← carrierOf entry), some environment]
    built := Surface.Core.consCtx entry built
  let source ← mkAppOptM ``FirstOrderContext.space #[some context, some environment]
  let encoding ← mkAppOptM ``RePPL.Inference.Exact.Encoded.Encoding.closed #[some context, some environment]
  return ⟨source, context, environment, encoding⟩

/-- The subject one bound value deeper: parameters paired with a value of
`ty`, and the context extended by it, through `Encoding.extend`. -/
def Subject.extend (subject : Subject) (ty : Expr) : TermElabM Subject := do
  let carrier ← carrierOf ty
  let source ← mkAppM ``Probability.Measure.Space.product
    #[subject.source, ← mkAppOptM ``FirstOrder.space #[some ty, some carrier]]
  let environment ← mkAppOptM ``FirstOrderContext.cons
    #[some subject.context, some ty, some carrier, some subject.environment]
  let encoding ← mkAppOptM ``RePPL.Inference.Exact.Encoded.Encoding.extend
    #[none, some subject.source, some subject.context, some subject.environment, some ty,
      some carrier, some subject.encoding]
  return ⟨source, Surface.Core.consCtx ty subject.context, environment, encoding⟩

/-- The subjects a request about a program in `context` is asked at: the
template's subject, then one deeper for each bound value the program's context
adds, ending at the program's own. Outside a template the chain starts at the
empty context. -/
def subjectsFor (context : Expr) : TermElabM (Array Subject) := do
  let (subject, entries) ← match ← localSubject? context with
    | none =>
        let some entries ← Surface.Core.ctxEntries? context
          | throwError "a request outside a template reads its program's context from the \
            program, and{indentExpr context}\nis not a literal context"
        pure (← closedSubject (mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``Ty)),
          entries)
    | some subject =>
        let some entries ← Surface.Core.openEntries? context subject.context
          | throwError "this program's context{indentExpr context}\ndoes not extend the \
            template's outer context{indentExpr subject.context}"
        pure (subject, entries)
  let mut subjects := #[subject]
  for entry in entries.reverse do
    subjects := subjects.push (← subjects.back!.extend entry)
  return subjects

inductive LawSubject where
  | encoded (subject : Subject)
  | general (encoding : Expr)

def lawSubjectFor (context : Expr) (canonical : Bool := false) : TermElabM LawSubject := do
  let mut found : Option (Bool × Expr × Expr) := none
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars declaration.type)
    let candidate := if type.isAppOfArity ``RePPL.Inference.Exact.Encoded.LawEncoding 2 then
        some (true, type.getAppArgs[1]!)
      else if type.isAppOfArity ``RePPL.Inference.Exact.Encoded.Encoding 4 then
        some (false, type.getAppArgs[2]!)
      else none
    let some (general, outer) := candidate | continue
    let applicable ← withNewMCtxDepth do return (← Surface.Core.openEntries? context outer).isSome
    unless applicable do continue
    if found.isSome then throwError "a request has multiple applicable local encodings"
    found := some (general, outer, declaration.toExpr)
  if !found.any (·.1) then
    if found.isNone && (← Surface.Core.ctxEntries? context).isNone then
      throwError "a request outside a template reads its program's context from the \
        program, and{indentExpr context}\nis not a literal context"
    let saved ← saveState
    let legacy? ← try
      some <$> withoutErrToSorry
        (if canonical && found.isNone then closedSubject context
          else do return (← subjectsFor context).back!)
    catch _ => pure none
    if let some legacy := legacy? then return .encoded legacy
    saved.restore
  if let some (general, outer, encoding) := found then
    let some entries ← Surface.Core.openEntries? context outer
      | throwError "the program's context does not extend its encoding's context"
    let mut encoding ← if general then pure encoding
      else mkAppM ``RePPL.Inference.Exact.Encoded.LawEncoding.ofEncoding #[encoding]
    for entry in entries.reverse do
      encoding ← mkAppM ``RePPL.Inference.Exact.Encoded.LawEncoding.extend #[encoding, entry]
    return .general encoding
  return .general (← mkAppM ``RePPL.Inference.Exact.Encoded.LawEncoding.identity #[context])

def lawRequestAt (family : Option Name) (encoding : Expr) (arguments : Array Expr) : TermElabM Expr := do
  let some family := family
    | throwError "this request does not declare an answer form for general law parameters"
  let arguments ← (arguments.push encoding).mapM exprToSyntax
  let elaborated ← elabTerm (← `($(mkIdent family) $arguments*)) (some (mkSort Level.one))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-! ### Requests

The request names are ordinary constants in `RePPL.Inference.Core.Interpreted`, so they
reserve no keyword and a local of the same name shadows them. Applied to
programs, they elaborate to the request's answer type (`elabRequest`), and an
answer type prints as the request it answers (`delabRequest`). -/

/-- A program, its context, its grade and its result type. -/
def elabProgram (stx : Syntax) : TermElabM (Expr × Expr × Expr × Expr) := do
  let program ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let program ← instantiateMVars program
  let some (context, .code grade ty) ← Surface.Core.viewType (← inferType program)
    | throwErrorAt stx "a request is about a Church computation, and this has type{indentExpr
        (← inferType program)}"
  return (program, context, grade, ty)

/-- Apply a request family's class form to a subject and further arguments,
all as explicit syntax. The encoding is the last explicit argument. -/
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

/-- `WeightedSampler p` and `ExactSampler p`. -/
def elabSampler (family : Name) (program : Syntax) : TermElabM Expr := do
  let (program, context, _, ty) ← elabProgram program
  let subject := (← subjectsFor context).back!
  requestAt family subject #[← carrierOf ty, program]

/-- A request asked at the law: its class form takes the program and the
subject's encoding, and no carrier for the program's type. -/
def elabLaw (family : Name) (lawFamily : Option Name) (program : Syntax) : TermElabM Expr := do
  let (program, context, _, _) ← elabProgram program
  match ← lawSubjectFor context with
  | .general encoding => lawRequestAt lawFamily encoding #[program]
  | .encoded subject => requestAt family subject #[program]

def observablePure (observable : Expr) : TermElabM Expr := do
  let expected ← mkAppM ``Core.Pure #[observable]
  let literal ← mkAppM ``Eq.refl #[Lean.mkConst ``Bool.true]
  if ← withNewMCtxDepth (isDefEq (← inferType literal) expected) then return literal
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    if ← withNewMCtxDepth (isDefEq declaration.type expected) then return declaration.toExpr
  throwError "an integral observable must be pure"

def elabObservableIntegral (family : Name) (lawFamily : Option Name)
    (program observable : Syntax) : TermElabM Expr := do
  let (program, context, _, ty) ← elabProgram program
  let tySyntax ← exprToSyntax ty
  let observableType ← elabType (← `(RePPL.Ch.Syntax.Core.Val [$tySyntax] (.real .nonneg)))
  let observable ← elabTermEnsuringType observable (some observableType)
  synthesizeSyntheticMVarsNoPostponing
  let observable ← instantiateMVars observable
  let arguments := #[program, observable, ← observablePure observable]
  match ← lawSubjectFor context (canonical := true) with
  | .general encoding => lawRequestAt lawFamily encoding arguments
  | .encoded subject => requestAt family subject arguments

/-- `Interpreted p`. -/
def elabInterpreted (program : Syntax) : TermElabM Expr := do
  let (program, _, _, _) ← elabProgram program
  let program ← exprToSyntax program
  let elaborated ← elabTerm (← `(Meaning.Safe $program Probability.Measure.Set.univ))
    (some (mkSort Level.zero))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-- `WeightedSampler p (count := n)`, whose class form is `answer`. -/
def elabPopulationSampler (answer : Name) (lawFamily : Option Name)
    (program count : Syntax) : TermElabM Expr := do
  let (program, context, _, _) ← elabProgram program
  let count ← elabTermEnsuringType count (some (Lean.mkConst ``Nat))
  let choice ← lawSubjectFor context
  if let .general encoding := choice then
    return ← lawRequestAt lawFamily encoding #[count, program]
  let .encoded subject := choice | unreachable!
  let source ← exprToSyntax subject.source
  let environment ← exprToSyntax subject.environment
  let encoding ← exprToSyntax subject.encoding
  let count ← exprToSyntax count
  let program ← exprToSyntax program
  let elaborated ← elabTerm (← `($(mkIdent answer)
    $source $environment $count $program $encoding)) (some (mkSort Level.one))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-- `Move p p' (count := n)`, whose class form is `answer`. -/
def elabMove (answer : Name) (first second count : Syntax) : TermElabM Expr := do
  let (first, context, _, _) ← elabProgram first
  let (second, _, _, _) ← elabProgram second
  let subject := (← subjectsFor context).back!
  let count ← elabTermEnsuringType count (some (Lean.mkConst ``Nat))
  let source ← exprToSyntax subject.source
  let environment ← exprToSyntax subject.environment
  let encoding ← exprToSyntax subject.encoding
  let count ← exprToSyntax count
  let first ← exprToSyntax first
  let second ← exprToSyntax second
  let elaborated ← elabTerm (← `($(mkIdent answer) $source $environment
    $count $first $second $encoding)) (some (mkSort Level.one))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars elaborated

/-- The `Interpreted q` premise in scope for the program `q`. -/
def interpretedPremise (program : Expr) : TermElabM Expr := do
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let some head ← Registry.semanticHead? declaration.type | continue
    unless head.head == ``Meaning.Safe && !head.kernel do continue
    if ← withNewMCtxDepth (isDefEq head.program program) then
      return declaration.toExpr
  throwError "`law` reads a program's law from an `Interpreted` premise, and none is in \
    scope for{indentExpr program}"

/-- Read a reference at a deeper subject through the first projection, once
for each bound value it lacks. A reference whose input is left open, such as
`lebesgue`, is read at the program's own parameters. -/
def readReference (subjects : Array Subject) (reference : Expr) : TermElabM Expr := do
  let type ← whnfR (← instantiateMVars (← inferType reference))
  let some kernelSource := (if type.isAppOf ``Probability.Measure.Kernel then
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
    read ← elabTerm (← `(Probability.Measure.Kernel.precomp $readSyntax (fun (pair : _ × _) => pair.1)
      (Probability.Measure.Space.first_measurable $outerSource
        (RePPL.Ch.Syntax.FirstOrder.space $carrier)))) none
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

/-- Build the QBS stock reference law for a first-order result type `ty`,
exposing record fields so rules match at reducible transparency. -/
def lawStockReference (encoding ty : Expr) : TermElabM Expr := do
  let selected ← whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.infer #[ty])
  let (``Option.some, #[_, data]) := selected.getAppFnArgs
    | throwError "density: no stock reference for result type `{← RePPL.Ch.Surface.Core.ppTy ty}`"
  let result ← whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Reference.result #[data])
  let stock ← whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Reference.stock #[data])
  let measure ← Exact.Stock.exposeFields (← withReducible
    (whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData.measure #[stock])))
  let finite ← Exact.Stock.exposeFields (← withReducible
    (whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData.finite #[stock])))
  let law ← mkAppM ``RePPL.Ch.Meaning.FirstOrder.Values.ofMeasure #[result, measure, finite]
  let encType ← whnfR (← inferType encoding)
  let paramSpace := encType.getAppArgs[0]!
  let paramCarrier ← mkAppM ``Probability.QuasiBorel.Space.Carrier #[paramSpace]
  return Expr.lam `_ paramCarrier law .default

/-- `Density p ν` and `Density p (law q)`, and the requests of the same shape,
whose answer is `family` on first-order contexts and `lawFamily` on general
quasi-Borel contexts. -/
def elabDensity (family : Name) (lawFamily : Option Name) (program : Syntax)
    (reference? : Option Syntax) : TermElabM Expr := do
  let (program, context, grade, ty) ← elabProgram program
  if lawFamily.isSome then
    match ← lawSubjectFor context with
    | .general encoding =>
        let reference ← match reference? with
          | none => lawStockReference encoding ty
          | some reference =>
              if let some lawProgram := lawOf? reference then do
                let (lawOf, lawContext, _, _) ← elabProgram lawProgram
                let premise ← interpretedPremise lawOf
                let some entries ← Surface.Core.openEntries? context lawContext
                  | throwError "the reference program's context does not match the program's"
                let encSyntax ← exprToSyntax encoding
                let lawOfSyntax ← exprToSyntax lawOf
                let premiseSyntax ← exprToSyntax premise
                if entries.isEmpty then
                  let built ← elabTerm (← `(RePPL.Inference.Density.Law.programLaw
                    (RePPL.Inference.Exact.Encoded.LawEncoding.encode $encSyntax)
                    $lawOfSyntax $premiseSyntax)) none
                  synthesizeSyntheticMVarsNoPostponing
                  instantiateMVars built
                else
                  let mut envTerm ← `(Probability.QuasiBorel.Hom.apply
                    (RePPL.Inference.Exact.Encoded.LawEncoding.encode $encSyntax) x)
                  for _ in entries do
                    envTerm ← `(Prod.snd $envTerm)
                  let built ← elabTerm (← `(fun x =>
                    Probability.QuasiBorel.Hom.apply
                      (RePPL.Ch.Meaning.Space.Monad.Laws.embed _
                        (RePPL.Ch.Meaning.Space.Types.space _))
                      (Probability.QuasiBorel.Hom.apply
                        (RePPL.Ch.Meaning.Safe.Meaning.meaning $lawOfSyntax $premiseSyntax)
                        $envTerm)))
                    none
                  synthesizeSyntheticMVarsNoPostponing
                  instantiateMVars built
              else do
                let elaborated ← elabTerm reference none
                synthesizeSyntheticMVarsNoPostponing
                let elaborated ← instantiateMVars elaborated
                let refType ← whnfR (← inferType elaborated)
                if refType.isAppOf ``Probability.QuasiBorel.SFinite.Law then
                  let encType ← whnfR (← inferType encoding)
                  let paramSpace := encType.getAppArgs[0]!
                  let paramCarrier ← mkAppM ``Probability.QuasiBorel.Space.Carrier #[paramSpace]
                  pure (Expr.lam `_ paramCarrier elaborated .default)
                else
                  pure elaborated
        return ← lawRequestAt lawFamily encoding #[program, reference]
    | .encoded _ => pure ()
  let subjects ← subjectsFor context
  let reference ← match reference? with
    | none => Exact.Stock.reference subjects.back!.source ty
    | some reference =>
        if let some lawProgram := lawOf? reference then do
          let (lawOf, _, _, lawTy) ← elabProgram lawProgram
          let premise ← interpretedPremise lawOf
          let outer := subjects[0]!
          let premiseSyntax ← exprToSyntax premise
          let readingType ← mkAppM ``Meaning.Safe.FirstOrder.FirstOrderInterpretation
            #[outer.environment, ← carrierOf lawTy, lawOf]
          let reading ← elabTerm (← `(⟨$premiseSyntax⟩)) (some readingType)
          synthesizeSyntheticMVarsNoPostponing
          let reading ← exprToSyntax (← instantiateMVars reading)
          let encoding ← exprToSyntax outer.encoding
          let kernel ← elabTerm (← `(($reading).kernel.precomp
            (RePPL.Inference.Exact.Encoded.Encoding.encode (self := $encoding))
            (RePPL.Inference.Exact.Encoded.Encoding.measurable (self := $encoding)))) none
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
  observable? : Option Syntax
  reference? : Option Syntax
  count? : Option Syntax

/-- One request: the constant that names it, its class form, whether its
reference may be left to the result type's stock, and how it elaborates to
its class form, given the form's name. -/
structure CatalogRow where
  constant : Name
  form : Core.RequestMetadata.State.Algorithms.Command.RequestForm
  referenceOptional : Bool := false
  lawAnswer? : Option Name := none
  elaborate : Name → RequestArguments → TermElabM Expr

/-- The arguments a row is written with besides its lane count: its programs
and its reference. -/
def CatalogRow.arity (row : CatalogRow) : Nat :=
  row.form.programs.size +
    (if row.form.observable?.isSome then 1 else 0) +
    (if row.form.reference?.isSome then 1 else 0)

def catalog (environment : Environment) : Array CatalogRow :=
  (Core.RequestMetadata.State.requestMetadata environment).map fun row =>
    { constant := row.constant,
      form := row.form,
      referenceOptional := row.referenceOptional
      lawAnswer? := row.lawAnswer?
      elaborate := fun answer written =>
        match row.construction with
        | .law => elabLaw answer row.lawAnswer? written.programs[0]!
        | .sampler => elabSampler answer written.programs[0]!
        | .population => elabPopulationSampler answer row.lawAnswer? written.programs[0]! written.count?.get!
        | .move => elabMove answer written.programs[0]! written.programs[1]! written.count?.get!
        | .interpreted => elabInterpreted written.programs[0]!
        | .observableIntegral =>
            elabObservableIntegral answer row.lawAnswer? written.programs[0]! written.observable?.get!
        | .density => elabDensity answer row.lawAnswer? written.programs[0]! written.reference? }

/-- The request constant an application's head names: one in scope that no
local shadows. -/
def requestOf? (head : Syntax) : TermElabM (Option Name) := do
  unless head.isIdent do return none
  let written := head.getId
  -- Most applications are not requests, so compare the last component first.
  let .str _ last := written.eraseMacroScopes | return none
  let catalog := catalog (← getEnv)
  unless catalog.any (·.constant.getString! == last) do return none
  if (← getLCtx).findFromUserName? written |>.isSome then return none
  let resolved ← try resolveGlobalName written catch _ => pure []
  let mut candidates : Array Name := #[]
  let mut requests : Array Name := #[]
  for (constant, fields) in resolved do
    unless candidates.contains constant do candidates := candidates.push constant
    if fields.isEmpty && catalog.any (·.constant == constant) && !requests.contains constant then
      requests := requests.push constant
  if requests.isEmpty then return none
  if candidates.size != 1 then
    throwErrorAt head "ambiguous request name `{written}`; use a qualified name"
  return requests[0]?

/-- A request applied to programs, as a goal type or a template's premise. -/
@[term_elab app] meta def elabRequest : TermElab := fun stx _ => do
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
  let some row := (catalog (← getEnv)).find? fun row =>
      row.constant == constant && row.form.count?.isSome == count?.isSome
    | if count?.isSome then throwErrorAt stx "`{name}` takes no lane count"
      else throwErrorAt stx "`{name}` takes the lane count as `(count := n)`"
  let arity := row.arity
  unless positional.size == arity || (row.referenceOptional && positional.size + 1 == arity) do
    let count := row.form.programs.size
    let observable := if row.form.observable?.isSome then " and an observable" else ""
    let reference := if row.form.reference?.isNone then ""
      else if row.referenceOptional then " and, optionally, a reference" else " and a reference"
    throwErrorAt stx "`{name}` takes {count} program{if count == 1 then "" else "s"}{observable}{reference}"
  let programs := positional.extract 0 row.form.programs.size
  let observable? := if row.form.observable?.isSome then positional[row.form.programs.size]? else none
  let referencePosition := row.form.programs.size + if row.form.observable?.isSome then 1 else 0
  let reference? := if row.form.reference?.isSome then positional[referencePosition]? else none
  row.elaborate row.form.answer { programs, observable?, reference?, count? }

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
  unless (← getEnv).contains form do return none
  if let some arguments ← argumentsNamed? form type then return some arguments
  withNewMCtxDepth do
    let function ← mkConstWithFreshMVarLevels form
    let formType ← inferType function
    let (arguments, _, _) ← forallMetaTelescope formType
    unless ← withReducible (isDefEq (mkAppN function arguments) type) do return none
    let mut read := #[]
    for name in binderNames formType #[], argument in arguments do
      let argument ← instantiateMVars argument
      -- A binder unification left open is one the type does not fix.
      unless ← hasAssignableMVar argument do read := read.push (name, argument)
    return some read

/-- Run `x` on `part`, at `part`'s own position when it is an argument of the
term being printed, so that it keeps its hover. -/
def withPart (part : Expr) (x : Delab) : Delab := do
  match (← getExpr).getAppArgs.findIdx? (· == part) with
  | some index => withNaryArg index x
  | none => withTheReader SubExpr (fun position => { position with expr := part }) x

/-- Delaborate `part`, at its own position when it has one. -/
def delabPart (part : Expr) : Delab := withPart part delab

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
  let some head ← Registry.semanticHead? kernel | return none
  unless head.side == .law && head.kernel do return none
  let program := head.program
  let encode ← mkAppM ``RePPL.Inference.Exact.Encoded.Encoding.encode #[encoding]
  unless ← withNewMCtxDepth (withReducible (isDefEq function encode)) do
    return none
  return some program

/-- A density request's reference as written. `readReference` read it through
one first projection for each value the program's context binds beyond the
reference's, and this peels them off, each one `Encoding.extend` off the
request's `encoding?`. A law `law q` read from an `Interpreted q` premise, at
the encoding the projections lead back to, prints as `(law q)`. -/
partial def delabReference (encoding? : Option Expr) : Delab := do
  let some arguments ← argumentsNamed? ``Probability.Measure.Kernel.precomp (← getExpr) | delab
  let read (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
  let (some kernel, some function) := (read `kernel, read `function) | delab
  let some encoding := encoding? | delab
  if isFirstProjection function then
    if let some inner ← argumentNamed? ``RePPL.Inference.Exact.Encoded.Encoding.extend `inner encoding then
      return ← withPart kernel (delabReference (some inner))
  let some program ← lawProgram? kernel function encoding | delab
  `(($(mkIdent `law) $(← delabPart program)))

/-- An answer type, printed as the request it answers. -/
@[delab app.RePPL.Inference.Core.Answer]
meta def delabRequest : Delab :=
  whenPPOption getPPNotation <| whenNotPPOption getPPExplicit do
    let type ← getExpr
    let rows := catalog (← getEnv)
    let direct := rows.filter fun row =>
      type.consumeMData.getAppFn.isConstOf row.form.answer ||
        row.lawAnswer?.any (type.consumeMData.getAppFn.isConstOf ·)
    let rows := if direct.isEmpty then rows else direct
    let mut candidates : Array (CatalogRow × Array (Name × Expr)) := #[]
    for row in rows do
      let form := row.form
      let arguments? ← formArguments? form.answer type
      let arguments? ← match arguments?, row.lawAnswer? with
        | none, some general => formArguments? general type
        | _, _ => pure arguments?
      let some arguments := arguments? | continue
      if let some binder := form.everywhere? then
        unless (arguments.find? (·.1 == binder)).any (·.2.isAppOf ``Probability.Measure.Set.univ) do
          continue
      let required := form.programs ++ form.observable?.toArray ++ form.reference?.toArray ++
        form.count?.toArray
      unless required.all (fun binder => arguments.any (·.1 == binder)) do continue
      candidates := candidates.push (row, arguments)
    let [(row, arguments)] := candidates.toList | failure
    let form := row.form
    let argument (binder : Name) : DelabM Expr := do
      let some (_, part) := arguments.find? (·.1 == binder) | failure
      return part
    let head ← delabPart (mkConst row.constant)
    let programs ← form.programs.mapM fun binder => do delabPart (← argument binder)
    if let some binder := form.observable? then
      let observable ← delabPart (← argument binder)
      return ← `($head $programs* $observable)
    if let some binder := form.reference? then
      let encoding? := (arguments.find? (·.1 == `encoding)).map (·.2)
      let reference ← withPart (← argument binder) (delabReference encoding?)
      return ← `($head $programs* $reference)
    if let some binder := form.count? then
      let count ← delabPart (← argument binder)
      return ← `($head $programs* ($(mkIdent `count) := $count))
    return ← `($head $programs*)

/-- `Answer.target answer` and `Answer.witness answer`, printed `answer.target` and
`answer.witness` when the answer's type is a view of `Answer`, such as
`Core.Law.LawAnswer`, as they are when it is `Answer` itself. Lean's generalized field
notation asks for the object's type to be `Answer` as written; `answer.target` reads back
the same term, since elaborating it unfolds a view to `Answer`. -/
@[delab app.RePPL.Inference.Core.Answer.target, delab app.RePPL.Inference.Core.Answer.witness]
meta def delabAnswerField : Delab :=
  whenPPOption getPPFieldNotation <| whenNotPPOption getPPExplicit do
    withOverApp 5 do
      let e ← getExpr
      let .const name _ := e.getAppFn | failure
      let answerType ← Meta.whnfR (← Meta.inferType e.appArg!)
      guard (answerType.isAppOf ``Core.Answer)
      let field := mkIdent (Name.mkSimple name.getString!)
      let object ← withAppArg delab
      `($object.$field:ident)

/-- A law answer (`Core.Law.LawAnswer`), printed as the request it answers:
its unfolding, an answer type, read by `delabRequest`. -/
@[delab app.RePPL.Inference.Core.Law.LawAnswer]
meta def delabLawAnswer : Delab :=
  whenPPOption getPPNotation <| whenNotPPOption getPPExplicit do
    let some unfolded ← Meta.unfoldDefinition? (← getExpr) | failure
    withTheReader SubExpr (fun position => { position with expr := unfolded }) delabRequest

@[delab app] meta def delabRegisteredRequest : Delab := do
  let some head := (← getExpr).getAppFn.constName? | failure
  unless (Core.RequestMetadata.State.requestMetadata (← getEnv)).any
      (fun row => row.printHeads.contains head || row.lawAnswer? == some head) do
    failure
  delabRequest

end Printing

/-! ### The command -/

/-- `algorithm` is a keyword once this file is imported. The `@[algorithm]`
attribute keeps its spelling through this syntax: an attribute's name is its
syntax kind's last component. -/
syntax (name := algorithm) "algorithm" (ppSpace (prio <|> ident))? : attr

/-- An algorithm binder's type: a judgment whose context omits the algorithm's
outer context (`X ⊢ Prob X`, `K, B ⊢ Prob B`, `⊢ Measure C`), a reference
(`Measure X`, `K → Measure B`), a request, or a proposition. -/
syntax algorithmType := (atomic(sepBy1(term:21, ", ") " ⊢ ") <|> "⊢ ")? term

/-- An algorithm binder: explicit, determined by unification, or found by
instance search. -/
syntax algorithmBinder := ("(" ident " : " algorithmType ")") <|> ("{" ident " : " algorithmType "}")
  <|> ("[" ident " : " algorithmType "]")

/-- A contract: a proof, or an answer built from other algorithms. -/
syntax algorithmContract := ("by " tacticSeq) <|> ("from " term)

/-- `algorithm name {X …} (programs) : request where parameters … premises …
obligations … body … contract …` declares an algorithm. -/
syntax (name := algorithmCommand) (docComment)? "algorithm " ident
  (ppSpace atomic("{" ident+ "}"))? (ppSpace algorithmBinder)* " : " term " where"
  (ppLine &"parameters" (ppSpace algorithmBinder)+)?
  (ppLine &"premises" (ppSpace algorithmBinder)+)?
  (ppLine &"obligations" (ppSpace algorithmBinder)+)?
  (ppLine &"body" ppSpace
    (atomic(RePPL.Ch.Surface.Core.chNames " ⊢ ") <|> atomic(RePPL.Ch.Surface.Core.chName,+ " ⊢ "))? term)?
  (ppLine &"contract" ppSpace algorithmContract)? : command

/-- `contract name by tac` proves a template declared without a contract, after
the lemmas its proof needs. -/
syntax (name := contractCommand) (docComment)? "contract " ident " by " tacticSeq : command

/-- A body as the author writes it, `x ⊢ do …` or `do …`, read as `ch%` reads
it. The optional names parse with `ch%`'s own combinators, so the node is the
one `ch% x ⊢ do …` builds. A body already written with `ch%` is kept. -/
def churchBody (names program : Syntax) : Term :=
  if names.isNone && program.getKind == ``RePPL.Ch.Surface.Core.chTerm then ⟨program⟩
  else ⟨mkNode ``RePPL.Ch.Surface.Core.chTerm #[mkAtom "ch% ", names, program]⟩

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
    unless form.getKind == groupKind do return ← `($contextIdent ⊢ $body)
    let entries : Array Term := form[0].getSepArgs.map (⟨·⟩)
    return ← `(($contextIdent, $entries,*) ⊢ $body)
  -- `Measure τ` and `σ₁ → … → Measure τ` are references.
  let rec reference (term : Term) (depth : Array Term) : CommandElabM (Option Term) := do
    match term with
    | `(Measure $result) =>
      let mut source : Term := mkIdent `source
      for entry in depth do
        source ← `(Probability.Measure.Space.product $source (carrier% $entry).space)
      return some (← `(Probability.Measure.Kernel $source (carrier% $result).space))
    | `($entry → $rest) => reference rest (depth.push entry)
    | _ => return none
  if let some kernel ← reference body #[] then return kernel
  return body

/-- Read the binders of one clause. -/
def writtenBinders (clause : Syntax) : Array WrittenBinder :=
  if clause.isNone then #[]
  else
    clause[1].getArgs.map fun binder =>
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
def bracketed (binder : WrittenBinder) :
    CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) := do
  bracketedAs binder (← binderType binder.type)

/-- The subject's binders, under the names a contract reads. -/
def subjectBinders : CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let alpha := mkIdent `α
  let source := mkIdent `source
  let context := mkIdent `context
  let environment := mkIdent `environment
  let encoding := mkIdent `encoding
  return #[← `(bracketedBinder| {$alpha : Type}),
    ← `(bracketedBinder| {$source : Probability.Measure.Space $alpha}),
    ← `(bracketedBinder| {$context : RePPL.Ch.Syntax.Core.Ctx}),
    ← `(bracketedBinder| {$environment : RePPL.Ch.Carrier.Space.FirstOrderContext $context}),
    ← `(bracketedBinder| {$encoding : RePPL.Inference.Exact.Encoded.Encoding $source $environment})]

/-- The code type a request's answer delivers: its exhibit's type, reduced to
a judgment. -/
def exhibitType (answerType : Expr) : TermElabM (Option Expr) := do
  let answerType ← whnfR (← instantiateMVars answerType)
  unless answerType.isAppOfArity ``Core.Answer 4 do return none
  let request := answerType.getAppArgs[2]!
  let exhibit ← whnf (← mkAppM ``Core.Request.RequestExh #[request])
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
    if seen.contains declaration.fvarId then ordered := ordered.push declaration.toExpr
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
          withExporting <| addAndCompile (.defnDecl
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
      unless conclusionType.isAppOfArity ``Core.Answer 4 do
        throwErrorAt pending.conclusion "a template concludes in a request"
      let exhibit ← elabTerm pending.exhibit none
      synthesizeSyntheticMVarsNoPostponing
      let exhibit ← instantiateMVars exhibit
      let arguments := conclusionType.getAppArgs
      let constructor := Lean.mkConst ``Core.Answer.mk conclusionType.getAppFn.constLevels!
      let constructorType ← instantiateForall (← inferType constructor) (arguments ++ #[exhibit])
      let .forallE _ statement _ _ := constructorType
        | throwError "unreachable: an answer's second field is its proof"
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
      let answer := mkAppN constructor (arguments ++ #[exhibit, holds])
      let type ← instantiateMVars (← mkForallFVars bound conclusion)
      let value ← instantiateMVars (← mkLambdaFVars bound answer)
      let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
      withExporting <| addAndCompile (.defnDecl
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

@[command_elab algorithmCommand] meta def elabAlgorithm : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let name : Ident := ⟨stx[2]⟩
  let typeVariables : Array Ident := if stx[3].isNone then #[] else stx[3][1].getArgs.map (⟨·⟩)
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
    binders := binders.push (← `(bracketedBinder| {$typeVariable : RePPL.Ch.Syntax.Type.Ty}))
    let carrier := mkIdent (typeVariable.getId.appendAfter "Type")
    carriers := carriers.push binders.size
    binders := binders.push
      (← `(bracketedBinder| {$carrier : RePPL.Ch.Syntax.FirstOrder $typeVariable}))
  for binder in programs do
    let type := binder.type
    if type[0].isNone && type[1].isIdent && typeVariables.any (·.getId == type[1].getId) then
      let grade : Ident ← withFreshMacroScope `(grade)
      let result : Term := ⟨type[1]⟩
      let context := mkIdent `context
      binders := binders.push (← `(bracketedBinder| {$grade : RePPL.Ch.Syntax.Type.Grade}))
      binders := binders.push (← bracketedAs binder
        (← `(RePPL.Ch.Syntax.Core.Code $context $grade $result)))
    else binders := binders.push (← bracketed binder)
  for binder in parameters ++ premises ++ obligations do
    binders := binders.push (← bracketed binder)
  binders ← dropUnusedCarriers binders carriers conclusion
  let premiseNames := premises.map (·.name)
  let (composed, proof) : Option Term × Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
    if contractClause.isNone then (none, none)
    else
      let form := contractClause[1][0]
      if form[0].getAtomVal == "from" then (some ⟨form[1]⟩, none) else (none, some ⟨form[1]⟩)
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
          holds := ($typed).holds))
    return
  let some body := body
    | throwErrorAt stx "a template needs a `body`, or a `contract from` whose answer supplies one"
  let exhibit ← declareBody declName binders premiseNames conclusion body
  let pending : Pending :=
    { command := stx, doc, name, declName, binders, conclusion, exhibit }
  match proof with
  | some proof => declareTemplate pending proof
  | none =>
    modifyEnv fun environment => Pending.pendingTemplates.modifyState environment
      (·.insert name.getId pending)

@[command_elab contractCommand] meta def elabContract : CommandElab := fun stx => do
  let doc : Option (TSyntax ``Lean.Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let name : Ident := ⟨stx[2]⟩
  let resolved ← liftCoreM do
    let current ← getCurrNamespace
    pure (current ++ name.getId)
  let table := Pending.pendingTemplates.getState (← getEnv)
  let some pending := table.find? name.getId <|> table.find? resolved
    | throwErrorAt name "`{name.getId}` is not a template waiting for its contract"
  declareTemplate pending ⟨stx[4]⟩ doc
  modifyEnv fun environment => Pending.pendingTemplates.modifyState environment (·.erase name.getId)

end RePPL.Inference.Density.Template
