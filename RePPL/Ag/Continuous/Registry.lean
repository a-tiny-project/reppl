import Lean
import RePPL.Ch.Provenance
import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Tools
import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ag.Continuous.ADEV.Plan
import RePPL.Ch.Arguments
import RePPL.Ag.Continuous.Likelihood
import Trust.Claim

/-! Registered summaries for continuous derivation.

A derivation cuts at a code index when a registered fact covers it. This module
holds those facts and the search that finds them. Each fact is an ordinary Lean
declaration that a person can read, cite, and reuse. One attribute, `@[church]`,
registers it, because registering is one act: telling `derive` a fact about a
named Church function. The attribute reads which of ten kinds the fact is from
the declaration's type:

- A law `⟦f args⟧ = K args` names the library kernel a named Church function
  denotes.
- A rewrite `∀ input, D input → ⟦lhs⟧ input = ⟦rhs⟧ input` names a program
  rewrite that preserves the kernel on the domain `D`. The global forms
  `⟦lhs⟧ = ⟦rhs⟧` and `∀ input, ⟦lhs⟧ input = ⟦rhs⟧ input` are the domain
  `fun _ => True`. A law and a rewrite are both equations, and the right side
  tells them apart: a rewrite's is another program's kernel, and a law's is a
  library kernel. Under `normalize`, an equality up to a positive finite scalar
  is also measure preserving, and `scaledRewrite` states that form.
- An ADEV summary `… → Built environment result (f args) loss` names the ADEV
  fold's whole build at a call of `f`: its interpretation, its generated
  program, and their soundness. A call elaborates to `f.subst σ`, so the entry
  is keyed by `f` read through the substitution.
- An `Interpretation environment result (f args)` names the interpretation of a
  program reflection does not build, such as one whose loop is a `recur`, until
  recursion's semantics lets it.
- A density certificate `… → Kernel.RadonNikodymDerivative (⟦i⟧.precomp encode
  measurable) reference` names a density of `f`, at any interpretation `i` and
  any request encoding, so one certificate serves every call site. The
  reference is a Lean kernel or another program's kernel.
- An integral certificate `… → ∀ parameter, HasRealIntegral ((⟦i⟧.precomp
  encode measurable).toFun parameter) f (value parameter)` names the finite
  signed integral of `f` under a named program at each point a request encodes,
  at any interpretation `i`. `derive` closes a real-integral request's law from
  it, and the value it names is delivered by a registered realizer.
- A density realizer `… → Realizer interface density` names how a density is
  delivered, keyed by the density's head, which is how the certificate names it.
- A complete `Answer` names an answer family indexed by the library kernel
  family it answers about.
- A `ChurchBound w` names a pure positive real bound on the real Church weight
  `w`. At a sampling request on `normalize (condition proposal (toNNReal w))`,
  `derive` synthesizes the rejection attempt from it and delivers the loop.
- An `IntegrandBound f` names a two-sided bound on the real Church integrand
  `f`. At an unbiased estimate of `f`'s expectation, `derive` closes the
  expectation from it. The two bounds are separate kinds, so each tool consumes
  only its own.
- A normalizability lemma `IsNormalizable (⟦f args⟧ input)` names the positive
  finite evidence of a named Church function. `church_premise` closes the
  premise a `normalize` node leaves with one.

Each entry is keyed by the head constant of the Church term or kernel family it
is about, so a search asks for one head rather than folding over the whole
registry. Matching stays syntactic: nothing is reified from a kernel back into
code.

The registry is a flat array and a search filters it by head. The array holds
one entry per registered declaration, which is tens of entries, so the scan is
bounded by the library's own size and not by the program being derived.

This module imports `Lean`. It is loaded by `RePPL.Ag.Derive`, which `RePPL`
already imports, so `import RePPL` still loads exactly the compiler modules an
elaborator needs.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Lean Meta
open Problib.Measure Problib.Real
open Ch (Ctx Grade Ty argumentNamed?)

/-- A measure-preserving rewrite up to a positive finite scalar. Normalization
divides the scalar out, so a rewrite of this form is exact under `normalize`
and only there. -/
structure ScaledRewrite {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : Ch.Semantics.FirstOrderContext context}
    {result : Ch.Semantics.FirstOrder ty} {left right : Ch.Code context grade ty}
    (source : Ch.Semantics.Interpretation environment result left)
    (target : Ch.Semantics.Interpretation environment result right) : Type where
  scalar : ENNReal
  positive : ENNReal.lt ENNReal.zero scalar
  finite : ENNReal.Finite scalar
  law : ∀ input, ⟦source⟧ input = Measure.smul scalar (⟦target⟧ input)

/-- What a registered fact is for. The ledger records which kind fired. -/
inductive SummaryKind where
  | law
  | rewrite
  | answer
  | bound
  | integrandBound
  | normalizable
  | termination
  | adev
  | interpretation
  | certificate
  | integral
  | realizer
  | ceiling
  | admission
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A registered fact: the declaration, its kind, and the head constant of the
Church term or kernel family it is about. -/
structure Summary where
  declName : Name
  kind : SummaryKind
  head : Name
  deriving Inhabited, BEq, Repr

namespace Summary

/-- The word `derive?` prints for each kind. -/
def SummaryKind.label : SummaryKind → String
  | .law => "law"
  | .rewrite => "rewrite"
  | .answer => "answer"
  | .bound => "bound"
  | .integrandBound => "integrand bound"
  | .normalizable => "normalizable"
  | .termination => "termination"
  | .adev => "adev summary"
  | .interpretation => "interpretation"
  | .certificate => "certificate"
  | .integral => "integral certificate"
  | .realizer => "realizer"
  | .ceiling => "ceiling"
  | .admission => "admission"

end Summary

/-- The registered summaries, in the order `derive` tries them. Imported global
registrations come in import order, then the module's own, in registration
order. A `local` registration holds until the end of the enclosing section,
namespace or file, and no importer sees it. A `scoped` one holds while its
namespace is open, in its module and in any importer that opens it, after the
global registrations present when the namespace opened. -/
initialize summaryExtension : ScopedEnvExtension Summary Summary (Array Summary) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- Every registered summary, in registration order. -/
@[trust_claim] def summaries (environment : Environment) : Array Summary :=
  summaryExtension.getState environment

/-- The registered summaries about one head constant, of one kind. -/
@[trust_claim] def summariesFor (environment : Environment) (kind : SummaryKind) (head : Name) :
    Array Summary :=
  (summaries environment).filter fun entry => entry.kind == kind && entry.head == head

/-- The registered summaries about one head constant, of any kind. -/
@[trust_claim] def summariesAt (environment : Environment) (head : Name) : Array Summary :=
  (summaries environment).filter fun entry => entry.head == head

/-- The heads the registry knows, for the failure report. A termination fact,
a ceiling or an admission closes no goal the report is about, so its head is
left out. -/
@[trust_claim] def registeredHeads (environment : Environment) : Array Name :=
  (summaries environment).foldl (init := #[]) fun heads entry =>
    if entry.kind == .termination || entry.kind == .ceiling || entry.kind == .admission ||
        heads.contains entry.head then
      heads
    else heads.push entry.head

/-- Which semantics an interpretation head belongs to: the kernel
interpretation `Ch.Semantics.Interpretation`, or the law side, whose evidence
is `HigherOrder.Interpretable` and whose kernels are read through
`HigherOrder.FirstOrderInterpretation`. -/
inductive SemanticSide where
  | kernel
  | law
  deriving BEq, Inhabited

/-- An interpretation head as `derive` reads one: a kernel read from an
interpretation (`⟦i⟧` or `⟦i⟧ input`), or a goal or premise asking for one. -/
structure SemanticHead where
  side : SemanticSide
  /-- The constant at the head: a kernel's projection, or the goal's type. -/
  head : Name
  /-- Whether the head is a kernel rather than a goal. -/
  kernel : Bool
  /-- The Church program interpreted. -/
  program : Expr
  /-- The interpretation a kernel is read from. -/
  interpretation? : Option Expr := none

/-- A kernel projection as written, `⟦i⟧`, on either side, with the
interpretation it reads. Nothing is unwrapped or reduced. -/
def kernelProjection? (expression : Expr) : Option (SemanticSide × Expr) :=
  match expression.getAppFnArgs with
  | (``Ch.Semantics.Interpretation.kernel, arguments) => arguments[6]?.map (.kernel, ·)
  | (``Ch.HigherOrder.FirstOrderInterpretation.kernel, arguments) => arguments[6]?.map (.law, ·)
  | _ => none

/-- A kernel applied to an environment, `⟦i⟧ input`, read as the kernel. -/
def unappliedKernel (expression : Expr) : Expr :=
  if let (``Problib.Measure.Kernel.toFun, applied) := expression.getAppFnArgs then
    applied[4]?.getD expression
  else
    expression

/-- The one matcher every reader of an interpretation head in `derive`
reaches. A kernel is `⟦i⟧` or `⟦i⟧ input` on either side, and a goal is
`Interpretation e o p`, `FirstOrderInterpretation e o p` or `Interpretable p`.
An old kernel's program is read off its interpretation's own type, as it
always was; a law-side kernel names its program among its own arguments.
Goals are read before any reduction, since `Interpretable` is an abbreviation.
A transport between the sides belongs here and nowhere else. -/
@[trust_claim] def semanticHead? (expression : Expr) : MetaM (Option SemanticHead) := do
  let expression ← instantiateMVars expression
  if let some (side, interpretation) := kernelProjection? (unappliedKernel expression) then
    let head := (unappliedKernel expression).getAppFn.constName
    match side with
    | .kernel =>
        let interpretationType ← whnf (← inferType interpretation)
        let (``Ch.Semantics.Interpretation, indices) := interpretationType.getAppFnArgs
          | return none
        let some program := indices[5]? | return none
        return some { side, head, kernel := true, program, interpretation? := interpretation }
    | .law =>
        let some program := (unappliedKernel expression).getAppArgs[5]? | return none
        return some { side, head, kernel := true, program, interpretation? := interpretation }
  let (head, arguments) := expression.getAppFnArgs
  let goal (side : SemanticSide) (index : Nat) : Option SemanticHead :=
    arguments[index]?.map fun program => { side, head, kernel := false, program }
  return match head with
    | ``Ch.Semantics.Interpretation => goal .kernel 5
    | ``Ch.HigherOrder.FirstOrderInterpretation => goal .law 5
    | ``Ch.HigherOrder.Interpretable => goal .law 2
    | _ => none

/-- The Church program a kernel is read from, on either side. A registered law
or rewrite states its left side as `⟦i⟧` or as `⟦i⟧ input`, so a kernel applied
to an environment is unwrapped first. Nothing else is reduced. -/
@[trust_claim] def interpretationSource? (expression : Expr) : MetaM (Option Expr) := do
  let some head ← semanticHead? expression | return none
  return if head.kernel then some head.program else none

/-- The head constant of a Church term, as written. Nothing is reduced: a
summary is about a named Church function, and unfolding that name would key
every summary by the constructor its body happens to start with. Matching a
goal therefore matches the name the goal spells, which is what makes the search
syntactic. -/
@[trust_claim] def termHead? (expression : Expr) : MetaM (Option Name) := do
  return (← instantiateMVars expression).getAppFn.constName?

/-- The head of a program the ADEV fold meets. A call of a named Church
function elaborates to `f.subst σ` beneath metadata, and reducing it unfolds
`f`'s body, so the substitution is looked through and nothing else is. -/
@[trust_claim] def callHead? (program : Expr) : MetaM (Option Name) := do
  let program := (← instantiateMVars program).consumeMData
  if let (``Ch.Phrase.subst, arguments) := program.getAppFnArgs then
    if let some function := arguments[2]? then
      return ← termHead? function.consumeMData
  termHead? program

/-- A site of the ADEV fold: the unreduced premise `(adevBuild p environment
result loss).Premise`, read as its program, environment, result, and loss.
`derive` decides here, before reduction unfolds `p`. -/
@[trust_claim] def adevSite? (target : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let (``Refinement.Premise, #[_, plan]) := target.consumeMData.getAppFnArgs | none
  -- A dependent plan states its next site applied to the earlier result.
  let (``ADEV.adevBuild, arguments) := plan.consumeMData.headBeta.getAppFnArgs | none
  let #[_, _, program, environment, result, _, loss] := arguments | none
  return (program, environment, result, loss)

/-- Whether the readers below may read the definition at a program's head: a
reducible alias, or a registered named program (`Ch.registeredProgram`). A plain
definition is not read until it is registered, so a goal whose program is one
refuses where the reader would have unfolded it. -/
def readableProgram (head : Name) : MetaM Bool := do
  return (← isReducible head) || Ch.registeredProgram (← getEnv) head

/-- The most named programs `loopCall?` unfolds on the way to a loop. A chain
of wrappers longer than this is read as no loop call, and reflection reduces
it. -/
def loopAliasDepth : Nat := 16

/-- The named guarded loop a program calls, through any number of
substitutions and named programs: the attempt of the named function's
`Code.loop`, and the substitutions from the innermost outward. A named program
whose body calls another named program, as `ch def nudge … := gaussian (…)`
does, is unfolded one definition at a time, as `unfold` would, and the call in
its body is read in turn. Only reducible aliases and registered named programs
are unfolded (`readableProgram`). Nothing else is reduced, so the attempt keeps
its name. -/
def loopCall? (program : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let mut current := (← instantiateMVars program).consumeMData
  let mut substitutions : Array Expr := #[]
  -- One unfolding per named program on the way to the loop.
  for _ in [0:loopAliasDepth] do
    while current.isAppOf ``Ch.Phrase.subst do
      let arguments := current.getAppArgs
      let (some inner, some substitution) := (arguments[2]?, arguments[4]?) | return none
      substitutions := substitutions.push substitution
      current := inner.consumeMData
    let some head := current.getAppFn.constName? | return none
    if (``Ch.Phrase).isPrefixOf head || (``Ch.Code).isPrefixOf head then
      return none
    unless ← readableProgram head do
      return none
    let some body ← unfoldDefinition? current | return none
    let body := body.consumeMData
    if body.isAppOfArity ``Ch.Code.loop 3 then
      return some (body.appArg!, substitutions.reverse)
    current := body
  return none

/-- The steps `loopForm?` may take through a call: one per substitution and
one per named program. -/
def loopFormSteps : Nat := 4 * loopAliasDepth

/-- A named program's body at its arguments, read from its definition's stated
value, when its head is a reducible alias or a registered named program
(`readableProgram`). -/
def definitionBody? (program : Expr) : MetaM (Option Expr) := do
  let .const head levels := program.getAppFn | return none
  unless ← readableProgram head do
    return none
  let .defnInfo info ← getConstInfo head | return none
  return some ((info.value.instantiateLevelParams info.levelParams levels).beta
    program.getAppArgs)

/-- The interpretations `derive` keeps at names (`keepInterpretations`,
`RePPL/Ag/Derive.lean`). The set is exported, so a file that imports a kept name
reads it as one. Its mode is `noncomputable`'s, since a name is kept on whichever
branch elaborates the request. -/
initialize keptInterpretationTag : TagDeclarationExtension ←
  mkTagDeclarationExtension (asyncMode := .sync)

/-- Record `name` as an interpretation `derive` keeps. -/
def markKeptInterpretation (env : Environment) (name : Name) : Environment :=
  keptInterpretationTag.tag env name

/-- A kept interpretation's body, when `interpretation` is a name `derive` kept,
read by one delta step. A definition of the same type and shape written or
registered by hand is not read: a reader sees through only the names `derive`
added for terms it derived. -/
def keptInterpretationBody? (interpretation : Expr) : MetaM (Option Expr) := do
  let .const head levels := interpretation | return none
  unless keptInterpretationTag.isTagged (← getEnv) head do
    return none
  let .defnInfo info ← getConstInfo head | return none
  return some (info.value.instantiateLevelParams info.levelParams levels)

/-- A fact `derive` proved for a named callee of this file (`citeCallee`,
`RePPL/Ag/Derive.lean`): `Interpretable callee`, at the auxiliary theorem `aux`.
`record` is every declaration the fact's own derivation named, the earlier
facts it cited among them. -/
structure CalleeFact where
  callee : Expr
  aux : Name
  record : Array Name

/-- The callee facts of this file. The state is not exported, an auxiliary
theorem carries no attribute or tag, and nothing reads an imported one into the
state, so a file derives its own facts whatever it imports, in whatever order. -/
initialize calleeFacts : EnvExtension (Array CalleeFact) ←
  registerEnvExtension (pure #[]) (asyncMode := .local)

/-- This file's fact for `callee`, when the environment still holds it. -/
def calleeFact? (env : Environment) (callee : Expr) : Option CalleeFact :=
  (calleeFacts.getState env).find? fun fact => fact.callee == callee && env.contains fact.aux

/-- The record of the fact this file derived at `aux`. -/
def calleeRecord? (env : Environment) (aux : Name) : Option (Array Name) :=
  ((calleeFacts.getState env).find? (·.aux == aux)).map (·.record)

/-- The constants of `term`, with those of the proof of each theorem among
them that `follow` accepts, and so on through those proofs. -/
partial def constantsThrough (env : Environment) (follow : Name → Bool) (term : Expr)
    (seen : NameSet := {}) : NameSet :=
  term.getUsedConstants.foldl (init := seen) fun seen name =>
    if seen.contains name then seen else
      match follow name, env.find? name with
      | true, some (.thmInfo fact) => constantsThrough env follow fact.value (seen.insert name)
      | _, _ => seen.insert name

/-- A call of a named guarded loop as the loop of its attempt under the call's
substitutions composed, `Code.loop (attempt.subst composed)`, built from the
program's syntax. Each name is read as its definition's body, and each
substitution is moved into the loop or composed with the ones already inside,
so nothing reduces the attempt. The composition nests from the innermost
substitution outward, as `loopCall?` lists them. The loop equals the program by
definition, which the kernel checks: an equation would cast the goal, an
interpretation the fold computes with, and the cast stops that computation. -/
def loopForm? (program : Expr) : MetaM (Option Expr) := do
  let some (_, loop) ← go loopFormSteps (← instantiateMVars program) | return none
  return some loop
where
  /-- The loop a program equals, with the substitution its attempt carries
  when there is one. -/
  go : Nat → Expr → MetaM (Option (Option Expr × Expr))
    | 0, _ => return none
    | fuel + 1, current => do
      let current := current.consumeMData
      if current.isAppOfArity ``Ch.Code.loop 3 then
        return some (none, current)
      if current.isAppOfArity ``Ch.Phrase.subst 5 then
        let arguments := current.getAppArgs
        let (inner, substitution) := (arguments[2]!, arguments[4]!)
        let some (carried, innerLoop) ← go fuel inner | return none
        let some composed := carried
          | let attempt ← mkAppM ``Ch.Phrase.subst #[innerLoop.appArg!, substitution]
            return some (some substitution, ← mkAppM ``Ch.Code.loop #[attempt])
        let attempt := innerLoop.appArg!.getAppArgs[2]!
        let outer ← mkAppM ``Ch.Substitution.comp #[composed, substitution]
        return some (some outer,
          ← mkAppM ``Ch.Code.loop #[← mkAppM ``Ch.Phrase.subst #[attempt, outer]])
      let some head := current.getAppFn.constName? | return none
      if (``Ch.Phrase).isPrefixOf head || (``Ch.Code).isPrefixOf head then
        return none
      let some body ← definitionBody? current | return none
      go fuel body

/-- The most definitions `phraseHead?` reads on the way to a program's head,
and `allocatesMemo` on the way to every `mem` in it. -/
def memoScanFuel : Nat := 1024

/-- A program at its head constructor, read from its syntax: each reducible
alias and registered named program is read as its definition's body at its
arguments, one at a time, as `unfold` would, until a `Phrase` constant heads
it. Nothing is reduced, so a program the reading cannot follow within `fuel`
has no head. -/
def phraseHead? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, current => do
    let current := current.consumeMData.headBeta
    let some head := current.getAppFn.constName? | return none
    if (``Ch.Phrase).isPrefixOf head then
      return some current
    let some body ← definitionBody? current | return none
    phraseHead? fuel body

/-- A memo allocation `bind (mem κ body) continuation` as `phraseHead?` reads
it, restated with the allocation at the head of the bind's source. The
restatement equals the program by definition. -/
def memoAllocation? (program : Expr) : MetaM (Option Expr) := do
  let some view ← phraseHead? memoScanFuel (← instantiateMVars program) | return none
  let (``Ch.Phrase.bind, arguments) := view.getAppFnArgs | return none
  let some source := arguments[5]? | return none
  let some allocation ← phraseHead? memoScanFuel source | return none
  unless allocation.isAppOf ``Ch.Phrase.mem do
    return none
  return some (mkAppN view.getAppFn (arguments.set! 5 allocation))

/-- The constants a term names where it builds a value. Binder types are
skipped: they state phrases and do not build them. -/
partial def builtConstants (term : Expr) (found : NameSet := {}) : NameSet :=
  match term with
  | .const name _ => found.insert name
  | .app function argument => builtConstants argument (builtConstants function found)
  | .lam _ _ body _ => builtConstants body found
  | .letE _ _ value body _ => builtConstants body (builtConstants value found)
  | .mdata _ inner => builtConstants inner found
  | .proj _ _ inner => builtConstants inner found
  | _ => found

/-- Whether a program may allocate a memo table: `mem` where it builds a
value, or in the body of a definition it names whose type mentions a Church
phrase, read transitively. No constant in `Ch.Phrase`, `Ch.Code` or `Ch.Val` is
read, other than `Phrase.mem` and `Code.mem` themselves: they are the syntax's
own constructors and functions, and their `mem` arms only rebuild a table the
program already holds, as renaming and substitution do. Nor is a matcher, a
theorem, or a definition whose type names no phrase. A scan that runs out of
fuel answers yes, so a program is never passed as free of `mem` unread. -/
def allocatesMemo (program : Expr) : MetaM Bool := do
  let environment ← getEnv
  let judgments : Array Name := #[``Ch.Phrase, ``Ch.Code, ``Ch.Val]
  let mut pending : Array Expr := #[← instantiateMVars program]
  let mut seen : NameSet := {}
  let mut fuel := memoScanFuel
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    for name in (builtConstants current).toList do
      if name == ``Ch.Phrase.mem || name == ``Ch.Code.mem then
        return true
      if seen.contains name || (``Ch.Phrase).isPrefixOf name || (``Ch.Code).isPrefixOf name ||
          (``Ch.Val).isPrefixOf name then
        continue
      seen := seen.insert name
      let some (.defnInfo info) := environment.find? name | continue
      if isMatcherCore environment name then
        continue
      unless info.type.getUsedConstants.any judgments.contains do
        continue
      if fuel == 0 then
        return true
      fuel := fuel - 1
      pending := pending.push info.value
  return false

/-- A site of the interpretation fold at a call of a named guarded loop: the
unreduced premise `(buildPlan p environment result).Premise`. `derive` decides
here, before reduction computes the call's substitution into the attempt and
loses the attempt's name. -/
def loopSite? (target : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (``Refinement.Premise, #[_, plan]) := target.consumeMData.getAppFnArgs | return none
  let (``Ch.Semantics.buildPlan, #[_, _, program, environment, result]) :=
      plan.consumeMData.headBeta.getAppFnArgs
    | return none
  let some _ ← loopCall? program | return none
  return some (program, environment, result)

/-- Whether a term is a named program: a constant outside `Ch.Phrase` that is
not reducible. A closed named program is a constant, and a constructor alias
takes arguments. -/
def namedProgram (program : Expr) : MetaM Bool := do
  match program with
  | .const head _ => return !(``Ch.Phrase).isPrefixOf head && !(← isReducible head)
  | _ => return false

/-- A renamed call of a named program, `(f.subst σ).rename ρ` or `f.rename ρ`,
as the one call `f.subst σ'` it equals, with the equation. `Phrase.rename_subst`
moves the renaming into the substitution, and `Phrase.subst_ofRenaming` makes a
bare renaming one. Reduction would instead push the renaming through `f`'s
whole body, since `rename` must see a constructor; `Code.keepBlock` renames its
block step this way. -/
def renamedCall? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  let (``Ch.Phrase.rename, #[_, _, inner, _, contextMap]) := program.getAppFnArgs
    | return none
  let inner := inner.consumeMData
  if let (``Ch.Phrase.subst, #[_, _, function, _, substitution]) := inner.getAppFnArgs then
    unless ← namedProgram function.consumeMData do
      return none
    let moved ← mkAppM ``Ch.Substitution.rename #[substitution, contextMap]
    return some (← mkAppM ``Ch.Phrase.subst #[function, moved],
      ← mkAppM ``Ch.Phrase.rename_subst #[function, substitution, contextMap])
  unless ← namedProgram inner do
    return none
  let substitution ← mkAppM ``Ch.Substitution.ofRenaming #[contextMap]
  return some (← mkAppM ``Ch.Phrase.subst #[inner, substitution],
    ← mkEqSymm (← mkAppM ``Ch.Phrase.subst_ofRenaming #[inner, contextMap]))

/-- A site of the interpretation fold at a renamed call of a named program,
the unreduced premise `(buildPlan (f.subst σ).rename ρ environment result).Premise`,
read as its program. `derive` restates it as the call `renamedCall?` gives
before reduction pushes the renaming through `f`'s body and loses `f`'s name. -/
def renamedSite? (target : Expr) : MetaM (Option Expr) := do
  let (``Refinement.Premise, #[_, plan]) := target.consumeMData.getAppFnArgs | return none
  let (``Ch.Semantics.buildPlan, #[_, _, program, _, _]) :=
      plan.consumeMData.headBeta.getAppFnArgs
    | return none
  return (← renamedCall? program).map fun _ => program

/-- The variable a value names, when it names one. -/
def variableOf? (value : Expr) : Option Expr :=
  match value.consumeMData.getAppFnArgs with
  | (``Ch.Val.var, #[_, _, boundVar]) | (``Ch.Phrase.var, #[_, _, boundVar]) => some boundVar
  | _ => none

/-- Beta-reduce the head of every body beneath a term's leading binders. -/
def betaUnderBinders : Expr → Expr
  | .lam name domain body info => .lam name domain (betaUnderBinders body) info
  | expression => expression.headBeta

/-- The most eta-expansions `substitutionCore` takes off one substitution. -/
def etaDepth : Nat := 16

/-- A substitution or renaming with its eta-expansions taken off.
Elaboration and `Phrase.subst`'s own recursion wrap a combinator in
`fun {ty} => (fun {ty} => σ ty) ty` and the like, so the reading matches the
combinator beneath. Each layer equals the next by beta and eta, which the
kernel checks without unfolding anything. -/
def substitutionCore (substitution : Expr) : Expr := Id.run do
  let mut current := substitution.consumeMData
  for _ in [0:etaDepth] do
    let next := (betaUnderBinders current).eta.consumeMData
    if next == current then
      return current
    current := next
  return current

/-- A phrase weakened beneath one binder, `p.weaken bound` or the renaming
`p.rename (Renaming.weaken bound)` it unfolds to: the phrase and the bound. A
renaming that crosses several binders at once, `p.rename (skip bound rest)`, is
the outermost binder's weakening of `p.rename rest`. -/
def weakeningOf? (phrase : Expr) : Option (Expr × Expr) :=
  match phrase.consumeMData.getAppFnArgs with
  | (``Ch.Phrase.weaken, #[_, _, bound, inner]) => some (inner, bound)
  | (``Ch.Phrase.rename, #[source, judgment, inner, _, contextMap]) =>
    match (substitutionCore contextMap).getAppFnArgs with
    | (``Ch.Renaming.weaken, #[_, bound]) => some (inner, bound)
    | (``Ch.Renaming.skip, #[_, middle, bound, rest]) =>
      some (mkApp5 (mkConst ``Ch.Phrase.rename) source judgment inner middle rest, bound)
    | _ => none
  | _ => none

/-- The steps `substitutedImage?` may take down a phrase and its
substitutions: one per `lift`, `comp`, `single`, substitution and weakening it
passes. -/
def substitutionImageSteps : Nat := 64

/-- A variable read through substitutions and weakenings, such as
`((Val.var v).subst σ).subst τ`, as the value it reads. The reading follows each
substitution's tower of `Substitution.lift`, `comp` and `single`, as
`Surface.callSubstitution` and the pushes under binders build it, one
definitional step per constructor, and builds the value from syntax, so Meta
reduces nothing. A substitution of another shape is left applied, and the value
below it is left as it is. The value equals the phrase by definition, which the
kernel checks: an equation would cast the goal, a premise the fold computes
with, and the cast stops that computation. -/
def substitutedImage? (phrase : Expr) : MetaM (Option Expr) := do
  imageOf substitutionImageSteps (← instantiateMVars phrase)
where
  /-- `substitution boundVar`, applied at the variable's type. -/
  applied (substitution boundVar : Expr) : MetaM Expr := do
    return mkApp2 substitution (← inferType boundVar).appArg! boundVar
  /-- `image.weaken bound`, as the next variable when `image` is a variable. -/
  weakened (bound image : Expr) : MetaM Expr := do
    let some moved := variableOf? image | mkAppM ``Ch.Phrase.weaken #[bound, image]
    mkAppM ``Ch.Phrase.var #[← mkAppOptM ``Ch.Var.tail #[none, none, bound, moved]]
  /-- The value a phrase reads, when reading it makes progress. -/
  imageOf : Nat → Expr → MetaM (Option Expr)
    | 0, _ => return none
    | fuel + 1, phrase => do
      let phrase := phrase.consumeMData
      if let (``Ch.Phrase.subst, #[_, _, inner, _, substitution]) := phrase.getAppFnArgs then
        let read ← imageOf fuel inner
        if let some image ← substituted fuel (read.getD inner) substitution then
          return some image
        return ← read.mapM fun image => mkAppM ``Ch.Phrase.subst #[image, substitution]
      let some (inner, bound) := weakeningOf? phrase | return none
      let some image ← imageOf fuel inner | return none
      return some (← weakened bound image)
  /-- The value `substitution boundVar` reads. -/
  read : Nat → Expr → Expr → MetaM (Option Expr)
    | 0, _, _ => return none
    | fuel + 1, substitution, boundVar => do
      let boundVar := boundVar.consumeMData
      let atHead := boundVar.isAppOfArity ``Ch.Var.head 2
      let tail? := if boundVar.isAppOfArity ``Ch.Var.tail 4 then some boundVar.appArg! else none
      match (substitutionCore substitution).getAppFnArgs with
      | (``Ch.Substitution.lift, #[_, target, bound, inner]) =>
        if atHead then
          return some (← mkAppM ``Ch.Phrase.var #[← mkAppOptM ``Ch.Var.head #[target, bound]])
        let some rest := tail? | return none
        let image := (← read fuel inner rest).getD (← applied inner rest)
        return some (← weakened bound image)
      | (``Ch.Substitution.comp, #[_, _, _, first, second]) =>
        let image := (← read fuel first boundVar).getD (← applied first boundVar)
        if let some moved ← substituted fuel image second then
          return some moved
        return some (← mkAppM ``Ch.Phrase.subst #[image, second])
      | (``Ch.Substitution.single, #[_, _, replacement]) =>
        if atHead then
          return some replacement
        let some rest := tail? | return none
        return some (← mkAppM ``Ch.Phrase.var #[rest])
      | _ => return none
  /-- The value `phrase.subst substitution` reads, when `phrase` is a variable
  or a weakening that the substitution's `single` undoes. -/
  substituted : Nat → Expr → Expr → MetaM (Option Expr)
    | 0, _, _ => return none
    | fuel + 1, phrase, substitution => do
      if let some boundVar := variableOf? phrase then
        return some ((← read fuel substitution boundVar).getD (← applied substitution boundVar))
      let some (inner, _) := weakeningOf? phrase | return none
      let (``Ch.Substitution.single, #[_, _, _]) := (substitutionCore substitution).getAppFnArgs
        | return none
      return some inner

/-- Whether a phrase is a variable beneath substitutions and weakenings, the
shape `substitutedImage?` reads. -/
def readsVariable : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, value =>
    (variableOf? value).isSome ||
      (match value.consumeMData.getAppFnArgs with
        | (``Ch.Phrase.subst, #[_, _, inner, _, _]) => readsVariable fuel inner
        | _ => match weakeningOf? value with
          | some (inner, _) => readsVariable fuel inner
          | none => false)

/-- A site of the interpretation fold at a substituted variable, the unreduced
premise `(buildPlan ((Val.var v).subst σ) environment result).Premise`, read as
its phrase. The variable may sit beneath further substitutions and weakenings.
`derive` restates it at the value `substitutedImage?` reads rather than
reducing the substitutions' towers. -/
def substitutedVarSite? (target : Expr) : Option Expr := do
  let (``Refinement.Premise, #[_, plan]) := target.consumeMData.getAppFnArgs | none
  let (``Ch.Semantics.buildPlan, #[_, _, phrase, _, _]) :=
      plan.consumeMData.headBeta.getAppFnArgs
    | none
  let (``Ch.Phrase.subst, #[_, _, value, _, _]) := phrase.consumeMData.getAppFnArgs | none
  unless readsVariable substitutionImageSteps value do
    none
  return phrase

/-- The head an ADEV summary is keyed by: the program its `Built` names. -/
@[trust_claim] def adevHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let conclusion ← instantiateMVars conclusion
  let some program ← argumentNamed? ``ADEV.Built `program conclusion | return none
  callHead? program

/-- How a registered rewrite states its equation. -/
inductive RewriteForm where
  /-- `⟦lhs⟧ = ⟦rhs⟧`, one kernel equation. -/
  | kernel
  /-- `∀ input, ⟦lhs⟧ input = ⟦rhs⟧ input`, the same equation at every input. -/
  | pointwise
  /-- `∀ input, D input → ⟦lhs⟧ input = ⟦rhs⟧ input`, the equation on `D`. -/
  | onDomain
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Read how a rewrite states its equation, or nothing when it takes none of
the three forms. The first two hold on the domain `fun _ => True`. Binders
before the input, such as parameters, may be anything; after it, the only
binder allowed is the one hypothesis that mentions the input. -/
@[trust_claim] def rewriteForm? (type : Expr) : MetaM (Option RewriteForm) :=
  forallTelescope type fun binders conclusion => do
    let some (_, left, _) := (← instantiateMVars conclusion).eq? | return none
    let (``Problib.Measure.Kernel.toFun, applied) := left.getAppFnArgs
      | return if (kernelProjection? left).isSome then some .kernel else none
    let some input := applied[5]? | return none
    let some position := binders.findIdx? (· == input) | return none
    let after := binders.extract (position + 1) binders.size
    if after.isEmpty then
      return some .pointwise
    let #[hypothesis] := after | return none
    return if (← inferType hypothesis).containsFVar input.fvarId! then some .onDomain else none

/-- The head a law or rewrite is keyed by: the program on the left of its
equation. -/
@[trust_claim] def equationHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some (_, left, _) := (← instantiateMVars conclusion).eq? | return none
  let some program ← interpretationSource? left | return none
  termHead? program
/-- The head an answer is keyed by: the source its `Answer` names. -/
@[trust_claim] def answerHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``Answer, arguments) := (← whnf (← instantiateMVars conclusion)).getAppFnArgs
    | return none
  let some source := arguments[3]? | return none
  termHead? source

/-- The head a bound is keyed by: the weight it dominates. -/
@[trust_claim] def boundHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``ChurchBound, arguments) := (← whnf (← instantiateMVars conclusion)).getAppFnArgs
    | return none
  let some weight := arguments[4]? | return none
  termHead? weight.consumeMData

/-- The head a ceiling is keyed by: the positive value it dominates. -/
def ceilingHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``CeilingFact, arguments) := (← whnfR (← instantiateMVars conclusion)).getAppFnArgs
    | return none
  let some value := arguments[1]? | return none
  termHead? value.consumeMData

/-- The head an admission is keyed by: the program `p.admitted = true` names.
A call of that program is admitted when its substitution admits
(`Phrase.admitted_subst`), so the program's own syntax is decided once, where
the fact is proved. -/
def admissionHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some (_, left, right) := (← whnfR (← instantiateMVars conclusion)).eq? | return none
  unless left.isAppOfArity ``Ch.Phrase.admitted 3 && right.isConstOf ``Bool.true do
    return none
  termHead? left.appArg!.consumeMData

/-- The head an integrand bound is keyed by: the integrand it bounds. -/
@[trust_claim] def integrandBoundHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``IntegrandBound, arguments) := (← whnf (← instantiateMVars conclusion)).getAppFnArgs
    | return none
  let some integrand := arguments[2]? | return none
  termHead? integrand.consumeMData

/-- The head an interpretation is keyed by: the program it interprets, read
through a call's substitution. -/
def interpretationHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some head ← semanticHead? conclusion | return none
  if head.kernel then
    return none
  callHead? head.program

/-- The program a kernel is read from: `⟦i⟧`, or `⟦i⟧` precomposed with a
request's encoding. -/
def kernelSource? (kernel : Expr) : MetaM (Option Expr) := do
  let kernel ← instantiateMVars kernel
  let reduced ← whnfR kernel
  if reduced.isAppOf ``Problib.Measure.Kernel.precomp then
    for argument in reduced.getAppArgs do
      if (kernelProjection? argument).isSome then
        return ← interpretationSource? argument
    return none
  interpretationSource? kernel

/-- The program an integral is about, when its measure is a precomposed program
kernel read at a parameter, `(⟦i⟧.precomp encode measurable).toFun parameter`. -/
def integralSource? (integral : Expr) : MetaM (Option Expr) := do
  let some measure ← argumentNamed? ``HasRealIntegral `measure integral | return none
  let some kernel ← argumentNamed? ``Kernel.toFun `self measure | return none
  let kernel ← whnfR (← instantiateMVars kernel)
  let some program ← argumentNamed? ``Kernel.precomp `kernel kernel | return none
  interpretationSource? program

/-- The head an integral certificate is keyed by: the program whose precomposed
kernel it integrates against. -/
def integralHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some program ← integralSource? (← instantiateMVars conclusion) | return none
  termHead? program

/-- The head a density certificate is keyed by: the program whose kernel it
differentiates, read through a call's substitution. The certificate states
`Kernel.RadonNikodymDerivative (⟦i⟧.precomp encode measurable) reference`. -/
def certificateHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``Problib.Measure.Kernel.RadonNikodymDerivative, arguments) :=
      (← instantiateMVars conclusion).getAppFnArgs
    | return none
  let some kernel := arguments[4]? | return none
  let some program ← kernelSource? kernel | return none
  callHead? program

/-- The head a density realizer is keyed by: the density it realizes, as the
certificate that produced it names that density. -/
def realizerHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``Realizer, arguments) := (← instantiateMVars conclusion).getAppFnArgs
    | return none
  let some density := arguments[2]? | return none
  termHead? density.consumeMData

/-- The kernel interpretation a kernel is read from, when the kernel is `⟦i⟧`
or `⟦i⟧ input`. A law-side kernel has none: its interpretation is a
proposition, and the steps that read this one build kernel interpretations. -/
@[trust_claim] def interpretationOf? (expression : Expr) : MetaM (Option Expr) := do
  let expression ← instantiateMVars expression
  let some (.kernel, interpretation) := kernelProjection? (unappliedKernel expression)
    | return none
  return some interpretation

/-- How a `normalize` site stands toward a registered bound. Only the first
shape can take one. The next two are the misses the failure report names: a
likelihood that is already `.nnreal` rather than a clamped real, and a weight
that a computation produces, which is where `exp`, `log`, and `sqrt` put a
density likelihood such as the Gaussian's. -/
inductive BoundedSite where
  /-- `normalize (condition proposal (toNNReal weight))`, in either spelling. -/
  | bounded (proposal weight : Expr)
  /-- The scored likelihood is not `toNNReal` of a real weight. It is a
  nonnegative value, which `nnrealToReal` reads as a real weight. -/
  | unclamped (proposal likelihood : Expr)
  /-- The weight is bound by a `realFn` computation before it is scored. -/
  | computed (computation : Expr)
  | other

/-- Read a program as a `normalize` over a conditioned proposal. Named
programs, `Code.condition`, and its bind-score-return expansion all reduce to
the same constructors, and reduction also looks through metadata. -/
@[trust_claim] def boundedSite (program : Expr) : MetaM BoundedSite := do
  let program ← whnf (← instantiateMVars program)
  let (``Ch.Phrase.normalize, #[_, _, source]) := program.getAppFnArgs | return .other
  let (``Ch.Phrase.bind, outer) := (← whnf source).getAppFnArgs | return .other
  let some proposal := outer[5]? | return .other
  let some continuation := outer[6]? | return .other
  let (``Ch.Phrase.bind, inner) := (← whnf continuation).getAppFnArgs | return .other
  let some first := inner[5]? | return .other
  let first ← whnf first
  match first.getAppFnArgs with
  | (``Ch.Phrase.score, #[_, likelihood]) =>
      -- `toNNReal weight` reduces to `unary .toNNReal weight`, read by binder name.
      let some arguments ← Ch.argumentsNamed? ``Ch.Phrase.unary (← whnf likelihood)
        | return .unclamped proposal likelihood
      let read (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
      let (some op, some weight) := (read `op, read `operand)
        | return .unclamped proposal likelihood
      unless (← whnf op).isConstOf ``Ch.UnaryOp.toNNReal do return .unclamped proposal likelihood
      return .bounded proposal weight.consumeMData
  | (``Ch.Phrase.realFn, _) => return .computed first
  | _ => return .other

/-- The head a normalizability lemma is keyed by: the program whose kernel it
says is normalizable. -/
def normalizableHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let (``Measure.IsNormalizable, arguments) := (← instantiateMVars conclusion).getAppFnArgs
    | return none
  let some measure := arguments.back? | return none
  let some program ← interpretationSource? measure | return none
  termHead? program

/-- The head a termination fact is keyed by: the attempt of a guarded loop,
whose acceptance `LoopAccepts` states on either side, or the body of any other
recursion, whose `AlmostSureRecur` it states. -/
def terminationHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let conclusion ← instantiateMVars conclusion
  if let some body ← argumentNamed? ``Ch.Semantics.AlmostSureRecur `body conclusion then
    return ← termHead? body
  if let some interpretation ←
      argumentNamed? ``Ch.HigherOrder.FirstOrderInterpretation.LoopAccepts `a conclusion then
    let some semantic ← semanticHead? (← inferType interpretation) | return none
    return ← termHead? semantic.program
  let some interpretation ←
      argumentNamed? ``Ch.Semantics.Interpretation.LoopAccepts `interpretation conclusion
    | return none
  let some program ← argumentNamed? ``Ch.Semantics.Interpretation `source
      (← whnf (← inferType interpretation))
    | return none
  termHead? program

/-- The recursive body a termination premise is about: the body
`AlmostSureRecur` names, or the loop body over the attempt whose acceptance
`LoopReady` asks. -/
def terminationBody? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  if let some body ← argumentNamed? ``Ch.Semantics.AlmostSureRecur `body target then
    return some body
  let some meaning ← argumentNamed? ``Ch.Semantics.Meaning.LoopReady `attempt target
    | return none
  let some interpretation ←
      argumentNamed? ``Ch.Semantics.Interpretation.meaning `self meaning
    | return none
  let some attempt ← argumentNamed? ``Ch.Semantics.Interpretation `source
      (← whnf (← inferType interpretation))
    | return none
  return some (← mkAppM ``Ch.Code.loopBody #[attempt])

/-- Whether an equation's right side is a program's kernel, `⟦i⟧` or
`⟦i⟧ input`, as a rewrite's is. A law's right side is a library kernel. -/
@[trust_claim] def rewritesProgram (type : Expr) : MetaM Bool := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some (_, _, right) := (← instantiateMVars conclusion).eq? | return false
  return (kernelProjection? (unappliedKernel (← instantiateMVars right))).isSome

/-- What a declaration registers, read from its statement: its kind and the
head it is keyed by. Each reader looks for its own constant in the conclusion,
so at most one of them answers. An equation is the one shape two kinds share,
and `rewritesProgram` splits it. -/
@[trust_claim] def summaryOf? (type : Expr) : MetaM (Option (SummaryKind × Name)) := do
  let readers : Array (SummaryKind × (Expr → MetaM (Option Name))) := #[
    (.adev, adevHead?), (.interpretation, interpretationHead?),
    (.certificate, certificateHead?), (.integral, integralHead?),
    (.realizer, realizerHead?),
    (.answer, answerHead?), (.bound, boundHead?),
    (.integrandBound, integrandBoundHead?), (.normalizable, normalizableHead?),
    (.termination, terminationHead?), (.ceiling, ceilingHead?),
    (.admission, admissionHead?)]
  for (kind, read) in readers do
    if let some head ← read type then
      return some (kind, head)
  let some head ← equationHead? type | return none
  return some (if (← rewritesProgram type) then .rewrite else .law, head)

/-- Register one declaration under the kind and head its statement names, for
the reach `attributeKind` gives it. A rewrite must take one of its three forms,
and a statement no reader recognizes is refused with every shape `@[church]`
accepts. -/
def addSummary (declName : Name) (attributeKind : AttributeKind) : AttrM Unit := do
  let read ← MetaM.run' do
    let type ← inferType (← mkConstWithFreshMVarLevels declName)
    let some (kind, head) ← summaryOf? type | return none
    return some (kind, head, kind != .rewrite || (← rewriteForm? type).isSome)
  let some (kind, head, formed) := read
    | throwError "{declName}: `@[church]` reads what it registers from the statement, \
        keyed by the named Church function the statement is about. It accepts a law \
        `⟦f args⟧ = K args`, a rewrite `⟦lhs⟧ = ⟦rhs⟧` (pointwise or on a domain as \
        well), an ADEV summary concluding `Built environment result (f args) loss`, an \
        `Interpretation environment result (f args)`, a density certificate \
        `RadonNikodymDerivative (⟦i⟧.precomp encode measurable) reference`, an integral \
        certificate `∀ parameter, HasRealIntegral ((⟦i⟧.precomp encode measurable).toFun \
        parameter) f (value parameter)`, a density \
        `Realizer`, an `Answer`, a `ChurchBound w`, an `IntegrandBound f`, \
        `IsNormalizable (⟦f args⟧ input)`, a termination fact \
        `LoopAccepts result i` or `AlmostSureRecur environment result body`, a \
        ceiling `CeilingFact f c`, or an admission `f.admitted = true`."
  unless formed do
    throwError "{declName}: a rewrite states `⟦lhs⟧ = ⟦rhs⟧`, \
      `∀ input, ⟦lhs⟧ input = ⟦rhs⟧ input`, or \
      `∀ input, D input → ⟦lhs⟧ input = ⟦rhs⟧ input`. After the input, its only \
      binder is the one hypothesis `D input` that names the domain."
  summaryExtension.add { declName := declName, kind := kind, head := head } attributeKind
  RePPL.Ch.Provenance.record `church declName attributeKind

initialize registerBuiltinAttribute {
  name := `church
  descr := "register a fact about a named Church function for `derive`: a law, rewrite, \
    ADEV summary, interpretation, density or integral certificate, realizer, answer, \
    bound, normalizability lemma, termination fact, ceiling, or admission, each read from the \
    declaration's type"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    addSummary declName attributeKind
}

/-- The semantic equations of the continuous fragment: what each Church
construct denotes as a measure, and what the reflector builds at each node.
`RePPL.Ag.Continuous.Laws` names the members. A rule author proves a registered
summary with this set, and `derive` falls back to it on a residual equation. -/
register_simp_attr church_semantics

initialize RePPL.Ch.Provenance.recordAttribute `church_semantics

end RePPL.Ag.Continuous
