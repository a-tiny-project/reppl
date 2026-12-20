import Lean.Compiler.CSimpAttr
import Lean.Compiler.NoncomputableAttr
import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Meta.Closure
import Lean.Meta.Eval
import PluckRuntime
import RePPL.Inference.Derive
import RePPL.Inference.Density.Template
import RePPL.Inference.Circuits.Discrete.Runtime
import RePPL.Inference.Circuits.Discrete.Read
import RePPL.Inference.Exact.Blocks.CertificateRewrite
import RePPL.Inference.Weighted.Blocks.TableBlock
import Probability.Inference.KnowledgeCompilation.Tables

/-! Pluck as an inference tactic.

`pluckBlock` answers a weighted-sampler request on a program the discrete
fragment grammar recognizes, closed or with free variables, whose result is a
tuple of Booleans and finite values. Its table
premise is filled by `pluck_table`, whose `pluck_certify` compiles the
fragment's circuit to a decision diagram with Pluck while the answer is
elaborated and has the kernel check the result against the circuit. Pluck is
not trusted: a wrong certificate fails the check.

The kernel checks the certificate as lookup tables over packed literals,
`Probability.Inference.KnowledgeCompilation.Tables`, whose check reads each
entry a bounded number of times, in blocks of indices with one theorem each.
Lean checks the theorems of one module one after another, so a large
certificate's tables can be stated by `pluck_tables` in a module of their own,
its blocks accepted by `pluck_accept` in modules Lake builds in parallel, and the
whole assembled by `pluck_table (from := …)` where the sampler is derived. Tables
stated that way are the form the kernel reduces and have no code, so accepting
them generates none. `pluck_code` states their code in a module only a delivery
imports.
-/

set_option autoImplicit false

namespace Church.Pluck

open Lean Elab Meta Tactic
open Probability.Inference.KnowledgeCompilation
open RePPL.Inference.Circuits

private def nat (value : Nat) : Expr := mkRawNatLit value

private def natType : Expr := mkConst ``Nat

private def fieldExpr (word : Expr) (width place : Nat) : Expr :=
  let shifted :=
    if place == 0 then word else mkApp2 (mkConst ``Nat.shiftRight) word (nat (width * place))
  mkApp2 (mkConst ``Nat.land) shifted (nat (2 ^ width - 1))

/-- Entries one literal of a lookup holds. The kernel keeps each shifted literal it computes, so
a larger literal costs memory for every row read and a smaller one deepens the search. -/
def chunk : Nat := 1024

/-- Indices one acceptance theorem covers. The kernel's reduction caches grow with the work
of one theorem and slow as they grow; a block keeps them small, and bounds how many shifted
literals are alive at once. -/
def block : Nat := 64

/-- A case analysis on a Boolean by `Bool.rec`, which the kernel reduces at a constructor in one
step. -/
private def chooseExpr (result test whenFalse whenTrue : Expr) : Expr :=
  mkApp4 (mkConst ``Bool.rec [Level.one]) (mkLambda `_ .default (mkConst ``Bool) result)
    whenFalse whenTrue test

/-- Bits one printed literal holds at most. The code generator prints every literal of a
definition in decimal, in time quadratic in its length: a literal of `chunk` claims took half a
second, and a certificate has thousands. It also compiles a definition in time that grows faster
than its number of literals, so the pieces are no shorter than printing needs: at 2,048 bits
Insurance's tables took 76 s to compile, and at this size 4 s. -/
def piece : Nat := 16384

/-- The number whose digits in base `2 ^ width` are the pieces, least significant first. The
generated form of a table states each of its literals this way, in pieces short enough to print.
The kernel computes it back to the literal, once for each literal, to see the two forms
equal. -/
def joined (width : Nat) : List Nat → Nat
  | [] => 0
  | head :: rest => Nat.lor (Nat.shiftLeft (joined width rest) width) head

private def joinedExpr (value : Nat) : Expr :=
  let digit := 2 ^ piece - 1
  mkApp2 (mkConst ``joined) (nat piece) <|
    (List.range (value.log2 / piece + 1)).foldr
      (fun place rest => mkApp3 (mkConst ``List.cons [Level.zero]) natType
        (nat ((value >>> (piece * place)) &&& digit)) rest)
      (mkApp (mkConst ``List.nil [Level.zero]) natType)

/-- `function` at `argument`, reached by a step of `Nat.rec` at `Nat.succ argument`. To take the
step the kernel evaluates `argument` to a literal, and it hands `function` that literal, where an
application would hand it the term. The kernel keeps what it has reduced by the term reduced, so
two lookups at one address meet there only once the address is a literal: equal addresses are
then equal terms. -/
private def forcedExpr (result otherwise function argument : Expr) : Expr :=
  mkApp4 (mkConst ``Nat.rec [Level.one]) (mkLambda `_ .default natType result) otherwise
    (mkLambda `index .default natType (mkLambda `_ .default result (mkApp function (mkBVar 1))))
    (mkApp (mkConst ``Nat.succ) argument)

/-- The function and the argument of a `forcedExpr`. -/
private def forced? (term : Expr) : Option (Expr × Expr) :=
  match term.getAppFn, term.getAppArgs with
  | .const ``Nat.rec _,
    #[_, _, .lam _ _ (.lam _ _ (.app function (.bvar 1)) _) _, .app (.const ``Nat.succ _) argument] =>
      some (function, argument)
  | _, _ => none

/-- The form code is generated from, of a term in the form the kernel reduces. Each `Bool.rec`
at a Boolean becomes the `Bool.casesOn` the kernel unfolds to it, which the code generator
compiles where it has nothing for a recursor. Each `forcedExpr` becomes its function at its
argument, which is one step of its recursor. Each literal longer than `piece` bits becomes the
number `joined` from pieces of that length. The two terms are equal by reduction, at a cost in
the number of pieces. -/
partial def codeForm : Expr → Expr
  | .lit (.natVal value) => if value.log2 < piece then nat value else joinedExpr value
  | .lam name domain body info => .lam name domain (codeForm body) info
  | term@(.app ..) =>
      match forced? term with
      | some (function, argument) => mkApp (codeForm function) (codeForm argument)
      | none =>
          let function := term.getAppFn
          let arguments := term.getAppArgs.map codeForm
          if function.isConstOf ``Bool.rec && arguments.size == 4 then
            mkApp4 (mkConst ``Bool.casesOn function.constLevels!) arguments[0]! arguments[3]!
              arguments[1]! arguments[2]!
          else mkAppN (codeForm function) arguments
  | term => term

/-- A binary search over a table's literals by the number of the chunk, one case analysis on one
comparison a level. A side that is one chunk is its literal. -/
private partial def searchExpr (words : Array Nat) (low high : Nat) : Expr :=
  let side (low high : Nat) : Expr :=
    if high - low ≤ 1 then nat words[low]! else mkApp (searchExpr words low high) (mkBVar 0)
  let middle := low + (high - low + 1) / 2
  mkLambda `chunk .default natType <|
    chooseExpr natType (mkApp2 (mkConst ``Nat.ble) (nat middle) (mkBVar 0))
      (side low middle) (side middle high)

/-- A function from an index to the entry `entry` builds from that row's fields, `fields` of
them, `chunk` rows to a literal. The row's word is its literal shifted and masked, and `entry`
is stated once, on that word. Every step is one the kernel's natural-number arithmetic or a
recursor takes directly.

The index is forced, and so is the number of the chunk the search is given. A check reads rows
at addresses it has computed from other rows, and a block of indices reads few chunks: with the
addresses literals, the search runs once for each chunk the block reads and a row is cut once
however many entries refer to it. -/
private def tableExpr (fields : Nat) (result : Expr) (table : PluckRuntime.Packed)
    (entry : (Nat → Expr) → Expr) : Expr :=
  let absent := entry fun _ => nat 0
  if table.size == 0 then mkLambda `index .default natType absent
  else
    let bits := table.width * fields
    let word :=
      if table.literals.size ≤ 1 then nat (table.literals[0]?.getD 0)
      else
        forcedExpr natType (nat 0) (searchExpr table.literals 0 table.literals.size)
          (mkApp2 (mkConst ``Nat.div) (mkBVar 0) (nat chunk))
    let row :=
      mkApp2 (mkConst ``Nat.land)
        (mkApp2 (mkConst ``Nat.shiftRight) word
          (mkApp2 (mkConst ``Nat.mul) (nat bits)
            (mkApp2 (mkConst ``Nat.mod) (mkBVar 0) (nat chunk))))
        (nat (2 ^ bits - 1))
    let read :=
      mkLambda `word .default natType (entry fun place => fieldExpr (mkBVar 0) table.width place)
    mkLambda `index .default natType <|
      forcedExpr result absent (mkLambda `index .default natType (mkApp read row)) (mkBVar 0)

/-- A certificate's tables as a closed `Tables` term: their sizes as literals and each table as
a lookup function, with the order's inverse beside the order. It analyses cases by `Bool.rec`
on whole literals, forces each address it looks up, and is the form the kernel is asked to
reduce; `codeForm` of it is the form code is generated from. -/
def tablesExpr (tables : PluckRuntime.Tables) : Expr :=
  let number (table : PluckRuntime.Packed) := tableExpr 1 natType table fun field => field 0
  let rule (field : Nat → Expr) :=
    chooseExpr (mkConst ``Rule) (mkApp2 (mkConst ``Nat.beq) (field 4) (nat 0))
      (mkApp3 (mkConst ``Rule.split) (field 5) (field 6) (field 7)) (mkConst ``Rule.terminal)
  mkAppN (mkConst ``Tables.mk) #[
    nat tables.order.size, nat tables.nodes.size, nat tables.claims.size, nat tables.roots.size,
    number tables.order, number tables.positions,
    tableExpr 3 (mkConst ``Node) tables.nodes
      (fun field => mkApp3 (mkConst ``Node.mk) (field 0) (field 1) (field 2)),
    tableExpr 8 (mkConst ``Claim) tables.claims
      (fun field => mkApp2 (mkConst ``Claim.mk)
        (mkApp4 (mkConst ``Statement.mk) (field 0) (field 1) (field 2) (field 3)) (rule field)),
    number tables.roots, number tables.steps]

/-- A refusal, with the field that states a larger capacity where the refusal
names one of the request's. -/
private def refusal (message : String) : String :=
  let fields := [("certify_nodes_max", "nodes"), ("certify_claims_max", "claims"),
    ("certify_ite_calls_max", "iteCalls")]
  match fields.find? fun (name, _) => (message.splitOn name).length > 1 with
  | some (_, field) =>
      s!"Pluck refused the circuit: {message}. A larger one is stated as \
        `(capacity := \{ {field} := some … })`"
  | none => s!"Pluck refused the circuit: {message}"

/-- Pluck's certificate for a circuit, read into packed tables by compiled code. The
request allows Pluck the work `capacity` states, and Pluck's own where it
states none. Nothing here checks the certificate: the kernel does, when its
tables' acceptance is stated. -/
def certified (circuit : Circuit) (capacity : Protocol.Capacity := {}) :
    Except String PluckRuntime.Tables := do
  let certificate ←
    (PluckRuntime.certify (Discrete.Table.request circuit capacity).compress).mapError refusal
  (PluckRuntime.read Protocol.schema chunk certificate).mapError
    (s!"Pluck's certificate cannot be read: {·}")

private def accepted (statement : Expr) : MetaM Expr := do
  mkAuxTheorem (← mkEq statement (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- A proof of `allBetween test low count = true`: one theorem for at most `block` indices, and
otherwise two halves joined, so the proof is as deep as the logarithm of the count. A proof that
extended the checked indices one block at a time was as deep as the number of blocks, and the
kernel refuses a definition holding one that deep. -/
private partial def acceptedBetween (test : Expr) (low count : Nat) : MetaM Expr := do
  if count ≤ block then
    accepted (mkApp3 (mkConst ``allBetween) test (nat low) (nat count))
  else
    let first := (count + block - 1) / block / 2 * block
    let left ← acceptedBetween test low first
    let right ← acceptedBetween test (low + first) (count - first)
    return mkApp6 (mkConst ``allBetween_append) test (nat low) (nat first) (nat (count - first))
      left right

/-- A proof of `allBelow test size = true`, assembled from one theorem per `block` indices. -/
private def acceptedBelow (test : Expr) (size : Nat) : MetaM Expr := do
  return mkApp3 (mkConst ``allBelow_of_allBetween) test (nat size)
    (← acceptedBetween test 0 size)

/-- Run `work` outside the elaboration's heartbeat limit, and leave the heartbeat count as it
was. A heartbeat is an allocation, in compiled code as in the elaborator, so reading a
certificate and stating its tables spend heartbeats in proportion to its entries: about 220 an
entry, which is the default limit of 200,000 thousand at 900,000 entries. That work is not a
search. Its bound is the request's capacity, which the caller states, and the limit stays what
bounds everything around it. A pure computation the exemption is to cover is asked for inside
`work` through `IO.lazyPure`: written as a plain term it is evaluated while the action is built,
before this has read the count. -/
private def uncharged {α : Type} (work : TacticM α) : TacticM α := do
  let start ← IO.getNumHeartbeats
  try
    withTheReader Core.Context (fun context => { context with maxHeartbeats := 0 }) work
  finally
    IO.setNumHeartbeats start

/-- The work a request allows Pluck: a `Protocol.Capacity`, whose `nodes`,
`claims` and `iteCalls` each bound one count and are Pluck's own when left
out. -/
syntax pluckCapacity := "(" &"capacity" " := " term ")"

private def stated : Option (TSyntax ``pluckCapacity) → TacticM Protocol.Capacity
  | none => pure {}
  | some option => do
    let `(pluckCapacity| (capacity := $value)) := option | throwUnsupportedSyntax
    let capacity ← instantiateMVars
      (← Tactic.elabTermEnsuringType value (some (mkConst ``Protocol.Capacity)))
    if capacity.hasExprMVar || capacity.hasFVar then
      throwError "pluck_certify: the capacity is not a closed term:{indentExpr capacity}"
    unsafe evalExpr Protocol.Capacity (mkConst ``Protocol.Capacity) capacity

/-- A source that waits on the plain walk: the circuit of `Fragment.ofPlain program proof`, with
the proof that `Fragment.circuit? program` is present not yet given. The answer is that proof,
the option, and the arguments of `Fragment.circuit?`. -/
private def pendingPlain (source : Expr) : MetaM (Option (MVarId × Expr × Array Expr)) := do
  let #[proof] := (source.collectMVars {}).result | return none
  let type ← whnfR (← instantiateMVars (← proof.getType))
  let some (_, present, _) := type.eq? | return none
  unless present.isAppOfArity ``Option.isSome 2 do return none
  let found := present.appArg!
  unless found.isAppOfArity ``Discrete.Fragment.circuit? 4 do return none
  let fragment := mkAppN (mkConst ``Discrete.Fragment.ofPlain) (found.getAppArgs.push (mkMVar proof))
  unless (source.find? (· == fragment)).isSome do return none
  return some (proof, found, found.getAppArgs)

/-- The walk over the circuit the plain emitters build for a program, stated over `found`, which
is `Fragment.circuit? program`, and false where it is absent. -/
private def plainWalk (tables found : Expr) : MetaM Expr :=
  mkAppM ``Tables.sourceValidAt
    #[tables, mkLambda `circuit .default (mkConst ``Circuit) (mkBVar 0), found]

/-- From `valid`, that walk accepted, and the arguments of a `Fragment.ofPlain`: the circuit the
compiler gives the fragment and the walk over it, which `Fragment.ofPlain_circuit` carries from
the circuit the plain emitters build. -/
private def plainSource (tables valid : Expr) (arguments : Array Expr) : MetaM (Expr × Expr) := do
  let equation := mkAppN (mkConst ``Discrete.Fragment.ofPlain_circuit) arguments
  let some (_, compiled, read) := (← inferType equation).eq?
    | throwError "{equation} is not an equation"
  let walked := mkLambda `circuit .default (mkConst ``Circuit)
    (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Tables.sourceValid) tables (mkBVar 0)) (mkConst ``Bool.true))
  return (compiled, mkApp6 (mkConst ``Eq.subst [Level.one]) (mkConst ``Circuit) walked read
    compiled (← mkEqSymm equation)
    (← mkAppM ``Tables.sourceValidAt_get #[valid, arguments.back!]))

/-- `pluck_certify` closes a goal `Protocol.Checked source`, which a
`CheckedTable fragment` is, for a circuit `source` the goal determines. It
evaluates the circuit, asks Pluck for a certificate, and states the
certificate's compilation as `Tables`, twice: in the form the kernel reduces in
the fewest steps and in the form code is generated from, with one theorem that
they are equal. Each part of the check of the first is proved by theorems whose
value is `Eq.refl true`, one for the walk over the source and one for each
`block` indices of a table. The kernel accepts those by evaluating the check.
The theorems are joined as a balanced tree and the whole is one theorem about
the second form, which `Tables.accepted` carries to the reference checker.
Pluck's work, the statement of its tables and the assembly of that theorem are
bounded by the capacity and not by `maxHeartbeats`.

The source may wait on a recognition, as `pluck_recognize` leaves it: the
circuit of `Fragment.ofPlain program proof`, with the proof that
`Fragment.circuit? program` is present not yet given. The walk is then stated
over `Fragment.circuit? program` itself, the circuit the plain emitters build in
one pass over the program, and false where it is absent. The kernel's one
evaluation of it gives both that proof and the walk, and
`Fragment.ofPlain_circuit` carries the walk to the compiler's circuit. The
kernel reduces neither the recognition nor the compiler, and a program outside
the fragment is refused here.

`pluck_certify (capacity := c)` states the work the request allows Pluck. A
circuit past a capacity is refused, and the refusal names it. -/
elab "pluck_certify" capacity:(pluckCapacity)? : tactic => do
  let capacity ← stated capacity
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    let some source := target.app1? ``Protocol.Checked
      | throwError "pluck_certify: expected a checked circuit table, got{indentExpr target}"
    let source ← instantiateMVars source
    let plain ← pendingPlain source
    if source.hasFVar || (source.hasExprMVar && plain.isNone) then
      throwError "pluck_certify: the goal does not determine a closed circuit:{indentExpr source}"
    let optional (found : Expr) : TacticM Circuit := do
      let read ← unsafe evalExpr (Option Circuit)
        (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Circuit)) found
      match read with
      | some circuit => pure circuit
      | none => throwError "pluck_certify: the program is outside the discrete fragment:\
          {indentExpr found}\nis `none`"
    let circuit ← match plain with
      | some (_, found, _) => optional found
      | none => unsafe evalExpr Circuit (mkConst ``Circuit) source
    let (source, tables, accepted) ← uncharged do
      let read ← match ← IO.lazyPure fun _ => certified circuit capacity with
        | .ok read => pure read
        | .error message => throwError "pluck_certify: {message}"
      let stated := tablesExpr read
      let reduced ← mkAuxDefinition (← mkAuxDeclName `_pluck_reduced) (mkConst ``Tables) stated
        (compile := false)
      let tables ← mkAuxDefinition (← mkAuxDeclName `_pluck) (mkConst ``Tables) (codeForm stated)
      let same ← mkAuxTheorem (← mkEq reduced tables) (← mkEqRefl reduced)
      let part (test : Name) (size : Nat) := acceptedBelow (mkApp (mkConst test) reduced) size
      let (source, linked) ← match plain with
        | some (proof, found, arguments) =>
          let valid ← accepted (← plainWalk reduced found)
          let present ← mkAppM ``Tables.sourceValidAt_isSome #[valid]
          proof.assign present
          plainSource reduced valid (arguments.push present)
        | none =>
          pure (source, ← accepted (mkApp2 (mkConst ``Tables.sourceValid) reduced source))
      let proof := mkAppN (mkConst ``Tables.check_intro) #[reduced, source,
        linked,
        ← part ``Tables.orderValid read.order.size,
        ← part ``Tables.nodeValid read.nodes.size,
        ← part ``Tables.rootValid read.roots.size,
        ← part ``Tables.claimValid read.claims.size]
      let holds (tables : Expr) :=
        mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
          (mkApp2 (mkConst ``Tables.check) tables source) (mkConst ``Bool.true)
      let accepted ← mkAuxTheorem (holds tables)
        (mkApp6 (mkConst ``Eq.subst [Level.one]) (mkConst ``Tables)
          (mkLambda `tables .default (mkConst ``Tables) (holds (mkBVar 0))) reduced tables same
          proof)
      return (source, tables, accepted)
    goal.assign (mkApp3 (mkConst ``Protocol.Checked.mk) source
      (mkApp (mkConst ``Tables.compilation) tables)
      (mkApp3 (mkConst ``Tables.accepted) tables source accepted))

/-- The four tests over indices of a table, with the field of `Tables` each runs to. -/
private def indexTests : Array (Name × Nat) :=
  #[(``Tables.orderValid, 0), (``Tables.nodeValid, 1), (``Tables.rootValid, 3),
    (``Tables.claimValid, 2)]

/-- Where part `part` of `parts` starts among `size` indices: a multiple of `block`, so the
parts split the blocks one theorem covers and not the indices. -/
def partStart (size parts part : Nat) : Nat :=
  if part ≥ parts then size else min size ((size + block - 1) / block * part / parts * block)

private def unchargedTerm {α : Type} (work : TermElabM α) : TermElabM α := do
  let start ← IO.getNumHeartbeats
  try
    withTheReader Core.Context (fun context => { context with maxHeartbeats := 0 }) work
  finally
    IO.setNumHeartbeats start

private def statedCapacity : Option Term → TermElabM Protocol.Capacity
  | none => pure {}
  | some value => do
    let capacity ← instantiateMVars
      (← Term.elabTermEnsuringType value (some (mkConst ``Protocol.Capacity)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let capacity ← instantiateMVars capacity
    if capacity.hasExprMVar || capacity.hasFVar then
      throwError "pluck_tables: the capacity is not a closed term:{indentExpr capacity}"
    unsafe evalExpr Protocol.Capacity (mkConst ``Protocol.Capacity) capacity

private def partName (base : Name) (part : Nat) (test : Name) : Name :=
  ((base ++ `part).appendIndexAfter part).str test.getString!

private def addTheorem (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl <| .thmDecl { name, levelParams := [], type, value }

private def literalValue (constant : Name) : MetaM Nat := do
  let some value := (← getConstInfo constant).value? | throwError "{constant} has no value"
  let some count := value.rawNatLit? | throwError "{constant} is not a literal"
  return count

private def literalField (tables : Name) (field : Nat) : MetaM Nat := do
  let some value := (← getConstInfo tables).value? | throwError "{tables} has no value"
  let some size := value.getAppArgs[field]!.rawNatLit? | throwError "{tables}: no size {field}"
  return size

/-- `pluck_tables tables := fragment parts n (capacity := c)` certifies the circuit of
`fragment`, a constant, with Pluck, and states `tables.fragment`, the certificate's tables as
`tables` in the form the kernel reduces, `tables.source` accepting the walk over the circuit,
and `tables.parts := n`. Where `fragment` is stated as `Fragment.ofPlain program proof`, the
kernel walks the circuit the plain emitters build in one pass over the program, in
`tables.walk`, and reduces neither a recognition nor the compiler. Each of `n` modules that
import this one accepts one part of the entry checks by `pluck_accept tables part k`, and
`pluck_table (from := tables)` assembles them, so Lake checks the parts in parallel. `tables`
is noncomputable: `pluck_code tables` states its code. -/
syntax (name := pluckTablesCommand)
  "pluck_tables " ident " := " ident ppSpace &"parts" ppSpace num (pluckCapacity)? : command

elab_rules : command
  | `(pluck_tables $name := $fragment parts $count $[$capacity]?) =>
    Command.liftTermElabM <| unchargedTerm do
      let capacity ← match capacity with
        | none => statedCapacity none
        | some option => do
          let `(pluckCapacity| (capacity := $value)) := option | throwUnsupportedSyntax
          statedCapacity (some value)
      let base := (← getCurrNamespace) ++ name.getId
      let fragmentName ← realizeGlobalConstNoOverload fragment
      let fragmentInfo ← getConstInfo fragmentName
      let fragmentExpr := mkConst fragmentName
      let target ← whnfR (← instantiateMVars
        (← mkAppM ``Discrete.Table.CheckedTable #[fragmentExpr]))
      let some source := target.app1? ``Protocol.Checked
        | throwError "pluck_tables: {fragment} is not a recognized fragment"
      let source ← instantiateMVars source
      let plain := ((fragmentInfo.value?.map (·.consumeMData)).filter
        (·.isAppOfArity ``Discrete.Fragment.ofPlain 5)).map fun value =>
          (mkAppN (mkConst ``Discrete.Fragment.circuit?) (value.getAppArgs.extract 0 4),
            value.getAppArgs)
      let evaluated ← match plain with
        | some (found, arguments) => mkAppM ``Option.get #[found, arguments.back!]
        | none => pure source
      let circuit ← unsafe evalExpr Circuit (mkConst ``Circuit) evaluated
      let read ← match ← IO.lazyPure fun _ => certified circuit capacity with
        | .ok read => pure read
        | .error message => throwError "pluck_tables: {message}"
      addAndCompile <| .defnDecl (mkDefinitionValEx (base ++ `fragment) [] fragmentInfo.type
        fragmentExpr .abbrev .safe [base ++ `fragment])
      addDecl <| .defnDecl (mkDefinitionValEx base [] (mkConst ``Tables) (tablesExpr read)
        (.regular 0) .safe [base])
      modifyEnv (addNoncomputable · base)
      let holds (statement : Expr) : MetaM Expr := mkEq statement (mkConst ``Bool.true)
      let accepted := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let linked ← match plain with
        | some (found, arguments) => do
          addTheorem (base ++ `walk) (← holds (← plainWalk (mkConst base) found)) accepted
          pure (← plainSource (mkConst base) (mkConst (base ++ `walk)) arguments).2
        | none => pure accepted
      addTheorem (base ++ `source)
        (← holds (mkApp2 (mkConst ``Tables.sourceValid) (mkConst base) source)) linked
      addAndCompile <| .defnDecl (mkDefinitionValEx (base ++ `parts) [] (mkConst ``Nat)
        (nat count.getNat) .abbrev .safe [base ++ `parts])

/-- `pluck_code tables` states `tables.code`, the tables `pluck_tables` stated in the form code
is generated from, and the theorem `tables.code_eq : tables = tables.code`, by reduction, as a
`csimp` theorem: compiled code that names `tables` runs `tables.code`. A module that delivers a
sampler assembled from `tables` imports the module this is in. Accepting the tables needs
neither, and the code of a large certificate's tables takes longer to write than the kernel
takes to accept them. -/
syntax (name := pluckCodeCommand) "pluck_code " ident : command

elab_rules : command
  | `(pluck_code $name) => Command.liftTermElabM <| unchargedTerm do
      let base ← realizeGlobalConstNoOverload name
      let some stated := (← getConstInfo base).value? | throwError "pluck_code: {name} has no value"
      let code := base ++ `code
      addAndCompile <| .defnDecl (mkDefinitionValEx code [] (mkConst ``Tables) (codeForm stated)
        (.regular 0) .safe [code])
      addTheorem (base ++ `code_eq) (← mkEq (mkConst base) (mkConst code))
        (← mkEqRefl (mkConst base))
      Compiler.CSimp.add (base ++ `code_eq) .global

/-- `pluck_accept tables part k` accepts part `k` of the entry checks of tables stated by
`pluck_tables`, one theorem for each of the four tests, in blocks as `pluck_certify` does. -/
syntax (name := pluckAcceptCommand) "pluck_accept " ident ppSpace &"part" ppSpace num : command

elab_rules : command
  | `(pluck_accept $name part $index) => Command.liftTermElabM <| unchargedTerm do
      let base ← realizeGlobalConstNoOverload name
      let tables := mkConst base
      let parts ← literalValue (base ++ `parts)
      let part := index.getNat
      for (test, field) in indexTests do
        let size ← literalField base field
        let low := partStart size parts part
        let high := partStart size parts (part + 1)
        let proof ← acceptedBetween (mkApp (mkConst test) tables) low (high - low)
        let statement := mkApp3 (mkConst ``allBetween) (mkApp (mkConst test) tables) (nat low)
          (nat (high - low))
        addTheorem (partName base part test) (← mkEq statement (mkConst ``Bool.true)) proof

/-- `pluck_assemble tables` closes the goal `Protocol.Checked source` of the fragment
`pluck_tables` was given, from the parts `pluck_accept` accepted. -/
elab "pluck_assemble " name:ident : tactic => do
  let goal ← getMainGoal
  let base ← realizeGlobalConstNoOverload name
  let parts ← literalValue (base ++ `parts)
  let tables := mkConst base
  let target ← whnfR (← instantiateMVars (← goal.getType))
  let some source := target.app1? ``Protocol.Checked
    | throwError "pluck_assemble: expected a checked circuit table, got{indentExpr target}"
  let source ← instantiateMVars source
  let stated := ((← getConstInfo (base ++ `source)).type.appFn!.appArg!).appArg!
  unless ← isDefEq source stated do
    throwError "pluck_assemble: {name} certifies{indentExpr stated}\n\
      and the goal asks for{indentExpr source}"
  for part in [0:parts] do
    unless (← getEnv).contains (partName base part ``Tables.claimValid) do
      throwError "pluck_assemble: part {part} of {parts} of {name} is not imported here; \
        it is accepted by `pluck_accept {name} part {part}`"
  let mut proofs : Array Expr := #[]
  for (test, field) in indexTests do
    let size ← literalField base field
    let testExpr := mkApp (mkConst test) tables
    let mut proof := mkConst (partName base 0 test)
    for part in [1:parts] do
      let low := partStart size parts part
      let high := partStart size parts (part + 1)
      proof := mkApp6 (mkConst ``allBetween_append) testExpr (nat 0) (nat low) (nat (high - low))
        proof (mkConst (partName base part test))
    proofs := proofs.push (mkApp3 (mkConst ``allBelow_of_allBetween) testExpr (nat size) proof)
  goal.assign (mkApp3 (mkConst ``Protocol.Checked.mk) source
    (mkApp (mkConst ``Tables.compilation) tables)
    (mkApp3 (mkConst ``Tables.accepted) tables source
      (mkAppN (mkConst ``Tables.check_intro) #[tables, source,
        mkConst (base ++ `source), proofs[0]!, proofs[1]!, proofs[2]!, proofs[3]!])))

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Rules
open RePPL.Inference.Circuits.Discrete RePPL.Inference.Circuits.Discrete.Table
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

open RePPL.Inference.Exact.Encoded (Encoding)
open RePPL.Inference.Exact.Blocks.TableBlock (CodeCertificate TableCertificate codeBlock)

/-- `pluck_recognize` closes a goal `Fragment source` with `Fragment.ofPlain source proof`, the
fragment the walk reads, and leaves the proof that the walk reads one to `pluck_certify`, which
runs next on the circuit of that fragment and has the kernel walk the program once for both. -/
elab "pluck_recognize" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let type ← goal.getType
    let fragment ← instantiateMVars
      (← Tactic.elabTermEnsuringType (← `(Fragment.ofPlain _ ?_)) (some type))
    goal.assign fragment
    replaceMainGoal []

/-- `pluck_table` closes a goal `CodeCertificate environment result source
encoding form`, and chooses `form` where the goal leaves it open. It recognizes
`source` in the discrete fragment by reduction, certifies the recognized
circuit with `pluck_certify`, and reads the program's exact masses off the
checked diagram. The kernel walks the program once: the theorem that links the
tables to the circuit is also the one that the program is recognized, and it
reduces `Fragment.circuit?`, a fold over the program.

A closed program at the closed encoding gets a dense table of rational
literals with one mass per outcome, `literalCode`: two at a Boolean. One pass
over the checked diagram counts every node, each entry reads its outcome's
root, and the delivered code runs no fold. In any other context the masses are
a fold over the diagram in the program's own context, which the delivered code
runs at the free variables it is called with: `countCode`, a pair, at a Boolean
program, and `tableCode`, a dense table with one mass per outcome, at a program
that returns a finite value or a tuple of Booleans and finite values.

`pluck_table (capacity := c)` passes the capacity to `pluck_certify`. -/
private partial def pluckTable (capacity : Option (TSyntax ``pluckCapacity)) : TacticM Unit :=
    Term.withoutErrToSorry <| withoutRecover do
  let saved ← saveState
  try
    evalTactic (← `(tactic|
      (first
        | refine TableCertificate.toCode (CheckedTable.certificate (fragment := ?_) ?_ ?_)
        | refine CheckedTable.countCertificate (fragment := ?_) ?_ ?_
        | refine CheckedTable.denseCertificate (fragment := ?_) ?_ ?_
        | fail "pluck_table: the goal is not the table certificate of a program"
       · pluck_recognize
       · pluck_certify $[$capacity]?
       · exact FirstOrderInterpretation.ofBuildable _ _ _ (by decide +kernel))))
  catch original =>
    if original.isRuntime then throw original
    saved.restore
    try
      withMainContext do
        let proof ← mkConstWithFreshMVarLevels
          ``RePPL.Inference.Exact.Blocks.TableBlock.CodeCertificate.discardProbability
        replaceMainGoal (← (← getMainGoal).apply proof)
      evalTactic (← `(tactic| rfl))
      evalTactic (← `(tactic| safe))
      pluckTable capacity
    catch failure =>
      if failure.isRuntime then throw failure
      saved.restore
      throw original

elab "pluck_table" capacity:(pluckCapacity)? : tactic => pluckTable capacity

/-- `pluck_table (from := tables)` closes the same goals from tables `pluck_tables` stated
and parts `pluck_accept` accepted in modules this one imports. The sampler it gives is
delivered in a module that also imports the tables' code, which `pluck_code` states. -/
syntax "pluck_table " "(" &"from" " := " ident ")" : tactic

macro_rules
  | `(tactic| pluck_table (from := $name)) => do
    let fragment := mkIdentFrom name (name.getId ++ `fragment)
    `(tactic|
      (first
        | refine TableCertificate.toCode (CheckedTable.certificate (fragment := $fragment) ?_ ?_)
        | refine CheckedTable.countCertificate (fragment := $fragment) ?_ ?_
        | refine CheckedTable.denseCertificate (fragment := $fragment) ?_ ?_
        | fail "pluck_table: the goal is not the table certificate of the fragment"
       · pluck_assemble $name
       · exact FirstOrderInterpretation.ofBuildable _ _ _ (by decide +kernel)))

/-- Below both enumerated blocks, which finish on every finite Boolean block:
`derive` reaches Pluck only where a script applies it. -/
def pluckBlockRank : PolicyRank := { category := .weightedDraw, value := 700 }

/-- A properly weighted sampler of a program in the discrete fragment, which
returns a tuple of Booleans and finite values, at any first-order context and
encoding, from a decision diagram Pluck compiles and the kernel checks.

`certificate` is the program's table certificate, by `pluck_table`, which also
fixes the table's form. The delivered code computes the program's exact mass at
every outcome once, draws an outcome in proportion to them, and returns their
total as the weight. It enumerates no execution when it runs: at a closed
program the masses are literals, and otherwise they are one fold
with a step for each input of the circuit, each step two multiplications and
an addition for every entry of a vector as wide as the diagram's layout.

`#deliver` unfolds the constants of its own file, so a sampler delivered in
the file that derives it has the certificate's tables compiled a second time,
inside the delivered definition, in proportion to the certificate. Derived in
one module and delivered in a module that imports it, the tables stay one
compiled constant: at 866 thousand nodes and 883 thousand claims the
delivery's compilation is 74,153 thousand heartbeats in the same file and 78
thousand from an importing one. -/
@[algorithm pluckBlockRank] noncomputable def pluckBlock {α : Type} {parameters : Probability.Measure.Space α}
    {context : Ctx} {environment : FirstOrderContext context}
    {encoding : Encoding parameters environment} {grade : Grade} {ty : Ty}
    {result : RePPL.Ch.Syntax.FirstOrder ty}
    {form : RePPL.Inference.Exact.Enumerate.Form.TableForm result}
    {source : Code context grade ty}
    (certificate : CodeCertificate environment result source encoding form.toIntegralForm := by
      pluck_table) :
    Inference.Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment source
      encoding :=
  codeBlock certificate

end Church.Pluck
