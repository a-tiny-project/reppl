import RePPL.Ag.Derive
import RePPL.Ag.Continuous.Inner
import RePPL.Ag.Templates.FiniteRatio
import RePPL.Ch.Surface
import Trust.Claim

/-! Certified inner tables are constructed during elaboration. The cache key
is a registered program and the closed argument values determining its law.
A queried point never enters this store. Each entry names a declaration
holding the whole table and the evaluator equation that certifies it.

Inside `ch%`, three value forms read an exact answer about a registered
program before the enclosing source is registered, and insert its scalar as
ordinary Church code:

* `prob (f args) point` is the mass `f args` places at `point`;
* `total (f args)` is the total mass of `f args`;
* `densityAt answer point` is a named exact density answer's selected version
  at `point`.

A law argument ranges over finitely many values, so each value has its own
cached table, and the inserted code branches on the argument. A point is a
runtime value, which the code compares with each row of the table. -/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Term Meta

private structure InnerTable where
  family : Name
  source : Expr
  declaration : Name

private initialize innerTables : SimplePersistentEnvExtension InnerTable (Array InnerTable) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

/-- Read construction counts from the actual store of certified declarations.
The count increases only when a new law key is successfully constructed. -/
def innerTableConstructions (environment : Environment) : Array (Name × Nat) := Id.run do
  let mut counts : Array (Name × Nat) := #[]
  for entry in innerTables.getState environment do
    if let some index := counts.findIdx? (·.1 == entry.family) then
      counts := counts.modify index fun (family, count) => (family, count + 1)
    else
      counts := counts.push (entry.family, 1)
  return counts

/-- Construct a closed law's whole exact table once, or read its certified
declaration. The stored Out equation is agreement with uncached evaluation.
Elaboration rollback also rolls back this environment extension. -/
def cachedInnerTable (family : Name) (source : Expr) : TermElabM Expr := do
  unless Ch.registeredProgram (← getEnv) family do
    throwError "inner value: no exact answer for {MessageData.ofConstName family}"
  let source := (← instantiateMVars source).consumeMData
  if source.hasFVar || source.hasMVar || source.hasLooseBVars || source.hasLevelParam then
    throwError "inner value: no exact answer for {MessageData.ofConstName family}"
  for entry in innerTables.getState (← getEnv) do
    if entry.family == family && entry.source == source then
      return mkConst entry.declaration
  let expected ← mkAppM ``ExactTable #[source]
  let certificate ← elabTermEnsuringType (← `(by derive)) (some expected)
  synthesizeSyntheticMVarsNoPostponing
  let certificate ← instantiateMVars certificate
  let table ← withTransparency .all <| reduce (← mkAppM ``Subtype.val #[certificate])
  let equation ← mkAppM ``Subtype.property #[certificate]
  -- The reduced table and the certificate's are equal only by evaluation, so
  -- the predicate is read from the type rather than inferred from the proof.
  let .app (.app (.const ``Subtype levels) carrier) predicate ← whnfD expected
    | throwError "inner value: no exact answer for {MessageData.ofConstName family}"
  let body := mkApp4 (.const ``Subtype.mk levels) carrier predicate table equation
  let environment ← getEnv
  let name := mkPrivateName environment (← mkFreshUserName `_innerTable)
  addDecl (.defnDecl (mkDefinitionValEx name [] expected body
    (.regular (getMaxHeight environment body + 1)) .safe [name]))
  modifyEnv (addNoncomputable · name)
  modifyEnv (innerTables.addEntry · { family, source, declaration := name })
  return mkConst name

/-! ### Exact masses as Church code -/

section Masses

open RePPL.Ch RePPL.Ch.Semantics Problib.Measure Problib.Real Templates

variable {ty : Ty} {result : FirstOrder ty}

/-- The test of the point at the head of the context against one value, or
`false` where the value has no test. -/
def pointTest (equality : FiniteEquality result) (value : ty.denote Finite.base) : [ty] ⊢ 𝔹 :=
  (equality.test? value).getD (.bool false)

theorem pointTest_pure (equality : FiniteEquality result) (value : ty.denote Finite.base) :
    Ch.Pure (pointTest equality value) := by
  unfold pointTest
  cases found : equality.test? value with
  | none => rfl
  | some code => exact equality.test?_pure found

theorem pointTest_eval (equality : FiniteEquality result) {value : ty.denote Finite.base}
    (tested : (equality.test? value).isSome = true) (input : ty.denote base) :
    (pointTest equality value).eval base (pointTest_pure equality value) (input, ()) =
      true ↔ Finite.embed result value = input := by
  obtain ⟨code, found⟩ := Option.isSome_iff_exists.mp tested
  generalize pointTest_pure equality value = pure
  revert pure
  unfold pointTest
  rw [found]
  exact fun pure => (equality.test?_iff found pure input).trans eq_comm

/-- Church code for the weight rows place at the point at the head of the
context: each row adds its weight where the point equals its value and zero
elsewhere, so the code grows by one sum per row. -/
def massCode (equality : FiniteEquality result) :
    List (ty.denote Finite.base × Finite.NNTerm) → ([ty] ⊢ ℝ≥0)
  | [] => .nnrat 0
  | (value, weight) :: rest =>
    .nnrealAdd (.ite (pointTest equality value) (weightCode weight) (.nnrat 0))
      (massCode equality rest)

/-- Whether every row's value has a test and every weight a quotation. -/
def massChecked (equality : FiniteEquality result)
    (rows : List (ty.denote Finite.base × Finite.NNTerm)) : Bool :=
  rows.all fun row =>
    (equality.test? row.1).isSome && (Finite.quoteNN? (context := [ty]) row.2.val).isSome

theorem massCode_pure (equality : FiniteEquality result) :
    (rows : List (ty.denote Finite.base × Finite.NNTerm)) → Ch.Pure (massCode equality rows)
  | [] => rfl
  | (value, weight) :: rest =>
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pointTest_pure equality value,
      Bool.and_eq_true_iff.mpr ⟨weightCode_pure weight, rfl⟩⟩, massCode_pure equality rest⟩

open Classical in
theorem massCode_eval (equality : FiniteEquality result) :
    (rows : List (ty.denote Finite.base × Finite.NNTerm)) → massChecked equality rows = true →
      ∀ input : ty.denote base,
        (massCode equality rows).eval base (massCode_pure equality rows) (input, ()) =
          (Finite.Table.weightWhere ⟨rows⟩ fun value =>
            decide (Finite.embed result value = input)).denote
  | [], _, _ => NNReal.ofRat_zero.trans Finite.NNTerm.denote_zero.symm
  | (value, weight) :: rest, checked, input => by
    simp only [massChecked, List.all_cons, Bool.and_eq_true] at checked
    have tail := massCode_eval equality rest checked.2 input
    have test := pointTest_eval equality checked.1.1 input
    show _ = (if decide (Finite.embed result value = input) = true then
        Finite.NNTerm.add weight (Finite.Table.weightWhere ⟨rest⟩ fun value =>
          decide (Finite.embed result value = input))
      else Finite.Table.weightWhere ⟨rest⟩ fun value =>
          decide (Finite.embed result value = input)).denote
    simp only [massCode, Phrase.eval]
    split
    · rename_i accepted
      rw [if_pos (decide_eq_true (test.mp accepted)), Finite.NNTerm.denote_add,
        weightCode_eval checked.1.2, tail]
      rfl
    · rename_i refused
      have different : ¬Finite.embed result value = input := fun equal =>
        Bool.false_ne_true (refused.symm.trans (test.mpr equal))
      rw [if_neg fun held => different (of_decide_eq_true held), tail]
      exact (congrArg (NNReal.add · _) NNReal.ofRat_zero).trans (NNReal.zero_add _)

open Classical in
/-- At every point, the code reads the mass a closed program places there,
under every interpretation of the program: its exact table's weight at the
point. -/
@[trust_claim] theorem ExactTable.massCode_correct {grade : Grade} {source : Code [] grade ty}
    (table : ExactTable source) {environment : FirstOrderContext []}
    (equality : FiniteEquality result) (checked : massChecked equality table.val.weights = true)
    (interpretation : Interpretation environment result source)
    (point : ty.denote base) :
    ENNReal.finite ((massCode equality table.val.weights).eval base
        (massCode_pure equality _) (point, ())) =
      ⟦interpretation⟧ () (Set.singleton point) := by
  rw [massCode_eval equality _ checked point, table.sound interpretation, Finite.embedTable]
  exact (Finite.Table.toMeasure_map_weightWhere _ table.val _
    (result.singleton_measurable point) (fun value => decide (Finite.embed result value = point))
    fun _ _ => decide_eq_true_iff.symm).symm

/-- Church code for a table's total weight, or zero where it has no
quotation. -/
def totalCode (table : Finite.Table (ty.denote Finite.base)) : [] ⊢ ℝ≥0 :=
  (Finite.quoteNN? table.total.val).getD (.nnrat 0)

/-- Whether a table's total weight has a quotation. -/
def totalChecked (table : Finite.Table (ty.denote Finite.base)) : Bool :=
  (Finite.quoteNN? (context := []) table.total.val).isSome

theorem totalCode_pure (table : Finite.Table (ty.denote Finite.base)) :
    Ch.Pure (totalCode table) := by
  unfold totalCode
  cases quoted : (Finite.quoteNN? (context := []) table.total.val) with
  | none => rfl
  | some code => exact (Finite.quoteNN?_denote _ quoted).1

/-- The code reads a closed program's total mass under every interpretation
of the program. -/
@[trust_claim] theorem ExactTable.totalCode_correct {grade : Grade} {source : Code [] grade ty}
    (table : ExactTable source) {environment : FirstOrderContext []}
    (checked : totalChecked table.val = true)
    (interpretation : Interpretation environment result source) :
    ENNReal.finite ((totalCode table.val).eval base (totalCode_pure _) ()) =
      ⟦interpretation⟧ () Set.univ := by
  obtain ⟨code, found⟩ := Option.isSome_iff_exists.mp checked
  have value : (totalCode table.val).eval base (totalCode_pure _) () =
      table.val.total.denote := by
    generalize totalCode_pure table.val = pure
    revert pure
    unfold totalCode
    rw [found]
    exact fun _ => (Finite.quoteNN?_denote _ found).2 ()
  rw [value, table.sound interpretation, Finite.embedTable, Finite.Table.toMeasure_univ,
    Finite.Table.total_map]

end Masses

/-! ### Inner values in a Church program -/

section Elaboration

open RePPL.Ch.Surface

/-- The comparison an inner probability tests its point with. -/
private def pointEquality? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR ty).getAppFnArgs with
  | (``Ch.Ty.bool, _) => return some (Lean.mkConst ``FiniteEquality.bool)
  | (``Ch.Ty.atom, _) => return some (Lean.mkConst ``FiniteEquality.atom)
  | (``Ch.Ty.real, _) => return some (Lean.mkConst ``FiniteEquality.real)
  | _ => return none

/-- The Church literal of each value a law argument ranges over, in the empty
context: two for a Boolean and one for the unit. -/
private def keyValues? (ty : Expr) : MetaM (Option (List Expr)) := do
  match (← whnfR ty).getAppFnArgs with
  | (``Ch.Ty.bool, _) =>
    return some [← mkAppOptM ``Ch.Phrase.bool #[some nilCtx, some (toExpr false)],
      ← mkAppOptM ``Ch.Phrase.bool #[some nilCtx, some (toExpr true)]]
  | (``Ch.Ty.unit, _) => return some [← mkAppOptM ``Ch.Phrase.unit #[some nilCtx]]
  | _ => return none

/-- Whether the kernel evaluates a Boolean check to `true`. -/
private def decided (check : Expr) : MetaM Bool := do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) check (Lean.mkConst ``Bool.true))

/-- The kernel's normal form of a closed term. Proofs and types stay as
written, so the form is the term's data. -/
private partial def kernelNormal (term : Expr) : MetaM Expr := do
  let term ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) term)
  let function := term.getAppFn
  unless function.isConst do return term
  let arguments ← term.getAppArgs.mapM fun argument => do
    if (← isProof argument) || (← isType argument) then return argument
    kernelNormal argument
  return mkAppN function arguments

/-- A registered program applied to its law arguments: its name, its
parameters head first, its grade and result type, and the written arguments. -/
private def innerLaw (law : Syntax) :
    TermElabM (Name × List Expr × Expr × Expr × Array Syntax) := do
  let law := if law.isOfKind ``Parser.Term.paren then law[1] else law
  let (head, arguments) :=
    if law.isOfKind ``Parser.Term.app then (law[0], law[1].getArgs) else (law, #[])
  unless head.isIdent do
    throwErrorAt law "inner value: name a registered program here"
  let name ← realizeGlobalConstNoOverloadWithInfo head
  let some (context, .code grade ty) ← viewType (← inferType (Lean.mkConst name))
    | throwErrorAt head "inner value: no exact answer for {MessageData.ofConstName name}"
  let some parameters ← ctxEntries? context
    | throwErrorAt head "inner value: no exact answer for {MessageData.ofConstName name}"
  unless arguments.size == parameters.length do
    throwErrorAt head "inner value: {MessageData.ofConstName name} takes \
      {parameters.length} law arguments, and {arguments.size} are written here"
  return (name, parameters, grade, ty, arguments)

/-- Elaborate each written law argument against its parameter, with the values
it ranges over. -/
private def lawArguments (elabs : Elaborators) (scope : Scope) (name : Name)
    (parameters : List Expr) (arguments : Array Syntax) : TermElabM (List (Expr × List Expr)) := do
  let mut keyed : Array (Expr × List Expr) := #[]
  let mut count := 1
  for index in [0:arguments.size] do
    let written := arguments[index]!
    let parameter := parameters[parameters.length - 1 - index]!
    let some keys ← keyValues? parameter
      | throwErrorAt written "inner value: a law argument of {MessageData.ofConstName name} has \
          type `{← ppTy parameter}`, and only Boolean and unit arguments are enumerated"
    count := count * keys.length
    unless count ≤ depthLimit do
      throwErrorAt written "inner value: the law arguments of {MessageData.ofConstName name} \
        take more than {depthLimit} values"
    let (argument, argumentTy) ← elabs.val scope written (some parameter)
    expectTy written m!"this law argument" argumentTy parameter
    keyed := keyed.push (argument, keys)
  return keyed.toList

/-- Branch on each law argument in written order over the values it ranges
over, and read the law those values name at each leaf. -/
private def dispatch (leaf : Array Expr → TermElabM Expr) :
    List (Expr × List Expr) → (keys : Array Expr := #[]) → TermElabM Expr
  | [], keys => leaf keys
  | (_, [key]) :: rest, keys => dispatch leaf rest (keys.push key)
  | (argument, [onFalse, onTrue]) :: rest, keys => do
    let whenTrue ← dispatch leaf rest (keys.push onTrue)
    let whenFalse ← dispatch leaf rest (keys.push onFalse)
    mkAppM ``Ch.Phrase.ite #[argument, whenTrue, whenFalse]
  | _ :: _, _ => throwError "inner value: a law argument has no branch for its values"

/-- The certified table of a registered program at closed law arguments. -/
private def lawTable (name : Name) (parameters : List Expr) (keys : Array Expr) :
    TermElabM Expr := do
  let substitution ← callSubstitution nilCtx parameters keys
  cachedInnerTable name (← mkAppM ``Ch.Phrase.subst #[Lean.mkConst name, substitution])

/-- `prob (f args) point`: at each law argument, the mass its table places at
the point (`ExactTable.massCode_correct`). -/
private def innerProbability (elabs : Elaborators) (scope : Scope) (law point : Syntax) :
    TermElabM Expr := do
  let (name, parameters, grade, ty, arguments) ← innerLaw law
  unless (← whnfR grade).isConstOf ``Ch.Grade.prob do
    throwErrorAt law "inner value: `prob` reads a `Prob` program, and \
      {MessageData.ofConstName name} is a `Measure` program"
  let some equality ← pointEquality? ty
    | throwErrorAt point "inner value: no exact equality compares points of type `{← ppTy ty}`"
  let keyed ← lawArguments elabs scope name parameters arguments
  let (pointValue, pointTy) ← elabs.val scope point (some ty)
  expectTy point m!"this point" pointTy ty
  let substitution ← callSubstitution scope.ctx [ty] #[pointValue]
  dispatch (fun keys => do
    let table ← lawTable name parameters keys
    let rows ← mkAppM ``Ch.Finite.Table.weights #[← mkAppM ``Subtype.val #[table]]
    unless ← decided (← mkAppM ``massChecked #[equality, rows]) do
      throwErrorAt law "inner value: a weight of {MessageData.ofConstName name} has no exact \
        Church quotation"
    let code ← kernelNormal (← mkAppM ``massCode #[equality, rows])
    mkAppM ``Ch.Phrase.subst #[code, substitution]) keyed

/-- `total (f args)`: at each law argument, its table's total mass
(`ExactTable.totalCode_correct`). -/
private def innerTotal (elabs : Elaborators) (scope : Scope) (law : Syntax) : TermElabM Expr := do
  let (name, parameters, _, _, arguments) ← innerLaw law
  let keyed ← lawArguments elabs scope name parameters arguments
  let substitution ← callSubstitution scope.ctx [] #[]
  dispatch (fun keys => do
    let table ← mkAppM ``Subtype.val #[← lawTable name parameters keys]
    unless ← decided (← mkAppM ``totalChecked #[table]) do
      throwErrorAt law "inner value: the total of {MessageData.ofConstName name} has no exact \
        Church quotation"
    let code ← kernelNormal (← mkAppM ``totalCode #[table])
    mkAppM ``Ch.Phrase.subst #[code, substitution]) keyed

/-- `densityAt answer point`: the selected version of a named exact density
answer about a closed program, at the point (`densityAt_correct`). The
answer's ledger is recorded at the declaration being elaborated. -/
private def innerDensity (elabs : Elaborators) (scope : Scope) (answer point : Syntax) :
    TermElabM Expr := do
  let value ← instantiateMVars (← elabTerm (← `(($(⟨answer⟩)).exhibit.value)) none)
  let ledger ← instantiateMVars (← elabTerm (← `(($(⟨answer⟩)).ledger)) none)
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let ledger ← instantiateMVars ledger
  if value.hasFVar || value.hasMVar || ledger.hasFVar || ledger.hasMVar then
    throwErrorAt answer "inner value: `densityAt` reads a declared density answer"
  let some (context, .val _) ← viewType (← inferType value)
    | throwErrorAt answer "inner value: `densityAt` reads a declared density answer"
  let some [ty] ← ctxEntries? context
    | throwErrorAt answer "inner value: `densityAt` reads a density answer about a closed program"
  unless ← decided (← mkDecide (← mkEq ledger (Lean.mkConst ``Ledger.nil))) do
    let some declaration ← getDeclName?
      | throwErrorAt answer "inner value: an answer resting on premises is read inside a named \
          declaration"
    Continuous.recordInnerLedger declaration ledger
  let (pointValue, pointTy) ← elabs.val scope point (some ty)
  expectTy point m!"this point" pointTy ty
  let code ← kernelNormal value
  mkAppM ``Ch.Phrase.subst #[code, ← callSubstitution scope.ctx [ty] #[pointValue]]

/-- The inner value a value form writes, or `none` for every other form. A
λCh variable of the same name keeps its own reading. The forms are λCh syntax,
so a Lean constant of the same name does not. -/
private def innerValue? (elabs : Elaborators) (scope : Scope) (stx : Syntax) :
    TermElabM (Option (Expr × Expr)) := do
  unless stx.isOfKind ``Parser.Term.app && stx[0].isIdent do return none
  let head := stx[0].getId.eraseMacroScopes
  unless head == `prob || head == `total || head == `densityAt do return none
  if scope.binders.any (·.name == head) then return none
  let nnreal := Lean.mkConst ``Ch.Ty.nnreal
  match head, stx[1].getArgs with
  | `prob, #[law, point] => return some (← innerProbability elabs scope law point, nnreal)
  | `total, #[law] => return some (← innerTotal elabs scope law, nnreal)
  | `densityAt, #[answer, point] => return some (← innerDensity elabs scope answer point, nnreal)
  | _, _ => throwErrorAt stx "inner value: write `prob (f args) point`, `total (f args)` or \
      `densityAt answer point`"

mutual

private partial def innerVal (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  let elabs : Elaborators :=
    ⟨innerVal, fun s x e => innerCode s x e, fun s x e => innerSeq s x e⟩
  if let some value ← innerValue? elabs scope stx then return value
  elabValWith elabs scope stx expected?

private partial def innerCode (scope : Scope) (stx : Syntax) (expected? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) :=
  elabCodeWith ⟨innerVal, fun s x e => innerCode s x e, fun s x e => innerSeq s x e⟩
    scope stx expected?

private partial def innerSeq (scope : Scope) (statements : List Syntax)
    (expected? : Option Expr := none) : TermElabM (Expr × Expr × Expr) :=
  elabSeqWith ⟨innerVal, fun s x e => innerCode s x e, fun s x e => innerSeq s x e⟩
    scope statements expected?

end

/-- `ch%` with the inner value forms. Every other form elaborates as
`elabChTerm` reads it. -/
@[term_elab RePPL.Ch.Surface.chTerm] def elabInnerChTerm : TermElab :=
  elabChTermWith ⟨innerVal, fun s x e => innerCode s x e, fun s x e => innerSeq s x e⟩

end Elaboration

end RePPL.Ag
