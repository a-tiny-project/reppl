import RePPL.Ag.Continuous.Encoding
import RePPL.Ch.Finite.Sound
import RePPL.Ch.Semantics.Substitution
import RePPL.Ch.Spelling
import Trust.Claim

/-! Exact inner answers deliver ordinary Church values. A mass reads its
existing scalar exhibit; a density applies one explicitly selected version.
The request's encoding determines where either scalar is justified. -/

set_option autoImplicit false

universe u

namespace RePPL.Ag.Continuous

open Ch Ch.Semantics Problib.Measure Problib.Real

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {program : Code context grade ty} {encoding : Encoding source environment}
  {reference : Kernel source result.space}

namespace Encoded.ChurchDensityAnswer

/-- Apply the point to the head variable of a named exact density version. -/
@[trust_claim] def densityAt
    (answer : Encoded.ChurchDensityAnswer source environment result grade program reference encoding)
    (point : Val context ty) : Val context .nnreal :=
  answer.exhibit.value.subst (Substitution.single point)

/-- Substitution of a pure point keeps the density scalar executable. -/
@[trust_claim] theorem densityAt_pure
    (answer : Encoded.ChurchDensityAnswer source environment result grade program reference encoding)
    (point : Val context ty) (pure : Ch.Pure point) : Ch.Pure (densityAt answer point) :=
  Phrase.admitted_subst _ (Substitution.Admits.single fun _ => pure)
    answer.exhibit.evidence.pure

/-- The scalar is the selected density version at the encoded parameter and
the supplied point. No pointwise uniqueness of density versions is assumed. -/
@[trust_claim] theorem densityAt_correct
    (answer : Encoded.ChurchDensityAnswer source environment result grade program reference encoding)
    (point : Val context ty) (pure : Ch.Pure point) (parameter : α) :
    ENNReal.finite ((densityAt answer point).eval Semantics.base
      (densityAt_pure answer point pure) (encoding.encode parameter)) =
    answer.witness parameter (point.eval Semantics.base pure (encoding.encode parameter)) := by
  let images : ∀ {other : Ty} (boundVar : Var (ty :: context) other),
      Ch.Pure (Substitution.single point boundVar) := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact (environment.lookup boundVar).total
  have evaluated := eval_subst_pure answer.exhibit.evidence.pure
    (Substitution.single point) images
    (subst_pure answer.exhibit.evidence.pure (Substitution.single point) images)
    (encoding.encode parameter)
  have input := Substitution.eval_single Semantics.base point pure images (encoding.encode parameter)
  exact (congrArg ENNReal.finite (evaluated.trans
    (congrArg (answer.exhibit.value.eval Semantics.base answer.exhibit.evidence.pure) input))).trans
    (answer.realization parameter _)

end Encoded.ChurchDensityAnswer

/-- The delivered Mass scalar is the source's total measure under every
interpretation, at every parameter the answer encodes. -/
@[trust_claim] theorem Encoded.ChurchMassAnswer.correct
    (answer : Encoded.ChurchMassAnswer source environment result grade program encoding)
    (interpretation : Interpretation environment result program) (parameter : α) :
    ENNReal.finite (answer.exhibit.eval (encoding.encode parameter)) =
      ⟦interpretation⟧ (encoding.encode parameter) Set.univ := by
  rw [answer.realization, ← answer.satisfaction parameter,
    law_target_apply answer interpretation parameter, lintegral_const, ENNReal.one_mul]

/-- Deliver a Mass answer from certified finite tables and a scalar that
quotes their totals. The table certificate, not a second evaluation, proves
the source law. The encoding and scalar evidence stay with the answer. -/
@[macro_inline, trust_claim] def finiteMassAnswer
    (interpretation : Interpretation environment result program)
    (inputs : α → Env Finite.base context)
    (encoded : ∀ parameter, encoding.encode parameter = Finite.embedEnv environment (inputs parameter))
    (tables : α → Finite.Table (ty.denote Finite.base))
    (computed : ∀ parameter, Finite.Out program (inputs parameter) (tables parameter))
    (delivered : ChurchValue environment .nnreal)
    (reads : ∀ parameter, delivered.eval (encoding.encode parameter) = (tables parameter).total.denote)
    (ledger : Ledger := .nil) :
    Encoded.ChurchMassAnswer source environment result grade program encoding :=
  Answer.ofView (familyView source environment result encoding.encode encoding.measurable)
    (lawFamilyDenotation source environment result encoding.encode encoding.measurable
      interpretation)
    (integralAnswer (S := identitySubject _) rfl
      (value := fun parameter => ENNReal.finite ((tables parameter).total.denote))
      (fun parameter => by
        rw [Kernel.precomp_apply, lintegral_const, ENNReal.one_mul, encoded parameter,
          Finite.sound interpretation (computed parameter), Finite.embedTable,
          Finite.Table.toMeasure_univ, Finite.Table.total_map])
      ⟨delivered, fun parameter => congrArg ENNReal.finite (reads parameter)⟩ ledger)

/-- Join premises consumed by inner answers to the outer answer. Source,
exhibit, denotation, satisfaction and realization remain exactly its own. -/
def withInnerLedger {X : Type u} {subject : Subject X} {request : Request X}
    {source : Src subject} (inner : Ledger) (answer : Answer subject request source) :
    Answer subject request source :=
  ⟨answer.exhibit, inner.append answer.ledger, answer.holds⟩

/-! ### Premises consumed while elaborating a source

An inner value read from an answer with premises makes every answer about the
enclosing program rest on them too. Elaboration records the consumed ledger at
the declaration being elaborated, and `derive` joins the ledgers recorded at
every named program its goal reaches. The records live in the environment, so
a declaration that fails to elaborate leaves none. -/

section Ledgers

open Lean Meta

private def addInnerLedgerEntry (recorded : NameMap (Array Expr)) (entry : Name × Expr) :
    NameMap (Array Expr) :=
  recorded.insert entry.1 ((recorded.getD entry.1 #[]).push entry.2)

private initialize innerLedgerExtension :
    SimplePersistentEnvExtension (Name × Expr) (NameMap (Array Expr)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addInnerLedgerEntry
    addImportedFn := fun modules =>
      modules.foldl (fun recorded entries => entries.foldl addInnerLedgerEntry recorded) {}
  }

/-- Record a closed premise ledger consumed while elaborating `declaration`.
A ledger already recorded there is recorded once. -/
def recordInnerLedger (declaration : Name) (ledger : Expr) : CoreM Unit := do
  let recorded := (innerLedgerExtension.getState (← getEnv)).getD declaration #[]
  unless recorded.contains ledger do
    modifyEnv (innerLedgerExtension.addEntry · (declaration, ledger))

/-- The most named programs `innerLedgers` reads through. -/
def innerLedgerReach : Nat := 4096

/-- The ledgers recorded at the constants a term names, and at those named in
the bodies of the registered programs it reaches. -/
def innerLedgers (term : Expr) : MetaM (Array Expr) := do
  let environment ← getEnv
  let recorded := innerLedgerExtension.getState environment
  if recorded.isEmpty then return #[]
  let mut pending := (← instantiateMVars term).getUsedConstants
  let mut seen : NameSet := {}
  let mut ledgers : Array Expr := #[]
  for _ in [0:innerLedgerReach] do
    let some name := pending.back? | return ledgers
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    for ledger in recorded.getD name #[] do
      unless ledgers.contains ledger do ledgers := ledgers.push ledger
    if Ch.registeredProgram environment name then
      if let some body := (environment.find? name).bind (·.value?) then
        pending := pending ++ body.getUsedConstants
  if pending.all seen.contains then return ledgers
  throwError "inner value: the source reaches more than {innerLedgerReach} named programs"

/-- Join the ledgers an answer goal's source consumed: the goal is assigned
`withInnerLedger` of a fresh goal of the same type, which derivation then
closes. Any other goal is returned unchanged. -/
def withInnerLedgerGoal (goal : MVarId) : MetaM MVarId := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  unless (← whnfR type).isAppOf ``Answer do return goal
  let ledgers ← innerLedgers type
  if ledgers.isEmpty then return goal
  let inner ← mkFreshExprSyntheticOpaqueMVar type (← goal.getTag)
  let ledger ← ledgers.foldrM (fun ledger rest => mkAppM ``Ledger.append #[ledger, rest])
    (mkConst ``Ledger.nil)
  goal.assign (← mkAppM ``withInnerLedger #[ledger, inner])
  return inner.mvarId!

end Ledgers

end RePPL.Ag.Continuous
