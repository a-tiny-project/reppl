module

public import RePPL.Ch.Syntax.Walk
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Surface.Strengthen
public meta import RePPL.Ch.Surface.Strengthen
public import RePPL.Inference.Density.Admission
public meta import RePPL.Inference.Density.Admission

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo

open Ch.Syntax.Core Ch.Syntax.Type

def allocates {Γ : Ctx} {j : Judgment} (p : Phrase Γ j) : Bool :=
  Phrase.walk (motive := fun _ _ _ => Bool) algebra p
where
  algebra : Phrase.Algebra (fun _ _ _ => Bool) := {
    var _ := false
    unit := false
    atomEq _ _ a b := a || b
    indexEq _ _ a b := a || b
    indexArith _ _ _ a b := a || b
    literal _ _ := false
    pair _ _ a b := a || b
    projectFirst _ a := a
    projectSecond _ a := a
    inl _ a := a
    inr _ a := a
    valueSumCases _ _ _ a b c := a || b || c
    lam _ a := a
    app _ _ a b := a || b
    ite _ _ _ a b c := a || b || c
    nullary _ := false
    unary _ _ a := a
    binary _ _ _ a b := a || b
    reduce _ _ _ a := a
    tabulate _ a := a
    tensorIndex _ _ a b := a || b
    dotGeneral _ _ _ _ _ a b := a || b
    scatterAdd _ _ _ _ a b c := a || b || c
    roll _ a := a
    unroll _ _ a := a
    fold _ _ _ a b := a || b
    argsNil := false
    argsCons _ _ a b := a || b
    ret _ a := a
    prim _ _ a := a
    lift _ a := a
    bind _ _ a b := a || b
    score _ a := a
    sumCases _ _ _ a b c := a || b || c
    superpose _ _ a := a
    mem _ _ _ := true
    memRec _ _ _ _ _ _ := true
    vmap _ _ a b := a || b
    thunk _ a := a
    force _ a := a
    promote _ a := a
    fail := false
    fix _ _ a b := a || b
    rankFix _ _ _ _ a b c := a || b || c
    foldM _ _ _ a b c := a || b || c
    normalizeTotal _ a := a }

theorem allocates_of_pure {Γ : Ctx} {j : Judgment} {p : Phrase Γ j} (pure : Ch.Syntax.Core.Pure p) :
    allocates p = false := by
  induction p <;> simp_all only [Ch.Syntax.Core.Pure, Phrase.admitted, allocates, phrase_walk,
    allocates.algebra, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, and_self]

open Ch.Syntax.Binding

theorem allocates_rename {Γ Δ : Ctx} {j : Judgment} (p : Phrase Γ j) (ρ : Renaming Γ Δ) :
    allocates (p.rename ρ) = allocates p := by
  induction p generalizing Δ <;> simp_all only [phrase_walk, allocates, allocates.algebra]

def allocatesSubst {Δ : Ctx} : {Γ : Ctx} → Substitution Γ Δ → Bool
  | [], _ => false
  | _ :: _, σ => allocates (σ .head) || allocatesSubst (fun i => σ (.tail i))

private theorem allocatesSubst_false {Γ Δ : Ctx} (σ : Substitution Γ Δ) :
    allocatesSubst σ = false ↔ ∀ {A} (i : Var Γ A), allocates (σ i) = false := by
  induction Γ with
  | nil => exact ⟨fun _ _ i => (nomatch i), fun _ => rfl⟩
  | cons A Γ ih =>
    rw [allocatesSubst, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨head, tail⟩ _ i
      cases i with
      | head => exact head
      | tail j => exact tail j
    · exact fun h => ⟨h .head, fun i => h (.tail i)⟩

private theorem allocatesSubst_lift {Γ Δ : Ctx} {A : Ty} {σ : Substitution Γ Δ} :
    allocatesSubst (σ.lift (bound := A)) = false ↔ allocatesSubst σ = false := by
  rw [allocatesSubst_false, allocatesSubst_false]
  constructor
  · intro ok _ i
    exact (allocates_rename _ _).symm.trans (ok (.tail i))
  · intro ok _ i
    cases i with
    | head => rfl
    | tail i => exact (allocates_rename _ _).trans (ok i)

theorem allocates_subst {Γ : Ctx} {j : Judgment} (p : Phrase Γ j) :
    ∀ {Δ : Ctx} (σ : Substitution Γ Δ), allocatesSubst σ = false → allocates (p.subst σ) = allocates p := by
  induction p with
  | var i =>
    intro _ σ h
    exact (allocatesSubst_false σ).mp h i
  | _ =>
    intro _ σ ok
    simp_all only [phrase_walk, allocates, allocates.algebra, allocatesSubst_lift]

section
open Lean Meta Elab Tactic Ch.Surface.Program.Layer

private meta def allocationLayer? (leaf : Expr) : MetaM (Option (PhraseLayer × Expr)) := do
  if let some step ← PhraseLayer.peel? leaf then return some step
  let some unfolded ← unfoldDefinition? leaf | return none
  PhraseLayer.peel? unfolded

private meta partial def allocationProof (test expected : Expr) : MetaM Expr := do
  let some reduced ← RePPL.Meta.Kernel.kernelWhnf? test | failure
  if reduced == expected then return ← mkEqRefl expected
  if reduced.isAppOfArity ``Bool.rec 4 && (reduced.getArg! 2).isConstOf ``Bool.true then
    let (x, y) := (reduced.getArg! 3, reduced.getArg! 1)
    let or := mkConst ``Bool.or
    if expected.isConstOf ``Bool.true then
      if let some right ← observing? (allocationProof y expected) then
        return ← mkEqTrans (← mkCongrArg (mkApp or x) right) (mkApp (mkConst ``Bool.or_true) x)
      let left ← mkCongrArg or (← allocationProof x expected)
      return ← mkEqTrans (← mkCongrFun left y) (mkApp (mkConst ``Bool.true_or) y)
    let left ← mkCongrArg or (← allocationProof x expected)
    return ← mkCongr left (← allocationProof y expected)
  unless reduced.isAppOf ``Phrase.rec do failure
  let leaf := (← Ch.Surface.Strengthen.walkRead? reduced.appArg!).getD reduced.appArg!
  let check ← mkEq (← mkAppM ``allocates #[leaf]) expected
  if let some proof ← findLocalDeclWithType? check then return .fvar proof
  if let some (layer, inner) ← allocationLayer? leaf then
    if let some proof ← observing? (do
        let moved ← match layer with
          | .subst σ => do
            let ok ← allocationProof (← mkAppM ``allocatesSubst #[σ]) (mkConst ``Bool.false)
            mkAppM ``allocates_subst #[inner, σ, ok]
          | _ => do
            let some ρ := layer.renaming? | failure
            mkAppM ``allocates_rename #[inner, ρ]
        mkEqTrans moved (← allocationProof (← mkAppM ``allocates #[inner]) expected)) then
      return proof
  unless expected.isConstOf ``Bool.false do failure
  if let some proof ← findLocalDeclWithType? (← mkAppM ``Ch.Syntax.Core.Pure #[leaf]) then
    return ← mkAppM ``allocates_of_pure #[.fvar proof]
  let some pure ← Density.Admission.proveAdmitted? Density.Admission.admitsDepth leaf | failure
  mkAppM ``allocates_of_pure #[pure]

elab "memo_check" : tactic => liftMetaTactic fun goal => goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let some (_, test, expected) := type.eq? | failure
  unless test.isAppOf ``allocates do failure
  unless expected.isConstOf ``Bool.true || expected.isConstOf ``Bool.false do failure
  if ← RePPL.Meta.Kernel.reflByKernel? goal then return []
  let proof ← allocationProof test expected
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType proof) type) do
    failure
  goal.assign proof
  return []

end

end RePPL.Inference.Memo
