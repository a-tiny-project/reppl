module

public import RePPL.Choir.Semantics.Symbolic.Relocation
public import RePPL.Choir.Lower.Weaken
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Lower.Placement

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type Semantics.Symbolic.Relocation Semantics.Symbolic.Run

@[trust_claim] theorem emit_under_two_binders [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) (first second : Ty) (scope : List Nat)
    (firstLevel secondLevel next : Nat) :
    emitUnchecked budget
        (phrase.rename (target := first :: second :: context)
          (fun bound => Var.tail (Var.tail bound)))
        (firstLevel :: secondLevel :: scope) next = emitUnchecked budget phrase scope next := by
  apply Weaken.emit_rename
  intro ty bound
  simp only [Fragment.varIndex, List.getD_cons_succ]

@[trust_claim] theorem runOps_emit_under_two_binders [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) (first second : Ty) (scope : List Nat)
    (firstLevel secondLevel next : Nat) (store : Semantics.Symbolic.Value.Store)
    (post : Semantics.Symbolic.Value.Store → Prop)
    (ran : Exact.Table.Success.Succeeds post
      (runOps store next (emitUnchecked budget phrase scope next).2.1)) :
    Exact.Table.Success.Succeeds post
      (runOps store next
        (emitUnchecked budget
          (phrase.rename (target := first :: second :: context)
            (fun bound => Var.tail (Var.tail bound)))
          (firstLevel :: secondLevel :: scope) next).2.1) := by
  rw [emit_under_two_binders]
  exact ran

@[trust_claim] theorem emit_inr_var [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} (ty : Ty)
    (input : Nat) (scope : List Nat) (next : Nat) :
    emitUnchecked budget (.ret (.inr (.var .head)) : Code (ty :: context) .prob (.sum .unit ty))
        (input :: scope) next =
      (next + 1, [.mk .inr [input] (.sum .unit ty) [] [], .mk .ret [next] (.sum .unit ty) [] []],
        next + 1 + 1) := by
  simp only [choir_emit, Fragment.varIndex, List.getD_cons_zero, List.nil_append, List.cons_append]

@[trust_claim] theorem runOps_emit_inr_var_relocate [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx}
    (ty : Ty) (input : Nat) (scope : List Nat) {next : Nat} {levels : Nat → Nat}
    (injective : Function.Injective levels) {source target : Semantics.Symbolic.Value.Store}
    {table : Exact.Table Semantics.Symbolic.Value.Store} (related : source.Relocates levels target)
    (allocation : ∀ level, next ≤ level → levels (level + 1) = levels level + 1)
    (ran : runOps source next
        (emitUnchecked budget
          (.ret (.inr (.var .head)) : Code (ty :: context) .prob (.sum .unit ty)) (input :: scope)
          next).2.1 = some table) :
    ∃ final relocated,
      table = Exact.Table.dirac final ∧
        runOps target (levels next)
            (emitUnchecked budget
              (.ret (.inr (.var .head)) : Code (ty :: context) .prob (.sum .unit ty))
              (levels input :: scope.map levels) (levels next)).2.1 =
          some (Exact.Table.dirac relocated) ∧
        final.Relocates levels relocated := by
  rw [emit_inr_var] at ran
  have structural : ∀ operation ∈
      [.mk .inr [input] (.sum .unit ty) [] [], .mk .ret [next] (.sum .unit ty) [] []],
      Structural operation := by
    intro operation member
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact .inr ..
    · rcases List.mem_cons.mp member with same | member
      · cases same
        exact .ret ..
      · cases member
  obtain ⟨final, relocated, same, continued, finalRelated⟩ :=
    runOps_relocate_structural structural injective related allocation ran
  refine ⟨final, relocated, same, ?_, finalRelated⟩
  rw [emit_inr_var]
  exact continued

end RePPL.Choir.Lower.Placement
