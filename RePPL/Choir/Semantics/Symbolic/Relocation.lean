module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Semantics.Symbolic.Placement
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch RePPL.Ch.Syntax.Type

def Dialect.Op.reindexInputs (levels : Nat → Nat) : Op → Op
  | .mk mnemonic operands result attributes regions =>
      .mk mnemonic (operands.map levels) result attributes regions

namespace Semantics.Symbolic.Relocation

inductive Structural : Dialect.Op → Prop where
  | ret (level : Nat) (ty : Ty) (attributes : List (String × Dialect.Attr)) :
      Structural (.mk .ret [level] ty attributes [])
  | pair (first second : Nat) (left right : Ty) (attributes : List (String × Dialect.Attr)) :
      Structural (.mk .pair [first, second] (.product left right) attributes [])
  | inl (level : Nat) (left right : Ty) (attributes : List (String × Dialect.Attr)) :
      Structural (.mk .inl [level] (.sum left right) attributes [])
  | inr (level : Nat) (left right : Ty) (attributes : List (String × Dialect.Attr)) :
      Structural (.mk .inr [level] (.sum left right) attributes [])
  | select (condition first second : Nat) (ty : Ty) (attributes : List (String × Dialect.Attr)) :
      Structural (.mk .select [condition, first, second] ty attributes [])

def Direct (operation : Dialect.Op) : Prop :=
  operation.levels = 1 ∧
    ∀ (store : Value.Store) (next : Nat) (rest : List Dialect.Op),
      Run.runOps store next (operation :: rest) =
        (Run.ordinary store next operation).bind fun entry =>
          Run.runOps (store.set next entry) (next + 1) rest

theorem Structural.direct {operation : Dialect.Op} (structural : Structural operation) :
    Direct operation := by
  cases structural <;> refine ⟨rfl, ?_⟩
  all_goals
    intro store next rest
    rw [Run.runOps] <;> first
      | rfl
      | simp only [Dialect.Op.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true]

theorem Structural.reindex {operation : Dialect.Op} (structural : Structural operation)
    (levels : Nat → Nat) : Structural (operation.reindexInputs levels) := by
  cases structural
  · exact .ret ..
  · exact .pair ..
  · exact .inl ..
  · exact .inr ..
  · exact .select ..

@[trust_claim] theorem Structural.ordinary_reindex {operation : Dialect.Op}
    (structural : Structural operation) {levels : Nat → Nat} {source target : Value.Store}
    (related : source.Relocates levels target) (next targetNext : Nat) :
    Run.ordinary target targetNext (operation.reindexInputs levels) =
      Run.ordinary source next operation := by
  cases structural <;>
    simp only [Dialect.Op.reindexInputs, List.map_cons, List.map_nil, Run.ordinary, Eval.evalOp,
      Eval.evalPayload, Dialect.Op.mnemonic, Eval.evalStructure, ty_walk,
      Eval.resultStructureAlgebra, Eval.pureOutcome]
  all_goals first
    | solve | simp only [related.read]
    | skip
  rw [related.read]
  rename_i condition first second ty attributes
  have chosen (flag : Bool) : target.read (if flag = true then levels first else levels second) ty =
      source.read (if flag = true then first else second) ty := by
    cases flag
    · exact related.read second ty
    · exact related.read first ty
  simp only [chosen]

@[trust_claim] theorem runOps_relocate_direct {operations : List Dialect.Op}
    (transform : Dialect.Op → Dialect.Op)
    (direct : ∀ operation ∈ operations, Direct operation ∧ Direct (transform operation))
    {levels : Nat → Nat} (injective : Function.Injective levels)
    (primitive : ∀ operation ∈ operations, ∀ (source target : Value.Store) (next : Nat),
      source.Relocates levels target →
      Run.ordinary target (levels next) (transform operation) = Run.ordinary source next operation)
    {source target : Value.Store} {next : Nat} {table : Exact.Table Value.Store}
    (related : source.Relocates levels target)
    (allocation : ∀ level, next ≤ level → levels (level + 1) = levels level + 1)
    (ran : Run.runOps source next operations = some table) :
    ∃ final relocated,
      table = Exact.Table.dirac final ∧
        Run.runOps target (levels next) (operations.map transform) =
          some (Exact.Table.dirac relocated) ∧
        final.Relocates levels relocated := by
  induction operations generalizing source target next with
  | nil =>
      rw [Run.runOps] at ran
      refine ⟨source, target, (Option.some.inj ran).symm, ?_, related⟩
      rw [List.map_nil, Run.runOps]
  | cons operation rest induction =>
      have head := direct operation (List.mem_cons_self ..)
      rw [head.1.2 source next rest] at ran
      cases found : Run.ordinary source next operation with
      | none => rw [found] at ran; cases ran
      | some entry =>
          rw [found, Option.bind_some] at ran
          obtain ⟨final, relocated, same, continued, finalRelated⟩ := induction
            (fun op member => direct op (List.mem_cons_of_mem _ member))
            (fun op member => primitive op (List.mem_cons_of_mem _ member))
            (related.set injective next entry) (fun level above => allocation level (by omega)) ran
          refine ⟨final, relocated, same, ?_, finalRelated⟩
          rw [List.map_cons, head.2.2,
            primitive operation (List.mem_cons_self ..) source target next related, found,
            Option.bind_some, ← allocation next (Nat.le_refl next)]
          exact continued

@[trust_claim] theorem runOps_relocate_structural {operations : List Dialect.Op}
    (structural : ∀ operation ∈ operations, Structural operation) {levels : Nat → Nat}
    (injective : Function.Injective levels) {source target : Value.Store} {next : Nat}
    {table : Exact.Table Value.Store} (related : source.Relocates levels target)
    (allocation : ∀ level, next ≤ level → levels (level + 1) = levels level + 1)
    (ran : Run.runOps source next operations = some table) :
    ∃ final relocated,
      table = Exact.Table.dirac final ∧
        Run.runOps target (levels next) (operations.map (Dialect.Op.reindexInputs levels)) =
          some (Exact.Table.dirac relocated) ∧
        final.Relocates levels relocated :=
  runOps_relocate_direct (Dialect.Op.reindexInputs levels)
    (fun operation member =>
      ⟨(structural operation member).direct, ((structural operation member).reindex levels).direct⟩)
    injective
    (fun operation member _source _target next related =>
      (structural operation member).ordinary_reindex related next (levels next))
    related allocation ran

@[trust_claim] theorem runOps_relocate_structural_succeeds {operations : List Dialect.Op}
    (structural : ∀ operation ∈ operations, Structural operation) {levels : Nat → Nat}
    (injective : Function.Injective levels) {source target : Value.Store} {next : Nat}
    {post relocatedPost : Value.Store → Prop} (related : source.Relocates levels target)
    (allocation : ∀ level, next ≤ level → levels (level + 1) = levels level + 1)
    (transport : ∀ (first second : Value.Store),
      first.Relocates levels second → post first → relocatedPost second)
    (ran : Exact.Table.Success.Succeeds post (Run.runOps source next operations)) :
    Exact.Table.Success.Succeeds relocatedPost
      (Run.runOps target (levels next) (operations.map (Dialect.Op.reindexInputs levels))) := by
  obtain ⟨table, ran, kept⟩ := ran
  obtain ⟨final, relocated, same, continued, finalRelated⟩ :=
    runOps_relocate_structural structural injective related allocation ran
  subst table
  have held : post final := kept (final, Exact.Term.NNTerm.one) (by
    change (final, Exact.Term.NNTerm.one) ∈ [(final, Exact.Term.NNTerm.one)]
    exact List.mem_cons_self ..)
  refine ⟨Exact.Table.dirac relocated, continued, ?_⟩
  intro row member
  change row ∈ [(relocated, Exact.Term.NNTerm.one)] at member
  cases List.mem_singleton.mp member
  exact transport final relocated finalRelated held

@[trust_claim] theorem runOps_inr_ret {store : Value.Store} {input next : Nat} {left right : Ty}
    {value : Value right} (read : store.read input right = some value) :
    Run.runOps store next
        [.mk .inr [input] (.sum left right) [] [], .mk .ret [next] (.sum left right) [] []] =
      some (Exact.Table.dirac ((store.set next ⟨.sum left right, .inr value⟩).set (next + 1)
        ⟨.sum left right, .inr value⟩)) := by
  rw [(Structural.inr input left right []).direct.2]
  simp only [Run.ordinary, Eval.evalOp, Eval.evalPayload, Dialect.Op.mnemonic, Eval.evalStructure,
    ty_walk, Eval.resultStructureAlgebra, read, Option.map_some, Option.bind_some, Convert.leaf?]
  rw [(Structural.ret next (.sum left right) []).direct.2]
  simp only [Run.ordinary, Eval.evalOp, Eval.evalPayload, Dialect.Op.mnemonic, Eval.evalStructure,
    Value.Store.read, Value.Store.set, ↓reduceIte, dite_eq_left trivial, Option.map_some,
    Option.bind_some, Convert.leaf?]
  rw [Run.runOps]

end Semantics.Symbolic.Relocation

end RePPL.Choir
