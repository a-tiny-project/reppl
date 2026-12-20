module

public import RePPL.Choir.Semantics.Symbolic.Run
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Execution

open RePPL.Ch RePPL.Ch.Syntax.Type

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.read_present {store : Value.Store}
    {level : Nat} {ty : Ty} {value : Value ty} (read : store.read level ty = some value) :
    store level = some ⟨ty, value⟩ := by
  unfold Value.Store.read at read
  split at read
  · cases read
  · rename_i entry present
    obtain ⟨entryTy, entryValue⟩ := entry
    split at read
    · rename_i same
      dsimp only at same
      subst same
      cases read
      exact present
    · cases read

@[trust_claim] theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.freeze_read
    {prior current : Value.Store} {next level : Nat} {ty : Ty} {value converted : Value ty}
    {concrete : Dialect.Value ty} (high : next ≤ level) (read : current.read level ty = some value)
    (reified : Convert.reify ty value = some concrete)
    (embedded : Convert.embed ty concrete = some converted) :
    (prior.freeze current next).read level ty = some converted := by
  have present := Value.Store.read_present read
  simp only [Value.Store.read, Value.Store.freeze, ite_eq_right (Nat.not_lt.mpr high), present,
    Option.bind_some, Value.Entry.reify, reified, Option.map_some, Value.Entry.embed, embedded,
    dite_eq_left trivial]

@[trust_claim] theorem runRegion_of_rows {store : Value.Store} {next : Nat}
    {region : Dialect.Region} {argument : Value.Entry} {result : Ty}
    {states : Exact.Table Value.Store} (values : Value.Store → Value result)
    (ran : Run.runOps (store.set next argument) (next + 1) region.body = some states)
    (read : ∀ row ∈ states.prune.weights, row.1.read region.result result = some (values row.1)) :
    Run.runRegion store next region argument result =
      some (states.prune.bind fun final => Exact.Table.dirac (values final)) := by
  rw [Run.runRegion, ran, Option.bind_some]
  exact Exact.Table.Bind.bindTable?_of_prune_rows states _ _
    fun row member => by rw [read row member, Option.map_some]

@[trust_claim] theorem runOps_codeCase_left_of_rows {store : Value.Store} {next scrutinee : Nat}
    {left right result : Ty} {attributes : List (String × Dialect.Attr)}
    {onLeft onRight : Dialect.Region} {rest : List Dialect.Op} {value : Value left}
    {answers : Exact.Table (Value result)} (suffix : Value result → Exact.Table Value.Store)
    (leftArgument : onLeft.argument = some left) (rightArgument : onRight.argument = some right)
    (read : store.read scrutinee (.sum left right) = some (.inl value))
    (ran : Run.runRegion store (next + 1) onLeft ⟨left, value⟩ result = some answers)
    (continued : ∀ row ∈ answers.prune.weights,
      Run.runOps (store.set next ⟨result, row.1⟩)
        (next + (1 + onLeft.levels + onRight.levels)) rest = some (suffix row.1)) :
    Run.runOps store next (.mk .codeCase [scrutinee] result attributes [onLeft, onRight] :: rest) =
      some (answers.prune.bind suffix) := by
  rw [Run.runOps]
  simp only [leftArgument, rightArgument, read, Option.bind_some, ran]
  exact Exact.Table.Bind.bindTable?_of_prune_rows answers suffix _ continued

@[trust_claim] theorem runOps_codeCase_right_of_rows {store : Value.Store} {next scrutinee : Nat}
    {left right result : Ty} {attributes : List (String × Dialect.Attr)}
    {onLeft onRight : Dialect.Region} {rest : List Dialect.Op} {value : Value right}
    {answers : Exact.Table (Value result)} (suffix : Value result → Exact.Table Value.Store)
    (leftArgument : onLeft.argument = some left) (rightArgument : onRight.argument = some right)
    (read : store.read scrutinee (.sum left right) = some (.inr value))
    (ran : Run.runRegion store (next + 1 + onLeft.levels) onRight ⟨right, value⟩ result =
      some answers)
    (continued : ∀ row ∈ answers.prune.weights,
      Run.runOps (store.set next ⟨result, row.1⟩)
        (next + (1 + onLeft.levels + onRight.levels)) rest = some (suffix row.1)) :
    Run.runOps store next (.mk .codeCase [scrutinee] result attributes [onLeft, onRight] :: rest) =
      some (answers.prune.bind suffix) := by
  rw [Run.runOps]
  simp only [leftArgument, rightArgument, read, Option.bind_some, ran]
  exact Exact.Table.Bind.bindTable?_of_prune_rows answers suffix _ continued

end RePPL.Choir.Semantics.Symbolic.Execution
