module

public import RePPL.Choir.Law.Symbolic.Eval.Outcome
public import RePPL.Choir.Lower.Quiet

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Quiet

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

private theorem concreteNumeric_nonquiet (store : Dialect.Value.Store) (operation : Dialect.Op)
    (notQuiet : ¬ Lower.Quiet operation) : Semantics.Value.evalNumeric store operation = none := by
  apply Semantics.Value.evalNumeric_unmatched store operation
  · intro left right attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by decide))
  · intro child attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by decide))
  · intro tensor result attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by decide))
  · intro tensor result attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by decide))
  · intro tensor result attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by decide))
  · intro tensor result attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by decide))
  · intro first second result op left right attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by cases op <;> simp [Dialect.Mnemonic.binary]))
  · intro operand result op child attributes same
    subst operation
    exact notQuiet (Lower.Quiet.quiet_mk (by cases op <;> simp [Dialect.Mnemonic.unary]))

private theorem ground_quiet {operation : Dialect.Op} {store : Semantics.Symbolic.Value.Store}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.ground store operation = some tree) : Lower.Quiet operation := by
  apply Classical.byContradiction
  intro notQuiet
  have payload : Semantics.Value.evalPayload store.reify operation =
      Semantics.Value.evalNumeric store.reify operation := by
    cases operation with
    | mk mnemonic operands result attributes regions =>
        cases mnemonic <;>
          first
            | rfl
            | exact False.elim (notQuiet (Lower.Quiet.quiet_mk (by decide)))
  simp only [Semantics.Symbolic.Eval.ground, payload,
    concreteNumeric_nonquiet store.reify operation notQuiet, Option.bind_none,
    Option.map_none] at ran
  cases ran

private theorem unary_quiet {operand result : Ty} (op : UnaryOp operand result) :
    (Dialect.Mnemonic.unary op).effect.quiet = true := by
  cases op <;> rfl

private theorem binary_quiet {left right result : Ty} (op : BinaryOp left right result) :
    (Dialect.Mnemonic.binary op).effect.quiet = true := by
  cases op <;> rfl

private theorem unaryEntry_quiet {store : Semantics.Symbolic.Value.Store}
    {mnemonic : Dialect.Mnemonic} {child : Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.unaryEntry store mnemonic child result = some tree) :
    Lower.Quiet (.mk mnemonic [child] result attributes []) := by
  unfold Semantics.Symbolic.Eval.unaryEntry at ran
  obtain ⟨first, _, evaluated⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨op, decoded, _⟩ := Option.bind_eq_some_iff.mp evaluated
  have named := Dialect.Law.unaryOf_mnemonic decoded
  exact Lower.Quiet.quiet_mk (named ▸ unary_quiet op)

private theorem binaryEntry_quiet {store : Semantics.Symbolic.Value.Store}
    {mnemonic : Dialect.Mnemonic} {left right : Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.binaryEntry store mnemonic left right result = some tree) :
    Lower.Quiet (.mk mnemonic [left, right] result attributes []) := by
  unfold Semantics.Symbolic.Eval.binaryEntry at ran
  obtain ⟨first, _, evaluated⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨second, _, evaluated⟩ := Option.bind_eq_some_iff.mp evaluated
  obtain ⟨op, decoded, _⟩ := Option.bind_eq_some_iff.mp evaluated
  have named := Dialect.Law.binaryOf_mnemonic decoded
  exact Lower.Quiet.quiet_mk (named ▸ binary_quiet op)

theorem evalPayload_quiet {operation : Dialect.Op} {store : Semantics.Symbolic.Value.Store}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalPayload store operation = some tree) :
    Lower.Quiet operation := by
  unfold Semantics.Symbolic.Eval.evalPayload at ran
  all_goals repeat' first
    | (exact ground_quiet ran)
    | (exact binaryEntry_quiet (by assumption))
    | (exact unaryEntry_quiet (by assumption))
    | (solve | simp_all only [Lower.Quiet, Dialect.Op.mnemonic, Dialect.Mnemonic.effect, Dialect.Mnemonic.Effect.quiet])
    | split at ran

theorem evalOp_quiet {operation : Dialect.Op} {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalOp store next operation = some tree) :
    Lower.Quiet operation := by
  unfold Semantics.Symbolic.Eval.evalOp at ran
  split at ran
  · exact Lower.Quiet.quiet_mk (by decide)
  · exact Lower.Quiet.quiet_mk (by decide)
  · exact Lower.Quiet.quiet_mk (by decide)
  · exact evalPayload_quiet ran

theorem evalOps_quiet (operations : List Dialect.Op) {store : Semantics.Symbolic.Value.Store}
    {next : Nat} {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Store}
    (ran : Semantics.Symbolic.Eval.evalOps store next operations = some tree) :
    ∀ operation ∈ operations, Lower.Quiet operation := by
  induction operations generalizing store next tree with
  | nil => intro operation member; cases member
  | cons operation rest induction =>
      rw [Semantics.Symbolic.Eval.evalOps.eq_def] at ran
      obtain ⟨entry, _selected, stepped, restRan, _⟩ := Eval.Outcome.bindOutcome_at ran Probability.Real.Construction.Dedekind.zero
      intro selected member
      rcases List.mem_cons.mp member with rfl | contained
      · exact evalOp_quiet stepped
      · exact induction restRan selected contained

end RePPL.Choir.Law.Symbolic.Quiet
