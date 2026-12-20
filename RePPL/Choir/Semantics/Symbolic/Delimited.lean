module

public import RePPL.Choir.Semantics.Symbolic.Execution
public import RePPL.Ch.Exact.Table.Success
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Delimited

open RePPL.Ch RePPL.Ch.Syntax.Type

def UniformHead : Dialect.Op → Prop
  | .mk .uniform [] result _ [] => Control.runResult result = .uniform
  | _ => False

inductive _root_.RePPL.Choir.Semantics.Symbolic.Delimited : List Dialect.Op → Prop
  | nil : Delimited []
  | cons {operation : Dialect.Op} {rest : List Dialect.Op} :
      ¬ UniformHead operation → Delimited rest → Delimited (operation :: rest)
  | uniform {result : Ty} {attributes : List (String × Dialect.Attr)}
      {rest before after : List Dialect.Op} {terminator : Dialect.Op} :
      Control.runResult result = .uniform → Control.splitRet rest = some (before, terminator, after) →
      terminator.levels = 1 → Delimited after →
      Delimited (.mk .uniform [] result attributes [] :: rest)

@[trust_claim] theorem splitRet_append {operations before : List Dialect.Op}
    {terminator : Dialect.Op} {after : List Dialect.Op}
    (found : Control.splitRet operations = some (before, terminator, after))
    (suffix : List Dialect.Op) :
    Control.splitRet (operations ++ suffix) = some (before, terminator, after ++ suffix) := by
  induction operations generalizing before with
  | nil => cases found
  | cons operation rest induction =>
      simp only [List.cons_append]
      unfold Control.splitRet at found ⊢
      split at found
      · rename_i returned
        cases found
        rfl
      · rename_i notRet
        cases separated : Control.splitRet rest with
        | none => simp only [separated] at found; cases found
        | some parts =>
            obtain ⟨first, last, tail⟩ := parts
            simp only [separated] at found
            cases found
            rw [induction separated]

@[trust_claim] theorem append {left right : List Dialect.Op} (first : Delimited left)
    (last : Delimited right) : Delimited (left ++ right) := by
  induction first with
  | nil => exact last
  | cons notUniform closed induction => exact .cons notUniform induction
  | uniform typed separated width closed induction =>
      exact .uniform typed (splitRet_append separated right) width induction

@[trust_claim] theorem of_no_uniform {operations : List Dialect.Op}
    (none : ∀ operation ∈ operations, ¬ UniformHead operation) : Delimited operations := by
  induction operations with
  | nil => exact .nil
  | cons operation rest induction =>
      exact .cons (none operation (List.mem_cons_self ..))
        (induction (fun operation member => none operation (List.mem_cons_of_mem _ member)))

private theorem splitRet_levels {operations before : List Dialect.Op} {terminator : Dialect.Op}
    {after : List Dialect.Op}
    (found : Control.splitRet operations = some (before, terminator, after)) :
    Dialect.Op.levelsOf operations =
      Dialect.Op.levelsOf before + terminator.levels + Dialect.Op.levelsOf after := by
  induction operations generalizing before with
  | nil => cases found
  | cons operation rest induction =>
      unfold Control.splitRet at found
      split at found
      · cases found
        simp only [Dialect.Op.levelsOf, Nat.zero_add]
      · cases separated : Control.splitRet rest with
        | none => simp only [separated] at found; cases found
        | some parts =>
            obtain ⟨first, last, tail⟩ := parts
            simp only [separated] at found
            cases found
            simp only [Dialect.Op.levelsOf, induction separated, Nat.add_assoc]

private theorem ordinary_append (post : Value.Store → Prop) {operation : Dialect.Op}
    {rest suffix : List Dialect.Op} {store : Value.Store} {next : Nat}
    {states : Exact.Table Value.Store}
    (ran : (Run.ordinary store next operation).bind
        (fun entry => Run.runOps (store.set next entry) (next + operation.levels) rest) =
      some states)
    (continued : ∀ row ∈ states.prune.weights,
      Exact.Table.Success.Succeeds post (Run.runOps row.1 (next + Dialect.Op.levelsOf (operation :: rest)) suffix))
    (induction : ∀ {store : Value.Store} {next : Nat} {states : Exact.Table Value.Store},
      Run.runOps store next rest = some states →
        (∀ row ∈ states.prune.weights,
          Exact.Table.Success.Succeeds post (Run.runOps row.1 (next + Dialect.Op.levelsOf rest) suffix)) →
        Exact.Table.Success.Succeeds post (Run.runOps store next (rest ++ suffix))) :
    Exact.Table.Success.Succeeds post
      ((Run.ordinary store next operation).bind (fun entry =>
        Run.runOps (store.set next entry) (next + operation.levels) (rest ++ suffix))) := by
  obtain ⟨entry, read, ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [read, Option.bind_some]
  apply induction ran
  simpa only [Dialect.Op.levelsOf, Nat.add_assoc] using continued

@[trust_claim] theorem runOps_append (post : Value.Store → Prop) {operations : List Dialect.Op}
    (delimited : Delimited operations) (suffix : List Dialect.Op) {store : Value.Store} {next : Nat}
    {states : Exact.Table Value.Store} (ran : Run.runOps store next operations = some states)
    (continued : ∀ row ∈ states.prune.weights,
      Exact.Table.Success.Succeeds post (Run.runOps row.1 (next + Dialect.Op.levelsOf operations) suffix)) :
    Exact.Table.Success.Succeeds post (Run.runOps store next (operations ++ suffix)) := by
  induction delimited generalizing store next states with
  | nil =>
      rw [Run.runOps] at ran
      cases ran
      apply continued (store, Exact.Term.NNTerm.one)
      change (store, Exact.Term.NNTerm.one) ∈
        (Exact.Table.mk [(store, Exact.Term.NNTerm.one)]).prune.weights
      rw [Exact.Table.prune_cons_of_kept
          (show Exact.Table.isNull Exact.Term.NNTerm.one = false by decide +kernel)]
      exact List.mem_cons_self ..
  | @cons operation rest notUniform closed induction =>
      rw [Run.runOps.eq_def] at ran
      split at ran
      · rename_i impossible
        cases impossible
      · rename_i result attributes following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        split at ran
        · exact (notUniform ‹Control.runResult result = .uniform›).elim
        all_goals
          exact ordinary_append post ran continued (fun ran continued => induction ran continued)
      · rename_i weights result attributes following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        split at ran
        · rename_i count typed
          obtain ⟨stored, read, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨concrete, converted, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨law, measured, ran⟩ := Option.bind_eq_some_iff.mp ran
          simp only [read, converted, measured, Bind.bind, Option.bind]
          apply Exact.Table.Success.bindTable?_continue law _
            (fun final => Run.runOps final _ suffix) _ post ran continued
          intro value table found each
          apply induction found
          simpa only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf, Nat.add_zero,
            Nat.add_assoc] using each
        all_goals
          exact ordinary_append post ran continued (fun ran continued => induction ran continued)
      · rename_i scrutinee result attributes onLeft onRight following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        split at ran
        · obtain ⟨value, read, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨measure, measured, ran⟩ := Option.bind_eq_some_iff.mp ran
          simp only [read, measured, Option.bind]
          apply Exact.Table.Success.bindTable?_continue measure _
            (fun final => Run.runOps final _ suffix) _ post ran continued
          intro value table found each
          apply induction found
          simpa only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf, Nat.add_zero,
            Nat.add_assoc] using each
        · cases ran
      · rename_i values result attributes region following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        split at ran
        · rename_i shape element typed
          split at ran
          · cases ran
          · obtain ⟨stored, read, ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨measure, measured, ran⟩ := Option.bind_eq_some_iff.mp ran
            simp only [read, measured, Option.bind]
            apply Exact.Table.Success.bindTable?_continue measure _
              (fun final => Run.runOps final _ suffix) _ post ran continued
            intro value table found each
            apply induction found
            simpa only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf,
              Nat.add_zero, Nat.add_assoc] using each
        all_goals
          exact ordinary_append post ran continued (fun ran continued => induction ran continued)
      · rename_i initial result attributes region following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        split at ran
        · obtain ⟨start, read, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨measure, measured, ran⟩ := Option.bind_eq_some_iff.mp ran
          simp only [read, measured, Option.bind]
          apply Exact.Table.Success.bindTable?_continue measure _
            (fun final => Run.runOps final _ suffix) _ post ran continued
          intro value table found each
          apply induction found
          simpa only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf, Nat.add_zero,
            Nat.add_assoc] using each
        · cases ran
      · rename_i operands result attributes regions following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        obtain ⟨decoded, decodedFound, ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨measure, measured, ran⟩ := Option.bind_eq_some_iff.mp ran
        rw [decodedFound, Option.bind_some, measured, Option.bind_some]
        apply Exact.Table.Success.bindTable?_continue measure _
          (fun final => Run.runOps final _ suffix) _ post ran continued
        intro value table found each
        obtain ⟨symbolic, embedded, found⟩ := Option.bind_eq_some_iff.mp found
        simp only [embedded, Bind.bind, Option.bind]
        apply induction found
        simpa only [Dialect.Op.levelsOf, Nat.add_assoc] using each
      · rename_i initial captures state region following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        rw [List.cons_append, Run.runOps]
        obtain ⟨argument, body, level⟩ := region
        split at ran
        · obtain ⟨list, listed, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨decoded, decodedFound, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨measure, measured, ran⟩ := Option.bind_eq_some_iff.mp ran
          rw [listed, Option.bind_some, decodedFound, Option.bind_some, measured, Option.bind_some]
          apply Exact.Table.Success.bindTable?_continue measure _
            (fun final => Run.runOps final _ suffix) _ post ran continued
          intro value table found each
          obtain ⟨symbolic, embedded, found⟩ := Option.bind_eq_some_iff.mp found
          simp only [embedded, Bind.bind, Option.bind]
          apply induction found
          simpa only [Dialect.Op.levelsOf, Nat.add_assoc] using each
        · cases ran
      · rename_i result attributes following same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst following
        exact ⟨0, by rw [List.cons_append, Run.runOps], by intro row member; cases member⟩
      · rename_i noUniform noCategorical noCase noVmap noLoop noChain noShape noFail same
        obtain ⟨head, tail⟩ := List.cons.inj same
        subst operation
        subst rest
        rw [List.cons_append, Run.runOps.eq_def]
        split
        · contradiction
        · rename_i result attributes following equal
          exact (noUniform result attributes (List.cons.inj equal).1).elim
        · rename_i weights result attributes following equal
          exact (noCategorical weights result attributes (List.cons.inj equal).1).elim
        · rename_i scrutinee result attributes onLeft onRight following equal
          exact (noCase scrutinee result attributes onLeft onRight (List.cons.inj equal).1).elim
        · rename_i values result attributes region following equal
          exact (noVmap values result attributes region (List.cons.inj equal).1).elim
        · rename_i initial result attributes region following equal
          exact (noLoop initial result attributes region (List.cons.inj equal).1).elim
        · rename_i operands result attributes regions following equal
          exact (noChain operands result attributes regions (List.cons.inj equal).1).elim
        · rename_i initial captures state region following equal
          exact (noShape initial captures state region (List.cons.inj equal).1).elim
        · rename_i result attributes following equal
          exact (noFail result attributes (List.cons.inj equal).1).elim
        · rename_i equal
          obtain ⟨sameHead, sameTail⟩ := List.cons.inj equal
          simpa only [← sameHead, ← sameTail] using (ordinary_append post ran continued
            (fun ran continued => induction ran continued))
  | @uniform result attributes rest before after terminator typed separated width closed induction =>
      have first : Control.UniformCut.first.split = Control.splitRet := rfl
      rw [Run.runOps, typed, first, separated] at ran
      rw [List.cons_append, Run.runOps, typed, first, splitRet_append separated suffix]
      dsimp only at ran ⊢
      obtain ⟨tree, evaluated, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨ended, terminated, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨measure, integrated, ran⟩ := Option.bind_eq_some_iff.mp ran
      simp only [evaluated, terminated, integrated, Bind.bind, Option.bind]
      apply Exact.Table.Success.bindTable?_continue measure _
        (fun final => Run.runOps final _ suffix) _ post ran continued
      intro value table found each
      apply induction found
      have levels := splitRet_levels separated
      simpa only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf, Nat.add_zero,
        levels, width, Nat.add_assoc] using each

end RePPL.Choir.Semantics.Symbolic.Delimited
