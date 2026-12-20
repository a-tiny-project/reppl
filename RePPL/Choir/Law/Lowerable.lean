module
public import RePPL.Ch.Surface.Derived.RetryWithin
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Loop
meta import Trust.Claim

@[expose] public section

/-! Every lowerable code has a law at its budget.

`WithinLaw budget code law` says that the module of `code` computes the law
`law` when every loop runs at most `budget` times. The law needs every child of
the code, including a bind's body at a value its source never produces and a
case's branch that the scrutinee does not take, so the statement is that every
lowerable code has a law (`withinLaw_of_lowerable`). A state loop is the one
shape for which that takes work. `Lowerable` recognizes it as a promoted fixed
point whose body binds a step read beneath `again`, and its law is the law of
the step before that binder was added. Partial renaming removes the binder
(`stateStep_of_lowerable`), and it can because a lowerable phrase reads a
variable only at a total type. Leaves are lowered phrases, safe everywhere
(`safe_of_lowered`), and their law is their Safe meaning.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Lowerable

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.FirstOrder.MemoCache RePPL.Ch.Meaning.FirstOrder.MemoProduct RePPL.Ch.Meaning.FirstOrder.ProductRead RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Cast RePPL.Ch.Meaning.Safe.Compare RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Laws RePPL.Ch.Meaning.Space.Memo RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Relation RePPL.Ch.Meaning.Space.Renaming RePPL.Ch.Meaning.Space.Support RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Values RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin RePPL.Ch.Meaning.Space.Comparison
open Syntax.Binding (PartialRenaming.lift)

theorem isVarAt_zero_renameOption {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (atZero : Lower.Fragment.IsVarAt 0 phrase = true)
    (reading : PartialRenaming source target) :
    (PartialRenaming.renameOption phrase (PartialRenaming.lift reading)).isSome = true := by
  cases phrase <;> simp only [Lower.Fragment.IsVarAt, Bool.false_eq_true] at atZero
  case var boundVar =>
    cases boundVar with
    | head => rfl
    | tail inner => simp [Lower.Fragment.varIndex] at atZero

theorem isRetAt_zero_renameOption {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (atZero : Lower.Fragment.IsRetAt 0 phrase = true)
    (reading : PartialRenaming source target) :
    (PartialRenaming.renameOption phrase (PartialRenaming.lift reading)).isSome = true := by
  cases phrase <;>
    simp only [phrase_walk, Lower.Fragment.probeAlgebra, Lower.Fragment.IsRetAt,
      Bool.false_eq_true] at atZero
  case ret value =>
    simp only [phrase_walk, Iterate.isSome_map]
    exact isVarAt_zero_renameOption value atZero reading

theorem isUnitAt_zero_renameOption {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (atZero : Lower.Fragment.IsUnitAt 0 phrase = true)
    (reading : PartialRenaming source target) :
    (PartialRenaming.renameOption phrase (PartialRenaming.lift reading)).isSome = true := by
  cases phrase with
  | ret value =>
      simp only [Lower.Fragment.IsUnitAt] at atZero
      simp only [phrase_walk, Iterate.isSome_map]
      exact isVarAt_zero_renameOption value atZero reading
  | lift body =>
      simp only [Lower.Fragment.IsUnitAt] at atZero
      simp only [phrase_walk, Iterate.isSome_map]
      exact isRetAt_zero_renameOption body atZero reading
  | _ => simp [Lower.Fragment.IsUnitAt] at atZero

theorem isVarAt_three_renameOption {source target : Ctx} {first second third fourth : Ty}
    {judgment : Judgment} (phrase : Phrase (first :: second :: third :: fourth :: source) judgment)
    (atThree : Lower.Fragment.IsVarAt 3 phrase = true) (reading : PartialRenaming source target) :
    (PartialRenaming.renameOption phrase
        (PartialRenaming.lift
          (PartialRenaming.lift (PartialRenaming.lift (PartialRenaming.lift reading))))).isSome =
      true := by
  cases phrase <;> simp only [Lower.Fragment.IsVarAt, Bool.false_eq_true] at atThree
  case var boundVar =>
    cases boundVar with
    | head => simp [Lower.Fragment.varIndex] at atThree
    | tail boundVar =>
        cases boundVar with
        | head => simp [Lower.Fragment.varIndex] at atThree
        | tail boundVar =>
            cases boundVar with
            | head => simp [Lower.Fragment.varIndex] at atThree
            | tail boundVar =>
                cases boundVar with
                | head => rfl
                | tail inner => simp [Lower.Fragment.varIndex] at atThree

/-- A state loop's continuation reads only its own binders and `again`, so every
partial renaming beneath them renames it. -/
theorem stateTail_renameOption {source target : Ctx} {first second third : Ty} {judgment : Judgment}
    (phrase : Phrase (first :: second :: third :: source) judgment)
    (tail : Lower.Fragment.StateTail phrase = true) (reading : PartialRenaming source target) :
    (PartialRenaming.renameOption phrase
        (PartialRenaming.lift (PartialRenaming.lift (PartialRenaming.lift reading)))).isSome =
      true := by
  cases phrase <;> simp only [Lower.Fragment.StateTail, Bool.false_eq_true] at tail
  case sumCases scrutinee onLeft onRight =>
    simp only [Bool.and_eq_true] at tail
    obtain ⟨atZero, resumes, returned⟩ := tail
    cases onLeft with
    | force value =>
        cases value with
        | app function argument =>
            simp only [Lower.Fragment.IsResumeAt, Lower.Fragment.IsAppAt, Bool.and_eq_true] at resumes
            simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq, Bool.and_eq_true]
            exact ⟨⟨isVarAt_zero_renameOption scrutinee atZero _,
              isVarAt_three_renameOption function resumes.1 reading,
              isVarAt_zero_renameOption argument resumes.2 _⟩,
              isUnitAt_zero_renameOption onRight returned _⟩
        | _ => simp [Lower.Fragment.IsResumeAt, Lower.Fragment.IsAppAt] at resumes
    | _ => simp [Lower.Fragment.IsResumeAt] at resumes

/-- Every partial renaming defined at every variable of total type renames the
phrase, if it lowers. -/
abbrev RenamesPartially {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    Prop :=
  Lower.Fragment.Lowerable phrase = true →
    ∀ {target : Ctx} (reading : PartialRenaming source target),
      Iterate.TotalDefined reading → (PartialRenaming.renameOption phrase reading).isSome = true

theorem stateBody_renameOption {source target : Ctx} {first second : Ty} {judgment : Judgment}
    (phrase : Phrase (first :: second :: source) judgment)
    (body : Lower.Fragment.StateBody phrase = true)
    (step : Lower.Fragment.WithSource (fun _ _ phrase => RenamesPartially phrase) phrase)
    (reading : PartialRenaming source target) (defined : Iterate.TotalDefined reading) :
    (PartialRenaming.renameOption phrase
        (PartialRenaming.lift (PartialRenaming.lift reading))).isSome = true := by
  cases phrase with
  | bind source continuation =>
      have body : (Lower.Fragment.Lowerable source && Lower.Fragment.StateTail continuation) =
          true := body
      simp only [Bool.and_eq_true] at body
      have step : RenamesPartially source := step
      simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq, Bool.and_eq_true]
      exact ⟨step body.1 _ (Iterate.TotalDefined.lift (Iterate.TotalDefined.lift defined)),
        stateTail_renameOption continuation body.2 reading⟩
  | _ => nomatch Lower.Fragment.stateBody_ctorIdx body

theorem stateLoop_renameOption {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (loop : Lower.Fragment.StateLoop phrase = true)
    (step : Lower.Fragment.WithSource (fun _ _ phrase => RenamesPartially phrase) phrase)
    (reading : PartialRenaming source target) (defined : Iterate.TotalDefined reading) :
    (PartialRenaming.renameOption phrase reading).isSome = true := by
  cases phrase with
  | @fix _ _ result init body =>
      have loop : (Lower.Fragment.StateLayout (result := result) init &&
            Lower.Fragment.StateBody body) = true := loop
      simp only [Lower.Fragment.StateLayout, Lower.Fragment.StateLayoutAt, Bool.and_eq_true,
        and_assoc] at loop
      obtain ⟨initLowered, -, -, -, -, shaped⟩ := loop
      have step : RenamesPartially init ∧ Lower.Fragment.WithSource _ body := step
      simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq, Bool.and_eq_true]
      exact ⟨Iterate.renameOption_lowered init initLowered reading defined,
        stateBody_renameOption body shaped step.2 reading defined⟩
  | _ => nomatch Lower.Fragment.stateLoop_ctorIdx loop

set_option linter.unnecessarySimpa false in
/-- A partial renaming defined at every variable of total type renames every
lowerable phrase: such a phrase reads any other variable only as a loop's own
thunk, which the renaming lifts past. -/
theorem renameOption_lowerable {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    Lower.Fragment.Lowerable phrase = true →
      ∀ {target : Ctx} (reading : PartialRenaming source target),
        Iterate.TotalDefined reading →
          (PartialRenaming.renameOption phrase reading).isSome = true := by
  induction phrase using Lower.Fragment.Phrase.loop_induction with
  | bind _ _ sourceIH bodyIH _ =>
      intro lowerable target reading defined
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq, Bool.and_eq_true]
      exact ⟨sourceIH lowerable.1 reading defined, bodyIH lowerable.2 _ defined.lift⟩
  | sumCases scrutinee _ _ _ leftIH rightIH =>
      intro lowerable target reading defined
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq, Bool.and_eq_true]
      exact ⟨⟨Iterate.renameOption_lowered scrutinee lowerable.1 reading defined,
          leftIH lowerable.2.1 _ defined.lift⟩,
        rightIH lowerable.2.2 _ defined.lift⟩
  | vmap values _ _ bodyIH =>
      intro lowerable target reading defined
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq, Bool.and_eq_true]
      exact ⟨Iterate.renameOption_lowered values lowerable.1 reading defined,
        bodyIH lowerable.2 _ defined.lift⟩
  | foldM _ _ rows initialIH stepIH _ =>
      intro lowerable target reading defined
      obtain ⟨_, _, initialLowerable, stepLowerable, rowsLowered⟩ :=
        Lower.Fragment.lowerable_foldM lowerable
      simp only [phrase_walk, Iterate.isSome_map, Iterate.isSome_seq,
        initialIH initialLowerable reading defined,
        stepIH stepLowerable _ (Iterate.TotalDefined.lift (Iterate.TotalDefined.lift defined)),
        Iterate.renameOption_lowered rows rowsLowered reading defined, Bool.and_self]
  | promote code codeIH step =>
      intro lowerable target reading defined
      simp only [phrase_walk, Iterate.isSome_map]
      rcases Lower.Fragment.lowerable_promote lowerable with ⟨_, loop⟩ | ⟨_, codeLowerable⟩
      · exact stateLoop_renameOption code loop step reading defined
      · exact codeIH codeLowerable reading defined
  | lift code codeIH =>
      intro lowerable target reading defined
      simp only [phrase_walk, Iterate.isSome_map]
      exact codeIH (by simpa only [phrase_walk] using lowerable) reading defined
  | fail => intro _ target reading _; simp [phrase_walk]
  | _ =>
      intro lowerable target reading defined
      exact Iterate.renameOption_lowered _ (by simpa [phrase_walk] using lowerable) reading defined

/-- A lowerable step of a state loop does not read `again`, so it is a step
without that binder, renamed past it. -/
theorem stateStep_of_lowerable {context : Ctx} {state result : Ty} {grade : Grade}
    {step : Code (state :: Code.stateAgain state result :: context) grade (.sum state result)}
    (lowerable : Lower.Fragment.Lowerable step = true) :
    ∃ step0 : Code (state :: context) grade (.sum state result),
      step0.rename (Renaming.lift (Renaming.weaken _)) = step ∧
        Lower.Fragment.Lowerable step0 = true := by
  obtain ⟨step0, dropped⟩ := Option.isSome_iff_exists.mp
    (renameOption_lowerable step lowerable (PartialRenaming.lift PartialRenaming.dropping)
      (Iterate.TotalDefined.lift (Iterate.dropping_defined (by simp [Ty.total]))))
  have renamed : step0.rename (Renaming.lift (Renaming.weaken _)) = step :=
    PartialRenaming.rename_of_renameOption step _ _ (fun boundVar image found => by
        cases boundVar with
        | head => cases found; rfl
        | tail boundVar =>
            cases boundVar with
            | head => cases found
            | tail inner => cases found; rfl) dropped
  refine ⟨step0, renamed, ?_⟩
  rw [← Lower.Fragment.lowerable_rename step0 (Renaming.lift (Renaming.weaken _)), renamed]
  exact lowerable

theorem isVarAt_zero_eq {context : Ctx} {bound ty : Ty}
    (phrase : Phrase (bound :: context) (.val ty))
    (atZero : Lower.Fragment.IsVarAt 0 phrase = true) :
    ty = bound ∧ HEq phrase (Phrase.var (Var.head : Var (bound :: context) bound)) :=
  Lower.Fragment.isVarAt_eq phrase Var.head atZero

/-! ### The shape of a lowerable state loop -/

/-- A state loop's call of `again`, read at its types: the next state is the
state, and the call runs at `sfin` to the loop's result. -/
theorem isResumeAt_three_eq {context : Ctx} {first second third state result : Ty} {grade : Grade}
    {answer : Ty}
    (phrase : Phrase (first :: second :: third :: Code.stateAgain state result :: context)
      (.code grade answer))
    (resumes : Lower.Fragment.IsResumeAt 3 0 phrase = true) :
    first = state ∧
      grade = .sfin ∧
      answer = result ∧
      HEq phrase
        (Phrase.force (Phrase.app (Phrase.var (.tail (.tail (.tail .head)))) (Phrase.var .head)) :
          Phrase (state :: second :: third :: Code.stateAgain state result :: context)
            (.code .sfin result)) := by
  cases phrase with
  | force value =>
      cases value with
      | app function argument =>
          simp only [Lower.Fragment.IsResumeAt, Lower.Fragment.IsAppAt, Bool.and_eq_true] at resumes
          obtain ⟨atThree, atZero⟩ := resumes
          cases argument with
          | var argumentVar =>
              cases function with
              | var functionVar =>
                  cases functionVar with
                  | tail functionVar =>
                      cases functionVar with
                      | tail functionVar =>
                          cases functionVar with
                          | tail functionVar =>
                              cases functionVar with
                              | head =>
                                  cases argumentVar with
                                  | head => exact ⟨rfl, rfl, rfl, HEq.rfl⟩
                                  | tail _ =>
                                      simp [Lower.Fragment.IsVarAt,
                                        Lower.Fragment.varIndex] at atZero
                              | tail _ =>
                                  simp [Lower.Fragment.IsVarAt, Lower.Fragment.varIndex] at atThree
                          | head =>
                              simp [Lower.Fragment.IsVarAt, Lower.Fragment.varIndex] at atThree
                      | head => simp [Lower.Fragment.IsVarAt, Lower.Fragment.varIndex] at atThree
                  | head => simp [Lower.Fragment.IsVarAt, Lower.Fragment.varIndex] at atThree
              | _ => simp [Lower.Fragment.IsVarAt] at atThree
          | _ => simp [Lower.Fragment.IsVarAt] at atZero
      | _ => simp [Lower.Fragment.IsResumeAt, Lower.Fragment.IsAppAt] at resumes
  | _ => simp [Lower.Fragment.IsResumeAt] at resumes

/-- A return of the newest binder is the return of it, at `prob`. The judgment
stays general so that the case split never meets a constant grade. -/
theorem isRetAt_zero_eq {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: context) judgment)
    (atZero : Lower.Fragment.IsRetAt 0 phrase = true) :
    judgment = .code .prob bound ∧
      HEq phrase (Phrase.ret (Phrase.var (Var.head : Var (bound :: context) bound))) := by
  cases phrase with
  | ret value =>
      simp only [phrase_walk, Lower.Fragment.probeAlgebra, Lower.Fragment.IsRetAt] at atZero
      obtain ⟨rfl, same⟩ := isVarAt_zero_eq value atZero
      obtain rfl := eq_of_heq same
      exact ⟨rfl, HEq.rfl⟩
  | _ => simp [phrase_walk, Lower.Fragment.probeAlgebra, Lower.Fragment.IsRetAt] at atZero

/-- A unit at the newest binder, at `sfin`, is the lifted return of it. -/
theorem isUnitAt_zero_eq {context : Ctx} {bound answer : Ty} {grade : Grade}
    (phrase : Phrase (bound :: context) (.code grade answer))
    (atZero : Lower.Fragment.IsUnitAt 0 phrase = true) (sfin : grade = .sfin) :
    answer = bound ∧
      HEq phrase
        (Phrase.lift (Phrase.ret (Phrase.var (Var.head : Var (bound :: context) bound)))) := by
  cases phrase with
  | lift body =>
      simp only [Lower.Fragment.IsUnitAt] at atZero
      obtain ⟨equal, same⟩ := isRetAt_zero_eq body atZero
      cases equal
      obtain rfl := eq_of_heq same
      exact ⟨rfl, HEq.rfl⟩
  | ret value => cases sfin
  | _ => simp [Lower.Fragment.IsUnitAt] at atZero

/-- A state's continuation fixes the intermediate type, grade and result
without asking how the preceding step is checked. -/
theorem stateTail_eq {context : Ctx} {state result first : Ty} {judgment : Judgment}
    (phrase : Phrase (first :: state :: Code.stateAgain state result :: context) judgment)
    (tail : Lower.Fragment.StateTail phrase = true) :
    first = .sum state result ∧
      judgment = .code .sfin result ∧
      HEq phrase (Code.stateTail context state result) := by
  cases phrase <;> simp only [Lower.Fragment.StateTail, Bool.false_eq_true] at tail
  case sumCases scrutinee onLeft onRight =>
    simp only [Bool.and_eq_true] at tail
    obtain ⟨atZero, resumes, returned⟩ := tail
    obtain ⟨rfl, scrutineeSame⟩ := isVarAt_zero_eq scrutinee atZero
    obtain rfl := eq_of_heq scrutineeSame
    obtain ⟨rfl, rfl, rfl, leftSame⟩ := isResumeAt_three_eq onLeft resumes
    obtain rfl := eq_of_heq leftSame
    obtain ⟨rfl, rightSame⟩ := isUnitAt_zero_eq onRight returned rfl
    obtain rfl := eq_of_heq rightSame
    exact ⟨rfl, rfl, HEq.rfl⟩

/-- A body `StateBody` accepts binds a lowerable step into `Code.stateTail`. -/
theorem stateBody_eq {context : Ctx} {state result : Ty} {judgment : Judgment}
    (phrase : Phrase (state :: Code.stateAgain state result :: context) judgment)
    (body : Lower.Fragment.StateBody phrase = true) :
    ∃ (grade : Grade) (step : Code (state :: Code.stateAgain state result :: context) grade
        (.sum state result)),
      Lower.Fragment.Lowerable step = true ∧ HEq phrase (Code.stateBody step) := by
  cases phrase with
  | @bind _ first _ left right step continuation =>
      have body : (Lower.Fragment.Lowerable step && Lower.Fragment.StateTail continuation) = true :=
        body
      simp only [Bool.and_eq_true] at body
      obtain ⟨stepLowerable, tail⟩ := body
      obtain ⟨rfl, sameJudgment, continuationSame⟩ := stateTail_eq continuation tail
      cases sameJudgment
      obtain rfl := eq_of_heq continuationSame
      refine ⟨left, step, stepLowerable, ?_⟩
      cases left <;> exact HEq.rfl
  | _ => nomatch Lower.Fragment.stateBody_ctorIdx body

/-- A `fix` `StateLoop` accepts is a state loop's: a lowered initial state, and
a lowerable step that never reads `again`, bound into `Code.stateTail`. -/
theorem stateLoop_eq {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (loop : Lower.Fragment.StateLoop phrase = true) :
    ∃ (state result : Ty) (grade : Grade) (init : Val context state)
      (step : Code (state :: context) grade (.sum state result)),
      judgment = .code .sfin result ∧
        init.lowered = true ∧
        state.total = true ∧
        result.total = true ∧
        state.bearing = false ∧
        (state = .unit ∨ result.bearing = false) ∧
        Lower.Fragment.Lowerable step = true ∧
        HEq phrase
          (Phrase.fix init (Code.stateBody (step.rename (Renaming.lift (Renaming.weaken _))))) := by
  cases phrase with
  | @fix _ state result init body =>
      have loop : (Lower.Fragment.StateLayout (result := result) init &&
            Lower.Fragment.StateBody body) = true := loop
      simp only [Lower.Fragment.StateLayout, Lower.Fragment.StateLayoutAt, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, and_assoc] at loop
      obtain ⟨initLowered, stateTotal, resultTotal, bearing, carried, shaped⟩ := loop
      obtain ⟨grade, step, stepLowerable, same⟩ := stateBody_eq body shaped
      obtain rfl := eq_of_heq same
      obtain ⟨step0, rfl, step0Lowerable⟩ := stateStep_of_lowerable stepLowerable
      exact ⟨state, result, grade, init, step0, rfl, initLowered, stateTotal, resultTotal, bearing,
        carried, step0Lowerable, HEq.rfl⟩
  | _ => nomatch Lower.Fragment.stateLoop_ctorIdx loop

/-- A promoted state loop's code gives the loop's parts. -/
@[trust_claim] theorem stateLoop_of_lowerable {context : Ctx} {result : Ty}
    (code : Code context .sfin result) (loop : Lower.Fragment.StateLoop code = true) :
    ∃ (state : Ty) (grade : Grade) (init : Val context state)
      (step : Code (state :: context) grade (.sum state result)),
      init.lowered = true ∧
        state.total = true ∧
        result.total = true ∧
        state.bearing = false ∧
        (state = .unit ∨ result.bearing = false) ∧
        Lower.Fragment.Lowerable step = true ∧
        Phrase.promote code = Code.stateLoop init step := by
  obtain ⟨state, result', grade, init, step, same, initLowered, stateTotal, resultTotal, bearing,
      carried, stepLowerable, shaped⟩ :=
    stateLoop_eq code loop
  cases same
  exact ⟨state, grade, init, step, initLowered, stateTotal, resultTotal, bearing, carried,
    stepLowerable, congrArg Phrase.promote (eq_of_heq shaped)⟩

/-! ### Every lowerable code has a law -/

set_option linter.unnecessarySimpa false in
/-- Every lowerable code has a law at every budget. -/
@[trust_claim] theorem withinLaw_of_lowerable (budget : Dialect.Loops) :
    (size : Nat) →
      ∀ {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty),
        code.size ≤ size →
          Lower.Fragment.Lowerable code = true →
          ∃ law, Loop.WithinLaw budget code law
  | 0, _, _, _, code, small, _ => by cases code <;> simp [Phrase.size] at small
  | size + 1, _, _, _, code, small, lowerable => by
      have leaf (lowered : code.lowered = true) : ∃ law, Loop.WithinLaw budget code law :=
        ⟨_, .leaf lowered (Iterate.safe_of_lowered code lowered)⟩
      cases code with
      | bind source body =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, sourceLaw⟩ :=
            withinLaw_of_lowerable budget size source (by omega) lowerable.1
          obtain ⟨_, bodyLaw⟩ := withinLaw_of_lowerable budget size body (by omega) lowerable.2
          exact ⟨_, .bind sourceLaw bodyLaw⟩
      | sumCases scrutinee onLeft onRight =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, leftLaw⟩ :=
            withinLaw_of_lowerable budget size onLeft (by omega) lowerable.2.1
          obtain ⟨_, rightLaw⟩ :=
            withinLaw_of_lowerable budget size onRight (by omega) lowerable.2.2
          exact ⟨_,
            .sumCases lowerable.1 (Iterate.safe_of_lowered scrutinee lowerable.1) leftLaw rightLaw⟩
      | vmap values body =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, bodyLaw⟩ := withinLaw_of_lowerable budget size body (by omega) lowerable.2
          exact ⟨_, .vmap lowerable.1 (Iterate.safe_of_lowered values lowerable.1) bodyLaw⟩
      | foldM initial step rows =>
          obtain ⟨elementTotal, stateTotal, initialLowerable, stepLowerable, rowsLowered⟩ :=
            Lower.Fragment.lowerable_foldM lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, initialLaw⟩ :=
            withinLaw_of_lowerable budget size initial (by omega) initialLowerable
          obtain ⟨_, stepLaw⟩ := withinLaw_of_lowerable budget size step (by omega) stepLowerable
          exact ⟨_, .foldM ⟨elementTotal, stateTotal⟩ rowsLowered
            (Iterate.safe_of_lowered rows rowsLowered) initialLaw stepLaw⟩
      | promote code =>
          rcases Lower.Fragment.lowerable_promote lowerable with ⟨_, loop⟩ | ⟨unfixed, codeLowerable⟩
          · obtain ⟨_, _, init, step, initLowered, _, _, _, _, stepLowerable, same⟩ :=
              stateLoop_of_lowerable code loop
            rw [same] at small lowerable ⊢
            have bound : step.size ≤ size := by
              have := Code.stateLoop_size init step
              omega
            obtain ⟨_, stepLaw⟩ := withinLaw_of_lowerable budget size step bound stepLowerable
            exact ⟨_,
              .stateLoop (Loop.stateFrame_of_lowerable lowerable)
                (Iterate.safe_of_lowered init initLowered) stepLaw⟩
          · simp only [Phrase.size] at small
            obtain ⟨_, codeLaw⟩ :=
              withinLaw_of_lowerable budget size code (by omega) codeLowerable
            exact ⟨_, .promote unfixed codeLaw⟩
      | lift code =>
          simp only [Phrase.size] at small
          obtain ⟨_, codeLaw⟩ := withinLaw_of_lowerable budget size code (by omega)
            (by simpa only [phrase_walk] using lowerable)
          exact ⟨_, .lift codeLaw⟩
      | fail => exact ⟨_, .fail⟩
      | _ => exact leaf (by simpa [phrase_walk] using lowerable)

end RePPL.Choir.Law.Lowerable
