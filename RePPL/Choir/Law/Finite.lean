import RePPL.Choir.Law.Loop
import Trust.Claim

/-! A budgeted finite table and the law at the same budget.

`Within budget code environment mu` says that the module of `code` computes the
finite table `mu` at `environment`, and `WithinLaw budget code law` says that it
computes the law `law`. This file starts the bridge between them: every code
with a budgeted table has a law at that budget (`Within.withinLaw`).

The law needs every child the table does. It needs more: a bind's body at a
value its source never produces, and a case's branch that the scrutinee does
not take. `Within` carries only `Lowerable` for those children, so the
statement here is that every lowerable code has a law (`withinLaw_of_lowerable`).
A loop is the one shape for which that takes work. `Lowerable` recognizes it as
a `recur` whose body binds an attempt in the loop's own context, and its law is
the law of the attempt before the thunk binder was added. Partial renaming
removes that binder (`loop_of_lowerable`), and it can because a lowerable phrase
reads a variable only at a total type, or forces a loop's own thunk.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open RePPL.Ch.Finite (PartialRenaming.lift)

theorem interpretable_of_varAt {context : Ctx} {judgment : Judgment} {index : Nat}
    {phrase : Phrase context judgment} (atIndex : IsVarAt index phrase = true) :
    Interpretable phrase := by
  cases phrase with
  | var _ => trivial
  | _ => simp [IsVarAt] at atIndex

theorem interpretable_of_retAt {context : Ctx} {judgment : Judgment} {index : Nat}
    {phrase : Phrase context judgment} (atIndex : IsRetAt index phrase = true) :
    Interpretable phrase := by
  cases phrase with
  | ret value =>
      simp only [IsRetAt] at atIndex
      exact interpretable_of_varAt (phrase := value) atIndex
  | _ => simp [IsRetAt] at atIndex

theorem interpretable_of_unitAt {context : Ctx} {judgment : Judgment} {index : Nat}
    {phrase : Phrase context judgment} (atIndex : IsUnitAt index phrase = true) :
    Interpretable phrase := by
  cases phrase with
  | ret value =>
      simp only [IsUnitAt] at atIndex
      exact interpretable_of_varAt (phrase := value) atIndex
  | lift body =>
      simp only [IsUnitAt] at atIndex
      exact interpretable_of_retAt (phrase := body) atIndex
  | _ => simp [IsUnitAt] at atIndex

/-- A fold's step resumes the rest of the fold at two variables, which the
interpretation reads without condition. -/
theorem interpretable_of_resume {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (resumes : IsResumeAt 2 0 phrase = true) :
    Interpretable phrase := by
  cases phrase with
  | force value =>
      cases value with
      | app function argument =>
          simp only [IsResumeAt, IsAppAt, Bool.and_eq_true] at resumes
          exact ⟨interpretable_of_varAt resumes.1, interpretable_of_varAt resumes.2⟩
      | _ => simp [IsResumeAt, IsAppAt] at resumes
  | _ => simp [IsResumeAt] at resumes

/-- The end of a fold returns a variable, which the interpretation reads
without condition. -/
theorem interpretable_of_foldDone {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (done : IsFoldDone phrase = true) : Interpretable phrase := by
  cases phrase with
  | lam body =>
      cases body with
      | thunk body =>
          simp only [IsFoldDone, UnderLam, UnderThunk] at done
          exact interpretable_of_unitAt (phrase := body) done
      | _ => simp [IsFoldDone, UnderLam, UnderThunk] at done
  | _ => simp [IsFoldDone, UnderLam] at done

/-- The interpretation gives every lowerable forward fold a meaning. -/
theorem interpretable_of_iterate {context : Ctx} {grade : Grade} {result : Ty}
    {value : Val context (.thunk grade result)} (lowerable : Lowerable (Phrase.force value) = true) :
    Interpretable (Phrase.force value) := by
  cases_iterate value as step rest done values start then
    obtain ⟨_, _, _, startLowered, _, valuesLowered, doneShape, _, _, stepLowered, resumes⟩ :=
      lowerable_iterate lowerable
    exact ⟨⟨⟨interpretable_of_lowered step stepLowered, interpretable_of_resume resumes⟩,
      interpretable_of_foldDone doneShape, interpretable_of_lowered values valuesLowered⟩,
      interpretable_of_lowered start startLowered⟩
  else simp [Lowerable, IsForwardFold, IsFoldChain, IsFoldCons, IsFoldStep, UnderLam,
    UnderThunk] at lowerable

theorem isVarAt_zero_renameOption {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (atZero : IsVarAt 0 phrase = true)
    (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase (PartialRenaming.lift reading)).isSome = true := by
  cases phrase <;> simp only [IsVarAt, Bool.false_eq_true] at atZero
  case var boundVar =>
    cases boundVar with
    | head => rfl
    | tail inner => simp [varIndex] at atZero

theorem isForceAt_two_renameOption {source target : Ctx} {first second third : Ty}
    {judgment : Judgment} (phrase : Phrase (first :: second :: third :: source) judgment)
    (atTwo : IsForceAt 2 phrase = true) (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase
      (PartialRenaming.lift (PartialRenaming.lift (PartialRenaming.lift reading)))).isSome =
        true := by
  cases phrase <;> simp only [IsForceAt, Bool.false_eq_true] at atTwo
  case force value =>
    cases value <;> simp only [IsVarAt, Bool.false_eq_true] at atTwo
    case var boundVar =>
      cases boundVar with
      | head => simp [varIndex] at atTwo
      | tail boundVar =>
          cases boundVar with
          | head => simp [varIndex] at atTwo
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail inner => simp [varIndex] at atTwo

theorem isRetAt_zero_renameOption {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (atZero : IsRetAt 0 phrase = true)
    (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase (PartialRenaming.lift reading)).isSome = true := by
  cases phrase <;> simp only [IsRetAt, Bool.false_eq_true] at atZero
  case ret value =>
    simp only [Finite.renameOption, isSome_map]
    exact isVarAt_zero_renameOption value atZero reading

theorem isVarAt_two_renameOption {source target : Ctx} {first second third : Ty}
    {judgment : Judgment} (phrase : Phrase (first :: second :: third :: source) judgment)
    (atTwo : IsVarAt 2 phrase = true) (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase
      (PartialRenaming.lift (PartialRenaming.lift (PartialRenaming.lift reading)))).isSome =
        true := by
  cases phrase <;> simp only [IsVarAt, Bool.false_eq_true] at atTwo
  case var boundVar =>
    cases boundVar with
    | head => simp [varIndex] at atTwo
    | tail boundVar =>
        cases boundVar with
        | head => simp [varIndex] at atTwo
        | tail boundVar =>
            cases boundVar with
            | head => rfl
            | tail inner => simp [varIndex] at atTwo

/-- A fold's step resumes the rest of the fold, which reads only binders the
fold placed, so every partial renaming beneath them renames it. -/
theorem isResumeAt_renameOption {source target : Ctx} {first second third : Ty}
    {judgment : Judgment} (phrase : Phrase (first :: second :: third :: source) judgment)
    (resumes : IsResumeAt 2 0 phrase = true) (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase
      (PartialRenaming.lift (PartialRenaming.lift (PartialRenaming.lift reading)))).isSome =
        true := by
  cases phrase with
  | force value =>
      cases value with
      | app function argument =>
          simp only [IsResumeAt, IsAppAt, Bool.and_eq_true] at resumes
          simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true]
          exact ⟨isVarAt_two_renameOption function resumes.1 reading,
            isVarAt_zero_renameOption argument resumes.2
              (PartialRenaming.lift (PartialRenaming.lift reading))⟩
      | _ => simp [IsResumeAt, IsAppAt] at resumes
  | _ => simp [IsResumeAt] at resumes

theorem isUnitAt_zero_renameOption {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (atZero : IsUnitAt 0 phrase = true)
    (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase (PartialRenaming.lift reading)).isSome = true := by
  cases phrase with
  | ret value =>
      simp only [IsUnitAt] at atZero
      simp only [Finite.renameOption, isSome_map]
      exact isVarAt_zero_renameOption value atZero reading
  | lift body =>
      simp only [IsUnitAt] at atZero
      simp only [Finite.renameOption, isSome_map]
      exact isRetAt_zero_renameOption body atZero reading
  | _ => simp [IsUnitAt] at atZero

theorem isFoldDone_renameOption {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (done : IsFoldDone phrase = true)
    (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase reading).isSome = true := by
  cases phrase with
  | lam body =>
      cases body with
      | thunk body =>
          simp only [IsFoldDone, UnderLam, UnderThunk] at done
          simp only [Finite.renameOption, isSome_map]
          exact isUnitAt_zero_renameOption body done reading
      | _ => simp [IsFoldDone, UnderLam, UnderThunk] at done
  | _ => simp [IsFoldDone, UnderLam] at done

/-- A loop's continuation reads only its own binders, so every partial
renaming beneath them renames it. -/
theorem loopTail_renameOption {source target : Ctx} {first second : Ty} {judgment : Judgment}
    (phrase : Phrase (first :: second :: source) judgment) (tail : LoopTail phrase = true)
    (reading : Finite.PartialRenaming source target) :
    (Finite.renameOption phrase (PartialRenaming.lift (PartialRenaming.lift reading))).isSome =
      true := by
  cases phrase <;> simp only [LoopTail, Bool.false_eq_true] at tail
  case sumCases scrutinee onLeft onRight =>
    simp only [Bool.and_eq_true] at tail
    simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true]
    exact ⟨⟨isVarAt_zero_renameOption scrutinee tail.2.1 (PartialRenaming.lift reading),
      isForceAt_two_renameOption onLeft tail.2.2.1 reading⟩,
      isRetAt_zero_renameOption onRight tail.2.2.2
        (PartialRenaming.lift (PartialRenaming.lift reading))⟩

/-- A partial renaming defined at every variable of total type renames every
lowerable phrase: such a phrase reads any other variable only as a loop's own
thunk, which the renaming lifts past. -/
theorem renameOption_lowerable {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    Lowerable phrase = true →
    ∀ {target : Ctx} (reading : Finite.PartialRenaming source target), TotalDefined reading →
      (Finite.renameOption phrase reading).isSome = true := by
  induction phrase using Phrase.loop_induction with
  | bind _ _ sourceIH bodyIH _ =>
      intro lowerable target reading defined
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true]
      exact ⟨sourceIH lowerable.1 reading defined, bodyIH lowerable.2 _ defined.lift⟩
  | sumCases scrutinee _ _ _ leftIH rightIH =>
      intro lowerable target reading defined
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true]
      exact ⟨⟨renameOption_lowered scrutinee lowerable.1 reading defined,
        leftIH lowerable.2.1 _ defined.lift⟩, rightIH lowerable.2.2 _ defined.lift⟩
  | vmap values _ _ bodyIH =>
      intro lowerable target reading defined
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true]
      exact ⟨renameOption_lowered values lowerable.1 reading defined,
        bodyIH lowerable.2 _ defined.lift⟩
  | recur body _ sourceIH =>
      intro lowerable target reading defined
      cases body with
      | bind source continuation =>
          simp only [WithSource] at sourceIH
          simp only [Lowerable, Bool.and_eq_true] at lowerable
          simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true]
          exact ⟨sourceIH lowerable.2.2.1 _ defined.lift,
            loopTail_renameOption continuation lowerable.2.2.2 reading⟩
      | _ => simp [Lowerable] at lowerable
  | force value _ _ =>
      intro lowerable target reading defined
      cases_iterate value as step rest done values start then
        obtain ⟨_, _, _, startLowered, _, valuesLowered, doneShape, _, _, stepLowered, resumes⟩ :=
          lowerable_iterate lowerable
        have stepRenamed := renameOption_lowered step stepLowered _
          (TotalDefined.lift (TotalDefined.lift (TotalDefined.lift defined)))
        have restRenamed := isResumeAt_renameOption rest resumes (PartialRenaming.lift reading)
        have doneRenamed := isFoldDone_renameOption done doneShape reading
        have valuesRenamed := renameOption_lowered values valuesLowered reading defined
        have startRenamed := renameOption_lowered start startLowered reading defined
        simp only [Finite.renameOption, isSome_map, isSome_seq, stepRenamed, restRenamed,
          doneRenamed, valuesRenamed, startRenamed, Bool.and_self]
      else simp [Lowerable, IsForwardFold, IsFoldChain, IsFoldCons, IsFoldStep, UnderLam,
        UnderThunk] at lowerable
  | _ =>
      intro lowerable target reading defined
      exact renameOption_lowered _ (by simpa [Lowerable] using lowerable) reading defined

/-- Dropping the newest binder is defined at every variable of total type when
that binder holds a thunk. -/
theorem dropping_totalDefined {context : Ctx} {grade : Grade} {result : Ty} :
    TotalDefined (Finite.dropping (context := context) (bound := .thunk grade result)) := by
  intro ty boundVar total
  cases boundVar with
  | head => simp [Ty.total] at total
  | tail _ => rfl

/-! ### The shape of a lowerable loop -/

theorem isVarAt_zero_eq {context : Ctx} {bound ty : Ty}
    (phrase : Phrase (bound :: context) (.val ty)) (atZero : IsVarAt 0 phrase = true) :
    ty = bound ∧ HEq phrase (Phrase.var (Var.head : Var (bound :: context) bound)) := by
  cases phrase <;> simp only [IsVarAt, Bool.false_eq_true] at atZero
  case var boundVar =>
    cases boundVar with
    | head => exact ⟨rfl, HEq.rfl⟩
    | tail inner => simp [varIndex] at atZero

theorem isForceAt_two_eq {context : Ctx} {first second : Ty} {grade : Grade} {result : Ty}
    (phrase : Phrase (first :: second :: .thunk grade result :: context) (.code grade result))
    (atTwo : IsForceAt 2 phrase = true) :
    phrase = Phrase.force (Phrase.var (.tail (.tail .head))) := by
  cases phrase <;> simp only [IsForceAt, Bool.false_eq_true] at atTwo
  case force value =>
    cases value <;> simp only [IsVarAt, Bool.false_eq_true] at atTwo
    case var boundVar =>
      cases boundVar with
      | head => simp [varIndex] at atTwo
      | tail boundVar =>
          cases boundVar with
          | head => simp [varIndex] at atTwo
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail inner => simp [varIndex] at atTwo

/-- A `recur` in the loop's shape is the guarded loop around the attempt its
first binder drops to. The shape is the one `Lowerable` and `Inlinable` both
read, for a predicate `accepts` on the attempt that renaming keeps. -/
theorem loop_of_tail
    (accepts : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool)
    (renamed : ∀ {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
      {target : Ctx} (rename : Renaming source target),
      accepts (phrase.rename rename) = accepts phrase)
    {context : Ctx} {grade : Grade} {result : Ty}
    (body : Phrase (.thunk grade result :: context) (.code grade result))
    (shaped : (grade == .prob && (result.total &&
      match grade, body with
      | _, .bind source continuation =>
          (Finite.dropHead? source).isSome && (accepts source && LoopTail continuation)
      | _, _ => false)) = true) :
    grade = .prob ∧ result.total = true ∧ ∃ attempt : Code context .prob (.sum .unit result),
      accepts attempt = true ∧ HEq (Phrase.recur body) (Code.loop attempt) := by
  cases body with
  | @bind _ first _ left right source continuation =>
      simp only [Bool.and_eq_true, beq_iff_eq] at shaped
      obtain ⟨graded, total, defined, sourceAccepted, tail⟩ := shaped
      cases continuation <;> simp only [LoopTail, Bool.false_eq_true] at tail
      case sumCases scrutinee onLeft onRight =>
        simp only [Bool.and_eq_true, beq_iff_eq] at tail
        obtain ⟨rfl, atZero, atTwo, returned⟩ := tail
        obtain ⟨same, scrutineeSame⟩ := isVarAt_zero_eq scrutinee atZero
        subst same
        obtain rfl := eq_of_heq scrutineeSame
        cases onRight <;> simp only [IsRetAt, Bool.false_eq_true] at returned
        case ret value =>
          obtain ⟨same, valueSame⟩ := isVarAt_zero_eq value returned
          subst same
          obtain rfl := eq_of_heq valueSame
          cases left
          case sfin => simp [Grade.join] at graded
          case prob =>
            obtain rfl := isForceAt_two_eq onLeft atTwo
            obtain ⟨attempt, found⟩ := Option.isSome_iff_exists.mp defined
            have weakened := Finite.weaken_of_dropHead? found
            subst weakened
            refine ⟨rfl, total, attempt, ?_, HEq.rfl⟩
            rw [← renamed attempt (Renaming.weaken _)]
            exact sourceAccepted
  | _ => simp at shaped

/-- A lowerable `recur` is the guarded loop around a lowerable attempt. -/
@[trust_claim] theorem loop_of_lowerable {context : Ctx} {grade : Grade} {result : Ty}
    (body : Phrase (.thunk grade result :: context) (.code grade result))
    (lowerable : Lowerable (Phrase.recur body) = true) :
    grade = .prob ∧ result.total = true ∧ ∃ attempt : Code context .prob (.sum .unit result),
      Lowerable attempt = true ∧ HEq (Phrase.recur body) (Code.loop attempt) := by
  refine loop_of_tail Lowerable (fun phrase => lowerable_rename phrase) body ?_
  cases body with
  | bind source continuation =>
      simp only [Lowerable, Bool.and_eq_true] at lowerable ⊢
      obtain ⟨graded, total, sourceLowerable, tail⟩ := lowerable
      refine ⟨graded, total, ?_, sourceLowerable, tail⟩
      rw [Finite.dropHead?_eq]
      exact renameOption_lowerable source sourceLowerable Finite.dropping dropping_totalDefined
  | _ => simp [Lowerable] at lowerable

/-! ### Every lowerable code has a law -/

/-- Every lowerable code has a law at every budget. -/
@[trust_claim] theorem withinLaw_of_lowerable (budget : Nat) :
    (size : Nat) → ∀ {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty),
      code.size ≤ size → Lowerable code = true → ∃ law, WithinLaw budget code law
  | 0, _, _, _, code, small, _ => by cases code <;> simp [Phrase.size] at small
  | size + 1, _, _, _, code, small, lowerable => by
      have leaf (lowered : code.lowered = true) : ∃ law, WithinLaw budget code law :=
        ⟨_, .leaf lowered (interpretable_of_lowered code lowered)⟩
      cases code with
      | bind source body =>
          simp only [Lowerable, Bool.and_eq_true] at lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, sourceLaw⟩ :=
            withinLaw_of_lowerable budget size source (by omega) lowerable.1
          obtain ⟨_, bodyLaw⟩ := withinLaw_of_lowerable budget size body (by omega) lowerable.2
          exact ⟨_, .bind sourceLaw bodyLaw⟩
      | sumCases scrutinee onLeft onRight =>
          simp only [Lowerable, Bool.and_eq_true] at lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, leftLaw⟩ :=
            withinLaw_of_lowerable budget size onLeft (by omega) lowerable.2.1
          obtain ⟨_, rightLaw⟩ :=
            withinLaw_of_lowerable budget size onRight (by omega) lowerable.2.2
          exact ⟨_, .sumCases lowerable.1 (interpretable_of_lowered scrutinee lowerable.1)
            leftLaw rightLaw⟩
      | vmap values body =>
          simp only [Lowerable, Bool.and_eq_true] at lowerable
          simp only [Phrase.size] at small
          obtain ⟨_, bodyLaw⟩ := withinLaw_of_lowerable budget size body (by omega) lowerable.2
          exact ⟨_, .vmap lowerable.1 (interpretable_of_lowered values lowerable.1) bodyLaw⟩
      | recur body =>
          obtain ⟨rfl, total, attempt, attemptLowerable, same⟩ :=
            loop_of_lowerable body lowerable
          rw [eq_of_heq same] at small ⊢
          have bound : attempt.size ≤ size := by
            have := Code.loop_size attempt
            omega
          obtain ⟨_, attemptLaw⟩ :=
            withinLaw_of_lowerable budget size attempt bound attemptLowerable
          exact ⟨_, .loop attemptLaw total⟩
      | force value => exact ⟨_, .iterate lowerable (interpretable_of_iterate lowerable)⟩
      | _ => exact leaf (by simpa [Lowerable] using lowerable)

/-- Every code with a budgeted finite table has a law at that budget. -/
@[trust_claim] theorem _root_.RePPL.Choir.Within.withinLaw {budget : Nat} {context : Ctx}
    {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {environment : Env Finite.base context}
    {mu : Finite.Table (ty.denote Finite.base)} (within : Within budget code environment mu) :
    ∃ law, WithinLaw budget code law :=
  withinLaw_of_lowerable budget code.size code (Nat.le_refl _) (lowerable_of_within within)

end RePPL.Choir.Law
