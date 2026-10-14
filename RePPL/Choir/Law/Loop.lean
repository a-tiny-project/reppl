import RePPL.Choir.Law.Iterate
import RePPL.Choir.Law.Sound
import RePPL.Choir.Loop
import RePPL.Ch.Retry
import Trust.Claim

/-! A lowered module's law at an attempt budget.

A guarded loop lowers to one `church.loop` around its attempt's region, and the
law layer reads it as the accepted part of `budget` attempts of the attempt's
law (`RePPL.Choir.Law.accepted`). `ComposedLaw` composes a law from its leaves'
meanings, read as s-finite laws, a loop's accepted part, and sequencing, a code
case, and a map composing those laws as the meaning composes its own.
`WithinLaw` is its instance at lowered leaves, the law a lowerable code's module
computes, and `Thunk.SourceLaw` its instance at plain leaves. `lowerWithin_law`
says a closed module has its `WithinLaw`. On loop-free code that law is the
meaning itself (`WithinLaw.eq_meaning`), and a loop around a loop-free attempt
accepts what `Code.retry` returns on the right (`withinLaw_loop_retry`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open RePPL.Distributions
open Problib Problib.Probability

/-! ### The accepted part -/

theorem retryKernel_inl {context : Ctx} {ty : Ty}
    (rest : QuasiBorel.Hom (environment context) (laws .sfin (space ty)))
    (point : (environment context).Carrier) (blank : (space .unit).Carrier) :
    QuasiBorel.Space.curry (retryKernel rest) point (Sum.inl blank) = rest point := by
  show sumCases (context := .sum .unit ty :: context) (codomain := laws .sfin (space ty))
      (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))
      (QuasiBorel.Hom.comp (Laws.unit .sfin _) (QuasiBorel.Space.first _ _))
      (Sum.inl blank, point) = rest point
  rw [sumCases_apply]
  rfl

theorem retryKernel_inr {context : Ctx} {ty : Ty}
    (rest : QuasiBorel.Hom (environment context) (laws .sfin (space ty)))
    (point : (environment context).Carrier) (value : (space ty).Carrier) :
    QuasiBorel.Space.curry (retryKernel rest) point (Sum.inr value) =
      Laws.unit .sfin (space ty) value := by
  show sumCases (context := .sum .unit ty :: context) (codomain := laws .sfin (space ty))
      (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))
      (QuasiBorel.Hom.comp (Laws.unit .sfin _) (QuasiBorel.Space.first _ _))
      (Sum.inr value, point) = Laws.unit .sfin (space ty) value
  rw [sumCases_apply]
  rfl

/-- The accepted part reads its attempt only at the environment it is given,
so attempts that agree there accept alike. -/
theorem accepted_congr_at {context other : Ctx} {ty : Ty}
    (first : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty))))
    (second : QuasiBorel.Hom (environment other) (laws .sfin (space (.sum .unit ty))))
    (input : (environment context).Carrier) (original : (environment other).Carrier)
    (equal : first input = second original) :
    (count : Nat) → accepted first count input = accepted second count original
  | 0 => rfl
  | count + 1 => by
      show Laws.bindContext .sfin first _ input = Laws.bindContext .sfin second _ original
      rw [Laws.bindContext_apply, Laws.bindContext_apply, equal]
      congr 1
      apply QuasiBorel.Hom.ext
      intro outcome
      cases outcome with
      | inl blank =>
          rw [retryKernel_inl, retryKernel_inl]
          exact accepted_congr_at first second input original equal count
      | inr value => rw [retryKernel_inr, retryKernel_inr]

/-- The accepted part reads its attempt at the environment it is given, so it
commutes with a change of environment. -/
theorem accepted_comp {context other : Ctx} {ty : Ty}
    (attempt : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty))))
    (move : QuasiBorel.Hom (environment other) (environment context)) :
    (count : Nat) →
      accepted (QuasiBorel.Hom.comp attempt move) count =
        QuasiBorel.Hom.comp (accepted attempt count) move := fun count =>
  QuasiBorel.Hom.ext fun point => accepted_congr_at _ _ point (move point) rfl count

/-- The part of a law over attempt outcomes that the right payload carries:
the left unit's mass drops out. -/
noncomputable def acceptedPart {context : Ctx} {ty : Ty}
    (outcomes : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty)))) :
    QuasiBorel.Hom (environment context) (laws .sfin (space ty)) :=
  Laws.bindContext .sfin outcomes
    (retryKernel (rejected context ty))

theorem acceptedPart_apply {context : Ctx} {ty : Ty}
    (outcomes : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty))))
    (point : (environment context).Carrier) :
    acceptedPart outcomes point =
      QuasiBorel.SFinite.bind (outcomes point)
        (QuasiBorel.Space.curry (retryKernel (rejected context ty)) point) :=
  Laws.bindContext_apply .sfin outcomes _ point

theorem interpretable_retry {context : Ctx} {ty : Ty}
    {attempt : Code context .prob (.sum .unit ty)} (interpretable : Interpretable attempt) :
    (count : Nat) → Interpretable (Code.retry attempt count)
  | 0 => trivial
  | count + 1 =>
      ⟨interpretable, trivial, (interpretable_retry interpretable count).rename _, trivial⟩

/-- No attempt accepts nothing. -/
theorem acceptedPart_retry_zero {context : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) (interpretable : Interpretable attempt) :
    acceptedPart (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit ty)))
        (interpret (Code.retry attempt 0) (interpretable_retry interpretable 0))) =
      rejected context ty := by
  apply QuasiBorel.Hom.ext
  intro point
  refine (Laws.bindContext_apply .sfin _ _ point).trans ?_
  refine (congrArg (fun law => QuasiBorel.SFinite.bind law
      (QuasiBorel.Space.curry
        (retryKernel (rejected context ty)) point))
    (Laws.embed_unit (domain := space (.sum .unit ty)) .prob (Sum.inl ()))).trans ?_
  exact (QuasiBorel.SFinite.pure_bind _ _).trans (retryKernel_inl (rejected context ty) point ())

/-- One more attempt runs the attempt, then on a left unit the accepted part of
the rest. -/
theorem acceptedPart_retry_succ {context : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) (interpretable : Interpretable attempt)
    (count : Nat) :
    acceptedPart (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit ty)))
        (interpret (Code.retry attempt (count + 1))
          (interpretable_retry interpretable (count + 1)))) =
      Laws.bindContext .sfin
        (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit ty)))
          (interpret attempt interpretable))
        (retryKernel (acceptedPart (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit ty)))
          (interpret (Code.retry attempt count) (interpretable_retry interpretable count))))) := by
  apply QuasiBorel.Hom.ext
  intro point
  refine (Laws.bindContext_apply .sfin _ _ point).trans ?_
  refine Eq.trans ?_ (Laws.bindContext_apply .sfin _ _ point).symm
  refine (congrArg (fun law => QuasiBorel.SFinite.bind law
      (QuasiBorel.Space.curry
        (retryKernel (rejected context ty)) point))
    (interpret_bind_embed attempt _ (interpretable_retry interpretable (count + 1)) point)).trans ?_
  refine (QuasiBorel.SFinite.bind_assoc _ _ _).trans ?_
  refine congrArg (QuasiBorel.SFinite.bind _) (QuasiBorel.Hom.ext fun outcome => ?_)
  cases outcome with
  | inl blank =>
      have renamed := interpret_rename_at (Code.retry attempt count)
        (interpretable_retry interpretable count) (fun boundVar => .tail (.tail boundVar))
        ((interpretable_retry interpretable count).rename _)
        ((blank, Sum.inl blank, point) :
          (environment (.unit :: .sum .unit ty :: context)).Carrier) point (fun _ => rfl)
      refine Eq.trans (b := QuasiBorel.SFinite.bind
        (Laws.embed .prob (space (.sum .unit ty))
          (interpret (Code.retry attempt count) (interpretable_retry interpretable count) point))
        (QuasiBorel.Space.curry
          (retryKernel (rejected context ty)) point))
        (congrArg (fun law => QuasiBorel.SFinite.bind (Laws.embed .prob (space (.sum .unit ty)) law)
          (QuasiBorel.Space.curry
            (retryKernel (rejected context ty)) point))
          renamed) ?_
      have restAt := acceptedPart_apply
        (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit ty)))
          (interpret (Code.retry attempt count) (interpretable_retry interpretable count))) point
      exact restAt.symm.trans (retryKernel_inl _ point blank).symm
  | inr value =>
      refine Eq.trans (b := QuasiBorel.SFinite.bind
        (QuasiBorel.SFinite.pure (space (.sum .unit ty))
          (Sum.inr value : (space (.sum .unit ty)).Carrier))
        (QuasiBorel.Space.curry
          (retryKernel (rejected context ty)) point))
        (congrArg (fun law => QuasiBorel.SFinite.bind law
          (QuasiBorel.Space.curry
            (retryKernel (rejected context ty)) point))
          (Laws.embed_unit (domain := space (.sum .unit ty)) .prob (Sum.inr value))) ?_
      exact (QuasiBorel.SFinite.pure_bind _ _).trans
        ((retryKernel_inr (rejected context ty) point value).trans
          (retryKernel_inr (acceptedPart (QuasiBorel.Hom.comp
            (Laws.embed .prob (space (.sum .unit ty)))
            (interpret (Code.retry attempt count) (interpretable_retry interpretable count))))
            point value).symm)

/-- At every budget, `count` attempts accept what `Code.retry` returns on the
right. The two differ only in where an exhausted run goes. `Code.retry` returns
it as its left unit, so its law keeps total mass one. The loop operation's law
drops it, so the accepted part is s-finite and its mass is the chance that some
attempt within the budget accepts. -/
@[trust_claim] theorem accepted_retry {context : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) (interpretable : Interpretable attempt)
    (count : Nat) :
    accepted (QuasiBorel.Hom.comp (Laws.embed .prob _) (interpret attempt interpretable))
        count =
      acceptedPart (QuasiBorel.Hom.comp (Laws.embed .prob _)
        (interpret (Code.retry attempt count) (interpretable_retry interpretable count))) := by
  induction count with
  | zero => exact (acceptedPart_retry_zero attempt interpretable).symm
  | succ count previous =>
      exact (congrArg (fun rest => Laws.bindContext .sfin
          (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit ty)))
            (interpret attempt interpretable)) (retryKernel rest)) previous).trans
        (acceptedPart_retry_succ attempt interpretable count).symm

/-! ### The loop operation -/

theorem opLaw_loop (slots : Slots) (next : Nat) (ty : Ty) (bound : Nat) (ops : List Op)
    (level : Nat) :
    opLaw .sfin slots next (.mk .loop [] ty [("bound", .int bound)] [.mk none ops level]) =
      (opsLaw .sfin slots (next + 1) ops fun final _ =>
          (read final level (.sum .unit ty)).map fun value =>
            QuasiBorel.Hom.comp (Laws.unit .sfin _) value).map fun law => accepted law bound := by
  rw [opLaw.eq_def]
  simp only [boundOf_budget]
  try rfl

section Within

variable {budget : Nat}

/-- A loop lowers to one operation around its attempt's region. Its law is the
accepted part of `budget` attempts of the attempt's law. -/
theorem codeLawful_loop {context : Ctx} {ty : Ty} (attempt : context ⊢ Prob (Option ty))
    {meaning : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty)))}
    (attemptLawful : CodeLawful budget attempt meaning) :
    CodeLawful budget (Code.loop attempt) (accepted meaning budget) := by
  intro scope next slots placed lowerable found below
  have attemptLowerable : Lowerable attempt = true := by
    cases unlowerable : Lowerable attempt
    · simp [Code.loop, Code.loopBody, Lowerable, Phrase.weaken, lowerable_rename,
        unlowerable] at lowerable
    · rfl
  have attemptBelow : ∀ level ∈ scope, level < next + 1 := fun level member => by
    have := below level member
    omega
  have attemptEmitted := emit_lowerable_scoped (budget := budget) attempt scope (next + 1)
    attemptLowerable (place_long slots context scope placed found) attemptBelow
  obtain ⟨final, drop, value, reading, _, law⟩ :=
    attemptLawful scope (next + 1) slots placed attemptLowerable found attemptBelow
  have attemptLaw : opsLaw .sfin slots (next + 1) (emit budget attempt scope (next + 1)).2.1
      (fun final _ => (read final (emit budget attempt scope (next + 1)).1 (.sum .unit ty)).map
        fun value => QuasiBorel.Hom.comp (Laws.unit .sfin _) value) =
      some (QuasiBorel.Hom.comp meaning placed) := by
    rw [law _ (QuasiBorel.Hom.comp (Laws.unit .sfin (space (.sum .unit ty)))
        (QuasiBorel.Space.first (space (.sum .unit ty)) (environment (Law.context slots))))
      (by
        show (read final (emit budget attempt scope (next + 1)).1 (.sum .unit ty)).map _ = _
        rw [reading]
        rfl)]
    congr 1
    apply QuasiBorel.Hom.ext
    intro point
    rw [Laws.bindContext_apply]
    exact Laws.bind_unit .sfin _
  rw [emit_loop]
  refine finishCode (Extends.nil slots next) (fun _ member => nomatch member) next rfl
    (.mk .loop [] ty [("bound", .int budget)]
      [.mk none (emit budget attempt scope (next + 1)).2.1
        (emit budget attempt scope (next + 1)).1])
    (emit budget attempt scope (next + 1)).2.2
    (by
      rw [attemptEmitted.2.1]
      simp [Op.levels, Region.levelsOf, Region.levels] <;> omega)
    (accepted (QuasiBorel.Hom.comp meaning placed) budget)
    (by rw [opLaw_loop, attemptLaw]; rfl) ?_
  refine (congrArg (fun law => QuasiBorel.Hom.comp law (QuasiBorel.Hom.identity _))
    (accepted_comp meaning placed budget)).trans ?_
  rfl

end Within

/-! ### The law at a budget -/

/-- The law a code's module computes at an attempt budget, given which phrases
are leaves: a leaf's meaning, read as an s-finite law, and at a loop the
accepted part of `budget` attempts of the attempt's law. Sequencing, a code
case, and a map compose those laws as the meaning composes its own, and a
case's scrutinee and a map's values are leaves. -/
inductive ComposedLaw (budget : Nat)
    (leaf : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool) :
    {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → QuasiBorel.Hom (environment context) (laws .sfin (space ty)) →
    Prop where
  | leaf {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
      (accepted : leaf code = true) (interpretable : Interpretable code) :
      ComposedLaw budget leaf code
        (QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (interpret code interpretable))
  | loop {context : Ctx} {ty : Ty} {attempt : context ⊢ Prob (Option ty)}
      {law : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty)))} :
      ComposedLaw budget leaf attempt law → ty.total = true →
      ComposedLaw budget leaf (Code.loop attempt) (accepted law budget)
  | bind {context : Ctx} {first result : Ty} {left right : Grade}
      {source : Code context left first} {body : Code (first :: context) right result}
      {sourceLaw : QuasiBorel.Hom (environment context) (laws .sfin (space first))}
      {bodyLaw : QuasiBorel.Hom (environment (first :: context)) (laws .sfin (space result))} :
      ComposedLaw budget leaf source sourceLaw → ComposedLaw budget leaf body bodyLaw →
      ComposedLaw budget leaf (Code.bind source body)
        (Laws.bindContext .sfin sourceLaw
          (QuasiBorel.Hom.comp bodyLaw (QuasiBorel.Space.swap _ _)))
  | sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : context ⊢ left ⊕ right} {onLeft : Code (left :: context) grade result}
      {onRight : Code (right :: context) grade result}
      {leftLaw : QuasiBorel.Hom (environment (left :: context)) (laws .sfin (space result))}
      {rightLaw : QuasiBorel.Hom (environment (right :: context)) (laws .sfin (space result))}
      (accepted : leaf scrutinee = true) (interpretable : Interpretable scrutinee) :
      ComposedLaw budget leaf onLeft leftLaw → ComposedLaw budget leaf onRight rightLaw →
      ComposedLaw budget leaf (Code.sumCases scrutinee onLeft onRight)
        (sumCases (interpret scrutinee interpretable) leftLaw rightLaw)
  | vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
      {values : context ⊢ argument^shape} {body : Code (argument :: context) grade result}
      {law : QuasiBorel.Hom (environment (argument :: context)) (laws .sfin (space result))}
      (accepted : leaf values = true) (interpretable : Interpretable values) :
      ComposedLaw budget leaf body law →
      ComposedLaw budget leaf (Code.vmap values body)
        (vmapValue (interpret values interpretable) law)
  | iterate {context : Ctx} {grade : Grade} {ty : Ty} {value : Val context (.thunk grade ty)}
      (lowerable : Lowerable (Phrase.force value) = true)
      (interpretable : Interpretable (Phrase.force value)) :
      ComposedLaw budget leaf (Phrase.force value)
        (QuasiBorel.Hom.comp (Laws.embed grade (space ty))
          (interpret (Phrase.force value) interpretable))

/-- The law a lowerable code's module computes at an attempt budget: the
composed law whose leaves are the lowered phrases. -/
abbrev WithinLaw (budget : Nat) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty)
    (law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))) : Prop :=
  ComposedLaw budget Phrase.lowered code law

section Within

variable {budget : Nat}

/-- Every code with a law at a budget lowers. -/
theorem WithinLaw.lowerable {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) : Lowerable code = true := by
  induction within with
  | leaf lowered _ => exact lowerable_of_lowered _ lowered
  | loop _ total attempt => exact loop_lowerable _ attempt total
  | bind _ _ source body => simp [Lowerable, source, body]
  | sumCases lowered _ _ _ left right => simp [Lowerable, lowered, left, right]
  | vmap lowered _ _ body => simp [Lowerable, lowered, body]
  | iterate lowerable _ => exact lowerable

/-- A law at a budget is the meaning of a lowered code, or comes from a
constructor that no return matches. -/
theorem WithinLaw.head {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) :
    (code.lowered = true ∧ ∃ interpretable : Interpretable code,
        law = QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (interpret code interpretable)) ∨
      match code with
      | .ret _ => False
      | _ => True := by
  cases within with
  | leaf lowered interpretable => exact Or.inl ⟨lowered, interpretable, rfl⟩
  | _ => exact Or.inr trivial

/-- On loop-free code, the law at a budget is the meaning, read as an s-finite
law. -/
theorem WithinLaw.eq_meaning {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) :
    code.lowered = true → ∀ interpretable : Interpretable code,
      law = QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (interpret code interpretable) := by
  induction within with
  | leaf => intro _ _; rfl
  | loop => intro lowered; simp [Code.loop, Phrase.lowered] at lowered
  | @bind _ _ _ _ _ source body _ _ _ _ sourceIH bodyIH =>
      intro lowered interpretable
      simp only [Phrase.lowered, Bool.and_eq_true] at lowered
      rw [sourceIH lowered.1 interpretable.1, bodyIH lowered.2 interpretable.2]
      exact embed_interpret_bind source body interpretable
  | @sumCases _ _ _ _ _ scrutinee onLeft onRight _ _ _ _ _ _ leftIH rightIH =>
      intro lowered interpretable
      simp only [Phrase.lowered, Bool.and_eq_true] at lowered
      rw [leftIH lowered.2.1 interpretable.2.1, rightIH lowered.2.2 interpretable.2.2]
      exact embed_interpret_sumCases scrutinee onLeft onRight interpretable
  | @vmap _ _ _ _ _ values body _ _ _ _ bodyIH =>
      intro lowered interpretable
      simp only [Phrase.lowered, Bool.and_eq_true] at lowered
      rw [bodyIH lowered.2 interpretable.2]
      exact embed_interpret_vmap values body interpretable
  | iterate => intro _ _; rfl

/-- Sequencing delivers the bind of its parts' laws. A bind that the lowering
fuses into one categorical draw holds no loop and is lowered, so its parts'
laws are their meanings, and the fused draw delivers their bind. -/
theorem WithinLaw.codeLawful_bind {context : Ctx} {first result : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right result}
    {sourceLaw : QuasiBorel.Hom (environment context) (laws .sfin (space first))}
    {bodyLaw : QuasiBorel.Hom (environment (first :: context)) (laws .sfin (space result))}
    (sourceWithin : WithinLaw budget source sourceLaw)
    (bodyWithin : WithinLaw budget body bodyLaw)
    (sourceLawful : CodeLawful budget source sourceLaw)
    (bodyLawful : CodeLawful budget body bodyLaw) :
    CodeLawful budget (Code.bind source body)
      (Laws.bindContext .sfin sourceLaw
        (QuasiBorel.Hom.comp bodyLaw (QuasiBorel.Space.swap _ _))) := by
  have ordinary (miss : Categorical.call? (Phrase.bind source body) = none) :
      CodeLawful budget (Code.bind source body)
        (Laws.bindContext .sfin sourceLaw
          (QuasiBorel.Hom.comp bodyLaw (QuasiBorel.Space.swap _ _))) :=
    RePPL.Choir.Law.codeLawful_bind source body miss sourceLawful bodyLawful
  cases source with
  | ret weights =>
      cases found : Categorical.tail? body with
      | none => exact ordinary (by simp [Categorical.call?, found])
      | some tail =>
          obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
          obtain rfl := eq_of_heq same
          letI : NeZero count := nonzero
          obtain ⟨weightsLowered, weightsInterpretable, rfl⟩ := sourceWithin.head.resolve_right id
          have interpretable : Interpretable (Categorical.code count weights) :=
            Categorical.code_interpretable weightsInterpretable
          have lowered : (Categorical.code count weights).lowered = true :=
            (categorical_lowered weights).trans weightsLowered
          have parts := (Bool.and_eq_true _ _).mp (lowered :
            ((Phrase.ret weights).lowered &&
              (Categorical.beneath (count := count) (context := context)).lowered) = true)
          rw [bodyWithin.eq_meaning parts.2 interpretable.2]
          exact (lawful (budget := budget) (Categorical.code count weights) interpretable
            lowered).of_eq
            (embed_interpret_bind (Phrase.ret weights) Categorical.beneath interpretable).symm
  | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))

/-- A code's lowering delivers its law at the budget. -/
theorem WithinLaw.codeLawful {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) : CodeLawful budget code law := by
  induction within with
  | @leaf _ _ _ code lowered interpretable =>
      exact lawful (budget := budget) code interpretable lowered
  | @loop _ _ attempt _ _ _ attempt' => exact codeLawful_loop attempt attempt'
  | bind sourceWithin bodyWithin sourceLawful bodyLawful =>
      exact WithinLaw.codeLawful_bind sourceWithin bodyWithin sourceLawful bodyLawful
  | @sumCases _ _ _ _ _ scrutinee onLeft onRight _ _ _ interpretable _ _ left right =>
      exact codeLawful_sumCases scrutinee onLeft onRight (lawful scrutinee) interpretable left right
  | @vmap _ _ _ _ _ values body _ _ interpretable _ body' =>
      exact codeLawful_vmap values body (lawful values) interpretable body'
  | iterate lowerable interpretable => exact codeLawful_iterate lowerable interpretable

/-- A loop around a loop-free attempt has, at a budget, the part of
`Code.retry`'s law at that budget that its right payload carries. -/
@[trust_claim] theorem withinLaw_loop_retry {context : Ctx} {ty : Ty}
    {attempt : context ⊢ Prob (Option ty)} (lowered : attempt.lowered = true)
    (interpretable : Interpretable attempt) (total : ty.total = true) :
    WithinLaw budget (Code.loop attempt)
      (acceptedPart (QuasiBorel.Hom.comp (Laws.embed .prob _)
        (interpret (Code.retry attempt budget) (interpretable_retry interpretable budget)))) := by
  rw [← accepted_retry attempt interpretable budget]
  exact .loop (.leaf lowered interpretable) total

end Within

/-! ### The module -/

/-- A closed program's module at an attempt budget has the program's law at
that budget. A native module that holds a loop answers with a sum: a left unit
when some loop ran out, and the value on the right when every loop accepted.
This law is the part of that answer on the right, so its mass is the chance
that every loop accepts within the budget. -/
@[trust_claim] theorem lowerWithin_law {budget : Nat} {result : Ty} {code : ⊢ Prob result}
    {law : QuasiBorel.Hom (environment []) (laws .sfin (space result))}
    (within : WithinLaw budget code law) :
    lowerWithin budget code = some (moduleOf budget code) ∧
      Module.law result (moduleOf budget code) = some law :=
  ⟨lowerWithin_moduleOf budget code within.lowerable,
    opsLaw_closed within.codeLawful within.lowerable⟩

end RePPL.Choir.Law
