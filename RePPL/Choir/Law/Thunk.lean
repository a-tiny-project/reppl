import RePPL.Choir.Thunk
import RePPL.Choir.Law.Finite
import Trust.Claim

/-! The law of an inlined program is its source's.

`interpret_inline_at` says that inlining keeps the meaning of a plain phrase,
under the agreement `interpret_subst_at` takes. `SourceLaw` is the law a source
program's lowering answers for: the composed law with plain leaves read as
their meaning. `withinLaw_inline` says that when the inlining of such a program
lowers, its module computes that law, and `sourceLaw_of_inlinable` gives every
`Inlinable` program one. So a program that `prepare` inlines lowers to a
module whose law is its own (`lowerWithin_inline_law`), and on a program with
no loop that law is its meaning (`lowerWithin_inline_meaning`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Thunk

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Choir.Law
open Problib

/-! ### Meaning -/

/-- Every plain phrase has a meaning: only `normalize`, `mem` and `recur` have
a side condition. -/
@[trust_claim] theorem interpretable_of_plain {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : ∀ forces, plain phrase forces = true →
      Interpretable phrase := by
  induction phrase <;> intro forces plainPhrase <;> revert plainPhrase <;>
    simp only [plain, Bool.and_eq_true, Bool.false_eq_true, false_implies, and_imp] <;>
    intros <;>
    (try simp only [Interpretable, denote, Denotation.map, Denotation.map2, Denotation.map3,
      Denotation.total]) <;>
    (try repeat' apply And.intro) <;> solve_by_elim only [*]

theorem extend_images {source target : Ctx} {bound : Ty} {value : Val target bound}
    {substitution : Substitution source target} (interpretable : Interpretable value)
    (images : SubstitutionInterpretable substitution) :
    SubstitutionInterpretable (extend value substitution) := by
  intro ty boundVar
  cases boundVar with
  | head => exact interpretable
  | tail boundVar => exact images boundVar

theorem interpret_forced {context : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) (inlined : Interpretable (forced value))
    (forcedValue : Interpretable (Phrase.force value)) :
    interpret (forced value) inlined = interpret (Phrase.force value) forcedValue := by
  cases value <;> rfl

/-- Binding a return reads the body at the returned value. -/
theorem interpret_bind_ret_at {context : Ctx} {bound result : Ty} {grade : Grade}
    (value : Val context bound) (body : Code (bound :: context) grade result)
    (interpretable : Interpretable (Phrase.bind (Phrase.ret value) body))
    (input : (environment context).Carrier) :
    interpret (Phrase.bind (Phrase.ret value) body) interpretable input =
      interpret body (And.right interpretable)
        (interpret value (And.left interpretable) input, input) := by
  rw [interpret_bind_ret]
  exact interpret_subst_at body (And.right interpretable) _
    (SubstitutionInterpretable.single (And.left interpretable)) _ input _
    (single_agreement value (And.left interpretable) input)

/-- Sequencing at related inputs agrees when its sides do. -/
theorem interpret_bind_congr_at {source target : Ctx} {first result : Ty} {left right : Grade}
    (newSource : Code target left first) (newBody : Code (first :: target) right result)
    (oldSource : Code source left first) (oldBody : Code (first :: source) right result)
    (newInterpretable : Interpretable (Phrase.bind newSource newBody))
    (oldInterpretable : Interpretable (Phrase.bind oldSource oldBody))
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (sources : interpret newSource (And.left newInterpretable) input =
      interpret oldSource (And.left oldInterpretable) original)
    (bodies : ∀ argument, interpret newBody (And.right newInterpretable) (argument, input) =
      interpret oldBody (And.right oldInterpretable) (argument, original)) :
    interpret (Phrase.bind newSource newBody) newInterpretable input =
      interpret (Phrase.bind oldSource oldBody) oldInterpretable original := by
  rw [interpret_bind_apply, interpret_bind_apply, sources]
  congr 1
  apply QuasiBorel.Hom.ext
  intro argument
  exact congrArg (Laws.widenRight _ _ _).toFun (bodies argument)

/-- Inlining keeps the meaning of a plain phrase, at inputs the images agree
with. -/
@[trust_claim] theorem interpret_inline_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ forces, plain phrase forces = true → ∀ (interpretable : Interpretable phrase)
      {target : Ctx} (substitution : Substitution source target)
      (images : SubstitutionInterpretable substitution)
      (inlined : Interpretable (inline phrase substitution))
      (input : (environment target).Carrier) (original : (environment source).Carrier),
      (∀ {ty : Ty} (boundVar : Var source ty),
        interpret (substitution boundVar) (images boundVar) input = lookup boundVar original) →
      interpret (inline phrase substitution) inlined input =
        interpret phrase interpretable original := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro forces plainPhrase interpretable target substitution images inlined input original
        agreement
      simp only [plain, Bool.and_eq_true] at plainPhrase
      by_cases notThunk : returnsThunk source = false
      · revert inlined
        rw [inline_bind _ _ _ notThunk]
        intro inlined
        exact interpret_bind_congr_at _ _ _ _ inlined interpretable input original
          (sourceIH forces plainPhrase.1 _ substitution images _ input original agreement)
          (fun argument => bodyIH forces plainPhrase.2 _ substitution.lift images.lift _ _ _
            (lifted_interpret_agreement substitution images input original agreement argument))
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        revert inlined
        rw [inline_returned]
        intro inlined
        rw [interpret_bind_ret_at]
        have codeInterpretable : Interpretable code := And.left interpretable
        have substituted : Interpretable (code.subst substitution) :=
          Interpretable.subst codeInterpretable substitution images
        refine bodyIH forces plainPhrase.2 _ _
          (extend_images (value := Phrase.thunk (code.subst substitution)) substituted images)
          inlined input _ ?_
        intro ty boundVar
        cases boundVar with
        | head =>
            exact interpret_subst_at code codeInterpretable substitution images substituted
              input original agreement
        | tail boundVar => exact agreement boundVar
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro forces plainPhrase interpretable target substitution images inlined input original
        agreement
      simp only [plain, Bool.and_eq_true] at plainPhrase
      change sumCases (interpret (scrutinee.subst substitution) (And.left inlined))
          (interpret (inline left substitution.lift) (And.left (And.right inlined)))
          (interpret (inline right substitution.lift) (And.right (And.right inlined))) input =
        sumCases (interpret scrutinee (And.left interpretable))
          (interpret left (And.left (And.right interpretable)))
          (interpret right (And.right (And.right interpretable))) original
      simp only [sumCases_apply]
      rw [interpret_subst_at scrutinee (And.left interpretable) substitution images
        (And.left inlined) input original agreement]
      cases interpret scrutinee (And.left interpretable) original with
      | inl argument =>
          exact leftIH forces plainPhrase.2.1 _ substitution.lift images.lift _ _ _
            (lifted_interpret_agreement substitution images input original agreement argument)
      | inr argument =>
          exact rightIH forces plainPhrase.2.2 _ substitution.lift images.lift _ _ _
            (lifted_interpret_agreement substitution images input original agreement argument)
  | vmap values body _ bodyIH =>
      intro forces plainPhrase interpretable target substitution images inlined input original
        agreement
      simp only [plain, Bool.and_eq_true] at plainPhrase
      change vmapValue (interpret (values.subst substitution) (And.left inlined))
          (interpret (inline body substitution.lift) (And.right inlined)) input =
        vmapValue (interpret values (And.left interpretable))
          (interpret body (And.right interpretable)) original
      exact vmapValue_congr_at _ _ _ _
        (interpret_subst_at values (And.left interpretable) substitution images
          (And.left inlined) input original agreement)
        fun point => bodyIH forces plainPhrase.2 _ substitution.lift images.lift _ _ _
          (lifted_interpret_agreement substitution images input original agreement point)
  | force value _ =>
      intro forces _ interpretable target substitution images inlined input original agreement
      have substituted : Interpretable (Phrase.force (value.subst substitution)) :=
        Interpretable.subst (phrase := value) interpretable substitution images
      show interpret (forced (value.subst substitution)) inlined input = _
      rw [interpret_forced _ inlined substituted]
      exact interpret_subst_at (Phrase.force value) interpretable substitution images
        substituted input original agreement
  | recur body _ =>
      intro forces plainPhrase
      simp [plain] at plainPhrase
  | _ =>
      intro forces _ interpretable target substitution images inlined input original agreement
      exact interpret_subst_at _ interpretable substitution images inlined input original
        agreement

/-! ### The source law -/

/-- The law a source program's lowering answers for at an attempt budget: the
composed law whose leaves are the plain phrases, read as their meaning. -/
abbrev SourceLaw (budget : Nat) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty)
    (law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))) : Prop :=
  ComposedLaw budget (fun phrase => plain phrase true) code law

/-- A source law at a return is its leaf: no other constructor ends in a
return. -/
theorem SourceLaw.head {budget : Nat} {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) :
    (plain code true = true ∧ ∃ interpretable : Interpretable code,
        law = QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (interpret code interpretable)) ∨
      match code with
      | .ret _ => False
      | _ => True := by
  cases sourceLaw with
  | leaf plainCode interpretable => exact Or.inl ⟨plainCode, interpretable, rfl⟩
  | _ => exact Or.inr trivial

/-- A lowerable loop's attempt is lowerable. -/
theorem lowerable_attempt {context : Ctx} {ty : Ty} {attempt : Code context .prob (.sum .unit ty)}
    (lowerable : Lowerable (Code.loop attempt) = true) : Lowerable attempt = true := by
  obtain ⟨_, _, found, foundLowerable, same⟩ := loop_of_lowerable (Code.loopBody attempt) lowerable
  have equal : attempt = found :=
    Code.loopBody_injective _ _ (Phrase.recur.inj (eq_of_heq same))
  exact equal ▸ foundLowerable

/-- When the inlining of a program with a source law lowers, its module
computes that law, at inputs the images agree with. -/
@[trust_claim] theorem withinLaw_inline {budget : Nat} {source : Ctx} {grade : Grade} {ty : Ty}
    {code : Code source grade ty}
    {law : QuasiBorel.Hom (environment source) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) :
    ∀ {target : Ctx} (substitution : Substitution source target)
      (images : SubstitutionInterpretable substitution), ImagesPlain substitution →
      Lowerable (inline code substitution) = true →
      ∃ inlinedLaw, WithinLaw budget (inline code substitution) inlinedLaw ∧
        ∀ (input : (environment target).Carrier) (original : (environment source).Carrier),
          (∀ {ty : Ty} (boundVar : Var source ty),
            interpret (substitution boundVar) (images boundVar) input =
              lookup boundVar original) →
          inlinedLaw input = law original := by
  induction sourceLaw with
  | leaf plainCode interpretable =>
      intro target substitution images imagesPlain lowerable
      have lowered := lowered_of_lowerable_plain _ true lowerable
        (plain_inline _ substitution imagesPlain true plainCode)
      have inlinedInterpretable := interpretable_of_lowered _ lowered
      refine ⟨_, .leaf lowered inlinedInterpretable, fun input original agreement => ?_⟩
      exact congrArg (Laws.embed _ _).toFun (interpret_inline_at _ true plainCode interpretable
        substitution images inlinedInterpretable input original agreement)
  | @iterate context grade ty value lowerable interpretable =>
      intro target substitution images imagesPlain inlinedLowerable
      have shape : inline (Phrase.force value) substitution =
          Phrase.force (value.subst substitution) := by
        cases_iterate value as step rest done values start then rfl
        else simp [Lowerable, IsForwardFold, IsFoldChain, IsFoldCons, IsFoldStep, UnderLam,
          UnderThunk] at lowerable
      rw [shape] at inlinedLowerable ⊢
      have substituted : Interpretable (Phrase.force (value.subst substitution)) :=
        Interpretable.subst interpretable substitution images
      refine ⟨_, .iterate inlinedLowerable substituted, fun input original agreement => ?_⟩
      exact congrArg (Laws.embed _ _).toFun (interpret_subst_at (Phrase.force value) interpretable
        substitution images substituted input original agreement)
  | @loop context ty attempt attemptLaw _ total attemptIH =>
      intro target substitution images imagesPlain lowerable
      rw [inline_loop] at lowerable ⊢
      obtain ⟨inlinedLaw, within, agree⟩ :=
        attemptIH substitution images imagesPlain (lowerable_attempt lowerable)
      exact ⟨_, .loop within total, fun input original agreement =>
        accepted_congr_at _ _ input original (agree input original agreement) budget⟩
  | @bind context first result left right source body sourceLaw bodyLaw sourceSource _
      sourceIH bodyIH =>
      intro target substitution images imagesPlain lowerable
      by_cases notThunk : returnsThunk source = false
      · rw [inline_bind _ _ _ notThunk] at lowerable ⊢
        simp only [Lowerable, Bool.and_eq_true] at lowerable
        obtain ⟨_, sourceWithin, sourceAgree⟩ :=
          sourceIH substitution images imagesPlain lowerable.1
        obtain ⟨_, bodyWithin, bodyAgree⟩ :=
          bodyIH substitution.lift images.lift imagesPlain.lift lowerable.2
        refine ⟨_, .bind sourceWithin bodyWithin, fun input original agreement => ?_⟩
        rw [Laws.bindContext_apply, Laws.bindContext_apply, sourceAgree input original agreement]
        congr 1
        apply QuasiBorel.Hom.ext
        intro argument
        exact bodyAgree (argument, input) (argument, original)
          (lifted_interpret_agreement substitution images input original agreement argument)
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        rcases SourceLaw.head sourceSource with
          ⟨plainSource, sourceInterpretable, rfl⟩ | impossible
        · rw [inline_returned] at lowerable ⊢
          have codeInterpretable : Interpretable code := sourceInterpretable
          have plainCode : plain code false = true := plainSource
          have substituted : Interpretable (code.subst substitution) :=
            Interpretable.subst codeInterpretable substitution images
          obtain ⟨inlinedLaw, within, agree⟩ :=
            bodyIH (extend (Phrase.thunk (code.subst substitution)) substitution)
              (extend_images (value := Phrase.thunk (code.subst substitution)) substituted
                images)
              (imagesPlain.extend (plain_subst code substitution imagesPlain false plainCode))
              lowerable
          refine ⟨inlinedLaw, within, fun input original agreement => ?_⟩
          have returned :
              QuasiBorel.Hom.comp (Laws.embed .prob (space (.thunk grade ty)))
                  (interpret (Phrase.ret (Phrase.thunk code)) sourceInterpretable) original =
                Laws.unit .sfin _ (interpret (Phrase.thunk code) sourceInterpretable original) := by
            show Laws.embed .prob _
                (interpret (Phrase.ret (Phrase.thunk code)) sourceInterpretable original) = _
            rw [interpret_ret_apply, Laws.embed_unit]
            rfl
          rw [Laws.bindContext_apply, returned, Laws.pure_bind]
          refine agree input _ ?_
          intro ty boundVar
          cases boundVar with
          | head =>
              exact interpret_subst_at code codeInterpretable substitution images substituted
                input original agreement
          | tail boundVar => exact agreement boundVar
        · exact (impossible : False).elim
  | @sumCases context left right result grade scrutinee onLeft onRight leftLaw rightLaw
      plainScrutinee scrutineeInterpretable _ _ leftIH rightIH =>
      intro target substitution images imagesPlain lowerable
      have lowerableCases : Lowerable (Phrase.sumCases (scrutinee.subst substitution)
          (inline onLeft substitution.lift) (inline onRight substitution.lift)) = true := lowerable
      simp only [Lowerable, Bool.and_eq_true] at lowerableCases
      obtain ⟨_, leftWithin, leftAgree⟩ :=
        leftIH substitution.lift images.lift imagesPlain.lift lowerableCases.2.1
      obtain ⟨_, rightWithin, rightAgree⟩ :=
        rightIH substitution.lift images.lift imagesPlain.lift lowerableCases.2.2
      have substituted := interpretable_of_lowered _ lowerableCases.1
      refine ⟨_, .sumCases lowerableCases.1 substituted leftWithin rightWithin,
        fun input original agreement => ?_⟩
      simp only [sumCases_apply]
      rw [interpret_subst_at scrutinee scrutineeInterpretable substitution images substituted
        input original agreement]
      cases interpret scrutinee scrutineeInterpretable original with
      | inl argument =>
          exact leftAgree _ _
            (lifted_interpret_agreement substitution images input original agreement argument)
      | inr argument =>
          exact rightAgree _ _
            (lifted_interpret_agreement substitution images input original agreement argument)
  | @vmap context shape argument result grade values body law plainValues valuesInterpretable _
      bodyIH =>
      intro target substitution images imagesPlain lowerable
      have lowerableMap : Lowerable (Phrase.vmap (values.subst substitution)
          (inline body substitution.lift)) = true := lowerable
      simp only [Lowerable, Bool.and_eq_true] at lowerableMap
      obtain ⟨_, bodyWithin, bodyAgree⟩ :=
        bodyIH substitution.lift images.lift imagesPlain.lift lowerableMap.2
      have substituted := interpretable_of_lowered _ lowerableMap.1
      refine ⟨_, .vmap lowerableMap.1 substituted bodyWithin, fun input original agreement => ?_⟩
      exact vmapValue_congr_at _ _ _ _
        (interpret_subst_at values valuesInterpretable substitution images substituted input
          original agreement)
        fun point => bodyAgree _ _
          (lifted_interpret_agreement substitution images input original agreement point)

/-- An inlinable `recur` is the guarded loop around an inlinable attempt. -/
theorem loop_of_inlinable {context : Ctx} {grade : Grade} {result : Ty}
    (body : Phrase (.thunk grade result :: context) (.code grade result))
    (inlinable : Inlinable (Phrase.recur body) = true) :
    grade = .prob ∧ result.total = true ∧ ∃ attempt : Code context .prob (.sum .unit result),
      Inlinable attempt = true ∧ HEq (Phrase.recur body) (Code.loop attempt) :=
  loop_of_tail Inlinable (fun phrase => inlinable_rename phrase) body
    (by unfold Inlinable at inlinable; exact inlinable)

/-- Every inlinable code has a source law at every budget. -/
@[trust_claim] theorem sourceLaw_of_inlinable (budget : Nat) :
    (size : Nat) → ∀ {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty),
      code.size ≤ size → Inlinable code = true → ∃ law, SourceLaw budget code law
  | 0, _, _, _, code, small, _ => by cases code <;> simp [Phrase.size] at small
  | size + 1, _, _, _, code, small, inlinable => by
      by_cases plainCode : plain code true = true
      · exact ⟨_, .leaf plainCode (interpretable_of_plain code true plainCode)⟩
      cases code with
      | bind source body =>
          simp only [Inlinable, Bool.and_eq_true] at inlinable
          simp only [Phrase.size] at small
          obtain ⟨_, sourceLaw⟩ :=
            sourceLaw_of_inlinable budget size source (by omega) inlinable.1
          obtain ⟨_, bodyLaw⟩ := sourceLaw_of_inlinable budget size body (by omega) inlinable.2
          exact ⟨_, .bind sourceLaw bodyLaw⟩
      | sumCases scrutinee onLeft onRight =>
          simp only [Inlinable, Bool.and_eq_true] at inlinable
          simp only [Phrase.size] at small
          obtain ⟨_, leftLaw⟩ :=
            sourceLaw_of_inlinable budget size onLeft (by omega) inlinable.2.1
          obtain ⟨_, rightLaw⟩ :=
            sourceLaw_of_inlinable budget size onRight (by omega) inlinable.2.2
          exact ⟨_, .sumCases inlinable.1 (interpretable_of_plain scrutinee true inlinable.1)
            leftLaw rightLaw⟩
      | vmap values body =>
          simp only [Inlinable, Bool.and_eq_true] at inlinable
          simp only [Phrase.size] at small
          obtain ⟨_, bodyLaw⟩ := sourceLaw_of_inlinable budget size body (by omega) inlinable.2
          exact ⟨_, .vmap inlinable.1 (interpretable_of_plain values true inlinable.1) bodyLaw⟩
      | recur body =>
          obtain ⟨rfl, total, attempt, attemptInlinable, same⟩ := loop_of_inlinable body inlinable
          rw [eq_of_heq same] at small ⊢
          have bound : attempt.size ≤ size := by
            have := Code.loop_size attempt
            omega
          obtain ⟨_, attemptLaw⟩ :=
            sourceLaw_of_inlinable budget size attempt bound attemptInlinable
          exact ⟨_, .loop attemptLaw total⟩
      | _ => exact absurd inlinable plainCode

/-- The inlining of a program with a source law has that law under the
identity, when it lowers. -/
@[trust_claim] theorem withinLaw_inline_id {budget : Nat} {context : Ctx} {grade : Grade}
    {ty : Ty} {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law)
    (lowerable : Lowerable (inline code Substitution.id) = true) :
    WithinLaw budget (inline code Substitution.id) law := by
  obtain ⟨inlinedLaw, within, agree⟩ :=
    withinLaw_inline sourceLaw Substitution.id (fun _ => trivial) ImagesPlain.id lowerable
  have same : inlinedLaw = law :=
    QuasiBorel.Hom.ext fun input => agree input input fun _ => rfl
  exact same ▸ within

/-! ### The module -/

/-- A closed program that the lowering refuses and `prepare` inlines lowers to
the module of its inlining, whose law is the program's source law. -/
@[trust_claim] theorem lowerWithin_inline_law {budget : Nat} {result : Ty}
    {code : Code [] .prob result}
    {law : QuasiBorel.Hom (environment []) (laws .sfin (space result))}
    (sourceLaw : SourceLaw budget code law) (refused : Lowerable code = false)
    (lowerable : Lowerable (prepare code) = true) :
    lowerWithin budget code = some (moduleOf budget (prepare code)) ∧
      Module.law result (moduleOf budget (prepare code)) = some law := by
  rcases prepare_cases code with same | ⟨_, inlined⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · refine ⟨lowerWithin_prepare budget code lowerable, ?_⟩
    rw [inlined] at lowerable ⊢
    exact (lowerWithin_law (withinLaw_inline_id sourceLaw lowerable)).2

/-- Every closed program that `prepare` inlines, and that the lowering refuses
as written, has a source law at every budget, and lowers to a module with that
law. -/
@[trust_claim] theorem lowerWithin_prepare_law (budget : Nat) {result : Ty}
    {code : Code [] .prob result} (refused : Lowerable code = false)
    (lowerable : Lowerable (prepare code) = true) :
    ∃ law, SourceLaw budget code law ∧
      lowerWithin budget code = some (moduleOf budget (prepare code)) ∧
      Module.law result (moduleOf budget (prepare code)) = some law := by
  rcases prepare_cases code with same | ⟨inlinable, _⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · obtain ⟨law, sourceLaw⟩ :=
      sourceLaw_of_inlinable budget code.size code (Nat.le_refl _) inlinable
    exact ⟨law, sourceLaw, lowerWithin_inline_law sourceLaw refused lowerable⟩

/-- A closed program with no loop that `prepare` inlines lowers to a module
whose law is the program's meaning. -/
@[trust_claim] theorem lowerWithin_inline_meaning {budget : Nat} {result : Ty}
    {code : Code [] .prob result} (plainCode : plain code true = true)
    (interpretable : Interpretable code) (refused : Lowerable code = false)
    (lowerable : Lowerable (prepare code) = true) :
    lowerWithin budget code = some (moduleOf budget (prepare code)) ∧
      Module.law result (moduleOf budget (prepare code)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (interpret code interpretable)) :=
  lowerWithin_inline_law (.leaf plainCode interpretable) refused lowerable

end RePPL.Choir.Thunk
