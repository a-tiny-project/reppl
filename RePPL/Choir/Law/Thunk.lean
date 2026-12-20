module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Thunk.Inline
public import RePPL.Choir.Law.Lowerable
meta import Trust.Claim

@[expose] public section

/-! Source laws for inlined programs on the Safe core.

Plain leaves read their safe meaning, and composite state loops retain their
step law under the lowering's loops. Inlining transports
these source laws to lowered module laws at related environments. The original
step may contain known thunks: its continuation check recovers it before
inlining, without requiring it to be lowerable already.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Thunk

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Space.Types RePPL.Choir.Law RePPL.Choir.Law.Loop RePPL.Choir.Law.Iterate RePPL.Choir.Law.Lowerable RePPL.Choir.Law.StateLoop
open Probability

/-! ### The source law -/

/-- The law a source program's lowering answers for under its loops: the
composed law whose leaves are the flat phrases, read as their meaning. -/
abbrev SourceLaw (budget : Dialect.Loops) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty)
    (law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))) : Prop :=
  ComposedLaw budget (fun phrase => Lower.Thunk.Flat phrase Lower.Thunk.Known.none true) code law

/-- A source law at a return is its leaf: no other constructor ends in a
return. -/
theorem SourceLaw.head {budget : Dialect.Loops} {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) :
    (Lower.Thunk.Flat code Lower.Thunk.Known.none true = true ∧
        ∃ safe : Safe code Probability.Measure.Set.univ,
          law =
            QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (Safe.Meaning.meaning code safe)) ∨
      match code with
      | .ret _ => False
      | _ => True := by
  cases sourceLaw with
  | leaf flatCode safe => exact Or.inl ⟨flatCode, safe, rfl⟩
  | _ => exact Or.inr trivial

/-- An inlinable state body has a step independent of `again`, followed by
its canonical tail. The original step need not already lower. -/
theorem stateBody_of_inlinable {context : Ctx} {state result : Ty} {judgment : Judgment}
    (phrase : Phrase (state :: Code.stateAgain state result :: context) judgment)
    (body : Lower.Thunk.InlinableBody phrase = true) :
    ∃ (grade : Grade) (step : Code (state :: context) grade (.sum state result)),
      Lower.Thunk.Inlinable step = true ∧ HEq phrase (Code.stateBody (Code.stateSource step)) := by
  cases phrase with
  | @bind _ first answer left right source continuation =>
      simp only [Lower.Thunk.inlinableBody_bind, Bool.and_eq_true] at body
      obtain ⟨found, sourceInlinable, tail⟩ := body
      obtain ⟨rfl, typed, same⟩ := stateTail_eq (state := state) (result := result) continuation tail
      cases typed
      obtain rfl := eq_of_heq same
      obtain ⟨step, dropped⟩ := Option.isSome_iff_exists.mp found
      have renamed := Syntax.Binding.PartialRenaming.lift_weaken_of_dropSecond? dropped
      refine ⟨left, step, ?_, ?_⟩
      · rw [← Lower.Thunk.inlinable_rename step (Renaming.lift (Renaming.weaken _)), renamed]
        exact sourceInlinable
      · cases left <;>
          simpa only [Code.stateBody, Code.stateSource, renamed] using (HEq.rfl : HEq
            (Code.stateBody source) (Code.stateBody source))
  | _ => exact absurd body Bool.false_ne_true

/-- The source frame recovers its actual initial state and inlinable step.
Its continuation check supplies the inverse; no lowerability is assumed. -/
theorem stateLoop_of_inlinable {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (inlinable : Lower.Thunk.InlinableLoop phrase = true) :
    ∃ (state result : Ty) (grade : Grade) (initial : Val context state)
      (step : Code (state :: context) grade (.sum state result)),
      judgment = .code .sfin result ∧
        Lower.Fragment.StateFrame initial step = true ∧
        Lower.Thunk.Inlinable step = true ∧
        HEq phrase (Code.stateFix initial step) := by
  cases phrase with
  | @fix _ state result initial body =>
      have shaped : Lower.Thunk.InlinableBody body = true := by
        simp only [Lower.Thunk.inlinableLoop_fix, Bool.and_eq_true] at inlinable
        exact inlinable.2
      obtain ⟨grade, step, stepInlinable, same⟩ := stateBody_of_inlinable body shaped
      cases grade <;> obtain rfl := eq_of_heq same
      all_goals
        have sourceInlinable : Lower.Thunk.Inlinable (Code.stateLoop initial step) = true := inlinable
        have frameAndStep : Lower.Fragment.StateFrame initial step = true ∧ Lower.Thunk.Inlinable step = true := by
          simpa only [Lower.Thunk.inlinable_stateLoop, Bool.and_eq_true] using sourceInlinable
        exact ⟨state, result, _, initial, step, rfl, frameAndStep.1, stepInlinable, HEq.rfl⟩
  | _ => exact absurd inlinable Bool.false_ne_true

/-- When the inlining of a program with a source law lowers, its module
computes that law, at inputs the images agree with. -/
@[trust_claim] theorem withinLaw_inline {budget : Dialect.Loops} {source : Ctx} {grade : Grade} {ty : Ty}
    {code : Code source grade ty}
    {law : QuasiBorel.Hom (environment source) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) :
    ∀ {target : Ctx} (known : Lower.Thunk.Known source) (substitution : Substitution source target)
      (images : ∀ {ty : Ty} (boundVar : Var source ty),
        Safe (substitution boundVar) Probability.Measure.Set.univ),
      Lower.Thunk.ImagesPlain substitution →
        Lower.Thunk.KnownImages known substitution →
        (Lower.Thunk.Inlinable code || Lower.Thunk.Flat code known true) = true →
        Lower.Fragment.Lowerable (Lower.Thunk.inline code substitution) = true →
        ∃ inlinedLaw,
          WithinLaw budget (Lower.Thunk.inline code substitution) inlinedLaw ∧
            ∀ (input : (environment target).Carrier) (original : (environment source).Carrier),
              (∀ {ty : Ty} (boundVar : Var source ty),
                  Safe.Meaning.meaning (substitution boundVar) (images boundVar) input =
                    lookup boundVar original) → inlinedLaw input = law original := by
  induction sourceLaw with
  | leaf flatCode safe =>
      intro target known substitution images imagesPlain knownImages _ lowerable
      have lowered := Lower.Thunk.lowered_of_lowerable_plain _ true lowerable
        (Lower.Thunk.plain_inline _ Lower.Thunk.Known.none substitution imagesPlain
          (Lower.Thunk.KnownImages.none _) true flatCode)
      have inlinedSafe := safe_of_lowered _ lowered
      refine ⟨_, .leaf lowered inlinedSafe, fun input original agreement => ?_⟩
      exact congrArg (Laws.embed _ _).toFun
        (Inline.meaning_inline_at _ Lower.Thunk.Known.none true flatCode safe substitution images
          inlinedSafe input original agreement)
  | foldM =>
      intro target known substitution images imagesPlain knownImages inlinable _
      simp [Lower.Thunk.Inlinable, Lower.Thunk.Flat] at inlinable
  | @stateLoop context state result grade initial step stepLaw frame initSafe _ stepIH =>
      intro target known substitution images imagesPlain knownImages inlinable lowerable
      have notFlat : Lower.Thunk.Flat (Code.stateLoop initial step) known true = false := by
        simp only [Code.stateLoop, Lower.Thunk.Flat]
      have stepInlinable : Lower.Thunk.Inlinable step = true := by
        rw [notFlat, Bool.or_false, Lower.Thunk.inlinable_stateLoop, Bool.and_eq_true] at inlinable
        exact inlinable.2
      rw [Lower.Thunk.inline_stateLoop] at lowerable ⊢
      have transformedFrame := stateFrame_of_lowerable lowerable
      have stepLowerable : Lower.Fragment.Lowerable (Lower.Thunk.inline step substitution.lift) =
          true := by
        rw [Lower.Fragment.lowerable_stateLoop_iff, Bool.and_eq_true] at lowerable
        exact lowerable.2
      obtain ⟨inlinedStepLaw, within, agree⟩ :=
        stepIH Lower.Thunk.Known.none substitution.lift (Inline.images_lift images)
          imagesPlain.lift (Lower.Thunk.KnownImages.none _) (by rw [stepInlinable]; rfl) stepLowerable
      let initialSafe := Safe.subst initial substitution images initSafe
      refine ⟨_, .stateLoop transformedFrame initialSafe within, fun input original agreement => ?_⟩
      change stateLaw inlinedStepLaw budget
          (Safe.Meaning.meaning (initial.subst substitution) initialSafe input, input) =
        stateLaw stepLaw budget (Safe.Meaning.meaning initial initSafe original, original)
      rw [Safe.Meaning.subst_at initial initSafe substitution images initialSafe input original
          agreement]
      exact stateLaw_congr _ _ input original
        (fun current =>
          agree (current, input) (current, original)
            (Inline.lifted_meaning_agreement substitution images input original agreement current))
        budget _
  | lift sourceSource sourceIH =>
      intro target known substitution images imagesPlain knownImages inlinable lowerable
      simp only [Lower.Thunk.Flat, Bool.or_false, Lower.Thunk.inlinable_lift] at inlinable
      have sourceLowerable : Lower.Fragment.Lowerable _ = true := lowerable
      obtain ⟨inlinedLaw, within, agree⟩ :=
        sourceIH Lower.Thunk.Known.none substitution images imagesPlain (Lower.Thunk.KnownImages.none _)
          (by simp [inlinable]) sourceLowerable
      exact ⟨inlinedLaw, .lift within, agree⟩
  | @promote context result code law unfixed =>
      intro target known substitution images imagesPlain knownImages inlinable
      simp only [Lower.Thunk.Flat, Bool.or_false] at inlinable
      obtain ⟨state, result, grade, initial, step, typed, _, _, same⟩ :=
        stateLoop_of_inlinable code inlinable
      obtain rfl := (Judgment.code.inj typed).2
      obtain rfl := eq_of_heq same
      simp [Lower.Fragment.IsFix] at unfixed
  | fail =>
      intro target known substitution images imagesPlain knownImages inlinable
      simp only [Lower.Thunk.Flat, Bool.or_false] at inlinable
      exact absurd inlinable Bool.false_ne_true
  | @bind context first result left right source body sourceLaw bodyLaw sourceSource _
      sourceIH bodyIH =>
      intro target known substitution images imagesPlain knownImages inlinable lowerable
      have split : (Lower.Thunk.Inlinable source = true ∧ Lower.Thunk.Inlinable body = true) ∨
          ∃ mask : Lower.Thunk.Known context,
            Lower.Thunk.KnownImages mask substitution ∧
              Lower.Thunk.Flat (Phrase.bind source body) mask true = true := by
        simp only [Lower.Thunk.inlinable_bind, Bool.or_eq_true, Bool.and_eq_true] at inlinable
        rcases inlinable with (parts | flat) | flat
        · exact Or.inl parts
        · exact Or.inr ⟨Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, flat⟩
        · exact Or.inr ⟨known, knownImages, flat⟩
      by_cases notThunk : Lower.Thunk.returnsThunk source = false
      · rw [Lower.Thunk.inline_bind _ _ _ notThunk] at lowerable ⊢
        simp only [phrase_walk, Bool.and_eq_true] at lowerable
        obtain ⟨sourceMask, sourceImages, sourceInlinable⟩ :
            ∃ mask : Lower.Thunk.Known context, Lower.Thunk.KnownImages mask substitution ∧
              (Lower.Thunk.Inlinable source || Lower.Thunk.Flat source mask true) = true := by
          rcases split with parts | ⟨mask, maskImages, flat⟩
          · exact ⟨Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, by rw [parts.1]; rfl⟩
          · simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flat
            exact ⟨mask, maskImages, by rw [flat.1, Bool.or_true]⟩
        obtain ⟨bodyMask, bodyImages, bodyInlinable⟩ :
            ∃ mask : Lower.Thunk.Known (first :: context), Lower.Thunk.KnownImages mask substitution.lift ∧
              (Lower.Thunk.Inlinable body || Lower.Thunk.Flat body mask true) = true := by
          rcases split with parts | ⟨mask, maskImages, flat⟩
          · exact ⟨Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, by rw [parts.2]; rfl⟩
          · simp only [Lower.Thunk.Flat, Bool.and_eq_true, Lower.Thunk.Known.bind_of_notThunk _ _ notThunk] at flat
            exact ⟨mask.lift, maskImages.lift, by rw [flat.2, Bool.or_true]⟩
        obtain ⟨_, sourceWithin, sourceAgree⟩ :=
          sourceIH sourceMask substitution images imagesPlain sourceImages sourceInlinable
            lowerable.1
        obtain ⟨_, bodyWithin, bodyAgree⟩ :=
          bodyIH bodyMask substitution.lift (Inline.images_lift images) imagesPlain.lift bodyImages
            bodyInlinable lowerable.2
        refine ⟨_, .bind sourceWithin bodyWithin, fun input original agreement => ?_⟩
        rw [Laws.bindContext_apply, Laws.bindContext_apply, sourceAgree input original agreement]
        congr 1
        apply QuasiBorel.Hom.ext
        intro argument
        exact bodyAgree (argument, input) (argument, original)
          (Inline.lifted_meaning_agreement substitution images input original agreement argument)
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          Lower.Thunk.returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        rcases SourceLaw.head sourceSource with
          ⟨plainSource, sourceSafe, rfl⟩ | impossible
        · rw [Lower.Thunk.inline_returned] at lowerable ⊢
          have codeSafe : Safe code Probability.Measure.Set.univ := sourceSafe.ret_value.thunk_body
          have flatCode : Lower.Thunk.Flat code Lower.Thunk.Known.none false = true := by
            simpa only [Lower.Thunk.Flat] using plainSource
          have substituted : Safe (code.subst substitution) Probability.Measure.Set.univ :=
            Safe.subst code substitution images codeSafe
          have inlinedSafe : Safe (Lower.Thunk.inline code substitution)
              Probability.Measure.Set.univ :=
            Inline.inline_safe code Lower.Thunk.Known.none false flatCode substitution _ substituted
          have plainImage : Lower.Thunk.plain (Phrase.thunk (Lower.Thunk.inline code substitution))
                false = true := by
            simp only [Lower.Thunk.plain]
            exact Lower.Thunk.plain_inline code Lower.Thunk.Known.none substitution imagesPlain
              (Lower.Thunk.KnownImages.none _) false flatCode
          obtain ⟨bodyMask, bodyImages, bodyInlinable⟩ :
              ∃ mask : Lower.Thunk.Known (.thunk grade ty :: context),
                Lower.Thunk.KnownImages mask (Substitution.push substitution (Phrase.thunk (Lower.Thunk.inline code substitution))) ∧
                (Lower.Thunk.Inlinable body || Lower.Thunk.Flat body mask true) = true := by
            rcases split with parts | ⟨mask, maskImages, flat⟩
            · exact ⟨Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, by rw [parts.2]; rfl⟩
            · simp only [Lower.Thunk.Flat, Bool.and_eq_true, Lower.Thunk.Known.bind_returned] at flat
              exact ⟨mask.extend, maskImages.extend _, by rw [flat.2, Bool.or_true]⟩
          obtain ⟨inlinedLaw, within, agree⟩ :=
            bodyIH bodyMask (Substitution.push substitution (Phrase.thunk (Lower.Thunk.inline code substitution)))
              (images_push (value := Phrase.thunk (Lower.Thunk.inline code substitution))
                (Safe.thunk inlinedSafe) images)
              (imagesPlain.extend plainImage) bodyImages bodyInlinable lowerable
          refine ⟨inlinedLaw, within, fun input original agreement => ?_⟩
          have returned : QuasiBorel.Hom.comp (Laws.embed .prob (space (.thunk grade ty)))
                (Safe.Meaning.meaning (Phrase.ret (Phrase.thunk code)) sourceSafe) original =
              Laws.unit .sfin _
                (Safe.Meaning.meaning (Phrase.thunk code) sourceSafe.ret_value original) := by
            have read : Safe.Meaning.meaning (Phrase.ret (Phrase.thunk code)) sourceSafe original =
                Laws.unit .prob _
                  (Safe.Meaning.meaning (Phrase.thunk code) sourceSafe.ret_value original) :=
              (Safe.Meaning.meaning_apply _ sourceSafe _).trans
                ((Safe.ret_apply _ sourceSafe _).trans (congrArg (Laws.unit .prob _).toFun
                  (Safe.Meaning.meaning_apply _ sourceSafe.ret_value _).symm))
            show Laws.embed .prob _
                (Safe.Meaning.meaning (Phrase.ret (Phrase.thunk code)) sourceSafe original) = _
            rw [read, Laws.embed_unit]
            rfl
          rw [Laws.bindContext_apply, returned, Laws.pure_bind]
          refine agree input _ ?_
          intro ty boundVar
          cases boundVar with
          | head =>
              show Safe.Meaning.meaning (Phrase.thunk (Lower.Thunk.inline code substitution)) _
                  input = Safe.Meaning.meaning (Phrase.thunk code) sourceSafe.ret_value original
              exact (Safe.Values.thunk_apply _ _ inlinedSafe input).trans
                ((Inline.meaning_inline_at code Lower.Thunk.Known.none false flatCode codeSafe
                    substitution images inlinedSafe input original agreement).trans
                  (Safe.Values.thunk_apply _ _ codeSafe original).symm)
          | tail boundVar => exact agreement boundVar
        · exact (impossible : False).elim
  | @sumCases context left right result grade scrutinee onLeft onRight leftLaw rightLaw
      plainScrutinee scrutineeSafe _ _ leftIH rightIH =>
      intro target known substitution images imagesPlain knownImages inlinable lowerable
      have lowerableCases : Lower.Fragment.Lowerable (Phrase.sumCases (scrutinee.subst substitution)
            (Lower.Thunk.inline onLeft substitution.lift)
            (Lower.Thunk.inline onRight substitution.lift)) = true := lowerable
      simp only [phrase_walk, Bool.and_eq_true] at lowerableCases
      obtain ⟨mask, maskImages, leftInlinable, rightInlinable⟩ :
          ∃ mask : Lower.Thunk.Known (left :: context), Lower.Thunk.KnownImages mask substitution.lift ∧
            (Lower.Thunk.Inlinable onLeft || Lower.Thunk.Flat onLeft mask true) = true ∧
            ∃ rightMask : Lower.Thunk.Known (right :: context), Lower.Thunk.KnownImages rightMask substitution.lift ∧
              (Lower.Thunk.Inlinable onRight || Lower.Thunk.Flat onRight rightMask true) = true := by
        simp only [Lower.Thunk.inlinable_sumCases, Lower.Thunk.Flat, Bool.or_eq_true, Bool.and_eq_true] at inlinable
        rcases inlinable with parts | parts
        · exact ⟨Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, by rw [parts.2.1]; rfl,
            Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, by rw [parts.2.2]; rfl⟩
        · exact ⟨known.lift, knownImages.lift, by rw [parts.2.1, Bool.or_true],
            known.lift, knownImages.lift, by rw [parts.2.2, Bool.or_true]⟩
      obtain ⟨rightMask, rightImages, rightInlinable⟩ := rightInlinable
      obtain ⟨_, leftWithin, leftAgree⟩ :=
        leftIH mask substitution.lift (Inline.images_lift images) imagesPlain.lift maskImages
          leftInlinable lowerableCases.2.1
      obtain ⟨_, rightWithin, rightAgree⟩ :=
        rightIH rightMask substitution.lift (Inline.images_lift images) imagesPlain.lift rightImages
          rightInlinable lowerableCases.2.2
      have substituted := safe_of_lowered _ lowerableCases.1
      refine ⟨_, .sumCases lowerableCases.1 substituted leftWithin rightWithin,
        fun input original agreement => ?_⟩
      simp only [sumCases_apply]
      rw [Safe.Meaning.subst_at scrutinee scrutineeSafe substitution images substituted input
          original agreement]
      cases Safe.Meaning.meaning scrutinee scrutineeSafe original with
      | inl argument =>
          exact leftAgree _ _
            (Inline.lifted_meaning_agreement substitution images input original agreement argument)
      | inr argument =>
          exact rightAgree _ _
            (Inline.lifted_meaning_agreement substitution images input original agreement argument)
  | @vmap context shape argument result grade values body law plainValues valuesSafe _
      bodyIH =>
      intro target known substitution images imagesPlain knownImages inlinable lowerable
      have lowerableMap : Lower.Fragment.Lowerable
            (Phrase.vmap (values.subst substitution) (Lower.Thunk.inline body substitution.lift)) =
          true := lowerable
      simp only [phrase_walk, Bool.and_eq_true] at lowerableMap
      obtain ⟨mask, maskImages, bodyInlinable⟩ :
          ∃ mask : Lower.Thunk.Known (argument :: context), Lower.Thunk.KnownImages mask substitution.lift ∧
            (Lower.Thunk.Inlinable body || Lower.Thunk.Flat body mask true) = true := by
        simp only [Lower.Thunk.inlinable_vmap, Lower.Thunk.Flat, Bool.or_eq_true, Bool.and_eq_true] at inlinable
        rcases inlinable with parts | parts
        · exact ⟨Lower.Thunk.Known.none, Lower.Thunk.KnownImages.none _, by rw [parts.2]; rfl⟩
        · exact ⟨known.lift, knownImages.lift, by rw [parts.2, Bool.or_true]⟩
      obtain ⟨_, bodyWithin, bodyAgree⟩ :=
        bodyIH mask substitution.lift (Inline.images_lift images) imagesPlain.lift maskImages
          bodyInlinable lowerableMap.2
      have substituted := safe_of_lowered _ lowerableMap.1
      refine ⟨_, .vmap lowerableMap.1 substituted bodyWithin, fun input original agreement => ?_⟩
      exact vmapValue_congr_at _ _ _ _
        (Safe.Meaning.subst_at values valuesSafe substitution images substituted input original
          agreement)
        fun point =>
          bodyAgree _ _
            (Inline.lifted_meaning_agreement substitution images input original agreement point)

/-- Every inlinable code has a source law at every budget. -/
@[trust_claim] theorem sourceLaw_of_inlinable (budget : Dialect.Loops) :
    (size : Nat) →
      ∀ {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty),
        code.size ≤ size → Lower.Thunk.Inlinable code = true → ∃ law, SourceLaw budget code law
  | 0, _, _, _, code, small, _ => by cases code <;> simp [Phrase.size] at small
  | size + 1, _, _, _, code, small, inlinable => by
      by_cases flatCode : Lower.Thunk.Flat code Lower.Thunk.Known.none true = true
      · exact ⟨_,
          .leaf flatCode
            (Inline.safe_of_flat code Lower.Thunk.Known.none true flatCode
              Probability.Measure.Set.univ)⟩
      cases code with
      | bind source body =>
          have notFlat := Bool.eq_false_iff.mpr flatCode
          simp only [Lower.Thunk.inlinable_bind, notFlat, Bool.or_false,
            Bool.and_eq_true] at inlinable
          simp only [Phrase.size] at small
          obtain ⟨_, sourceLaw⟩ :=
            sourceLaw_of_inlinable budget size source (by omega) inlinable.1
          obtain ⟨_, bodyLaw⟩ := sourceLaw_of_inlinable budget size body (by omega) inlinable.2
          exact ⟨_, .bind sourceLaw bodyLaw⟩
      | sumCases scrutinee onLeft onRight =>
          simp only [Lower.Thunk.inlinable_sumCases, Bool.and_eq_true] at inlinable
          simp only [Phrase.size] at small
          obtain ⟨_, leftLaw⟩ :=
            sourceLaw_of_inlinable budget size onLeft (by omega) inlinable.2.1
          obtain ⟨_, rightLaw⟩ :=
            sourceLaw_of_inlinable budget size onRight (by omega) inlinable.2.2
          exact ⟨_,
            .sumCases (Lower.Thunk.flat_of_plain _ _ _ inlinable.1)
              (Inline.safe_of_plain scrutinee true inlinable.1 Probability.Measure.Set.univ) leftLaw
              rightLaw⟩
      | vmap values body =>
          simp only [Lower.Thunk.inlinable_vmap, Bool.and_eq_true] at inlinable
          simp only [Phrase.size] at small
          obtain ⟨_, bodyLaw⟩ := sourceLaw_of_inlinable budget size body (by omega) inlinable.2
          exact ⟨_,
            .vmap (Lower.Thunk.flat_of_plain _ _ _ inlinable.1)
              (Inline.safe_of_plain values true inlinable.1 Probability.Measure.Set.univ) bodyLaw⟩
      | lift code =>
          have codeInlinable : Lower.Thunk.Inlinable code = true := inlinable
          obtain ⟨law, sourceLaw⟩ :=
            sourceLaw_of_inlinable budget size code (by simp only [Phrase.size] at small; omega)
              codeInlinable
          exact ⟨law, .lift sourceLaw⟩
      | promote code =>
          obtain ⟨state, result, stepGrade, initial, step, typed, frame, stepInlinable, same⟩ :=
            stateLoop_of_inlinable code inlinable
          obtain rfl := (Judgment.code.inj typed).2
          obtain rfl := eq_of_heq same
          change (Code.stateLoop initial step).size ≤ size + 1 at small
          change ∃ law, SourceLaw budget (Code.stateLoop initial step) law
          have bound : step.size ≤ size := by
            have := Code.stateLoop_size initial step
            omega
          obtain ⟨law, stepLaw⟩ :=
            sourceLaw_of_inlinable budget size step bound stepInlinable
          have initialLowered : initial.lowered = true := by
            simp only [Lower.Fragment.StateFrame, Lower.Fragment.StateLayout,
              Lower.Fragment.StateLayoutAt, Bool.and_eq_true] at frame
            exact frame.1
          exact ⟨_, .stateLoop frame (safe_of_lowered initial initialLowered) stepLaw⟩
      | _ => exact absurd inlinable flatCode

/-- The inlining of a program with a source law has that law under the
identity, when it lowers. -/
@[trust_claim] theorem withinLaw_inline_id {budget : Dialect.Loops} {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) (inlinable : Lower.Thunk.Inlinable code = true)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.inline code Substitution.id) = true) :
    WithinLaw budget (Lower.Thunk.inline code Substitution.id) law := by
  obtain ⟨inlinedLaw, within, agree⟩ :=
    withinLaw_inline sourceLaw Lower.Thunk.Known.none Substitution.id (fun _ => Safe.var _)
      Lower.Thunk.ImagesPlain.id (Lower.Thunk.KnownImages.none _) (by rw [inlinable]; rfl) lowerable
  have same : inlinedLaw = law := QuasiBorel.Hom.ext fun input =>
    agree input input fun boundVar => Safe.Values.var_apply boundVar _ input
  exact same ▸ within

/-! ### Composed codes -/

/-- On lowerable code, a source law is a law at the budget: a plain lowerable
leaf holds no loop, so it is lowered. -/
theorem SourceLaw.within {budget : Dialect.Loops} {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) :
    Lower.Fragment.Lowerable code = true → WithinLaw budget code law := by
  induction sourceLaw with
  | leaf flatCode safe =>
      intro lowerable
      exact .leaf
        (Lower.Thunk.lowered_of_lowerable_flat _ Lower.Thunk.Known.none true lowerable flatCode)
        safe
  | bind _ _ sourceIH bodyIH =>
      intro lowerable
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      exact .bind (sourceIH lowerable.1) (bodyIH lowerable.2)
  | sumCases _ safe _ _ leftIH rightIH =>
      intro lowerable
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      exact .sumCases lowerable.1 safe (leftIH lowerable.2.1) (rightIH lowerable.2.2)
  | vmap _ safe _ bodyIH =>
      intro lowerable
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      exact .vmap lowerable.1 safe (bodyIH lowerable.2)
  | foldM total _ safe _ _ initialIH stepIH =>
      intro lowerable
      obtain ⟨_, _, initialLowerable, stepLowerable, rowsLowered⟩ :=
        Lower.Fragment.lowerable_foldM lowerable
      exact .foldM total rowsLowered safe (initialIH initialLowerable) (stepIH stepLowerable)
  | stateLoop frame initSafe _ stepIH =>
      intro lowerable
      rw [Lower.Fragment.lowerable_stateLoop_iff, Bool.and_eq_true] at lowerable
      exact .stateLoop frame initSafe (stepIH lowerable.2)
  | lift _ codeIH =>
      intro lowerable
      exact .lift (codeIH (by simpa only [phrase_walk] using lowerable))
  | promote unfixed _ codeIH =>
      intro lowerable
      rcases Lower.Fragment.lowerable_promote lowerable with ⟨fixed, _⟩ | ⟨_, bodyLowerable⟩
      · rw [unfixed] at fixed
        cases fixed
      · exact .promote unfixed (codeIH bodyLowerable)
  | fail => intro _; exact .fail

private theorem sourceLaw_of_eq {budget : Dialect.Loops} {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law other : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (sourceLaw : SourceLaw budget code law) (same : law = other) : SourceLaw budget code other :=
  same ▸ sourceLaw

/-- At a code, a composed phrase has a source law that agrees, at each point of
each region where the phrase is safe, with its meaning there read as an
s-finite law. -/
private abbrev RegionLaw (budget : Dialect.Loops) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  match judgment, phrase with
  | .code grade ty, code =>
      Dialect.Region.Composed code = true →
        ∃ law,
          SourceLaw budget code law ∧
            ∀ (region : Safe.Region context) (safe : Safe code region) point,
              law point.val = Laws.embed grade (space ty) (Safe.meaningOn code region safe point)
  | _, _ => True

private theorem regionLaw (budget : Dialect.Loops) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : RegionLaw budget phrase := by
  induction phrase with
  | lift body bodyIH =>
      intro composed
      rw [Dialect.Region.composed_lift] at composed
      obtain ⟨law, sourceLaw, agrees⟩ := bodyIH composed
      exact ⟨law, .lift sourceLaw,
        fun region safe point =>
          (agrees region safe.lift_body point).trans (Safe.lift_apply body safe point).symm⟩
  | promote body bodyIH =>
      intro composed
      rw [Dialect.Region.composed_promote] at composed
      obtain ⟨law, sourceLaw, agrees⟩ := bodyIH composed
      exact ⟨law, .promote (Dialect.Region.composed_unfixed body composed) sourceLaw,
        fun region safe point =>
          (agrees region safe.promote_body point).trans
            (Safe.promoteOn_apply body safe safe.promote_body point).symm⟩
  | fail =>
      intro _
      exact ⟨_, .fail, fun _ safe point => (Safe.failOn_apply safe point).symm⟩
  | bind source body sourceIH bodyIH =>
      intro composed
      rw [Dialect.Region.composed_bind, Bool.and_eq_true] at composed
      obtain ⟨sourceLaw, sourceComposed, sourceAgrees⟩ := sourceIH composed.1
      obtain ⟨bodyLaw, bodyComposed, bodyAgrees⟩ := bodyIH composed.2
      refine ⟨_, .bind sourceComposed bodyComposed, fun region safe point => ?_⟩
      obtain ⟨sourceSafe, continuation, measurable, bodySafe, mass⟩ :=
        Safe.bind_safe_witness safe
      -- The source puts no mass off the continuation's region, where the body's
      -- law reads the body's meaning, so the bind reads the body's law there.
      rw [Laws.bindContext_apply]
      refine Eq.trans ?_
        (Safe.Meaning.bind_glue source body safe sourceSafe measurable bodySafe mass point).symm
      refine Eq.trans ?_
        (QuasiBorel.SFinite.glue_completion _ measurable _
          (QuasiBorel.Hom.comp bodyLaw region.bindPair) ?_ (mass point)).symm
      · rw [QuasiBorel.SFinite.bindContext_apply]
        exact congrArg (fun law => QuasiBorel.SFinite.bind law _)
          (sourceAgrees region sourceSafe point)
      · intro pair member
        exact bodyAgrees continuation bodySafe (region.bindMap continuation ⟨pair, member⟩)
  | sumCases scrutinee first second _ firstIH secondIH =>
      intro composed
      rw [Dialect.Region.composed_sumCases, Bool.and_eq_true, Bool.and_eq_true] at composed
      have scrutineeSafe := Inline.safe_of_plain scrutinee true composed.1 Measure.Set.univ
      obtain ⟨leftLaw, leftComposed, leftAgrees⟩ := firstIH composed.2.1
      obtain ⟨rightLaw, rightComposed, rightAgrees⟩ := secondIH composed.2.2
      refine ⟨_,
        .sumCases (Lower.Thunk.flat_of_plain _ _ _ composed.1) scrutineeSafe leftComposed
          rightComposed,
        fun region safe point => ?_⟩
      rw [sumCases_apply,
        ← Safe.Meaning.meaningOn_eq_meaning scrutinee scrutineeSafe safe.sumCases_scrutinee point]
      cases tagged : Safe.meaningOn scrutinee region safe.sumCases_scrutinee point with
      | inl value =>
          rw [Safe.Region.sumCasesOn_left scrutinee first second safe _ safe.sumCases_first point
              tagged]
          exact leftAgrees _ safe.sumCases_first ⟨(value, point.val), point.property, tagged⟩
      | inr value =>
          rw [Safe.Region.sumCasesOn_right scrutinee first second safe _ safe.sumCases_second point
              tagged]
          exact rightAgrees _ safe.sumCases_second ⟨(value, point.val), point.property, tagged⟩
  | @vmap _ shape argument result _ values body _ bodyIH =>
      intro composed
      rw [Dialect.Region.composed_vmap, Bool.and_eq_true] at composed
      have valuesSafe := Inline.safe_of_plain values true composed.1 Measure.Set.univ
      obtain ⟨law, sourceLaw, agrees⟩ := bodyIH composed.2
      refine ⟨_, .vmap (Lower.Thunk.flat_of_plain _ _ _ composed.1) valuesSafe sourceLaw,
        fun region safe point => ?_⟩
      have entries := Safe.Meaning.meaningOn_eq_meaning values valuesSafe safe.vmap_values point
      rw [vmapValue_apply, Safe.vmapOn_apply values body safe point, Laws.embed_map,
        Laws.embed_product]
      exact congrArg (QuasiBorel.SFinite.map (ofEntries shape result)).toFun
        (Laws.product_congr_at .sfin shape _ _ fun index =>
          (congrArg
              (fun tensor : (space (.tensor shape argument)).Carrier =>
                law
                  (QuasiBorel.Space.evaluate (space (.index shape)) (space argument)
                      (tensor, index),
                    point.val))
              entries.symm).trans
            (agrees _ safe.vmap_body (region.laneMap _ index point)))
  | _ =>
      first
        | exact trivial
        | (intro composed
           have plainCode := (Dialect.Region.composed_leaf (by rfl) composed).resolve_right
             Bool.false_ne_true
           have safe := Inline.safe_of_plain _ true plainCode Measure.Set.univ
           exact ⟨_, .leaf (Lower.Thunk.flat_of_plain _ Lower.Thunk.Known.none true plainCode) safe,
             fun _ regionSafe point =>
             (congrArg (Laws.embed _ _).toFun
               (Safe.Meaning.meaningOn_eq_meaning _ safe regionSafe point)).symm⟩)

/-- A composed code has a source law that agrees, on every region where the
code is safe, with its meaning there. A `promote` under a binder is safe only
on the binder's support, and a bind reads its body there alone: the source
puts no mass off it. -/
theorem composed_sourceLaw (budget : Dialect.Loops) {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (composed : Dialect.Region.Composed code = true) :
    ∃ law,
      SourceLaw budget code law ∧
        ∀ (region : Safe.Region context) (safe : Safe code region) point,
          law point.val = Laws.embed grade (space ty) (Safe.meaningOn code region safe point) :=
  regionLaw budget code composed

/-- A composed code safe everywhere has its meaning, read as an s-finite law,
as its source law. -/
theorem sourceLaw_of_composed (budget : Dialect.Loops) {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (composed : Dialect.Region.Composed code = true)
    (safe : Safe code Measure.Set.univ) :
    SourceLaw budget code
      (QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (Safe.Meaning.meaning code safe)) := by
  obtain ⟨law, sourceLaw, agrees⟩ := composed_sourceLaw budget composed
  exact sourceLaw_of_eq sourceLaw
    (QuasiBorel.Hom.ext fun input =>
      (agrees Measure.Set.univ safe ⟨input, trivial⟩).trans (congrArg
        (Laws.embed grade (space ty)).toFun
        (Safe.Meaning.meaningOn_eq_meaning code safe safe ⟨input, trivial⟩)))

/-! ### The module -/

/-- A closed program that the lowering refuses and `prepare` inlines lowers to
the module of its inlining, whose law is the program's source law. -/
@[trust_claim] theorem lowerWithin_inline_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {budget : Dialect.Loops} {result : Ty} {code : Code [] .prob result}
    {law : QuasiBorel.Hom (environment []) (laws .sfin (space result))}
    (sourceLaw : SourceLaw budget code law) (refused : Lower.Fragment.Lowerable code = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    Lower.lowerWithin budget code = some (Lower.moduleOf budget (Lower.Thunk.prepare code)) ∧
      Dialect.Module.law result (Lower.moduleOf budget (Lower.Thunk.prepare code)) = some law := by
  rcases Lower.Thunk.prepare_cases code with same | ⟨inlinable, inlined⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · refine ⟨Lower.Wellformed.lowerWithin_prepare budget code lowerable, ?_⟩
    rw [inlined] at lowerable ⊢
    exact (lowerWithin_law (withinLaw_inline_id sourceLaw inlinable lowerable)).2

/-- Every closed program that `prepare` inlines, and that the lowering refuses
as written, has a source law at every budget, and lowers to a module with that
law. -/
@[trust_claim] theorem lowerWithin_prepare_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    (budget : Dialect.Loops) {result : Ty} {code : Code [] .prob result}
    (refused : Lower.Fragment.Lowerable code = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    ∃ law,
      SourceLaw budget code law ∧
        Lower.lowerWithin budget code = some (Lower.moduleOf budget (Lower.Thunk.prepare code)) ∧
        Dialect.Module.law result (Lower.moduleOf budget (Lower.Thunk.prepare code)) =
          some law := by
  rcases Lower.Thunk.prepare_cases code with same | ⟨inlinable, _⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · obtain ⟨law, sourceLaw⟩ :=
      sourceLaw_of_inlinable budget code.size code (Nat.le_refl _) inlinable
    exact ⟨law, sourceLaw, lowerWithin_inline_law sourceLaw refused lowerable⟩

/-- A closed program with no loop that `prepare` inlines lowers to a module
whose law is the program's meaning.

`plainCode` requires the fragment recognized by the thunk-inlining
analysis, which excludes state loops and normalization. `safe` justifies
the source probability meaning everywhere. `refused` says direct lowering rejects the original program,
while `lowerable` says it accepts the program produced by `prepare`, which
inlines known suspended computations. The registered `Fusions` also require
law-preservation evidence through `Fusions.Lawful`.

The conclusion gives both successful lowering to the prepared module and
successful construction of its independent law. That law equals the source
meaning embedded into s-finite laws by `Laws.embed`. The result holds for
any loop budget because this fragment contains no state loop. Native
execution and finite-precision operations have separate obligations. -/
@[trust_claim] theorem lowerWithin_inline_meaning [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] {budget : Dialect.Loops} {result : Ty} {code : Code [] .prob result}
    (plainCode : Lower.Thunk.plain code true = true) (safe : Safe code Probability.Measure.Set.univ)
    (refused : Lower.Fragment.Lowerable code = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    Lower.lowerWithin budget code = some (Lower.moduleOf budget (Lower.Thunk.prepare code)) ∧
      Dialect.Module.law result (Lower.moduleOf budget (Lower.Thunk.prepare code)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (Safe.Meaning.meaning code safe)) :=
  lowerWithin_inline_law
    (.leaf (Lower.Thunk.flat_of_plain _ Lower.Thunk.Known.none true plainCode) safe) refused
    lowerable

end RePPL.Choir.Law.Thunk
