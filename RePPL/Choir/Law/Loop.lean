module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Iterate
public import RePPL.Choir.Law.StateLoop
public import RePPL.Choir.Law.Sound
public import RePPL.Ch.Surface.Derived.Retry
meta import Trust.Claim

@[expose] public section

/-! A lowered module's law under its loops.

A state loop lowers to one `church.state_loop` around its step's region, and the
law layer reads it under the lowering's loops (`RePPL.Choir.Law.stateLaw`):
within a bound, the answered part of that many runs of its step's law, and
exact, every run until it answers. `ComposedLaw` composes a law from its leaves'
meanings on the Safe core, read as s-finite laws, with sequencing, a code case,
and a map composing those laws as the meaning composes its own, and a state
loop its step's law under the loops.
`WithinLaw` is its instance at lowered leaves, the law a lowerable code's module
computes, and `Thunk.SourceLaw` its instance at plain leaves. `lowerWithin_law`
says a closed module has its `WithinLaw`. On lowered code that law is the
meaning itself (`WithinLaw.eq_meaning`). A retry is the state loop at the unit
state, and it has the accepted part of `budget` attempts of its attempt's law
(`withinLaw_unitRetry`, `RePPL.Choir.Law.accepted`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Loop

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Types
open Probability Probability.Discrete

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

/-- At the unit state, the answered part of an attempt that ignores the state
is the accepted part of that attempt. -/
theorem stateAccepted_unit {context : Ctx} {ty : Ty}
    (attempt : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty))))
    (current : (space .unit).Carrier) (point : (environment context).Carrier) :
    (count : Nat) →
      stateAccepted (QuasiBorel.Hom.comp attempt (QuasiBorel.Space.second _ _)) count
          (current, point) = accepted attempt count point
  | 0 => rfl
  | count + 1 => by
      simp only [stateAccepted, accepted]
      rw [Laws.bindContext_apply, Laws.bindContext_apply]
      refine congrArg (QuasiBorel.SFinite.bind (attempt point))
        (QuasiBorel.Hom.ext fun outcome => ?_)
      cases outcome with
      | inl next =>
          rw [StateLoop.stateKernel_inl, retryKernel_inl]
          exact stateAccepted_unit attempt next point count
      | inr value => rw [StateLoop.stateKernel_inr, retryKernel_inr]

section Within

variable {budget : Dialect.Loops}

/-- A lift lowers to its code's operations, so it delivers its code's law. -/
theorem codeLawful_lift [Lower.Fusion.Fusions] {context : Ctx} {ty : Ty}
    {code : Code context .prob ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (codeLawful : Sound.CodeLawful budget code law) :
    Sound.CodeLawful budget (Phrase.lift code) law := by
  intro scope next slots placed lowerable found below
  simp only [choir_emit]
  exact codeLawful scope next slots placed
    (by simpa only [Lower.Fragment.Lowerable] using lowerable) found below

/-- A promote that is not a state loop lowers to its code's operations, so it
delivers its code's law. -/
theorem codeLawful_promote [Lower.Fusion.Fusions] {context : Ctx} {ty : Ty}
    {code : Code context .sfin ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (unfixed : Lower.Fragment.IsFix code = false) (codeLawful : Sound.CodeLawful budget code law) :
    Sound.CodeLawful budget (Phrase.promote code) law := by
  intro scope next slots placed lowerable found below
  have codeLowerable : Lower.Fragment.Lowerable code = true := by
    rcases Lower.Fragment.lowerable_promote lowerable with ⟨fixed, _⟩ | ⟨_, codeLowerable⟩
    · simp [unfixed] at fixed
    · exact codeLowerable
  simp only [Lower.emit_promote, unfixed, Bool.false_eq_true, ite_false]
  exact codeLawful scope next slots placed codeLowerable found below

/-- `fail` lowers to one operation whose law is the zero law. -/
theorem codeLawful_fail [Lower.Fusion.Fusions] {context : Ctx} {ty : Ty} :
    Sound.CodeLawful budget (Phrase.fail : Code context .sfin ty) (rejected context ty) := by
  intro scope next slots placed _ _ _
  simp only [choir_emit]
  refine Sound.finishCode (Sound.Extends.nil slots next) (fun _ member => nomatch member) next rfl
    (.mk .fail [] ty [] []) (next + 1)
    (by simp [Dialect.Op.levels, Dialect.Region.levelsOf]) (rejected (Law.context slots) ty)
    (by rw [opLaw.eq_def]) ?_
  apply QuasiBorel.Hom.ext
  intro _
  rfl

end Within

/-! ### The law under the loops -/

/-- The law a code's module computes under its loops, given which phrases
are leaves: a leaf's meaning, read as an s-finite law. Sequencing, a code case,
and a map compose those laws as the meaning composes its own, and a case's
scrutinee and a map's values are safe phrases read through their meanings. A
fold binds its initial law against the fold of its step's law over its list and
adds no bound of its own,
and a state loop with its native frame (`StateFrame`) has its step's law under
the loops. A lift, and a certified
promote that is not a state loop, carry their code's law, and `fail` has the
zero law. -/
inductive ComposedLaw (budget : Dialect.Loops)
    (leaf : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool) :
    {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → QuasiBorel.Hom (environment context) (laws .sfin (space ty)) →
    Prop where
  | leaf {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
      (accepted : leaf code = true) (safe : Safe code Probability.Measure.Set.univ) :
      ComposedLaw budget leaf code
        (QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (meaning code safe))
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
      (accepted : leaf scrutinee = true) (safe : Safe scrutinee Probability.Measure.Set.univ) :
      ComposedLaw budget leaf onLeft leftLaw → ComposedLaw budget leaf onRight rightLaw →
      ComposedLaw budget leaf (Code.sumCases scrutinee onLeft onRight)
        (sumCases (meaning scrutinee safe) leftLaw rightLaw)
  | vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
      {values : context ⊢ argument^shape} {body : Code (argument :: context) grade result}
      {law : QuasiBorel.Hom (environment (argument :: context)) (laws .sfin (space result))}
      (accepted : leaf values = true) (safe : Safe values Probability.Measure.Set.univ) :
      ComposedLaw budget leaf body law →
      ComposedLaw budget leaf (Code.vmap values body)
        (vmapValue (meaning values safe) law)
  | foldM {context : Ctx} {element state : Ty} {grade : Grade} {initial : Code context grade state}
      {step : Code (element :: state :: context) grade state} {rows : Val context (.list element)}
      {initialLaw : QuasiBorel.Hom (environment context) (laws .sfin (space state))}
      {stepLaw : QuasiBorel.Hom (environment (element :: state :: context)) (laws .sfin (space state))}
      (total : element.total = true ∧ state.total = true) (accepted : leaf rows = true)
      (safe : Safe rows Probability.Measure.Set.univ) :
      ComposedLaw budget leaf initial initialLaw → ComposedLaw budget leaf step stepLaw →
      ComposedLaw budget leaf (Phrase.foldM initial step rows)
        (Iterate.foldMLaw (meaning rows safe) initialLaw stepLaw)
  | stateLoop {context : Ctx} {state result : Ty} {grade : Grade} {init : Val context state}
      {step : Code (state :: context) grade (.sum state result)}
      {stepLaw : QuasiBorel.Hom (environment (state :: context))
        (laws .sfin (space (.sum state result)))}
      (frame : Lower.Fragment.StateFrame init step = true)
      (initSafe : Safe init Probability.Measure.Set.univ) :
      ComposedLaw budget leaf step stepLaw →
      ComposedLaw budget leaf (Code.stateLoop init step)
        (QuasiBorel.Hom.comp (stateLaw stepLaw budget)
          (QuasiBorel.Space.pair (meaning init initSafe) (QuasiBorel.Hom.identity _)))
  | lift {context : Ctx} {ty : Ty} {code : Code context .prob ty}
      {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))} :
      ComposedLaw budget leaf code law → ComposedLaw budget leaf (Phrase.lift code) law
  | promote {context : Ctx} {ty : Ty} {code : Code context .sfin ty}
      {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
      (unfixed : Lower.Fragment.IsFix code = false) :
      ComposedLaw budget leaf code law → ComposedLaw budget leaf (Phrase.promote code) law
  | fail {context : Ctx} {ty : Ty} :
      ComposedLaw budget leaf (Phrase.fail : Code context .sfin ty) (rejected context ty)

/-- The law a lowerable code's module computes under its loops: the composed
law whose leaves are the lowered phrases. -/
abbrev WithinLaw (budget : Dialect.Loops) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty)
    (law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))) : Prop :=
  ComposedLaw budget Phrase.lowered code law

section Within

variable {budget : Dialect.Loops}

/-- A lowerable state loop has its native frame. -/
theorem stateFrame_of_lowerable {context : Ctx} {state result : Ty} {grade : Grade}
    {init : Val context state} {step : Code (state :: context) grade (.sum state result)}
    (lowerable : Lower.Fragment.Lowerable (Code.stateLoop init step) = true) :
    Lower.Fragment.StateFrame init step = true := by
  rw [Lower.Fragment.lowerable_stateLoop_iff, Bool.and_eq_true] at lowerable
  exact lowerable.1

/-- Every code with a law under its loops lowers. -/
theorem WithinLaw.lowerable {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) : Lower.Fragment.Lowerable code = true := by
  induction within with
  | leaf lowered _ => exact Lower.Fragment.lowerable_of_lowered _ lowered
  | bind _ _ source body => simp [Lower.Fragment.Lowerable, source, body]
  | sumCases lowered _ _ _ left right => simp [Lower.Fragment.Lowerable, lowered, left, right]
  | vmap lowered _ _ body => simp [Lower.Fragment.Lowerable, lowered, body]
  | foldM total accepted _ _ _ initial step =>
      simp [Lower.Fragment.Lowerable, total.1, total.2, accepted, initial, step]
  | stateLoop frame _ _ step =>
      simp only [Lower.Fragment.lowerable_stateLoop_iff, frame, step, Bool.and_self]
  | lift _ code => simpa only [Lower.Fragment.Lowerable] using code
  | promote unfixed _ code => simp [Lower.Fragment.Lowerable, code]
  | fail => rfl

/-- A law under the loops is the meaning of a lowered code, or comes from a
constructor that no return matches. -/
theorem WithinLaw.head {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) :
    (code.lowered = true ∧
        ∃ safe : Safe code Probability.Measure.Set.univ,
          law = QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (meaning code safe)) ∨
      match code with
      | .ret _ => False
      | _ => True := by
  cases within with
  | leaf lowered safe => exact Or.inl ⟨lowered, safe, rfl⟩
  | _ => exact Or.inr trivial

/-- On lowered code, the law under the loops is the meaning, read as an s-finite
law. -/
theorem WithinLaw.eq_meaning {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) :
    code.lowered = true →
      ∀ safe : Safe code Probability.Measure.Set.univ,
        law = QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (meaning code safe) := by
  induction within with
  | leaf => intro _ _; rfl
  | @bind _ _ _ _ _ source body _ _ _ _ sourceIH bodyIH =>
      intro lowered safe
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      have sourceSafe := Iterate.safe_of_lowered source lowered.1
      have bodySafe := Iterate.safe_of_lowered body lowered.2
      rw [sourceIH lowered.1 sourceSafe, bodyIH lowered.2 bodySafe]
      exact Sound.embed_interpret_bind source body safe sourceSafe bodySafe
  | @sumCases _ _ _ _ _ scrutinee onLeft onRight _ _ _ _ _ _ leftIH rightIH =>
      intro lowered safe
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      have leftSafe := Iterate.safe_of_lowered onLeft lowered.2.1
      have rightSafe := Iterate.safe_of_lowered onRight lowered.2.2
      rw [leftIH lowered.2.1 leftSafe, rightIH lowered.2.2 rightSafe]
      exact Sound.embed_interpret_sumCases scrutinee onLeft onRight safe leftSafe rightSafe
  | @vmap _ _ _ _ _ values body _ _ _ _ bodyIH =>
      intro lowered safe
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      have bodySafe := Iterate.safe_of_lowered body lowered.2
      rw [bodyIH lowered.2 bodySafe]
      exact Sound.embed_interpret_vmap values body safe bodySafe
  | foldM => intro lowered; simp [phrase_walk] at lowered
  | stateLoop => intro lowered; simp [Code.stateLoop, phrase_walk] at lowered
  | lift | promote | fail => intro lowered; simp [phrase_walk] at lowered

/-- Sequencing delivers the bind of its parts' laws. A bind that the lowering
fuses into one categorical draw is lowered, so its parts' laws are their
meanings, and the fused draw delivers their bind. -/
theorem WithinLaw.codeLawful_bind [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {context : Ctx} {first result : Ty} {left right : Grade} {source : Code context left first}
    {body : Code (first :: context) right result}
    {sourceLaw : QuasiBorel.Hom (environment context) (laws .sfin (space first))}
    {bodyLaw : QuasiBorel.Hom (environment (first :: context)) (laws .sfin (space result))}
    (sourceWithin : WithinLaw budget source sourceLaw) (bodyWithin : WithinLaw budget body bodyLaw)
    (sourceLawful : Sound.CodeLawful budget source sourceLaw)
    (bodyLawful : Sound.CodeLawful budget body bodyLaw) :
    Sound.CodeLawful budget (Code.bind source body)
      (Laws.bindContext .sfin sourceLaw
        (QuasiBorel.Hom.comp bodyLaw (QuasiBorel.Space.swap _ _))) := by
  have ordinary (miss : Lower.Fusion.Fusions.fuses (Phrase.bind source body) = false) :
      Sound.CodeLawful budget (Code.bind source body)
          (Laws.bindContext .sfin sourceLaw
            (QuasiBorel.Hom.comp bodyLaw (QuasiBorel.Space.swap _ _))) :=
    RePPL.Choir.Law.Sound.codeLawful_bind source body miss sourceLawful bodyLawful
  cases source with
  | ret weights =>
      cases found : Lower.Fusion.Fusions.fused? body with
      | none => exact ordinary (by simp [Lower.Fusion.Fusions.fuses_ret, found])
      | some fused =>
          obtain ⟨_, weightsSafe, rfl⟩ := sourceWithin.head.resolve_right id
          have bodyLowered := (Lower.Fusion.Fusions.lawful_of_fused found).lowered
          have lowered : (Phrase.bind (Phrase.ret weights) body).lowered = true :=
            (show ((Phrase.ret weights).lowered && body.lowered) = true
              from (Bool.and_eq_true _ _).mpr ⟨(sourceWithin.head.resolve_right id).1, bodyLowered⟩)
          have safe := Iterate.safe_of_lowered (Phrase.bind (Phrase.ret weights) body) lowered
          have bodySafe := Iterate.safe_of_lowered body bodyLowered
          rw [bodyWithin.eq_meaning bodyLowered bodySafe]
          exact (Sound.lawful (budget := budget) (Phrase.bind (Phrase.ret weights) body) safe
              lowered).of_eq
            (Sound.embed_interpret_bind (Phrase.ret weights) body safe weightsSafe bodySafe).symm
  | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))

/-- A code's lowering delivers its law under its loops. -/
theorem WithinLaw.codeLawful [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {context : Ctx}
    {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (within : WithinLaw budget code law) : Sound.CodeLawful budget code law := by
  induction within with
  | @leaf _ _ _ code lowered safe => exact Sound.lawful (budget := budget) code safe lowered
  | bind sourceWithin bodyWithin sourceLawful bodyLawful =>
      exact WithinLaw.codeLawful_bind sourceWithin bodyWithin sourceLawful bodyLawful
  | @sumCases _ _ _ _ _ scrutinee onLeft onRight _ _ _ safe _ _ left right =>
      exact Sound.codeLawful_sumCases scrutinee onLeft onRight (Sound.lawful scrutinee) safe left
        right
  | @vmap _ _ _ _ _ values body _ _ safe _ body' =>
      exact Sound.codeLawful_vmap values body (Sound.lawful values) safe body'
  | foldM _ _ rows _ _ initial step =>
      exact Iterate.codeLawful_foldM rows initial step
  | stateLoop frame init stepWithin step =>
      exact StateLoop.codeLawful_stateLoop
        (by
          simp only [Lower.Fragment.lowerable_stateLoop_iff, frame, WithinLaw.lowerable stepWithin,
            Bool.and_self])
        init step
  | lift _ code => exact codeLawful_lift code
  | promote unfixed _ code => exact codeLawful_promote unfixed code
  | fail => exact codeLawful_fail

/-- A retry is the state loop at the unit state whose step is the attempt
beneath the state: within `count` attempts it has the accepted part of that
many attempts of the attempt's law. -/
theorem withinLaw_unitRetry {context : Ctx} {ty : Ty} {grade : Grade} {count : Nat}
    {attempt : Code context grade (.sum .unit ty)}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty)))}
    (lowerable : Lower.Fragment.Lowerable (Code.stateLoop .unit (attempt.weaken .unit)) = true)
    (attemptWithin : WithinLaw (.within count) (attempt.weaken .unit)
      (QuasiBorel.Hom.comp law (QuasiBorel.Space.second _ _))) :
    WithinLaw (.within count) (Code.stateLoop .unit (attempt.weaken .unit))
      (accepted law count) := by
  have loop := ComposedLaw.stateLoop (stateFrame_of_lowerable lowerable)
    (Iterate.safe_of_lowered (.unit : Val context .unit) rfl) attemptWithin
  have equal : QuasiBorel.Hom.comp
        (stateLaw (QuasiBorel.Hom.comp law (QuasiBorel.Space.second _ _)) (.within count))
        (QuasiBorel.Space.pair
          (meaning (.unit : Val context .unit)
            (Iterate.safe_of_lowered (.unit : Val context .unit) rfl))
          (QuasiBorel.Hom.identity _)) = accepted law count := QuasiBorel.Hom.ext fun point =>
    stateAccepted_unit law _ point count
  exact equal ▸ loop

/-- A retry around a lowered attempt with a total payload lowers: it is a
state loop at the unit state whose step is the attempt beneath the state. -/
theorem lowerable_unitRetry {context : Ctx} {ty : Ty} {grade : Grade}
    {attempt : Code context grade (.sum .unit ty)} (lowered : attempt.lowered = true)
    (total : ty.total = true) :
    Lower.Fragment.Lowerable (Code.stateLoop .unit (attempt.weaken .unit)) = true := by
  have sourceLowered : (Code.stateSource (attempt.weaken .unit)).lowered = true := by
    simp only [Code.stateSource, Phrase.weaken, Phrase.lowered_rename]
    exact lowered
  have tail : Lower.Fragment.StateTail (Code.stateTail context .unit ty) = true := rfl
  cases grade <;>
    change ((Lower.Fragment.StateLayout (result := ty) (.unit : Val context .unit) &&
          (Lower.Fragment.Lowerable (Code.stateSource (attempt.weaken .unit)) &&
            Lower.Fragment.StateTail (Code.stateTail context .unit ty))) ||
        Lower.Fragment.Lowerable (Code.stateFix .unit (attempt.weaken .unit))) = true <;>
    simp [phrase_walk, Ty.total, Ty.bearing, total, tail,
      Lower.Fragment.lowerable_of_lowered _ sourceLowered]

/-- A retry around a lowered attempt has, within `count` attempts, the accepted
part of that many attempts of the attempt's meaning. -/
@[trust_claim] theorem withinLaw_unitRetry_lowered {context : Ctx} {ty : Ty} {grade : Grade}
    {count : Nat} {attempt : Code context grade (.sum .unit ty)} (lowered : attempt.lowered = true)
    (safe : Safe attempt Probability.Measure.Set.univ) (total : ty.total = true) :
    WithinLaw (.within count) (Code.stateLoop .unit (attempt.weaken .unit))
      (accepted (QuasiBorel.Hom.comp (Laws.embed grade _) (meaning attempt safe)) count) := by
  have weakenedLowered : (attempt.weaken .unit).lowered = true := by
    rw [Phrase.weaken, Phrase.lowered_rename]
    exact lowered
  have weakenedSafe := Iterate.safe_of_lowered (attempt.weaken .unit) weakenedLowered
  have equal : QuasiBorel.Hom.comp (Laws.embed grade _)
        (meaning (attempt.weaken .unit) weakenedSafe) =
      QuasiBorel.Hom.comp (QuasiBorel.Hom.comp (Laws.embed grade _) (meaning attempt safe))
        (QuasiBorel.Space.second _ _) := QuasiBorel.Hom.ext fun ⟨head, image⟩ =>
    congrArg (Laws.embed grade (space (.sum .unit ty)))
      (weaken attempt safe weakenedSafe head image)
  exact withinLaw_unitRetry (lowerable_unitRetry lowered total)
    (equal ▸ .leaf weakenedLowered weakenedSafe)

/-- An exact state loop around a lowered step has its meaning as its law: every
run until it answers, from its initial state, with no bound. The loop's safety
is where a termination certificate enters, since a promoted loop is safe only
where its least law has mass one, so the law loses no mass. -/
@[trust_claim] theorem withinLaw_stateLoop_exact {context : Ctx} {state result : Ty}
    {grade : Grade} {init : Val context state}
    {step : Code (state :: context) grade (.sum state result)}
    (lowerable : Lower.Fragment.Lowerable (Code.stateLoop init step) = true)
    (stepLowered : step.lowered = true)
    (safe : Safe (Code.stateLoop init step) Probability.Measure.Set.univ) :
    WithinLaw .exact (Code.stateLoop init step)
      (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
        (meaning (Code.stateLoop init step) safe)) := by
  have stepSafe := Iterate.safe_of_lowered step stepLowered
  have loopSafe : Safe (Code.stateFix init step) Probability.Measure.Set.univ :=
    Safe.promote_body safe
  have initSafe : Safe init Probability.Measure.Set.univ := Safe.fix_init loopSafe
  have loop := ComposedLaw.stateLoop (stateFrame_of_lowerable lowerable) initSafe
    (.leaf stepLowered stepSafe : WithinLaw .exact step _)
  have equal : QuasiBorel.Hom.comp
        (stateLaw (QuasiBorel.Hom.comp (Laws.embed grade _) (meaning step stepSafe)) .exact)
        (QuasiBorel.Space.pair (meaning init initSafe) (QuasiBorel.Hom.identity _)) =
      QuasiBorel.Hom.comp (Laws.embed .prob (space result))
        (meaning (Code.stateLoop init step) safe) :=
    QuasiBorel.Hom.ext fun input =>
      (StateLoop.stateLeast_meaning safe initSafe stepSafe input).symm
  exact equal ▸ loop

/-- A code whose module law under exact loops is its meaning, read as an
s-finite law, wherever it is safe everywhere. Its rules mirror `Deficit`'s at
no loss: each takes its parts' safety everywhere as premises. -/
def ExactLaw {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty) : Prop :=
  ∃ law, WithinLaw .exact code law ∧
    ∀ safe : Safe code Probability.Measure.Set.univ,
      law = QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (meaning code safe)

namespace ExactLaw

/-- Lowered code has its meaning as its law. -/
theorem lowered {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    (lowered : code.lowered = true) : ExactLaw code :=
  ⟨_, .leaf lowered (Iterate.safe_of_lowered code lowered), fun _ => rfl⟩

/-- Sequencing keeps the meaning as the law. -/
theorem bind {context : Ctx} {first result : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right result}
    (sourceExact : ExactLaw source) (bodyExact : ExactLaw body)
    (sourceSafe : Safe source Probability.Measure.Set.univ)
    (bodySafe : Safe body Probability.Measure.Set.univ) : ExactLaw (Code.bind source body) := by
  obtain ⟨sourceLaw, sourceWithin, sourceEqual⟩ := sourceExact
  obtain ⟨bodyLaw, bodyWithin, bodyEqual⟩ := bodyExact
  refine ⟨_, .bind sourceWithin bodyWithin, fun safe => ?_⟩
  rw [sourceEqual sourceSafe, bodyEqual bodySafe]
  exact Sound.embed_interpret_bind source body safe sourceSafe bodySafe

/-- A code case on a lowered scrutinee keeps the meaning as the law. -/
theorem sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    {scrutinee : context ⊢ left ⊕ right} {onLeft : Code (left :: context) grade result}
    {onRight : Code (right :: context) grade result} (lowered : scrutinee.lowered = true)
    (leftExact : ExactLaw onLeft) (rightExact : ExactLaw onRight)
    (leftSafe : Safe onLeft Probability.Measure.Set.univ)
    (rightSafe : Safe onRight Probability.Measure.Set.univ) :
    ExactLaw (Code.sumCases scrutinee onLeft onRight) := by
  obtain ⟨leftLaw, leftWithin, leftEqual⟩ := leftExact
  obtain ⟨rightLaw, rightWithin, rightEqual⟩ := rightExact
  refine ⟨_, .sumCases lowered (Iterate.safe_of_lowered scrutinee lowered) leftWithin rightWithin,
    fun safe => ?_⟩
  rw [leftEqual leftSafe, rightEqual rightSafe]
  exact Sound.embed_interpret_sumCases scrutinee onLeft onRight safe leftSafe rightSafe

/-- A map over lowered values keeps the meaning as the law. -/
theorem vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    {values : context ⊢ argument^shape} {body : Code (argument :: context) grade result}
    (lowered : values.lowered = true) (bodyExact : ExactLaw body)
    (bodySafe : Safe body Probability.Measure.Set.univ) : ExactLaw (Code.vmap values body) := by
  obtain ⟨bodyLaw, bodyWithin, bodyEqual⟩ := bodyExact
  refine ⟨_, .vmap lowered (Iterate.safe_of_lowered values lowered) bodyWithin, fun safe => ?_⟩
  rw [bodyEqual bodySafe]
  exact Sound.embed_interpret_vmap values body safe bodySafe

/-- A fold over lowered rows keeps the meaning as the law. -/
theorem foldM {context : Ctx} {element state : Ty} {grade : Grade}
    {initial : Code context grade state} {step : Code (element :: state :: context) grade state}
    {rows : Val context (.list element)} (total : element.total = true ∧ state.total = true)
    (lowered : rows.lowered = true) (initialExact : ExactLaw initial) (stepExact : ExactLaw step)
    (initialSafe : Safe initial Probability.Measure.Set.univ)
    (stepSafe : Safe step Probability.Measure.Set.univ) :
    ExactLaw (Phrase.foldM initial step rows) := by
  obtain ⟨initialLaw, initialWithin, initialEqual⟩ := initialExact
  obtain ⟨stepLaw, stepWithin, stepEqual⟩ := stepExact
  have rowsSafe := Iterate.safe_of_lowered rows lowered
  refine ⟨_, .foldM total lowered rowsSafe initialWithin stepWithin, fun safe => ?_⟩
  rw [initialEqual initialSafe, stepEqual stepSafe]
  exact Iterate.foldMLaw_meaning initial step rows safe initialSafe stepSafe rowsSafe

/-- A lift keeps its body's law, which is its meaning. -/
theorem lift {context : Ctx} {ty : Ty} {code : Code context .prob ty} (exact : ExactLaw code) :
    ExactLaw (Phrase.lift code) := by
  obtain ⟨law, within, equal⟩ := exact
  refine ⟨law, .lift within, fun safe => ?_⟩
  rw [equal safe.lift_body]
  refine QuasiBorel.Hom.ext fun point => ?_
  have read : meaning (Phrase.lift code) safe point =
      QuasiBorel.SFinite.ofProbability (meaning code safe.lift_body point) :=
    (meaning_apply _ _ point).trans ((Safe.lift_apply code _ _).trans
      (congrArg QuasiBorel.SFinite.ofProbability (meaning_apply code _ point).symm))
  show Laws.embed .prob (space ty) (meaning code _ point) =
    Laws.embed .sfin (space ty) (meaning (Phrase.lift code) safe point)
  rw [read]
  rfl

/-- A promote that is not a state loop keeps its body's law, which reads as
its meaning. -/
theorem promote {context : Ctx} {ty : Ty} {code : Code context .sfin ty}
    (unfixed : Lower.Fragment.IsFix code = false) (exact : ExactLaw code) :
    ExactLaw (Code.promote code) := by
  obtain ⟨law, within, equal⟩ := exact
  refine ⟨law, .promote unfixed within, fun safe => ?_⟩
  rw [equal (Safe.promote_body safe)]
  exact QuasiBorel.Hom.ext fun input =>
    (Safe.Promote.promote_apply code safe (Safe.promote_body safe) input).symm

/-- An exact state loop keeps the meaning as the law: every run of its step
until it answers. The loop's own safety, where a termination certificate
enters, is read at each use. -/
theorem stateLoop {context : Ctx} {state result : Ty} {grade : Grade} {init : Val context state}
    {step : Code (state :: context) grade (.sum state result)}
    (frame : Lower.Fragment.StateFrame init step = true)
    (initSafe : Safe init Probability.Measure.Set.univ) (stepExact : ExactLaw step)
    (stepSafe : Safe step Probability.Measure.Set.univ) : ExactLaw (Code.stateLoop init step) := by
  obtain ⟨stepLaw, stepWithin, stepEqual⟩ := stepExact
  refine ⟨_, .stateLoop frame initSafe stepWithin, fun safe => ?_⟩
  rw [stepEqual stepSafe]
  exact QuasiBorel.Hom.ext fun input =>
    (StateLoop.stateLeast_meaning safe initSafe stepSafe input).symm

end ExactLaw

end Within

/-! ### The module -/

/-- A closed program's module under its loops has the program's law under
them. A native module that holds a loop answers with a sum: a left unit when
some loop ran out of its bound, and the value on the right when every loop
answered. This law is the part of that answer on the right, so its mass is the
chance that every loop answers within its bound, or, exact, at all.

`WithinLaw budget code law` is the compositional certificate connecting the
source program to `law` under the chosen loop interpretation. Its leaves
supply meanings of supported code, and its composition rules account for
sequencing, branches, and state loops. `budget` is either a finite attempt
bound or `.exact`, which includes every finite return time. The `Fusions`
instance selects recognized source patterns, and `Fusions.Lawful` supplies
proofs that replacing them with dialect operations preserves their laws.

The conclusion establishes both successful lowering to `moduleOf` and
successful construction of that module's independent s-finite law. The
certificate determines whether this is a bounded accepted law or the full
source meaning. This semantic result does not prove correspondence with
native execution or its finite memory limits. -/
@[trust_claim] theorem lowerWithin_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {budget : Dialect.Loops} {result : Ty} {code : ⊢ Prob result}
    {law : QuasiBorel.Hom (environment []) (laws .sfin (space result))}
    (within : WithinLaw budget code law) :
    Lower.lowerWithin budget code = some (Lower.moduleOf budget code) ∧
      Dialect.Module.law result (Lower.moduleOf budget code) = some law :=
  ⟨Lower.Wellformed.lowerWithin_moduleOf budget code within.lowerable,
    Sound.opsLaw_closed within.codeLawful within.lowerable⟩

/-- A closed exact state loop around a lowered step lowers to a module whose
law is the loop's meaning, at mass one: no bound and no deficit. The module
answers `sum(unit, value)`, and this law is its right part. A native run whose
arena runs out answers the left unit, as every module that loops does
(`lowerWithin_arena_law`): exhaustion is a visible answer, never counted as
mass, and the law is the loop's whole meaning for the runs the arena suffices
for.

Here the proved equality concerns the independent module semantics.
`lowerable` requires the loop to pass the supported state-loop fragment
check, `stepLowered` requires its step to belong to the direct lowering
fragment, and `safe` justifies the probability meaning of the entire loop
at every input. In particular, promoting the loop to a probability program
requires its least s-finite law to have mass one. The registered `Fusions`
must also carry law-preservation proofs through `Fusions.Lawful`.

The conclusion establishes successful lowering with `.exact` loop semantics
and identifies the module law with the source probability law embedded as
an s-finite law by `Laws.embed`. It does not establish that a native run
terminates or has enough arena space. Physical resource exhaustion requires
separate runtime evidence. -/
@[trust_claim] theorem moduleLaw_stateLoop_exact [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] {state result : Ty} {grade : Grade} {init : Val [] state}
    {step : Code [state] grade (.sum state result)}
    (lowerable : Lower.Fragment.Lowerable (Code.stateLoop init step) = true)
    (stepLowered : step.lowered = true)
    (safe : Safe (Code.stateLoop init step) Probability.Measure.Set.univ) :
    Lower.lowerWithin .exact (Code.stateLoop init step) =
        some (Lower.moduleOf .exact (Code.stateLoop init step)) ∧
      Dialect.Module.law result (Lower.moduleOf .exact (Code.stateLoop init step)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (meaning (Code.stateLoop init step) safe)) :=
  lowerWithin_law (withinLaw_stateLoop_exact lowerable stepLowered safe)

/-- A closed code whose module law under exact loops is its meaning lowers to a
module with that law, at mass one. As with `moduleLaw_stateLoop_exact`, an arena
that runs out is the visible left unit of the module's answer, never mass. -/
@[trust_claim] theorem moduleLaw_exact [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {result : Ty} {code : ⊢ Prob result} (exact : ExactLaw code)
    (safe : Safe code Probability.Measure.Set.univ) :
    Lower.lowerWithin .exact code = some (Lower.moduleOf .exact code) ∧
      Dialect.Module.law result (Lower.moduleOf .exact code) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) := by
  obtain ⟨law, within, equal⟩ := exact
  have equal := equal safe
  subst equal
  exact lowerWithin_law within

/-- For a closed probability program with `lowered = true`, safety at every
input, a looping lowered module, and lawful fusions, the module's answer type
is `sum(unit, value)`, `lowerWithin` returns that module, and its law equals
the embedded source meaning. The left unit is the runtime's convention for
arena exhaustion. The theorem concerns module semantics, which contain no
arena state, and establishes no relation to native runs or their observed
mass. -/
@[trust_claim] theorem lowerWithin_arena_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {budget : Dialect.Loops} {result : Ty} {code : ⊢ Prob result} (lowered : code.lowered = true)
    (safe : Safe code Probability.Measure.Set.univ)
    (loops : Dialect.Signature.regionLoops (Lower.moduleOf budget code).entry = true) :
    (Lower.moduleOf budget code).signature.answer =
        .sum .unit (Lower.moduleOf budget code).parts.2 ∧
      Lower.lowerWithin budget code = some (Lower.moduleOf budget code) ∧
      Dialect.Module.law result (Lower.moduleOf budget code) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) := by
  have within : WithinLaw budget code
      (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) :=
    .leaf lowered safe
  exact ⟨by simp [Dialect.Module.signature, loops], lowerWithin_law within⟩

end RePPL.Choir.Law.Loop
