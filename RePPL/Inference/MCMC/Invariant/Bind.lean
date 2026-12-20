module
public import RePPL.Inference.MCMC.Then

public import RePPL.Inference.MCMC.Invariant.Then
public import RePPL.Inference.Weighted.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Bind

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)
open MCMC.Invariant.Then (thenProgram_safe sectionLaw_thenProgram)
open MCMC.Then (thenProgram)
open Weighted.Law (extendEncoding)

section Laws

variable {R S : Space.{0, 0} SFinite.realSource}

theorem within_fixed_on (first : SFinite.Law R) (next : Hom R (SFinite.object S)) (keep : Hom S R)
    (step : Hom (Space.product S R) (SFinite.object S)) (holds : R.Carrier → Prop)
    (reached : SFinite.Concentrated first holds)
    (kept : ∀ value, holds value →
      SFinite.Concentrated (next value) fun point => keep point = value)
    (fixed : ∀ value, SFinite.bind (next value)
      (Hom.comp step (Space.pair (Hom.identity S) (Hom.constant S R value))) = next value) :
    SFinite.bind (SFinite.bind first next) (Hom.comp step (Space.pair (Hom.identity S) keep)) =
      SFinite.bind first next := by
  rw [SFinite.bind_assoc]
  refine reached _ _ fun value here => ?_
  show SFinite.bind (next value) (Hom.comp step (Space.pair (Hom.identity S) keep)) = next value
  refine (kept value here _ _ fun point same => ?_).trans (fixed value)
  show step (point, keep point) = step (point, value)
  rw [same]

theorem redraw_fixed (first : SFinite.Law R) (next : Hom R (SFinite.object S)) (keep : Hom S R)
    (step : Hom R (SFinite.object R))
    (kept : ∀ value, SFinite.Concentrated (next value) fun point => keep point = value)
    (markov : ∀ value, Measure.Measure.IsProbability (next value).val)
    (fixed : SFinite.bind first step = first) :
    SFinite.bind (SFinite.bind first next)
        (Hom.comp (SFinite.extend next) (Hom.comp step keep)) = SFinite.bind first next := by
  have each : ∀ value,
      SFinite.bind (next value) (Hom.comp (SFinite.extend next) (Hom.comp step keep)) =
        SFinite.bind (step value) next := by
    intro value
    refine (kept value _ (Hom.constant S (SFinite.object S) (SFinite.bind (step value) next))
      fun point here => ?_).trans
      (SFinite.bind_probability_const (next value) (markov value) (SFinite.bind (step value) next))
    show SFinite.bind (step (keep point)) next = SFinite.bind (step value) next
    rw [here]
  rw [SFinite.bind_assoc]
  refine (SFinite.bind_congr (right := Hom.comp (SFinite.extend next) step) rfl each).trans ?_
  exact (SFinite.bind_assoc first step next).symm.trans
    (congrArg (fun law => SFinite.bind law next) fixed)

end Laws

section Programs

variable {context : Ctx} {current result : Ty}

def swapFront : Renaming (result :: current :: context) (current :: result :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail index) => .tail (.tail index)

def withinStep (keep : Val (result :: context) current)
    (step : Code (result :: current :: context) .prob result) :
    Code (result :: context) .prob result :=
  ch% do
    let held ← pure keep
    step.rename swapFront

def redrawStep (keep : Val (result :: context) current)
    (step : Code (current :: context) .prob current)
    (body : Code (current :: context) .prob result) : Code (result :: context) .prob result :=
  thenProgram (thenProgram (Phrase.ret keep) step) body

variable {keep : Val (result :: context) current}

theorem withinStep_safe {step : Code (result :: current :: context) .prob result}
    (keepSafe : Safe keep Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ) :
    Safe (withinStep keep step) Measure.Set.univ :=
  Safe.bind (Safe.ret keepSafe) (Safe.rename step _ stepSafe)

theorem redrawStep_safe {step : Code (current :: context) .prob current}
    {body : Code (current :: context) .prob result}
    (keepSafe : Safe keep Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) : Safe (redrawStep keep step body) Measure.Set.univ :=
  thenProgram_safe (thenProgram_safe (Safe.ret keepSafe) stepSafe) bodySafe

theorem ret_law {scope : Ctx} {ty : Ty} {value : Val scope ty}
    (valueSafe : Safe value Measure.Set.univ) (safe : Safe (Phrase.ret value) Measure.Set.univ)
    (point : (environment scope).Carrier) :
    Laws.embed .prob (space ty) (meaning (Phrase.ret value) safe point) =
      SFinite.pure (space ty) (meaning value valueSafe point) :=
  (congrArg (Laws.embed .prob (space ty))
    (Ch.Meaning.Safe.Rules.ret_everywhere_of value safe valueSafe point)).trans
    (Ch.Meaning.Space.Laws.embed_unit .prob _)

theorem withinStep_apply {step : Code (result :: current :: context) .prob result}
    (keepSafe : Safe keep Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (safe : Safe (withinStep keep step) Measure.Set.univ)
    (input : (environment context).Carrier) (point : (space result).Carrier) :
    Laws.embed .prob (space result) (meaning (withinStep keep step) safe (point, input)) =
      Laws.embed .prob (space result)
        (meaning step stepSafe (point, meaning keep keepSafe (point, input), input)) := by
  refine (bind_embed_everywhere (Phrase.ret keep) _ safe (Safe.ret keepSafe)
    (Safe.rename step _ stepSafe) (point, input)).trans ?_
  refine (congrArg (fun law => SFinite.bind law _)
    (ret_law keepSafe (Safe.ret keepSafe) (point, input))).trans ?_
  refine (SFinite.pure_bind _ _).trans ?_
  exact congrArg (Laws.embed .prob (space result))
    (rename_at step stepSafe swapFront (Safe.rename step _ stepSafe)
      ((meaning keep keepSafe (point, input), point, input) :
        (environment (current :: result :: context)).Carrier)
      ((point, meaning keep keepSafe (point, input), input) :
        (environment (result :: current :: context)).Carrier)
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest =>
          cases rest with
          | head => rfl
          | tail _ => rfl))

theorem kept_ret {grade : Grade} {middle : Ty} {block : Code (current :: context) grade middle}
    {value : Val (middle :: current :: context) result}
    (blockSafe : Safe block Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (keepSafe : Safe keep Measure.Set.univ)
    (safe : Safe (Phrase.bind block (Phrase.ret value)) Measure.Set.univ)
    (input : (environment context).Carrier) (held : (space current).Carrier)
    (returns : ∀ drawn : (space middle).Carrier,
      meaning keep keepSafe (meaning value valueSafe (drawn, held, input), input) = held) :
    SFinite.Concentrated
      (Laws.embed (Grade.join grade .prob) (space result)
        (meaning (Phrase.bind block (Phrase.ret value)) safe (held, input)))
      fun point => meaning keep keepSafe (point, input) = held := by
  rw [bind_embed_everywhere block (Phrase.ret value) safe blockSafe (Safe.ret valueSafe)
    (held, input)]
  refine SFinite.concentrated_bind _ _ fun drawn => ?_
  show SFinite.Concentrated
    (Laws.embed .prob (space result)
      (meaning (Phrase.ret value) (Safe.ret valueSafe) (drawn, held, input))) _
  rw [ret_law valueSafe (Safe.ret valueSafe) (drawn, held, input)]
  exact SFinite.concentrated_pure (meaning value valueSafe (drawn, held, input))
    (holds := fun point => meaning keep keepSafe (point, input) = held) (returns drawn)

theorem kept_pure {value : Val (current :: context) result}
    (valueSafe : Safe value Measure.Set.univ) (keepSafe : Safe keep Measure.Set.univ)
    (safe : Safe (Phrase.ret value) Measure.Set.univ)
    (input : (environment context).Carrier) (held : (space current).Carrier)
    (returns : meaning keep keepSafe (meaning value valueSafe (held, input), input) = held) :
    SFinite.Concentrated
      (Laws.embed .prob (space result) (meaning (Phrase.ret value) safe (held, input)))
      fun point => meaning keep keepSafe (point, input) = held := by
  rw [ret_law valueSafe safe (held, input)]
  exact SFinite.concentrated_pure (meaning value valueSafe (held, input))
    (holds := fun point => meaning keep keepSafe (point, input) = held) returns

end Programs

section Answers

variable {context : Ctx} {current result : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)}

@[macro_inline] def reencode {grade : Grade} {Y : Core.Law.QSpace}
    {encode' : Hom Y (environment context)} {source : Code context grade result}
    (answer : Core.Law.LawAnswer
      (invariantAt encode result) source)
    (covers : ∀ y, ∃ x, encode x = encode' y) :
    Core.Law.LawAnswer
      (invariantAt encode' result) source where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := answer.holds
    refine ⟨target, witness, denotes, fun y => ?_, realizes⟩
    obtain ⟨x, same⟩ := covers y
    rw [← same]
    exact satisfied x

/-- **Within, where the first step lands.** A bind `x ← source; body` has an
invariant transition when its body has one, and at every value `source`
reaches, the body's law is concentrated where `keep` reads that value back from
the result. The transition moves the result with the body's step and keeps the
first value. It holds at any encoding. -/
@[macro_inline] def withinOn {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right result}
    (sourceSafe : Safe source Measure.Set.univ) (keep : Val (result :: context) current)
    (keepSafe : Safe keep Measure.Set.univ)
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding current encode) result) body)
    (holds : (environment context).Carrier → (space current).Carrier → Prop)
    (reached : ∀ input : (environment context).Carrier,
      SFinite.Concentrated (Laws.embed left (space current) (meaning source sourceSafe input))
        (holds input))
    (kept : ∀ (bodySafe : Safe body Measure.Set.univ) (input : (environment context).Carrier)
      (value : (space current).Carrier), holds input value →
      SFinite.Concentrated
        (Laws.embed right (space result) (meaning body bodySafe (value, input)))
        fun point => meaning keep keepSafe (point, input) = value) :
    Core.Law.LawAnswer
      (invariantAt encode result) (.bind source body) where
  exhibit := withinStep keep next.exhibit
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, nextSatisfied, ⟨stepSafe, rfl⟩⟩ := next.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.bind sourceSafe bodySafe), fun x => ?_,
      ⟨withinStep_safe keepSafe stepSafe, rfl⟩⟩
    let input := encode x
    let nextHom : Hom (space current) (SFinite.object (space result)) :=
      Hom.comp (Laws.embed right (space result))
        (Hom.comp (meaning body bodySafe)
          (Space.pair (Hom.identity (space current)) (Hom.constant _ _ input)))
    let keepHom : Hom (space result) (space current) :=
      Hom.comp (meaning keep keepSafe)
        (Space.pair (Hom.identity (space result)) (Hom.constant _ _ input))
    let stepHom : Hom (Space.product (space result) (space current))
        (SFinite.object (space result)) :=
      Hom.comp (Hom.comp (Laws.embed .prob (space result)) (meaning next.exhibit stepSafe))
        (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Hom.constant _ _ input)))
    have fixed := within_fixed_on
      (Laws.embed left (space current) (meaning source sourceSafe input))
      nextHom keepHom stepHom (holds input) (reached input)
      (fun value here => kept bodySafe input value here) fun value => by
        have held := nextSatisfied (value, x)
        refine (SFinite.bind_congr rfl fun point => ?_).trans held
        rfl
    have moved : SFinite.bind
          (SFinite.bind (Laws.embed left (space current) (meaning source sourceSafe input)) nextHom)
          (sectionLaw (Hom.comp (Laws.embed .prob (space result))
            (meaning (withinStep keep next.exhibit) (withinStep_safe keepSafe stepSafe))) input) =
        SFinite.bind (Laws.embed left (space current) (meaning source sourceSafe input)) nextHom :=
      (SFinite.bind_congr rfl fun point =>
        withinStep_apply keepSafe stepSafe (withinStep_safe keepSafe stepSafe) input point).trans fixed
    have reading := bind_embed_everywhere source body (Safe.bind sourceSafe bodySafe) sourceSafe
      bodySafe input
    exact ((congrArg (fun law => SFinite.bind law _) reading).trans moved).trans reading.symm

/-- **Within.** `withinOn` where the body keeps the first value at every
value: a bind whose body has an invariant transition, and whose result reads
the first value back through `keep`, has one too, at any encoding. -/
@[macro_inline] def withinAt {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right result}
    (sourceSafe : Safe source Measure.Set.univ) (keep : Val (result :: context) current)
    (keepSafe : Safe keep Measure.Set.univ)
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding current encode) result) body)
    (kept : ∀ (bodySafe : Safe body Measure.Set.univ) (input : (environment context).Carrier)
      (value : (space current).Carrier),
      SFinite.Concentrated
        (Laws.embed right (space result) (meaning body bodySafe (value, input)))
        fun point => meaning keep keepSafe (point, input) = value) :
    Core.Law.LawAnswer
      (invariantAt encode result) (.bind source body) :=
  withinOn sourceSafe keep keepSafe next (fun _ _ => True)
    (fun _ => fun {_} _ _ agree => SFinite.bind_congr rfl fun point => agree point trivial)
    fun bodySafe input value _ => kept bodySafe input value

/-- **Redraw.** A bind `x ← source; body` has an invariant transition when
`source` has one, and the body is a probability program concentrated where
`keep` reads the first value back from the result. The transition reads the
first value, moves it with the first step, and redraws the result from the
body. It holds at any encoding. -/
@[macro_inline] def redrawAt {left : Grade} {source : Code context left current}
    {body : Code (current :: context) .prob result}
    (bodySafe : Safe body Measure.Set.univ) (keep : Val (result :: context) current)
    (keepSafe : Safe keep Measure.Set.univ)
    (first : Core.Law.LawAnswer
      (invariantAt encode current) source)
    (kept : ∀ (input : (environment context).Carrier) (value : (space current).Carrier),
      SFinite.Concentrated
        (Laws.embed .prob (space result) (meaning body bodySafe (value, input)))
        fun point => meaning keep keepSafe (point, input) = value) :
    Core.Law.LawAnswer
      (invariantAt encode result) (.bind source body) where
  exhibit := redrawStep keep first.exhibit body
  holds := by
    obtain ⟨_, _, ⟨sourceSafe, rfl⟩, firstSatisfied, ⟨stepSafe, rfl⟩⟩ := first.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.bind sourceSafe bodySafe), fun x => ?_,
      ⟨redrawStep_safe keepSafe stepSafe bodySafe, rfl⟩⟩
    let input := encode x
    let nextHom : Hom (space current) (SFinite.object (space result)) :=
      Hom.comp (Laws.embed .prob (space result))
        (Hom.comp (meaning body bodySafe)
          (Space.pair (Hom.identity (space current)) (Hom.constant _ _ input)))
    let keepHom : Hom (space result) (space current) :=
      Hom.comp (meaning keep keepSafe)
        (Space.pair (Hom.identity (space result)) (Hom.constant _ _ input))
    let stepHom : Hom (space current) (SFinite.object (space current)) :=
      sectionLaw (Hom.comp (Laws.embed .prob (space current)) (meaning first.exhibit stepSafe))
        input
    have fixed := redraw_fixed (Laws.embed left (space current) (meaning source sourceSafe input))
      nextHom keepHom stepHom (fun value => kept input value)
      (fun value => SFinite.ofProbability_probability _) (firstSatisfied x)
    have inner := thenProgram_safe (Safe.ret keepSafe) stepSafe
    have sections : sectionLaw (Hom.comp (Laws.embed .prob (space result))
          (meaning (redrawStep keep first.exhibit body) (redrawStep_safe keepSafe stepSafe bodySafe)))
          input =
        Hom.comp (SFinite.extend nextHom) (Hom.comp stepHom keepHom) := by
      refine (sectionLaw_thenProgram inner bodySafe (redrawStep_safe keepSafe stepSafe bodySafe)
        input).trans ?_
      refine congrArg (Hom.comp (SFinite.extend _)) ?_
      refine (sectionLaw_thenProgram (Safe.ret keepSafe) stepSafe inner input).trans ?_
      refine Hom.ext fun point => ?_
      show SFinite.bind
          (Laws.embed .prob (space current)
            (meaning (Phrase.ret keep) (Safe.ret keepSafe) (point, input))) stepHom =
        stepHom (keepHom point)
      rw [ret_law keepSafe (Safe.ret keepSafe) (point, input)]
      exact SFinite.pure_bind _ _
    have moved := (congrArg (fun kernel => SFinite.bind
      (SFinite.bind (Laws.embed left (space current) (meaning source sourceSafe input)) nextHom)
      kernel) sections).trans fixed
    have reading := bind_embed_everywhere source body (Safe.bind sourceSafe bodySafe) sourceSafe
      bodySafe input
    exact ((congrArg (fun law => SFinite.bind law _) reading).trans moved).trans reading.symm

end Answers

end RePPL.Inference.MCMC.Invariant.Bind
