module

public import RePPL.Inference.Core.Agreement
public import RePPL.Inference.SMC.Particle.Gibbs
import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! Agreement routes for moves between two targets.

A released program given at a move premise, such as `smc`'s `moves` or
`csmc`'s, leaves its agreement with the move request as the premise's goal, and
`derive` reads it through the request's route here. What stays open when the
program is wrong is the route's statement at the two targets' laws.

* `move_answers`: a population program agrees with a move when it has the move
  law, `MoveLaw`, the premise `moveOf` takes (`move_answers_iff`).
* `conditionalMove_answers`: a transformer of conditional programs agrees with
  a conditional move when some lift it realizes is, at every reached
  environment, a conditional step between the targets' laws for the forward
  step, `ConditionalMoveLaw` (`conditionalMove_answers_iff`). -/

set_option autoImplicit false

namespace RePPL.Inference.SMC.MoveAgreement

open Ch Ch.Syntax.Core Ch.Syntax.Type
open Probability.Measure (Set)
open RePPL.Inference.SMC.Forms.Population

variable {context : Ctx} {current next : Ty}

/-! ### Moves -/

section Move

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)
open SMC.Population.Target (moveAt)

variable {X : Core.Law.QSpace} {count : Nat} [NeZero count]

/-- A population program answers the move request between two targets exactly
when it has their move law. The law's sufficiency is `moveOf`'s. -/
@[trust_claim] theorem move_answers_iff {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)}
    {program : (context, populationTy count current) ⊢ Prob (populationTy count next)}
    (firstSafe : Meaning.Safe first Set.univ)
    (secondSafe : Meaning.Safe second Set.univ) :
    Core.Agreement.Answers
        ((Core.Law.churchLawSubject context left current).product
          (Core.Law.churchLawSubject context right next))
        (moveAt encode current next count count)
        (first, second) program ↔ Templates.MoveLaw firstSafe secondSafe encode program := by
  constructor
  · rintro ⟨⟨_, _⟩, step, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, invariant, ⟨stepSafe, rfl⟩⟩
    exact ⟨stepSafe, invariant⟩
  · rintro ⟨stepSafe, invariant⟩
    exact ⟨(_, _), _, ⟨⟨firstSafe, rfl⟩, ⟨secondSafe, rfl⟩⟩, invariant, ⟨stepSafe, rfl⟩⟩

/-- A population program with the move law between two targets answers their
move request. `agreement` is the statement a released move is checked against,
and it stays open when the move is wrong. -/
@[algorithm, trust_claim] theorem move_answers {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)}
    {program : (context, populationTy count current) ⊢ Prob (populationTy count next)}
    (firstSafe : Meaning.Safe first Set.univ)
    (secondSafe : Meaning.Safe second Set.univ)
    (agreement : Templates.MoveLaw firstSafe secondSafe encode program) :
    Core.Agreement.Answers
      ((Core.Law.churchLawSubject context left current).product
        (Core.Law.churchLawSubject context right next))
      (moveAt encode current next count count)
      (first, second) program :=
  (move_answers_iff firstSafe secondSafe).mpr agreement

end Move

/-! ### Conditional moves -/

section ConditionalMove

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)
open SMC.Population.Conditional (Program moveInterface conditionalMoveAt)

variable {X : Core.Law.QSpace} {count : Nat} [NeZero count]

/-- What a transformer of conditional programs must satisfy between two
targets, paired with a forward step program: some lift that it realizes on
every conditional program, such that at every reached environment the forward
step is a conditional step between the targets' laws with that lift. -/
abbrev ConditionalMoveLaw {left right : Grade} {first : Code context left current}
    {second : Code context right next} (firstSafe : Meaning.Safe first Set.univ)
    (secondSafe : Meaning.Safe second Set.univ)
    (encode : Hom X (Meaning.Space.Types.environment context))
    (forward : Code (populationTy count current :: context) .prob (populationTy count next))
    (transform : Program context current count → Program context next count) : Prop :=
  ∃ lift, (moveInterface encode current next count).realizes transform lift ∧
    ∃ stepSafe : Meaning.Safe forward Set.univ, ∀ x,
      Probability.QuasiBorel.SFinite.ConditionalStep
        (SMC.Population.Marked.mark count current)
        (SMC.Population.Marked.reference count current)
        (SMC.Population.Marked.mark count next)
        (SMC.Population.Marked.reference count next)
        (Meaning.Space.Monad.Laws.embed left (Meaning.Space.Types.space current)
          (meaning first firstSafe (encode x)))
        (Meaning.Space.Monad.Laws.embed right (Meaning.Space.Types.space next)
          (meaning second secondSafe (encode x)))
        (MCMC.Invariant.Law.sectionLaw
          (Hom.comp (Meaning.Space.Monad.Laws.embed .prob _) (meaning forward stepSafe)) (encode x))
        (lift x)

/-- A transformer of conditional programs answers the conditional move request
between two targets exactly when it has their conditional move law. -/
@[trust_claim] theorem conditionalMove_answers_iff {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {encode : Hom X (Meaning.Space.Types.environment context)}
    {forward : Code (populationTy count current :: context) .prob (populationTy count next)}
    {transform : Program context current count → Program context next count}
    (firstSafe : Meaning.Safe first Set.univ)
    (secondSafe : Meaning.Safe second Set.univ) :
    Core.Agreement.Answers
        ((Core.Law.churchLawSubject context left current).product
          (Core.Law.churchLawSubject context right next))
        (conditionalMoveAt encode current next count forward) (first, second) transform ↔
      ConditionalMoveLaw firstSafe secondSafe encode forward transform := by
  constructor
  · rintro ⟨⟨_, _⟩, lift, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, held, realizes⟩
    exact ⟨lift, realizes, held⟩
  · rintro ⟨lift, realizes, held⟩
    exact ⟨(_, _), lift, ⟨⟨firstSafe, rfl⟩, ⟨secondSafe, rfl⟩⟩, held, realizes⟩

/-- A transformer of conditional programs with the conditional move law between
two targets answers their conditional move request. `agreement` is the
statement a released conditional sweep is checked against, and it stays open
when the sweep is wrong. -/
@[algorithm, trust_claim] theorem conditionalMove_answers {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    {encode : Hom X (Meaning.Space.Types.environment context)}
    {forward : Code (populationTy count current :: context) .prob (populationTy count next)}
    {transform : Program context current count → Program context next count}
    (firstSafe : Meaning.Safe first Set.univ)
    (secondSafe : Meaning.Safe second Set.univ)
    (agreement : ConditionalMoveLaw firstSafe secondSafe encode forward transform) :
    Core.Agreement.Answers
      ((Core.Law.churchLawSubject context left current).product
        (Core.Law.churchLawSubject context right next))
      (conditionalMoveAt encode current next count forward) (first, second) transform :=
  (conditionalMove_answers_iff firstSafe secondSafe).mpr agreement

end ConditionalMove

end RePPL.Inference.SMC.MoveAgreement
