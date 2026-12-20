module

public import RePPL.Inference.SMC.Population.Fold
public import RePPL.Inference.SMC.Population.Rejuvenate
public import RePPL.Inference.SMC.Forms.Block

@[expose] public section

set_option autoImplicit false

/-! # Block rejuvenation in a loop

A loop step that keeps part of the state and draws a block beside it
(`Code.keepBlock`) has, from any state, the law of the block step at the kept
part with the kept part beside it (`keepBlock_law`). A move of the block with
the kept part fixed (`Code.blockMove`) has, at a pair, the move's law at the
block with the kept part beside it (`blockMove_law`). So a move that keeps the
block step's law at every kept value is absorbed by the step
(`keepBlock_absorbs`): the kept part is carried by both, and the rest is the
monad's laws. No measure of a fiber is taken apart, and no type is asked to
be first-order.

`blockAt` is the rule: a population for the loop's start, a step for the
keep-block step, and an invariant answer for the block step in its own
context answer the loop, the program stepping and then moving the block at
each row (`Fold.absorbedAt`). The invariant answer names the kept part and
the row as variables, so one answer serves every row and every prefix.
-/

namespace RePPL.Inference.SMC.Population.Block

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square Ch.Meaning.Square.Carries
open Ch.Meaning.Space.Laws (swap swap_agreement)
open Ch.Meaning.Fold.Rule.Fold (stepKernel)
open MCMC.Invariant.Law (sectionLaw invariantAt)
open SMC.Population.Law (weightedPopulationAt)
open SMC.Population.Step (StepAnswer)
open Weighted.Law (extendEncoding)

variable {context : Ctx} {current rest block : Ty}

/-- The kernel that returns a block beside a fixed kept part. -/
noncomputable def beside (kept : (space rest).Carrier) :
    Hom (space block) (SFinite.object (space (.product rest block))) :=
  Hom.comp (SFinite.unit (space (.product rest block)))
    (Space.pair (Hom.constant (space block) (space rest) kept) (Hom.identity (space block)))

/-- The keep-block step's law from a state: the block step's law at the kept
part, its result beside the kept part. -/
theorem keepBlock_law {keep : Val (current :: context) rest}
    {blockStep : Code (rest :: context) .sfin block}
    (keepSafe : Safe keep Measure.Set.univ) (blockSafe : Safe blockStep Measure.Set.univ)
    (safe : Safe (Code.keepBlock keep blockStep) Measure.Set.univ)
    (state : (space current).Carrier) (input : (environment context).Carrier) :
    Laws.embed .sfin _ (meaning (Code.keepBlock keep blockStep) safe
        ((state, input) : (environment (current :: context)).Carrier)) =
      SFinite.bind
        (Laws.embed .sfin _ (meaning blockStep blockSafe
          ((meaning keep keepSafe ((state, input) : (environment (current :: context)).Carrier),
            input) : (environment (rest :: context)).Carrier)))
        (beside (meaning keep keepSafe
          ((state, input) : (environment (current :: context)).Carrier))) := by
  have renamedSafe : Safe (blockStep.rename Renaming.keepUnder :
      Code (rest :: current :: context) .sfin block) Measure.Set.univ :=
    Safe.rename blockStep Renaming.keepUnder blockSafe
  have pairSafe : Safe (Phrase.ret (Phrase.pair (.var (.tail .head)) (.var .head)) :
      Code (block :: rest :: current :: context) .prob (.product rest block)) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have innerSafe := Safe.bind renamedSafe pairSafe
  refine (bind_embed_everywhere (Phrase.ret keep) _ safe (Safe.ret keepSafe) innerSafe
    ((state, input) : (environment (current :: context)).Carrier)).trans ?_
  rw [show Laws.embed .prob (space rest) (meaning (Phrase.ret keep) (Safe.ret keepSafe)
        ((state, input) : (environment (current :: context)).Carrier)) =
      SFinite.pure (space rest) (meaning keep keepSafe
        ((state, input) : (environment (current :: context)).Carrier)) from
    (congrArg (Laws.embed .prob (space rest))
      (Ch.Meaning.Safe.Rules.ret_everywhere_of keep (Safe.ret keepSafe) keepSafe _)).trans
      (Ch.Meaning.Space.Laws.embed_unit .prob _), SFinite.pure_bind]
  refine (bind_embed_everywhere (blockStep.rename Renaming.keepUnder) _ innerSafe renamedSafe
    pairSafe _).trans ?_
  refine (congrArg (fun law => SFinite.bind law _) ?_).trans
    (congrArg (SFinite.bind _) (Hom.ext fun value => ?_))
  · exact congrArg (Laws.embed .sfin (space block))
      (rename_at blockStep blockSafe Renaming.keepUnder renamedSafe _ _
        (Space.Renaming.renamed_agreement (Renaming.weaken current)
          ((state, input) : (environment (current :: context)).Carrier) input (fun _ => rfl) _))
  · exact ((congrArg (Laws.embed .prob _)
      (Ch.Meaning.Safe.Rules.ret_everywhere_of _ pairSafe (Safe.pair (Safe.var _) (Safe.var _))
        _)).trans (Ch.Meaning.Space.Laws.embed_unit .prob _)).trans
      (congrArg (SFinite.pure _)
        ((Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _) _).trans
          (congr (congrArg Prod.mk (Safe.Values.var_apply _ _ _)) (Safe.Values.var_apply _ _ _))))

/-- The block move's law at a pair: the move's law at the block with the kept
part beneath it, its result beside the kept part. -/
theorem blockMove_law {move : Code (block :: rest :: context) .prob block}
    (moveSafe : Safe move Measure.Set.univ) (safe : Safe (Code.blockMove move) Measure.Set.univ)
    (kept : (space rest).Carrier) (value : (space block).Carrier)
    (input : (environment context).Carrier) :
    Laws.embed .prob _ (meaning (Code.blockMove move) safe
        (((kept, value), input) : (environment (.product rest block :: context)).Carrier)) =
      SFinite.bind
        (Laws.embed .prob _ (meaning move moveSafe
          ((value, kept, input) : (environment (block :: rest :: context)).Carrier)))
        (beside kept) := by
  have keptSafe : Safe (Phrase.ret (Val.fst (.var .head)) :
      Code (.product rest block :: context) .prob rest) Measure.Set.univ :=
    Safe.ret (Safe.projectFirst (Safe.var _))
  have oldSafe : Safe (Phrase.ret (Val.snd (.var (.tail .head))) :
      Code (rest :: .product rest block :: context) .prob block) Measure.Set.univ :=
    Safe.ret (Safe.projectSecond (Safe.var _))
  have renamedSafe : Safe (move.rename Renaming.blockUnder :
      Code (block :: rest :: .product rest block :: context) .prob block) Measure.Set.univ :=
    Safe.rename move Renaming.blockUnder moveSafe
  have pairSafe : Safe (Phrase.ret (Phrase.pair (.var (.tail (.tail .head))) (.var .head)) :
      Code (block :: block :: rest :: .product rest block :: context) .prob (.product rest block))
      Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have movedSafe := Safe.bind renamedSafe pairSafe
  have oldBound := Safe.bind oldSafe movedSafe
  refine (bind_embed_everywhere _ _ safe keptSafe oldBound
    (((kept, value), input) : (environment (.product rest block :: context)).Carrier)).trans ?_
  rw [show Laws.embed .prob (space rest) (meaning (Phrase.ret (Val.fst (.var .head))) keptSafe
        (((kept, value), input) : (environment (.product rest block :: context)).Carrier)) =
      SFinite.pure (space rest) kept from
    ((congrArg (Laws.embed .prob (space rest))
      (Ch.Meaning.Safe.Rules.ret_everywhere_of _ keptSafe (Safe.projectFirst (Safe.var _)) _)).trans
      (Ch.Meaning.Space.Laws.embed_unit .prob _)).trans
      (congrArg (SFinite.pure _)
        ((Ch.Meaning.Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
          (congrArg Prod.fst (Safe.Values.var_apply Var.head (Safe.var _)
            (((kept, value), input) :
              (environment (.product rest block :: context)).Carrier))))), SFinite.pure_bind]
  refine (bind_embed_everywhere _ _ oldBound oldSafe movedSafe _).trans ?_
  refine (congrArg (fun law => SFinite.bind law _)
    (((congrArg (Laws.embed .prob (space block))
      (Ch.Meaning.Safe.Rules.ret_everywhere_of _ oldSafe (Safe.projectSecond (Safe.var _))
        _)).trans (Ch.Meaning.Space.Laws.embed_unit .prob _)).trans
      (congrArg (SFinite.pure _)
        ((Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
          (congrArg Prod.snd (Safe.Values.var_apply (Var.tail Var.head) (Safe.var _)
            ((kept, (kept, value), input) :
              (environment (rest :: .product rest block :: context)).Carrier))))))).trans ?_
  refine (SFinite.pure_bind value _).trans ?_
  refine (bind_embed_everywhere _ _ movedSafe renamedSafe pairSafe _).trans ?_
  refine (congrArg (fun law => SFinite.bind law _) ?_).trans
    (congrArg (SFinite.bind _) (Hom.ext fun moved => ?_))
  · exact congrArg (Laws.embed .prob (space block))
      (rename_at move moveSafe Renaming.blockUnder renamedSafe _ _
        (Space.Renaming.renamed_agreement (Renaming.lift (Renaming.weaken (.product rest block)))
          ((kept, (kept, value), input) :
            (environment (rest :: .product rest block :: context)).Carrier)
          ((kept, input) : (environment (rest :: context)).Carrier)
          (Space.Renaming.renamed_agreement (Renaming.weaken (.product rest block))
            (((kept, value), input) : (environment (.product rest block :: context)).Carrier)
            input (fun _ => rfl) kept) value))
  · exact ((congrArg (Laws.embed .prob _)
      (Ch.Meaning.Safe.Rules.ret_everywhere_of _ pairSafe (Safe.pair (Safe.var _) (Safe.var _))
        _)).trans (Ch.Meaning.Space.Laws.embed_unit .prob _)).trans
      (congrArg (SFinite.pure _)
        ((Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _) _).trans
          (congr (congrArg Prod.mk (Safe.Values.var_apply _ _ _)) (Safe.Values.var_apply _ _ _))))

/-- A move of the block that keeps the block step's law at every kept value
is absorbed by the keep-block step: the step's law from any state, followed
by the block move, is the step's law. -/
theorem keepBlock_absorbs {keep : Val (current :: context) rest}
    {blockStep : Code (rest :: context) .sfin block}
    {move : Code (block :: rest :: context) .prob block}
    (keepSafe : Safe keep Measure.Set.univ) (blockSafe : Safe blockStep Measure.Set.univ)
    (moveSafe : Safe move Measure.Set.univ)
    (stepSafe : Safe (Code.keepBlock keep blockStep) Measure.Set.univ)
    (movedSafe : Safe (Code.blockMove move) Measure.Set.univ)
    (input : (environment context).Carrier)
    (fiber : ∀ kept : (space rest).Carrier,
      Invariant
        (Laws.embed .sfin _ (meaning blockStep blockSafe
          ((kept, input) : (environment (rest :: context)).Carrier)))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning move moveSafe))
          ((kept, input) : (environment (rest :: context)).Carrier)))
    (state : (space current).Carrier) :
    SFinite.bind
        (Laws.embed .sfin _ (meaning (Code.keepBlock keep blockStep) stepSafe
          ((state, input) : (environment (current :: context)).Carrier)))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (Code.blockMove move) movedSafe))
          input) =
      Laws.embed .sfin _ (meaning (Code.keepBlock keep blockStep) stepSafe
        ((state, input) : (environment (current :: context)).Carrier)) := by
  rw [keepBlock_law keepSafe blockSafe stepSafe state input, SFinite.bind_assoc]
  have moves : ∀ kept : (space rest).Carrier,
      Hom.comp
          (SFinite.extend (sectionLaw
            (Hom.comp (Laws.embed .prob _) (meaning (Code.blockMove move) movedSafe)) input))
          (beside (block := block) kept) =
        Hom.comp (SFinite.extend (beside kept))
          (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning move moveSafe))
            ((kept, input) : (environment (rest :: context)).Carrier)) := fun kept =>
    Hom.ext fun value =>
      (SFinite.pure_bind _ _).trans (blockMove_law moveSafe movedSafe kept value input)
  rw [moves, ← SFinite.bind_assoc]
  have fixed : SFinite.bind _ _ = _ := fiber (meaning keep keepSafe
    ((state, input) : (environment (current :: context)).Carrier))
  exact congrArg (fun law => SFinite.bind law (beside _)) fixed

/-- The keep-block step is safe where its parts are. -/
theorem keepBlock_safe {keep : Val (current :: context) rest}
    {blockStep : Code (rest :: context) .sfin block} (keepSafe : Safe keep Measure.Set.univ)
    (blockSafe : Safe blockStep Measure.Set.univ) :
    Safe (Code.keepBlock keep blockStep) Measure.Set.univ :=
  Safe.bind (Safe.ret keepSafe)
    (Safe.bind (Safe.rename blockStep Renaming.keepUnder blockSafe)
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))

/-- The block move is safe where the move is. -/
theorem blockMove_safe {move : Code (block :: rest :: context) .prob block}
    (moveSafe : Safe move Measure.Set.univ) : Safe (Code.blockMove move) Measure.Set.univ :=
  Safe.bind (Safe.ret (Safe.projectFirst (Safe.var _)))
    (Safe.bind (Safe.ret (Safe.projectSecond (Safe.var _)))
      (Safe.bind (Safe.rename move Renaming.blockUnder moveSafe)
        (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))

variable {row : Ty} {X : Core.Law.QSpace} {encode : Hom X (environment context)}
  {count : Nat} [NeZero count]

/-- A law answer's target is safe everywhere. -/
theorem target_safe {grade : Grade} {ty : Ty} {program : Code context grade ty}
    {request : Core.Request (Core.Law.LawFamily (environment context) (space ty))}
    (answer : Core.Law.LawAnswer request program) :
    Safe program Measure.Set.univ := by
  obtain ⟨safe, _⟩ := answer.denotation
  exact safe

/-- An invariant answer's kernel is safe everywhere. -/
theorem kernel_safe {grade : Grade} {target : Code context grade current}
    (answer : Core.Law.LawAnswer
      (invariantAt encode current) target) :
    Safe answer.exhibit Measure.Set.univ := by
  obtain ⟨safe, _⟩ := answer.realization
  exact safe

/-- A move of the block that keeps the block step's law at every kept value
keeps any law followed by the keep-block step. The premise is an invariant
answer for the block step, the kept part beneath the block; its kernel runs
on the block with the kept part fixed, and the source is not read. -/
@[macro_inline] def keptAt {left : Grade} {source : Code context left current}
    {keep : Val (current :: context) rest} {blockStep : Code (rest :: context) .sfin block}
    (sourceSafe : Safe source Measure.Set.univ) (keepSafe : Safe keep Measure.Set.univ)
    (fiber : Core.Law.LawAnswer
      (invariantAt (extendEncoding rest encode) block) blockStep) :
    Core.Law.LawAnswer
      (invariantAt encode (.product rest block))
      (.bind source (Code.keepBlock keep blockStep)) where
  exhibit := Code.blockMove fiber.exhibit
  holds := by
    obtain ⟨_, _, ⟨blockSafe, rfl⟩, fiberSatisfied, ⟨moveSafe, rfl⟩⟩ := fiber.holds
    have stepSafe := keepBlock_safe keepSafe blockSafe
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.bind sourceSafe stepSafe), fun x => ?_,
      ⟨blockMove_safe moveSafe, rfl⟩⟩
    have reading := bind_embed_everywhere source (Code.keepBlock keep blockStep)
      (Safe.bind sourceSafe stepSafe) sourceSafe stepSafe (encode x)
    refine ((congrArg (fun law => SFinite.bind law _) reading).trans ?_).trans reading.symm
    rw [SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun state => ?_
    exact keepBlock_absorbs keepSafe blockSafe moveSafe stepSafe (blockMove_safe moveSafe)
      (encode x) (fun kept => fiberSatisfied (kept, x)) state

/-- Block rejuvenation after each row of a loop whose step keeps part of the
state and draws a block beside it. The premise is an invariant answer for the
block step in its own context, the kept part and the row beneath the block,
so one answer serves every row, and no law of a prefix is asked. -/
@[macro_inline] def blockAt {initial : Code context .sfin (.product rest block)}
    {keep : Val (.product rest block :: row :: context) rest}
    {blockStep : Code (rest :: row :: context) .sfin block} {rows : Val context (.list row)}
    (initialSafe : Safe initial Measure.Set.univ) (keepSafe : Safe keep Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode (.product rest block) count) initial)
    (stepper : StepAnswer (extendEncoding row encode) count count (Code.keepBlock keep blockStep))
    (fiber : Core.Law.LawAnswer
      (invariantAt (extendEncoding rest (extendEncoding row encode)) block) blockStep) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode (.product rest block) count)
      (Code.foldM initial ((Code.keepBlock keep blockStep).rename swap) rows) :=
  Fold.absorbedAt initialSafe
    (Safe.renameOn (Code.keepBlock keep blockStep) swap (fun _ => trivial)
      (keepBlock_safe keepSafe (target_safe fiber)))
    rowsSafe (blockMove_safe (kernel_safe fiber)) population
    { exhibit := stepper.exhibit
      holds := by
        rw [Fold.rename_swap_swap]
        exact stepper.holds }
    (Rejuvenate.kernelStepAt count (blockMove_safe (kernel_safe fiber)))
    fun x value law => by
      have blockSafe := target_safe fiber
      have moveSafe := kernel_safe fiber
      have stepSafe := keepBlock_safe keepSafe blockSafe
      have fixed := fiber.satisfaction
      obtain ⟨_, kernelReading⟩ := fiber.realization
      rw [kernelReading, fiber.target_of (Core.Law.lawDenotation blockStep blockSafe)] at fixed
      have stepAt : ∀ state : (space (.product rest block)).Carrier,
          stepKernel ((Code.keepBlock keep blockStep).rename swap)
              (Safe.renameOn (Code.keepBlock keep blockStep) swap (fun _ => trivial) stepSafe)
              (encode x) value state =
            Laws.embed .sfin _ (meaning (Code.keepBlock keep blockStep) stepSafe
              ((state, value, encode x) :
                (environment (.product rest block :: row :: context)).Carrier)) :=
        fun state => congrArg (Laws.embed .sfin _)
          (rename_at (Code.keepBlock keep blockStep) stepSafe swap _ (value, state, encode x)
            (state, value, encode x) (swap_agreement value state (encode x)))
      change SFinite.bind (SFinite.bind law _) _ = SFinite.bind law _
      rw [SFinite.bind_assoc]
      refine congrArg (SFinite.bind law) (Hom.ext fun state => ?_)
      refine (congrArg (fun source => SFinite.bind source _) (stepAt state)).trans ?_
      exact (keepBlock_absorbs keepSafe blockSafe moveSafe stepSafe (blockMove_safe moveSafe)
        ((value, encode x) : (environment (row :: context)).Carrier)
        (fun kept => fixed (kept, (value, x))) state).trans (stepAt state).symm

end RePPL.Inference.SMC.Population.Block
