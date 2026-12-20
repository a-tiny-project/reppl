module

public import RePPL.Inference.SMC.Population.Ancestor
public import RePPL.Inference.SMC.Population.Conditional
public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Ch.Meaning.Safe.Images.Lookup

@[expose] public section

set_option autoImplicit false

/-!
# Particle Gibbs at the law

A particle Gibbs step draws a marked population around the current value
from a conditional program, redraws the mark from the weights and reads the
marked value (`gibbsProgram`). The read (`readProgram`) draws one ancestor
and returns its value; it does not look at the old mark and forms no new
marked population.

The step keeps a target whenever the conditional program's law is a
conditional law of the target along the lane-share marking
(`particleGibbsAt`): `ConditionalLaw.reading_invariant`, with the read's
unbiasedness (`Population.Ancestor.mark_ancestor`). The conditional kernel
has mass one because it is probability code. The target may be unnormalized,
and no type is first-order.

The conditional law is the premise. Conditional sequential Monte Carlo
supplies one by composing conditional steps
(`Probability.QuasiBorel.SFinite.ConditionalStep`), delivered as a conditional
population (`Population.Conditional.conditionalAt`); `gibbsAt` reads one as
the invariant kernel.
-/

namespace RePPL.Inference.SMC.Invariant.ParticleGibbs

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Images (pairRead pairRead_safe pairRead_lookup)
open Forms.Population (populationTy ancestorDraw)
open Population.Marked (markedTy mark reference)
open Population.Resample (weights values ancestor_safe ancestor_meaning)
open MCMC.Invariant.Law (sectionLaw invariantAt)

variable {context : Ctx} {current : Ty} (count : Nat)

/-- The ancestor draw's context read from a marked population: the old mark
as the child, the population as the draws. -/
abbrev markRead :
    Substitution (.index [count] :: populationTy count current :: context)
      (markedTy count current :: context) :=
  pairRead (first := populationTy count current) (second := .index [count])

/-- The value of the selected lane of a marked population. -/
def readValue : Val (.index [count] :: markedTy count current :: context) current :=
  ch% marked, index ⊢ marked.1[index].1

theorem readValue_safe :
    Safe (readValue (context := context) (current := current) count) Measure.Set.univ :=
  Safe.projectFirst (Safe.tensorIndex (Safe.projectFirst (Safe.var _)) (Safe.var _))

variable [NeZero count]

/-- Redraw the mark from the weights and read the marked value. -/
def readProgram : Code (markedTy count current :: context) .prob current :=
  let select := (ancestorDraw count).subst (markRead count)
  ch% marked ⊢ do
    let index ← select
    return marked.1[index].1

theorem draw_safe :
    Safe ((ancestorDraw count).subst (markRead (context := context) (current := current) count))
      Measure.Set.univ :=
  Safe.subst (ancestorDraw count) (markRead count) (fun boundVar => pairRead_safe boundVar)
    (ancestor_safe count)

theorem read_safe :
    Safe (readProgram (context := context) (current := current) count) Measure.Set.univ :=
  Safe.bind (draw_safe count) (Safe.ret (readValue_safe count))

/-- The read's law: the value at one ancestor of the marked population. -/
theorem read_meaning (input : (environment context).Carrier)
    (marked : (space (markedTy count current)).Carrier) :
    meaning (readProgram count) (read_safe count) (marked, input) =
      Probability.map (values count marked.1)
        (Space.Primitive.categoricalValue count (weights count marked.1)) := by
  erw [bind_apply_everywhere _ _ _ (draw_safe count) (Safe.ret (readValue_safe count)),
    Laws.sequence_apply]
  have reading := subst_at (ancestorDraw count) (ancestor_safe count) (markRead count)
    (fun boundVar => pairRead_safe boundVar) (draw_safe count)
    (marked, input) (marked.2, marked.1, input)
    (fun boundVar => pairRead_lookup input marked boundVar)
  change Probability.bind
    (meaning ((ancestorDraw count).subst (markRead count)) _ (marked, input)) _ = _
  rw [reading, ancestor_meaning count input marked.1 marked.2]
  apply congrArg (Probability.bind _)
  apply Hom.ext
  intro selected
  change meaning (.ret (readValue count)) _ (selected, marked, input) =
    Probability.pure (space current) (values count marked.1 selected)
  rw [Safe.Rules.ret_everywhere_of _ _ (readValue_safe count)]
  apply congrArg (Probability.pure _)
  unfold readValue
  erw [Safe.Rules.projectFirst_apply _ _
      (Safe.tensorIndex (Safe.projectFirst (Safe.var _)) (Safe.var _)),
    Safe.Rules.tensorIndex_apply _ _ _ (Safe.projectFirst (Safe.var _)) (Safe.var _),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- The read as a kernel on marked populations, at one environment. -/
noncomputable def readKernel (input : (environment context).Carrier) :
    Hom (space (markedTy count current)) (SFinite.object (space current)) :=
  sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (readProgram count) (read_safe count))) input

/-- A particle Gibbs step: a marked population around the current value, then
the read. -/
def gibbsProgram (conditional : Code (current :: context) .prob (markedTy count current)) :
    Code (current :: context) .prob current :=
  ch% do
    let marked ← conditional
    (readProgram count).rename (Renaming.lift (Renaming.weaken current))

theorem gibbs_safe {conditional : Code (current :: context) .prob (markedTy count current)}
    (conditionalSafe : Safe conditional Measure.Set.univ) :
    Safe (gibbsProgram count conditional) Measure.Set.univ :=
  Safe.bind conditionalSafe (Safe.rename (readProgram count) _ (read_safe count))

/-- The step's law from a value: the conditional program's law there, bound
to the read. -/
theorem gibbs_law {conditional : Code (current :: context) .prob (markedTy count current)}
    (conditionalSafe : Safe conditional Measure.Set.univ)
    (input : (environment context).Carrier) (value : (space current).Carrier) :
    Laws.embed .prob (space current)
        (meaning (gibbsProgram count conditional) (gibbs_safe count conditionalSafe)
          ((value, input) : (environment (current :: context)).Carrier)) =
      SFinite.bind
        (Laws.embed .prob _ (meaning conditional conditionalSafe
          ((value, input) : (environment (current :: context)).Carrier)))
        (readKernel count input) := by
  refine (bind_embed_everywhere conditional _ (gibbs_safe count conditionalSafe) conditionalSafe
    (Safe.rename (readProgram count) _ (read_safe count)) (value, input)).trans ?_
  refine SFinite.bind_congr rfl fun marked => ?_
  exact congrArg (Laws.embed .prob (space current))
    (rename_at (readProgram count) (read_safe count) (Renaming.lift (Renaming.weaken current)) _
      (marked, value, input) (marked, input)
      (Ch.Meaning.Space.Renaming.renamed_agreement (Renaming.weaken current) (value, input) input
        (fun _ => rfl) marked))

variable {X : Core.Law.QSpace} {encode : Hom X (environment context)}

/-- Particle Gibbs keeps a target whose conditional law, along the lane-share
marking, the conditional program has at every parameter. -/
@[macro_inline] def particleGibbsAt {grade : Grade} {target : Code context grade current}
    {conditional : Code (current :: context) .prob (markedTy count current)}
    (targetSafe : Safe target Measure.Set.univ)
    (conditionalSafe : Safe conditional Measure.Set.univ)
    (law : ∀ x, ∃ draws : SFinite.Law (space (populationTy count current)),
      SFinite.ConditionalLaw (mark count current) (reference count current) draws
        (Laws.embed grade (space current) (meaning target targetSafe (encode x)))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning conditional conditionalSafe))
          (encode x))) :
    Core.Law.LawAnswer
      (invariantAt encode current) target where
  exhibit := gibbsProgram count conditional
  holds := by
    refine ⟨_, _, Core.Law.lawDenotation _ targetSafe, fun x => ?_,
      ⟨gibbs_safe count conditionalSafe, rfl⟩⟩
    obtain ⟨draws, conditionalLaw⟩ := law x
    have invariant := conditionalLaw.reading_invariant
      (fun point => SFinite.ofProbability_probability _) (readKernel count (encode x)) (by
        rw [Population.Marked.marked_reads, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun population => ?_
        exact Population.Ancestor.mark_ancestor count (readKernel count (encode x)) population
          fun lane => (congrArg (Laws.embed .prob (space current))
            (read_meaning count (encode x) (population, (lane, ())))).trans
              (SFinite.ofProbability_map _ _))
    refine Eq.trans (SFinite.bind_congr rfl fun value => ?_) invariant
    exact gibbs_law count conditionalSafe (encode x) value

/-- A conditional population for a target answers its invariant request: the
particle Gibbs step around the delivered conditional program. The forward
program is forgotten: any conditioned population serves. -/
@[macro_inline] def gibbsAt {grade : Grade} {target : Code context grade current}
    {forward : Code context .prob (populationTy count current)}
    (held : Population.Conditional.ConditionalAnswer encode count forward target) :
    Core.Law.LawAnswer
      (invariantAt encode current) target where
  exhibit := gibbsProgram count held.exhibit
  holds := by
    obtain ⟨_, _, ⟨targetSafe, rfl⟩, ⟨_, law⟩, ⟨conditionalSafe, rfl⟩⟩ := held.holds
    exact (particleGibbsAt count targetSafe conditionalSafe fun x => ⟨_, law x⟩).holds

end RePPL.Inference.SMC.Invariant.ParticleGibbs
