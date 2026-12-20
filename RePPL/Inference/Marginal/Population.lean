module

public import RePPL.Api
public import RePPL.Inference.Marginal
public import RePPL.Inference.SMC.Loop
public import RePPL.Inference.SMC.Population.Replicate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Syntax
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel Probability.Measure
open RePPL.Inference.Core.Law (LawAnswer QSpace)
open RePPL.Inference.Exact.Law (weightedSamplerAt)
open RePPL.Inference.SMC.Population.Law (weightedPopulationAt)
open Inference.SMC.Loop

variable {Γ : Ctx} {A : Ty} {X : QSpace} {encode : Hom X (environment Γ)}
  {count : Nat} [NeZero count]

def Collapse.population :
    (collapse : Collapse Γ A) → collapse.grade = .sfin →
    LawAnswer (weightedPopulationAt encode collapse.result count) collapse.residual →
    LawAnswer
      (weightedSamplerAt (Inference.Weighted.Law.extendEncoding collapse.result encode) A)
      collapse.readback →
    LawAnswer (weightedPopulationAt encode A count)
      collapse.program
  | ⟨_, _, _, _, _⟩, rfl, residual, readback =>
      populationBindAt residual readback

namespace Collapsed

variable {g : Grade} {source : Code Γ g A}

/-- Run a replacement readback at each state in a weighted population
for the s-finite residual. The proof `refines` establishes that the replacement
preserves the conditional law. The input map, lane count and weights stay fixed.

Use `collapsed.populationWith refines (residual := residualPop)`. -/
@[api marginalization, macro_inline] def populationWith (collapsed : Collapsed source)
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    (sfinite : collapsed.exhibit.grade = .sfin := by rfl)
    (residual : LawAnswer (weightedPopulationAt encode collapsed.exhibit.result count)
      collapsed.exhibit.residual) :
    LawAnswer (weightedPopulationAt encode A count) source :=
  collapsed.answer (collapsed.exhibit.population sfinite residual
    (collapsed.readbackAt refines))

/-- Run the normalized readback at each state in a weighted population
for the s-finite residual. Each lane retains its weight. Its intermediate
state can have any Church type, including a function.

Use `collapsed.population (residual := residualPop)` to obtain a
population for the source. -/
@[api marginalization, macro_inline] def population (collapsed : Collapsed source)
    (sfinite : collapsed.exhibit.grade = .sfin := by rfl)
    (residual : LawAnswer (weightedPopulationAt encode collapsed.exhibit.result count)
      collapsed.exhibit.residual) :
    LawAnswer (weightedPopulationAt encode A count) source :=
  collapsed.populationWith (Ch.Meaning.Rewrite.LawRefines.refl _) sfinite residual

def batchedSub {Γ : Ctx} {R : Ty} : Substitution (R :: Γ) (.product R (.real .nonneg) :: Γ)
  | _, .head => .projectFirst (.var .head)
  | _, .tail v => .var (.tail v)

theorem batchedSub_safe {Γ : Ctx} {R : Ty} :
    ∀ {ty : Ty} (v : Var (R :: Γ) ty), Safe (batchedSub (Γ := Γ) (R := R) v) Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail _ => Safe.var _

/-- One conditional posterior draw lane given a `(stat, weight)` pair from the
residual weighted sampler: draws from `readback` at `stat` and pairs with `weight`. -/
def batchedLaneDraw {Γ : Ctx} {R A : Ty} (readback : Code (R :: Γ) .prob A) :
    Code (.product R (.real .nonneg) :: Γ) .prob (.product A (.real .nonneg)) :=
  let draw := readback.subst batchedSub
  ch% weighted ⊢ do
    let value ← draw
    return (value, weighted.2)

theorem batchedLaneDraw_safe {Γ : Ctx} {R A : Ty} {readback : Code (R :: Γ) .prob A}
    (readSafe : Safe readback Set.univ) :
    Safe (batchedLaneDraw readback) Set.univ :=
  Safe.bind (Safe.subst readback batchedSub batchedSub_safe readSafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))

/-- Runs `residualSampler` once to obtain `(stat, weight)`, then draws `count`
independent conditional posterior samples from `readback` at `stat`, each paired
with `weight`. -/
def batchedProgram (count : Nat) {Γ : Ctx} {R A : Ty}
    (residualSampler : Code Γ .prob (.product R (.real .nonneg)))
    (readback : Code (R :: Γ) .prob A) :
    Code Γ .prob (.tensor [count] (.product A (.real .nonneg))) :=
  let lanes := batchedLaneDraw readback
  ch% do
    let weighted ← residualSampler
    RePPL.Inference.SMC.Forms.Population.replicateProgram count lanes

theorem batchedProgram_safe (count : Nat) {Γ : Ctx} {R A : Ty}
    {residualSampler : Code Γ .prob (.product R (.real .nonneg))}
    {readback : Code (R :: Γ) .prob A}
    (resSafe : Safe residualSampler Set.univ)
    (readSafe : Safe readback Set.univ) :
    Safe (batchedProgram count residualSampler readback) Set.univ :=
  Safe.bind resSafe
    (RePPL.Inference.SMC.Population.Replicate.replicate_safe count (batchedLaneDraw_safe readSafe))

private theorem batchedLaneDraw_weighted {Γ : Ctx} {R A : Ty} {readback : Code (R :: Γ) .prob A}
    (readSafe : Safe readback Set.univ)
    (stat : (space R).Carrier) (weight : (space (.real .nonneg)).Carrier)
    (input : (environment Γ).Carrier) :
    SFinite.bind
        (SFinite.ofProbability
          (Safe.Meaning.meaning (batchedLaneDraw readback) (batchedLaneDraw_safe readSafe)
            ((stat, weight), input)))
        (SFinite.weightedLane (space A)) =
      SFinite.scale (space A)
        (Ch.Meaning.Space.Types.finiteWeight weight,
          Marginal.law readback readSafe (stat, input)) := by
  have subSafe : Safe (readback.subst batchedSub) Set.univ :=
    Safe.subst readback batchedSub batchedSub_safe readSafe
  have retSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (A :: .product R (.real .nonneg) :: Γ) .prob (.product A (.real .nonneg))) Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  change SFinite.bind (Marginal.law (batchedLaneDraw readback) (batchedLaneDraw_safe readSafe)
      ((stat, weight), input)) (SFinite.weightedLane (space A)) = _
  unfold batchedLaneDraw
  rw [Marginal.law_bind _ _ (batchedLaneDraw_safe readSafe) subSafe retSafe ((stat, weight), input),
    SFinite.bind_assoc]
  have hSub : Marginal.law (readback.subst batchedSub) subSafe ((stat, weight), input) =
      Marginal.law readback readSafe (stat, input) :=
    congrArg (Space.Monad.Laws.embed .prob (space A))
      (Safe.Meaning.subst_at readback readSafe batchedSub batchedSub_safe subSafe
        ((stat, weight), input) (stat, input) fun
        | .head => (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
            (congrArg Prod.fst (Safe.Values.var_apply
              (.head : Var (.product R (.real .nonneg) :: Γ) _) (Safe.var _) ((stat, weight), input)))
        | .tail v => Safe.Values.var_apply _ _ _)
  rw [hSub]
  have hInner :
      Hom.comp (SFinite.extend (SFinite.weightedLane (space A)))
          (Hom.comp (Marginal.law (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
            retSafe)
            (Space.pair (Hom.identity (space A))
              (Hom.constant (space A) (environment (.product R (.real .nonneg) :: Γ))
                ((stat, weight), input)))) =
        Hom.comp (SFinite.scale (space A))
          (Space.pair
            (Hom.constant (space A) SFinite.weightSpace (Ch.Meaning.Space.Types.finiteWeight weight))
            (SFinite.unit (space A))) := by
    apply Hom.ext
    intro value
    show SFinite.bind (Marginal.law _ retSafe (value, (stat, weight), input))
        (SFinite.weightedLane (space A)) = _
    rw [Marginal.law_ret _ retSafe (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
      SFinite.pure_bind,
      Safe.Rules.pair_apply _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
        (Safe.var _) (Safe.projectSecond (Safe.var _)),
      Safe.Values.var_apply,
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
    rfl
  rw [hInner, ← SFinite.bind_weight, SFinite.weight_const, ← SFinite.scale_bind, SFinite.bind_unit]

/-- Sample one residual state and its weight, then run a replacement
readback independently `count` times at that state. The proof `refines`
establishes that the replacement preserves the conditional law. -/
@[api marginalization, macro_inline] def weightedBatchWith (collapsed : Collapsed source) (count : Nat) [NeZero count]
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    {X : QSpace} {encode : Hom X (environment Γ)}
    (residual : LawAnswer (weightedSamplerAt encode collapsed.exhibit.result) collapsed.exhibit.residual) :
    LawAnswer (weightedPopulationAt encode A count) source where
  exhibit := batchedProgram count residual.exhibit readback
  holds := by
    obtain ⟨resTarget, resWitness, resDenotes, resSat, resSafe, resReal⟩ := residual.holds
    obtain ⟨resCodeSafe, rfl⟩ := resDenotes
    obtain ⟨readSafe, readSame⟩ := refines.meaning collapsed.readbackSafe
    have progSafe := batchedProgram_safe count resSafe readSafe
    refine ⟨Marginal.law source collapsed.sourceSafe,
      Hom.comp (Space.Monad.Laws.embed .prob _)
        (Safe.Meaning.meaning (batchedProgram count residual.exhibit readback) progSafe),
      Inference.Core.Law.lawDenotation source collapsed.sourceSafe, ?_, progSafe, rfl⟩
    refine (RePPL.Inference.SMC.Population.Law.sat_weightedPopulationAt_empirical encode A count _ _).mpr ?_
    intro x
    show SFinite.bind (SFinite.ofProbability _)
        (Hom.comp (SFinite.empirical (space A) count (Nat.pos_of_neZero count))
          (RePPL.Inference.SMC.Population.Law.lanes count A)) = _
    rw [← SFinite.bind_map, ← SFinite.ofProbability_map]
    apply RePPL.Inference.SMC.Population.Replicate.empiricalBarycenter_of_marginals
      (Nat.pos_of_neZero count)
    intro lane
    have repSafe := RePPL.Inference.SMC.Population.Replicate.replicate_safe count
      (batchedLaneDraw_safe readSafe)
    have laneEq :
        Probability.map (SFinite.laneAt (space A) lane)
            (Probability.map (RePPL.Inference.SMC.Population.Law.lanes count A)
              (Safe.Meaning.meaning (batchedProgram count residual.exhibit readback) progSafe
                (encode x))) =
          Probability.bind (Safe.Meaning.meaning residual.exhibit resSafe (encode x))
            (Hom.comp (Safe.Meaning.meaning (batchedLaneDraw readback) (batchedLaneDraw_safe readSafe))
              (Space.pair (Hom.identity _)
                (Hom.constant _ (environment Γ) (encode x)))) := by
      rw [← Hom.comp_apply, ← Probability.map_comp]
      change Probability.map _
        (Safe.Meaning.meaning (Code.bind residual.exhibit
          (RePPL.Inference.SMC.Forms.Population.replicateProgram count (batchedLaneDraw readback)))
          progSafe (encode x)) = _
      rw [Safe.Meaning.bind_apply_everywhere residual.exhibit _ progSafe resSafe repSafe (encode x),
        Space.Monad.Laws.sequence_apply]
      dsimp only [Space.Monad.Laws.widenLeft, Space.Monad.Laws.widenRight,
        Space.Monad.Laws.bind, Syntax.Type.Grade.join]
      rw [Probability.map_bind]
      congr 1
      apply Hom.ext
      intro sw
      exact RePPL.Inference.SMC.Population.Replicate.replicate_lane count
        (batchedLaneDraw_safe readSafe) (sw, encode x) lane
    rw [laneEq]
    have embedBind :
        SFinite.ofProbability (Probability.bind (Safe.Meaning.meaning residual.exhibit resSafe (encode x))
            (Hom.comp (Safe.Meaning.meaning (batchedLaneDraw readback) (batchedLaneDraw_safe readSafe))
              (Space.pair (Hom.identity _) (Hom.constant _ (environment Γ) (encode x))))) =
          SFinite.bind (SFinite.ofProbability (Safe.Meaning.meaning residual.exhibit resSafe (encode x)))
            (Hom.comp (SFinite.ofProbabilityHom _)
              (Hom.comp (Safe.Meaning.meaning (batchedLaneDraw readback) (batchedLaneDraw_safe readSafe))
                (Space.pair (Hom.identity _) (Hom.constant _ (environment Γ) (encode x))))) :=
      SFinite.ofProbability_bind _ _
    rw [embedBind, SFinite.bind_assoc]
    have resWeighted :
        SFinite.bind (SFinite.ofProbability (Safe.Meaning.meaning residual.exhibit resSafe (encode x)))
            (SFinite.weightedLane (space collapsed.exhibit.result)) =
          Marginal.law collapsed.exhibit.residual collapsed.residualSafe (encode x) := by
      have satX := resSat x
      rw [resReal] at satX
      exact satX
    have collapseEq :
        Marginal.law source collapsed.sourceSafe (encode x) =
          SFinite.bind (Marginal.law collapsed.exhibit.residual collapsed.residualSafe (encode x))
            (Hom.comp (Marginal.law collapsed.exhibit.readback collapsed.readbackSafe)
              (Space.pair (Hom.identity _) (Hom.constant _ (environment Γ) (encode x)))) :=
      (collapsed.law (encode x)).trans
        (Marginal.law_bind collapsed.exhibit.residual collapsed.exhibit.readback
          collapsed.programSafe collapsed.residualSafe collapsed.readbackSafe (encode x))
    rw [collapseEq, ← resWeighted, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun sw => ?_
    obtain ⟨stat, weight⟩ := sw
    have lhsAt :
        SFinite.bind
            (SFinite.ofProbability (Safe.Meaning.meaning (batchedLaneDraw readback)
              (batchedLaneDraw_safe readSafe) ((stat, weight), encode x)))
            (SFinite.weightedLane (space A)) =
          SFinite.scale (space A)
            (Ch.Meaning.Space.Types.finiteWeight weight,
              Marginal.law collapsed.exhibit.readback collapsed.readbackSafe (stat, encode x)) := by
      refine (batchedLaneDraw_weighted readSafe stat weight (encode x)).trans ?_
      refine congrArg (fun law => SFinite.scale (space A) (Ch.Meaning.Space.Types.finiteWeight weight, law)) ?_
      exact congrArg (Space.Monad.Laws.embed .prob (space A))
        (congrArg (fun f => f (stat, encode x)) readSame)
    refine lhsAt.trans ?_
    show SFinite.scale (space A) (Ch.Meaning.Space.Types.finiteWeight weight,
        Marginal.law collapsed.exhibit.readback collapsed.readbackSafe (stat, encode x)) =
      SFinite.bind (SFinite.scale (space collapsed.exhibit.result)
          (Ch.Meaning.Space.Types.finiteWeight weight,
            SFinite.pure (space collapsed.exhibit.result) stat))
        (Hom.comp (Marginal.law collapsed.exhibit.readback collapsed.readbackSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ (environment Γ) (encode x))))
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    rfl

@[macro_inline] def weightedBatchAtWith (collapsed : Collapsed source) (count : Nat) [NeZero count]
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    {X : QSpace} {encode : Hom X (environment Γ)} :=
  collapsed.weightedBatchWith count refines (encode := encode)

/-- Sample one residual state and its weight, then run the normalized
readback independently `count` times at that state.

Use `collapsed.weightedBatch count residualAnswer` to share the work of
the residual sampler across all lanes. -/
@[api marginalization, macro_inline] def weightedBatch (collapsed : Collapsed source)
    (count : Nat) [NeZero count]
    (residual : LawAnswer (weightedSamplerAt encode collapsed.exhibit.result) collapsed.exhibit.residual) :
    LawAnswer (weightedPopulationAt encode A count) source :=
  collapsed.weightedBatchWith count (Ch.Meaning.Rewrite.LawRefines.refl _) residual

/-- Finish each lane of a population for the s-finite residual with its
own conditional draw. Each lane keeps its weight. -/
@[api marginalization, macro_inline] def ReadbackPlan.population {collapsed : Collapsed source}
    (plan : ReadbackPlan collapsed) {X : QSpace} {encode : Hom X (environment Γ)}
    {count : Nat} [NeZero count] (sfinite : collapsed.exhibit.grade = .sfin := by rfl) :=
  collapsed.populationWith plan.refines sfinite (encode := encode) (count := count)

/-- Share one residual draw and its weight across `count` independent
conditional draws at that state. -/
@[api marginalization, macro_inline] def ReadbackPlan.weightedBatch {collapsed : Collapsed source}
    (plan : ReadbackPlan collapsed) (count : Nat) [NeZero count]
    {X : QSpace} {encode : Hom X (environment Γ)} :=
  collapsed.weightedBatchWith count plan.refines (encode := encode)

end Collapsed

end RePPL.Inference.Marginal.Frame
