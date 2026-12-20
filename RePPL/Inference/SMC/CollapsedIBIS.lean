module

public import RePPL.Inference.SMC.Population.Filter
public import RePPL.Inference.SMC.Population.Rejuvenate
public import RePPL.Inference.SMC.Population.Replicate
public import RePPL.Inference.SMC.Population.Target
meta import RePPL.Inference.Core.Tactic.Options
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false
set_option reppl.derive.production true

/-! # Collapsed Sequential IBIS Filtering

General checked Iterated Batch Importance Sampling (IBIS) over runtime lists of
observation batches or eras, supporting:

1. Exact sufficient-statistic folds (`collapsedBatchIbisAt`, `collapsedBatchIbisRefreshedAt`)
   that carry `(latent, StatTable key stat)` sequentially through batches using
   `TableVMap.maskedStatFoldCode`, with adaptive ESS resampling (`Resample.whenStepAt`)
   and prefix-invariant MCMC rejuvenation (`Rejuvenate.kernelStepAt` + `Fold.refreshedAt`);
2. General Markov-plus-score sequential folds (`markovIbisAt`, `markovIbisRefreshedAt`)
   covering sticky regime-switching dynamic IRMs and arbitrary collapsed batch likelihoods;
3. Deterministic sufficient-statistic table refresh lifting (`liftTableRejuvenation`) so
   any prefix-invariant rejuvenation kernel on the latent state `z` lifts to `(z, StatTable)`
   with exact recomputed sufficient counts and zero host-side projection hacks.
-/

namespace RePPL.Inference.SMC.CollapsedIBIS

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open Probability.Real
open RePPL.Inference.MCMC.Invariant.Law
open RePPL.Inference.SMC.Population
open RePPL.Inference.SMC.Population.Law
open RePPL.Inference.Weighted.Law

section SelfAndScoreWeighted

variable {context : Ctx} {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}

/-- Any safe probability program `p` is a unit-weighted sampler for `p` (at `.prob`). -/
@[macro_inline, trust_claim] def selfWeightedAt {state : Ty}
    (program : Code context .prob state) (programSafe : Safe program Measure.Set.univ) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode state) program where
  exhibit := ch% do
    let value ← program
    return (value, 1)
  holds := by
    have wSafe : Safe (.bind program
        (.ret (.pair (.var .head) (.literal (.real .nonneg) ⟨1, by decide⟩)))) Measure.Set.univ :=
      Safe.bind programSafe (Safe.ret (Safe.pair (Safe.var _) (Safe.literal _ _)))
    refine ⟨_, _, Core.Law.lawDenotation program programSafe, fun x => ?_, ⟨wSafe, rfl⟩⟩
    let input := encode x
    change SFinite.bind
        (Laws.embed (Grade.join .prob .prob) (space (.product state (.real .nonneg)))
          (meaning (.bind program (.ret (.pair (.var .head) (.literal (.real .nonneg) ⟨1, by decide⟩))))
            wSafe input))
        (SFinite.weightedLane (space state)) =
      Laws.embed .prob (space state) (meaning program programSafe input)
    rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) program _ wSafe
      programSafe (Safe.ret (Safe.pair (Safe.var _) (Safe.literal _ _))) input,
      SFinite.bind_assoc]
    have hLane :
        Hom.comp
          (SFinite.extend (SFinite.weightedLane (space state)))
          (Hom.comp (Laws.embed .prob (space (.product state (.real .nonneg))))
            (Hom.comp (meaning (.ret (.pair (.var .head) (.literal (.real .nonneg) ⟨1, by decide⟩)))
                (Safe.ret (Safe.pair (Safe.var _) (Safe.literal _ _))))
              (Space.pair (Hom.identity (space state)) (Hom.constant _ _ input)))) =
        SFinite.unit (space state) := by
      refine Hom.ext fun s => ?_
      change SFinite.bind
        (Laws.embed .prob (space (.product state (.real .nonneg)))
          (meaning (.ret (.pair (.var .head) (.literal (.real .nonneg) ⟨1, by decide⟩)))
            (Safe.ret (Safe.pair (Safe.var _) (Safe.literal _ _))) (s, input)))
        (SFinite.weightedLane (space state)) = SFinite.pure (space state) s
      rw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var .head) (Safe.literal _ _)),
        Space.Laws.embed_unit .prob, SFinite.pure_bind,
        Safe.Rules.pair_apply _ _ _ (Safe.var .head) (Safe.literal _ _),
        Safe.Values.var_apply, Safe.Rules.literal_apply]
      have hOne : Space.Values.literalPoint (place := .top) (.real .nonneg) ⟨1, by decide⟩ =
          NNReal.one := NNReal.ext Construction.Dedekind.ofRat_one
      rw [hOne]
      exact SFinite.scale_one (SFinite.pure (space state) s)
    change SFinite.bind _ (Hom.comp (SFinite.extend (SFinite.weightedLane (space state))) _) = _
    rw [hLane, SFinite.bind_unit]

private theorem lift_meaning_eq {state : Ty} (program : Code context .prob state)
    (liftSafe : Safe (.lift program) Measure.Set.univ)
    (programSafe : Safe program Measure.Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed .sfin (space state) (meaning (.lift program) liftSafe input) =
      Laws.embed .prob (space state) (meaning program programSafe input) := by
  change meaning (.lift program) liftSafe input =
    SFinite.ofProbability (meaning program programSafe input)
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact Safe.lift_apply program liftSafe _

/-- Any safe probability program `p` lifted to `.sfin` is a unit-weighted sampler for `.lift p`. -/
@[macro_inline, trust_claim] def selfWeightedLiftAt {state : Ty}
    (program : Code context .prob state) (programSafe : Safe program Measure.Set.univ) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode state) (.lift program) :=
  let base := selfWeightedAt (encode := encode) program programSafe
  { exhibit := base.exhibit
    holds := by
      obtain ⟨_, _, ⟨_, rfl⟩, sat, ⟨wSafe, rfl⟩⟩ := base.holds
      refine ⟨_, _, Core.Law.lawDenotation (.lift program) (Safe.lift programSafe), fun x => ?_,
        ⟨wSafe, rfl⟩⟩
      exact (sat x).trans (lift_meaning_eq program (Safe.lift programSafe) programSafe (encode x)).symm }

/-- Target step for a Markov proposal `propose` followed by scoring `weight`. -/
@[reducible] def markovScoreStep {row state : Ty}
    (propose : Code (row :: state :: context) .prob state)
    (weight : Val (state :: row :: state :: context) (.real .nonneg)) :
    Code (row :: state :: context) .sfin state :=
  ch% do
    let next ← lift propose
    score weight
    return next

/-- Exact weighted sampler for `markovScoreStep`: draw from `propose` and pair with `weight`. -/
@[reducible] def markovScoreSampler {row state : Ty}
    (propose : Code (row :: state :: context) .prob state)
    (weight : Val (state :: row :: state :: context) (.real .nonneg)) :
    Code (row :: state :: context) .prob (.product state (.real .nonneg)) :=
  ch% do
    let next ← propose
    return (next, weight)

theorem markovScoreStep_safe {row state : Ty}
    {propose : Code (row :: state :: context) .prob state}
    {weight : Val (state :: row :: state :: context) (.real .nonneg)}
    (proposeSafe : Safe propose Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ) :
    Safe (markovScoreStep propose weight) Measure.Set.univ :=
  Safe.bind (Safe.lift proposeSafe)
    (Safe.bind (Safe.score weightSafe) (Safe.ret (Safe.var _)))

theorem markovScoreSampler_safe {row state : Ty}
    {propose : Code (row :: state :: context) .prob state}
    {weight : Val (state :: row :: state :: context) (.real .nonneg)}
    (proposeSafe : Safe propose Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ) :
    Safe (markovScoreSampler propose weight) Measure.Set.univ :=
  Safe.bind proposeSafe (Safe.ret (Safe.pair (Safe.var _) weightSafe))

/-- `markovScoreSampler` is an exact weighted sampler for `markovScoreStep`. -/
@[macro_inline, trust_claim] def markovScoreWeightedAt {row state : Ty}
    (propose : Code (row :: state :: context) .prob state)
    (weight : Val (state :: row :: state :: context) (.real .nonneg))
    (proposeSafe : Safe propose Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      (markovScoreStep propose weight) where
  exhibit := markovScoreSampler propose weight
  holds := by
    have stepSafe := markovScoreStep_safe proposeSafe weightSafe
    have sampSafe := markovScoreSampler_safe proposeSafe weightSafe
    refine ⟨_, _, Core.Law.lawDenotation _ stepSafe, fun ⟨r, s, x⟩ => ?_, ⟨sampSafe, rfl⟩⟩
    let env := (r, s, encode x)
    change SFinite.bind
        (Laws.embed .prob (space (.product state (.real .nonneg)))
          (meaning (markovScoreSampler propose weight) sampSafe env))
        (SFinite.weightedLane (space state)) =
      Laws.embed .sfin (space state) (meaning (markovScoreStep propose weight) stepSafe env)
    have hSamp := Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) propose
      (.ret (.pair (.var .head) weight)) sampSafe proposeSafe
      (Safe.ret (Safe.pair (Safe.var _) weightSafe)) env
    have hStep := Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin)
      (.lift propose) (.bind (.score weight) (.ret (.var (.tail .head)))) stepSafe
      (Safe.lift proposeSafe) (Safe.bind (Safe.score weightSafe) (Safe.ret (Safe.var _))) env
    change SFinite.bind
        (Laws.embed (Grade.join .prob .prob) (space (.product state (.real .nonneg)))
          (meaning (markovScoreSampler propose weight) sampSafe env))
        (SFinite.weightedLane (space state)) =
      Laws.embed (Grade.join .sfin .sfin) (space state)
        (meaning (markovScoreStep propose weight) stepSafe env)
    rw [hSamp, hStep, lift_meaning_eq propose (Safe.lift proposeSafe) proposeSafe env,
      SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun s' => ?_
    change SFinite.bind
        (Laws.embed .prob (space (.product state (.real .nonneg)))
          (meaning (.ret (.pair (.var .head) weight))
            (Safe.ret (Safe.pair (Safe.var _) weightSafe)) (s', env)))
        (SFinite.weightedLane (space state)) =
      Laws.embed (Grade.join .sfin .prob) (space state)
        (meaning (.bind (.score weight) (.ret (.var (.tail .head))))
          (Safe.bind (Safe.score weightSafe) (Safe.ret (Safe.var _))) (s', env))
    have hInner := Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob)
      (.score weight) (.ret (.var (.tail .head)))
      (Safe.bind (Safe.score weightSafe) (Safe.ret (Safe.var _)))
      (Safe.score weightSafe) (Safe.ret (Safe.var _)) (s', env)
    rw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var .head) weightSafe),
      Space.Laws.embed_unit .prob, SFinite.pure_bind,
      Safe.Rules.pair_apply _ _ _ (Safe.var .head) weightSafe,
      Safe.Values.var_apply, hInner]
    change SFinite.scale (space state)
        (ENNReal.finite (meaning weight weightSafe (s', env)), SFinite.pure (space state) s') =
      SFinite.bind (meaning (.score weight) (Safe.score weightSafe) (s', env)) _
    rw [Safe.Rules.score_apply weight (Safe.score weightSafe) weightSafe (s', env),
      Space.Primitive.scoreValue_apply]
    have hRet :
        Hom.comp (Laws.embed .prob (space state))
          (Hom.comp
            (meaning (.ret (.var (.tail .head : Var (.unit :: state :: row :: state :: context) state)))
              (Safe.ret (Safe.var (.tail .head))))
            (Space.pair (Hom.identity (space .unit)) (Hom.constant _ _ (s', env)))) =
        Hom.constant (space .unit) (SFinite.object (space state)) (SFinite.pure (space state) s') := by
      refine Hom.ext fun () => ?_
      change Laws.embed .prob (space state)
        (meaning (.ret (.var (.tail .head : Var (.unit :: state :: row :: state :: context) state)))
          (Safe.ret (Safe.var (.tail .head))) ((), s', env)) = _
      rw [Safe.Rules.ret_everywhere_of _ _ (Safe.var (.tail .head)), Space.Laws.embed_unit .prob,
        Safe.Values.var_apply]
      rfl
    rw [hRet, SFinite.bind_map, SFinite.score_bind]
    rfl

/-- Pure-value step that computes `(nextState, weight)` in one deterministic pass
(for example, `TableVMap.maskedStatFoldCode` returning `(evidence, nextTable)`). -/
@[reducible] def deterministicScoreStep {row state : Ty}
    (stepVal : Val (row :: state :: context) (.product state (.real .nonneg))) :
    Code (row :: state :: context) .sfin state :=
  ch% do
    score stepVal.2
    return stepVal.1

/-- Exact weighted sampler for `deterministicScoreStep`: return `stepVal` directly. -/
@[reducible] def deterministicScoreSampler {row state : Ty}
    (stepVal : Val (row :: state :: context) (.product state (.real .nonneg))) :
    Code (row :: state :: context) .prob (.product state (.real .nonneg)) := ch% pure stepVal

theorem deterministicScoreStep_safe {row state : Ty}
    {stepVal : Val (row :: state :: context) (.product state (.real .nonneg))}
    (stepValSafe : Safe stepVal Measure.Set.univ) :
    Safe (deterministicScoreStep stepVal) Measure.Set.univ :=
  Safe.bind (Safe.score (Safe.projectSecond stepValSafe))
    (Safe.ret (Safe.projectFirst (Safe.rename stepVal (Renaming.weaken .unit) stepValSafe)))

/-- `deterministicScoreSampler` is an exact weighted sampler for `deterministicScoreStep`. -/
@[macro_inline, trust_claim] def deterministicScoreWeightedAt {row state : Ty}
    (stepVal : Val (row :: state :: context) (.product state (.real .nonneg)))
    (stepValSafe : Safe stepVal Measure.Set.univ) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      (deterministicScoreStep stepVal) where
  exhibit := deterministicScoreSampler stepVal
  holds := by
    have stepSafe := deterministicScoreStep_safe stepValSafe
    have sampSafe : Safe (deterministicScoreSampler stepVal) Measure.Set.univ :=
      Safe.ret stepValSafe
    refine ⟨_, _, Core.Law.lawDenotation _ stepSafe, fun ⟨r, s, x⟩ => ?_, ⟨sampSafe, rfl⟩⟩
    let env := (r, s, encode x)
    change SFinite.bind
        (Laws.embed .prob (space (.product state (.real .nonneg)))
          (meaning (.ret stepVal) sampSafe env))
        (SFinite.weightedLane (space state)) =
      Laws.embed .sfin (space state) (meaning (deterministicScoreStep stepVal) stepSafe env)
    have hStep := Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob)
      (.score (.projectSecond stepVal)) (.ret (.projectFirst (stepVal.weaken .unit))) stepSafe
      (Safe.score (Safe.projectSecond stepValSafe))
      (Safe.ret (Safe.projectFirst (Safe.rename stepVal (Renaming.weaken .unit) stepValSafe))) env
    rw [Safe.Rules.ret_everywhere_of stepVal sampSafe stepValSafe env,
      Space.Laws.embed_unit .prob, SFinite.pure_bind]
    change _ = Laws.embed (Grade.join .sfin .prob) (space state)
      (meaning (deterministicScoreStep stepVal) stepSafe env)
    rw [hStep]
    change SFinite.scale (space state)
        (ENNReal.finite (meaning stepVal stepValSafe env).2,
          SFinite.pure (space state) (meaning stepVal stepValSafe env).1) =
      SFinite.bind (meaning (.score (.projectSecond stepVal)) (Safe.score (Safe.projectSecond stepValSafe)) env) _
    rw [Safe.Rules.score_apply (.projectSecond stepVal)
        (Safe.score (Safe.projectSecond stepValSafe)) (Safe.projectSecond stepValSafe) env,
      Safe.Rules.projectSecond_apply stepVal (Safe.projectSecond stepValSafe) stepValSafe env,
      Space.Primitive.scoreValue_apply]
    have hWeakSafe : Safe (stepVal.weaken .unit) Measure.Set.univ :=
      Safe.rename stepVal (Renaming.weaken .unit) stepValSafe
    have hRet :
        Hom.comp (Laws.embed .prob (space state))
          (Hom.comp
            (meaning (.ret (.projectFirst (stepVal.weaken .unit)))
              (Safe.ret (Safe.projectFirst hWeakSafe)))
            (Space.pair (Hom.identity (space .unit)) (Hom.constant _ _ env))) =
        Hom.constant (space .unit) (SFinite.object (space state))
          (SFinite.pure (space state) (meaning stepVal stepValSafe env).1) := by
      refine Hom.ext fun () => ?_
      change Laws.embed .prob (space state)
        (meaning (.ret (.projectFirst (stepVal.weaken .unit)))
          (Safe.ret (Safe.projectFirst hWeakSafe)) ((), env)) = _
      rw [Safe.Rules.ret_everywhere_of _ _ (Safe.projectFirst hWeakSafe),
        Space.Laws.embed_unit .prob,
        Safe.Rules.projectFirst_apply _ _ hWeakSafe]
      have hWeakEq := rename_at stepVal stepValSafe (Renaming.weaken .unit) hWeakSafe ((), env) env
        (fun _ => rfl)
      exact congrArg (fun p => SFinite.pure (space state) p.1) hWeakEq
    rw [hRet, SFinite.bind_map, SFinite.score_bind]
    rfl

end SelfAndScoreWeighted

section SequentialIBIS

variable {context : Ctx} {row state : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count]

/-- General checked sequential collapsed IBIS without rejuvenation: starts from an
initial weighted population for `initial`, and at each runtime batch in `rows`
adaptively resamples when ESS drops below `threshold` and applies `extend`. -/
@[macro_inline, trust_claim] def collapsedIbisAt {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    (threshold : Discrete.NNRat)
    (rowsSafe : Safe rows Measure.Set.univ)
    (population : Core.Law.LawAnswer (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM initial step rows) :=
  Filter.filterAt threshold rowsSafe population extend

/-- General checked sequential collapsed IBIS with prefix-invariant rejuvenation
(e.g., `MCMC.CRP.crpSweep` or multi-sort CRP Gibbs sweeps): starts from `population`,
and at each runtime batch in `rows` adaptively resamples when ESS drops below
`threshold`, extends particle weights/states via `extend`, and rejuvenates each
particle via `refresh` while preserving the exact prefix posterior law. -/
@[macro_inline, trust_claim] def collapsedIbisRefreshedAt {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    {refresh : Code (state :: row :: context) .prob state}
    (threshold : Discrete.NNRat)
    (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (population : Core.Law.LawAnswer (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached initialSafe stepSafe (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM initial step rows) :=
  Fold.refreshedAt initialSafe stepSafe rowsSafe refreshSafe population
    (Step.ready (Resample.whenStepAt count threshold)
      (Bind.stepAt count (Weighted.Law.swapAt extend)))
    (Rejuvenate.kernelStepAt count refreshSafe)
    keeps

/-- Markov-plus-score collapsed IBIS with adaptive ESS resampling and prefix-invariant
rejuvenation (directly supports sticky regime-switching dynamic IRM filtering). -/
@[macro_inline, trust_claim] def markovIbisRefreshedAt
    (threshold : Discrete.NNRat)
    (initial : Code context .prob state)
    (initialSafe : Safe initial Measure.Set.univ)
    (propose : Code (row :: state :: context) .prob state)
    (proposeSafe : Safe propose Measure.Set.univ)
    (weight : Val (state :: row :: state :: context) (.real .nonneg))
    (weightSafe : Safe weight Measure.Set.univ)
    (rows : Val context (.list row))
    (rowsSafe : Safe rows Measure.Set.univ)
    (refresh : Code (state :: row :: context) .prob state)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached (Safe.lift initialSafe) (markovScoreStep_safe proposeSafe weightSafe)
          (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM (.lift initial) (markovScoreStep propose weight) rows) :=
  collapsedIbisRefreshedAt threshold (Safe.lift initialSafe)
    (markovScoreStep_safe proposeSafe weightSafe) rowsSafe refreshSafe
    (Replicate.replicateAt count (selfWeightedLiftAt initial initialSafe))
    (markovScoreWeightedAt propose weight proposeSafe weightSafe)
    keeps

/-- Deterministic sufficient-statistic batch IBIS with adaptive ESS resampling and
prefix-invariant rejuvenation (directly supports `TableVMap.maskedStatFoldCode` steps). -/
@[macro_inline, trust_claim] def batchIbisRefreshedAt
    (threshold : Discrete.NNRat)
    (initial : Code context .prob state)
    (initialSafe : Safe initial Measure.Set.univ)
    (stepVal : Val (row :: state :: context) (.product state (.real .nonneg)))
    (stepValSafe : Safe stepVal Measure.Set.univ)
    (rows : Val context (.list row))
    (rowsSafe : Safe rows Measure.Set.univ)
    (refresh : Code (state :: row :: context) .prob state)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached (Safe.lift initialSafe) (deterministicScoreStep_safe stepValSafe)
          (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM (.lift initial) (deterministicScoreStep stepVal) rows) :=
  collapsedIbisRefreshedAt threshold (Safe.lift initialSafe)
    (deterministicScoreStep_safe stepValSafe) rowsSafe refreshSafe
    (Replicate.replicateAt count (selfWeightedLiftAt initial initialSafe))
    (deterministicScoreWeightedAt stepVal stepValSafe)
    keeps

end SequentialIBIS

section TableRefreshLifting

variable {context : Ctx} {latent table : Ty}

def tableLiftSubst {row : Ty} :
    Substitution (latent :: row :: context) (.product latent table :: row :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail .head => .var (.tail .head)
  | _, .tail (.tail v) => .var (.tail (.tail v))

theorem tableLiftSubst_safe {row : Ty} :
    ∀ {ty : Ty} (v : Var (latent :: row :: context) ty), Safe (tableLiftSubst (table := table) v) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.var _
  | _, .tail (.tail _) => Safe.var _

/-- Lift a rejuvenation kernel `moveZ` on `latent` to `(latent, table)` by
deterministically recomputing `rebuildTable` on the updated latent state. -/
@[reducible] def liftTableRefreshCode {row : Ty}
    (moveZ : Code (latent :: row :: context) .prob latent)
    (rebuildTable : Val (latent :: row :: context) table) :
    Code (.product latent table :: row :: context) .prob (.product latent table) :=
  let refresh := moveZ.subst tableLiftSubst
  let rebuilt := rebuildTable.rename (Renaming.lift (Renaming.weaken (.product latent table)))
  ch% do
    let updated ← refresh
    return (updated, rebuilt)

theorem liftTableRefreshCode_safe {row : Ty}
    {moveZ : Code (latent :: row :: context) .prob latent}
    {rebuildTable : Val (latent :: row :: context) table}
    (moveSafe : Safe moveZ Measure.Set.univ)
    (rebuildSafe : Safe rebuildTable Measure.Set.univ) :
    Safe (liftTableRefreshCode moveZ rebuildTable) Measure.Set.univ :=
  Safe.bind (Safe.subst moveZ tableLiftSubst tableLiftSubst_safe moveSafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.rename rebuildTable _ rebuildSafe)))

/-- If a joint law on `(latent, table)` is the deterministic graph of `rebuildTable`
over a marginal `latentLaw` that `moveZ` leaves invariant, then `liftTableRefreshCode`
leaves the joint law invariant. -/
@[trust_claim] theorem liftTableRefresh_invariant {row : Ty}
    (moveZ : Code (latent :: row :: context) .prob latent)
    (rebuildTable : Val (latent :: row :: context) table)
    (moveSafe : Safe moveZ Measure.Set.univ)
    (rebuildSafe : Safe rebuildTable Measure.Set.univ)
    (rowVal : (space row).Carrier) (input : (environment context).Carrier)
    (latentLaw : SFinite.Law (space latent))
    (inv : SFinite.bind latentLaw
      (sectionLaw (Hom.comp (Laws.embed .prob (space latent)) (meaning moveZ moveSafe))
        (rowVal, input)) = latentLaw) :
    let graph : Hom (space latent) (space (.product latent table)) :=
      Space.pair (Hom.identity (space latent))
        (Hom.comp (meaning rebuildTable rebuildSafe)
          (Space.pair (Hom.identity (space latent)) (Hom.constant _ _ (rowVal, input))))
    Ch.Meaning.Square.Carries.Invariant
      (SFinite.map graph latentLaw)
      (sectionLaw
        (Hom.comp (Laws.embed .prob (space (.product latent table)))
          (meaning (liftTableRefreshCode moveZ rebuildTable)
            (liftTableRefreshCode_safe moveSafe rebuildSafe)))
        (rowVal, input)) := by
  intro graph
  unfold Ch.Meaning.Square.Carries.Invariant Ch.Meaning.Square.Carries.Carries
  rw [SFinite.bind_map]
  have hStep :
      Hom.comp
        (sectionLaw
          (Hom.comp (Laws.embed .prob (space (.product latent table)))
            (meaning (liftTableRefreshCode moveZ rebuildTable)
              (liftTableRefreshCode_safe moveSafe rebuildSafe)))
          (rowVal, input))
        graph =
      Hom.comp (SFinite.map graph)
        (sectionLaw (Hom.comp (Laws.embed .prob (space latent)) (meaning moveZ moveSafe))
          (rowVal, input)) := by
    refine Hom.ext fun z => ?_
    change Laws.embed (Grade.join .prob .prob) (space (.product latent table))
      (meaning (liftTableRefreshCode moveZ rebuildTable)
        (liftTableRefreshCode_safe moveSafe rebuildSafe) (graph z, rowVal, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _
      (liftTableRefreshCode_safe moveSafe rebuildSafe)
      (Safe.subst moveZ tableLiftSubst tableLiftSubst_safe moveSafe)
      (Safe.ret (Safe.pair (Safe.var _) (Safe.rename rebuildTable _ rebuildSafe)))
      (graph z, rowVal, input)]
    have hSub : meaning (moveZ.subst tableLiftSubst)
        (Safe.subst moveZ tableLiftSubst tableLiftSubst_safe moveSafe) (graph z, rowVal, input) =
        meaning moveZ moveSafe (z, rowVal, input) := by
      refine subst_at moveZ moveSafe tableLiftSubst tableLiftSubst_safe _
        (graph z, rowVal, input) (z, rowVal, input) ?_
      intro ty v
      cases v with
      | head =>
          exact (Safe.Rules.projectFirst_apply (context := .product latent table :: row :: context)
            (.var .head) (Safe.projectFirst (Safe.var .head)) (Safe.var .head)
            (graph z, rowVal, input)).trans (by rw [Safe.Values.var_apply]; rfl)
      | tail v =>
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail _ => exact Safe.Values.var_apply _ _ _
    rw [hSub]
    have hCont :
        Hom.comp (Laws.embed .prob (space (.product latent table)))
          (Hom.comp
            (meaning (.ret (.pair (.var .head)
                (rebuildTable.rename (Renaming.lift (Renaming.weaken (.product latent table))))))
              (Safe.ret (Safe.pair (Safe.var _) (Safe.rename rebuildTable _ rebuildSafe))))
            (Space.pair (Hom.identity (space latent)) (Hom.constant _ _ (graph z, rowVal, input)))) =
        Hom.comp (SFinite.unit (space (.product latent table))) graph := by
      refine Hom.ext fun z' => ?_
      change Laws.embed .prob (space (.product latent table))
        (meaning (.ret (.pair (.var .head)
            (rebuildTable.rename (Renaming.lift (Renaming.weaken (.product latent table))))))
          (Safe.ret (Safe.pair (Safe.var _) (Safe.rename rebuildTable _ rebuildSafe)))
          (z', graph z, rowVal, input)) =
        SFinite.pure (space (.product latent table)) (graph z')
      rw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var _) (Safe.rename rebuildTable _ rebuildSafe)),
        Space.Laws.embed_unit .prob,
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.rename rebuildTable _ rebuildSafe),
        Safe.Values.var_apply]
      have hRen : meaning (rebuildTable.rename (Renaming.lift (Renaming.weaken (.product latent table))))
          (Safe.rename rebuildTable _ rebuildSafe) (z', graph z, rowVal, input) =
          meaning rebuildTable rebuildSafe (z', rowVal, input) :=
        rename_at rebuildTable rebuildSafe _ _ _ _ fun
          | .head => rfl
          | .tail .head => rfl
          | .tail (.tail _) => rfl
      rw [hRen]
      rfl
    rw [hCont]
    exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)
  rw [hStep, ← SFinite.map_bind, inv]

end TableRefreshLifting

end RePPL.Inference.SMC.CollapsedIBIS
