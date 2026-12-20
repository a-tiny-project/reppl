module
public meta import RePPL.Inference.Core.Decompose.Precheck

public import RePPL.Inference.SMC.Population.Bind
public import RePPL.Inference.SMC.Population.Filter
public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.SMC.Population.Target
public import RePPL.Inference.Weighted.Cells.Bind
import RePPL.Inference.Core.Decompose.Precheck
meta import Trust.Claim

@[expose] public section

/-! # SMC at a loop

`foldMPopulation` answers a weighted population for `foldM initial step rows`
at every runtime list `rows`. It draws a population for `initial`, then at each
row moves it by `between`, reweights every lane by a properly weighted sampler of
`step`, and moves it by `refresh`. `between` defaults to adaptive resampling,
which resamples when the effective sample size falls below half the population,
and `refresh` defaults to no move. Either is a population step for the kernel
that returns its input, filled by name. The answer is the fold at the law
(`Requests.Population.Fold.foldAt`), which asks nothing of the types; with
neither named it is the filter (`Requests.Population.Filter.filterAt`). A move
that keeps the reached targets without being the identity has its own rule
(`SMC.Block.foldMBlockPopulation`).

`populationBind` carries a population for any program through the code after
it: an optional move at the cut, then every lane reweighted by the
continuation's weighted sampler. It is the rule at a bind, and so the rule
after a loop.

Two rules carry a population across a let, `x ← ret v; k`, to the body
of the let. `populationReturn` asks for a population of `k[v]` by the
left-identity law (`ret_bind_lawRefines`). The `letFits` precheck limits
how much of `v` that substitution copies. `populationLetAt` instead asks for
a population of `k` with `x` beside the encoded inputs. Its exhibit binds
`v` once and runs that population. Both let the body choose resampling
inside a loop. A single weighted sampler keeps its lets as written.

`foldMPopulation` is the rule at `foldM` for a population, so `derive`, which
tries the rules at a goal's construct first, builds the filter of a surface
`for` from answers about the loop's parts. The step's sampler is
asked of `step` itself, in the loop's binder order, row over state. -/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Loop

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Weighted.Factor RePPL.Inference.Weighted.Factor.Bind RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded RePPL.Inference.Weighted.Answer RePPL.Inference.SMC.Templates RePPL.Inference.SMC.Prefixes
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning.Space

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {state row : Ty} {stateType : FirstOrder state} {count : Nat} [NeZero count]
  {encoding : Encoding source environment}

/-- Law-level weighted population for a loop over a runtime list at any QBS
encoding, without first-order carrier restrictions on the context, row, or
state types (for example, a loop whose state carries a memo table or closure). -/
@[macro_inline] def foldMPopulationAt {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Types.environment context)} {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    (rowsSafe : Meaning.Safe rows Probability.Measure.Set.univ := by safe)
    (first : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt
        (Weighted.Law.extendEncoding row
          (Weighted.Law.extendEncoding state encode))
        state)
      step)
    (between : SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row encode) count count
      (Phrase.ret (.var .head) : Code (state :: row :: context) .prob state) :=
      SMC.Population.Resample.adaptive count)
    (refresh : OptionalHole (SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row encode) count count
      (Phrase.ret (.var .head) : Code (state :: row :: context) .prob state)) := none) :
    Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode state count)
      (Syntax.Core.Code.foldM initial step rows) :=
  let extended := SMC.Population.Step.ready between
    (SMC.Population.Bind.stepAt count (Weighted.Law.swapAt extend))
  match refresh with
  | none => SMC.Population.Fold.foldAt rowsSafe first extended
  | some refresh => SMC.Population.Fold.foldAt rowsSafe first
      (SMC.Population.Step.settle extended refresh)

/-- A weighted population for a loop over a runtime list, from a population for
its start and a properly weighted sampler for its step. At each row the
population moves by `between`, adaptive resampling unless a step is named, then
extends by the step, then moves by `refresh` when one is named. Either is a
population step for the kernel that returns its input, so it changes no
target: `Requests.Population.Resample.stepAt` resamples always, and a kernel
that returns its state, then a resampling, is one by
`Requests.Population.Step.settle`. -/
@[macro_inline, trust_claim] def foldMPopulation
    {initial : context ⊢ Measure state}
    {step : Code (row :: state :: context) .sfin state} {rows : Val context (.list row)}
    (rowType : FirstOrder row := by first_order)
    (rowsEvidence : ValueEvidence environment (.list rowType) rows)
    (first : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count initial
      encoding)
    (extend : Encoded.WeightedSamplerAnswer
      (Space.product (Space.product source stateType.space) rowType.space)
      (FirstOrderContext.cons rowType (FirstOrderContext.cons stateType environment)) step
      (Encoding.extend rowType (inner := Encoding.extend stateType (inner := encoding))))
    (between : SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row (lawEncoding encoding.measurable)) count count
      (Phrase.ret (.var .head) : Code (state :: row :: context) .prob state) :=
      SMC.Population.Resample.adaptive count)
    (refresh : OptionalHole (SMC.Population.Step.StepAnswer
      (Weighted.Law.extendEncoding row (lawEncoding encoding.measurable)) count count
      (Phrase.ret (.var .head) : Code (state :: row :: context) .prob state)) := none) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (Syntax.Core.Code.foldM initial step rows) encoding :=
  foldMPopulationAt (Meaning.Safe.of_pure rowsEvidence.pure _) first
    (Weighted.Law.reencode extend
      (Weighted.Law.extend_covers₂ stateType rowType encoding))
    between refresh

attribute [decompose foldM qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw] foldMPopulation
attribute [decompose foldM qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw (rank := 900)
  (precheck := RePPL.Inference.SMC.Precheck.populationBeyondFirstOrder)] foldMPopulationAt

/-- Law-level weighted population carried through a continuation at any QBS
encoding, without first-order carrier restrictions on the intermediate state. -/
@[macro_inline] def populationBindAt {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Types.environment context)}
    {program : context ⊢ Measure state} {grade : Grade} {result : Ty}
    {rest : Code (state :: context) grade result}
    (population : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode state count) program)
    (next : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding state encode) result)
      rest)
    (move : OptionalHole
      (SMC.Population.Target.MoveAnswer encode count count program program) := none) :
    Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode result count) (.bind program rest) :=
  match move with
  | none => SMC.Population.Bind.bindAt count population next
  | some move => SMC.Population.Bind.bindAt count
      (SMC.Population.Target.runAt population move) next

/-- A weighted population for a program, carried through the code after it:
an optional move at the cut, then every lane runs the continuation's weighted
sampler at its state and multiplies its weight by the returned one. With no
move named, the population passes to the continuation as it is. -/
@[macro_inline, trust_claim] def populationBind {program : context ⊢ Measure state}
    {grade : Grade} {result : Ty}
    {rest : Code (state :: context) grade result} (stateType : FirstOrder state := by first_order)
    (population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count program
      encoding)
    (next : Encoded.WeightedSamplerAnswer (Space.product source stateType.space)
      (FirstOrderContext.cons stateType environment) rest
      (Encoding.extend stateType (inner := encoding)))
    (move : OptionalHole
      (SMC.Population.Target.MoveAnswer (lawEncoding encoding.measurable) count count
        program program) := none) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count (.bind program rest)
      encoding :=
  populationBindAt population
    (Weighted.Law.reencode next (Weighted.Law.extend_covers stateType encoding))
    move

attribute [decompose bind qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw (transport := population)] populationBind
attribute [decompose bind qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw (rank := 900)
  (precheck := RePPL.Inference.SMC.Precheck.populationBeyondFirstOrder) (transport := population)] populationBindAt

/-- Law-level weighted population for a let at any QBS encoding, without
first-order carrier restrictions. -/
@[macro_inline] def populationReturnAt {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Types.environment context)} {first result : Ty}
    {value : Val context first} {body : Code (first :: context) .sfin result}
    (safe : Meaning.Safe (Code.bind (.ret value) body) Probability.Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode result count) (body.instantiate value)) :
    Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode result count) (Code.bind (.ret value) body) :=
  Core.Answer.ofLawRefines
    (Meaning.Rewrite.ret_bind_lawRefines (Meaning.Rewrite.LawRefines.refl value) body) safe
    population

/-- A weighted population for a let, from one for its body at the let's value.
The body itself gets a population, so a loop after the let can choose
resampling between its steps. -/
@[macro_inline] def populationReturn {first result : Ty}
    {value : Val context first} {body : Code (first :: context) .sfin result}
    (safe : Meaning.Safe (Code.bind (.ret value) body) Probability.Measure.Set.univ)
    (population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (body.instantiate value) encoding) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (Code.bind (.ret value) body) encoding :=
  populationReturnAt safe population

attribute [decompose bind qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw
  (precheck := RePPL.Inference.Core.Decompose.Precheck.letFits) (transport := population)] populationReturn

open Probability Probability.QuasiBorel Ch.Meaning
    Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Monad SMC.Population.Law in
@[macro_inline, trust_claim] def populationLetAt {X : Core.Law.QSpace}
    {encode : Hom X (Types.environment context)} {grade : Grade} {first result : Ty}
    {value : Val context first} {body : Code (first :: context) grade result}
    (safe : Safe value Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt (Weighted.Law.extendEncoding first encode) result count) body) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode result count) (.bind (.ret value) body) where
  exhibit := .bind (.ret value) population.exhibit
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := population.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.bind (Safe.ret safe) bodySafe), ?_,
      Safe.bind (Safe.ret safe) samplerSafe, rfl⟩
    refine (sat_weightedPopulationAt_empirical encode result count _ _).mpr fun x => ?_
    rw [Hom.comp_apply, Hom.comp_apply, Safe.Equations.bind_ret_apply _ _ _ safe samplerSafe,
      Safe.Equations.bind_ret_apply _ _ _ safe bodySafe]
    exact (sat_weightedPopulationAt_empirical _ result count _ _).mp satisfied
      (meaning value safe (encode x), x)

attribute [decompose bind qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw (rank := 900)
  (transport := population)] populationLetAt

end RePPL.Inference.SMC.Loop
