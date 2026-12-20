module

public import RePPL.Api
public import RePPL.Ch.Exact.Table.Moments
public import RePPL.Choir.Exact
public import RePPL.Choir.Minimum.Closed
public import RePPL.Choir.Minimum.Measured
public meta import RePPL.Choir.Minimum.Closed
public import RePPL.Inference.Weighted.Request

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Exact

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Inference.Core.Law Inference.Exact.Law Probability.QuasiBorel
open Ch.Exact (Moments)

variable [Lower.Fusion.Fusions] {A : Ty} {g : Grade} {model : Code [] g A}
  {X : QSpace} {encode : Hom X (environment [])}

/-- Run a closed weighted sampler through the exact Choir reference
interpreter and return the first two moments of its weight. Under lawful
exact lowering, the mean equals the model's total mass at a covered input.
For a `scoreResult` model this is the integral of the chosen observable.

Use `weightMoments answer.executable` when the answer was derived as a
noncomputable definition. The interpreter needs a finite probability
table and rational moments. -/
@[api extending, macro_inline, runtime_only] def weightMoments (answer : LawAnswer (weightedSamplerAt encode A) model) :
    Except String Moments := do
  let table ← (checkedClosed answer.exhibit).mapError (·.describe)
  table.readMoments Prod.snd

@[macro_inline, runtime_only] def labeledMoments {α : Type}
    (entry : α × LawAnswer (weightedSamplerAt encode A) model) : Except (α × String) Moments :=
  (weightMoments entry.2).mapError (entry.1, ·)

/-- Compare executable answers to one closed weighted request. The loss
function sees each label and the exact moments of its weight. It may use
the label for cost, workspace, or any other information about a candidate.
For example, `fun ns stats => ns * stats.calls 64` estimates time to a
standard error of at most 1/64 given independent calls.

Returns the first minimum with its answer, or `none` for an empty list.
If measurement fails, the error includes the first failing label. -/
@[api extending, macro_inline, runtime_only] def chooseByMoments {α β : Type} [LE β] [DecidableLE β]
    (plans : List (α × LawAnswer (weightedSamplerAt encode A) model))
    (loss : α → Moments → β) :
    Except (α × String) (Option (α × LawAnswer (weightedSamplerAt encode A) model)) :=
  Minimum.select (fun entry => loss entry.1 <$> labeledMoments entry) plans

variable {α β : Type} [LE β] [DecidableLE β]

structure Measurements (plans : List (α × LawAnswer (weightedSamplerAt encode A) model)) where
  values : List Moments
  checked : plans.mapM labeledMoments = .ok values

/-- Measure a closed list of answers once during elaboration. After
`def readings := measureWeights plans`, inspect `readings.values` in list
order or use `readings.choose loss` for each new cost function. Lean checks
the measurements against the original list. A failed measurement reports
the candidate's label. For runtime inputs use `chooseByMoments`. -/
@[api extending, macro_inline, runtime_only] def measureWeights
    (plans : List (α × LawAnswer (weightedSamplerAt encode A) model))
    (readings : {v // plans.mapM labeledMoments = .ok v} := by
      run_tac
        RePPL.Choir.resolveMeasurements
          "measureWeights needs a closed list of candidates. Use chooseByMoments for runtime inputs") :
    Measurements plans :=
  ⟨_, readings.property⟩

variable {plans : List (α × LawAnswer (weightedSamplerAt encode A) model)}

/-- Choose with saved measurements. `Measurements.choose_eq` gives the
same result as `chooseByMoments plans loss`, including the choice at a tie. -/
@[api extending, macro_inline, runtime_only] def Measurements.choose
    (readings : Measurements plans) (loss : α → Moments → β) :
    Except (α × String) (Option (α × LawAnswer (weightedSamplerAt encode A) model)) :=
  Minimum.selectMeasured readings.checked (fun entry => loss entry.1)

theorem Measurements.choose_eq (readings : Measurements plans) (loss : α → Moments → β) :
    readings.choose loss = chooseByMoments plans loss :=
  Minimum.selectMeasured_eq readings.checked (fun entry => loss entry.1)

end RePPL.Choir.Exact
