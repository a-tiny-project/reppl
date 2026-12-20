module
public meta import RePPL.Ch.Meaning.Safe.Tactic
public meta import RePPL.Inference.Core.Answer.Producer

public import RePPL.Inference.Weighted.ExactBlock
import RePPL.Inference.Weighted.Precheck
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Inference.Weighted.Unit
public meta import RePPL.Inference.Weighted.Precheck
meta import Trust.Claim

@[expose] public section

/-! # Weighted answers at a case split and at a loop

A properly weighted answer is closed under `bind` (`weightedBind`). These two
rules close it under the two other constructs a scored program is built from.

- `weightedCases`: a weighted answer for each arm answers the case split. The
  exhibit splits on the same scrutinee and runs the arm's answer.
- `weightedFoldM`: properly weighted answers for the start and for the step
  answer the loop. The exhibit runs the start's answer, then at each row runs
  the step's answer and multiplies its weight into the one carried with the
  state. It is `weightedBind` closed under `foldM`, stated apart only because
  the list is a runtime value.

Neither rule chooses how its parts are answered: that is decided where the
premises are derived. Each is its law cell (`Requests.Weighted.Law.casesAt`,
`foldAt`) at an encoding's parameters, and asks first-order evidence only of
the values its premises bind: the payloads, the row and the state. -/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Combinators

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Exact.Plan Exact.Requests Exact.Encoded Exact.Weighting
open Probability.Measure Probability.Real Probability.Inference
open RePPL.Inference.Weighted.Compose
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encoding : Encoding parameters environment}

/-- A weighted answer for each arm of a case split answers the split. The
exhibit is the split of the arms' exhibits on the same scrutinee. -/
@[macro_inline, trust_claim] def weightedCases {grade : Grade} {left right result : Ty}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade result} {second : Code (right :: context) grade result}
    (leftType : FirstOrder left := by first_order) (rightType : FirstOrder right := by first_order)
    (pure : Pure scrutinee := by rfl)
    (firstAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product parameters leftType.space) (FirstOrderContext.cons leftType environment) first (Encoding.extend leftType (inner := encoding)))
    (secondAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product parameters rightType.space) (FirstOrderContext.cons rightType environment) second (Encoding.extend rightType (inner := encoding))) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      (Code.sumCases scrutinee first second) encoding :=
  Weighted.Law.casesAt (Meaning.Safe.of_pure pure _)
    (Weighted.Law.reencode firstAnswer
      (Weighted.Law.extend_covers leftType encoding))
    (Weighted.Law.reencode secondAnswer
      (Weighted.Law.extend_covers rightType encoding))

/-- Properly weighted answers for a loop's start and for its step, at every row
and state, answer the loop. The exhibit is the loop over the state and its
weight that runs `Requests.Weighted.Law.weightedStep` at each row. -/
@[macro_inline, trust_claim] def weightedFoldM {grade : Grade} {row state : Ty}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    (rowType : FirstOrder row := by first_order)
    (stateType : FirstOrder state := by first | assumption | first_order)
    (rowsSafe : Meaning.Safe rows Set.univ := by safe)
    (initialAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment initial encoding)
    (stepAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product (Space.product parameters stateType.space) rowType.space)
      (FirstOrderContext.cons rowType (FirstOrderContext.cons stateType environment)) step
      (Encoding.extend rowType (inner := Encoding.extend stateType (inner := encoding)))) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      (Code.foldM initial step rows) encoding :=
  Weighted.Law.foldAt rowsSafe initialAnswer
    (Weighted.Law.reencode stepAnswer
      (Weighted.Law.extend_covers₂ stateType rowType encoding))

/-- A weighted answer for each arm answers a case split at any encoding of any
context (`Requests.Weighted.Law.casesAt`): the arms are read at the encoding
extended by their payloads, whatever their types. It serves a split that
`weightedCases` does not, one with a higher-order type in scope. -/
@[macro_inline] def weightedCasesAt {grade : Grade} {left right result : Ty}
    {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade result} {second : Code (right :: context) grade result}
    (pure : Pure scrutinee := by rfl)
    (firstAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding left encode) result)
      first)
    (secondAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding right encode) result)
      second) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) (Code.sumCases scrutinee first second) :=
  Weighted.Law.casesAt (Meaning.Safe.of_pure pure _) firstAnswer secondAnswer

/-- Properly weighted answers for a loop's start and step answer the loop at any
encoding of any context (`Requests.Weighted.Law.foldAt`). It serves a loop that
`weightedFoldM` does not, one with a higher-order type in scope. -/
@[macro_inline] def weightedFoldMAt {grade : Grade} {row state : Ty}
    {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    (rowsSafe : Meaning.Safe rows Set.univ := by safe)
    (initialAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) initial)
    (stepAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding row
        (Weighted.Law.extendEncoding state encode)) state) step) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) (Code.foldM initial step rows) :=
  Weighted.Law.foldAt rowsSafe initialAnswer stepAnswer

attribute [decompose sumCases weighted (precheck := Core.Decompose.Precheck.scored)] weightedCases
attribute [decompose foldM weighted (precheck := Core.Decompose.Precheck.scored)] weightedFoldM
attribute [decompose sumCases weighted (rank := 900)
  (precheck := Weighted.Precheck.scoredBeyondFirstOrder)] weightedCasesAt
attribute [decompose foldM weighted (rank := 900)
  (precheck := Weighted.Precheck.scoredBeyondFirstOrder)] weightedFoldMAt

macro "likelihood_weighting" : tactic =>
  `(tactic| focus
    repeat' first
      | refine Unit.unitWeighted (Exact.Sampler.Law.selfAt _ _ ?_)
      | apply Law.scoreAt
      | apply Unit.weightedLift
      | apply Law.bindAt
      | apply Law.casesAt
      | apply Law.foldAt
      | safe
    done)

open RePPL.Inference.Core.Answer.Producer in
meta initialize register ``Exact.Law.weightedSamplerAt fun context => do
  let explicit ← match context.rewrite? with
    | some step => `(($(step).answer (safe := by safe) (answer := by likelihood_weighting)))
    | none => `((by likelihood_weighting))
  if context.used.contains ``Law.bindAt then return { preferred := #[explicit] }
  return { fallback := #[explicit] }

end RePPL.Inference.Weighted.Combinators
