import RePPL.Distributions.Categorical.Law
import RePPL.Ch.Semantics.Build
import Trust.Claim
/-! The categorical call's first-order interpretation, read through its one law. -/

set_option autoImplicit false
namespace RePPL.Distributions.Categorical
open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure
variable {count : Nat}
private abbrev stateOrder : FirstOrder (State count) :=
  .product (.product (.tensor [count] .nnreal) .real) .nnreal
private abbrev scanOrder : FirstOrder (Scan count) :=
  .product stateOrder (.product .bool (.index [count]))

/-- The turns' semantic build has no remaining premise, at every lane list. -/
@[trust_claim] noncomputable def turnsEvidence {context : Ctx}
    (environment : FirstOrderContext (State count :: context)) (last : Shape.Index [count]) :
    (tested : List (Shape.Index [count])) →
      (ValueEvidence.build? environment scanOrder (turns last tested)).Premise
  | [] => by repeat constructor
  | _ :: earlier => by
      repeat first
        | exact turnsEvidence environment last earlier
        | constructor

/-- The scan's semantic build has no remaining premise, at every lane list. -/
@[trust_claim] noncomputable def scanEvidence {context : Ctx}
    (environment : FirstOrderContext (State count :: context)) :
    (lanes : List (Shape.Index [count])) → (fallback : Shape.Index [count]) →
      (ValueEvidence.build? environment (.index [count]) (scan lanes fallback)).Premise
  | [], _ => by repeat constructor
  | _ :: _, _ => by
      repeat first
        | exact turnsEvidence environment _ _
        | constructor

/-- The decoder uses only measurable first-order operations. -/
@[trust_claim] noncomputable def decoderEvidence {context : Ctx} [NeZero count]
    (environment : FirstOrderContext (.unitInterval :: .tensor [count] .nnreal :: context)) :
    ValueEvidence environment (.index [count]) decoder :=
  (ValueEvidence.build? environment (.index [count]) decoder).reconstruct (by
    repeat first
      | exact scanEvidence (FirstOrderContext.cons stateOrder
          (FirstOrderContext.cons (.tensor [count] .nnreal) environment)) _ _
      | constructor)

/-- Bind the weights once, then the uniform draw and C1's decoder. -/
@[trust_claim] noncomputable def callInterpretation {context : Ctx} (count : Nat) [NeZero count]
    {environment : FirstOrderContext context} {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights) :
    Interpretation environment (.index [count]) (code count weights) :=
  .bind (.ret weights evidence.measurable)
    (.bind (.uniform _) (.ret decoder (decoderEvidence _).measurable))

/-- Every interpretation of the call has C1's law, including at zero total. -/
@[trust_claim] theorem call_law {context : Ctx} (count : Nat) [NeZero count]
    {environment : FirstOrderContext context} {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (interpretation : Interpretation environment (.index [count]) (code count weights)) :
    ⟦interpretation⟧ = (laneDraw count).precomp _ evidence.measurable := by
  obtain ⟨interpretable, law⟩ := code_kernel interpretation
  refine Kernel.ext fun input => ?_
  have lawAt := law (HigherOrder.ofAtomicEnvironmentHom environment input)
  rw [HigherOrder.toAtomicEnvironment_ofAtomicEnvironment] at lawAt
  refine lawAt.trans ?_
  refine congrArg (laneDraw count) (funext fun lane => ?_)
  exact (HigherOrder.meaning_related weights evidence.pure _ input
    ((HigherOrder.environmentsRelated_iff_toAtomicEnvironment environment _ input).mpr
      (HigherOrder.toAtomicEnvironment_ofAtomicEnvironment environment input))) lane

end RePPL.Distributions.Categorical
