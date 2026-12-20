module

public import RePPL.Inference.Weighted.Fix.Marginal
public import RePPL.Inference.Weighted.Unit
public import RePPL.Inference.Weighted.ExactBlock
meta import RePPL.Inference.Weighted.Fix.Marginal
meta import Trust.Claim

/-!
# Marginals of the answers built from a target's own pieces

One theorem per answer constructor, each registered with `@[fix_marginal]`
under the constructor and stated over its arguments, so `fix_marginal` reads
an answer's construction and never its exhibit:

- an unscored draw (`liftWeighted`) has the target itself;
- a probability program's exact sampler (`unitWeighted`) has the program;
- a score (`scoreWeighted`) has the unit return;
- a bind of two answers (`Rules.Bind.weightedBind`) has the bind of
  their marginals.

`scoreWeightedSource` and `ExactBlock.weightedBind` unfold to these.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Fix.Marginal.Answers

open Probability Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools
open RePPL.Inference.Exact.Encoded RePPL.Inference.Weighted.Compose
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Probability.Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {encoding : Encoding source environment}

/-- Pairing each point with a weight and dropping the weight leaves the law. -/
@[trust_claim] theorem map_first_pair {ty : Ty} {resultType : FirstOrder ty}
    (measure : Measure resultType.space) (weigh : ty.denote base → (Ty.real .nonneg).denote base)
    (measurable : MeasurableMap resultType.space
      (FirstOrder.product resultType (.real .nonneg)).space (fun point => (point, weigh point))) :
    (measure.map (fun point => (point, weigh point)) measurable).map Prod.fst
        (first_measurable resultType) =
      measure := by
  rw [Measure.Measure.map_comp]
  exact Measure.Measure.map_id measure

/-- An unscored draw's marginal is the target. -/
@[fix_marginal, trust_claim] theorem marginal_liftWeighted {state : Ty}
    {stateType : FirstOrder state} {program : context ⊢ Prob state}
    (sampler : Exact.Encoded.SampleAnswer source environment program encoding) :
    Marginal stateType (Weighted.Unit.liftWeighted sampler) (.lift program) := by
  let sampler := Exact.Sampler.Law.toKernel stateType sampler
  obtain ⟨programMeaning, _, ⟨same, _⟩, ⟨delivered, deliveredLaw⟩⟩ := law_view sampler
  subst same
  let unit := Weighted.Unit.unitDensity (result := stateType) environment
  refine ⟨programMeaning.lift,
    weightedProgramFirstOrder delivered unit (Meaning.Safe.of_pure unit.evidence.pure (region := _)),
    fun parameter => ?_⟩
  have law := congrArg (fun kernel : Kernel source stateType.space => kernel parameter) deliveredLaw
  simp only [Kernel.precomp_apply] at law
  rw [FirstOrderInterpretation.kernel_lift_apply programMeaning.lift]
  refine law.symm.trans (Eq.trans ?_ (congrArg
    (fun measure => measure.map Prod.fst (first_measurable stateType))
    (weightedProgram_delivers delivered unit (Meaning.Safe.of_pure unit.evidence.pure (region := _))
      (encoding.encode parameter))).symm)
  exact (map_first_pair _ _ _).symm

/-- A probability program's exact sampler has the program as its marginal. -/
@[fix_marginal, trust_claim] theorem marginal_unitWeighted {state : Ty}
    {stateType : FirstOrder state} {program : context ⊢ Prob state}
    (sampler : Exact.Encoded.SampleAnswer source environment program encoding) :
    Marginal stateType (Weighted.Unit.unitWeighted sampler) program := by
  let sampler := Exact.Sampler.Law.toKernel stateType sampler
  obtain ⟨programMeaning, _, ⟨same, _⟩, ⟨delivered, deliveredLaw⟩⟩ := law_view sampler
  subst same
  let unit := Weighted.Unit.unitDensity (result := stateType) environment
  refine ⟨programMeaning,
    weightedProgramFirstOrder delivered unit (Meaning.Safe.of_pure unit.evidence.pure (region := _)),
    fun parameter => ?_⟩
  have law := congrArg (fun kernel : Kernel source stateType.space => kernel parameter) deliveredLaw
  simp only [Kernel.precomp_apply] at law
  refine law.symm.trans (Eq.trans ?_ (congrArg
    (fun measure => measure.map Prod.fst (first_measurable stateType))
    (weightedProgram_delivers delivered unit (Meaning.Safe.of_pure unit.evidence.pure (region := _))
      (encoding.encode parameter))).symm)
  exact (map_first_pair _ _ _).symm

/-- A score's marginal is the unit return. -/
@[fix_marginal, trust_claim] theorem marginal_scoreWeighted
    (weight : Exact.Law.Continuous.Law.Scalar context) :
    Marginal FirstOrder.unit
      (Weighted.Unit.scoreWeighted (encode := Exact.Encoded.lawEncoding encoding.measurable)
        weight)
      (.lift (.ret .unit)) := by
  let church : ChurchValue environment (.real .nonneg) :=
    ⟨weight.value, (Meaning.Measurable.ValueEvidence.build? environment _ weight.value).reconstruct
      ⟨weight.executable⟩⟩
  let delivered : FirstOrderInterpretation environment FirstOrder.unit (.ret .unit) :=
    FirstOrderInterpretation.ret (by rfl : Pure (.unit : context ⊢ Ty.unit))
  let density := church.weaken FirstOrder.unit
  refine ⟨delivered.lift,
    weightedProgramFirstOrder delivered density
      (Meaning.Safe.of_pure density.evidence.pure (region := _)),
    fun parameter => ?_⟩
  rw [FirstOrderInterpretation.kernel_lift_apply delivered.lift]
  refine Eq.trans ?_ (congrArg (fun measure => measure.map Prod.fst (first_measurable FirstOrder.unit))
    (weightedProgram_delivers delivered density
      (Meaning.Safe.of_pure density.evidence.pure (region := _)) (encoding.encode parameter))).symm
  exact (map_first_pair _ _ _).symm

/-- A bind of two answers has the bind of their marginals: the first draw's
weight never reaches the continuation's value. -/
@[fix_marginal, trust_claim] theorem marginal_weightedBind {firstGrade nextGrade : Grade}
    {current result : Ty} {currentType : FirstOrder current} {resultType : FirstOrder result}
    {first : Code context firstGrade current}
    {continuation : Code (current :: context) nextGrade result}
    {firstAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment first encoding}
    {nextAnswer : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Probability.Measure.Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) continuation
      (Encoding.extend currentType (inner := encoding))}
    {firstChild : Code context firstGrade current}
    {nextChild : Code (current :: context) nextGrade result}
    (firsts : Marginal currentType firstAnswer firstChild)
    (nexts : Marginal resultType nextAnswer nextChild) :
    Marginal resultType (Weighted.Cells.BindRule.weightedBind currentType firstAnswer nextAnswer)
      (.bind firstChild nextChild) := by
  obtain ⟨firstMeaning, firstReading, firstLaw⟩ := firsts
  obtain ⟨nextMeaning, nextReading, nextLaw⟩ := nexts
  refine ⟨firstMeaning.bind nextMeaning,
    weightedBindFirstOrder environment currentType resultType firstReading nextReading,
    fun parameter => ?_⟩
  refine (FirstOrderInterpretation.kernel_bind firstMeaning nextMeaning _).trans ?_
  refine Eq.trans ?_ (congrArg (fun measure => measure.map Prod.fst (first_measurable resultType))
    (weightedBind_delivers environment currentType resultType firstReading nextReading
      (encoding.encode parameter))).symm
  rw [firstLaw parameter, Measure.Measure.bind_map, Measure.Measure.map_bind]
  refine congrArg (Measure.Measure.bind _) (Kernel.ext fun draw => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.map_apply, reweight_apply]
  refine (nextLaw (parameter, draw.1)).trans
    (Eq.trans ?_ (Measure.Measure.map_comp _ _ _ _ _).symm)
  rw [sectionAt_apply]
  rfl

end RePPL.Inference.Weighted.Fix.Marginal.Answers
