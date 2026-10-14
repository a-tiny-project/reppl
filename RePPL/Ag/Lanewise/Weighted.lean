import RePPL.Ag.Lanewise.Product
import RePPL.Ag.Templates.Requests
import Trust.Claim

/-! # Weighted sampling of a `vmap` lane by lane

A properly weighted sampler for the body, run once per lane, gives one for
the `vmap`: the lanes' draws form the tensor, and the weight is the product of
the lanes' weights, `ω = ∏ᵢ ωᵢ`. The delivered program stays a `vmap`: it maps
the body's weighted sampler over the lanes, then splits the tensor of weighted
draws into the tensor of draws and the product of the weights (`splitValue`).

* `splitValue_eval` reads the split: the draws lane by lane, and the product of
  the lanes' weights in the extended reals.
* `vmapWeighted` is the rule as an answer. A properly weighted answer for the
  body, asked at `vmapEncode`, gives the `vmap`'s properly weighted answer. Its
  proof is `product_properlyWeighted_at`, read with unit scales. -/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous RePPL.Ag.Templates

/-! ### Splitting a tensor of weighted draws -/

section Split

variable {context : Ctx} {shape : Shape} {ty : Ty}

/-- Split a tensor of weighted draws, at the head, into the tensor of draws and
the product of the weights. -/
def splitValue :
    Val (.tensor shape (.product ty .nnreal) :: context) (.product (.tensor shape ty) .nnreal) :=
  .pair (.tabulate (.projectFirst (.tensorIndex (.var (.tail .head)) (.var .head))))
    (.reduce .prod .nnreal
      (.tabulate (.projectSecond (.tensorIndex (.var (.tail .head)) (.var .head)))))

theorem splitValue_measurable {environment : FirstOrderContext context}
    (result : FirstOrder ty) :
    ∃ pure : Pure (splitValue (context := context) (shape := shape) (ty := ty)),
      ValueMeasurable (FirstOrderContext.cons (.tensor shape (.product result .nnreal)) environment)
        (.product (.tensor shape result) .nnreal) splitValue pure := by
  exact ⟨_, ValueMeasurable.pair (leftType := .tensor shape result) (rightType := .nnreal)
    (ValueMeasurable.tabulate (elementType := result)
      (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
        (ValueMeasurable.tensorIndex (elementType := .product result .nnreal)
          (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape (.product result .nnreal)) environment))
            (.tail .head))
          (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape (.product result .nnreal)) environment))
            .head))))
    (ValueMeasurable.reduce (elementType := .nnreal) .prod .nnreal
      (ValueMeasurable.tabulate (elementType := .nnreal)
        (ValueMeasurable.snd (leftType := result) (rightType := .nnreal)
        (ValueMeasurable.tensorIndex (elementType := .product result .nnreal)
          (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape (.product result .nnreal)) environment))
            (.tail .head))
          (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape (.product result .nnreal)) environment))
            .head)))))⟩

/-- The split keeps each lane's draw. -/
theorem splitValue_values (pure : Pure (splitValue (context := context) (shape := shape) (ty := ty)))
    (table : Shape.Index shape → ty.denote base × base.nnreal) (input : Env base context) :
    (splitValue.eval base pure (table, input)).1 = fun index => (table index).1 :=
  rfl

/-- The split's weight is the product of the lanes' weights. -/
@[trust_claim] theorem splitValue_weight (pure : Pure (splitValue (context := context) (shape := shape) (ty := ty)))
    (table : Shape.Index shape → ty.denote base × base.nnreal) (input : Env base context) :
    drawWeight (splitValue.eval base pure (table, input)) =
      Shape.fold ENNReal.mul ENNReal.one fun index => drawWeight (table index) := by
  change ENNReal.finite ((Shape.enumerate shape).foldr
    (fun index total => base.nnrealMul (table index).2 total) (base.nnrealLiteral 1)) = _
  rw [finite_fold]
  rfl

end Split

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

private theorem fold_one {ι : Type} :
    (entries : List ι) →
      entries.foldr (fun (_ : ι) total => ENNReal.mul ENNReal.one total) ENNReal.one = ENNReal.one
  | [] => rfl
  | _ :: rest => by
      show ENNReal.mul ENNReal.one (rest.foldr _ ENNReal.one) = ENNReal.one
      rw [fold_one rest, ENNReal.one_mul]

/-- The weighted sampling law at any first-order interpretations: lanes
properly weighted for the body at one input make the split `vmap` of the lanes
properly weighted for the `vmap` there. -/
@[trust_claim] theorem vmap_properlyWeighted (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    {exhibit : (context, argument) ⊢ Prob (.product ty .nnreal)}
    (delivered : HigherOrder.FirstOrderInterpretation environment
      (.product (.tensor shape result) .nnreal) (.bind (.vmap values exhibit) (.ret splitValue)))
    (target : HigherOrder.FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values body))
    (exhibitMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) (.product result .nnreal) exhibit)
    (bodyMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) result body)
    (input : Env base context)
    (lanes : ∀ index, ProperlyWeighted
      (bodyMeaning.kernel (values.eval base valuesPure input index, input))
      (exhibitMeaning.kernel (values.eval base valuesPure input index, input))) :
    ProperlyWeighted (target.kernel input) (delivered.kernel input) := by
  obtain ⟨splitPure, splitMeasurable⟩ :=
    splitValue_measurable (context := context) (shape := shape) (environment := environment) result
  have mapped : HigherOrder.FirstOrderInterpretation environment
      (.tensor shape (.product result .nnreal)) (.vmap values exhibit) :=
    .vmap argumentType valuesPure exhibitMeaning
  have split : MeasurableMap (FirstOrder.tensor shape (FirstOrder.product result .nnreal)).space
      (FirstOrder.product (FirstOrder.tensor shape result) .nnreal).space
      (fun table => splitValue.eval base splitPure (table, input)) :=
    MeasurableMap.comp splitMeasurable (Space.pair_measurable
    (MeasurableMap.identity (FirstOrder.tensor shape (FirstOrder.product result .nnreal)).space)
    (MeasurableMap.constant (FirstOrder.tensor shape (FirstOrder.product result .nnreal)).space
      environment.space input))
  have law := (HigherOrder.FirstOrderInterpretation.kernel_bind_ret
    (.tensor shape (.product result .nnreal)) splitPure delivered input split).trans
    (congrArg (fun measure => Measure.map measure _ split)
      (vmap_kernel_lanes argumentType valuesPure mapped exhibitMeaning input))
  rw [law, vmap_kernel_lanes argumentType valuesPure target bodyMeaning input]
  have product := product_properlyWeighted_at shape
    (firstOrderLanes (environment := environment) argumentType valuesPure exhibitMeaning)
    (firstOrderLanes (environment := environment) argumentType valuesPure bodyMeaning)
    (fun _ => ENNReal.one) input
    (fun table => splitValue.eval base splitPure (table, input)) split
    (fun table => splitValue_values splitPure table input)
    (fun table => splitValue_weight splitPure table input)
    (fun index => by
      rw [Measure.one_smul]
      exact lanes index)
  unfold Shape.fold at product
  rw [fold_one, Measure.one_smul] at product
  exact product

/-- The split `vmap` of delivered lanes, read first-order from the lanes'
reading and the split's own, is properly weighted for the `vmap` read from the
body's reading, at an input where every lane is properly weighted for the
body. The split is a fixed pure value, so its reading needs nothing from the
lanes. -/
@[trust_claim] theorem vmap_weighted_delivers (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    {exhibit : (context, argument) ⊢ Prob (.product ty .nnreal)}
    (exhibitMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) (.product result .nnreal) exhibit)
    (bodyMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) result body)
    (input : Env base context)
    (lanes : ∀ index, ProperlyWeighted
      (bodyMeaning.kernel (values.eval base valuesPure input index, input))
      (exhibitMeaning.kernel (values.eval base valuesPure input index, input))) :
    ProperlyWeighted
      ((HigherOrder.FirstOrderInterpretation.vmap (e := environment) argumentType valuesPure
        bodyMeaning).kernel input)
      ((HigherOrder.FirstOrderInterpretation.bind
        (HigherOrder.FirstOrderInterpretation.vmap (e := environment) argumentType valuesPure
          exhibitMeaning)
        (.ofInterpretation (Interpretation.ret splitValue
          (splitValue_measurable (context := context) (shape := shape)
            (environment := environment) result).choose_spec))).kernel input) :=
  vmap_properlyWeighted argumentType valuesPure _ _ exhibitMeaning bodyMeaning input lanes

/-- The weighted sampling rule as an answer: a properly weighted sampler for
the body at every parameter and lane gives one for the `vmap`. The exhibit maps
the body's sampler over the lanes and multiplies the lanes' weights. The lane
answer's ledger is the rule's. -/
@[macro_inline, trust_claim] def vmapWeighted {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    (bodyMeaning : Nonempty (Interpretation (FirstOrderContext.cons argumentType environment)
      result body))
    (lane : ChurchWeightedSamplerAnswer (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment) result
      (vmapEncode values encode (pure := valuesPure))
      (vmapEncode_measurable argumentType valuesMeasurable measurable) body) :
    ChurchWeightedSamplerAnswer source environment (.tensor shape result) encode measurable
      (.vmap values body) where
  exhibit := (.bind (.vmap values lane.exhibit) (.ret splitValue) :
    context ⊢ Prob (.product (.tensor shape ty) .nnreal))
  ledger := lane.ledger
  holds := by
    obtain ⟨bodyInterpretation⟩ := bodyMeaning
    obtain ⟨_, properlyWeighted, ⟨exhibitInterpretation, exhibitLaw⟩⟩ :=
      law_holds lane bodyInterpretation
    subst exhibitLaw
    obtain ⟨splitPure, splitMeasurable⟩ :=
      splitValue_measurable (context := context) (shape := shape) (environment := environment) result
    let interpretation := Interpretation.vmap argumentType valuesMeasurable bodyInterpretation
    let weighted := (Interpretation.vmap argumentType valuesMeasurable exhibitInterpretation).bind
      (Interpretation.ret splitValue splitMeasurable)
    refine law_holds_of interpretation
      ⟨⟦weighted⟧.precomp encode measurable, fun parameter => ?_, ⟨weighted, rfl⟩⟩
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    have law := vmap_properlyWeighted argumentType valuesPure (.ofInterpretation weighted)
      (.ofInterpretation interpretation) (.ofInterpretation exhibitInterpretation)
      (.ofInterpretation bodyInterpretation) (encode parameter) fun index => by
        have lawAt := properlyWeighted (parameter, index)
        rw [Kernel.precomp_apply, Kernel.precomp_apply] at lawAt
        rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
          HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
        exact lawAt
    rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
      HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
    exact law

end Answer

end RePPL.Ag.Lanewise
