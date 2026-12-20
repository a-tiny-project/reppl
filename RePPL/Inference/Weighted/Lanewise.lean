module

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Lanewise.Product
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Weighted.Law
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! # Weighted sampling of a `vmap` lane by lane

A weighted sampler for the body, run once per lane, gives one for the `vmap`:
the lanes' draws form the tensor, and the weight is the product of the lanes'
weights, `ω = ∏ᵢ ωᵢ`. The delivered program stays a `vmap`: it maps the body's
weighted sampler over the lanes, then splits the tensor of weighted draws into
the tensor of draws and the product of the weights (`splitValue`).

* `vmapAt` is the rule at the law. Its square is `Meaning.Square.Commutes.shape`
  of the lanes' squares, and the split meets the lanes' exit by
  `split_weightedLane`, the product of weighted lanes read as one weighted
  point (`Meaning.Square.shapewise_weightedLane`).
* `vmapWeighted` is the rule as an encoded answer: `vmapAt` read at
  `vmapEncode`, which covers the lanes' law encoding (`laneEncoding_covers`). -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Lanewise

open Density.Lanewise

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Weighted.Answer

/-! ### Splitting a tensor of weighted draws -/

section Split

variable {context : Ctx} {shape : Shape} {ty : Ty}

/-- Split a tensor of weighted draws, at the head, into the tensor of draws and
the product of the weights. -/
def splitValue :
    Val (.tensor shape (.product ty (.real .nonneg)) :: context)
      (.product (.tensor shape ty) (.real .nonneg)) :=
  ch% rows ⊢
    (tabulate fun (lane : Fin shape) => (rows[lane]).1,
      product (tabulate fun (lane : Fin shape) => (rows[lane]).2))

/-- The split is safe everywhere for any result type `ty` (including higher-order
closures). -/
@[safe_rule, trust_claim] theorem splitValue_safe :
    Meaning.Safe (splitValue (context := context) (shape := shape) (ty := ty)) Set.univ :=
  Meaning.Safe.pair
    (Meaning.Safe.tabulate
      (Meaning.Safe.projectFirst
        (Meaning.Safe.tensorIndex (Meaning.Safe.var (.tail .head)) (Meaning.Safe.var .head))))
    (Meaning.Safe.reduce .prod (.real .nonneg rfl)
      (Meaning.Safe.tabulate
        (Meaning.Safe.projectSecond
          (Meaning.Safe.tensorIndex (Meaning.Safe.var (.tail .head)) (Meaning.Safe.var .head)))))

/-- The split of draws whose type holds no thunk is pure. -/
theorem splitValue_pure (total : ty.total = true) :
    Pure (splitValue (context := context) (shape := shape) (ty := ty)) := by
  simp only [RePPL.Ch.Syntax.Core.Pure, splitValue, RePPL.Ch.Syntax.Core.Phrase.admitted,
    Bool.and_eq_true]
  repeat' constructor
  all_goals first
    | exact total
    | rfl
    | (show (ty.total && (Ty.real .nonneg).total) = true; rw [total]; rfl)

end Split

/-! ### The rule at the law -/

section Law

open Probability.QuasiBorel (Hom)

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

/-- Where a `vmap`'s body is read, beside an encoding: the tensor's entry at an
index, beside the encoded environment. -/
noncomputable def laneEncoding {X : RePPL.Inference.Core.Law.QSpace} {values : context ⊢ argument^shape}
    (valuesSafe : Meaning.Safe values Set.univ) (encode : Hom X (Types.environment context)) :
    Hom (Probability.QuasiBorel.Space.product X (Types.space (.index shape)))
      (Types.environment (argument :: context)) :=
  Probability.QuasiBorel.Space.pair
    (Hom.comp (Probability.QuasiBorel.Space.evaluate _ _)
      (Probability.QuasiBorel.Space.pair
        (Hom.comp (Meaning.Safe.Meaning.meaning values valuesSafe)
          (Hom.comp encode (Probability.QuasiBorel.Space.first _ _)))
        (Probability.QuasiBorel.Space.second _ _)))
    (Hom.comp encode (Probability.QuasiBorel.Space.first _ _))

/-- The split read at a table: the table of draws and the product of the
weights. -/
theorem split_meaningOn {context : Ctx} {shape : Shape} {ty : Ty}
    (splitSafe : Meaning.Safe (splitValue (context := context) (shape := shape) (ty := ty))
      Set.univ)
    (table : (Probability.QuasiBorel.Space.pi fun _ : Shape.Index shape =>
      Types.space (.product ty (.real .nonneg))).Carrier)
    (input : (Types.environment context).Carrier) :
    Meaning.Safe.meaningOn splitValue Set.univ splitSafe
        ⟨(Tensor.ofEntries shape (.product ty (.real .nonneg)) table, input), trivial⟩ =
      (Tensor.ofEntries shape ty fun index => (table index).1,
        RePPL.Ch.Carrier.Base.base.reduce (shape := shape) .prod (.real .nonneg rfl)
          fun index => (table index).2) := by
  unfold splitValue
  erw [Meaning.Safe.pairOn_apply, Meaning.Safe.reduceOn_apply]
  refine Prod.ext (Probability.QuasiBorel.Hom.ext fun index => ?_) ?_
  · erw [Meaning.Safe.tabulateOn_apply, Meaning.Safe.projectFirstOn_apply,
      Meaning.Safe.tensorIndexOn_apply, Meaning.Safe.varOn_apply, Meaning.Safe.varOn_apply]
    · rfl
    all_goals repeat' first
      | exact Meaning.Safe.var _
      | apply Meaning.Safe.projectFirst
      | apply Meaning.Safe.tensorIndex
  · refine congrArg (RePPL.Ch.Carrier.Base.base.reduce (shape := shape) .prod
      (.real .nonneg rfl)) (funext fun index => ?_)
    erw [Meaning.Safe.tabulateOn_apply, Meaning.Safe.projectSecondOn_apply,
      Meaning.Safe.tensorIndexOn_apply, Meaning.Safe.varOn_apply, Meaning.Safe.varOn_apply]
    · rfl
    all_goals repeat' first
      | exact Meaning.Safe.var _
      | apply Meaning.Safe.projectSecond
      | apply Meaning.Safe.tensorIndex
  all_goals repeat' first
    | exact Meaning.Safe.var _
    | apply Meaning.Safe.projectFirst
    | apply Meaning.Safe.projectSecond
    | apply Meaning.Safe.tensorIndex
    | apply Meaning.Safe.reduce
    | apply Meaning.Safe.tabulate

/-- The split of a table of weighted lanes, read through the weighted lane, is
the table read through the lanes run index by index. -/
theorem split_weightedLane {context : Ctx} {shape : Shape} {ty : Ty}
    (splitSafe : Meaning.Safe (splitValue (context := context) (shape := shape) (ty := ty))
      Set.univ)
    (table : (Probability.QuasiBorel.Space.pi fun _ : Shape.Index shape =>
      Types.space (.product ty (.real .nonneg))).Carrier)
    (input : (Types.environment context).Carrier) :
    Probability.QuasiBorel.SFinite.bind
        (Monad.Laws.embed .prob (Types.space (.product (.tensor shape ty) (.real .nonneg)))
          (Meaning.Safe.Meaning.meaning (.ret splitValue) (Meaning.Safe.ret splitSafe)
            (Tensor.ofEntries shape (.product ty (.real .nonneg)) table, input)))
        (Probability.QuasiBorel.SFinite.weightedLane (Types.space (.tensor shape ty))) =
      Probability.QuasiBorel.SFinite.map (Tensor.ofEntries shape ty)
        (Meaning.Square.shapewise shape
          (fun _ => Probability.QuasiBorel.SFinite.weightedLane (Types.space ty)) table) := by
  erw [Meaning.Safe.Meaning.meaning_apply, Meaning.Safe.ret_apply, Laws.embed_unit,
    Probability.QuasiBorel.SFinite.pure_bind, Meaning.Square.shapewise_weightedLane,
    Meaning.Square.weightedLane_point, Meaning.Square.weightedPoint_scale,
    Meaning.Square.weightedPoint_scale,
    Probability.QuasiBorel.SFinite.scale_natural, Probability.QuasiBorel.SFinite.map_pure]
  congr 2
  · erw [split_meaningOn]
    exact Product.finite_fold _ (Shape.enumerate shape)
  · erw [split_meaningOn]
    rfl

/-- The weighted rule at `vmap`, at arbitrary QBS encoding and arbitrary
argument and result types (no `FirstOrder` or `total` premises). -/
@[macro_inline, algorithm, trust_claim] def vmapWeightedAt {X : RePPL.Inference.Core.Law.QSpace}
    {encode : Hom X (Types.environment context)} {values : context ⊢ argument^shape}
    (valuesSafe : Meaning.Safe values Set.univ := by safe) {grade : Grade}
    {body : Code (argument :: context) grade ty}
    (lane : RePPL.Inference.Core.Answer (RePPL.Inference.Core.Law.churchLawSubject (argument :: context) grade ty)
      (RePPL.Inference.Exact.Law.weightedSamplerAt (laneEncoding valuesSafe encode) ty) body) :
    RePPL.Inference.Core.Answer (RePPL.Inference.Core.Law.churchLawSubject context grade (.tensor shape ty))
      (RePPL.Inference.Exact.Law.weightedSamplerAt encode (.tensor shape ty)) (.vmap values body) where
  exhibit := .bind (.vmap values lane.exhibit) (.ret splitValue)
  holds := by
    let sampler : Code (argument :: context) .prob (.product ty (.real .nonneg)) := lane.exhibit
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := lane.holds
    have splitSafe : Meaning.Safe (splitValue (context := context) (shape := shape) (ty := ty))
        Set.univ := splitValue_safe
    have targetSafe : Meaning.Safe (.vmap values body) Set.univ :=
      Meaning.Safe.vmap valuesSafe (Meaning.Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have mappedSafe : Meaning.Safe (.vmap values sampler) Set.univ :=
      Meaning.Safe.vmap valuesSafe
        (Meaning.Safe.safe_restrict sampler (fun _ _ => trivial) samplerSafe)
    have exhibitSafe : Meaning.Safe (.bind (.vmap values sampler) (.ret splitValue)) Set.univ :=
      Meaning.Safe.bind mappedSafe (Meaning.Safe.ret splitSafe)
    refine ⟨_, _, RePPL.Inference.Core.Law.lawDenotation _ targetSafe, fun x => ?_, ⟨exhibitSafe, rfl⟩⟩
    let input := encode x
    have squares : ∀ index,
        Hom.comp (Monad.Laws.embed grade (Types.space ty))
            (Tensor.vmapFactor (Meaning.Safe.Meaning.meaning values valuesSafe)
              (Meaning.Safe.Meaning.meaning body bodySafe) index) input =
          Hom.comp (Probability.QuasiBorel.SFinite.extend
              (Probability.QuasiBorel.SFinite.weightedLane (Types.space ty)))
            (Hom.comp (Monad.Laws.embed .prob (Types.space (.product ty (.real .nonneg))))
              (Tensor.vmapFactor (Meaning.Safe.Meaning.meaning values valuesSafe)
                (Meaning.Safe.Meaning.meaning sampler samplerSafe) index)) input :=
      fun index => (satisfied (x, index)).symm
    show _ = Monad.Laws.embed grade (Types.space (.tensor shape ty))
      (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input)
    erw [Meaning.Safe.Meaning.bind_embed_everywhere (.vmap values sampler) (.ret splitValue)
        exhibitSafe mappedSafe (Meaning.Safe.ret splitSafe) input,
      Meaning.Safe.Values.vmap_apply values sampler mappedSafe valuesSafe samplerSafe input,
      Meaning.Safe.Values.vmap_apply values body targetSafe valuesSafe bodySafe input,
      Laws.embed_map .prob (Tensor.ofEntries shape (.product ty (.real .nonneg))),
      Laws.embed_map grade (Tensor.ofEntries shape ty), Laws.embed_product .prob shape,
      Laws.embed_product grade shape, Tensor.Laws.product_congr_at .sfin shape _ _ squares,
      Meaning.Square.product_bind_shape shape
        (fun index => Hom.comp (Monad.Laws.embed .prob (Types.space (.product ty (.real .nonneg))))
          (Tensor.vmapFactor (Meaning.Safe.Meaning.meaning values valuesSafe)
            (Meaning.Safe.Meaning.meaning sampler samplerSafe) index))
        (fun _ => Probability.QuasiBorel.SFinite.weightedLane (Types.space ty)) input]
    rw [Probability.QuasiBorel.SFinite.map_bind, Probability.QuasiBorel.SFinite.bind_assoc,
      Probability.QuasiBorel.SFinite.bind_map]
    exact congrArg (Probability.QuasiBorel.SFinite.bind _) (Hom.ext fun table =>
      split_weightedLane splitSafe table input)

/-- The weighted rule at `vmap`, at the law: a weighted sampler of the body at
every entry of the tensor beside each encoded environment gives one of the
`vmap`. -/
@[macro_inline, trust_claim] def vmapAt {X : RePPL.Inference.Core.Law.QSpace}
    {encode : Hom X (Types.environment context)} {values : context ⊢ argument^shape}
    (valuesSafe : Meaning.Safe values Set.univ) (_total : ty.total = true) {grade : Grade}
    {body : Code (argument :: context) grade ty}
    (lane : RePPL.Inference.Core.Answer (RePPL.Inference.Core.Law.churchLawSubject (argument :: context) grade ty)
      (RePPL.Inference.Exact.Law.weightedSamplerAt (laneEncoding valuesSafe encode) ty) body) :
    RePPL.Inference.Core.Answer (RePPL.Inference.Core.Law.churchLawSubject context grade (.tensor shape ty))
      (RePPL.Inference.Exact.Law.weightedSamplerAt encode (.tensor shape ty)) (.vmap values body) :=
  vmapWeightedAt valuesSafe lane

end Law

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The parameter and position of a lane, read as a first-order encoding.
A rule under the map can extend this encoding at its next binder. -/
noncomputable abbrev vmapEncoding (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {encode : α → Env base context} (measurable : MeasurableMap source environment.space encode) :
    Exact.Encoded.Encoding (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment) :=
  .ofPair _ (vmapEncode_measurable argumentType valuesMeasurable measurable)

/-- The lanes' law encoding reaches every entry of the tensor beside each
encoded environment: the entry's atomic reading is the tensor's evaluated
there. -/
@[trust_claim] theorem laneEncoding_covers (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesSafe : Meaning.Safe values Set.univ)
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {encode : α → Env base context} (measurable : MeasurableMap source environment.space encode) :
    ∀ point, ∃ parameter,
      RePPL.Inference.Exact.Encoded.lawEncoding
          (vmapEncoding argumentType valuesMeasurable measurable).measurable parameter =
        laneEncoding valuesSafe (RePPL.Inference.Exact.Encoded.lawEncoding measurable) point :=
  fun point => ⟨point, Prod.ext
    ((congrArg (fun tensor =>
        Comparison.ofAtomic (FirstOrder.tensor shape argumentType) tensor point.2)
      (Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
        (FirstOrder.tensor shape argumentType) values valuesPure valuesSafe (encode point.1))).symm.trans
      (congrArg (fun tensor => tensor point.2)
        (Comparison.ofAtomic_toAtomic (FirstOrder.tensor shape argumentType) _))) rfl⟩

/-- The weighted sampling rule at an encoding's parameters: a properly
weighted sampler for the body at every parameter and lane gives one for the
`vmap`. It is the rule at the law (`vmapAt`): the lanes' answer moves to
`laneEncoding`, which `vmapEncode` covers. -/
@[macro_inline, trust_claim] def vmapWeighted {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {grade : Grade} {body : Code (argument :: context) grade ty}
    (_bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) result body)
    (lane : Weighted.Answer.Encoded.WeightedSamplerAnswer _ _ body
      (vmapEncoding argumentType valuesMeasurable measurable)) :
    RePPL.Inference.Core.Answer
      (RePPL.Inference.Core.Law.churchLawSubject context grade (.tensor shape ty))
      (RePPL.Inference.Exact.Law.weightedSamplerAt
        (RePPL.Inference.Exact.Encoded.lawEncoding measurable) (.tensor shape ty))
      (.vmap values body) :=
  vmapAt (Meaning.Safe.of_pure valuesPure (region := Set.univ)) (FirstOrder.total result)
    (RePPL.Inference.Weighted.Law.reencode lane
      (laneEncoding_covers argumentType (Meaning.Safe.of_pure valuesPure (region := Set.univ))
        valuesMeasurable measurable))

end Answer

end RePPL.Inference.Weighted.Lanewise
