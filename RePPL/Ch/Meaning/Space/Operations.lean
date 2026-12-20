module

public import RePPL.Ch.Meaning.Space.Atoms
public import RePPL.Ch.Meaning.Space.Tensor
public import RePPL.Ch.Meaning.FirstOrder.List
public import RePPL.Ch.Carrier.Scalar
public import Probability.QuasiBorel.Measurable.Sum
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Operations

open Probability

/-- Interpret a binder whose new variable is stored at the environment head. -/
noncomputable def abstractValue {parameter : QuasiBorel.Space Types.randomSource}
    {argument result : Syntax.Type.Ty}
    (body : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space argument) parameter)
      (Types.space result)) : QuasiBorel.Hom parameter (Types.space (ty% argument → result)) :=
  QuasiBorel.Space.curry (QuasiBorel.Hom.comp body (QuasiBorel.Space.swap _ _))

/-- Sum elimination shares the captured environment across both alternatives.
The alternatives may land in any space, so values and code share it. -/
noncomputable def sumCases {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {codomain : QuasiBorel.Space Types.randomSource}
    (scrutinee : QuasiBorel.Hom (Types.environment context) (Types.space (ty% left ⊕ right)))
    (leftBody : QuasiBorel.Hom (Types.environment (left :: context)) codomain)
    (rightBody : QuasiBorel.Hom (Types.environment (right :: context)) codomain) :
    QuasiBorel.Hom (Types.environment context) codomain :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Space.uncurry (QuasiBorel.Space.copair (QuasiBorel.Space.curry leftBody)
      (QuasiBorel.Space.curry rightBody)))
    (QuasiBorel.Space.pair scrutinee (QuasiBorel.Hom.identity _))

@[simp, trust_claim] theorem sumCases_apply {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} {codomain : QuasiBorel.Space Types.randomSource}
    (scrutinee : QuasiBorel.Hom (Types.environment context) (Types.space (ty% left ⊕ right)))
    (leftBody : QuasiBorel.Hom (Types.environment (left :: context)) codomain)
    (rightBody : QuasiBorel.Hom (Types.environment (right :: context)) codomain)
    (input : (Types.environment context).Carrier) :
    sumCases scrutinee leftBody rightBody input =
      match scrutinee input with
      | .inl value => leftBody (value, input)
      | .inr value => rightBody (value, input) := by
  simp only [sumCases, QuasiBorel.Space.uncurry, QuasiBorel.Hom.comp, QuasiBorel.Space.pair,
    QuasiBorel.Space.evaluate, QuasiBorel.Space.copair, QuasiBorel.Space.first,
    QuasiBorel.Space.second, QuasiBorel.Space.curry, QuasiBorel.Hom.identity,
    QuasiBorel.Hom.apply]
  cases scrutinee.toFun input <;> rfl

/-- A measurable Boolean selects between arbitrary higher-order QBS values. -/
noncomputable def choose {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (condition : QuasiBorel.Hom (Types.environment context) (Types.space (ty% 𝔹)))
    (thenBranch elseBranch : QuasiBorel.Hom (Types.environment context) (Types.space result)) :
    QuasiBorel.Hom (Types.environment context) (Types.space result) where
  toFun := fun input =>
    match condition input with
    | true => thenBranch input
    | false => elseBranch input
  map_random := by
    intro random accepted
    let index : Bool → Nat := fun value =>
      match value with
      | true => 0
      | false => 1
    have partition : Types.randomSource.Partition
        (fun seed => index (condition (random seed))) := by
      intro branch
      exact condition.map_random accepted
        (Measure.Space.discrete_measurable (fun value => index value = branch))
    have branches : ∀ branch : Nat,
        (Types.space result).Random (fun seed =>
          if branch = 0 then thenBranch (random seed) else elseBranch (random seed)) := by
      intro branch
      by_cases zero : branch = 0
      · simpa only [zero, ite_eq_left] using thenBranch.map_random accepted
      · simpa only [zero, ite_false] using elseBranch.map_random accepted
    have combined := (Types.space result).piecewise partition branches
    have same : (fun seed =>
          match condition (random seed) with
          | true => thenBranch (random seed)
          | false => elseBranch (random seed)) =
        (fun seed =>
          if index (condition (random seed)) = 0 then thenBranch (random seed)
          else elseBranch (random seed)) := by
      funext seed
      cases condition (random seed) <;> rfl
    rw [same]
    exact combined

@[trust_claim] noncomputable def unaryValue :
    {operand result : Syntax.Type.Ty} →
      Syntax.Core.UnaryOp operand result →
      QuasiBorel.Hom (Types.space operand) (Types.space result)
  | _, _, .widen le =>
      QuasiBorel.Hom.ofMeasurable
        (Carrier.Scalar.unary_eval_measurable (.widen le) (.real _) (.real _))
  | _, _, .clamp =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .clamp (.real _) (.real _))
  | _, _, .sqrt row =>
      QuasiBorel.Hom.ofMeasurable
        (Carrier.Scalar.unary_eval_measurable (.sqrt row) (.real _) (.real _))
  | _, _, .exp =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .exp (.real _) (.real _))
  | _, _, .log =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .log (.real _) (.real _))
  | _, _, .log1p =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .log1p (.real _) (.real _))
  | _, _, .natToReal =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .natToReal .nat (.real _))
  | _, _, .natFloor =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .natFloor (.real _) .nat)
  | _, _, .neg =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .neg (.real _) (.real _))
  | _, _, .lgamma =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .lgamma (.real _) (.real _))
  | _, _, .sin =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .sin (.real _) (.real _))
  | _, _, .cos =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .cos (.real _) (.real _))
  | _, _, .atan =>
      QuasiBorel.Hom.ofMeasurable (Carrier.Scalar.unary_eval_measurable .atan (.real _) (.real _))
  | _, _, .normalCdf =>
      QuasiBorel.Hom.ofMeasurable
        (Carrier.Scalar.unary_eval_measurable .normalCdf (.real _) (.real _))
  | _, _, .logNormalCdf =>
      QuasiBorel.Hom.ofMeasurable
        (Carrier.Scalar.unary_eval_measurable .logNormalCdf (.real _) (.real _))
  | _, _, .tanh =>
      QuasiBorel.Hom.ofMeasurable
        (Carrier.Scalar.unary_eval_measurable .tanh (.real _) (.real _))
  | _, _, .logistic =>
      QuasiBorel.Hom.ofMeasurable
        (Carrier.Scalar.unary_eval_measurable .logistic (.real _) (.real _))
  | _, _, .classify d =>
      { toFun := Syntax.Core.UnaryOp.eval Carrier.Base.base (.classify d)
        map_random := fun accepted =>
          QuasiBorel.SumRandom.of_measurable (Measure.MeasurableMap.comp
            (Carrier.Scalar.unary_eval_measurable (.classify d) (.real .all) (.sum .unit (.real d)))
            accepted) }

@[trust_claim] theorem classifyValue_inr {d : Syntax.Type.Domain}
    {value : (Types.space (.real .all)).Carrier} {refined : (Types.space (.real d)).Carrier}
    (classified : unaryValue (.classify d) value = Sum.inr refined) : refined.val = value.val :=
  Carrier.Base.base.classify_inr classified

@[trust_claim] noncomputable def binaryValue :
    {left right result : Syntax.Type.Ty} →
      Syntax.Core.BinaryOp left right result →
      QuasiBorel.Hom (QuasiBorel.Space.product (Types.space left) (Types.space right))
        (Types.space result)
  | _, _, _, .add row =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base (.add row) pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp
            (Carrier.Scalar.binary_eval_measurable (.add row) (.real _) (.real _) (.real _))
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .mul row =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base (.mul row) pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp
            (Carrier.Scalar.binary_eval_measurable (.mul row) (.real _) (.real _) (.real _))
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .sub =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .sub pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp
            (Carrier.Scalar.binary_eval_measurable .sub (.real _) (.real _) (.real _))
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .div row =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base (.div row) pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp
            (Carrier.Scalar.binary_eval_measurable (.div row) (.real _) (.real _) (.real _))
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .lt d =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base (.lt d) pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp
            (Carrier.Scalar.binary_eval_measurable (.lt d) (.real _) (.real _) .bool)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natEq =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natEq pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natEq .nat .nat .bool)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natAdd =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natAdd pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natAdd .nat .nat .nat)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natSub =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natSub pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natSub .nat .nat .nat)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natMul =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natMul pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natMul .nat .nat .nat)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natDiv =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natDiv pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natDiv .nat .nat .nat)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natMod =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natMod pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natMod .nat .nat .nat)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }
  | _, _, _, .natLt =>
      { toFun := fun pair => Syntax.Core.BinaryOp.eval Carrier.Base.base .natLt pair.1 pair.2
        map_random := fun accepted =>
          Measure.MeasurableMap.comp (Carrier.Scalar.binary_eval_measurable .natLt .nat .nat .bool)
            (Measure.Space.pair_measurable accepted.1 accepted.2) }

@[trust_claim] noncomputable def nullaryValue :
    {result : Syntax.Type.Ty} → Syntax.Core.NullaryOp result → (Types.space result).Carrier
  | _, .pi => Syntax.Core.NullaryOp.eval Carrier.Base.base .pi
  | _, .positions shape =>
      RePPL.Ch.Meaning.FirstOrder.List.encode (element := .index shape)
        (Syntax.Type.Shape.enumerate shape)

theorem coordinate_random {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {random : Measure.Real.Carrier → (Types.space (ty% element^shape)).Carrier}
    (accepted : (Types.space (ty% element^shape)).Random random)
    (index : Syntax.Type.Shape.Index shape) :
    (Types.space element).Random fun seed => random seed index :=
  accepted (randomPair := fun seed => (seed, index))
    ⟨Types.randomSource.identity, (Types.atomic (.index shape)).constant index⟩

@[trust_claim] noncomputable def reduce (shape : Syntax.Type.Shape) (op : Syntax.Core.Reduction) :
    {element : Syntax.Type.Ty} →
      Syntax.Core.Numeric element →
      QuasiBorel.Hom (Types.space (ty% element^shape)) (Types.space element)
  | _, .real d row =>
      { toFun := fun tensor => Carrier.Base.base.reduce op (.real d row) fun index => tensor index
        map_random := fun accepted =>
          Measure.MeasurableMap.comp
            (Carrier.Scalar.reduce_eval_measurable op (.real d row) (.real d) shape)
            (Measure.Space.pi_measurable fun index => coordinate_random accepted index) }

theorem coordinate_random_real {shape : Syntax.Type.Shape} {d : Syntax.Type.Domain}
    {random : Measure.Real.Carrier → (Types.space (ty% (Syntax.Type.Ty.real d)^shape)).Carrier}
    (accepted : (Types.space (ty% (Syntax.Type.Ty.real d)^shape)).Random random) :
    Measure.MeasurableMap Measure.Real.borel
      (Measure.Space.pi fun _ : Syntax.Type.Shape.Index shape => Carrier.Space.realSpace d)
      (fun seed index => random seed index) :=
  Measure.Space.pi_measurable fun index => coordinate_random accepted index

theorem coordinate_random_index {updateShape targetShape : Syntax.Type.Shape}
    {random : Measure.Real.Carrier →
      (Types.space (ty% (Syntax.Type.Ty.index targetShape)^updateShape)).Carrier}
    (accepted :
      (Types.space (ty% (Syntax.Type.Ty.index targetShape)^updateShape)).Random random) :
    Measure.MeasurableMap Measure.Real.borel
      (Measure.Space.pi fun _ : Syntax.Type.Shape.Index updateShape =>
        Measure.Space.discrete (Syntax.Type.Shape.Index targetShape))
      (fun seed index => random seed index) :=
  Measure.Space.pi_measurable fun index => coordinate_random accepted index

@[trust_claim] noncomputable def dotGeneral {lhsShape rhsShape outShape : Syntax.Type.Shape}
    (spec : Syntax.Core.DotGeneralSpec) :
    {element : Syntax.Type.Ty} →
      Syntax.Core.Numeric element →
      spec.outputShape? lhsShape rhsShape = some outShape →
      QuasiBorel.Hom
        (QuasiBorel.Space.product (Types.space (ty% element^lhsShape))
          (Types.space (ty% element^rhsShape)))
        (Types.space (ty% element^outShape))
  | _, .real d row, valid =>
      QuasiBorel.Hom.comp (Tensor.ofEntries outShape (.real d))
        { toFun := fun pair =>
            Carrier.Base.base.dotGeneral spec (.real d row) valid
              (fun index => pair.1 index) (fun index => pair.2 index)
          map_random := fun accepted outIdx =>
            Measure.MeasurableMap.comp
              (Measure.Space.coordinate_measurable
                (fun _ : Syntax.Type.Shape.Index outShape => Carrier.Space.realSpace d) outIdx)
              (Measure.MeasurableMap.comp
                (Carrier.Scalar.dotGeneral_eval_measurable spec (.real d row) valid (.real d))
                (Measure.Space.pair_measurable
                  (coordinate_random_real accepted.1)
                  (coordinate_random_real accepted.2))) }

@[trust_claim] noncomputable def scatterAdd {targetShape updateShape : Syntax.Type.Shape} :
    {element : Syntax.Type.Ty} →
      Syntax.Core.Numeric element →
      QuasiBorel.Hom
        (QuasiBorel.Space.product (Types.space (ty% element^targetShape))
          (QuasiBorel.Space.product
            (Types.space (ty% (Syntax.Type.Ty.index targetShape)^updateShape))
            (Types.space (ty% element^updateShape))))
        (Types.space (ty% element^targetShape))
  | _, .real d row =>
      QuasiBorel.Hom.comp (Tensor.ofEntries targetShape (.real d))
        { toFun := fun triple =>
            Carrier.Base.base.scatterAdd (.real d row)
              (fun index => triple.1 index)
              (fun index => triple.2.1 index)
              (fun index => triple.2.2 index)
          map_random := fun accepted position =>
            Measure.MeasurableMap.comp
              (Measure.Space.coordinate_measurable
                (fun _ : Syntax.Type.Shape.Index targetShape => Carrier.Space.realSpace d) position)
              (Measure.MeasurableMap.comp
                (Carrier.Scalar.scatterAdd_eval_measurable (.real d row) (.real d))
                (Measure.Space.pair_measurable
                  (coordinate_random_real accepted.1)
                  (Measure.Space.pair_measurable
                    (coordinate_random_index accepted.2.1)
                    (coordinate_random_real accepted.2.2)))) }

end RePPL.Ch.Meaning.Space.Operations
