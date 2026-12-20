module

public import RePPL.Ch.Carrier.Space
public import Probability.Measure.Product.Countable
public import Probability.Analysis.Trigonometric.Measurable
public import Probability.Analysis.Gaussian.Cdf.Logarithm
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Scalar

open Probability.Measure Probability.Measure.Real Probability.Real

@[trust_claim] theorem real_inclusion_measurable (d : Syntax.Type.Domain) :
    MeasurableMap (Space.realSpace d) borel (fun x : Base.base.Refined d => x.val) :=
  Space.comap_map Subtype.val borel

@[trust_claim] theorem unary_eval_measurable {a b : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp a b)
    (ae : Syntax.FirstOrder a) (be : Syntax.FirstOrder b) :
    MeasurableMap ae.space be.space (op.eval Base.base) := by
  cases op with
  | widen le =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base (.widen le))
        (real_inclusion_measurable _)
  | clamp =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .clamp)
        (MeasurableMap.comp (monotone_measurable fun _ _ bound => NNReal.ofReal_monotone bound)
          (real_inclusion_measurable _))
  | classify d =>
      exact MeasurableMap.comp (Space.classify_measurable (Space.domain_measurable d))
        (real_inclusion_measurable _)
  | sqrt row =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base (.sqrt row))
        (MeasurableMap.comp
          (monotone_measurable fun _ _ bound =>
            Probability.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))
          (real_inclusion_measurable _))
  | exp =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .exp)
        (MeasurableMap.comp Probability.Analysis.exp_measurable (real_inclusion_measurable _))
  | log =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .log)
        (MeasurableMap.comp Probability.Analysis.Logarithm.log_measurable
          (real_inclusion_measurable _))
  | log1p =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .log1p)
        (MeasurableMap.comp Probability.Analysis.Logarithm.log_measurable
          (measurable_add (MeasurableMap.constant _ _ _) (real_inclusion_measurable _)))
  | natToReal => exact MeasurableMap.from_discrete _ _
  | natFloor => exact MeasurableMap.comp Space.natFloor_measurable (real_inclusion_measurable _)
  | neg =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .neg)
        (MeasurableMap.comp neg_measurable (real_inclusion_measurable _))
  | lgamma =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .lgamma)
        (MeasurableMap.comp Probability.Analysis.lgamma_measurable (real_inclusion_measurable _))
  | sin =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .sin)
        (MeasurableMap.comp Probability.Analysis.sin_measurable (real_inclusion_measurable _))
  | cos =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .cos)
        (MeasurableMap.comp Probability.Analysis.cos_measurable (real_inclusion_measurable _))
  | atan =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .atan)
        (MeasurableMap.comp Probability.Analysis.atan_measurable (real_inclusion_measurable _))
  | normalCdf =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .normalCdf)
        (MeasurableMap.comp Probability.Analysis.Gaussian.cdf_measurable
          (real_inclusion_measurable _))
  | logNormalCdf =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .logNormalCdf)
        (MeasurableMap.comp Probability.Analysis.Gaussian.logCdf_measurable
          (real_inclusion_measurable _))
  | tanh =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .tanh)
        (MeasurableMap.comp Smooth.tanh_measurable (real_inclusion_measurable _))
  | logistic =>
      exact Space.subtype_measurable (function := Syntax.Core.UnaryOp.eval Base.base .logistic)
        (MeasurableMap.comp Smooth.logistic_measurable (real_inclusion_measurable _))

@[trust_claim] theorem binary_eval_measurable {a b c : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp a b c) (ae : Syntax.FirstOrder a) (be : Syntax.FirstOrder b)
    (ce : Syntax.FirstOrder c) :
    MeasurableMap (Space.product ae.space be.space) ce.space
      (fun pair => op.eval Base.base pair.1 pair.2) := by
  cases op with
  | add row =>
      exact Space.subtype_measurable
        (function := fun pair : _ × _ =>
          Syntax.Core.BinaryOp.eval Base.base (.add row) pair.1 pair.2)
        (measurable_add
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.first_measurable _ _))
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.second_measurable _ _)))
  | mul row =>
      exact Space.subtype_measurable
        (function := fun pair : _ × _ =>
          Syntax.Core.BinaryOp.eval Base.base (.mul row) pair.1 pair.2)
        (measurable_mul
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.first_measurable _ _))
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.second_measurable _ _)))
  | sub =>
      exact Space.subtype_measurable
        (function := fun pair : _ × _ => Syntax.Core.BinaryOp.eval Base.base .sub pair.1 pair.2)
        (measurable_sub
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.first_measurable _ _))
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.second_measurable _ _)))
  | div row =>
      exact Space.subtype_measurable
        (function := fun pair : _ × _ =>
          Syntax.Core.BinaryOp.eval Base.base (.div row) pair.1 pair.2)
        (measurable_div
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.first_measurable _ _))
          (MeasurableMap.comp (real_inclusion_measurable _) (Space.second_measurable _ _)))
  | lt d =>
      exact boolIndicator_measurable (measurable_lt
        (MeasurableMap.comp (real_inclusion_measurable _) (Space.first_measurable _ _))
        (MeasurableMap.comp (real_inclusion_measurable _) (Space.second_measurable _ _)))
  | natEq | natAdd | natSub | natMul | natDiv | natMod | natLt =>
      exact MeasurableMap.uncurry_of_countable_first id (fun _ _ equal => equal)
        (fun _ _ _ => trivial)

@[trust_claim] theorem reduce_eval_measurable {a : Syntax.Type.Ty} (op : Syntax.Core.Reduction)
    (numeric : Syntax.Core.Numeric a) (evidence : Syntax.FirstOrder a) (shape : Syntax.Type.Shape) :
    MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => evidence.space) evidence.space
      (Base.base.reduce op numeric) := by
  cases numeric with
  | real d row =>
      have coordinates : ∀ index : Syntax.Type.Shape.Index shape,
          MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
            (Space.realSpace d) (fun tensor => tensor index) := fun index =>
              Space.coordinate_measurable
                (fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d) index
      have add :
          ∀ {left right : (Syntax.Type.Shape.Index shape → Base.base.Refined d) →
            Base.base.Refined d},
              MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) left →
                MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) right →
                MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) (fun input =>
                    Syntax.Core.BinaryOp.eval Base.base (.add (Syntax.Type.Domain.numeric_add row))
                      (left input) (right input)) := fun left right =>
                        MeasurableMap.comp
                          (binary_eval_measurable (.add (Syntax.Type.Domain.numeric_add row))
                            (.real d) (.real d) (.real d))
                          (Space.pair_measurable left right)
      have mul :
          ∀ {left right : (Syntax.Type.Shape.Index shape → Base.base.Refined d) →
            Base.base.Refined d},
              MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) left →
                MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) right →
                MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) (fun input =>
                    Syntax.Core.BinaryOp.eval Base.base (.mul (Syntax.Type.Domain.numeric_mul row))
                      (left input) (right input)) := fun left right =>
                        MeasurableMap.comp
                          (binary_eval_measurable (.mul (Syntax.Type.Domain.numeric_mul row))
                            (.real d) (.real d) (.real d))
                          (Space.pair_measurable left right)
      have less :
          ∀ {left right : (Syntax.Type.Shape.Index shape → Base.base.Refined d) →
            Base.base.Refined d},
              MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) left →
                MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.realSpace d) right →
                MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d)
                  (Space.discrete Bool) (fun input =>
                    Syntax.Core.BinaryOp.eval Base.base (.lt d) (left input)
                      (right input)) := fun left right =>
                        MeasurableMap.comp
                          (binary_eval_measurable (.lt d) (.real d) (.real d) .bool)
                          (Space.pair_measurable left right)
      change MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => Space.realSpace d) (Space.realSpace d)
        (op.apply
          (Syntax.Core.BinaryOp.eval Base.base (.add (Syntax.Type.Domain.numeric_add row)))
          (Syntax.Core.BinaryOp.eval Base.base (.mul (Syntax.Type.Domain.numeric_mul row)))
          (Syntax.Core.BinaryOp.eval Base.base (.lt d))
          ⟨Base.base.rat 0, Base.base.rat_mem (Syntax.Type.Domain.numeric_zero row)⟩
          ⟨Base.base.rat 1, Base.base.rat_mem (Syntax.Type.Domain.numeric_one row)⟩)
      cases op with
      | sum =>
          exact Space.fold_measurable
            (step := Syntax.Core.BinaryOp.eval Base.base
              (.add (Syntax.Type.Domain.numeric_add row)))
            add coordinates _
      | prod =>
          exact Space.fold_measurable
            (step := Syntax.Core.BinaryOp.eval Base.base
              (.mul (Syntax.Type.Domain.numeric_mul row)))
            mul coordinates _
      | max =>
          exact Space.foldFirst_measurable
            (step := fun left right =>
              bif Syntax.Core.BinaryOp.eval Base.base (.lt d) left right then right else left)
            (fun left right => Space.cond_measurable (less left right) right left) coordinates _
      | min =>
          exact Space.foldFirst_measurable
            (step := fun left right =>
              bif Syntax.Core.BinaryOp.eval Base.base (.lt d) left right then left else right)
            (fun left right => Space.cond_measurable (less left right) left right) coordinates _

@[trust_claim] theorem dotGeneral_eval_measurable {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
    (numeric : Syntax.Core.Numeric element)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (evidence : Syntax.FirstOrder element) :
    MeasurableMap
      (Space.product
        (Space.pi fun _ : Syntax.Type.Shape.Index lhsShape => evidence.space)
        (Space.pi fun _ : Syntax.Type.Shape.Index rhsShape => evidence.space))
      (Space.pi fun _ : Syntax.Type.Shape.Index outShape => evidence.space)
      (fun pair => Base.base.dotGeneral spec numeric valid pair.1 pair.2) := by
  cases numeric with
  | real d row =>
      refine Space.pi_measurable fun outIdx => ?_
      refine MeasurableMap.comp
        (reduce_eval_measurable .sum (.real d row) (.real d) (spec.contractShape lhsShape))
        (Space.pi_measurable fun kIdx => ?_)
      refine MeasurableMap.comp
        (binary_eval_measurable (.mul (Syntax.Type.Domain.numeric_mul row))
          (.real d) (.real d) (.real d))
        (Space.pair_measurable
          (MeasurableMap.comp
            (Space.coordinate_measurable
              (fun _ : Syntax.Type.Shape.Index lhsShape => Space.realSpace d)
              (spec.lhsIndex valid outIdx kIdx))
            (Space.first_measurable _ _))
          (MeasurableMap.comp
            (Space.coordinate_measurable
              (fun _ : Syntax.Type.Shape.Index rhsShape => Space.realSpace d)
              (spec.rhsIndex valid outIdx kIdx))
            (Space.second_measurable _ _)))

@[trust_claim] theorem scatterAdd_eval_measurable {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    (evidence : Syntax.FirstOrder element) :
    MeasurableMap
      (Space.product
        (Space.pi fun _ : Syntax.Type.Shape.Index targetShape => evidence.space)
        (Space.product
          (Space.pi fun _ : Syntax.Type.Shape.Index updateShape =>
            Space.discrete (Syntax.Type.Shape.Index targetShape))
          (Space.pi fun _ : Syntax.Type.Shape.Index updateShape => evidence.space)))
      (Space.pi fun _ : Syntax.Type.Shape.Index targetShape => evidence.space)
      (fun triple => Base.base.scatterAdd numeric triple.1 triple.2.1 triple.2.2) := by
  cases numeric with
  | real d row =>
      cases evidence
      refine Space.pi_measurable fun position => ?_
      refine MeasurableMap.comp
        (binary_eval_measurable (.add (Syntax.Type.Domain.numeric_add row))
          (.real d) (.real d) (.real d))
        (Space.pair_measurable ?_ ?_)
      · exact MeasurableMap.comp
          (Space.coordinate_measurable
            (fun _ : Syntax.Type.Shape.Index targetShape => Space.realSpace d) position)
          (Space.first_measurable _ _)
      · refine MeasurableMap.comp
          (reduce_eval_measurable .sum (.real d row) (.real d) updateShape)
          (Space.pi_measurable fun updateIdx => ?_)
        have condMap :
            MeasurableMap
              (Space.product
                (Space.pi fun _ : Syntax.Type.Shape.Index targetShape => Space.realSpace d)
                (Space.product
                  (Space.pi fun _ : Syntax.Type.Shape.Index updateShape =>
                    Space.discrete (Syntax.Type.Shape.Index targetShape))
                  (Space.pi fun _ : Syntax.Type.Shape.Index updateShape => Space.realSpace d)))
              (Space.discrete Bool)
              (fun triple =>
                Syntax.Type.Shape.indexEqual targetShape (triple.2.1 updateIdx) position) := by
          refine MeasurableMap.comp
            (MeasurableMap.from_discrete (Space.discrete Bool)
              (fun idx => Syntax.Type.Shape.indexEqual targetShape idx position))
            (MeasurableMap.comp
              (Space.coordinate_measurable
                (fun _ : Syntax.Type.Shape.Index updateShape =>
                  Space.discrete (Syntax.Type.Shape.Index targetShape))
                updateIdx)
              (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
        have updMap :
            MeasurableMap
              (Space.product
                (Space.pi fun _ : Syntax.Type.Shape.Index targetShape => Space.realSpace d)
                (Space.product
                  (Space.pi fun _ : Syntax.Type.Shape.Index updateShape =>
                    Space.discrete (Syntax.Type.Shape.Index targetShape))
                  (Space.pi fun _ : Syntax.Type.Shape.Index updateShape => Space.realSpace d)))
              (Space.realSpace d)
              (fun triple => triple.2.2 updateIdx) :=
          MeasurableMap.comp
            (Space.coordinate_measurable
              (fun _ : Syntax.Type.Shape.Index updateShape => Space.realSpace d) updateIdx)
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))
        have zeroMap :
            MeasurableMap
              (Space.product
                (Space.pi fun _ : Syntax.Type.Shape.Index targetShape => Space.realSpace d)
                (Space.product
                  (Space.pi fun _ : Syntax.Type.Shape.Index updateShape =>
                    Space.discrete (Syntax.Type.Shape.Index targetShape))
                  (Space.pi fun _ : Syntax.Type.Shape.Index updateShape => Space.realSpace d)))
              (Space.realSpace d)
              (fun _ => ⟨Base.base.rat 0, Base.base.rat_mem (Syntax.Type.Domain.numeric_zero row)⟩) :=
          MeasurableMap.constant _ (Space.realSpace d)
            ⟨Base.base.rat 0, Base.base.rat_mem (Syntax.Type.Domain.numeric_zero row)⟩
        simp only [← Bool.cond_eq_ite]
        intro set hset
        exact Space.cond_measurable condMap updMap zeroMap hset

end RePPL.Ch.Carrier.Scalar
