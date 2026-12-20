module

public import Probability.Analysis.Dirichlet.Conjugate
public import RePPL.Inference.Marginal.Family
import RePPL.Ch.Meaning.Safe.Reading
public import RePPL.Inference.Density.Distributions.Dirichlet
public import RePPL.Distributions.Dirichlet.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.DirichletCategorical

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Distributions RePPL.Distributions.Dirichlet
open RePPL.Distributions.Dirichlet.Code (Weights)

variable {dimension : Nat}

/-- A category of `dimension + 1`. -/
abbrev Category (dimension : Nat) : Ty := .index [dimension + 1]

@[reducible] ch def weightsDraw {dimension : Nat} (alpha : Weights dimension) ⊢
    Prob (Weights dimension) :=
  Dirichlet.Code.code dimension alpha

@[reducible] ch def categoryLikelihood {dimension : Nat} (category : Category dimension)
    (weights : Weights dimension) ⊢ ℝ≥0 :=
  toNNReal weights[category]

@[reducible] ch def categoryEvidence {dimension : Nat} (category : Category dimension)
    (alpha : Weights dimension) ⊢ ℝ≥0 :=
  toNNReal (alpha[category] / Code.total alpha dimension (Nat.le_refl dimension))

@[reducible] ch def categoryUpdate {dimension : Nat} (category : Category dimension)
    (alpha : Weights dimension) ⊢ Weights dimension :=
  ⟨(lane : Fin [dimension + 1]) ↦ if lane == category then alpha[lane] + 1 else alpha[lane]⟩

@[safe_rule] theorem weightsDraw_safe : Safe (weightsDraw (dimension := dimension)) Measure.Set.univ := Law.code_safe rfl
theorem categoryLikelihood_safe : Safe (categoryLikelihood (dimension := dimension)) Measure.Set.univ := Safe.of_pure rfl _
theorem categoryEvidence_pure : Pure (categoryEvidence (dimension := dimension)) :=
  Bool.and_eq_true_iff.mpr ⟨rfl, Law.total_pure rfl dimension (Nat.le_refl dimension)⟩
@[safe_rule] theorem categoryEvidence_safe : Safe (categoryEvidence (dimension := dimension)) Measure.Set.univ :=
  Safe.of_pure categoryEvidence_pure _
theorem categoryUpdate_safe : Safe (categoryUpdate (dimension := dimension)) Measure.Set.univ := Safe.of_pure rfl _

/-- **The Dirichlet-categorical family.** Weights drawn from the Dirichlet law at a
concentration, a category scored by its weight, the concentration's share
`αₖ/Σα` as the predictive weight, and the observed concentration raised by one. -/
noncomputable def weightsCell (dimension : Nat) :
    CellFamily (Weights dimension) (Weights dimension) (Category dimension) where
  draw := weightsDraw
  likelihood := categoryLikelihood
  weight := categoryEvidence
  move := categoryUpdate
  drawSafe := weightsDraw_safe
  likelihoodSafe := categoryLikelihood_safe
  weightSafe := categoryEvidence_safe
  moveSafe := categoryUpdate_safe

/-- The positive tensors as a first-order type. -/
abbrev tensors (dimension : Nat) : Syntax.FirstOrder (Weights dimension) :=
  .tensor [dimension + 1] (.real .positive)

/-- The context of the family's likelihood, weight and move. -/
abbrev cellEnvironment (dimension : Nat) :
    Carrier.Space.FirstOrderContext [Weights dimension, Category dimension] :=
  Carrier.Space.FirstOrderContext.cons (tensors dimension)
    (Carrier.Space.FirstOrderContext.cons (context := []) (.index [dimension + 1]) True.intro)

open Probability.Real.Construction.Dedekind in
/-- A positive real widened to a weight is its extended real. -/
theorem ofReal_positive (value : Carrier.Base.base.Refined .positive) :
    Real.ENNReal.ofReal value.val =
      Real.ENNReal.finite (UnaryOp.eval Carrier.Base.base
        (UnaryOp.widen (d := .positive) (e := .nonneg) rfl) value) :=
  congrArg Real.ENNReal.finite
    (Real.NNReal.ext (Real.NNReal.toReal_ofReal (le_of_lt value.property)))

open Ch.Meaning.FirstOrder.Values in
/-- The likelihood of a category at a tensor is the category's lane. -/
theorem likelihood_reads (category : (space (Category dimension)).Carrier)
    (entry : Shape.Index [dimension + 1] → Carrier.Base.base.Refined .positive) :
    (weightsCell dimension).likelihoodAt category
        (Space.Comparison.ofAtomic (tensors dimension) entry) =
      Real.ENNReal.ofReal (Code.lanes entry category.1) := by
  show Real.ENNReal.finite (Safe.Meaning.meaning (categoryLikelihood (dimension := dimension))
    categoryLikelihood_safe (Space.Comparison.ofAtomic (tensors dimension) entry, category, ())) = _
  have evaluated := Safe.FirstOrder.toAtomic_meaning_ofAtomic (cellEnvironment dimension)
    (.real .nonneg) (categoryLikelihood (dimension := dimension)) rfl categoryLikelihood_safe (entry, category, ())
  simp only [categoryLikelihood, phrase_eval, Var.get] at evaluated
  exact (congrArg Real.ENNReal.finite evaluated).trans (ofReal_positive _).symm

open Ch.Meaning.FirstOrder.Values Probability.Real.Construction.Dedekind in
/-- The predictive weight of a category is its concentration over the total. -/
theorem weight_reads (category : (space (Category dimension)).Carrier)
    (statistic : (space (Weights dimension)).Carrier) :
    (weightsCell dimension).weightAt category statistic =
      Real.ENNReal.ofReal
        (div (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic) category.1)
          (additiveLaws.finSum (dimension + 1)
            (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic)))) := by
  show Real.ENNReal.finite (Safe.Meaning.meaning (categoryEvidence (dimension := dimension))
    categoryEvidence_safe (statistic, category, ())) = _
  have evaluated := Safe.FirstOrder.toAtomic_meaning (cellEnvironment dimension)
    (.real .nonneg) (categoryEvidence (dimension := dimension)) categoryEvidence_pure categoryEvidence_safe
    (statistic, category, ())
  have read := Law.total_eval_all
    (draws := (.var .head : Val [Weights dimension, Category dimension] _)) rfl
    (toAtomicEnvironment (cellEnvironment dimension) (statistic, category, ()))
  simp only [categoryEvidence, phrase_eval, Var.get] at evaluated
  refine (congrArg Real.ENNReal.finite evaluated).trans
    ((ofReal_positive _).symm.trans (congrArg Real.ENNReal.ofReal ?_))
  show div _ (Phrase.eval Carrier.Base.base (Code.total (.var .head) dimension (Nat.le_refl dimension)) _ _).val = _
  rw [read]
  simp only [phrase_eval, Var.get]
  rfl

open Ch.Meaning.FirstOrder.Values Probability.Real.Construction.Dedekind in
/-- The moved statistic's lanes are Probability's `increment` of the lanes. -/
theorem move_reads (category : (space (Category dimension)).Carrier)
    (statistic : (space (Weights dimension)).Carrier) :
    Code.lanes (Space.Comparison.toAtomic (tensors dimension)
      ((weightsCell dimension).moveAt category statistic)) =
      Analysis.Dirichlet.increment
        (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic)) category.1 := by
  have evaluated := Safe.FirstOrder.toAtomic_meaning (cellEnvironment dimension)
    (tensors dimension) (categoryUpdate (dimension := dimension)) rfl categoryUpdate_safe
    (statistic, category, ())
  simp only [categoryUpdate, phrase_eval, Var.get] at evaluated
  funext lane
  refine (congrArg Subtype.val (congrFun evaluated (lane, ()))).trans ?_
  unfold Analysis.Dirichlet.increment
  by_cases same : lane = category.1
  · have equal : Shape.indexEqual [dimension + 1] (lane, ())
        (toAtomicEnvironment (cellEnvironment dimension) (statistic, category, ())).2.1 = true :=
      Shape.indexEqual_iff.mpr (Prod.ext same rfl)
    rw [ite_eq_left same]
    simp only [equal]
    exact congrArg (add _) Probability.Real.Construction.Dedekind.ofRat_one
  · have different : Shape.indexEqual [dimension + 1] (lane, ())
        (toAtomicEnvironment (cellEnvironment dimension) (statistic, category, ())).2.1 = false :=
      Bool.eq_false_iff.mpr fun equal => same (congrArg Prod.fst (Shape.indexEqual_iff.mp equal))
    rw [ite_eq_right same]
    simp only [different]
    rfl

open Ch.Meaning.FirstOrder.Values in
/-- The family's draw reads as the Dirichlet law carried to the positive tensors. -/
theorem weightsDraw_reading (statistic : (space (Weights dimension)).Carrier) :
    lawMeasure .sfin (tensors dimension) ((weightsCell dimension).drawLaw statistic) =
      (Analysis.Dirichlet.law
          (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic))).map
        Code.tensorOf Code.tensorOf_measurable := by
  show lawMeasure .sfin (tensors dimension) (Space.Monad.Laws.embed .prob _
    (Safe.Meaning.meaning (Code.code dimension (.var .head)) weightsDraw_safe (statistic, ()))) = _
  rw [lawMeasure_embed]
  exact (congrArg (lawMeasure .prob (tensors dimension)) (Law.dirichlet_law weightsDraw_safe _)).trans
    (Law.value_lawMeasure _)

open Ch.Meaning.FirstOrder.Values Probability.Measure Probability.Measure.Real
  Probability.Real.Construction.Dedekind in
/-- **Dirichlet-categorical conjugacy at the family.** Probability's
`Dirichlet.step`, carried to the positive tensors: the lanes of a tensor read
back from a simplex point are that point almost everywhere. -/
theorem weightsCell_absorbs : (weightsCell dimension).Absorbs :=
  (weightsCell dimension).absorbs_of_reading (tensors dimension) weightsDraw_reading
    fun statistic category => by
      have positive : ∀ lane, lt zero
          (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic) lane) :=
        fun lane => (Space.Comparison.toAtomic (tensors dimension) statistic (lane, ())).property
      have coordinate : ENNRealMeasurable (tensors dimension).space
          (fun entry => Real.ENNReal.ofReal (Code.lanes entry category.1)) :=
        (ofReal_measurable.comp (Space.coordinate_measurable
          (fun _ : Fin (dimension + 1) => borel) category.1)).comp Code.lanes_measurable
      have readBack : (Analysis.Dirichlet.law
            (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic))).AEEq
          (fun point => Real.ENNReal.ofReal (point category.1))
          (fun point => Real.ENNReal.ofReal (Code.lanes (Code.tensorOf point) category.1)) := by
        rw [Analysis.Dirichlet.law_eq_withDensity positive]
        exact ((simplex_ae_positive dimension).withDensity _).mono fun point inside => by
          show _ = Real.ENNReal.ofReal (Code.lanes (Code.tensorOf point) category.1)
          rw [Law.lanes_tensorOf inside]
      refine (congrArg (Measure.withDensity _) (funext (likelihood_reads category))).trans ?_
      refine (Measure.map_withDensity _ _ Code.tensorOf_measurable coordinate).symm.trans ?_
      rw [← Measure.withDensity_congr_ae readBack,
        Analysis.Dirichlet.step positive category.1, Measure.map_smul, weight_reads, move_reads]

/-- **The Dirichlet family read through a categorical draw.** `weightsCell` with
the likelihood a draw through the weights has: a category's weight over the
weights' total, the phrase of the predictive weight read at the weights. A
model reads the weights both ways: a score `w[k]` is `categoryLikelihood` at
every tensor, and a draw `categorical w` has mass `w[k] / Σw` at every tensor.
The two agree only on the simplex, and a cell's likelihood is read at every
latent, so each reading has its family. The draw, the predictive weight and the
move are shared. -/
noncomputable abbrev pickCell (dimension : Nat) :
    CellFamily (Weights dimension) (Weights dimension) (Category dimension) :=
  { weightsCell dimension with
    likelihood := categoryEvidence
    likelihoodSafe := categoryEvidence_safe }

open Ch.Meaning.FirstOrder.Values Probability.Real.Construction.Dedekind in
/-- The likelihood of a category through a draw is its lane over the lanes' total. -/
theorem pick_reads (category : (space (Category dimension)).Carrier)
    (entry : Shape.Index [dimension + 1] → Carrier.Base.base.Refined .positive) :
    (pickCell dimension).likelihoodAt category
        (Space.Comparison.ofAtomic (tensors dimension) entry) =
      Real.ENNReal.ofReal
        (div (Code.lanes entry category.1)
          (additiveLaws.finSum (dimension + 1) (Code.lanes entry))) := by
  refine (weight_reads category (Space.Comparison.ofAtomic (tensors dimension) entry)).trans ?_
  rw [Space.Comparison.toAtomic_ofAtomic]

open Ch.Meaning.FirstOrder.Values Probability.Measure Probability.Measure.Real
  Probability.Real.Construction.Dedekind in
/-- **Conjugacy through a draw.** Almost every point of the Dirichlet law is on
the simplex, where a lane over the total is the lane, so Probability's
`Dirichlet.step` gives the same predictive weight and move as for a score. -/
theorem pickCell_absorbs : (pickCell dimension).Absorbs :=
  (pickCell dimension).absorbs_of_reading (tensors dimension) weightsDraw_reading
    fun statistic category => by
      have positive : ∀ lane, lt zero
          (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic) lane) :=
        fun lane => (Space.Comparison.toAtomic (tensors dimension) statistic (lane, ())).property
      have share : ENNRealMeasurable (tensors dimension).space
          (fun entry => Real.ENNReal.ofReal
            (div (Code.lanes entry category.1)
              (additiveLaws.finSum (dimension + 1) (Code.lanes entry)))) :=
        ofReal_measurable.comp (measurable_div
          (MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Fin (dimension + 1) => borel) category.1)
            Code.lanes_measurable)
          (MeasurableMap.comp (finSum_measurable (dimension + 1)) Code.lanes_measurable))
      have readBack : (Analysis.Dirichlet.law
            (Code.lanes (Space.Comparison.toAtomic (tensors dimension) statistic))).AEEq
          (fun point => Real.ENNReal.ofReal (point category.1))
          (fun point => Real.ENNReal.ofReal
            (div (Code.lanes (Code.tensorOf point) category.1)
              (additiveLaws.finSum (dimension + 1) (Code.lanes (Code.tensorOf point))))) := by
        rw [Analysis.Dirichlet.law_eq_withDensity positive]
        exact (((simplex_ae_positive dimension).and (simplex_ae_total dimension)).withDensity _).mono
          fun point inside => by
            show _ = Real.ENNReal.ofReal
              (div (Code.lanes (Code.tensorOf point) category.1)
                (additiveLaws.finSum (dimension + 1) (Code.lanes (Code.tensorOf point))))
            rw [Law.lanes_tensorOf inside.1, inside.2, div_one]
      refine (congrArg (Measure.withDensity _) (funext (pick_reads category))).trans ?_
      refine (Measure.map_withDensity _ _ Code.tensorOf_measurable share).symm.trans ?_
      rw [← Measure.withDensity_congr_ae readBack,
        Analysis.Dirichlet.step positive category.1, Measure.map_smul]
      show _ = Measure.smul ((weightsCell dimension).weightAt category statistic) _
      rw [weight_reads]
      exact congrArg (fun lanes => Measure.smul _ ((Analysis.Dirichlet.law lanes).map _ _))
        (move_reads category statistic).symm

end RePPL.Inference.Marginal.Distributions.DirichletCategorical
