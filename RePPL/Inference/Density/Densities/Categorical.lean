module
public import RePPL.Ch.Carrier.Stock.Discrete
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.Measurable.WeightQuotient
import RePPL.Inference.Density.Registry
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Ch.Carrier.Lanes
public import RePPL.Distributions.Categorical.Call
public import Probability.Measure.Integral.Density.Atoms
public import Probability.Measure.Additive.Atom
public import Probability.Measure.Additive.Counting
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The density of the categorical draw against counting measure.

`code count weights` draws a lane of `[count]`. Its law is discrete, so
its density is against counting measure on the lanes, `laneCounting`, and the
density at a lane is the mass the draw puts on it, `laneMass`: the lane's
share `w_i / Σ w` at positive total, and `1 / count` at total zero.

* `categorical_isDensity` is the library fact: a categorical law over a list
  has its shares as its density against one unit of mass at each listed
  category.
* `categoricalCertificate` is the density of `code count weights` at every
  encoded point, registered under `@[church]` so `derive` finds it at the draw.
* `atomsCertificate` is the density of any kernel into a countable discrete
  space against a reference that counts: its mass at each point.
  `Categorical.Runtime` registers it at the runtime categorical.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Categorical

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction
open Probability.Analysis Probability.Inference
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Countable Ch.Syntax.Type Ch.Carrier.Uniform Ch.Carrier.Lanes Ch.Carrier.Base Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open RePPL.Distributions.Categorical.Law RePPL.Distributions.Categorical.Code RePPL.Distributions.Categorical.Call

/-- A categorical law has its shares as its density against one unit of mass
at each listed category. -/
@[trust_claim] theorem categorical_isDensity {ι : Type} (categories : List ι)
    (weights : ι → NNReal) :
    Measure.IsDensity (categorical categories weights)
      (Measure.listSum (categories.map (Measure.dirac (Space.discrete ι))))
      (categoricalShare categories weights) := by
  apply Measure.ext
  intro set setMeasurable
  rw [categorical_apply, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable, lintegral_listSum, List.map_map]
  apply congrArg ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro category _
  show _ = lintegral (Measure.dirac _ category) _
  rw [lintegral_dirac _ _
      (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
  by_cases member : set category
  · rw [Measure.dirac_apply_of_mem _ _ setMeasurable member, ENNReal.mul_one,
      ennrealIndicator_of_mem member]
  · rw [Measure.dirac_apply_of_not_mem _ _ setMeasurable member, ENNReal.mul_zero,
      ennrealIndicator_of_not_mem member]

variable (count : Nat) [NeZero count]

/-- Counting measure on the lanes: one unit of mass at each lane. -/
@[trust_claim] noncomputable def laneCounting : Measure (Space.discrete (Shape.Index [count])) :=
  Measure.listSum ((indexLanes count).list.map (Measure.dirac _))

/-- The draw has its lane masses as its density against counting measure. -/
@[trust_claim] theorem laneDraw_isDensity (weights : Shape.Index [count] → NNReal) :
    Measure.IsDensity (laneDraw count weights) (laneCounting count) (laneMass count weights) := by
  rw [laneDraw_categorical]
  exact categorical_isDensity _ _

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The lane masses read at every encoded point are jointly measurable: each
lane's mass is the draw's kernel at one lane, and the lanes are countable. -/
@[trust_claim] theorem laneMass_measurable {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source (Space.discrete (Shape.Index [count])))
      (fun pair => laneMass count (weights.eval base evidence.pure (encode pair.1)) pair.2) := by
  have weightsMeasurable : MeasurableMap source
      (Space.pi fun _ : Shape.Index [count] => nonnegativeBorel)
      (fun input => weights.eval base evidence.pure (encode input)) := by
    intro region regionMeasurable
    apply MeasurableMap.comp evidence.measurable measurable
    change (Space.pi fun _ : Shape.Index [count] => realSpace .nonneg).Measurable region

    exact regionMeasurable
  have sections : ∀ lane,
      ENNRealMeasurable source
        (fun input => laneMass count (weights.eval base evidence.pure (encode input)) lane) := by
    intro lane
    have equal : (fun input =>
          laneMass count (weights.eval base evidence.pure (encode input)) lane) =
        fun input =>
          (laneDraw count).precomp _ weightsMeasurable input (fun other => other = lane) := by
      funext input
      erw [Kernel.precomp_apply]
      exact laneMass_eq count _ lane
    rw [equal]
    exact Kernel.measurable _ (Space.discrete_measurable _)
  have uncurried : MeasurableMap (Space.product (Space.discrete (Shape.Index [count])) source)
      ennrealBorel
      (fun pair => laneMass count (weights.eval base evidence.pure (encode pair.2)) pair.1) :=
    MeasurableMap.uncurry_of_countable_first (source := source) (target := ennrealBorel)
      (indexLanes count).position (indexLanes count).position_injective
      (function := fun lane input =>
        laneMass count (weights.eval base evidence.pure (encode input)) lane)
      fun lane => (sections lane).measurableMap
  exact ENNRealMeasurable.comp
    (map := fun pair : Shape.Index [count] × α =>
      laneMass count (weights.eval base evidence.pure (encode pair.2)) pair.1)
    (before := fun pair : α × Shape.Index [count] => (pair.2, pair.1))
    (ENNRealMeasurable.of_measurableMap uncurried)
    (Space.pair_measurable (Space.second_measurable _ _) (Space.first_measurable _ _))

/-- The lane masses of the draw at every encoded point. -/
@[trust_claim] noncomputable def categoricalDensity {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (encode : α → Env base context) : α → Shape.Index [count] → ENNReal :=
  fun parameter => laneMass count (weights.eval base evidence.pure (encode parameter))

/-- The density of `code count weights` against counting measure on the
lanes, at every encoded point: each lane's share of the weights, and `1 / count`
at total weight zero. -/
@[trust_claim]
noncomputable def categoricalCertificate {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (code count weights))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (laneCounting count)) where
  density := categoricalDensity count evidence encode
  density_measurable := laneMass_measurable count evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter)) (laneCounting count) _
    rw [code_reading evidence.pure interpretation]
    exact laneDraw_isDensity count _

/-- The derived call's density uses its one law and the existing lane masses,
including the uniform fallback at zero total. -/
@[church, trust_claim] noncomputable def categoricalCallCertificate
    {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (code count weights))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (laneCounting count)) where
  density := categoricalDensity count evidence encode
  density_measurable := laneMass_measurable count evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter)) (laneCounting count) _
    rw [code_reading evidence.pure interpretation]
    exact laneDraw_isDensity count _

@[church, trust_claim] theorem categoricalCall_safe {weights : context ⊢ ℝ≥0^[count]}
    (weightsSafe : Meaning.Safe weights Set.univ) : Meaning.Safe (code count weights) Set.univ :=
  code_safe weightsSafe

/-- The stock reference of `Fin [count]`: counting measure by its enumeration. -/
noncomputable abbrev laneStock : Measure (Space.discrete (Shape.Index [count])) :=
  Measure.countingOn (Enumeration.shapeIndex [count]).decode (Enumeration.shapeIndex [count]).encode
    (Enumeration.shapeIndex [count]).decode_encode (Enumeration.shapeIndex [count]).encode_decode

/-- Counting measure on the listed lanes gives each lane one unit of mass. -/
@[trust_claim] theorem laneCounting_singleton (lane : Shape.Index [count]) :
    laneCounting count (Set.singleton lane) = ENNReal.one := by
  have single : (Space.discrete (Shape.Index [count])).Measurable (Set.singleton lane) :=
    Space.discrete_measurable _
  unfold laneCounting
  rw [Measure.listSum_apply _ single, List.map_map]
  refine (ENNReal.additiveLaws.listSum_map_eq_single (indexLanes count).list lane
      (indexLanes count).enumeration.nodup ((indexLanes count).enumeration.complete lane) _
      fun other _ different => ?_).trans
    ?_
  · exact Measure.dirac_apply_of_not_mem _ _ single different
  · exact Measure.dirac_apply_of_mem _ _ single rfl

/-- Counting measure on the listed lanes is the stock reference of `Fin [count]`. -/
@[trust_claim] theorem laneCounting_eq_laneStock : laneCounting count = laneStock count :=
  Measure.ext_of_atoms (Enumeration.shapeIndex [count]).encode
    (fun left right same => (Enumeration.shapeIndex [count]).encode_injective left right same)
    (fun _ => Space.discrete_measurable _) fun lane =>
      (laneCounting_singleton count lane).trans (Measure.countingOn_singleton _ _ _ _ lane).symm

/-- `categoricalCertificate` against the stock reference of `Fin [count]`, the
reference a density request names by default. -/
@[trust_claim]
noncomputable def categoricalStockCertificate {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (code count weights))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (laneStock count)) where
  density := categoricalDensity count evidence encode
  density_measurable := laneMass_measurable count evidence encode measurable
  reconstruct parameter := by
    rw [← laneCounting_eq_laneStock count]
    exact (categoricalCertificate count evidence interpretation encode measurable).reconstruct
      parameter

/-- `categoricalCallCertificate` against the stock reference of `Fin [count]`. -/
@[church, trust_claim] noncomputable def categoricalCallStockCertificate
    {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (code count weights))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (laneStock count)) where
  density := categoricalDensity count evidence encode
  density_measurable := laneMass_measurable count evidence encode measurable
  reconstruct parameter := by
    rw [← laneCounting_eq_laneStock count]
    exact (categoricalCallCertificate count evidence interpretation encode measurable).reconstruct
      parameter

/-! ### Atoms -/

/-- A kernel into a countable discrete space has its masses at each point as
its density against any reference that counts, jointly measurable since the
points are countable. -/
@[trust_claim]
noncomputable def atomsCertificate {β : Type} (code : β → Nat) (injective : Function.Injective code)
    (kernel : Kernel source (Space.discrete β)) {reference : Measure (Space.discrete β)}
    (counts : Measure.Counts reference) :
    Kernel.RadonNikodymDerivative kernel (Kernel.const source reference) where
  density parameter point := kernel parameter (fun value => value = point)
  density_measurable := by
    have uncurried : MeasurableMap (Space.product (Space.discrete β) source) ennrealBorel
        (fun pair => kernel pair.2 (fun value => value = pair.1)) :=
      MeasurableMap.uncurry_of_countable_first (source := source) (target := ennrealBorel)
        code injective
        (function := fun point parameter => kernel parameter (fun value => value = point))
        fun _ => (kernel.measurable (Space.discrete_measurable _)).measurableMap
    exact ENNRealMeasurable.comp
      (map := fun pair : β × α => kernel pair.2 (fun value => value = pair.1))
      (before := fun pair : α × β => (pair.2, pair.1))
      (ENNRealMeasurable.of_measurableMap uncurried)
      (Space.pair_measurable (Space.second_measurable _ _) (Space.first_measurable _ _))
  reconstruct parameter := counts (kernel parameter)

/-- The stock reference of `ℕ` counts. -/
@[trust_claim] theorem natStock_counts :
    Measure.Counts (Carrier.Stock.Discrete.discrete Enumeration.nat).measure :=
  Measure.counts_of_atoms id (fun _ _ same => same) (fun _ => Space.discrete_measurable _)
    (Carrier.Stock.Discrete.discrete_singleton Enumeration.nat)

attribute [church] callInterpretation call_law
attribute [spelling] RePPL.Distributions.Categorical.Code.code

/-! ### Realizer -/

/-- The weights the draw reads, as Church: the weights at positive total, and
one per lane at total zero. -/
@[trust_claim] def laneWeightsValue {context : Ctx} (weights : context ⊢ ℝ≥0^[count]) :
    context ⊢ ℝ≥0^[count] :=
  effective weights

/-- A lane's share of the weights the draw reads, as Church. The lane is the
head of the context. The total classifies as a positive, which divides the
lane's weight. The zero arm is unreachable: the weights the draw reads have
positive total (`laneWeights_total`). -/
@[trust_claim] def laneShareValue {context : Ctx} (weights : context ⊢ ℝ≥0^[count]) :
    (context, Fin [count]) ⊢ ℝ≥0 :=
  let read := (laneWeightsValue count weights).weaken (.index [count])
  ch% lane ⊢ Code.weightQuotient read[lane] Renaming.id (sum read)

/-- The weights the draw reads are measurable in the environment. -/
@[trust_claim] def laneWeightsEvidence {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights) :
    ValueEvidence environment (.tensor [count] (.real .nonneg)) (laneWeightsValue count weights) :=
  ⟨_,
    ValueMeasurable.ite
      (ValueMeasurable.binary (.lt .nonneg) (ValueMeasurable.literal _ (.real .nonneg) ⟨0, rfl⟩)
        (ValueMeasurable.reduce (elementType := .real .nonneg) .sum (.real .nonneg rfl)
          evidence.measurable))
      evidence.measurable
      (ValueMeasurable.tabulate (ValueMeasurable.literal _ (.real .nonneg) ⟨1, rfl⟩))⟩

/-- A lane's share as a delivered Church value over the lane and the
environment. -/
@[trust_claim] def laneShare {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights) :
    Exact.Plan.ChurchValue (FirstOrderContext.cons (.index [count]) environment)
      (.real .nonneg) :=
  let read : ValueEvidence (FirstOrderContext.cons (.index [count]) environment)
      (.tensor [count] (.real .nonneg))
      ((laneWeightsValue count weights).rename (Renaming.weaken (.index [count]))) :=
    ⟨_, ValueMeasurable.rename (laneWeightsEvidence count evidence).measurable
      (FirstOrderContext.cons (.index [count]) environment) (Renaming.weaken (.index [count]))⟩
  ⟨laneShareValue count weights,
    ⟨_, Meaning.Measurable.WeightQuotient.weightQuotient_measurable
      (ValueMeasurable.tensorIndex read.measurable (ValueMeasurable.var _ .head)) Renaming.id
      (ValueMeasurable.reduce (elementType := .real .nonneg) .sum (.real .nonneg rfl)
        read.measurable)⟩⟩

/-- The weights Church reads are the weights the draw reads. -/
@[trust_claim] theorem laneWeightsValue_eval {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (input : Env base context) :
    (laneWeightsValue count weights).eval base (laneWeightsEvidence count evidence).pure input =
      laneWeights count (weights.eval base evidence.pure input) := by
  unfold laneWeights
  by_cases zero : laneTotal count (weights.eval base evidence.pure input) = NNReal.zero
  · erw [ite_eq_left zero]
    simp only [laneWeightsValue, effective, positiveTotal, phrase_eval, BinaryOp.eval, LiteralForm.denote]
    erw [reduce_laneTotal, laneTotal_test_zero count _ zero]
    show (fun _ => NNReal.ofRat 1 rfl) = fun _ => NNReal.one
    exact funext fun _ => NNReal.ofRat_one
  · erw [ite_eq_right zero]
    simp only [laneWeightsValue, effective, positiveTotal, phrase_eval, BinaryOp.eval, LiteralForm.denote]
    erw [reduce_laneTotal, laneTotal_test_positive count _ zero]

/-- A lane's share, as Church reads it, is the draw's mass at the lane. -/
@[trust_claim] theorem laneShare_eval {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (lane : Shape.Index [count]) (input : Env base context) :
    ENNReal.finite ((laneShare count evidence).eval (lane, input)) =
      laneMass count (weights.eval base evidence.pure input) lane := by
  have read : ∀ pure,
      ((laneWeightsValue count weights).rename (Renaming.weaken (.index [count]))).eval base pure
          (lane, input) = laneWeights count (weights.eval base evidence.pure input) := by
    intro pure
    rw [Phrase.eval_rename]
    refine Eq.trans ?_ (laneWeightsValue_eval count evidence input)
    change (laneWeightsValue count weights).eval base (laneWeightsEvidence count evidence).pure
      (Renaming.eval base (Renaming.weaken (.index [count])) (lane, input)) = _
    rw [Renaming.eval_weaken]
  have pureRead : Pure
      ((laneWeightsValue count weights).rename (Renaming.weaken (.index [count]))) :=
    ((laneWeightsValue count weights).admitted_rename _).trans
      (laneWeightsEvidence count evidence).pure
  let lanes := (laneWeightsValue count weights).rename (Renaming.weaken (.index [count]))
  have lanePure : Pure (Phrase.tensorIndex lanes (.var .head)) :=
    Bool.and_eq_true_iff.mpr ⟨pureRead, rfl⟩
  have totalPure : Pure (Phrase.reduce .sum (.real .nonneg rfl) lanes) := pureRead
  change ENNReal.finite ((Code.weightQuotient (.tensorIndex lanes (.var .head)) Renaming.id
    (.reduce .sum (.real .nonneg rfl) lanes)).eval base
      (Code.weightQuotient_pure lanePure totalPure) (lane, input)) = _
  rw [Code.weightQuotient_eval _ _ _ _ lanePure totalPure, Renaming.eval_id]
  unfold lanes
  simp only [phrase_eval, Var.get, read, reduce_laneTotal]
  let lw := laneWeights count (weights.eval base evidence.pure input)
  exact congrArg ENNReal.finite
    (NNReal.ofReal_toReal (NNReal.div (lw lane) (laneTotal count lw)))

/-- The density of the categorical draw as a Church value over the lane: the
lane's share of the weights the draw reads. -/
@[church, macro_inline, trust_claim]
def categoricalValueRealizer {weights : context ⊢ ℝ≥0^[count]}
    {evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights}
    {encode : α → Env base context} :
    Core.Request.Realizer (Exact.Plan.churchDensityFamily environment (.index [count]) encode)
      (categoricalDensity count evidence encode) :=
  ⟨laneShare count evidence,
    fun parameter lane => laneShare_eval count evidence lane (encode parameter)⟩

/-- The density of the categorical draw as Church code returning that value. -/
@[church, macro_inline, trust_claim]
def categoricalRealizer {weights : context ⊢ ℝ≥0^[count]}
    {evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights}
    {encode : α → Env base context} :
    Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment (.index [count]) encode)
      (categoricalDensity count evidence encode) :=
  Exact.Deterministic.densityValueRealizer (categoricalValueRealizer count)

end RePPL.Inference.Density.Densities.Categorical

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
