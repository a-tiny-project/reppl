module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Rules
public import RePPL.Ch.Syntax.Type.Fold
public import RePPL.Inference.ADEV.Reverse.Euclidean
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.Kernel.Sum
public import Probability.Measure.Space.SumProduct
public import Probability.Real.Grind.Basic
meta import Trust.Claim

@[expose] public section

/-! The staging certificate.

The reverse pass transposes a residual. So every draw it crosses needs one law
that no direction touches, and a tangent linear in the direction. A `Staging`
of a generated program supplies both. At each primal environment it gives a
latent law, a primal readout that never sees the direction, and a tangent
linear in it. Its one equation says that the generated program's law at the
zipped environment, the primal environment with a tangent beside each real
leaf, is the latent law pushed through the reconstruction. So one law serves
every direction, and in each direction the joint law of the delivered readouts
is its pushforward (`Staging.readout`).

`ValueStaging` is the same certificate for a pure value, and `JetStaging` for a
jet on the dual context, as normalize's mass is. Unzip concludes a `Staging`
for every program it splits. The draw sites' certificates sit beside their
summaries.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Staging

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Analysis.Real
open RePPL.Inference.ADEV.Reverse.Interface

/-! ### Environments as values -/

/-- A context as one product type, so a whole environment has one fiber. -/
@[reducible] def ctxTy : Ctx → Ty
  | [] => .unit
  | ty :: context => .product ty (ctxTy context)

/-- An environment as one value of its context's product type. -/
def Env.toTy : {context : Ctx} → Env base context → (ctxTy context).denote base
  | [], _ => ()
  | _ :: _, environment => (environment.1, Env.toTy environment.2)

/-- The directions at an environment: one fiber per binder. -/
abbrev EnvFiber (context : Ctx) (environment : Env base context) : Type :=
  Fiber (ctxTy context) (Env.toTy environment)

/-! ### Zipping a value with a tangent -/

/-- The types whose dual pairs each real leaf with a tangent and keeps every
other leaf as it is, so a value and a fiber at it determine the dual. An arrow,
a list or a tree carries tangents its fiber does not, and a thunk has no
value. -/
@[reducible] def Tracked : Ty → Prop
  | .product left right => Tracked left ∧ Tracked right
  | .sum left right => Tracked left ∧ Tracked right
  | .tensor _ element => Tracked element
  | .arrow _ _ | .thunk _ _ | .data _ _ _ => False
  | .unit | .bool | .atom | .nat | .real _ | .index _ => True

/-- Every binder of the context is tracked. -/
@[reducible] def TrackedCtx : Ctx → Prop
  | [] => True
  | ty :: context => Tracked ty ∧ TrackedCtx context

/-- A result beside its real weight is tracked when the result is. -/
theorem Tracked.weighted {ty : Ty} (tracked : Tracked ty) : Tracked (.product ty (.real .all)) :=
  ⟨tracked, trivial⟩

/-- A Euclidean type is tracked. -/
theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.tracked :
    {ty : Ty} → ADEV.Requests.Directional.Euclidean ty → Tracked ty
  | _, .real => trivial
  | _, .product left right => ⟨left.tracked, right.tracked⟩
  | _, .tensor _ element => element.tracked

/-- The context of one Euclidean parameter is tracked. -/
theorem _root_.RePPL.Inference.ADEV.Requests.Directional.Euclidean.trackedCtx {ty : Ty}
    (euclidean : ADEV.Requests.Directional.Euclidean ty) : TrackedCtx [ty] :=
  ⟨euclidean.tracked, trivial⟩

/-- A real leaf and its lane as one dual value: the leaf, read in the primal
domain `Domain.dualPrimal` names, beside its tangent when the leaf moves, and
the leaf as it is when it does not. -/
@[trust_claim] def zipLane {domain : Domain} :
    {lane : Option Domain} →
      (∀ primal, lane = some primal → domain ≤ primal) →
      (Ty.real domain).denote base →
      Lane lane →
      (Dual.Core.dualReal domain lane).denote base
  | some primal, widens, value, tangent =>
      (⟨value.val, base.mono (widens primal rfl) value.property⟩, tangent)
  | none, _, value, _ => value

noncomputable def zipAlgebra :
    TyFold.Lazy.Algebra
      (fun ty =>
        Tracked ty → (value : ty.denote base) → Fiber ty value → (Dual.Core.dualTy ty).denote base)
      (fun _ => Unit) (fun _ => Unit) where
  unit _ value _ := value
  bool _ value _ := value
  atom _ value _ := value
  nat _ value _ := value
  real _ _ value tangent := zipLane (fun _ primal => Domain.dualPrimal_le primal) value tangent
  index _ _ value _ := value
  product _ _ left right tracked value tangent :=
    (left () tracked.1 value.1 tangent.1, right () tracked.2 value.2 tangent.2)
  sum _ _ left right tracked value tangent :=
    match value with
    | .inl value => .inl (left () tracked.1 value tangent)
    | .inr value => .inr (right () tracked.2 value tangent)
  tensor _ _ element tracked value tangent := fun index =>
    element () tracked (value index) (tangent index)
  arrow _ _ _ _ tracked _ _ := False.elim tracked
  thunk _ _ _ tracked _ _ := False.elim tracked
  data _ _ _ _ tracked _ _ := False.elim tracked
  fieldsNil := ()
  fieldsCons _ _ _ _ := ()
  listNil := ()
  listCons _ _ _ _ := ()

/-- A value and a fiber at it as one dual value: a real leaf beside its tangent
in the domain `Domain.dualPrimal` reads it in, a leaf that does not move as it
is, and every other leaf as it is. -/
@[trust_claim] noncomputable def zip {ty : Ty} (tracked : Tracked ty) (value : ty.denote base)
    (tangent : Fiber ty value) : (Dual.Core.dualTy ty).denote base :=
  TyFold.Lazy.walk zipAlgebra ty tracked value tangent

/-- An environment and a fiber at it as one dual environment. -/
@[trust_claim] noncomputable def zipEnv :
    {context : Ctx} →
      TrackedCtx context →
      (environment : Env base context) →
      EnvFiber context environment →
      Env base (Dual.Core.dualCtx context)
  | [], _, _, _ => ()
  | _ :: _, tracked, environment, direction =>
      (zip tracked.1 environment.1 direction.1, zipEnv tracked.2 environment.2 direction.2)

/-- A parameter's line jet is the parameter zipped with the direction read as
a fiber. -/
@[trust_claim] theorem zip_toFiber :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point direction : ty.denote base) →
      zip euclidean.tracked point (euclidean.toFiber point direction) =
        Dual.lineJet euclidean point direction
  | _, .real, _, _ => rfl
  | _, .product left right, point, direction => by
      show (zip left.tracked point.1 (left.toFiber point.1 direction.1),
          zip right.tracked point.2 (right.toFiber point.2 direction.2)) =
        (Dual.lineJet left point.1 direction.1, Dual.lineJet right point.2 direction.2)
      rw [zip_toFiber left, zip_toFiber right]
  | _, .tensor _ element, point, direction =>
      funext fun index => zip_toFiber element (point index) (direction index)

/-- A direction at a parameter, as a fiber of the parameter's one-binder
environment. -/
noncomputable def lineDirection {ty : Ty} (euclidean : ADEV.Requests.Directional.Euclidean ty)
    (point direction : ty.denote base) : EnvFiber [ty] (point, ()) :=
  (euclidean.toFiber point direction, ())

/-- The dual environment of a line through a parameter is the parameter's
environment zipped with the direction. -/
@[trust_claim] theorem zipEnv_line {ty : Ty}
    (euclidean : ADEV.Requests.Directional.Euclidean ty) (point direction : ty.denote base) :
    zipEnv euclidean.trackedCtx (point, ()) (lineDirection euclidean point direction) =
      (Dual.lineJet euclidean point direction, ()) := by
  show (zip euclidean.tracked point (euclidean.toFiber point direction), ()) = _
  rw [zip_toFiber]

/-! ### Linearity -/

/-- Additive and homogeneous in the fiber: the linearity `Lin.denote_linear`
proves of every linear program. -/
def IsLinear {source target : Ty} {sourcePoint : source.denote base}
    {targetPoint : target.denote base} (map : Fiber source sourcePoint → Fiber target targetPoint) :
    Prop :=
  (∀ left right, map (Fiber.add left right) = Fiber.add (map left) (map right)) ∧
    (∀ factor input, map (Fiber.scale factor input) = Fiber.scale factor (map input))

/-- Linear maps compose. -/
theorem IsLinear.comp {source middle target : Ty} {sourcePoint : source.denote base}
    {middlePoint : middle.denote base} {targetPoint : target.denote base}
    {outer : Fiber middle middlePoint → Fiber target targetPoint}
    {inner : Fiber source sourcePoint → Fiber middle middlePoint} (outerLinear : IsLinear outer)
    (innerLinear : IsLinear inner) : IsLinear fun input => outer (inner input) :=
  ⟨fun left right => (congrArg outer (innerLinear.1 left right)).trans (outerLinear.1 _ _),
    fun factor input => (congrArg outer (innerLinear.2 factor input)).trans (outerLinear.2 _ _)⟩

/-! ### Values and jets -/

/-- A staging certificate for a pure value: a tangent linear in the
environment's tangent, whose zip with the value is the value's dual at every
zipped environment. -/
structure ValueStaging {context : Ctx} {ty : Ty} (tracked : TrackedCtx context)
    (resultTracked : Tracked ty) (value : context ⊢ ty) (pure : Pure value)
    (dualPure : Pure (Dual.Core.dualValue value)) where
  tangent : (environment : Env base context) → EnvFiber context environment →
    Fiber ty (value.eval base pure environment)
  linear : ∀ environment, IsLinear (tangent environment)
  dual : ∀ environment direction,
    (Dual.Core.dualValue value).eval base dualPure (zipEnv tracked environment direction) =
      zip resultTracked (value.eval base pure environment) (tangent environment direction)

/-- A pure value stages when it has a staging certificate. -/
def StagedValue {context : Ctx} {ty : Ty} (tracked : TrackedCtx context)
    (resultTracked : Tracked ty) (value : context ⊢ ty) (pure : Pure value)
    (dualPure : Pure (Dual.Core.dualValue value)) : Prop :=
  Nonempty (ValueStaging tracked resultTracked value pure dualPure)

/-- A staging certificate for a jet on the dual context: a primal that reads
only the environment and a tangent linear in its tangent. -/
structure JetStaging {context : Ctx} (tracked : TrackedCtx context) (jet : Dual.Core.dualCtx context ⊢ Dual.Core.Jet)
    (pure : Pure jet) where
  value : Env base context → (Ty.real .all).denote base
  tangent : (environment : Env base context) → EnvFiber context environment →
    Fiber (.real .all) (value environment)
  linear : ∀ environment, IsLinear (tangent environment)
  eval : ∀ environment direction,
    jet.eval base pure (zipEnv tracked environment direction) =
      (value environment, tangent environment direction)

/-- The dual of a staged real value is a staged jet. -/
@[trust_claim] noncomputable def ValueStaging.jet {context : Ctx} {tracked : TrackedCtx context}
    {value : context ⊢ ℝ} {pure : Pure value} {dualPure : Pure (Dual.Core.dualValue value)}
    (staging : ValueStaging tracked trivial value pure dualPure) :
    JetStaging tracked (Dual.Core.dualValue value) dualPure where
  value := value.eval base pure
  tangent := staging.tangent
  linear := staging.linear
  eval := staging.dual

/-! ### Measurability -/

/-- A map is measurable when a map equal to it at every point is. -/
theorem measurable_congr {α β : Type} {source : Space α} {target : Space β} {first second : α → β}
    (measurable : MeasurableMap source target first) (equal : ∀ input, first input = second input) :
    MeasurableMap source target second :=
  funext equal ▸ measurable

/-! ### Programs -/

/-- A staging certificate for a generated program. At each primal environment
it gives one latent law, a primal readout of the result and its weight that
never sees the direction, and a tangent linear in the direction. The generated
law at the zipped environment is the latent law pushed through the
reconstruction. Nothing restricts the environment: every certificate holds at
every point, and domains enter only through the root's soundness. -/
structure _root_.RePPL.Inference.ADEV.Reverse.Staging {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (tracked : TrackedCtx context) (resultTracked : Tracked ty)
    (generated : Code.Generated environment result) where
  latent : Ty
  latentType : FirstOrder latent
  law : Kernel environment.space latentType.space
  primal : Env base context → latent.denote base → (Ty.product ty (.real .all)).denote base
  tangent : (point : Env base context) → (sample : latent.denote base) →
    EnvFiber context point → Fiber (.product ty (.real .all)) (primal point sample)
  linear : ∀ point sample, IsLinear (tangent point sample)
  measurable : ∀ point direction, MeasurableMap latentType.space (Code.entry_firstOrder result).space
    fun sample => zip resultTracked.weighted (primal point sample) (tangent point sample direction)
  reconstructs : ∀ point direction,
    generated.interpretation.kernel (zipEnv tracked point direction) =
      (law point).map
        (fun sample => zip resultTracked.weighted (primal point sample) (tangent point sample direction))
        (measurable point direction)

/-- The weighted readouts of a real result's jet and its weight's jet: the
primal `x · b`, and the product rule `dx · b + x · db`. -/
noncomputable def stagedReadout (value : (Ty.product (.real .all) (.real .all)).denote base)
    (tangent : Fiber (.product (.real .all) (.real .all)) value) : base.real × base.real :=
  (mul value.1.val value.2.val, add (mul tangent.1.val value.2.val) (mul value.1.val tangent.2.val))

namespace Staging

/-- The latent law is a probability law: the generated program draws at every
zipped environment, and the reconstruction keeps total mass. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Staging.probability {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {generated : Code.Generated environment result}
    (staging : Staging tracked resultTracked generated) (point : Env base context) :
    (staging.law point).IsProbability := by
  have total := generated.interpretation.kernel_isProbability
    (zipEnv tracked point (Fiber.zero (ctxTy context) (Env.toTy point)))
  rw [staging.reconstructs] at total
  have mass := total.univ_eq_one
  rw [Measure.map_apply _ _ _ (Code.entry_firstOrder result).space.univ] at mass
  exact ⟨mass⟩

/-- Along a line, the generated law read by any measurable readout is the
latent law at the line's point read through the reconstruction in the line's
direction. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Staging.map_line {parameter ty : Ty}
    {environment : FirstOrderContext [parameter]} {result : FirstOrder ty}
    {resultTracked : Tracked ty} {generated : Code.Generated environment result}
    (euclidean : ADEV.Requests.Directional.Euclidean parameter)
    (staging : Staging euclidean.trackedCtx resultTracked generated)
    (point direction : parameter.denote base) {Target : Type} {target : Space Target}
    (readout : (Code.entryTy ty).denote base → Target)
    (measurable : MeasurableMap (Code.entry_firstOrder result).space target readout) :
    (generated.interpretation.kernel (Dual.lineJet euclidean point direction, ())).map readout
        measurable =
      (staging.law (point, ())).map
        (fun sample =>
          readout (zip resultTracked.weighted (staging.primal (point, ()) sample)
            (staging.tangent (point, ()) sample (lineDirection euclidean point direction))))
        (MeasurableMap.comp measurable
          (staging.measurable (point, ()) (lineDirection euclidean point direction))) := by
  rw [← zipEnv_line euclidean point direction,
    staging.reconstructs (point, ()) (lineDirection euclidean point direction), Measure.map_comp]

/-- The joint law of the delivered readouts along a line. For a real result
under the identity loss, in every direction, the generated law read by the
primal and tangent readouts is the latent law at the line's point read by
`stagedReadout` in that direction. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Staging.readout {parameter : Ty}
    {environment : FirstOrderContext [parameter]}
    {generated : Code.Generated environment (FirstOrder.real .all)}
    (euclidean : ADEV.Requests.Directional.Euclidean parameter)
    (staging : Staging euclidean.trackedCtx (trivial : Tracked (.real .all)) generated)
    (domain : Env base [parameter] → Prop) (side : Side) (point direction : parameter.denote base) :
    (generated.interpretation.kernel (Dual.lineJet euclidean point direction, ())).map
        (fun outcome =>
          ((Rules.Loss.identity [parameter] domain side).primalReadout
              (Dual.lineJet euclidean point direction, ()) outcome,
            (Rules.Loss.identity [parameter] domain side).tangentReadout
              (Dual.lineJet euclidean point direction, ()) outcome))
        (Space.pair_measurable
          ((Rules.Loss.identity [parameter] domain side).primalReadout_measurable
            (Dual.lineJet euclidean point direction, ()))
          ((Rules.Loss.identity [parameter] domain side).tangentReadout_measurable
            (Dual.lineJet euclidean point direction, ()))) =
      (staging.law (point, ())).map
        (fun sample =>
          stagedReadout (staging.primal (point, ()) sample)
            (staging.tangent (point, ()) sample (lineDirection euclidean point direction)))
        (MeasurableMap.comp
          (Space.pair_measurable
            ((Rules.Loss.identity [parameter] domain side).primalReadout_measurable
              (Dual.lineJet euclidean point direction, ()))
            ((Rules.Loss.identity [parameter] domain side).tangentReadout_measurable
              (Dual.lineJet euclidean point direction, ())))
          (staging.measurable (point, ()) (lineDirection euclidean point direction))) :=
  staging.map_line euclidean point direction _ _

/-- A draw that reads only its argument's primal value stages, when its return
zips a primal readout of the draw with a tangent linear in the argument's
tangent. The latent is the draw, and its law is the sampler's at the primal
argument. Each sampler proves `factors` from its generated program. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.reparameterized
    {context : Ctx} {parameter sample ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {tracked : TrackedCtx context} {parameterTracked : Tracked parameter}
    {resultTracked : Tracked ty} {argument : context ⊢ parameter} {pure : Pure argument}
    {dualPure : Pure (Dual.Core.dualValue argument)}
    (argumentStaging : ValueStaging tracked parameterTracked argument pure dualPure)
    (parameterType : FirstOrder parameter) (sampleType : FirstOrder sample)
    (law : Kernel parameterType.space sampleType.space)
    (value : sample.denote base → parameter.denote base → (Ty.product ty (.real .all)).denote base)
    (slope : (draw : sample.denote base) →
      (primal : parameter.denote base) →
      Fiber parameter primal →
      Fiber (.product ty (.real .all)) (value draw primal))
    (linear : ∀ draw primal, IsLinear (slope draw primal))
    (measurable : ∀ point direction,
      MeasurableMap sampleType.space (Code.entry_firstOrder result).space fun draw =>
        zip resultTracked.weighted (value draw (argument.eval base pure point))
          (slope draw _ (argumentStaging.tangent point direction)))
    {generated : Code.Generated environment result}
    (factors : ∀ point direction,
      generated.interpretation.kernel (zipEnv tracked point direction) =
        (law (argument.eval base pure point)).map
          (fun draw =>
            zip resultTracked.weighted (value draw (argument.eval base pure point))
              (slope draw _ (argumentStaging.tangent point direction)))
          (measurable point direction)) : Staging tracked resultTracked generated where
  latent := sample
  latentType := sampleType
  law := law.precomp (argument.eval base pure)
    (Evidence.valueMeasurable environment parameterType argument pure)
  primal point draw := value draw (argument.eval base pure point)
  tangent point draw direction := slope draw _ (argumentStaging.tangent point direction)
  linear point draw := IsLinear.comp (linear draw _) (argumentStaging.linear point)
  measurable := measurable
  reconstructs := factors

end Staging

/-! ### Normalization -/

/-- The quotient rule's tangent for a weight `b` with tangent `db` over a mass
`M` with tangent `dM`, as `Body.divClassified` computes it. -/
noncomputable def quotientTangent (weight weightTangent mass massTangent : selection.Carrier) :
    selection.Carrier :=
  div (sub (mul weightTangent mass) (mul weight massTangent)) (mul mass mass)

theorem quotientTangent_add (weight mass first second firstMass secondMass : selection.Carrier) :
    quotientTangent weight (add first second) mass (add firstMass secondMass) =
      add (quotientTangent weight first mass firstMass)
        (quotientTangent weight second mass secondMass) := by
  unfold quotientTangent
  real_grind

theorem quotientTangent_scale (weight mass factor tangent massTangent : selection.Carrier) :
    quotientTangent weight (mul factor tangent) mass (mul factor massTangent) =
      mul factor (quotientTangent weight tangent mass massTangent) := by
  unfold quotientTangent
  real_grind

/-- The output of normalization, at a draw beside the dual environment: the
result's dual, and the weight's jet over the mass's jet by the quotient rule. -/
theorem normalizeOutput_eval {context : Ctx} {ty : Ty} {result : FirstOrder ty} {mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet}
    (massPure : Pure mass)
    (output : (Code.entryTy ty).denote base) (input : Env base (Dual.Core.dualCtx context)) :
    (Phrase.pair (.projectFirst (.var .head))
          (Dual.Core.binary Dual.Core.Body.divClassified (.projectSecond (.var .head))
            (mass.weaken (Code.entryTy ty)))).eval
        base (Code.Generated.normalizeOutput_pure (Dual.Core.dual_firstOrder result).total massPure)
        (output, input) =
      (output.1,
        Dual.embedJet (div output.2.1.val (mass.eval base massPure input).1.val,
          quotientTangent output.2.1.val output.2.2.val
            (mass.eval base massPure input).1.val
            (mass.eval base massPure input).2.val)) :=
  Rules.normalizeOutput_apply (result := result) massPure output
    input

namespace Staging

/-- A staging survives normalization by a staged mass jet. The latent law and
the result stay. The weight becomes its quotient by the mass, with the quotient
rule's tangent, which is linear in the weight's and the mass's tangents. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.normalize {context : Ctx}
    {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {generated : Code.Generated environment result}
    (staging : Staging tracked resultTracked generated)
    {mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet}
    (massPure : Pure mass)
    (massStaging : JetStaging tracked mass massPure) :
    Staging tracked resultTracked (generated.normalize mass massPure) where
  latent := staging.latent
  latentType := staging.latentType
  law := staging.law
  primal point sample :=
    ((staging.primal point sample).1,
      Carrier.Stock.Real.realLift
        (div (staging.primal point sample).2.val (massStaging.value point).val))
  tangent point sample direction :=
    ((staging.tangent point sample direction).1,
      Carrier.Stock.Real.realLift (quotientTangent (staging.primal point sample).2.val
        (staging.tangent point sample direction).2.val (massStaging.value point).val
        (massStaging.tangent point direction).val))
  linear point sample := by
    refine ⟨fun left right => Prod.ext ?_ ?_, fun factor input => Prod.ext ?_ ?_⟩
    · have first := congrArg Prod.fst ((staging.linear point sample).1 left right)
      exact first
    · show Carrier.Stock.Real.realLift (quotientTangent _
          (staging.tangent point sample (Fiber.add left right)).2.val _
          (massStaging.tangent point (Fiber.add left right)).val) = _
      rw [congrArg Prod.snd ((staging.linear point sample).1 left right),
        (massStaging.linear point).1 left right]
      exact congrArg Carrier.Stock.Real.realLift (quotientTangent_add _ _ _ _ _ _)
    · have first := congrArg Prod.fst ((staging.linear point sample).2 factor input)
      exact first
    · show Carrier.Stock.Real.realLift (quotientTangent _
          (staging.tangent point sample (Fiber.scale factor input)).2.val _
          (massStaging.tangent point (Fiber.scale factor input)).val) = _
      rw [congrArg Prod.snd ((staging.linear point sample).2 factor input),
        (massStaging.linear point).2 factor input]
      exact congrArg Carrier.Stock.Real.realLift (quotientTangent_scale _ _ _ _ _)
  measurable point direction :=
    measurable_congr
      (MeasurableMap.comp
        (MeasurableMap.comp
          (Evidence.valueMeasurable
            (FirstOrderContext.cons (Code.entry_firstOrder result)
              (Dual.Core.dual_firstOrderContext environment))
            (Code.entry_firstOrder result) _
            (Code.Generated.normalizeOutput_pure (Dual.Core.dual_firstOrder result).total massPure))
          (Space.pair_measurable (MeasurableMap.identity (Code.entry_firstOrder result).space)
            (MeasurableMap.constant (Code.entry_firstOrder result).space
              (Dual.Core.dual_firstOrderContext environment).space
              (zipEnv tracked point direction))))
        (staging.measurable point direction))
      fun sample => by
        rw [normalizeOutput_eval (result := result) massPure,
          massStaging.eval]
        rfl
  reconstructs point direction := by
    dsimp only [Code.Generated.normalize]
    erw [Rules.bind_return_apply (Code.entry_firstOrder result) _
      (Code.Generated.normalizeOutput_pure (Dual.Core.dual_firstOrder result).total massPure),
      staging.reconstructs, Measure.map_comp]
    refine Measure.map_congr_function _ _ _ (funext fun sample => ?_)
    rw [normalizeOutput_eval (result := result) massPure,
      massStaging.eval]
    rfl

/-! ### Compositional staging combinators -/

/-- The product rule's tangent for two weight jets `(w1, dw1)` and `(w2, dw2)`. -/
noncomputable def productTangent (w1 dw1 w2 dw2 : selection.Carrier) : selection.Carrier :=
  add (mul dw1 w2) (mul w1 dw2)

theorem productTangent_add (w1 w2 dw1a dw1b dw2a dw2b : selection.Carrier) :
    productTangent w1 (add dw1a dw1b) w2 (add dw2a dw2b) =
      add (productTangent w1 dw1a w2 dw2a) (productTangent w1 dw1b w2 dw2b) := by
  unfold productTangent
  real_grind

theorem productTangent_scale (w1 w2 factor dw1 dw2 : selection.Carrier) :
    productTangent w1 (mul factor dw1) w2 (mul factor dw2) =
      mul factor (productTangent w1 dw1 w2 dw2) := by
  unfold productTangent
  real_grind

/-- A probability measure lives on a nonempty carrier. -/
theorem nonempty_of_probability {α : Type} {space : Space α} {measure : Measure space}
    (prob : measure.IsProbability) : Nonempty α := by
  apply Classical.byContradiction
  intro hEmpty
  have hUniv : (Set.univ : Set α) = Set.empty := by
    apply Set.ext
    intro x
    exact ⟨fun _ => False.elim (hEmpty ⟨x⟩), fun h => False.elim h⟩
  have hMass := prob.univ_eq_one
  rw [hUniv, measure.toOuterMeasure.empty] at hMass
  exact ENNReal.one_ne_zero hMass.symm

/-- Cast a fiber along a point equality. -/
def castFiber {ty : Ty} {x y : ty.denote base} (h : x = y) (f : Fiber ty x) : Fiber ty y :=
  h ▸ f

theorem castFiber_add {ty : Ty} {x y : ty.denote base} (h : x = y) (f g : Fiber ty x) :
    castFiber h (Fiber.add f g) = Fiber.add (castFiber h f) (castFiber h g) := by
  cases h; rfl

theorem castFiber_scale {ty : Ty} {x y : ty.denote base} (h : x = y)
    (c : selection.Carrier) (f : Fiber ty x) :
    castFiber h (Fiber.scale c f) = Fiber.scale c (castFiber h f) := by
  cases h; rfl

theorem zip_castFiber {ty : Ty} (tr : Tracked ty) {x y : ty.denote base} (h : x = y)
    (f : Fiber ty x) :
    zip tr y (castFiber h f) = zip tr x f := by
  cases h; rfl

private theorem measure_map_trans_map {α β γ : Type} {s : Space α} {t : Space β} {u : Space γ}
    {m : Measure t} {n : Measure s} {g : α → β} {hg : MeasurableMap s t g}
    {f : β → γ} {hf : MeasurableMap t u f}
    {k : α → γ} {hk : MeasurableMap s u k}
    (hm : m = n.map g hg) (hfg : (fun x => f (g x)) = k) :
    m.map f hf = n.map k hk := by
  subst hm
  exact (Measure.map_comp n g f hg hf).trans (Measure.map_congr_function n _ _ hfg)

/-- Dependent sum eliminator exposing the branch equality. -/
def sumDMatch {α β γ : Type} (x : α ⊕ β)
    (f : (a : α) → x = .inl a → γ) (g : (b : β) → x = .inr b → γ) : γ :=
  Sum.casesOn (motive := fun y => x = y → γ) x (fun a h => f a h) (fun b h => g b h) rfl

theorem sumDMatch_inl {α β γ : Type} {x : α ⊕ β} {a : α} (hx : x = .inl a)
    (f : (a : α) → x = .inl a → γ) (g : (b : β) → x = .inr b → γ) :
    sumDMatch x f g = f a hx := by
  subst hx; rfl

theorem sumDMatch_inr {α β γ : Type} {x : α ⊕ β} {b : β} (hx : x = .inr b)
    (f : (a : α) → x = .inl a → γ) (g : (b : β) → x = .inr b → γ) :
    sumDMatch x f g = g b hx := by
  subst hx; rfl

/-- Cast a sum fiber along an equality with `Sum.inl a`. -/
def castSumFiberLeft {left right : Ty} {tag : (Ty.sum left right).denote base} {a : left.denote base}
    (h : tag = .inl a) (f : Fiber (.sum left right) tag) : Fiber left a := by
  cases h; exact f

/-- Cast a sum fiber along an equality with `Sum.inr b`. -/
def castSumFiberRight {left right : Ty} {tag : (Ty.sum left right).denote base} {b : right.denote base}
    (h : tag = .inr b) (f : Fiber (.sum left right) tag) : Fiber right b := by
  cases h; exact f

theorem castSumFiberLeft_add {left right : Ty} {tag : (Ty.sum left right).denote base}
    {a : left.denote base} (h : tag = .inl a) (f g : Fiber (.sum left right) tag) :
    castSumFiberLeft h (Fiber.add f g) = Fiber.add (castSumFiberLeft h f) (castSumFiberLeft h g) := by
  cases h; rfl

theorem castSumFiberLeft_scale {left right : Ty} {tag : (Ty.sum left right).denote base}
    {a : left.denote base} (h : tag = .inl a) (c : selection.Carrier) (f : Fiber (.sum left right) tag) :
    castSumFiberLeft h (Fiber.scale c f) = Fiber.scale c (castSumFiberLeft h f) := by
  cases h; rfl

theorem castSumFiberRight_add {left right : Ty} {tag : (Ty.sum left right).denote base}
    {b : right.denote base} (h : tag = .inr b) (f g : Fiber (.sum left right) tag) :
    castSumFiberRight h (Fiber.add f g) = Fiber.add (castSumFiberRight h f) (castSumFiberRight h g) := by
  cases h; rfl

theorem castSumFiberRight_scale {left right : Ty} {tag : (Ty.sum left right).denote base}
    {b : right.denote base} (h : tag = .inr b) (c : selection.Carrier) (f : Fiber (.sum left right) tag) :
    castSumFiberRight h (Fiber.scale c f) = Fiber.scale c (castSumFiberRight h f) := by
  cases h; rfl

private theorem zip_sum_inl {left right : Ty} {lT : Tracked left} {rT : Tracked right}
    {tag : (Ty.sum left right).denote base} {a : left.denote base} (h : tag = .inl a)
    (f : Fiber (.sum left right) tag) :
    zip (⟨lT, rT⟩ : Tracked (.sum left right)) tag f =
      .inl (zip lT a (castSumFiberLeft h f)) := by
  subst h; rfl

private theorem zip_sum_inr {left right : Ty} {lT : Tracked left} {rT : Tracked right}
    {tag : (Ty.sum left right).denote base} {b : right.denote base} (h : tag = .inr b)
    (f : Fiber (.sum left right) tag) :
    zip (⟨lT, rT⟩ : Tracked (.sum left right)) tag f =
      .inr (zip rT b (castSumFiberRight h f)) := by
  subst h; rfl

/-- A pure return stages wherever its value does: its latent is `Unit` with a
point-mass law and the unit weight. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.ret
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    (value : context ⊢ ty) (pure : Pure value)
    (valueStaging : ValueStaging tracked resultTracked value pure (Dual.Core.dualValue_pure pure)) :
    Staging tracked resultTracked
      (Code.Generated.ret (environment := environment) (result := result) value pure) where
  latent := .unit
  latentType := .unit
  law := Kernel.deterministic (fun _ => ())
    (MeasurableMap.constant environment.space FirstOrder.unit.space ())
  primal point _ := (value.eval base pure point, ⟨base.rat 1, base.in_all _⟩)
  tangent point _ direction :=
    (valueStaging.tangent point direction, ⟨base.rat 0, base.in_all _⟩)
  linear point _ := by
    have hZero : base.rat 0 = zero := ofRat_zero
    refine ⟨fun left right => Prod.ext ((valueStaging.linear point).1 left right) (Subtype.ext ?_),
      fun factor input => Prod.ext ((valueStaging.linear point).2 factor input) (Subtype.ext ?_)⟩
    · show base.rat 0 = add (base.rat 0) (base.rat 0)
      rw [hZero, add_zero]
    · show base.rat 0 = mul factor (base.rat 0)
      rw [hZero, mul_zero]
  measurable point direction :=
    MeasurableMap.constant FirstOrder.unit.space (Code.entry_firstOrder result).space _
  reconstructs point direction := by
    rw [Code.Generated.ret_kernel, Kernel.deterministic_apply, Measure.map_dirac]
    refine congrArg (Measure.dirac _) ?_
    exact Prod.ext (valueStaging.dual point direction) rfl

/-- Lifting a probability program to `sfin` leaves its generated program and
staging certificate unchanged. -/
abbrev _root_.RePPL.Inference.ADEV.Reverse.Staging.lift
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {generated : Code.Generated environment result}
    (staging : Staging tracked resultTracked generated) :
    Staging tracked resultTracked generated :=
  staging

/-- A `score` stages wherever its nonnegative weight does: its latent is `Unit`
with a point-mass law carrying the weight jet. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.score
    {context : Ctx} {environment : FirstOrderContext context}
    {tracked : TrackedCtx context}
    (weight : context ⊢ ℝ≥0) (pure : Pure weight)
    (weightStaging : ValueStaging tracked (trivial : Tracked (.real .nonneg)) weight pure
      (Dual.Core.dualValue_pure pure)) :
    Staging tracked (trivial : Tracked .unit)
      (Code.Generated.score (environment := environment) weight pure) where
  latent := .unit
  latentType := .unit
  law := Kernel.deterministic (fun _ => ())
    (MeasurableMap.constant environment.space FirstOrder.unit.space ())
  primal point _ := ((), ⟨(weight.eval base pure point).val, base.in_all _⟩)
  tangent point _ direction := ((), weightStaging.tangent point direction)
  linear point _ :=
    ⟨fun left right => Prod.ext rfl ((weightStaging.linear point).1 left right),
      fun factor input => Prod.ext rfl ((weightStaging.linear point).2 factor input)⟩
  measurable point direction :=
    MeasurableMap.constant FirstOrder.unit.space (Code.entry_firstOrder .unit).space _
  reconstructs point direction := by
    rw [Code.Generated.score_kernel, Kernel.deterministic_apply, Measure.map_dirac]
    refine congrArg (Measure.dirac _) ?_
    rw [weightStaging.dual point direction]
    rfl

/-- A `uniform` draw stages unconditionally with latent `𝕀` and the constant
`uniform01` law. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.uniform
    {context : Ctx} (environment : FirstOrderContext context)
    (tracked : TrackedCtx context) :
    Staging tracked (trivial : Tracked (.real .unitInterval))
      (Code.Generated.uniform environment) where
  latent := .real .unitInterval
  latentType := .real .unitInterval
  law := Kernel.const environment.space uniform01
  primal _ draw := (draw, ⟨base.rat 1, base.in_all _⟩)
  tangent _ _ _ := ((), ⟨base.rat 0, base.in_all _⟩)
  linear _ _ := by
    have hZero : base.rat 0 = zero := ofRat_zero
    refine ⟨fun _ _ => Prod.ext rfl (Subtype.ext ?_),
      fun factor _ => Prod.ext rfl (Subtype.ext ?_)⟩
    · show base.rat 0 = add (base.rat 0) (base.rat 0)
      rw [hZero, add_zero]
    · show base.rat 0 = mul factor (base.rat 0)
      rw [hZero, mul_zero]
  measurable _ _ :=
    Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ Code.unitJetValue)
  reconstructs point direction :=
    Code.Generated.uniform_kernel environment (zipEnv tracked point direction)

/-- Sequential `bind` of two point-shape staged programs: pairs their latents
and multiplies their weight jets by the product rule. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.bind
    {context : Ctx} {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {firstTracked : Tracked first} {resultTracked : Tracked ty}
    {source : Code.Generated environment firstType .point}
    {continuation : Code.Generated (FirstOrderContext.cons firstType environment) result .point}
    (firstStaging : Staging tracked firstTracked source)
    (secondStaging : Staging (⟨firstTracked, tracked⟩ : TrackedCtx (first :: context)) resultTracked continuation)
    (firstPrimalMeasurable :
      MeasurableMap (Space.product environment.space firstStaging.latentType.space) firstType.space
        fun pair => (firstStaging.primal pair.1 pair.2).1)
    (jointMeasurable : ∀ point direction,
      MeasurableMap (FirstOrder.product firstStaging.latentType secondStaging.latentType).space
        (Code.entry_firstOrder result).space fun pair =>
          let p1 := firstStaging.primal point pair.1
          let t1 := firstStaging.tangent point pair.1 direction
          let p2 := secondStaging.primal (p1.1, point) pair.2
          let t2 := secondStaging.tangent (p1.1, point) pair.2 (t1.1, direction)
          zip resultTracked.weighted
            (p2.1, Carrier.Stock.Real.realLift (mul p1.2.val p2.2.val))
            (t2.1, Carrier.Stock.Real.realLift (productTangent p1.2.val t1.2.val p2.2.val t2.2.val))) :
    Staging tracked resultTracked (Code.Generated.bind source continuation) where
  latent := .product firstStaging.latent secondStaging.latent
  latentType := .product firstStaging.latentType secondStaging.latentType
  law :=
    let firstFinite := Kernel.IsSFinite.ofMarkov firstStaging.probability
    let secondStep : Kernel (Space.product environment.space firstStaging.latentType.space)
        secondStaging.latentType.space :=
      secondStaging.law.precomp (fun pair => ((firstStaging.primal pair.1 pair.2).1, pair.1))
        (Space.pair_measurable firstPrimalMeasurable (Space.first_measurable _ _))
    let secondFinite : Kernel.IsSFinite secondStep :=
      Kernel.IsSFinite.ofMarkov fun pair => by
        rw [Kernel.precomp_apply]
        exact secondStaging.probability ((firstStaging.primal pair.1 pair.2).1, pair.1)
    (firstStaging.law.attach firstFinite).comp
      ((secondStep.attach secondFinite).map (fun pair => (pair.1.2, pair.2))
        (Space.pair_measurable
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))
          (Space.second_measurable _ _)))
  primal point pair :=
    let p1 := firstStaging.primal point pair.1
    let p2 := secondStaging.primal (p1.1, point) pair.2
    (p2.1, Carrier.Stock.Real.realLift (mul p1.2.val p2.2.val))
  tangent point pair direction :=
    let p1 := firstStaging.primal point pair.1
    let t1 := firstStaging.tangent point pair.1 direction
    let p2 := secondStaging.primal (p1.1, point) pair.2
    let t2 := secondStaging.tangent (p1.1, point) pair.2 (t1.1, direction)
    (t2.1, Carrier.Stock.Real.realLift (productTangent p1.2.val t1.2.val p2.2.val t2.2.val))
  linear point pair := by
    let p1 := firstStaging.primal point pair.1
    let p2 := secondStaging.primal (p1.1, point) pair.2
    refine ⟨fun left right => ?_, fun factor input => ?_⟩
    · have h1 := (firstStaging.linear point pair.1).1 left right
      have h1Fst : (firstStaging.tangent point pair.1 (Fiber.add left right)).1 =
          Fiber.add (firstStaging.tangent point pair.1 left).1 (firstStaging.tangent point pair.1 right).1 :=
        congrArg Prod.fst h1
      have h1Snd : (firstStaging.tangent point pair.1 (Fiber.add left right)).2 =
          Fiber.add (firstStaging.tangent point pair.1 left).2 (firstStaging.tangent point pair.1 right).2 :=
        congrArg Prod.snd h1
      have hDir : (((firstStaging.tangent point pair.1 (Fiber.add left right)).1,
            Fiber.add left right) : EnvFiber (first :: context) (p1.1, point)) =
          Fiber.add (ty := ctxTy (first :: context))
            ((firstStaging.tangent point pair.1 left).1, left)
            ((firstStaging.tangent point pair.1 right).1, right) :=
        Prod.ext h1Fst rfl
      have h2 := (secondStaging.linear (p1.1, point) pair.2).1
        ((firstStaging.tangent point pair.1 left).1, left)
        ((firstStaging.tangent point pair.1 right).1, right)
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show (secondStaging.tangent (p1.1, point) pair.2
            ((firstStaging.tangent point pair.1 (Fiber.add left right)).1, Fiber.add left right)).1 =
          Fiber.add
            (secondStaging.tangent (p1.1, point) pair.2 ((firstStaging.tangent point pair.1 left).1, left)).1
            (secondStaging.tangent (p1.1, point) pair.2 ((firstStaging.tangent point pair.1 right).1, right)).1
        rw [hDir]
        exact congrArg Prod.fst h2
      · show productTangent p1.2.val (firstStaging.tangent point pair.1 (Fiber.add left right)).2.val
            p2.2.val (secondStaging.tangent (p1.1, point) pair.2
              ((firstStaging.tangent point pair.1 (Fiber.add left right)).1, Fiber.add left right)).2.val = _
        rw [hDir, h1Snd, congrArg Prod.snd h2]
        exact productTangent_add _ _ _ _ _ _
    · have h1 := (firstStaging.linear point pair.1).2 factor input
      have h1Fst : (firstStaging.tangent point pair.1 (Fiber.scale factor input)).1 =
          Fiber.scale factor (firstStaging.tangent point pair.1 input).1 :=
        congrArg Prod.fst h1
      have h1Snd : (firstStaging.tangent point pair.1 (Fiber.scale factor input)).2 =
          Fiber.scale factor (firstStaging.tangent point pair.1 input).2 :=
        congrArg Prod.snd h1
      have hDir : (((firstStaging.tangent point pair.1 (Fiber.scale factor input)).1,
            Fiber.scale factor input) : EnvFiber (first :: context) (p1.1, point)) =
          Fiber.scale (ty := ctxTy (first :: context)) factor
            ((firstStaging.tangent point pair.1 input).1, input) :=
        Prod.ext h1Fst rfl
      have h2 := (secondStaging.linear (p1.1, point) pair.2).2 factor
        ((firstStaging.tangent point pair.1 input).1, input)
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show (secondStaging.tangent (p1.1, point) pair.2
            ((firstStaging.tangent point pair.1 (Fiber.scale factor input)).1,
              Fiber.scale factor input)).1 =
          Fiber.scale factor
            (secondStaging.tangent (p1.1, point) pair.2 ((firstStaging.tangent point pair.1 input).1, input)).1
        rw [hDir]
        exact congrArg Prod.fst h2
      · show productTangent p1.2.val (firstStaging.tangent point pair.1 (Fiber.scale factor input)).2.val
            p2.2.val (secondStaging.tangent (p1.1, point) pair.2
              ((firstStaging.tangent point pair.1 (Fiber.scale factor input)).1,
                Fiber.scale factor input)).2.val = _
        rw [hDir, h1Snd, congrArg Prod.snd h2]
        exact productTangent_scale _ _ _ _ _
  measurable := jointMeasurable
  reconstructs point direction := by
    let run := Code.Generated.pointRun (environment := environment) (firstType := firstType) continuation
    dsimp only [Code.Generated.bind]
    erw [FirstOrderInterpretation.kernel_bind_apply (Code.entry_firstOrder firstType) _
        ((FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
          (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)).bind run),
      firstStaging.reconstructs point direction,
      Measure.bind_map]
    rw [Kernel.comp_apply, Kernel.attach_apply, Measure.map_bind, Measure.bind_map]
    refine congrArg (Measure.bind (firstStaging.law point)) ?_
    apply Kernel.ext
    intro s1
    let secondStep : Kernel (Space.product environment.space firstStaging.latentType.space)
        secondStaging.latentType.space :=
      secondStaging.law.precomp (fun pair => ((firstStaging.primal pair.1 pair.2).1, pair.1))
        (Space.pair_measurable firstPrimalMeasurable (Space.first_measurable _ _))
    let secondFinite : Kernel.IsSFinite secondStep :=
      Kernel.IsSFinite.ofMarkov fun pair => by
        rw [Kernel.precomp_apply]
        exact secondStaging.probability ((firstStaging.primal pair.1 pair.2).1, pair.1)
    let jointSlice : secondStaging.latent.denote base → (Code.entryTy ty).denote base :=
      fun s2 =>
        let p1 := firstStaging.primal point s1
        let t1 := firstStaging.tangent point s1 direction
        let p2 := secondStaging.primal (p1.1, point) s2
        let t2 := secondStaging.tangent (p1.1, point) s2 (t1.1, direction)
        zip resultTracked.weighted
          (p2.1, Carrier.Stock.Real.realLift (mul p1.2.val p2.2.val))
          (t2.1, Carrier.Stock.Real.realLift (productTangent p1.2.val t1.2.val p2.2.val t2.2.val))
    have hSliceMeas : MeasurableMap secondStaging.latentType.space (Code.entry_firstOrder result).space jointSlice :=
      MeasurableMap.comp (jointMeasurable point direction)
        (Space.pair_measurable (MeasurableMap.constant _ _ s1) (MeasurableMap.identity _))
    let bodyInterp : FirstOrderInterpretation
        (FirstOrderContext.cons (Code.entry_firstOrder firstType)
          (Dual.Core.dual_firstOrderContext environment))
        (Code.entry_firstOrder result)
        (.bind (.ret (.projectFirst (.var .head)))
          (.bind (continuation.program.rename (Code.Generated.skipPair _))
            (.ret (.pair (.projectFirst (.var .head))
              (Dual.Core.binary (Dual.Core.Body.mul rfl)
                (.projectSecond (.var (.tail (.tail .head))))
                (.projectSecond (.var .head))))))) :=
      (FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons (Code.entry_firstOrder firstType)
          (Dual.Core.dual_firstOrderContext environment))
        (o := Dual.Core.dual_firstOrder firstType)
        (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)).bind run
    have hLhs :
        (bodyInterp.kernel.precomp
            (fun value => (value, zipEnv tracked point direction))
            (Space.pair_measurable (MeasurableMap.identity (Code.entry_firstOrder firstType).space)
              (MeasurableMap.constant (Code.entry_firstOrder firstType).space
                (Dual.Core.dual_firstOrderContext environment).space
                (zipEnv tracked point direction))))
          (zip firstTracked.weighted (firstStaging.primal point s1) (firstStaging.tangent point s1 direction)) =
        (secondStaging.law ((firstStaging.primal point s1).1, point)).map jointSlice hSliceMeas := by
      rw [Kernel.precomp_apply]
      erw [FirstOrderInterpretation.kernel_ret_bind (Dual.Core.dual_firstOrder firstType)
          (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total) _ run,
        Rules.bind_return_apply (Code.entry_firstOrder result) _
          (Code.Generated.productEntry_pure (Dual.Core.dual_firstOrder firstType).total
            (Dual.Core.dual_firstOrder result).total),
        FirstOrderInterpretation.kernel_rename_apply _ continuation.interpretation,
        Rules.skipPair_eval]
      have hRec :
          continuation.interpretation.kernel
            (Phrase.eval base (Phrase.var Var.head).projectFirst
                (Code.Generated.entryDual_pure (Dual.Core.dual_firstOrder firstType).total)
                (zip firstTracked.weighted (firstStaging.primal point s1)
                  (firstStaging.tangent point s1 direction),
                  zipEnv tracked point direction),
              zipEnv tracked point direction) =
          (secondStaging.law ((firstStaging.primal point s1).1, point)).map
            (fun s2 =>
              zip resultTracked.weighted
                (secondStaging.primal ((firstStaging.primal point s1).1, point) s2)
                (secondStaging.tangent ((firstStaging.primal point s1).1, point) s2
                  ((firstStaging.tangent point s1 direction).1, direction)))
            (secondStaging.measurable ((firstStaging.primal point s1).1, point)
              ((firstStaging.tangent point s1 direction).1, direction)) := by
        simp only [phrase_eval, Var.get]
        exact secondStaging.reconstructs ((firstStaging.primal point s1).1, point)
          ((firstStaging.tangent point s1 direction).1, direction)
      apply measure_map_trans_map hRec
      funext s2
      simp only [Dual.Core.binary, Dual.Core.Body.mul, phrase_eval, Var.get, BinaryOp.eval,
        Dual.Core.widenValue_eval_val, jointSlice]
      rfl
    let projPair : (Env base context × firstStaging.latent.denote base) × secondStaging.latent.denote base →
        firstStaging.latent.denote base × secondStaging.latent.denote base :=
      fun pair => (pair.1.2, pair.2)
    let projPairMeas : MeasurableMap
        (Space.product (Space.product environment.space firstStaging.latentType.space) secondStaging.latentType.space)
        (FirstOrder.product firstStaging.latentType secondStaging.latentType).space projPair :=
      Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))
        (Space.second_measurable _ _)
    let zipJoint : firstStaging.latent.denote base × secondStaging.latent.denote base →
        (Code.entryTy ty).denote base :=
      fun sample =>
        let p1 := firstStaging.primal point sample.1
        let t1 := firstStaging.tangent point sample.1 direction
        let p2 := secondStaging.primal (p1.1, point) sample.2
        let t2 := secondStaging.tangent (p1.1, point) sample.2 (t1.1, direction)
        zip resultTracked.weighted
          (p2.1, Carrier.Stock.Real.realLift (mul p1.2.val p2.2.val))
          (t2.1, Carrier.Stock.Real.realLift (productTangent p1.2.val t1.2.val p2.2.val t2.2.val))
    have hRhs :
        ((((secondStep.attach secondFinite).map projPair projPairMeas).map zipJoint
            (jointMeasurable point direction)).precomp (fun value => (point, value))
            (Space.pair_measurable (MeasurableMap.constant _ _ point) (MeasurableMap.identity _))) s1 =
        (secondStaging.law ((firstStaging.primal point s1).1, point)).map jointSlice hSliceMeas := by
      refine (Kernel.precomp_apply _ _ _ s1).trans ?_
      refine (Kernel.map_apply _ zipJoint (jointMeasurable point direction) (point, s1)).trans ?_
      have hInner :
          ((secondStep.attach secondFinite).map projPair projPairMeas) (point, s1) =
          (secondStep (point, s1)).map (fun s2 => (s1, s2))
            (Space.pair_measurable (MeasurableMap.constant _ _ s1) (MeasurableMap.identity _)) := by
        refine (Kernel.map_apply (secondStep.attach secondFinite) projPair projPairMeas (point, s1)).trans ?_
        refine (congrArg (fun m => m.map projPair projPairMeas)
          (Kernel.attach_apply secondStep secondFinite (point, s1))).trans ?_
        refine (Measure.map_comp _ _ _ _ _).trans ?_
        exact Measure.map_congr_function _ _ _ rfl
      refine (congrArg (fun m => m.map zipJoint (jointMeasurable point direction)) hInner).trans ?_
      refine (Measure.map_comp _ _ _ _ _).trans ?_
      exact Measure.map_congr_function _ _ _ rfl
    exact hLhs.trans hRhs.symm

/-- Case split on a staged sum scrutinee: dispatches between the two branch
stagings without moving either latent law along the direction. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Reverse.Staging.sumCases
    {context : Ctx} {left right ty : Ty} {environment : FirstOrderContext context}
    (leftType : FirstOrder left) (rightType : FirstOrder right) {result : FirstOrder ty}
    {tracked : TrackedCtx context} {leftTracked : Tracked left} {rightTracked : Tracked right}
    {resultTracked : Tracked ty}
    (scrutinee : context ⊢ left ⊕ right) (pure : Pure scrutinee)
    (scrutineeStaging : ValueStaging tracked (⟨leftTracked, rightTracked⟩ : Tracked (.sum left right))
      scrutinee pure (Dual.Core.dualValue_pure pure))
    {first : Code.Generated (FirstOrderContext.cons leftType environment) result .point}
    {second : Code.Generated (FirstOrderContext.cons rightType environment) result .point}
    (onLeft : Staging (⟨leftTracked, tracked⟩ : TrackedCtx (left :: context)) resultTracked first)
    (onRight : Staging (⟨rightTracked, tracked⟩ : TrackedCtx (right :: context)) resultTracked second) :
    Staging tracked resultTracked
      (Code.Generated.sumCases (environment := environment) leftType rightType scrutinee pure first second) :=
  let leftBranch := onLeft.law.map Sum.inl
    (MeasurableMap.inl onLeft.latentType.space onRight.latentType.space)
  let rightBranch := onRight.law.map Sum.inr
    (MeasurableMap.inr onLeft.latentType.space onRight.latentType.space)
  let route : Env base context →
      (left.denote base × Env base context) ⊕ (right.denote base × Env base context) :=
    fun point =>
      Sum.elim (fun value => Sum.inl (value, point)) (fun value => Sum.inr (value, point))
        (scrutinee.eval base pure point)
  let routeMeasurable : MeasurableMap environment.space
      (Space.sum (FirstOrderContext.cons leftType environment).space
        (FirstOrderContext.cons rightType environment).space) route :=
    MeasurableMap.comp (Space.distribute_sum_measurable leftType.space rightType.space environment.space)
      (Space.pair_measurable (Evidence.valueMeasurable environment (.sum leftType rightType) scrutinee pure)
        (MeasurableMap.identity _))
  { latent := .sum onLeft.latent onRight.latent
    latentType := .sum onLeft.latentType onRight.latentType
    law := (Kernel.copair leftBranch rightBranch).precomp route routeMeasurable
    primal := fun point sample =>
      match scrutinee.eval base pure point with
      | .inl a =>
          match sample with
          | .inl sL => onLeft.primal (a, point) sL
          | .inr _ => onLeft.primal (a, point)
              (Classical.choice (nonempty_of_probability (onLeft.probability (a, point))))
      | .inr b =>
          match sample with
          | .inl _ => onRight.primal (b, point)
              (Classical.choice (nonempty_of_probability (onRight.probability (b, point))))
          | .inr sR => onRight.primal (b, point) sR
    tangent := fun point sample direction =>
      sumDMatch (scrutinee.eval base pure point)
        (fun a h =>
          let dA : Fiber left a := castSumFiberLeft h (scrutineeStaging.tangent point direction)
          match sample with
          | .inl sL =>
              castFiber (ty := .product ty (.real .all)) (by simp only [h])
                (onLeft.tangent (a, point) sL (dA, direction))
          | .inr _ =>
              castFiber (ty := .product ty (.real .all)) (by simp only [h])
                (onLeft.tangent (a, point)
                  (Classical.choice (nonempty_of_probability (onLeft.probability (a, point))))
                  (dA, direction)))
        (fun b h =>
          let dB : Fiber right b := castSumFiberRight h (scrutineeStaging.tangent point direction)
          match sample with
          | .inl _ =>
              castFiber (ty := .product ty (.real .all)) (by simp only [h])
                (onRight.tangent (b, point)
                  (Classical.choice (nonempty_of_probability (onRight.probability (b, point))))
                  (dB, direction))
          | .inr sR =>
              castFiber (ty := .product ty (.real .all)) (by simp only [h])
                (onRight.tangent (b, point) sR (dB, direction)))
    linear := fun point sample => by
      have hCases : (∃ a, scrutinee.eval base pure point = .inl a) ∨
          (∃ b, scrutinee.eval base pure point = .inr b) := by
        cases scrutinee.eval base pure point with
        | inl a => exact .inl ⟨a, rfl⟩
        | inr b => exact .inr ⟨b, rfl⟩
      rcases hCases with ⟨a, hEq⟩ | ⟨b, hEq⟩
      · have hTransportAdd : ∀ (d1 d2 : EnvFiber context point),
            castSumFiberLeft hEq (scrutineeStaging.tangent point (Fiber.add d1 d2)) =
              Fiber.add (castSumFiberLeft hEq (scrutineeStaging.tangent point d1))
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d2)) := fun d1 d2 => by
          rw [(scrutineeStaging.linear point).1 d1 d2, castSumFiberLeft_add]
        have hTransportScale : ∀ (c : selection.Carrier) (d : EnvFiber context point),
            castSumFiberLeft hEq (scrutineeStaging.tangent point (Fiber.scale c d)) =
              Fiber.scale c (castSumFiberLeft hEq (scrutineeStaging.tangent point d)) := fun c d => by
          rw [(scrutineeStaging.linear point).2 c d, castSumFiberLeft_scale]
        refine ⟨fun d1 d2 => ?_, fun c d => ?_⟩
        · dsimp only
          rw [sumDMatch_inl hEq, sumDMatch_inl hEq, sumDMatch_inl hEq]
          cases sample with
          | inl sL =>
              dsimp only
              rw [hTransportAdd d1 d2, ← castFiber_add]
              exact congrArg (castFiber _) ((onLeft.linear (a, point) sL).1
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d1), d1)
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d2), d2))
          | inr _ =>
              dsimp only
              rw [hTransportAdd d1 d2, ← castFiber_add]
              exact congrArg (castFiber _) ((onLeft.linear (a, point) _).1
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d1), d1)
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d2), d2))
        · dsimp only
          rw [sumDMatch_inl hEq, sumDMatch_inl hEq]
          cases sample with
          | inl sL =>
              dsimp only
              rw [hTransportScale c d, ← castFiber_scale]
              exact congrArg (castFiber _) ((onLeft.linear (a, point) sL).2 c
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d), d))
          | inr _ =>
              dsimp only
              rw [hTransportScale c d, ← castFiber_scale]
              exact congrArg (castFiber _) ((onLeft.linear (a, point) _).2 c
                (castSumFiberLeft hEq (scrutineeStaging.tangent point d), d))
      · have hTransportAdd : ∀ (d1 d2 : EnvFiber context point),
            castSumFiberRight hEq (scrutineeStaging.tangent point (Fiber.add d1 d2)) =
              Fiber.add (castSumFiberRight hEq (scrutineeStaging.tangent point d1))
                (castSumFiberRight hEq (scrutineeStaging.tangent point d2)) := fun d1 d2 => by
          rw [(scrutineeStaging.linear point).1 d1 d2, castSumFiberRight_add]
        have hTransportScale : ∀ (c : selection.Carrier) (d : EnvFiber context point),
            castSumFiberRight hEq (scrutineeStaging.tangent point (Fiber.scale c d)) =
              Fiber.scale c (castSumFiberRight hEq (scrutineeStaging.tangent point d)) := fun c d => by
          rw [(scrutineeStaging.linear point).2 c d, castSumFiberRight_scale]
        refine ⟨fun d1 d2 => ?_, fun c d => ?_⟩
        · dsimp only
          rw [sumDMatch_inr hEq, sumDMatch_inr hEq, sumDMatch_inr hEq]
          cases sample with
          | inl _ =>
              dsimp only
              rw [hTransportAdd d1 d2, ← castFiber_add]
              exact congrArg (castFiber _) ((onRight.linear (b, point) _).1
                (castSumFiberRight hEq (scrutineeStaging.tangent point d1), d1)
                (castSumFiberRight hEq (scrutineeStaging.tangent point d2), d2))
          | inr sR =>
              dsimp only
              rw [hTransportAdd d1 d2, ← castFiber_add]
              exact congrArg (castFiber _) ((onRight.linear (b, point) sR).1
                (castSumFiberRight hEq (scrutineeStaging.tangent point d1), d1)
                (castSumFiberRight hEq (scrutineeStaging.tangent point d2), d2))
        · dsimp only
          rw [sumDMatch_inr hEq, sumDMatch_inr hEq]
          cases sample with
          | inl _ =>
              dsimp only
              rw [hTransportScale c d, ← castFiber_scale]
              exact congrArg (castFiber _) ((onRight.linear (b, point) _).2 c
                (castSumFiberRight hEq (scrutineeStaging.tangent point d), d))
          | inr sR =>
              dsimp only
              rw [hTransportScale c d, ← castFiber_scale]
              exact congrArg (castFiber _) ((onRight.linear (b, point) sR).2 c
                (castSumFiberRight hEq (scrutineeStaging.tangent point d), d))
    measurable := fun point direction => by
      apply MeasurableMap.from_sum_iff.mpr
      have hCases : (∃ a, scrutinee.eval base pure point = .inl a) ∨
          (∃ b, scrutinee.eval base pure point = .inr b) := by
        cases scrutinee.eval base pure point with
        | inl a => exact .inl ⟨a, rfl⟩
        | inr b => exact .inr ⟨b, rfl⟩
      rcases hCases with ⟨a, hEq⟩ | ⟨b, hEq⟩
      · let sL0 := Classical.choice (nonempty_of_probability (onLeft.probability (a, point)))
        let dA := castSumFiberLeft hEq (scrutineeStaging.tangent point direction)
        refine ⟨measurable_congr (onLeft.measurable (a, point) (dA, direction)) fun sL => ?_,
          measurable_congr
            (MeasurableMap.constant onRight.latentType.space (Code.entry_firstOrder result).space
              (zip resultTracked.weighted (onLeft.primal (a, point) sL0)
                (onLeft.tangent (a, point) sL0 (dA, direction))))
            fun _ => ?_⟩
        · dsimp only
          rw [sumDMatch_inl hEq]
          exact (zip_castFiber resultTracked.weighted _ _).symm
        · dsimp only
          rw [sumDMatch_inl hEq]
          exact (zip_castFiber resultTracked.weighted _ _).symm
      · let sR0 := Classical.choice (nonempty_of_probability (onRight.probability (b, point)))
        let dB := castSumFiberRight hEq (scrutineeStaging.tangent point direction)
        refine ⟨measurable_congr
            (MeasurableMap.constant onLeft.latentType.space (Code.entry_firstOrder result).space
              (zip resultTracked.weighted (onRight.primal (b, point) sR0)
                (onRight.tangent (b, point) sR0 (dB, direction))))
            fun _ => ?_,
          measurable_congr (onRight.measurable (b, point) (dB, direction)) fun sR => ?_⟩
        · dsimp only
          rw [sumDMatch_inr hEq]
          exact (zip_castFiber resultTracked.weighted _ _).symm
        · dsimp only
          rw [sumDMatch_inr hEq]
          exact (zip_castFiber resultTracked.weighted _ _).symm
    reconstructs := fun point direction => by
      dsimp only [Code.Generated.sumCases]
      erw [FirstOrderInterpretation.kernel_sumCases_apply (Dual.Core.dual_firstOrder leftType)
        (Dual.Core.dual_firstOrder rightType) _ first.interpretation second.interpretation
        (Dual.Core.dualValue_pure pure), scrutineeStaging.dual point direction]
      rw [Kernel.precomp_apply]
      have hCases : (∃ a, scrutinee.eval base pure point = .inl a) ∨
          (∃ b, scrutinee.eval base pure point = .inr b) := by
        cases scrutinee.eval base pure point with
        | inl a => exact .inl ⟨a, rfl⟩
        | inr b => exact .inr ⟨b, rfl⟩
      rcases hCases with ⟨a, hEq⟩ | ⟨b, hEq⟩
      · rw [zip_sum_inl (lT := leftTracked) (rT := rightTracked) hEq]
        have hRoute : route point = .inl (a, point) := by
          simp only [route, hEq, Sum.elim]
        rw [hRoute, Kernel.copair_inl]
        dsimp only [Sum.elim, leftBranch]
        rw [Kernel.map_apply]
        refine (onLeft.reconstructs (a, point)
          (castSumFiberLeft hEq (scrutineeStaging.tangent point direction), direction)).trans ?_
        refine (Measure.map_congr_function _ _ _ (funext fun sL => ?_)).trans
          (Measure.map_comp (onLeft.law (a, point)) Sum.inl _ _ _).symm
        dsimp only
        rw [sumDMatch_inl hEq]
        exact (zip_castFiber resultTracked.weighted _ _).symm
      · rw [zip_sum_inr (lT := leftTracked) (rT := rightTracked) hEq]
        have hRoute : route point = .inr (b, point) := by
          simp only [route, hEq, Sum.elim]
        rw [hRoute, Kernel.copair_inr]
        dsimp only [Sum.elim, rightBranch]
        rw [Kernel.map_apply]
        refine (onRight.reconstructs (b, point)
          (castSumFiberRight hEq (scrutineeStaging.tangent point direction), direction)).trans ?_
        refine (Measure.map_congr_function _ _ _ (funext fun sR => ?_)).trans
          (Measure.map_comp (onRight.law (b, point)) Sum.inr _ _ _).symm
        dsimp only
        rw [sumDMatch_inr hEq]
        exact (zip_castFiber resultTracked.weighted _ _).symm }

end Staging

end RePPL.Inference.ADEV.Reverse.Staging
