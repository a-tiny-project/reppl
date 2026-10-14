import RePPL.Ag.Continuous.ADEV.Rules
import RePPL.Ch.Semantics.Recur
import Trust.Claim

/-! The phantom rule at a uniform comparison.

A uniform draw `u` compared with a boundary `c` and returning `a` below it and
`b` above it, `bind uniform (ret (if u < c then a else b))`, has a law that
moves with `c` while each draw's result is constant along a curve. Its loss
mean is `c·L(a) + (1 - c)·L(b)` wherever `c` lies in `[0, 1]`, so its derivative
carries the boundary term `c'·(L(a) - L(b))`, which no pathwise derivative of
the draw sees.

The rule recognizes exactly that return, with `c`, `a` and `b` free of the draw,
and reads `u` as a real either directly or through the nonnegative reals. The
generated program never reads the loss: it draws a fair seed, and on one half
returns `a`'s dual with the weight jet `(2c, 2dc)`, on the other `b`'s with
`(2(1 - c), -2dc)`. The weighted readouts then have means `c·A + (1 - c)·B` and
`c·A' + (1 - c)·B' + c'·(A - B)`, where `A` and `B` are the loss jets of the
branches. The rule asks that `c` stay strictly between zero and one near the
origin of every admitted curve.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics
open Problib.Inference.Derivative.Continuous (Estimates)

variable {side : Side} {context : Ctx}

/-! ### The recognized site -/

/-- The two readings of a uniform draw as a real that the rule accepts. -/
inductive UniformRead where
  | real
  | nonnegative

/-- The draw at the newest binder, read as a real. -/
def UniformRead.value {context : Ctx} : UniformRead → ((context, 𝕀) ⊢ ℝ)
  | .real => .intervalToReal (.var .head)
  | .nonnegative => .nnrealToReal (.intervalToNNReal (.var .head))

/-- A comparison of the draw with a boundary, whose boundary and branches do
not read the draw. The equation rebuilds the source return. -/
structure PhantomSite {ty : Ty} (value : (context, 𝕀) ⊢ ty) where
  read : UniformRead
  boundary : context ⊢ ℝ
  thenValue : context ⊢ ty
  elseValue : context ⊢ ty
  reconstruct :
    Phrase.ite (.realLt read.value (boundary.weaken .unitInterval))
      (thenValue.weaken .unitInterval) (elseValue.weaken .unitInterval) = value

namespace PhantomSite

/-- Erase the draw from the boundary and both branches. Each erasure that
succeeds certifies that its term was a weakening. -/
def fromParts? {ty : Ty} (read : UniformRead) (boundary : (context, 𝕀) ⊢ ℝ)
    (thenValue elseValue : (context, 𝕀) ⊢ ty) :
    Option (PhantomSite (.ite (.realLt read.value boundary) thenValue elseValue)) :=
  match boundaryFound : Finite.dropHead? boundary, thenFound : Finite.dropHead? thenValue,
      elseFound : Finite.dropHead? elseValue with
  | some outsideBoundary, some outsideThen, some outsideElse =>
      some ⟨read, outsideBoundary, outsideThen, outsideElse, by
        rw [Finite.dropHead?_reflect_weaken boundaryFound,
          Finite.dropHead?_reflect_weaken thenFound, Finite.dropHead?_reflect_weaken elseFound]⟩
  | _, _, _ => none

end PhantomSite

/-- Recognize a comparison of the newest draw with a boundary. A boundary or
branch that reads the draw, at any depth, fails the erasure. -/
def phantomSite? {ty : Ty} (value : (context, 𝕀) ⊢ ty) : Option (PhantomSite value) :=
  match value with
  | .ite (.realLt (.intervalToReal (.var .head)) boundary) thenValue elseValue =>
      PhantomSite.fromParts? .real boundary thenValue elseValue
  | .ite (.realLt (.nnrealToReal (.intervalToNNReal (.var .head))) boundary) thenValue
      elseValue => PhantomSite.fromParts? .nonnegative boundary thenValue elseValue
  | _ => none

/-! ### The dispatch -/

universe u v

/-- At a uniform draw bound into a return: the site's plan where the return
is recognized, and the ordinary plan otherwise. -/
def phantomOrAt {ty : Ty} (Motive : {grade : Grade} → Code context grade ty → Sort u)
    (onSite : {value : (context, 𝕀) ⊢ ty} → PhantomSite value →
      Motive (.bind (.prim .uniform .argsNil) (.ret value)))
    (value : (context, 𝕀) ⊢ ty) (ordinary : Motive (.bind (.prim .uniform .argsNil) (.ret value))) :
    Motive (.bind (.prim .uniform .argsNil) (.ret value)) :=
  match phantomSite? value with
  | some site => onSite site
  | none => ordinary

/-- Dispatch a bind: the phantom site's plan where the bind is a uniform draw
bound into a recognized return, and the ordinary plan everywhere else. It reads
only the bind's two children, so a fold calls it with its recursive plan as the
ordinary one. -/
def phantomOr {ty : Ty} (Motive : {grade : Grade} → Code context grade ty → Sort u)
    (onSite : {value : (context, 𝕀) ⊢ ty} → PhantomSite value →
      Motive (.bind (.prim .uniform .argsNil) (.ret value))) :
    {first : Ty} → {left right : Grade} → (source : Code context left first) →
      (continuation : Code (first :: context) right ty) →
        Motive (.bind source continuation) → Motive (.bind source continuation)
  | _, _, _, .prim .uniform .argsNil, .ret value => phantomOrAt Motive onSite value
  | _, _, _, _, _ => fun ordinary => ordinary

/-- Two dispatches are related wherever their site plans are related at every
site and their ordinary plans are. -/
theorem phantomOr_related {ty : Ty} {First : {grade : Grade} → Code context grade ty → Sort u}
    {Second : {grade : Grade} → Code context grade ty → Sort v}
    {onFirst : {value : (context, 𝕀) ⊢ ty} → PhantomSite value →
      First (.bind (.prim .uniform .argsNil) (.ret value))}
    {onSecond : {value : (context, 𝕀) ⊢ ty} → PhantomSite value →
      Second (.bind (.prim .uniform .argsNil) (.ret value))}
    (relation : {grade : Grade} → {code : Code context grade ty} → First code → Second code → Prop)
    (sites : ∀ {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value),
      relation (onFirst site) (onSecond site))
    {first : Ty} {left right : Grade} (source : Code context left first)
    (continuation : Code (first :: context) right ty)
    {firstOrdinary : First (.bind source continuation)}
    {secondOrdinary : Second (.bind source continuation)}
    (ordinary : relation firstOrdinary secondOrdinary) :
    relation (phantomOr First onFirst source continuation firstOrdinary)
      (phantomOr Second onSecond source continuation secondOrdinary) := by
  cases source
  case prim primitive arguments =>
    cases primitive
    case uniform =>
      cases arguments
      cases continuation
      case ret value =>
        show relation (phantomOrAt First onFirst value firstOrdinary)
          (phantomOrAt Second onSecond value secondOrdinary)
        unfold phantomOrAt
        cases phantomSite? value
        · exact ordinary
        · exact sites _
      all_goals exact ordinary
    all_goals exact ordinary
  all_goals exact ordinary

/-- A dispatch has a property wherever its site plans and its ordinary plan
have it. -/
theorem phantomOr_holds {ty : Ty} {Motive : {grade : Grade} → Code context grade ty → Sort u}
    {onSite : {value : (context, 𝕀) ⊢ ty} → PhantomSite value →
      Motive (.bind (.prim .uniform .argsNil) (.ret value))}
    (property : {grade : Grade} → {code : Code context grade ty} → Motive code → Prop)
    (sites : ∀ {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value), property (onSite site))
    {first : Ty} {left right : Grade} (source : Code context left first)
    (continuation : Code (first :: context) right ty)
    {ordinaryPlan : Motive (.bind source continuation)} (ordinary : property ordinaryPlan) :
    property (phantomOr Motive onSite source continuation ordinaryPlan) :=
  phantomOr_related (Second := Motive) (onSecond := onSite)
    (fun plan _ => property plan) sites source continuation
    (secondOrdinary := ordinaryPlan) ordinary

namespace PhantomSite

/-- The source return's evidence, from the evidence of the boundary and both
branches. -/
noncomputable def sourceEvidence {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryEvidence : ValueEvidence environment .real site.boundary)
    (thenEvidence : ValueEvidence environment result site.thenValue)
    (elseEvidence : ValueEvidence environment result site.elseValue) :
    ValueEvidence (FirstOrderContext.cons .unitInterval environment) result value :=
  let drawn := FirstOrderContext.cons .unitInterval environment
  let readEvidence : ValueEvidence drawn .real site.read.value :=
    match site.read with
    | .real => ⟨_, ValueMeasurable.intervalToReal (ValueMeasurable.var drawn .head)⟩
    | .nonnegative =>
        ⟨_, ValueMeasurable.nnrealToReal
          (ValueMeasurable.intervalToNNReal (ValueMeasurable.var drawn .head))⟩
  let reconstructed : ValueEvidence drawn result
      (.ite (.realLt site.read.value (site.boundary.weaken .unitInterval))
        (site.thenValue.weaken .unitInterval) (site.elseValue.weaken .unitInterval)) :=
    ⟨_, ValueMeasurable.ite
      (ValueMeasurable.realLt readEvidence.measurable
        (ValueMeasurable.rename boundaryEvidence.measurable drawn (Renaming.weaken .unitInterval)))
      (ValueMeasurable.rename thenEvidence.measurable drawn (Renaming.weaken .unitInterval))
      (ValueMeasurable.rename elseEvidence.measurable drawn (Renaming.weaken .unitInterval))⟩
  site.reconstruct ▸ reconstructed

/-- The source: a uniform draw bound into the recognized return. -/
noncomputable def interpretation {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryEvidence : ValueEvidence environment .real site.boundary)
    (thenEvidence : ValueEvidence environment result site.thenValue)
    (elseEvidence : ValueEvidence environment result site.elseValue) :
    Interpretation environment result (.bind (.prim .uniform .argsNil) (.ret value)) :=
  Interpretation.bind (Interpretation.uniform environment)
    (Interpretation.ret value
      (site.sourceEvidence environment result boundaryEvidence thenEvidence
        elseEvidence).measurable)

end PhantomSite

/-! ### The generated program -/

namespace Body

/-- The first half's weight jet: twice the boundary's jet. -/
def phantomThenWeight : (context, Jet) ⊢ Jet :=
  .pair (.realMul (.real 2) (.fst (.var .head))) (.realMul (.real 2) (.snd (.var .head)))

/-- The second half's weight jet: twice the complement's jet. -/
def phantomElseWeight : (context, Jet) ⊢ Jet :=
  .pair (.realMul (.real 2) (.realSub (.real 1) (.fst (.var .head))))
    (.realNeg (.realMul (.real 2) (.snd (.var .head))))

noncomputable def phantomThenWeightEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetFirstOrder environment) jetFirstOrder
      phantomThenWeight :=
  (ValueEvidence.build? _ _ phantomThenWeight).reconstruct (by repeat constructor)

noncomputable def phantomElseWeightEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetFirstOrder environment) jetFirstOrder
      phantomElseWeight :=
  (ValueEvidence.build? _ _ phantomElseWeight).reconstruct (by repeat constructor)

/-- The return beneath the boundary's jet and the fair seed: the first branch
with its weight below one half, the second with its weight above. -/
def phantomReturn {ty : Ty} (thenValue elseValue : context ⊢ ty) :
    (context, Jet, 𝕀) ⊢ (ty × Jet) :=
  let outside : Renaming context (.unitInterval :: Jet :: context) :=
    fun index => .tail (.tail index)
  .ite (.realLt (.intervalToReal (.var .head)) (.real (1 / 2 : Rat)))
    (.pair (thenValue.rename outside) (unary phantomThenWeight (.var (.tail .head))))
    (.pair (elseValue.rename outside) (unary phantomElseWeight (.var (.tail .head))))

noncomputable def phantomReturnEvidence {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (thenValue elseValue : context ⊢ ty)
    (thenEvidence : ValueEvidence environment result thenValue)
    (elseEvidence : ValueEvidence environment result elseValue) :
    ValueEvidence (FirstOrderContext.cons .unitInterval
      (FirstOrderContext.cons jetFirstOrder environment)) (.product result jetFirstOrder)
      (phantomReturn thenValue elseValue) :=
  let drawn := FirstOrderContext.cons .unitInterval
    (FirstOrderContext.cons jetFirstOrder environment)
  let outside : Renaming context (.unitInterval :: Jet :: context) :=
    fun index => .tail (.tail index)
  let weightEvidence : ValueEvidence drawn jetFirstOrder (.var (.tail .head)) :=
    ⟨_, ValueMeasurable.var drawn (.tail .head)⟩
  ⟨_, ValueMeasurable.ite
    (ValueMeasurable.realLt (ValueMeasurable.intervalToReal (ValueMeasurable.var drawn .head))
      (ValueMeasurable.real drawn (1 / 2 : Rat)))
    (ValueMeasurable.pair (ValueMeasurable.rename thenEvidence.measurable drawn outside)
      (unaryEvidence (phantomThenWeightEvidence drawn) weightEvidence).measurable)
    (ValueMeasurable.pair (ValueMeasurable.rename elseEvidence.measurable drawn outside)
      (unaryEvidence (phantomElseWeightEvidence drawn) weightEvidence).measurable)⟩

end Body

/-- The phantom: return the boundary's dual, draw a fair seed, and return a
branch's dual with its weight jet. -/
@[trust_claim] noncomputable def Generated.phantom {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} (boundary : context ⊢ ℝ)
    (thenValue elseValue : context ⊢ ty)
    (boundaryEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue boundary))
    (thenEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue thenValue))
    (elseEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue elseValue)) : Generated environment result where
  program := .bind (.ret (dualValue boundary))
    (.bind (.prim .uniform .argsNil)
      (.ret (Body.phantomReturn (dualValue thenValue) (dualValue elseValue))))
  interpretation := Interpretation.bind (Interpretation.ret _ boundaryEvidence.measurable)
    (Interpretation.bind
      (Interpretation.uniform
        (FirstOrderContext.cons jetFirstOrder (dual_firstOrderContext environment)))
      (Interpretation.ret _
        (Body.phantomReturnEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
          (dualValue thenValue) (dualValue elseValue) thenEvidence elseEvidence).measurable))

/-! ### Two-point integrals -/

private theorem piecewise_nonnegative {α : Type} {space : Space α} (measure : Measure space)
    {region : Set α} (measurable : space.Measurable region) (insideMass outsideMass : NNReal)
    (inside : measure region = ENNReal.finite insideMass)
    (outside : measure (Set.complement region) = ENNReal.finite outsideMass)
    (first second : NNReal) :
    lintegral measure (ennrealPiecewise region (fun _ => ENNReal.finite first)
      (fun _ => ENNReal.finite second)) =
      ENNReal.finite
        (NNReal.add (NNReal.mul first insideMass) (NNReal.mul second outsideMass)) := by
  rw [lintegral_piecewise measure measurable (ENNRealMeasurable.constant space _)
      (ENNRealMeasurable.constant space _),
    lintegral_const, lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    inside, outside, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
  rfl

private theorem piecewise_integral {α : Type} {space : Space α} (measure : Measure space)
    {region : Set α} (measurable : space.Measurable region) (insideMass outsideMass : NNReal)
    (inside : measure region = ENNReal.finite insideMass)
    (outside : measure (Set.complement region) = ENNReal.finite outsideMass)
    (first second : selection.Carrier) :
    HasRealIntegral measure
      (fun point => @ite selection.Carrier (region point) (Classical.propDecidable _) first second)
      (add (mul insideMass.toReal first) (mul outsideMass.toReal second)) := by
  classical
  let positive := fun point => if region point then NNReal.ofReal first else NNReal.ofReal second
  let negative := fun point =>
    if region point then NNReal.ofReal (neg first) else NNReal.ofReal (neg second)
  have positiveEqual : (fun point => ENNReal.finite (positive point)) =
      ennrealPiecewise region (fun _ => ENNReal.finite (NNReal.ofReal first))
        (fun _ => ENNReal.finite (NNReal.ofReal second)) := by
    funext point
    by_cases member : region point <;>
      simp only [positive, ennrealPiecewise, member, ite_true, ite_false]
  have negativeEqual : (fun point => ENNReal.finite (negative point)) =
      ennrealPiecewise region (fun _ => ENNReal.finite (NNReal.ofReal (neg first)))
        (fun _ => ENNReal.finite (NNReal.ofReal (neg second))) := by
    funext point
    by_cases member : region point <;>
      simp only [negative, ennrealPiecewise, member, ite_true, ite_false]
  refine ⟨{
    positive := positive
    negative := negative
    positive_measurable := by
      rw [positiveEqual]
      exact ENNRealMeasurable.piecewise measurable
        (ENNRealMeasurable.constant space _) (ENNRealMeasurable.constant space _)
    negative_measurable := by
      rw [negativeEqual]
      exact ENNRealMeasurable.piecewise measurable
        (ENNRealMeasurable.constant space _) (ENNRealMeasurable.constant space _)
    decomposition := by
      intro point
      by_cases member : region point
      · simpa only [positive, negative, member, ite_true] using
          IntegralParts.scalar_decomposition first
      · simpa only [positive, negative, member, ite_false] using
          IntegralParts.scalar_decomposition second
    positiveMass := NNReal.add (NNReal.mul (NNReal.ofReal first) insideMass)
      (NNReal.mul (NNReal.ofReal second) outsideMass)
    negativeMass := NNReal.add (NNReal.mul (NNReal.ofReal (neg first)) insideMass)
      (NNReal.mul (NNReal.ofReal (neg second)) outsideMass)
    positive_integral := by
      rw [positiveEqual]
      exact piecewise_nonnegative measure measurable insideMass outsideMass inside outside _ _
    negative_integral := by
      rw [negativeEqual]
      exact piecewise_nonnegative measure measurable insideMass outsideMass inside outside _ _ },
    ?_⟩
  change sub (NNReal.add (NNReal.mul (NNReal.ofReal first) insideMass)
      (NNReal.mul (NNReal.ofReal second) outsideMass)).toReal
    (NNReal.add (NNReal.mul (NNReal.ofReal (neg first)) insideMass)
      (NNReal.mul (NNReal.ofReal (neg second)) outsideMass)).toReal = _
  rw [NNReal.toReal_add, NNReal.toReal_add, NNReal.toReal_mul, NNReal.toReal_mul,
    NNReal.toReal_mul, NNReal.toReal_mul, add_sub_add_comm, ← sub_mul, ← sub_mul,
    ← IntegralParts.scalar_decomposition first, ← IntegralParts.scalar_decomposition second,
    mul_comm first insideMass.toReal, mul_comm second outsideMass.toReal]

/-- A uniform draw compared with a threshold in `[0, 1]` takes the first value
with the threshold's mass and the second with the rest. -/
private theorem uniform_threshold_integral (threshold first second : selection.Carrier)
    (nonnegative : le zero threshold) (atMostOne : le threshold one) :
    HasRealIntegral uniform01
      (fun point => @ite selection.Carrier (lt point.val threshold) (Classical.propDecidable _)
        first second)
      (add (mul threshold first) (mul (sub one threshold) second)) := by
  classical
  let region := fun point : UnitInterval => lt point.val threshold
  have regionMeasurable : unitBorel.Measurable region :=
    unitInclusion_measurable (measurable_iio threshold)
  let mass : NNReal := ⟨threshold, nonnegative⟩
  have inside : uniform01 region = ENNReal.finite mass := by
    rw [uniform01_real_initial threshold atMostOne, ENNReal.ofReal_of_nonnegative nonnegative]
  have outside : uniform01 (Set.complement region) =
      ENNReal.finite (NNReal.sub NNReal.one mass) := by
    rw [Measure.IsProbability.apply_complement uniform01_isProbability regionMeasurable, inside]
    rfl
  have massAtMostOne : NNReal.le mass NNReal.one := atMostOne
  have integral := piecewise_integral uniform01 regionMeasurable mass
    (NNReal.sub NNReal.one mass) inside outside first second
  rw [NNReal.sub_of_le massAtMostOne, NNReal.toReal_one] at integral
  simpa only [region, mass, NNReal.toReal] using integral

private theorem half_rat : (1 / 2 : Rat) = Rat.divInt 1 2 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_def]
  rfl

private theorem half_nonnegative : le zero (base.realLiteral (1 / 2 : Rat)) := by
  change le zero (selection.ofRat (1 / 2 : Rat))
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 (1 / 2 : Rat)).mpr (by rw [half_rat]; decide +kernel)

private theorem half_atMostOne : le (base.realLiteral (1 / 2 : Rat)) one := by
  change le (selection.ofRat (1 / 2 : Rat)) one
  rw [← ofRat_one]
  exact (ofRat_le_iff (1 / 2 : Rat) 1).mpr (by rw [half_rat]; decide +kernel)

private theorem half_complement :
    sub one (base.realLiteral (1 / 2 : Rat)) = base.realLiteral (1 / 2 : Rat) := by
  change sub one (selection.ofRat (1 / 2 : Rat)) = selection.ofRat (1 / 2 : Rat)
  have rational : (1 : Rat) - 1 / 2 = 1 / 2 := by
    rw [half_rat]
    decide +kernel
  rw [← ofRat_one, ← ofRat_sub, rational]

private theorem half_twice : mul (base.realLiteral (1 / 2 : Rat)) (base.realLiteral 2) = one := by
  change mul (selection.ofRat (1 / 2 : Rat)) (selection.ofRat 2) = one
  have rational : (1 / 2 : Rat) * 2 = 1 := by
    rw [half_rat]
    decide +kernel
  rw [← ofRat_mul, rational, ofRat_one]

private theorem halve_product (first second : selection.Carrier) :
    mul (base.realLiteral (1 / 2 : Rat)) (mul first (mul (base.realLiteral 2) second)) =
      mul second first := by
  rw [← mul_assoc first (base.realLiteral 2) second, mul_comm first (base.realLiteral 2),
    mul_assoc (base.realLiteral 2) first second, ← mul_assoc, half_twice, one_mul,
    mul_comm first second]

/-- The fair seed's weighted readouts have the threshold mixture's means. -/
private theorem fair_estimates (primal tangent : UnitInterval → selection.Carrier)
    (boundary boundarySlope first firstSlope second secondSlope : selection.Carrier)
    (primalEqual : ∀ seed, primal seed =
      @ite selection.Carrier (lt seed.val (base.realLiteral (1 / 2 : Rat)))
        (Classical.propDecidable _)
        (mul first (mul (base.realLiteral 2) boundary))
        (mul second (mul (base.realLiteral 2) (sub one boundary))))
    (tangentEqual : ∀ seed, tangent seed =
      @ite selection.Carrier (lt seed.val (base.realLiteral (1 / 2 : Rat)))
        (Classical.propDecidable _)
        (add (mul firstSlope (mul (base.realLiteral 2) boundary))
          (mul first (mul (base.realLiteral 2) boundarySlope)))
        (add (mul secondSlope (mul (base.realLiteral 2) (sub one boundary)))
          (mul second (neg (mul (base.realLiteral 2) boundarySlope))))) :
    Estimates uniform01 primal tangent
      (add (mul boundary first) (mul (sub one boundary) second))
      (add (add (mul boundary firstSlope) (mul boundarySlope first))
        (add (mul (sub one boundary) secondSlope) (neg (mul boundarySlope second)))) := by
  classical
  have primalIntegral := uniform_threshold_integral (base.realLiteral (1 / 2 : Rat))
    (mul first (mul (base.realLiteral 2) boundary))
    (mul second (mul (base.realLiteral 2) (sub one boundary))) half_nonnegative half_atMostOne
  rw [half_complement, halve_product, halve_product] at primalIntegral
  have tangentIntegral := uniform_threshold_integral (base.realLiteral (1 / 2 : Rat))
    (add (mul firstSlope (mul (base.realLiteral 2) boundary))
      (mul first (mul (base.realLiteral 2) boundarySlope)))
    (add (mul secondSlope (mul (base.realLiteral 2) (sub one boundary)))
      (mul second (neg (mul (base.realLiteral 2) boundarySlope))))
    half_nonnegative half_atMostOne
  rw [half_complement, mul_add, mul_add, mul_neg second, mul_neg, halve_product, halve_product,
    halve_product, halve_product] at tangentIntegral
  exact ⟨primalIntegral.congr fun seed => (primalEqual seed).symm,
    tangentIntegral.congr fun seed => by simpa only [mul_neg] using (tangentEqual seed).symm⟩

/-! ### Reading the source and the generated program -/

/-- Both readings of the draw evaluate to the seed, so the source return is the
threshold's choice of branch. -/
theorem PhantomSite.value_eval {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryEvidence : ValueEvidence environment .real site.boundary)
    (thenEvidence : ValueEvidence environment result site.thenValue)
    (elseEvidence : ValueEvidence environment result site.elseValue)
    (seed : UnitInterval) (input : Env base context) :
    value.eval base
        (site.sourceEvidence environment result boundaryEvidence thenEvidence elseEvidence).pure
        (seed, input) =
      @ite (ty.denote base) (lt seed.val (site.boundary.eval base boundaryEvidence.pure input))
        (Classical.propDecidable _) (site.thenValue.eval base thenEvidence.pure input)
        (site.elseValue.eval base elseEvidence.pure input) := by
  classical
  have weakened {kind : Ty} (term : context ⊢ kind) (pure : Pure term)
      (weakPure : Pure (term.weaken .unitInterval)) :
      (term.weaken .unitInterval).eval base weakPure (seed, input) = term.eval base pure input :=
    (congrFun (Phrase.eval_rename base term (Renaming.weaken .unitInterval) weakPure)
      (seed, input)).trans
      (congrArg (term.eval base pure)
        (Renaming.eval_tail (context := context) (bound := .unitInterval) base seed input))
  have readSeed (read : UniformRead) (pure : Pure (read.value (context := context))) :
      read.value.eval base pure (seed, input) = seed.val := by
    cases read <;> rfl
  obtain ⟨read, boundary, thenValue, elseValue, reconstruct⟩ := site
  cases reconstruct
  simp only [Phrase.eval, BinaryOp.eval, readSeed, weakened boundary boundaryEvidence.pure,
    weakened thenValue thenEvidence.pure, weakened elseValue elseEvidence.pure]
  by_cases selected : lt seed.val (boundary.eval base boundaryEvidence.pure input)
  · simp only [realLt_true selected, selected, ite_true]
  · simp only [realLt_false selected, selected, ite_false]

/-- Wherever the boundary lies in `[0, 1]`, the source's loss mean is the
threshold mixture of the branches' losses. -/
private theorem source_integral {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryEvidence : ValueEvidence environment .real site.boundary)
    (thenEvidence : ValueEvidence environment result site.thenValue)
    (elseEvidence : ValueEvidence environment result site.elseValue)
    (data : LossData context result) (input : Env base context)
    (nonnegative : le zero (site.boundary.eval base boundaryEvidence.pure input))
    (atMostOne : le (site.boundary.eval base boundaryEvidence.pure input) one) :
    HasRealIntegral
      (⟦site.interpretation environment result boundaryEvidence thenEvidence elseEvidence⟧ input)
      (data.value input)
      (add (mul (site.boundary.eval base boundaryEvidence.pure input)
          (data.value input (site.thenValue.eval base thenEvidence.pure input)))
        (mul (sub one (site.boundary.eval base boundaryEvidence.pure input))
          (data.value input (site.elseValue.eval base elseEvidence.pure input)))) := by
  simp only [PhantomSite.interpretation, Interpretation.kernel, Interpretation.bind,
    Interpretation.ret, Interpretation.uniform]
  rw [bind_return_apply]
  apply Problib.Inference.Derivative.Continuous.hasRealIntegral_map uniform01 _ _
  · exact data.value_measurable input
  · apply (uniform_threshold_integral (site.boundary.eval base boundaryEvidence.pure input)
      (data.value input (site.thenValue.eval base thenEvidence.pure input))
      (data.value input (site.elseValue.eval base elseEvidence.pure input))
      nonnegative atMostOne).congr
    intro seed
    rw [PhantomSite.value_eval site environment result boundaryEvidence thenEvidence elseEvidence
      seed input]
    by_cases selected : lt seed.val (site.boundary.eval base boundaryEvidence.pure input)
    · simp only [selected, ite_true]
    · simp only [selected, ite_false]

private theorem outside_eval (seed : UnitInterval) (jet : selection.Carrier × selection.Carrier)
    (input : Env base context) :
    Renaming.eval base
      (fun index => Var.tail (other := .unitInterval) (Var.tail (other := Jet) index))
      (seed, jet, input) = input := by
  apply Env.ext
  intro ty index
  simp only [Renaming.eval, Var.get_tabulate, Var.get]

/-- The generated return is the seed's choice of branch with its weight jet. -/
theorem phantomReturn_eval {ty : Ty} (thenValue elseValue : context ⊢ ty)
    (thenPure : Pure thenValue) (elsePure : Pure elseValue)
    (pure : Pure (Body.phantomReturn thenValue elseValue)) (seed : UnitInterval)
    (jet : selection.Carrier × selection.Carrier) (input : Env base context) :
    (Body.phantomReturn thenValue elseValue).eval base pure (seed, jet, input) =
      @ite (ty.denote base × (selection.Carrier × selection.Carrier))
        (lt seed.val (base.realLiteral (1 / 2 : Rat))) (Classical.propDecidable _)
        (thenValue.eval base thenPure input,
          (mul (base.realLiteral 2) jet.1, mul (base.realLiteral 2) jet.2))
        (elseValue.eval base elsePure input,
          (mul (base.realLiteral 2) (sub (base.realLiteral 1) jet.1),
            neg (mul (base.realLiteral 2) jet.2))) := by
  classical
  simp only [Body.phantomReturn, Phrase.eval, Phrase.eval_rename, JDen.comap, outside_eval,
    unary, Body.phantomThenWeight, Body.phantomElseWeight, BinaryOp.eval, UnaryOp.eval, Var.get]
  by_cases selected : lt seed.val (base.realLiteral (1 / 2 : Rat))
  · simp only [base] at selected
    simp only [base, boolIndicator, selected, decide_true, ite_true]
  · simp only [base] at selected
    simp only [base, boolIndicator, selected, decide_false, ite_false]

/-- The generated law is the fair seed pushed through the return, at the
boundary's jet. -/
theorem Generated.phantom_kernel {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (boundary : context ⊢ ℝ) (thenValue elseValue : context ⊢ ty)
    (boundaryEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue boundary))
    (thenEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue thenValue))
    (elseEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue elseValue)) (input : Env base (dualCtx context)) :
    let returned := Body.phantomReturn (dualValue thenValue) (dualValue elseValue)
    let evidence := Body.phantomReturnEvidence (dual_firstOrderContext environment)
      (dual_firstOrder result) (dualValue thenValue) (dualValue elseValue) thenEvidence
      elseEvidence
    let captured := ((dualValue boundary).eval base boundaryEvidence.pure input, input)
    (⟦(Generated.phantom (environment := environment) (result := result) boundary thenValue
        elseValue boundaryEvidence thenEvidence elseEvidence).interpretation⟧ input) =
      uniform01.map (fun seed => returned.eval base evidence.pure (seed, captured))
        (MeasurableMap.comp evidence.measurable
          (Space.pair_measurable (MeasurableMap.identity unitBorel)
            (MeasurableMap.constant unitBorel
              (FirstOrderContext.cons jetFirstOrder (dual_firstOrderContext environment)).space
              captured))) := by
  simp only [Generated.phantom, Interpretation.kernel, Interpretation.bind, Interpretation.ret,
    Interpretation.uniform]
  rw [Meaning.ret_bind_apply, bind_return_apply]
  simp only [Meaning.uniform, Kernel.const_apply]
  rfl

/-- The generated law estimates the weighted readouts of any loss with the
threshold mixture's value and its derivative, including the boundary term. -/
theorem Generated.phantom_estimates {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (boundary : context ⊢ ℝ) (thenValue elseValue : context ⊢ ty)
    (boundaryEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue boundary))
    (thenEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue thenValue))
    (elseEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue elseValue)) (data : LossData context result)
    (input : Env base (dualCtx context)) :
    let boundaryJet := (dualValue boundary).eval base boundaryEvidence.pure input
    let firstJet := data.dual input ((dualValue thenValue).eval base thenEvidence.pure input)
    let secondJet := data.dual input ((dualValue elseValue).eval base elseEvidence.pure input)
    Estimates (⟦(Generated.phantom (environment := environment) (result := result) boundary
        thenValue elseValue boundaryEvidence thenEvidence elseEvidence).interpretation⟧ input)
      (data.primalReadout input) (data.tangentReadout input)
      (add (mul boundaryJet.1 firstJet.1) (mul (sub one boundaryJet.1) secondJet.1))
      (add (add (mul boundaryJet.1 firstJet.2) (mul boundaryJet.2 firstJet.1))
        (add (mul (sub one boundaryJet.1) secondJet.2) (neg (mul boundaryJet.2 secondJet.1)))) := by
  classical
  dsimp only
  rw [Generated.phantom_kernel (environment := environment) (result := result),
    Estimates.map_iff _ _ _ (data.primalReadout_measurable input)
      (data.tangentReadout_measurable input)]
  have literalOne : base.realLiteral 1 = one := ofRat_one
  apply fair_estimates _ _
    ((dualValue boundary).eval base boundaryEvidence.pure input).1
    ((dualValue boundary).eval base boundaryEvidence.pure input).2
    (data.dual input ((dualValue thenValue).eval base thenEvidence.pure input)).1
    (data.dual input ((dualValue thenValue).eval base thenEvidence.pure input)).2
    (data.dual input ((dualValue elseValue).eval base elseEvidence.pure input)).1
    (data.dual input ((dualValue elseValue).eval base elseEvidence.pure input)).2
  · intro seed
    rw [phantomReturn_eval _ _ thenEvidence.pure elseEvidence.pure]
    by_cases selected : lt seed.val (base.realLiteral (1 / 2 : Rat))
    · simp only [selected, ite_true, LossData.primalReadout]
    · simp only [selected, ite_false, LossData.primalReadout, literalOne]
  · intro seed
    rw [phantomReturn_eval _ _ thenEvidence.pure elseEvidence.pure]
    by_cases selected : lt seed.val (base.realLiteral (1 / 2 : Rat))
    · simp only [selected, ite_true, LossData.tangentReadout]
    · simp only [selected, ite_false, LossData.tangentReadout, literalOne]

/-! ### The rule -/

/-- The rule's premise along each admitted curve: the boundary and both
branches are admissible at the origin, and the boundary lies strictly between
zero and one near it. -/
def PhantomAdmissible {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryEvidence : ValueEvidence environment .real site.boundary)
    (thenEvidence : ValueEvidence environment result site.thenValue)
    (elseEvidence : ValueEvidence environment result site.elseValue)
    (curve : selection.Carrier → Env base context) : Prop :=
  Admissible side site.boundary boundaryEvidence.pure (curve zero) ∧
    Admissible side site.thenValue thenEvidence.pure (curve zero) ∧
    Admissible side site.elseValue elseEvidence.pure (curve zero) ∧
    NearZeroOn side fun step =>
      lt zero (site.boundary.eval base boundaryEvidence.pure (curve step)) ∧
        lt (site.boundary.eval base boundaryEvidence.pure (curve step)) one

/-- The phantom is sound wherever its boundary stays strictly inside the unit
interval near the origin of every admitted curve. Near zero the source's loss
mean is `c·L(a) + (1 - c)·L(b)`, whose derivative at zero the boundary's and
branches' jets give by the product rule, and the fair seed's weighted readouts
have exactly that value and slope as their means. -/
@[trust_claim] theorem Sound.phantom {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryEvidence : ValueEvidence environment .real site.boundary)
    (thenEvidence : ValueEvidence environment result site.thenValue)
    (elseEvidence : ValueEvidence environment result site.elseValue)
    (dualBoundaryEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue site.boundary))
    (dualThenEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue site.thenValue))
    (dualElseEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue site.elseValue))
    (loss : Loss context result side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      PhantomAdmissible (side := side) site environment result boundaryEvidence thenEvidence
        elseEvidence curve) :
    Sound (site.interpretation environment result boundaryEvidence thenEvidence elseEvidence)
      (Generated.phantom (environment := environment) (result := result) site.boundary
        site.thenValue site.elseValue dualBoundaryEvidence dualThenEvidence dualElseEvidence)
      loss := by
  intro curve dualInput related inside
  obtain ⟨boundaryAdmissible, thenAdmissible, elseAdmissible, interior⟩ :=
    admissible curve dualInput related inside
  let boundary := fun step => site.boundary.eval base boundaryEvidence.pure (curve step)
  let first := fun step => loss.value (curve step)
    (site.thenValue.eval base thenEvidence.pure (curve step))
  let second := fun step => loss.value (curve step)
    (site.elseValue.eval base elseEvidence.pure (curve step))
  let boundaryJet := (dualValue site.boundary).eval base dualBoundaryEvidence.pure dualInput
  let firstJet := loss.dual dualInput
    ((dualValue site.thenValue).eval base dualThenEvidence.pure dualInput)
  let secondJet := loss.dual dualInput
    ((dualValue site.elseValue).eval base dualElseEvidence.pure dualInput)
  have boundaryRelated := dualValue_related site.boundary boundaryEvidence.pure related
    boundaryAdmissible
  have firstRelated := loss.related curve dualInput related inside _ _
    (dualValue_related site.thenValue thenEvidence.pure related thenAdmissible)
  have secondRelated := loss.related curve dualInput related inside _ _
    (dualValue_related site.elseValue elseEvidence.pure related elseAdmissible)
  change boundary zero = boundaryJet.1 ∧ HasDerivativeOn side boundary zero boundaryJet.2
    at boundaryRelated
  change first zero = firstJet.1 ∧ HasDerivativeOn side first zero firstJet.2 at firstRelated
  change second zero = secondJet.1 ∧ HasDerivativeOn side second zero secondJet.2
    at secondRelated
  let objective := fun step =>
    add (mul (boundary step) (first step)) (mul (sub one (boundary step)) (second step))
  let slope := add (add (mul boundaryJet.1 firstJet.2) (mul boundaryJet.2 firstJet.1))
    (add (mul (sub one boundaryJet.1) secondJet.2) (neg (mul boundaryJet.2 secondJet.1)))
  have complementDerivative := hasDerivativeOn_sub
    (hasDerivativeOn_const one zero (side := side)) boundaryRelated.2
  rw [zero_sub] at complementDerivative
  have derivative := hasDerivativeOn_add (hasDerivativeOn_mul boundaryRelated.2 firstRelated.2)
    (hasDerivativeOn_mul complementDerivative secondRelated.2)
  rw [boundaryRelated.1, firstRelated.1, secondRelated.1, neg_mul] at derivative
  have slopeEqual :
      add (add (mul boundaryJet.2 firstJet.1) (mul boundaryJet.1 firstJet.2))
        (add (neg (mul boundaryJet.2 secondJet.1)) (mul (sub one boundaryJet.1) secondJet.2)) =
        slope := by
    dsimp only [slope]
    rw [add_comm (mul boundaryJet.2 firstJet.1), add_comm (neg (mul boundaryJet.2 secondJet.1))]
  rw [slopeEqual] at derivative
  have atZero : objective zero =
      add (mul boundaryJet.1 firstJet.1) (mul (sub one boundaryJet.1) secondJet.1) := by
    change add (mul (boundary zero) (first zero)) (mul (sub one (boundary zero)) (second zero)) = _
    rw [boundaryRelated.1, firstRelated.1, secondRelated.1]
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · exact interior.mono fun step bounds => source_integral site environment result
      boundaryEvidence thenEvidence elseEvidence loss.toLossData (curve step)
      (le_of_lt bounds.1) (le_of_lt bounds.2)
  · rw [atZero]
    exact Generated.phantom_estimates (environment := environment) (result := result)
      site.boundary site.thenValue site.elseValue dualBoundaryEvidence dualThenEvidence
      dualElseEvidence loss.toLossData dualInput

end RePPL.Ag.Continuous.ADEV
