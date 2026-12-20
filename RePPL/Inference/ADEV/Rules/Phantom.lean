module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.ADEV.Rules
public import RePPL.Inference.ADEV.Built
public import RePPL.Inference.ADEV.Built.At
public import Probability.Inference.Derivative.Continuous.Threshold
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The phantom rule at a uniform comparison.

A uniform draw `u` compared with a boundary `c` and returning `a` below it and
`b` above it, `bind uniform (ret (if u < c then a else b))`, has a law that
moves with `c` while each draw's result is constant along a curve. Its loss
mean is `c·L(a) + (1 - c)·L(b)` wherever `c` lies in `[0, 1]`, so its derivative
carries the boundary term `c'·(L(a) - L(b))`, which no pathwise derivative of
the draw sees.

The rule recognizes exactly that return, with `c`, `a` and `b` free of the draw,
and reads `u` as a real either directly or through the nonnegative reals. A
returned comparison, `ret (u < c)`, is the same return with `a` the literal
`true` and `b` the literal `false` (Boolean η), so the rule recognizes it too and
plans it with those branches. The generated program never reads the loss: it
draws a fair seed, and on one half returns `a`'s dual with the weight jet
`(2c, 2dc)`, on the other `b`'s with `(2(1 - c), -2dc)`. The weighted readouts
then have means `c·A + (1 - c)·B` and `c·A' + (1 - c)·B' + c'·(A - B)`, where
`A` and `B` are the loss jets of the branches. The rule asks that `c` stay
strictly between zero and one near the origin of every admitted curve.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.Phantom

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Inference.Derivative.Continuous (Estimates)

variable {side : Side} {context : Ctx}

/-! ### The recognized site -/

/-- The two readings of a uniform draw as a real that the rule accepts. -/
inductive UniformRead where
  | real
  | nonnegative

/-- The draw at the newest binder, read as a real. -/
def UniformRead.value {context : Ctx} : UniformRead → ((context, 𝕀) ⊢ ℝ)
  | .real => ch% draw ⊢ toReal draw
  | .nonnegative => ch% draw ⊢ toReal (Phrase.widen (d := .unitInterval) (e := .nonneg) rfl draw)

/-- How the source return reads the comparison: as the condition of a choice
between two branches, or as the returned Boolean itself, which is the choice of
`true` below the boundary and `false` at or above it. -/
inductive PhantomForm : {ty : Ty} → (thenValue elseValue : context ⊢ ty) → Type where
  | choice {ty : Ty} {thenValue elseValue : context ⊢ ty} : PhantomForm thenValue elseValue
  | comparison : PhantomForm (.bool true) (.bool false)

/-- The source return of a form, at the comparison of the draw. -/
def PhantomForm.source {ty : Ty} {thenValue elseValue : context ⊢ ty} :
    PhantomForm thenValue elseValue → ((context, 𝕀) ⊢ 𝔹) → ((context, 𝕀) ⊢ ty)
  | .choice, condition =>
      ch% if condition then thenValue.weaken (.real .unitInterval)
        else elseValue.weaken (.real .unitInterval)
  | .comparison, condition => condition

/-- A comparison of the draw with a boundary, whose boundary and branches do
not read the draw. The equation rebuilds the source return. -/
structure PhantomSite {ty : Ty} (value : (context, 𝕀) ⊢ ty) where
  read : UniformRead
  boundary : context ⊢ ℝ
  thenValue : context ⊢ ty
  elseValue : context ⊢ ty
  form : PhantomForm thenValue elseValue
  reconstruct : form.source (.lt .all read.value (boundary.weaken (.real .unitInterval))) = value

namespace PhantomSite

/-- Erase the draw from the boundary and ValueMeasurable.both branches. -/
def fromParts? {ty : Ty} (read : UniformRead) (boundary : (context, 𝕀) ⊢ ℝ)
    (thenValue elseValue : (context, 𝕀) ⊢ ty) :
    Option (PhantomSite (.ite (.lt .all read.value boundary) thenValue elseValue)) :=
  match boundaryFound : PartialRenaming.dropHead? boundary, thenFound : PartialRenaming.dropHead? thenValue, elseFound : PartialRenaming.dropHead? elseValue with
  | some outsideBoundary, some outsideThen, some outsideElse =>
      some ⟨read, outsideBoundary, outsideThen, outsideElse, .choice, by
        show Phrase.ite (.lt .all read.value (outsideBoundary.weaken (.real .unitInterval)))
            (outsideThen.weaken (.real .unitInterval)) (outsideElse.weaken (.real .unitInterval)) =
          _
        simp only [Phrase.weaken]
        rw [PartialRenaming.weaken_of_dropHead? boundaryFound,
          PartialRenaming.weaken_of_dropHead? thenFound,
          PartialRenaming.weaken_of_dropHead? elseFound]⟩
  | _, _, _ => none

/-- Erase the draw from the boundary of a returned comparison. -/
def fromComparison? (read : UniformRead) (boundary : (context, 𝕀) ⊢ ℝ) :
    Option (PhantomSite (.lt .all read.value boundary)) :=
  match boundaryFound : PartialRenaming.dropHead? boundary with
  | some outsideBoundary =>
      some ⟨read, outsideBoundary, (ch% true), (ch% false), .comparison, by
        show Phrase.lt .all read.value (outsideBoundary.weaken (.real .unitInterval)) = _
        simp only [Phrase.weaken]
        rw [PartialRenaming.weaken_of_dropHead? boundaryFound]⟩
  | none => none

end PhantomSite

/-- Recognize a comparison of the newest draw with a boundary, chosen on or
returned. A boundary or branch that reads the draw, at any depth, fails the
erasure. -/
def phantomSite? {ty : Ty} (value : (context, 𝕀) ⊢ ty) : Option (PhantomSite value) :=
  match value with
  | .ite (.lt .all (.widen (e := .all) rfl (.var .head)) boundary) thenValue elseValue =>
      PhantomSite.fromParts? .real boundary thenValue elseValue
  | .ite (.lt .all (.widen (e := .all) rfl (.widen (e := .nonneg) rfl (.var .head))) boundary) thenValue
      elseValue => PhantomSite.fromParts? .nonnegative boundary thenValue elseValue
  | .lt .all (.widen (e := .all) rfl (.var .head)) boundary =>
      PhantomSite.fromComparison? .real boundary
  | .lt .all (.widen (e := .all) rfl (.widen (e := .nonneg) rfl (.var .head))) boundary =>
      PhantomSite.fromComparison? .nonnegative boundary
  | _ => none

/-! ### The dispatch -/

universe u v

/-- At a uniform draw bound into a return: the site's plan where the return
is recognized, and the ordinary plan otherwise. -/
def phantomOrAt {ty : Ty} (Motive : {grade : Grade} → Code context grade ty → Sort u)
    (onSite : {value : (context, 𝕀) ⊢ ty} →
      PhantomSite value →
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
    (onSite : {value : (context, 𝕀) ⊢ ty} →
      PhantomSite value →
      Motive (.bind (.prim .uniform .argsNil) (.ret value))) :
    {first : Ty} →
      {left right : Grade} →
      (source : Code context left first) →
      (continuation : Code (first :: context) right ty) →
      Motive (.bind source continuation) →
      Motive (.bind source continuation)
  | _, _, _, .prim .uniform .argsNil, .ret value => phantomOrAt Motive onSite value
  | _, _, _, _, _ => fun ordinary => ordinary

/-- Two dispatches are related wherever their site plans are related at every
site and their ordinary plans are. -/
theorem phantomOr_related {ty : Ty} {First : {grade : Grade} → Code context grade ty → Sort u}
    {Second : {grade : Grade} → Code context grade ty → Sort v}
    {onFirst : {value : (context, 𝕀) ⊢ ty} →
      PhantomSite value →
      First (.bind (.prim .uniform .argsNil) (.ret value))}
    {onSecond : {value : (context, 𝕀) ⊢ ty} →
      PhantomSite value →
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

/-- The draw's reading is pure. -/
theorem UniformRead.value_pure {context : Ctx} : (read : UniformRead) →
    Pure (read.value (context := context))
  | .real => rfl
  | .nonnegative => rfl

/-- A form's source return is pure wherever its comparison and ValueMeasurable.both branches
are. -/
theorem PhantomForm.source_pure {ty : Ty} {thenValue elseValue : context ⊢ ty}
    {condition : (context, 𝕀) ⊢ 𝔹} :
    (form : PhantomForm thenValue elseValue) →
      Pure condition →
      Pure (thenValue.weaken (.real .unitInterval)) →
      Pure (elseValue.weaken (.real .unitInterval)) →
      Pure (form.source condition)
  | .choice, compared, high, low => ValueMeasurable.both compared (ValueMeasurable.both high low)
  | .comparison, compared, _, _ => compared

namespace PhantomSite

/-- The source return is pure wherever the boundary and ValueMeasurable.both branches are. -/
theorem source_pure {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) : Pure value :=
  site.reconstruct ▸ site.form.source_pure
    (ValueMeasurable.both site.read.value_pure ((site.boundary.admitted_rename _).trans boundaryPure))
    ((site.thenValue.admitted_rename _).trans thenPure)
    ((site.elseValue.admitted_rename _).trans elsePure)

/-- The source: a uniform draw bound into the recognized return. -/
theorem interpretation {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) :
    FirstOrderInterpretation environment result (.bind (.prim .uniform .argsNil) (.ret value)) :=
  FirstOrderInterpretation.bind (a := (.real .unitInterval))
    (FirstOrderInterpretation.uniform (e := environment) (o := (.real .unitInterval)))
    (FirstOrderInterpretation.ret (value := value)
      (site.source_pure boundaryPure thenPure elsePure))

end PhantomSite

/-! ### The generated program -/

namespace Body

/-- The first half's weight jet: twice the boundary's jet. -/
def phantomThenWeight : (context, Dual.Core.Jet) ⊢ Dual.Core.Jet :=
  ch% boundary ⊢ ((2 : ℝ) * boundary.1, (2 : ℝ) * boundary.2)

/-- The second half's weight jet: twice the complement's jet. -/
def phantomElseWeight : (context, Dual.Core.Jet) ⊢ Dual.Core.Jet :=
  ch% boundary ⊢ ((2 : ℝ) * ((1 : ℝ) - boundary.1), -((2 : ℝ) * boundary.2))

/-- The return beneath the boundary's jet and the fair seed: the first branch
with its weight below one half, the second with its weight above. -/
def phantomReturn {ty : Ty} (thenValue elseValue : context ⊢ ty) :
    (context, Dual.Core.Jet, 𝕀) ⊢ (ty × Dual.Core.Jet) :=
  let outside : Renaming context ((.real .unitInterval) :: Dual.Core.Jet :: context) := fun index =>
    .tail (.tail index)
  ch% boundary, draw ⊢ if toReal draw < (1 / 2 : ℝ) then
    (thenValue.rename outside, Dual.Core.unary (fun _weight => phantomThenWeight) boundary)
  else (elseValue.rename outside, Dual.Core.unary (fun _weight => phantomElseWeight) boundary)

theorem phantomReturn_pure {ty : Ty} {thenValue elseValue : context ⊢ ty}
    (thenPure : Pure thenValue) (elsePure : Pure elseValue) :
    Pure (phantomReturn thenValue elseValue) :=
  ValueMeasurable.both rfl
    (ValueMeasurable.both (ValueMeasurable.both ((thenValue.admitted_rename _).trans thenPure)
        (Code.unary_pure rfl rfl rfl (Code.var_pure rfl _)))
      (ValueMeasurable.both ((elseValue.admitted_rename _).trans elsePure)
        (Code.unary_pure rfl rfl rfl (Code.var_pure rfl _))))

end Body

/-- The phantom beneath the boundary's dual: draw a fair seed, and return a
branch's dual with its weight jet. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Code.Generated.phantomDraw {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (thenValue elseValue : context ⊢ ty)
    (thenPure : Pure thenValue)
    (elsePure : Pure elseValue) :
    FirstOrderInterpretation
      (FirstOrderContext.cons Code.jetFirstOrder (Dual.Core.dual_firstOrderContext environment))
      (Code.ReadoutShape.point.output_firstOrder result)
      (.bind (.prim .uniform .argsNil)
        (.ret
          (Body.phantomReturn (Dual.Core.dualValue thenValue) (Dual.Core.dualValue elseValue)))) :=
  FirstOrderInterpretation.bind (a := (.real .unitInterval))
    (FirstOrderInterpretation.uniform (o := (.real .unitInterval)))
    (FirstOrderInterpretation.ret (value := _)
      (Body.phantomReturn_pure (Dual.Core.dualValue_pure thenPure) (Dual.Core.dualValue_pure elsePure)))

/-- The phantom: return the boundary's dual, draw a fair seed, and return a
branch's dual with its weight jet. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Code.Generated.phantom {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} (boundary : context ⊢ ℝ)
    (thenValue elseValue : context ⊢ ty)
    (boundaryPure : Pure boundary)
    (thenPure : Pure thenValue)
    (elsePure : Pure elseValue) :
    Code.Generated environment result where
  program :=
    ch% do
      let boundaryJet ← pure (Dual.Core.dualValue boundary)
      let draw ← uniform
      pure (Body.phantomReturn (Dual.Core.dualValue thenValue) (Dual.Core.dualValue elseValue))
  interpretation := FirstOrderInterpretation.bind (a := Code.jetFirstOrder)
    (FirstOrderInterpretation.ret (value := _) (Dual.Core.dualValue_pure boundaryPure))
    (Code.Generated.phantomDraw (environment := environment) (result := result) thenValue elseValue
      thenPure elsePure)

/-! ### Two-point integrals -/

/-- A uniform draw compared with a threshold in `[0, 1]` takes the first value
with the threshold's mass and the second with the rest. -/
private theorem uniform_threshold_integral (threshold first second : selection.Carrier)
    (nonnegative : le zero threshold) (atMostOne : le threshold one) :
    HasRealIntegral uniform01
      (fun point =>
        @ite selection.Carrier (lt point.val threshold) (Classical.propDecidable _) first second)
      (add (mul threshold first) (mul (sub one threshold) second)) := by
  classical
  let region := fun point : UnitInterval => lt point.val threshold
  have regionMeasurable : unitBorel.Measurable region :=
    unitInclusion_measurable (measurable_iio threshold)
  have integral := hasRealIntegral_ite_const uniform01 regionMeasurable _ _
    (uniform01_real_initial_finite nonnegative atMostOne)
    (uniform01_real_complement_finite nonnegative atMostOne) first second
  simpa only [region, NNReal.toReal] using integral

private theorem half_rat : (1 / 2 : Rat) = Rat.divInt 1 2 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_def]
  rfl

private theorem half_nonnegative : le zero (base.rat (1 / 2 : Rat)) := by
  change le zero (selection.ofRat (1 / 2 : Rat))
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 (1 / 2 : Rat)).mpr (by rw [half_rat]; decide +kernel)

private theorem half_atMostOne : le (base.rat (1 / 2 : Rat)) one := by
  change le (selection.ofRat (1 / 2 : Rat)) one
  rw [← ofRat_one]
  exact (ofRat_le_iff (1 / 2 : Rat) 1).mpr (by rw [half_rat]; decide +kernel)

private theorem half_complement : sub one (base.rat (1 / 2 : Rat)) = base.rat (1 / 2 : Rat) := by
  change sub one (selection.ofRat (1 / 2 : Rat)) = selection.ofRat (1 / 2 : Rat)
  have rational : (1 : Rat) - 1 / 2 = 1 / 2 := by
    rw [half_rat]
    decide +kernel
  rw [← ofRat_one, ← ofRat_sub, rational]

private theorem half_twice : mul (base.rat (1 / 2 : Rat)) (base.rat 2) = one := by
  change mul (selection.ofRat (1 / 2 : Rat)) (selection.ofRat 2) = one
  have rational : (1 / 2 : Rat) * 2 = 1 := by
    rw [half_rat]
    decide +kernel
  rw [← ofRat_mul, rational, ofRat_one]

private theorem halve_product (first second : selection.Carrier) :
    mul (base.rat (1 / 2 : Rat)) (mul first (mul (base.rat 2) second)) = mul second first := by
  rw [← mul_assoc first (base.rat 2) second, mul_comm first (base.rat 2),
    mul_assoc (base.rat 2) first second, ← mul_assoc, half_twice, one_mul, mul_comm first second]

/-- The fair seed's weighted readouts have the threshold mixture's means. -/
private theorem fair_estimates (primal tangent : UnitInterval → selection.Carrier)
    (boundary boundarySlope first firstSlope second secondSlope : selection.Carrier)
    (primalEqual : ∀ seed,
      primal seed =
        @ite selection.Carrier (lt seed.val (base.rat (1 / 2 : Rat))) (Classical.propDecidable _)
          (mul first (mul (base.rat 2) boundary))
          (mul second (mul (base.rat 2) (sub one boundary))))
    (tangentEqual : ∀ seed,
      tangent seed =
        @ite selection.Carrier (lt seed.val (base.rat (1 / 2 : Rat))) (Classical.propDecidable _)
          (add (mul firstSlope (mul (base.rat 2) boundary))
            (mul first (mul (base.rat 2) boundarySlope)))
          (add (mul secondSlope (mul (base.rat 2) (sub one boundary)))
            (mul second (neg (mul (base.rat 2) boundarySlope))))) :
    Estimates uniform01 primal tangent (add (mul boundary first) (mul (sub one boundary) second))
      (add (add (mul boundary firstSlope) (mul boundarySlope first))
        (add (mul (sub one boundary) secondSlope) (neg (mul boundarySlope second)))) := by
  classical
  have primalIntegral := uniform_threshold_integral (base.rat (1 / 2 : Rat))
    (mul first (mul (base.rat 2) boundary))
    (mul second (mul (base.rat 2) (sub one boundary))) half_nonnegative half_atMostOne
  rw [half_complement, halve_product, halve_product] at primalIntegral
  have tangentIntegral := uniform_threshold_integral (base.rat (1 / 2 : Rat))
    (add (mul firstSlope (mul (base.rat 2) boundary))
      (mul first (mul (base.rat 2) boundarySlope)))
    (add (mul secondSlope (mul (base.rat 2) (sub one boundary)))
      (mul second (neg (mul (base.rat 2) boundarySlope))))
    half_nonnegative half_atMostOne
  rw [half_complement, mul_add, mul_add, mul_neg second, mul_neg, halve_product, halve_product,
    halve_product, halve_product] at tangentIntegral
  exact ⟨primalIntegral.congr fun seed => (primalEqual seed).symm,
    tangentIntegral.congr fun seed => by simpa only [mul_neg] using (tangentEqual seed).symm⟩

/-! ### Reading the source and the generated program -/

/-- Both readings of the draw evaluate to the seed, so the source return is the
threshold's choice of branch. -/
theorem PhantomSite.value_eval {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (_environment : FirstOrderContext context) (_result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) (seed : UnitInterval)
    (input : Env base context) :
    value.eval base
        (site.source_pure boundaryPure thenPure elsePure)
        (seed, input) =
      @ite (ty.denote base) (lt seed.val (site.boundary.eval base boundaryPure input).val)
        (Classical.propDecidable _) (site.thenValue.eval base thenPure input)
        (site.elseValue.eval base elsePure input) := by
  classical
  have weakened {kind : Ty} (term : context ⊢ kind) (pure : Pure term)
      (weakPure : Pure (term.weaken (.real .unitInterval))) :
      (term.weaken (.real .unitInterval)).eval base weakPure (seed, input) = term.eval base pure input :=
    (congrFun (Phrase.eval_rename base term (Renaming.weaken (.real .unitInterval)) weakPure)
      (seed, input)).trans
      (congrArg (term.eval base pure)
        (Renaming.eval_tail (context := context) (bound := (.real .unitInterval)) base seed input))
  have readSeed (read : UniformRead) (pure : Pure (read.value (context := context))) :
      read.value.eval base pure (seed, input) = ⟨seed.val, trivial⟩ := by
    cases read
    · show Phrase.eval base (.widen (e := .all) rfl (.var .head) : (context, 𝕀) ⊢ ℝ) _ (seed, input) =
        ⟨seed.val, trivial⟩
      simp only [phrase_eval, Var.get, UnaryOp.eval] <;> rfl
    · show Phrase.eval base (.widen (e := .all) rfl (.widen (e := .nonneg) rfl (.var .head)) : (context, 𝕀) ⊢ ℝ) _
        (seed, input) = ⟨seed.val, trivial⟩
      simp only [phrase_eval, Var.get, UnaryOp.eval] <;> rfl
  obtain ⟨read, boundary, thenValue, elseValue, form, reconstruct⟩ := site
  cases form <;> cases reconstruct
  · simp only [PhantomForm.source, phrase_eval, BinaryOp.eval, readSeed,
      weakened boundary boundaryPure, weakened thenValue thenPure,
      weakened elseValue elsePure]
    by_cases selected : lt seed.val (boundary.eval base boundaryPure input).val
    · simp only [Dual.realLt_true selected, selected, ite_true]
    · simp only [Dual.realLt_false selected, selected, ite_false]
  · -- Boolean η: the returned comparison is its choice of `true` and `false`.
    simp only [PhantomForm.source, phrase_eval, BinaryOp.eval, readSeed,
      weakened boundary boundaryPure]
    by_cases selected : lt seed.val (boundary.eval base boundaryPure input).val
    · simp only [Dual.realLt_true selected, selected, ite_true, LiteralForm.denote]
    · simp only [Dual.realLt_false selected, selected, ite_false, LiteralForm.denote]

@[trust_claim] theorem PhantomSite.integral_iff {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    {grade : Grade} {draw : Code context grade (.real .unitInterval)}
    (reading : FirstOrderInterpretation environment result (.bind draw (.ret value)))
    (input : Env base context) {loss : ty.denote base → selection.Carrier}
    (measurable : MeasurableMap result.space borel loss) (answer : selection.Carrier) :
    HasRealIntegral (reading.kernel input) loss answer ↔
      HasRealIntegral ((reading.source (a := .real .unitInterval)).kernel input)
        (fun seed => @ite selection.Carrier (lt seed.val (site.boundary.eval base boundaryPure input).val)
          (Classical.propDecidable _) (loss (site.thenValue.eval base thenPure input))
          (loss (site.elseValue.eval base elsePure input))) answer := by
  let pure := (site.source_pure boundaryPure thenPure elsePure)
  rw [bind_return_apply (.real .unitInterval) value pure reading input,
    Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _ _ _ measurable]
  have evaluate (seed : UnitInterval) :
      loss (value.eval base pure (seed, input)) =
        @ite selection.Carrier (lt seed.val (site.boundary.eval base boundaryPure input).val)
          (Classical.propDecidable _) (loss (site.thenValue.eval base thenPure input))
          (loss (site.elseValue.eval base elsePure input)) := by
    rw [site.value_eval environment result boundaryPure thenPure elsePure seed input]
    split <;> rfl
  exact ⟨fun law => law.congr evaluate, fun law => law.congr fun seed => (evaluate seed).symm⟩

open Probability.Inference.Derivative.Continuous.Threshold (mixedMean) in
@[trust_claim] theorem PhantomSite.integral_add_atom {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    {grade : Grade} {draw : Code context grade (.real .unitInterval)}
    (reading : FirstOrderInterpretation environment result (.bind draw (.ret value)))
    (input : Env base context) {measure : Measure unitBorel} (finite : Measure.IsFinite measure)
    (atom : UnitInterval) (weight : NNReal)
    (drawLaw : (reading.source (a := .real .unitInterval)).kernel input =
      Measure.add measure (Measure.smul (ENNReal.finite weight) (Measure.dirac unitBorel atom)))
    {loss : ty.denote base → selection.Carrier} (measurable : MeasurableMap result.space borel loss) :
    HasRealIntegral (reading.kernel input) loss
      (mixedMean measure unitInclusion atom weight
        (fun _ => loss (site.thenValue.eval base thenPure input))
        (fun _ => loss (site.elseValue.eval base elsePure input))
        (site.boundary.eval base boundaryPure input).val) := by
  apply (site.integral_iff environment result boundaryPure thenPure elsePure reading input measurable _).2
  rw [drawLaw]
  exact Probability.Inference.Derivative.Continuous.Threshold.integral_add_atom
    finite unitInclusion_measurable atom weight
    (fun _ => loss (site.thenValue.eval base thenPure input))
    (fun _ => loss (site.elseValue.eval base elsePure input))
    (site.boundary.eval base boundaryPure input).val

/-- Wherever the boundary lies in `[0, 1]`, the source's loss mean is the
threshold mixture of the branches' losses. -/
private theorem source_integral {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    (data : LossData context result) (input : Env base context)
    (nonnegative : le zero (site.boundary.eval base boundaryPure input).val)
    (atMostOne : le (site.boundary.eval base boundaryPure input).val one) :
    HasRealIntegral
      ((site.interpretation environment result boundaryPure thenPure elsePure).kernel
        input)
      (data.value input)
      (add
        (mul (site.boundary.eval base boundaryPure input).val
          (data.value input (site.thenValue.eval base thenPure input)))
        (mul (sub one (site.boundary.eval base boundaryPure input).val)
          (data.value input (site.elseValue.eval base elsePure input)))) := by
  apply (site.integral_iff environment result boundaryPure thenPure elsePure _ input
    (data.value_measurable input) _).2
  erw [FirstOrderInterpretation.kernel_uniform_apply]
  exact uniform_threshold_integral _ _ _ nonnegative atMostOne

private theorem outside_eval (seed : UnitInterval) (jet : Dual.Core.Jet.denote base)
    (input : Env base context) :
    Renaming.eval base
        (fun index =>
          Var.tail (other := (.real .unitInterval)) (Var.tail (other := Dual.Core.Jet) index))
        (seed, jet, input) = input := by
  apply Env.ext
  intro ty index
  simp only [Renaming.eval, Var.get_tabulate, Var.get]

/-- The generated return is the seed's choice of branch with its weight jet. -/
theorem phantomReturn_eval {ty : Ty} (thenValue elseValue : context ⊢ ty)
    (thenPure : Pure thenValue) (elsePure : Pure elseValue)
    (pure : Pure (Body.phantomReturn thenValue elseValue)) (seed : UnitInterval)
    (jet : Dual.Core.Jet.denote base) (input : Env base context) :
    (Body.phantomReturn thenValue elseValue).eval base pure (seed, jet, input) =
      @ite (ty.denote base × Dual.Core.Jet.denote base) (lt seed.val (base.rat (1 / 2 : Rat)))
        (Classical.propDecidable _)
        (thenValue.eval base thenPure input,
          Dual.embedJet (mul (base.rat 2) jet.1.val, mul (base.rat 2) jet.2.val))
        (elseValue.eval base elsePure input,
          Dual.embedJet
            (mul (base.rat 2) (sub (base.rat 1) jet.1.val), neg (mul (base.rat 2) jet.2.val))) := by
  classical
  simp only [Body.phantomReturn, phrase_eval, Phrase.eval_rename, JDen.comap, outside_eval,
    Dual.Core.unary, Body.phantomThenWeight, Body.phantomElseWeight, BinaryOp.eval, UnaryOp.eval, Var.get,
    LiteralForm.denote, Dual.embedJet]
  by_cases selected : lt seed.val (base.rat (1 / 2 : Rat))
  · simp only [base] at selected
    simp only [base, boolIndicator, selected, decide_true, ite_true]
  · simp only [base] at selected
    simp only [base, boolIndicator, selected, decide_false, ite_false]

/-- The generated law is the fair seed pushed through the return, at the
boundary's jet. -/
theorem _root_.RePPL.Inference.ADEV.Code.Generated.phantom_kernel {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} (boundary : context ⊢ ℝ)
    (thenValue elseValue : context ⊢ ty)
    (boundaryPure : Pure boundary)
    (thenPure : Pure thenValue)
    (elsePure : Pure elseValue)
    (input : Env base (Dual.Core.dualCtx context)) :
    let returned :=
      Body.phantomReturn (Dual.Core.dualValue thenValue) (Dual.Core.dualValue elseValue)
    let pure := Body.phantomReturn_pure (Dual.Core.dualValue_pure thenPure) (Dual.Core.dualValue_pure elsePure)
    let captured := ((Dual.Core.dualValue boundary).eval base (Dual.Core.dualValue_pure boundaryPure) input, input)
    (((Code.Generated.phantom (environment := environment) (result := result) boundary thenValue
          elseValue boundaryPure thenPure elsePure).interpretation).kernel
        input) =
      uniform01.map (fun seed => returned.eval base pure (seed, captured))
        (MeasurableMap.comp
          (Evidence.valueMeasurable
            (FirstOrderContext.cons (.real .unitInterval)
              (FirstOrderContext.cons Code.jetFirstOrder
                (Dual.Core.dual_firstOrderContext environment)))
            (.product (Dual.Core.dual_firstOrder result) Code.jetFirstOrder) returned pure)
          (Space.pair_measurable (MeasurableMap.identity unitBorel)
            (MeasurableMap.constant unitBorel
              (FirstOrderContext.cons Code.jetFirstOrder
                (Dual.Core.dual_firstOrderContext environment)).space
              captured))) := by
  dsimp only
  erw [FirstOrderInterpretation.kernel_ret_bind Code.jetFirstOrder (Dual.Core.dualValue_pure boundaryPure),
    bind_return_apply (.real .unitInterval) _
      (Body.phantomReturn_pure (Dual.Core.dualValue_pure thenPure) (Dual.Core.dualValue_pure elsePure))]
  erw [FirstOrderInterpretation.kernel_uniform_apply]
  rfl
  all_goals
    exact Code.Generated.phantomDraw (environment := environment) (result := result) thenValue
      elseValue thenPure elsePure

/-- The generated law estimates the weighted readouts of any loss with the
threshold mixture's value and its derivative, including the boundary term. -/
theorem _root_.RePPL.Inference.ADEV.Code.Generated.phantom_estimates {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} (boundary : context ⊢ ℝ)
    (thenValue elseValue : context ⊢ ty)
    (boundaryPure : Pure boundary)
    (thenPure : Pure thenValue)
    (elsePure : Pure elseValue)
    (data : LossData context result) (input : Env base (Dual.Core.dualCtx context)) :
    let boundaryJet := (Dual.Core.dualValue boundary).eval base (Dual.Core.dualValue_pure boundaryPure) input
    let firstJet :=
      data.dual input ((Dual.Core.dualValue thenValue).eval base (Dual.Core.dualValue_pure thenPure) input)
    let secondJet :=
      data.dual input ((Dual.Core.dualValue elseValue).eval base (Dual.Core.dualValue_pure elsePure) input)
    Estimates
      (((Code.Generated.phantom (environment := environment) (result := result) boundary thenValue
          elseValue boundaryPure thenPure elsePure).interpretation).kernel
        input)
      (data.primalReadout input) (data.tangentReadout input)
      (add (mul boundaryJet.1.val firstJet.1) (mul (sub one boundaryJet.1.val) secondJet.1))
      (add (add (mul boundaryJet.1.val firstJet.2) (mul boundaryJet.2.val firstJet.1))
        (add (mul (sub one boundaryJet.1.val) secondJet.2)
          (neg (mul boundaryJet.2.val secondJet.1)))) := by
  classical
  dsimp only
  rw [Code.Generated.phantom_kernel (environment := environment) (result := result)]
  erw [Estimates.map_iff _ _ _ (data.primalReadout_measurable input)
      (data.tangentReadout_measurable input)]
  have literalOne : base.rat 1 = one := ofRat_one
  apply fair_estimates _ _
    ((Dual.Core.dualValue boundary).eval base (Dual.Core.dualValue_pure boundaryPure) input).1.val
    ((Dual.Core.dualValue boundary).eval base (Dual.Core.dualValue_pure boundaryPure) input).2.val
    (data.dual input ((Dual.Core.dualValue thenValue).eval base (Dual.Core.dualValue_pure thenPure) input)).1
    (data.dual input ((Dual.Core.dualValue thenValue).eval base (Dual.Core.dualValue_pure thenPure) input)).2
    (data.dual input ((Dual.Core.dualValue elseValue).eval base (Dual.Core.dualValue_pure elsePure) input)).1
    (data.dual input ((Dual.Core.dualValue elseValue).eval base (Dual.Core.dualValue_pure elsePure) input)).2
  · intro seed
    rw [phantomReturn_eval _ _ (Dual.Core.dualValue_pure thenPure) (Dual.Core.dualValue_pure elsePure)]
    by_cases selected : lt seed.val (base.rat (1 / 2 : Rat))
    · simp only [selected, ite_true, LossData.primalReadout, Dual.embedJet]
    · simp only [selected, ite_false, LossData.primalReadout, literalOne, Dual.embedJet]
  · intro seed
    rw [phantomReturn_eval _ _ (Dual.Core.dualValue_pure thenPure) (Dual.Core.dualValue_pure elsePure)]
    by_cases selected : lt seed.val (base.rat (1 / 2 : Rat))
    · simp only [selected, ite_true, LossData.tangentReadout, Dual.embedJet]
    · simp only [selected, ite_false, LossData.tangentReadout, literalOne, Dual.embedJet]

/-! ### The rule -/

/-- The rule's premise along each admitted curve: the boundary and both
branches are admissible at the origin, and the boundary lies strictly between
zero and one near it. -/
def PhantomAdmissible {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (_environment : FirstOrderContext context) (_result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    (curve : selection.Carrier → Env base context) : Prop :=
  Dual.Admissibility.Admissible side site.boundary boundaryPure (curve zero) ∧
    Dual.Admissibility.Admissible side site.thenValue thenPure (curve zero) ∧
    Dual.Admissibility.Admissible side site.elseValue elsePure (curve zero) ∧
    NearZeroOn side fun step =>
      lt zero (site.boundary.eval base boundaryPure (curve step)).val ∧
        lt (site.boundary.eval base boundaryPure (curve step)).val one

/-- The phantom is sound wherever its boundary stays strictly inside the unit
interval near the origin of every admitted curve. Near zero the source's loss
mean is `c·L(a) + (1 - c)·L(b)`, whose derivative at zero the boundary's and
branches' jets give by the product rule, and the fair seed's weighted readouts
have exactly that value and slope as their means. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.Sound.phantom {ty : Ty}
    {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value) (environment : FirstOrderContext context)
    (result : FirstOrder ty)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    (loss : Loss context result side)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      PhantomAdmissible (side := side) site environment result boundaryPure thenPure
        elsePure curve) :
    Sound (site.interpretation environment result boundaryPure thenPure elsePure)
      (Code.Generated.phantom (environment := environment) (result := result) site.boundary
        site.thenValue site.elseValue boundaryPure thenPure elsePure)
      loss := by
  intro curve dualInput related inside
  obtain ⟨boundaryAdmissible, thenAdmissible, elseAdmissible, interior⟩ :=
    admissible curve dualInput related inside
  let boundary := fun step => (site.boundary.eval base boundaryPure (curve step)).val
  let first := fun step =>
    loss.value (curve step) (site.thenValue.eval base thenPure (curve step))
  let second := fun step =>
    loss.value (curve step) (site.elseValue.eval base elsePure (curve step))
  let boundaryJet :=
    (Dual.Core.dualValue site.boundary).eval base (Dual.Core.dualValue_pure boundaryPure) dualInput
  let firstJet := loss.dual dualInput
    ((Dual.Core.dualValue site.thenValue).eval base (Dual.Core.dualValue_pure thenPure) dualInput)
  let secondJet := loss.dual dualInput
    ((Dual.Core.dualValue site.elseValue).eval base (Dual.Core.dualValue_pure elsePure) dualInput)
  have boundaryRelated := Dual.Relation.RelatedReal.all_iff_scalar.mp
    (Dual.dualValue_related site.boundary boundaryPure related boundaryAdmissible)
  have firstRelated := loss.related curve dualInput related inside _ _
    (Dual.dualValue_related site.thenValue thenPure related thenAdmissible)
  have secondRelated := loss.related curve dualInput related inside _ _
    (Dual.dualValue_related site.elseValue elsePure related elseAdmissible)
  change boundary zero = boundaryJet.1.val ∧ HasDerivativeOn side boundary zero boundaryJet.2.val
    at boundaryRelated
  change first zero = firstJet.1 ∧ HasDerivativeOn side first zero firstJet.2 at firstRelated
  change second zero = secondJet.1 ∧ HasDerivativeOn side second zero secondJet.2
    at secondRelated
  let objective := fun step =>
    add (mul (boundary step) (first step)) (mul (sub one (boundary step)) (second step))
  let slope := add (add (mul boundaryJet.1.val firstJet.2) (mul boundaryJet.2.val firstJet.1))
    (add (mul (sub one boundaryJet.1.val) secondJet.2) (neg (mul boundaryJet.2.val secondJet.1)))
  have complementDerivative :=
    hasDerivativeOn_sub (hasDerivativeOn_const one zero (side := side)) boundaryRelated.2
  rw [zero_sub] at complementDerivative
  have derivative := hasDerivativeOn_add (hasDerivativeOn_mul boundaryRelated.2 firstRelated.2)
    (hasDerivativeOn_mul complementDerivative secondRelated.2)
  rw [boundaryRelated.1, firstRelated.1, secondRelated.1, neg_mul] at derivative
  have slopeEqual : add (add (mul boundaryJet.2.val firstJet.1) (mul boundaryJet.1.val firstJet.2))
        (add (neg (mul boundaryJet.2.val secondJet.1))
          (mul (sub one boundaryJet.1.val) secondJet.2)) = slope := by
    dsimp only [slope]
    rw [add_comm (mul boundaryJet.2.val firstJet.1),
      add_comm (neg (mul boundaryJet.2.val secondJet.1))]
  rw [slopeEqual] at derivative
  have atZero : objective zero =
      add (mul boundaryJet.1.val firstJet.1) (mul (sub one boundaryJet.1.val) secondJet.1) := by
    change add (mul (boundary zero) (first zero)) (mul (sub one (boundary zero)) (second zero)) = _
    rw [boundaryRelated.1, firstRelated.1, secondRelated.1]
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · exact interior.mono fun step bounds =>
      source_integral site environment result boundaryPure thenPure elsePure
        loss.toLossData (curve step) (le_of_lt bounds.1) (le_of_lt bounds.2)
  · rw [atZero]
    exact Code.Generated.phantom_estimates (environment := environment) (result := result)
      site.boundary site.thenValue site.elseValue boundaryPure thenPure
      elsePure loss.toLossData dualInput

/-- The phantom derivative rule at a recognized uniform-comparison site: from
purity of the boundary and branches and `PhantomAdmissible` along related
curves, deliver the built bind directly. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Plan.phantomDeriv {ty : Ty}
    {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (loss : Loss context result side)
    (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    (admissible : AlongRelated (side := side) context loss.domain fun curve _ =>
      PhantomAdmissible (side := side) site environment result boundaryPure thenPure
        elsePure curve) :
    Plan.Built environment result (.bind (.prim .uniform .argsNil) (.ret value)) loss :=
  ⟨site.interpretation environment result boundaryPure thenPure elsePure,
    Code.Generated.phantom site.boundary site.thenValue site.elseValue boundaryPure thenPure
      elsePure,
    Rules.Sound.phantom site environment result boundaryPure thenPure elsePure loss
      admissible⟩

section Law

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad

/-- The law-level phantom generated program at arbitrary QBS `context` and
arbitrary result type `ty`. -/
@[trust_claim] def _root_.RePPL.Inference.ADEV.Code.GeneratedAt.phantom {ty : Ty}
    (boundary : context ⊢ ℝ) (thenValue elseValue : context ⊢ ty)
    (boundaryPure : Pure boundary) (thenPure : Pure thenValue) (elsePure : Pure elseValue) :
    Code.GeneratedAt context ty where
  program :=
    ch% do
      let boundaryJet ← pure (Dual.Core.dualValue boundary)
      let draw ← uniform
      pure (Body.phantomReturn (Dual.Core.dualValue thenValue) (Dual.Core.dualValue elseValue))
  safe := Safe.Meaning.bind_safe _ _
    (Safe.ret (Safe.of_pure (Dual.Core.dualValue_pure boundaryPure) Measure.Set.univ))
    (Safe.Meaning.bind_safe _ _ (Safe.prim .uniform Safe.argsNil)
      (Safe.ret (Safe.of_pure
        (Body.phantomReturn_pure (Dual.Core.dualValue_pure thenPure)
          (Dual.Core.dualValue_pure elsePure))
        Measure.Set.univ)))

theorem PhantomSite.safe {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) :
    Safe (.bind (.prim .uniform .argsNil) (.ret value)) Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ (Safe.prim .uniform Safe.argsNil)
    (Safe.ret (Safe.of_pure (site.source_pure boundaryPure thenPure elsePure) Measure.Set.univ))

private theorem PhantomSite.value_meaning {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (boundaryPure : Pure site.boundary)
    (thenPure : Pure site.thenValue) (elsePure : Pure site.elseValue)
    (safe : Safe value Measure.Set.univ) (seed : UnitInterval)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning value safe (seed, input) =
      @ite (space ty).Carrier
        (lt seed.val
          (Safe.Meaning.meaning site.boundary (Safe.of_pure boundaryPure Measure.Set.univ) input).val)
        (Classical.propDecidable _)
        (Safe.Meaning.meaning site.thenValue (Safe.of_pure thenPure Measure.Set.univ) input)
        (Safe.Meaning.meaning site.elseValue (Safe.of_pure elsePure Measure.Set.univ) input) := by
  classical
  have readSeed (read : UniformRead) (rSafe : Safe (read.value (context := context)) Measure.Set.univ) :
      Safe.Meaning.meaning read.value rSafe (seed, input) = ⟨seed.val, trivial⟩ := by
    cases read with
    | real =>
        refine (Safe.Values.unary_apply _ _ rSafe (Safe.var .head) (seed, input)).trans ?_
        rw [Safe.Values.var_apply (context := .real .unitInterval :: context) .head _ (seed, input)]
        rfl
    | nonnegative =>
        have w1 : Safe (Phrase.widen (d := .unitInterval) (e := .nonneg) rfl (.var .head) :
            Val (.real .unitInterval :: context) (.real .nonneg)) Measure.Set.univ :=
          Safe.unary (.widen rfl) (Safe.var .head)
        refine (Safe.Values.unary_apply _ _ rSafe w1 (seed, input)).trans ?_
        rw [Safe.Values.unary_apply _ _ w1 (Safe.var .head) (seed, input),
          Safe.Values.var_apply (context := .real .unitInterval :: context) .head _ (seed, input)]
        rfl
  obtain ⟨read, boundary, thenValue, elseValue, form, reconstruct⟩ := site
  have bSafe := Safe.of_pure boundaryPure Measure.Set.univ
  have tSafe := Safe.of_pure thenPure Measure.Set.univ
  have eSafe := Safe.of_pure elsePure Measure.Set.univ
  cases form <;> cases reconstruct
  · dsimp only [PhantomForm.source] at safe ⊢
    have condSafe : Safe (.lt .all read.value (boundary.weaken (.real .unitInterval)))
        Measure.Set.univ :=
      Safe.binary (.lt .all) (Safe.of_pure read.value_pure Measure.Set.univ) (Safe.rename _ _ bSafe)
    rw [Safe.Values.ite_apply _ _ _ safe condSafe (Safe.rename _ _ tSafe) (Safe.rename _ _ eSafe)
        (seed, input),
      Safe.Values.binary_apply _ _ _ condSafe (Safe.of_pure read.value_pure Measure.Set.univ)
        (Safe.rename _ _ bSafe) (seed, input),
      readSeed read _,
      Safe.Meaning.weaken (bound := .real .unitInterval) boundary bSafe _ seed input,
      Safe.Meaning.weaken (bound := .real .unitInterval) thenValue tSafe _ seed input,
      Safe.Meaning.weaken (bound := .real .unitInterval) elseValue eSafe _ seed input]
    change (bif boolIndicator (fun a => lt a (Safe.Meaning.meaning boundary bSafe input).val)
        seed.val then _ else _) = _
    by_cases selected : lt seed.val (Safe.Meaning.meaning boundary bSafe input).val
    · simp only [boolIndicator, selected, decide_true, Bool.cond_true, ite_true]
    · simp only [boolIndicator, selected, decide_false, Bool.cond_false, ite_false]
  · dsimp only [PhantomForm.source] at safe ⊢
    rw [Safe.Values.binary_apply _ _ _ safe (Safe.of_pure read.value_pure Measure.Set.univ)
        (Safe.rename _ _ bSafe) (seed, input),
      readSeed read _,
      Safe.Meaning.weaken (bound := .real .unitInterval) boundary bSafe _ seed input]
    by_cases selected : lt seed.val (Safe.Meaning.meaning boundary bSafe input).val
    · change boolIndicator _ _ = _
      simp only [boolIndicator, selected, decide_true, ite_true]
      exact (Safe.Rules.literal_apply .bool true _ input).symm
    · change boolIndicator _ _ = _
      simp only [boolIndicator, selected, decide_false, ite_false]
      exact (Safe.Rules.literal_apply .bool false _ input).symm

private theorem phantomThenWeight_meaning {ctx : Ctx}
    (safe : Safe (Body.phantomThenWeight (context := ctx)) Measure.Set.univ)
    (jet : Dual.Core.Jet.denote base) (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning (Body.phantomThenWeight (context := ctx)) safe (jet, input) =
      Dual.embedJet (mul (base.rat 2) jet.1.val, mul (base.rat 2) jet.2.val) := by
  let closed := Body.phantomThenWeight (context := [])
  have closedPure : Pure closed := by unfold closed Body.phantomThenWeight; rfl
  have closedSafe : Safe closed Measure.Set.univ := Safe.of_pure closedPure Measure.Set.univ
  let ren : Renaming [Dual.Core.Jet] (Dual.Core.Jet :: ctx) :=
    fun {_} boundVar => match boundVar with | .head => .head
  have atClosed : Safe.Meaning.meaning (Body.phantomThenWeight (context := ctx)) safe (jet, input) =
      Safe.Meaning.meaning closed closedSafe (jet, ()) :=
    Safe.Meaning.rename_at closed closedSafe ren safe (jet, input) (jet, ()) fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail rest => nomatch rest
  rw [atClosed]
  have rel := Safe.Relation.meaning_related closed closedPure closedSafe (jet, ()) (jet, ())
    ⟨⟨rfl, rfl⟩, trivial⟩
  have evalEq : closed.eval base closedPure (jet, ()) =
      Dual.embedJet (mul (base.rat 2) jet.1.val, mul (base.rat 2) jet.2.val) := by
    simp only [closed, Body.phantomThenWeight, phrase_eval, BinaryOp.eval, Var.get,
      LiteralForm.denote, Dual.embedJet]
    rfl
  exact (Prod.ext rel.1 rel.2).trans evalEq

private theorem phantomElseWeight_meaning {ctx : Ctx}
    (safe : Safe (Body.phantomElseWeight (context := ctx)) Measure.Set.univ)
    (jet : Dual.Core.Jet.denote base) (input : (environment ctx).Carrier) :
    Safe.Meaning.meaning (Body.phantomElseWeight (context := ctx)) safe (jet, input) =
      Dual.embedJet
        (mul (base.rat 2) (sub (base.rat 1) jet.1.val), neg (mul (base.rat 2) jet.2.val)) := by
  let closed := Body.phantomElseWeight (context := [])
  have closedPure : Pure closed := by unfold closed Body.phantomElseWeight; rfl
  have closedSafe : Safe closed Measure.Set.univ := Safe.of_pure closedPure Measure.Set.univ
  let ren : Renaming [Dual.Core.Jet] (Dual.Core.Jet :: ctx) :=
    fun {_} boundVar => match boundVar with | .head => .head
  have atClosed : Safe.Meaning.meaning (Body.phantomElseWeight (context := ctx)) safe (jet, input) =
      Safe.Meaning.meaning closed closedSafe (jet, ()) :=
    Safe.Meaning.rename_at closed closedSafe ren safe (jet, input) (jet, ()) fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail rest => nomatch rest
  rw [atClosed]
  have rel := Safe.Relation.meaning_related closed closedPure closedSafe (jet, ()) (jet, ())
    ⟨⟨rfl, rfl⟩, trivial⟩
  have evalEq : closed.eval base closedPure (jet, ()) =
      Dual.embedJet
        (mul (base.rat 2) (sub (base.rat 1) jet.1.val), neg (mul (base.rat 2) jet.2.val)) := by
    simp only [closed, Body.phantomElseWeight, phrase_eval, BinaryOp.eval, UnaryOp.eval, Var.get,
      LiteralForm.denote, Dual.embedJet]
    rfl
  exact (Prod.ext rel.1 rel.2).trans evalEq

private theorem phantomReturn_meaning {ty : Ty} (thenValue elseValue : context ⊢ ty)
    (thenPure : Pure thenValue) (elsePure : Pure elseValue)
    (safe : Safe (Body.phantomReturn thenValue elseValue) Measure.Set.univ)
    (seed : UnitInterval) (jet : Dual.Core.Jet.denote base)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Body.phantomReturn thenValue elseValue) safe (seed, jet, input) =
      @ite ((space ty).Carrier × Dual.Core.Jet.denote base)
        (lt seed.val (base.rat (1 / 2 : Rat))) (Classical.propDecidable _)
        (Safe.Meaning.meaning thenValue (Safe.of_pure thenPure Measure.Set.univ) input,
          Dual.embedJet (mul (base.rat 2) jet.1.val, mul (base.rat 2) jet.2.val))
        (Safe.Meaning.meaning elseValue (Safe.of_pure elsePure Measure.Set.univ) input,
          Dual.embedJet
            (mul (base.rat 2) (sub (base.rat 1) jet.1.val), neg (mul (base.rat 2) jet.2.val))) := by
  classical
  let outside : Renaming context ((.real .unitInterval) :: Dual.Core.Jet :: context) :=
    fun index => .tail (.tail index)
  have tSafe := Safe.of_pure thenPure Measure.Set.univ
  have eSafe := Safe.of_pure elsePure Measure.Set.univ
  have condSafe : Safe (Phrase.lt .all (Phrase.widen (e := .all) rfl (Phrase.var .head))
      (Phrase.literal (.real .all) ⟨1 / 2, rfl⟩) :
      Val (.real .unitInterval :: Dual.Core.Jet :: context) .bool) Measure.Set.univ :=
    Safe.of_pure rfl Measure.Set.univ
  have thenWPure : Pure (Body.phantomThenWeight
      (context := .real .unitInterval :: Dual.Core.Jet :: context)) := by
    unfold Body.phantomThenWeight; rfl
  have elseWPure : Pure (Body.phantomElseWeight
      (context := .real .unitInterval :: Dual.Core.Jet :: context)) := by
    unfold Body.phantomElseWeight; rfl
  have thenWSafe := Safe.of_pure thenWPure Measure.Set.univ
  have elseWSafe := Safe.of_pure elseWPure Measure.Set.univ
  have thenW := Code.GeneratedAt.unary_safe thenWSafe (Safe.var (.tail .head))
  have elseW := Code.GeneratedAt.unary_safe elseWSafe (Safe.var (.tail .head))
  unfold Body.phantomReturn
  rw [Safe.Values.ite_apply _ _ _ safe condSafe
      (Safe.pair (Safe.rename thenValue outside tSafe) thenW)
      (Safe.pair (Safe.rename elseValue outside eSafe) elseW) (seed, jet, input),
    Safe.Rules.pair_apply _ _ _ (Safe.rename thenValue outside tSafe) thenW (seed, jet, input),
    Safe.Rules.pair_apply _ _ _ (Safe.rename elseValue outside eSafe) elseW (seed, jet, input),
    Safe.Meaning.rename_at thenValue tSafe outside _ (seed, jet, input) input (fun _ => rfl),
    Safe.Meaning.rename_at elseValue eSafe outside _ (seed, jet, input) input (fun _ => rfl),
    Safe.Values.app_apply _ _ thenW (Safe.lam thenWSafe) (Safe.var (.tail .head)) (seed, jet, input),
    Safe.Values.lam_apply (context := .real .unitInterval :: Dual.Core.Jet :: context)
      Body.phantomThenWeight (Safe.lam thenWSafe) thenWSafe (seed, jet, input),
    Safe.Values.var_apply (context := .real .unitInterval :: Dual.Core.Jet :: context)
      (.tail .head) _ (seed, jet, input),
    Safe.Values.app_apply _ _ elseW (Safe.lam elseWSafe) (Safe.var (.tail .head)) (seed, jet, input),
    Safe.Values.lam_apply (context := .real .unitInterval :: Dual.Core.Jet :: context)
      Body.phantomElseWeight (Safe.lam elseWSafe) elseWSafe (seed, jet, input),
    Safe.Values.var_apply (context := .real .unitInterval :: Dual.Core.Jet :: context)
      (.tail .head) _ (seed, jet, input)]
  erw [phantomThenWeight_meaning thenWSafe jet (seed, jet, input),
    phantomElseWeight_meaning elseWSafe jet (seed, jet, input)]
  have condEq : Safe.Meaning.meaning
        (Phrase.lt .all (Phrase.widen (e := .all) rfl (Phrase.var .head))
          (Phrase.literal (.real .all) ⟨1 / 2, rfl⟩) :
          Val (.real .unitInterval :: Dual.Core.Jet :: context) .bool)
        condSafe (seed, jet, input) =
      boolIndicator (fun x => lt x (base.rat (1 / 2 : Rat))) seed.val := by
    have wSafe : Safe (Phrase.widen (d := .unitInterval) (e := .all) (Domain.le_all .unitInterval)
        (Phrase.var .head) : Val (.real .unitInterval :: Dual.Core.Jet :: context) (.real .all))
        Measure.Set.univ :=
      Safe.unary (.widen (d := .unitInterval) (e := .all) (Domain.le_all .unitInterval))
        (Safe.var .head)
    rw [Safe.Values.binary_apply _ _ _ condSafe wSafe (Safe.literal _ _) (seed, jet, input),
      Safe.Values.unary_apply _ _ wSafe (Safe.var .head) (seed, jet, input),
      Safe.Values.var_apply (context := .real .unitInterval :: Dual.Core.Jet :: context)
        .head (Safe.var .head) (seed, jet, input),
      Safe.Rules.literal_apply]
    rfl
  rw [condEq]
  by_cases selected : lt seed.val (base.rat (1 / 2 : Rat))
  · simp only [boolIndicator, selected, decide_true, Bool.cond_true, ite_true]
  · simp only [boolIndicator, selected, decide_false, Bool.cond_false, ite_false]

/-- Law-level phantom admissibility along a curve: boundary and branches are
admissible at the origin and the boundary lies strictly inside `(0, 1)` near it. -/
def PhantomAdmissibleAt {ty : Ty} {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    (curve : selection.Carrier → (environment context).Carrier) : Prop :=
  Rules.AdmissibleAt side site.boundary boundaryPure (curve zero) ∧
    Rules.AdmissibleAt side site.thenValue thenPure (curve zero) ∧
    Rules.AdmissibleAt side site.elseValue elsePure (curve zero) ∧
    NearZeroOn side fun step =>
      lt zero (Safe.Meaning.meaning site.boundary
          (Safe.of_pure boundaryPure Measure.Set.univ) (curve step)).val ∧
        lt (Safe.Meaning.meaning site.boundary
          (Safe.of_pure boundaryPure Measure.Set.univ) (curve step)).val one

/-- Law-level phantom soundness at arbitrary QBS `context` and result type
`ty`. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.SoundAt.phantom {ty : Ty}
    {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) (loss : LossAt context ty side)
    (admissible : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      PhantomAdmissibleAt (side := side) site boundaryPure thenPure elsePure curve) :
    Rules.SoundAt (site.safe boundaryPure thenPure elsePure)
      (Code.GeneratedAt.phantom site.boundary site.thenValue site.elseValue boundaryPure thenPure
        elsePure)
      loss := by
  classical
  intro curve dualInput related inside
  obtain ⟨boundaryAdmissible, thenAdmissible, elseAdmissible, interior⟩ :=
    admissible curve dualInput related inside
  have bSafe := Safe.of_pure boundaryPure Measure.Set.univ
  have tSafe := Safe.of_pure thenPure Measure.Set.univ
  have eSafe := Safe.of_pure elsePure Measure.Set.univ
  have bdSafe := Safe.of_pure (Dual.Core.dualValue_pure boundaryPure) Measure.Set.univ
  have tdSafe := Safe.of_pure (Dual.Core.dualValue_pure thenPure) Measure.Set.univ
  have edSafe := Safe.of_pure (Dual.Core.dualValue_pure elsePure) Measure.Set.univ
  let boundary := fun step => (Safe.Meaning.meaning site.boundary bSafe (curve step)).val
  let first := fun step =>
    loss.value (curve step) (Safe.Meaning.meaning site.thenValue tSafe (curve step))
  let second := fun step =>
    loss.value (curve step) (Safe.Meaning.meaning site.elseValue eSafe (curve step))
  let boundaryJet := Safe.Meaning.meaning (Dual.Core.dualValue site.boundary) bdSafe dualInput
  let firstJet := loss.dual dualInput
    (Safe.Meaning.meaning (Dual.Core.dualValue site.thenValue) tdSafe dualInput)
  let secondJet := loss.dual dualInput
    (Safe.Meaning.meaning (Dual.Core.dualValue site.elseValue) edSafe dualInput)
  have boundaryOut := Rules.meaning_outcomeRelated (side := side) site.boundary boundaryPure
    related boundaryAdmissible
  obtain ⟨bRaw, bDualRaw, hBRaw, hBDual, hBRel⟩ := boundaryOut
  have bEq : (fun step => Safe.Meaning.meaning site.boundary bSafe (curve step)) = bRaw :=
    funext hBRaw
  have boundaryRelated : boundary zero = boundaryJet.1.val ∧
      HasDerivativeOn side boundary zero boundaryJet.2.val := by
    have h1 : boundary zero = (bRaw zero).val := congrArg Subtype.val (hBRaw zero)
    have h2 : boundary = fun step => (bRaw step).val := funext fun step =>
      congrArg Subtype.val (hBRaw step)
    have h3 : boundaryJet = bDualRaw := Prod.ext hBDual.1 hBDual.2
    rw [h1, h2, h3]
    exact ⟨hBRel.1, hBRel.2⟩
  have firstRelated := loss.related curve dualInput related inside _ _
    (Rules.meaning_outcomeRelated (side := side) site.thenValue thenPure related thenAdmissible)
  have secondRelated := loss.related curve dualInput related inside _ _
    (Rules.meaning_outcomeRelated (side := side) site.elseValue elsePure related elseAdmissible)
  let objective := fun step =>
    add (mul (boundary step) (first step)) (mul (sub one (boundary step)) (second step))
  let slope := add (add (mul boundaryJet.1.val firstJet.2) (mul boundaryJet.2.val firstJet.1))
    (add (mul (sub one boundaryJet.1.val) secondJet.2) (neg (mul boundaryJet.2.val secondJet.1)))
  have complementDerivative :=
    hasDerivativeOn_sub (hasDerivativeOn_const one zero (side := side)) boundaryRelated.2
  rw [zero_sub] at complementDerivative
  have derivative := hasDerivativeOn_add (hasDerivativeOn_mul boundaryRelated.2 firstRelated.2)
    (hasDerivativeOn_mul complementDerivative secondRelated.2)
  rw [boundaryRelated.1, firstRelated.1, secondRelated.1, neg_mul] at derivative
  have slopeEqual : add (add (mul boundaryJet.2.val firstJet.1) (mul boundaryJet.1.val firstJet.2))
        (add (neg (mul boundaryJet.2.val secondJet.1))
          (mul (sub one boundaryJet.1.val) secondJet.2)) = slope := by
    dsimp only [slope]
    rw [add_comm (mul boundaryJet.2.val firstJet.1),
      add_comm (neg (mul boundaryJet.2.val secondJet.1))]
  rw [slopeEqual] at derivative
  have atZero : objective zero =
      add (mul boundaryJet.1.val firstJet.1) (mul (sub one boundaryJet.1.val) secondJet.1) := by
    change add (mul (boundary zero) (first zero)) (mul (sub one (boundary zero)) (second zero)) = _
    dsimp only [first, second]
    rw [boundaryRelated.1, firstRelated.1, secondRelated.1]
  refine ⟨objective, slope, ?_, derivative, ?_⟩
  · refine interior.mono fun step bounds => ?_
    let vPure := site.source_pure boundaryPure thenPure elsePure
    have vSafe := Safe.of_pure vPure Measure.Set.univ
    have vMeas : MeasurableMap (space (.real .unitInterval)).toMeasurable (space ty).toMeasurable
        (fun seed => Safe.Meaning.meaning value vSafe (seed, curve step)) :=
      (Hom.comp (Safe.Meaning.meaning value vSafe)
        (QuasiBorel.Space.pair (Hom.identity _) (Hom.constant _ _ (curve step)))).toMeasurable
    have kMap : Code.kernelAt (.bind (.prim .uniform .argsNil) (.ret value))
          (site.safe boundaryPure thenPure elsePure) (curve step) =
        (Code.kernelAt (.prim .uniform .argsNil : Code context .prob (.real .unitInterval))
            (Safe.prim .uniform Safe.argsNil) (curve step)).map
          (fun seed => Safe.Meaning.meaning value vSafe (seed, curve step)) vMeas :=
      Code.kernelAt_bind_ret (.prim .uniform .argsNil) value _ (Safe.prim .uniform Safe.argsNil)
        vSafe (curve step) _ (fun _ => rfl) vMeas
    erw [kMap,
      Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _ _ _
        (loss.value_measurable (curve step))]
    have uEq := Code.kernelAt_uniform (context := context) (Safe.prim .uniform Safe.argsNil)
      (curve step)
    have hInt := uniform_threshold_integral (boundary step) (first step) (second step)
      (le_of_lt bounds.1) (le_of_lt bounds.2)
    erw [← uEq, Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _ _ _
      (measurable_piecewise (unitInclusion_measurable (measurable_iio _))
        (MeasurableMap.constant _ _ _) (MeasurableMap.constant _ _ _))] at hInt
    refine hInt.congr fun seed => ?_
    rw [site.value_meaning boundaryPure thenPure elsePure vSafe seed (curve step)]
    by_cases hLt : lt seed.val (boundary step)
    · change (if lt seed.val (boundary step) then first step else second step) =
        loss.value (curve step) (if lt seed.val (boundary step) then _ else _)
      simp only [hLt, ite_true]
      rfl
    · change (if lt seed.val (boundary step) then first step else second step) =
        loss.value (curve step) (if lt seed.val (boundary step) then _ else _)
      simp only [hLt, ite_false]
      rfl
  · rw [atZero]
    let retVal := Body.phantomReturn (Dual.Core.dualValue site.thenValue)
      (Dual.Core.dualValue site.elseValue)
    have retPure := Body.phantomReturn_pure (Dual.Core.dualValue_pure thenPure)
      (Dual.Core.dualValue_pure elsePure)
    have retSafe := Safe.of_pure retPure Measure.Set.univ
    have retMeas : MeasurableMap (space (.real .unitInterval)).toMeasurable
        (space (Code.entryTy ty)).toMeasurable
        (fun seed => Safe.Meaning.meaning retVal retSafe (seed, boundaryJet, dualInput)) :=
      (Hom.comp (Safe.Meaning.meaning retVal retSafe)
        (QuasiBorel.Space.pair (Hom.identity _)
          (Hom.constant _ _ (boundaryJet, dualInput)))).toMeasurable
    have gKernel : (Code.GeneratedAt.phantom site.boundary site.thenValue site.elseValue
          boundaryPure thenPure elsePure).kernel dualInput =
        (Code.kernelAt (.prim .uniform .argsNil :
            Code (Dual.Core.Jet :: Dual.Core.dualCtx context) .prob (.real .unitInterval))
            (Safe.prim .uniform Safe.argsNil) (boundaryJet, dualInput)).map
          (fun seed => Safe.Meaning.meaning retVal retSafe (seed, boundaryJet, dualInput))
          retMeas := by
      unfold Code.GeneratedAt.phantom Code.GeneratedAt.kernel
      erw [Code.kernelAt_ret_bind (Dual.Core.dualValue site.boundary) _ _ bdSafe
        (Safe.Meaning.bind_safe _ _ (Safe.prim .uniform Safe.argsNil) (Safe.ret retSafe)) dualInput]
      exact Code.kernelAt_bind_ret (.prim .uniform .argsNil) retVal _
        (Safe.prim .uniform Safe.argsNil) retSafe (boundaryJet, dualInput) _ (fun _ => rfl) retMeas
    erw [gKernel, Estimates.map_iff _ _ _
      (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
    have literalOne : base.rat 1 = one := ofRat_one
    have hFair := fair_estimates
      (fun seed => loss.primalReadout dualInput
        (Safe.Meaning.meaning retVal retSafe (seed, boundaryJet, dualInput)))
      (fun seed => loss.tangentReadout dualInput
        (Safe.Meaning.meaning retVal retSafe (seed, boundaryJet, dualInput)))
      boundaryJet.1.val boundaryJet.2.val firstJet.1 firstJet.2 secondJet.1 secondJet.2
      (fun seed => by
        rw [phantomReturn_meaning _ _ (Dual.Core.dualValue_pure thenPure)
          (Dual.Core.dualValue_pure elsePure) retSafe seed boundaryJet dualInput]
        by_cases selected : lt seed.val (base.rat (1 / 2 : Rat))
        · simp only [selected, ite_true, LossDataAt.primalReadout, Dual.embedJet]; rfl
        · simp only [selected, ite_false, LossDataAt.primalReadout, literalOne, Dual.embedJet]; rfl)
      (fun seed => by
        rw [phantomReturn_meaning _ _ (Dual.Core.dualValue_pure thenPure)
          (Dual.Core.dualValue_pure elsePure) retSafe seed boundaryJet dualInput]
        by_cases selected : lt seed.val (base.rat (1 / 2 : Rat))
        · simp only [selected, ite_true, LossDataAt.tangentReadout, Dual.embedJet]; rfl
        · simp only [selected, ite_false, LossDataAt.tangentReadout, literalOne, Dual.embedJet]; rfl)
    have uEq := Code.kernelAt_uniform
      (context := Dual.Core.Jet :: Dual.Core.dualCtx context)
      (Safe.prim .uniform Safe.argsNil) (boundaryJet, dualInput)
    rw [← uEq] at hFair
    have pMeas : MeasurableMap unitBorel borel (fun seed =>
        loss.primalReadout dualInput
          (Safe.Meaning.meaning retVal retSafe (seed, boundaryJet, dualInput))) := by
      refine MeasurableMap.comp (loss.primalReadout_measurable dualInput) ?_
      exact MeasurableMap.comp
        (Hom.comp (Safe.Meaning.meaning retVal retSafe)
          (QuasiBorel.Space.pair (Hom.identity _)
            (Hom.constant _ _ (boundaryJet, dualInput)))).toMeasurable
        (FirstOrder.Values.ofAtomic_measurable (.real .unitInterval))
    have tMeas : MeasurableMap unitBorel borel (fun seed =>
        loss.tangentReadout dualInput
          (Safe.Meaning.meaning retVal retSafe (seed, boundaryJet, dualInput))) := by
      refine MeasurableMap.comp (loss.tangentReadout_measurable dualInput) ?_
      exact MeasurableMap.comp
        (Hom.comp (Safe.Meaning.meaning retVal retSafe)
          (QuasiBorel.Space.pair (Hom.identity _)
            (Hom.constant _ _ (boundaryJet, dualInput)))).toMeasurable
        (FirstOrder.Values.ofAtomic_measurable (.real .unitInterval))
    exact (Estimates.map_iff _ _ _ pMeas tMeas).mp hFair

/-- The law-level phantom derivative rule delivering `BuiltAt` directly. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Plan.phantomDerivAt {ty : Ty}
    {value : (context, 𝕀) ⊢ ty} (site : PhantomSite value) (loss : LossAt context ty side)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue)
    (admissible : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      PhantomAdmissibleAt (side := side) site boundaryPure thenPure elsePure curve) :
    Plan.BuiltAt (.bind (.prim .uniform .argsNil) (.ret value)) loss :=
  ⟨site.safe boundaryPure thenPure elsePure,
    Code.GeneratedAt.phantom site.boundary site.thenValue site.elseValue boundaryPure thenPure
      elsePure,
    Rules.SoundAt.phantom site boundaryPure thenPure elsePure loss admissible⟩

end Law

end RePPL.Inference.ADEV.Rules.Phantom

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
