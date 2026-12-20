module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Range.Interval
public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Exact.Forms.MonteCarlo
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Ranges of real Church values, derived from the values themselves.

A bound on a weight or an integrand is a fact about a value's syntax: a weight
spelled `if c then 0 else 1` lies in `[0, 1]` whatever `c` is. `rangeOf` reads
that fact off the value as a closed rational interval, and `rangeOf_sound` says
once, by induction on the phrase, that the value's evaluation lies in it. A
bound at a particular weight is then this theorem and a computation over
rationals, so no bound is written by hand.

The interval arithmetic covers literals, `ite` (whatever its condition), sums,
differences, negation, products of ranges at or above zero, the unit
interval's inclusion, tensor sums, and tensor entries. A nonnegative value's
range is the range of the real it names, so a likelihood spelled with
nonnegative literals, sums and products, or clamped from a real by `toNNReal`,
reads its range through the inclusion `nnrealToReal`. Anything else, such as a
division or an analytic function, has no range, and a refusal names it.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Range

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Uniform Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- A real Church weight whose range tops out above zero has a `ChurchBound`:
the top of the range, as a literal. The range is read with nothing known of the
draw or the inputs, so the bound holds everywhere. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Tools.ChurchBound.ofRange {context : Ctx}
    {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {weight : (context, ty) ⊢ ℝ} (weightPure : Pure weight)
    (weightMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .all)
      weight weightPure)
    {range : Interval.Range} (known : Interval.rangeOf weight (Interval.Box.unknown _) = some range)
    (positive : 0 < range.high) : Exact.Tools.ChurchBound environment result weight where
  weight_pure := weightPure
  weight_measurable := weightMeasurable
  weight_safe := Meaning.Safe.of_pure weightPure (region := _)
  bound := ch% (range.high : Rat)
  bound_pure := rfl
  bound_measurable := ValueMeasurable.literal environment (.real .all) ⟨range.high, rfl⟩
  bound_safe := Meaning.Safe.of_pure
    (phrase := (.rat .all ⟨range.high, rfl⟩ : Val context (.real .all))) rfl (region := _)
  positive _ := by
    rw [← ofRat_zero]
    simp only [phrase_eval]
    exact (ofRat_lt_iff _ _).mpr positive
  dominates input sampled := by
    simp only [phrase_eval]
    exact (Interval.rangeOf_sound weight weightPure (Interval.Box.unknown _) (sampled, input)
      (Interval.Box.unknown_holds _ _) range known).2

/-- A real Church integrand with a range has an `IntegrandBound`: the range's
magnitude, as a constant. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Forms.MonteCarlo.IntegrandBound.ofRange
    {context : Ctx} {ty : Ty} {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {range : Interval.Range}
    (known : Interval.rangeOf integrand (Interval.Box.unknown _) = some range) :
    Exact.Forms.MonteCarlo.IntegrandBound integrand where
  integrand_pure := integrandPure
  bound _ := selection.ofRat range.magnitude
  below input sample :=
    (Interval.Range.Holds.magnitude (Interval.rangeOf_sound integrand integrandPure
      (Interval.Box.unknown _) (sample, input) (Interval.Box.unknown_holds _ _) range known)).1
  above input sample :=
    (Interval.Range.Holds.magnitude (Interval.rangeOf_sound integrand integrandPure
      (Interval.Box.unknown _) (sample, input) (Interval.Box.unknown_holds _ _) range known)).2

/-- The expectation of an integrand under a program that ends in a return,
bounded only where the return can land. The program is a prefix followed by
`ret tail`, so its law is the prefix's law pushed through `tail`. The tail's
range, read with nothing known, bounds the returned value; the integrand's range
read with that value known bounds the integrand at every sample the program can
return, although not necessarily at every value of its type. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Inference.Exact.Forms.MonteCarlo.ChurchExpectation.throughReturn {context : Ctx}
    {first ty : Ty} {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : context ⊢ Prob first}
    (prefixSampler : FirstOrderInterpretation environment firstType source)
    {tail : (context, first) ⊢ ty} {tailPure : Pure tail}
    (tailMeasurable : ValueMeasurable (FirstOrderContext.cons firstType environment) result tail
      tailPure)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (integrandMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .all)
      integrand integrandPure)
    {tailRange range : Interval.Range}
    (tailKnown : Interval.rangeOf tail (Interval.Box.unknown _) = some tailRange)
    (known : Interval.rangeOf integrand (.cons (some tailRange) (Interval.Box.unknown _)) =
      some range) :
    Exact.Forms.MonteCarlo.ChurchExpectation (result := result)
      (prefixSampler.bind (FirstOrderInterpretation.ret (o := result) (value := tail) tailPure))
      integrand integrandPure :=
  have bounded := fun (input : Env base context) (sampled : first.denote base) =>
    Interval.Range.Holds.magnitude (Interval.rangeOf_sound integrand integrandPure
      (.cons (some tailRange) (Interval.Box.unknown _))
      (tail.eval base tailPure (sampled, input), input) (And.intro (fun _ same => by
          cases same
          exact Interval.rangeOf_sound tail tailPure (Interval.Box.unknown _) (sampled, input)
            (Interval.Box.unknown_holds _ _) tailRange tailKnown)
        (Interval.Box.unknown_holds _ input)) range known)
  have integrandAt : ∀ input : Env base context,
      MeasurableMap result.space borel
        (fun sample => (integrand.eval base integrandPure (sample, input)).val) := fun input =>
          MeasurableMap.comp
            (MeasurableMap.comp (real_inclusion_measurable .all) integrandMeasurable)
            (Space.pair_measurable (MeasurableMap.identity result.space)
              (MeasurableMap.constant _ _ input))
  have tailAt : ∀ input : Env base context,
      MeasurableMap firstType.space result.space
        (fun sampled => tail.eval base tailPure (sampled, input)) := fun input =>
          MeasurableMap.comp tailMeasurable
            (Space.pair_measurable (MeasurableMap.identity firstType.space)
              (MeasurableMap.constant firstType.space environment.space input))
  have exists_integral := fun input : Env base context =>
    hasRealIntegral_of_bounded (prefixSampler.kernel_isProbability input)
      (MeasurableMap.comp (integrandAt input) (tailAt input))
      (fun sampled => (bounded input sampled).1) (fun sampled => (bounded input sampled).2)
  { value := fun input => Classical.choose (exists_integral input)
    integral := fun input => by
      rw [FirstOrderInterpretation.kernel_bind_ret firstType tailPure
          (prefixSampler.bind (FirstOrderInterpretation.ret (o := result) tailPure))
          (FirstOrderInterpretation.ret (o := result) tailPure) input (tailAt input)]
      exact HasRealIntegral.map (tailAt input) (integrandAt input)
        (Classical.choose_spec (exists_integral input)) }

/-- A nonnegative likelihood rewrites to its clamped real reading on every
region where it is safe: `toNNReal` undoes `nnrealToReal` at every weight. -/
theorem clamped_lawRefines {context : Ctx} (likelihood : context ⊢ ℝ≥0) :
    Meaning.Rewrite.LawRefines likelihood (Val.clamp (Val.widen (e := .all) rfl likelihood)) := by
  intro region safe
  have realSafe : Meaning.Safe (Val.widen (e := .all) rfl likelihood) region :=
    Meaning.Safe.unary _ safe
  refine ⟨Meaning.Safe.unary _ realSafe, Probability.QuasiBorel.Hom.ext fun point => ?_⟩
  rw [Meaning.Safe.unaryOn_apply _ _ _ realSafe point,
    Meaning.Safe.unaryOn_apply _ likelihood realSafe safe point]
  exact toNNReal_nnrealToReal _

/-- Conditioning on a nonnegative likelihood and on its clamped real reading
give one normalized kernel: at every draw the two score the same weight. A
rejection site spelled with a nonnegative likelihood is delivered through this,
at the real weight `nnrealToReal` reads. The likelihood is read through its
meaning wherever it is safe, so it may be any safe value. -/
@[trust_claim] theorem normalize_condition_clamped {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} {source : context ⊢ Prob ty}
    (likelihood : (context, ty) ⊢ ℝ≥0)
    (left : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition source likelihood))))
    (right : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk
        (Code.condition source (Val.clamp (Val.widen (e := .all) rfl likelihood)))))) :
    left.kernel = right.kernel :=
  (Meaning.Rewrite.LawJoins.kernel_eq
    ⟨_,
      Meaning.Rewrite.promote_congr_lawRefines (Meaning.Rewrite.bind_source_lawRefines _
        (Meaning.Rewrite.normalizeTotal_congr_lawRefines (Meaning.Rewrite.bind_congr_lawRefines
          source
          (Meaning.Rewrite.bind_source_lawRefines _
            (Meaning.Rewrite.score_congr_lawRefines (clamped_lawRefines likelihood)))))),
      Meaning.Rewrite.LawRefines.refl _⟩
    left right).symm

section Reading

open Lean Meta

/-- A rational as the expression `Rat.divInt num den`, which kernel reduction
normalizes to the same rational `rangeOf` computes. -/
def ratExpr (value : Rat) : Expr :=
  mkApp2 (mkConst ``Rat.divInt) (toExpr value.num) (toExpr (value.den : Int))

/-- An interval as an expression. -/
def Interval.Range.toExpr (range : Range) : Expr :=
  mkApp2 (mkConst ``Range.mk) (ratExpr range.low) (ratExpr range.high)

/-- A natural number a closed term reduces to. -/
partial def reduceNat? (term : Expr) : MetaM (Option Nat) := do
  match ← whnf term with
  | .lit (.natVal value) => return some value
  | .const ``Nat.zero _ => return some 0
  | .app (.const ``Nat.succ _) previous => return (← reduceNat? previous).map (· + 1)
  | _ => return none

/-- An integer a closed term reduces to. -/
def reduceInt? (term : Expr) : MetaM (Option Int) := do
  match (← whnf term).getAppFnArgs with
  | (``Int.ofNat, #[value]) => return (← reduceNat? value).map Int.ofNat
  | (``Int.negSucc, #[value]) => return (← reduceNat? value).map Int.negSucc
  | _ => return none

/-- A rational a closed term reduces to. -/
def reduceRat? (term : Expr) : MetaM (Option Rat) := do
  let (``Rat.mk', #[num, den, _, _]) := (← whnf term).getAppFnArgs | return none
  let some num ← reduceInt? num | return none
  let some den ← reduceNat? den | return none
  return some (Rat.divInt num den)

/-- Run `rangeOf` on a closed value by definitional reduction. The result is
only a guide: every use restates it as a literal that kernel reduction checks. -/
def reduceRange? (computation : Expr) : MetaM (Option Interval.Range) := withTransparency .all do
  match (← whnf computation).getAppFnArgs with
  | (``Option.some, #[_, range]) =>
      let (``Interval.Range.mk, #[low, high]) := (← whnf range).getAppFnArgs | return none
      let some low ← reduceRat? low | return none
      let some high ← reduceRat? high | return none
      return some ⟨low, high⟩
  | _ => return none

/-- The range `rangeOf` reads from a closed value under a box, or nothing where
the value is open or leaves the fragment. -/
def readRangeIn? (value box : Expr) : MetaM (Option Interval.Range) := do
  let value ← instantiateMVars value
  let box ← instantiateMVars box
  if value.hasFVar || value.hasMVar || box.hasFVar || box.hasMVar then return none
  try reduceRange? (← mkAppM ``Interval.rangeOf #[value, box]) catch _ => return none

/-- The context a value phrase is typed in. -/
def valueContext? (value : Expr) : MetaM (Option Expr) := do
  let (``Phrase, #[context, _]) := (← whnf (← inferType value)).getAppFnArgs
    | return none
  return some context

/-- The range of a value with nothing known of its context. -/
def readRange? (value : Expr) : MetaM (Option Interval.Range) := do
  let some context ← valueContext? value | return none
  readRangeIn? value (← mkAppM ``Interval.Box.unknown #[context])

end Reading

end RePPL.Inference.Density.Range

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
