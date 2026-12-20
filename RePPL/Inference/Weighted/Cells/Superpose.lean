module

import RePPL.Ch.Syntax.EvalSimp
import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Enumerate.Superpose
public import RePPL.Inference.Density.Law
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Rules
public import Probability.Measure.Kernel.Density.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Superposition decomposition cells (`Sum-Int`, `Sum-D`)

Finite superposition over a `Key` recognized by `Exact.Enumerate.Superpose.infer`
(`Unit`, `Bool`, finite index shapes, and their products and sums) reduces to a
finite sum over the index inhabitants:

- `superposeIntegralAt` / `superposeIntegral` (`Sum-Int`): sums the body's
  integral scalar instantiated at each quoted index inhabitant.
- `superposeDensity` (`Sum-D`): sums the body's density code at a common
  reference measure via `Probability.Measure.Kernel.density_superpose`. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Superpose

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Law.Continuous.Law
open RePPL.Inference.Exact.Enumerate.Superpose

private theorem finiteKey_quote_meaning {context : Ctx} : {index : Ty} →
    (finite : Ch.Surface.Derived.Memo.FiniteKey index) → (value : index.denote base) →
    (input : (Space.Types.environment context).Carrier) →
    Safe.Meaning.meaning (FiniteKey.quote (context := context) finite value)
      (Safe.of_pure (FiniteKey.quote_pure finite value) Measure.Set.univ) input =
      Space.Comparison.ofAtomic finite.key.firstOrder value
  | _, .unit, _, input => Safe.Rules.unit_apply _ input
  | _, .bool, value, input => Safe.Rules.bool_apply value _ input
  | _, .index shape, value, input => Safe.Rules.literal_apply (LiteralForm.index shape) value _ input
  | _, .product left right, value, input =>
      (Safe.Rules.pair_apply _ _ _
          (Safe.of_pure (FiniteKey.quote_pure left value.1) Measure.Set.univ)
          (Safe.of_pure (FiniteKey.quote_pure right value.2) Measure.Set.univ) input).trans
        (Prod.ext (finiteKey_quote_meaning left value.1 input)
          (finiteKey_quote_meaning right value.2 input))
  | _, .sum left _, .inl value, input =>
      (Safe.Rules.inl_apply _ _
          (Safe.of_pure (FiniteKey.quote_pure left value) Measure.Set.univ) input).trans
        (congrArg Sum.inl (finiteKey_quote_meaning left value input))
  | _, .sum _ right, .inr value, input =>
      (Safe.Rules.inr_apply _ _
          (Safe.of_pure (FiniteKey.quote_pure right value) Measure.Set.univ) input).trans
        (congrArg Sum.inr (finiteKey_quote_meaning right value input))

private theorem finiteKey_quote_meaning_of_eq {context : Ctx} {index : Ty}
    (countable : Key index) (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (fkKey : fk.key = countable) (value : index.denote base)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (FiniteKey.quote (context := context) fk value)
      (Safe.of_pure (FiniteKey.quote_pure fk value) Measure.Set.univ) input =
      Space.Comparison.ofAtomic countable.firstOrder value := by
  subst fkKey
  exact finiteKey_quote_meaning fk value input

def zeroNonnegLit : (LiteralForm.real (place := .top) .nonneg).Carrier :=
  ⟨0, by decide⟩

private theorem zeroNonnegLit_point :
    Space.Values.literalPoint (LiteralForm.real (place := .top) .nonneg) zeroNonnegLit = NNReal.zero :=
  NNReal.ofRat_zero

def scalarZero {context : Ctx} : Scalar context where
  value := Phrase.literal (.real .nonneg) zeroNonnegLit
  executable := rfl

private theorem scalarZero_eval {context : Ctx}
    (input : (Space.Types.environment context).Carrier) :
    (scalarZero (context := context)).eval input = NNReal.zero :=
  (Safe.Rules.literal_apply (.real .nonneg) zeroNonnegLit _ input).trans zeroNonnegLit_point

def scalarAdd {context : Ctx} (left right : Scalar context) : Scalar context where
  value := Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl) left.value right.value
  executable := by
    have hl : Phrase.admitted left.value = true := left.executable
    have hr : Phrase.admitted right.value = true := right.executable
    simp [Ch.Syntax.Core.Pure, Phrase.admitted, hl, hr]

private theorem scalarAdd_eval {context : Ctx} (left right : Scalar context)
    (input : (Space.Types.environment context).Carrier) :
    (scalarAdd left right).eval input = NNReal.add (left.eval input) (right.eval input) :=
  Safe.Values.binary_apply (.add (d := .nonneg) (e := .nonneg) rfl)
    left.value right.value (scalarAdd left right).safe left.safe right.safe input

def scalarInstantiate {context : Ctx} {index : Ty}
    (scalar : Scalar (index :: context)) (arg : Val context index)
    (argPure : Ch.Syntax.Core.Pure arg) :
    Scalar context where
  value := scalar.value.subst (Substitution.single arg)
  executable := by
    refine Phrase.admitted_subst scalar.value ?_ scalar.executable
    intro ty boundVar hTotal
    cases boundVar with
    | head => exact argPure
    | tail _ => exact hTotal

private theorem scalarInstantiate_eval {context : Ctx} {index : Ty}
    (scalar : Scalar (index :: context)) (arg : Val context index)
    (argPure : Ch.Syntax.Core.Pure arg)
    (input : (Space.Types.environment context).Carrier) :
    (scalarInstantiate scalar arg argPure).eval input =
      scalar.eval (Safe.Meaning.meaning arg (Safe.of_pure argPure Measure.Set.univ) input, input) := by
  refine Safe.Meaning.subst_at scalar.value scalar.safe (Substitution.single arg)
    (fun {ty} boundVar => by
      cases boundVar with
      | head => exact Safe.of_pure argPure Measure.Set.univ
      | tail v => exact Safe.var v)
    (scalarInstantiate scalar arg argPure).safe input
    (Safe.Meaning.meaning arg (Safe.of_pure argPure Measure.Set.univ) input, input) ?_
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail v => exact Safe.Values.var_apply v _ input

def sumScalars {context : Ctx} : List (Scalar context) → Scalar context
  | [] => scalarZero
  | head :: tail => scalarAdd head (sumScalars tail)

private theorem sumScalars_eval_finite {context : Ctx} (terms : List (Scalar context))
    (input : (Space.Types.environment context).Carrier) :
    ENNReal.finite ((sumScalars terms).eval input) =
      ENNReal.additiveLaws.listSum (terms.map fun term => ENNReal.finite (term.eval input)) := by
  induction terms with
  | nil =>
      rw [show (sumScalars (context := context) []).eval input = NNReal.zero from
        scalarZero_eval input]
      rfl
  | cons head tail ih =>
      rw [show (sumScalars (head :: tail)).eval input =
        NNReal.add (head.eval input) ((sumScalars tail).eval input) from
        scalarAdd_eval head (sumScalars tail) input]
      change ENNReal.add (ENNReal.finite (head.eval input))
          (ENNReal.finite ((sumScalars tail).eval input)) = _
      rw [ih]
      rfl

/-- An integral answer re-encoded along a covering encoding. -/
@[macro_inline, trust_claim] def reencodeIntegral {context : Ctx} {grade : Grade} {result : Ty}
    {X Y : Core.Law.QSpace} {encode : Hom X (Space.Types.environment context)}
    {encode' : Hom Y (Space.Types.environment context)} {source : Code context grade result}
    {f : (Space.Types.space result).Carrier → ENNReal}
    (answer : IntegralAnswer encode source f)
    (covers : ∀ y, ∃ x, encode x = encode' y) :
    IntegralAnswer encode' source f where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realized⟩ := answer.holds
    refine ⟨target, fun y => ENNReal.finite (answer.exhibit.eval (encode' y)), denotes,
      fun y => ?_, fun _ => rfl⟩
    obtain ⟨x, same⟩ := covers y
    have sat : Measure.lintegral (target (encode x)).val f = witness x := satisfied x
    have real : ENNReal.finite (answer.exhibit.eval (encode x)) = witness x := realized x
    rw [same] at sat real
    exact sat.trans real.symm

/-- Sum-Int at any encoding: the integral of `f` under a finite superposition is
the finite sum of the body's integral scalars instantiated at each inhabitant of
the index type. -/
@[macro_inline, trust_claim] def superposeIntegralAt {context : Ctx} {index ty : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (Space.Types.environment context)}
    {countable : Key index} {body : Code (index :: context) .sfin ty}
    {f : (Space.Types.space ty).Carrier → ENNReal}
    (finite : (infer countable).isSome = true := by rfl)
    (bodyAnswer : IntegralAnswer (Weighted.Law.extendEncoding index encode) body f) :
    IntegralAnswer encode (.superpose countable body) f :=
  let fk := (infer countable).get finite
  let fin := FiniteKey.finite fk
  let exhibit : Scalar context :=
    sumScalars (fin.values.map fun value =>
      scalarInstantiate bodyAnswer.exhibit (fin.quote value) (fin.quote_pure value))
  ⟨exhibit, by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, bodySat, bodyReal⟩ := bodyAnswer.holds
    have safe : Safe (.superpose countable body) Measure.Set.univ :=
      Safe.superpose countable (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have fkKey : fk.key = countable := infer_key_eq (Option.some_get finite).symm
    refine ⟨_, fun x => ENNReal.finite (exhibit.eval (encode x)),
      Core.Law.lawDenotation _ safe, fun x => ?_, fun _ => rfl⟩
    change Measure.lintegral
      (Safe.Meaning.meaning (.superpose countable body) safe (encode x)).val f =
      ENNReal.finite (exhibit.eval (encode x))
    rw [Safe.Meaning.superpose_everywhere countable body safe bodySafe,
      Space.Countable.superposeValue_apply, SFinite.Law.sum_val, Measure.lintegral_sum]
    have decoded := Exact.Check.Enumeration.tsum_decode (countable.enumeration base) fin.lists
      (fun value => Measure.lintegral
        (Safe.Meaning.meaning body bodySafe
          (Space.Comparison.ofAtomic countable.firstOrder value, encode x)).val f)
    have termEq : ENNReal.tsum (fun position => Measure.lintegral
        ((match (countable.enumeration base).decode position with
          | some value =>
              Safe.Meaning.meaning body bodySafe
                (Space.Comparison.ofAtomic countable.firstOrder value, encode x)
          | none => SFinite.zero (Space.Types.space ty)).val) f) =
        ENNReal.additiveLaws.listSum (fin.values.map fun value => Measure.lintegral
          (Safe.Meaning.meaning body bodySafe
            (Space.Comparison.ofAtomic countable.firstOrder value, encode x)).val f) := by
      refine (ENNReal.tsum_congr fun position => ?_).trans (decoded.trans (listSum_eq _))
      cases (countable.enumeration base).decode position with
      | none => exact Measure.lintegral_zero_measure f
      | some _ => rfl
    refine termEq.trans ?_
    dsimp only [exhibit]
    rw [sumScalars_eval_finite, List.map_map]
    refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun value _ => ?_)
    have qEq : Safe.Meaning.meaning (fin.quote (context := context) value)
        (Safe.of_pure (fin.quote_pure value) Measure.Set.univ) (encode x) =
        Space.Comparison.ofAtomic countable.firstOrder value :=
      finiteKey_quote_meaning_of_eq countable fk fkKey value (encode x)
    change Measure.lintegral
        (Safe.Meaning.meaning body bodySafe
          (Space.Comparison.ofAtomic countable.firstOrder value, encode x)).val f =
      ENNReal.finite ((scalarInstantiate bodyAnswer.exhibit (fin.quote (context := context) value)
        (fin.quote_pure value)).eval (encode x))
    rw [scalarInstantiate_eval bodyAnswer.exhibit (fin.quote (context := context) value)
      (fin.quote_pure value), qEq]
    exact (bodySat (Space.Comparison.ofAtomic countable.firstOrder value, x)).trans
      (bodyReal (Space.Comparison.ofAtomic countable.firstOrder value, x)).symm⟩

/-- Sum-Int for encoded first-order parameters (`Mass` and `Integral`). -/
@[macro_inline, trust_claim] def superposeIntegral {α : Type} {source : Measure.Space α}
    {context : Ctx} {index ty : Ty} {environment : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding source environment}
    {countable : Key index} {body : Code (index :: context) .sfin ty}
    {integrand : (Space.Types.space ty).Carrier → ENNReal}
    (finite : (infer countable).isSome = true := by rfl)
    (bodyAnswer : Exact.Encoded.IntegralAnswer
      (Measure.Space.product source countable.firstOrder.space)
      (FirstOrderContext.cons countable.firstOrder environment) body integrand
      (Exact.Encoded.Encoding.extend countable.firstOrder (inner := encoding))) :
    Exact.Encoded.IntegralAnswer source environment (.superpose countable body) integrand
      encoding :=
  superposeIntegralAt finite
    (reencodeIntegral bodyAnswer (Weighted.Law.extend_covers countable.firstOrder encoding))

def liftSingle {context : Ctx} {point index : Ty} (arg : Val context index) :
    Substitution (point :: index :: context) (point :: context) :=
  Substitution.lift (Substitution.single arg)

def sumDensityCodes {context : Ctx} {point : Ty} :
    List (Code (point :: context) .prob (.real .nonneg)) →
      Code (point :: context) .prob (.real .nonneg)
  | [] => Phrase.ret (Phrase.literal (.real .nonneg) zeroNonnegLit)
  | head :: tail =>
      Phrase.bind head
        (Phrase.bind ((sumDensityCodes tail).weaken (.real .nonneg))
          (Phrase.ret
            (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
              (Phrase.var (.tail .head)) (Phrase.var .head))))

private theorem sumDensityCodes_realizes {α : Type} {context : Ctx} {point : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder point}
    {encode : α → Env base context} :
    (terms : List (Code (point :: context) .prob (.real .nonneg) × (α × point.denote base → NNReal))) →
    (∀ entry ∈ terms,
      Core.Request.Realizes
        (Exact.Deterministic.churchCodeFamily
          (FirstOrderContext.cons result environment) (.real .nonneg)
          (Exact.Deterministic.densityEncode encode))
        entry.1 entry.2) →
    Core.Request.Realizes
      (Exact.Deterministic.churchCodeFamily
        (FirstOrderContext.cons result environment) (.real .nonneg)
        (Exact.Deterministic.densityEncode encode))
      (sumDensityCodes (terms.map Prod.fst))
      (fun pair => terms.foldr (fun entry acc => NNReal.add (entry.2 pair) acc) NNReal.zero)
  | [], _ => by
      refine ⟨FirstOrderInterpretation.ret (value := Phrase.literal (.real .nonneg) zeroNonnegLit) rfl,
        fun pair => ?_⟩
      refine (FirstOrderInterpretation.kernel_ret_eval rfl _ _).trans ?_
      simp only [phrase_eval]
      exact congrArg (Measure.dirac (FirstOrder.real .nonneg).space) NNReal.ofRat_zero
  | (code, weight) :: tail, allRealize => by
      obtain ⟨headInterp, headLaw⟩ := allRealize (code, weight) (List.mem_cons_self)
      obtain ⟨tailInterp, tailLaw⟩ :=
        sumDensityCodes_realizes (environment := environment) (result := result) tail
          (fun entry mem => allRealize entry (List.mem_cons_of_mem _ mem))
      let tailWeakenInterp : FirstOrderInterpretation
          (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
          (.real .nonneg) ((sumDensityCodes (tail.map Prod.fst)).weaken (.real .nonneg)) :=
        ⟨Safe.rename _ (Renaming.weaken (.real .nonneg)) tailInterp.safe⟩
      have retPure : Ch.Syntax.Core.Pure (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
          (Phrase.var (.tail .head) : Val (.real .nonneg :: .real .nonneg :: point :: context) (.real .nonneg))
          (Phrase.var .head)) := rfl
      let retInterp : FirstOrderInterpretation
          (FirstOrderContext.cons (.real .nonneg)
            (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment)))
          (.real .nonneg)
          (Phrase.ret (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
            (Phrase.var (.tail .head)) (Phrase.var .head))) :=
        FirstOrderInterpretation.ret retPure
      refine ⟨headInterp.bind (tailWeakenInterp.bind retInterp), fun pair => ?_⟩
      refine (Exact.Deterministic.dirac_bind_apply headInterp (tailWeakenInterp.bind retInterp)
        (headLaw pair)).trans ?_
      have tailWeakenLaw : tailWeakenInterp.kernel
          (weight pair, Exact.Deterministic.densityEncode encode pair) =
          Measure.dirac (FirstOrder.real .nonneg).space
            (tail.foldr (fun entry acc => NNReal.add (entry.2 pair) acc) NNReal.zero) := by
        have eq : tailWeakenInterp.kernel
            (weight pair, Exact.Deterministic.densityEncode encode pair) =
            tailInterp.kernel (Exact.Deterministic.densityEncode encode pair) := by
          rw [FirstOrderInterpretation.kernel_apply (e := FirstOrderContext.cons (.real .nonneg)
                (FirstOrderContext.cons result environment)),
            FirstOrderInterpretation.kernel_apply (e := FirstOrderContext.cons result environment)]
          congr 1
          exact Safe.Meaning.rename_at (sumDensityCodes (tail.map Prod.fst)) tailInterp.safe
            (Renaming.weaken (.real .nonneg)) tailWeakenInterp.safe
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
              (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
              (weight pair, Exact.Deterministic.densityEncode encode pair))
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
              (FirstOrderContext.cons result environment)
              (Exact.Deterministic.densityEncode encode pair))
            (fun _ => rfl)
        rw [eq]
        exact tailLaw pair
      refine (Exact.Deterministic.dirac_bind_apply tailWeakenInterp retInterp tailWeakenLaw).trans ?_
      refine (FirstOrderInterpretation.kernel_ret_eval retPure _ _).trans ?_
      simp only [phrase_eval]
      rfl

private theorem foldr_nnreal_finite {β : Type} (values : List β) (weight : β → NNReal) :
    ENNReal.finite (values.foldr (fun value acc => NNReal.add (weight value) acc) NNReal.zero) =
      ENNReal.additiveLaws.listSum (values.map fun value => ENNReal.finite (weight value)) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      change ENNReal.finite (NNReal.add (weight head) _) =
        ENNReal.add (ENNReal.finite (weight head)) _
      rw [← ih]
      rfl

private theorem subst_density_realizes {α : Type} {context : Ctx} {index point : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder point}
    {encode : α → Env base context}
    (countable : Key index)
    (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (fkKey : fk.key = countable)
    {code : Code (point :: index :: context) .prob (.real .nonneg)}
    {weight : (α × index.denote base) × point.denote base → NNReal}
    (realized : Core.Request.Realizes
      (Exact.Deterministic.churchCodeFamily
        (FirstOrderContext.cons result (FirstOrderContext.cons countable.firstOrder environment))
        (.real .nonneg)
        (Exact.Deterministic.densityEncode
          (fun pair : α × index.denote base => (pair.2, encode pair.1))))
      code weight)
    (value : index.denote base) :
    Core.Request.Realizes
      (Exact.Deterministic.churchCodeFamily
        (FirstOrderContext.cons result environment) (.real .nonneg)
        (Exact.Deterministic.densityEncode encode))
      (code.subst (liftSingle (FiniteKey.quote fk value)))
      (fun pair => weight ((pair.1, value), pair.2)) := by
  subst fkKey
  obtain ⟨interp, law⟩ := realized
  have images : ∀ {ty : Ty} (boundVar : Var (point :: index :: context) ty),
      Safe (liftSingle (FiniteKey.quote (context := context) fk value) boundVar) Measure.Set.univ := by
    intro ty boundVar
    cases boundVar with
    | head => exact Safe.var .head
    | tail rest =>
        cases rest with
        | head =>
            exact Safe.rename _ (Renaming.weaken point)
              (Safe.of_pure (FiniteKey.quote_pure fk value) Measure.Set.univ)
        | tail inner => exact Safe.var (.tail inner)
  let subInterp : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) (code.subst (liftSingle (FiniteKey.quote fk value))) :=
    ⟨Safe.subst code (liftSingle (FiniteKey.quote fk value)) images interp.safe⟩
  refine ⟨subInterp, fun pair => ?_⟩
  have eq : subInterp.kernel (Exact.Deterministic.densityEncode encode pair) =
      interp.kernel (pair.2, (value, encode pair.1)) := by
    rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
    congr 1
    refine Safe.Meaning.subst_at code interp.safe (liftSingle (FiniteKey.quote fk value)) images
      subInterp.safe _ _ ?_
    intro ty boundVar
    cases boundVar with
    | head => exact Safe.Values.var_apply .head _ _
    | tail rest =>
        cases rest with
        | head =>
            have ren := Safe.Meaning.rename_at (FiniteKey.quote fk value)
              (Safe.of_pure (FiniteKey.quote_pure fk value) Measure.Set.univ)
              (Renaming.weaken point) (images (.tail .head))
              (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
                (FirstOrderContext.cons result environment)
                (Exact.Deterministic.densityEncode encode pair))
              (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment (encode pair.1))
              (fun _ => rfl)
            exact ren.trans (finiteKey_quote_meaning fk value _)
        | tail inner => exact Safe.Values.var_apply (.tail inner) _ _
  rw [eq]
  exact law ((pair.1, value), pair.2)

/-- Sum-D: a finite superposition's density against a common reference measure is
the finite sum of its body's densities (`Probability.Measure.Kernel.density_superpose`). -/
@[macro_inline, trust_claim] def superposeDensity {α : Type} {source : Measure.Space α}
    {context : Ctx} {index ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Exact.Encoded.Encoding source environment}
    {countable : Key index} {body : Code (index :: context) .sfin ty}
    {reference : Kernel source result.space}
    (finite : (infer countable).isSome = true := by rfl)
    (bodyAnswer : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source countable.firstOrder.space)
      (FirstOrderContext.cons countable.firstOrder environment) result .sfin body
      (reference.precomp Prod.fst (Measure.Space.first_measurable source countable.firstOrder.space))
      (Exact.Encoded.Encoding.extend countable.firstOrder (inner := encoding))) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result .sfin
      (.superpose countable body) reference encoding :=
  let fk := (infer countable).get finite
  let fin := FiniteKey.finite fk
  let exhibit : Code (ty :: context) .prob (.real .nonneg) :=
    sumDensityCodes (fin.values.map fun value =>
      bodyAnswer.exhibit.subst (liftSingle (fin.quote value)))
  ⟨exhibit, by
    let bodyMeaning := Exact.Plan.law_meaning bodyAnswer
    have bodyLawAt := (Core.Request.pullback_sat _ _ _ _).mp bodyAnswer.satisfaction
    rw [Exact.Plan.law_target_reading bodyAnswer bodyMeaning] at bodyLawAt
    obtain ⟨densityMeasurable, reconstruct⟩ := bodyLawAt
    obtain ⟨bodyWeight, bodyCodeReal, bodyWeightEq⟩ := bodyAnswer.realization
    have fkKey : fk.key = countable := infer_key_eq (Option.some_get finite).symm
    let supMeaning : FirstOrderInterpretation environment result (.superpose countable body) :=
      FirstOrderInterpretation.superpose countable bodyMeaning
    let summedDensity : α → ty.denote base → ENNReal := fun parameter y =>
      ENNReal.additiveLaws.listSum
        (fin.values.map fun value => bodyAnswer.witness (parameter, value) y)
    have summedMeasurable : ENNRealMeasurable (Measure.Space.product source result.space)
        (fun pair => summedDensity pair.1 pair.2) := by
      have aux : ∀ values : List (index.denote base),
          ENNRealMeasurable (Measure.Space.product source result.space)
            (fun pair => ENNReal.additiveLaws.listSum
              (values.map fun value => bodyAnswer.witness (pair.1, value) pair.2)) := by
        intro values
        induction values with
        | nil => exact ENNRealMeasurable.constant _ ENNReal.zero
        | cons head tail ih =>
            have headMeas : ENNRealMeasurable (Measure.Space.product source result.space)
                (fun pair => bodyAnswer.witness (pair.1, head) pair.2) :=
              densityMeasurable.comp (Measure.Space.pair_measurable
                (Measure.Space.pair_measurable (Measure.Space.first_measurable source result.space)
                  (MeasurableMap.constant _ countable.firstOrder.space head))
                (Measure.Space.second_measurable source result.space))
            exact ENNRealMeasurable.add headMeas ih
      exact aux fin.values
    apply Exact.Plan.law_view_of supMeaning
    refine ⟨summedDensity, ⟨summedMeasurable, fun parameter => ?_⟩, ?_⟩
    · rw [Kernel.precomp_apply,
        FirstOrderInterpretation.kernel_superpose_apply countable supMeaning bodyMeaning]
      have zeroDensity : Measure.IsDensity (Measure.zero result.space) (reference parameter)
          (fun _ => ENNReal.zero) := by
        change Measure.zero result.space = (reference parameter).withDensity (fun _ => ENNReal.zero)
        apply Measure.ext
        intro s hs
        rw [Measure.withDensity_apply (reference parameter) _ hs, Measure.lintegral_zero]
        exact Measure.zero_apply s
      have supDens := Kernel.density_superpose (reference parameter)
        (fun position => match (countable.enumeration base).decode position with
          | some value => bodyMeaning.kernel (value, encoding.encode parameter)
          | none => Measure.zero result.space)
        (fun position y => match (countable.enumeration base).decode position with
          | some value => bodyAnswer.witness (parameter, value) y
          | none => ENNReal.zero)
        (fun position => by
          cases (countable.enumeration base).decode position with
          | none => exact ENNRealMeasurable.constant _ ENNReal.zero
          | some value =>
              exact densityMeasurable.comp (Measure.Space.pair_measurable
                (MeasurableMap.constant _ _ (parameter, value))
                (MeasurableMap.identity result.space)))
        (fun position => by
          cases (countable.enumeration base).decode position with
          | none => exact zeroDensity
          | some value => exact reconstruct (parameter, value))
      have sumEq : (fun y => ENNReal.tsum fun position =>
          match (countable.enumeration base).decode position with
          | some value => bodyAnswer.witness (parameter, value) y
          | none => ENNReal.zero) = summedDensity parameter := by
        funext y
        dsimp only [summedDensity]
        refine (ENNReal.tsum_congr fun position => ?_).trans
          ((Exact.Check.Enumeration.tsum_decode (countable.enumeration base) fin.lists
            (fun value => bodyAnswer.witness (parameter, value) y)).trans (listSum_eq _))
        cases (countable.enumeration base).decode position <;> rfl
      rw [sumEq] at supDens
      exact supDens
    · let entries : List (Code (ty :: context) .prob (.real .nonneg) × (α × ty.denote base → NNReal)) :=
        fin.values.map fun value =>
          (bodyAnswer.exhibit.subst (liftSingle (fin.quote value)),
            fun pair => bodyWeight ((pair.1, value), pair.2))
      have mapFst : entries.map Prod.fst =
          fin.values.map fun value => bodyAnswer.exhibit.subst (liftSingle (fin.quote value)) := by
        simp [entries, List.map_map]
      have allRealize : ∀ entry ∈ entries,
          Core.Request.Realizes
            (Exact.Deterministic.churchCodeFamily
              (FirstOrderContext.cons result environment) (.real .nonneg)
              (Exact.Deterministic.densityEncode encoding.encode))
            entry.1 entry.2 := by
        intro entry mem
        obtain ⟨value, _, rfl⟩ := List.mem_map.mp mem
        exact subst_density_realizes (environment := environment) (result := result)
          countable fk fkKey bodyCodeReal value
      have combined := sumDensityCodes_realizes (environment := environment) (result := result)
        entries allRealize
      rw [mapFst] at combined
      refine ⟨_, combined, fun parameter value => ?_⟩
      have foldMap : entries.foldr (fun entry acc => NNReal.add (entry.2 (parameter, value)) acc)
          NNReal.zero =
          fin.values.foldr (fun v acc => NNReal.add (bodyWeight ((parameter, v), value)) acc)
            NNReal.zero := by
        dsimp only [entries]
        induction fin.values with
        | nil => rfl
        | cons head tail ih => exact congrArg (NNReal.add _) ih
      exact (congrArg ENNReal.finite foldMap).trans
        ((foldr_nnreal_finite fin.values fun v => bodyWeight ((parameter, v), value)).trans
          (congrArg ENNReal.additiveLaws.listSum
            (List.map_congr_left fun v _ => bodyWeightEq (parameter, v) value)))⟩

/-- Sum-D against a constant reference measure (such as stock Lebesgue measure):
keeps the reference in `Kernel.const` form so leaf density certificates apply
directly to the body without wrapping the reference in `Kernel.precomp`. -/
@[macro_inline, trust_claim] def superposeDensityConst {α : Type} {source : Measure.Space α}
    {context : Ctx} {index ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Exact.Encoded.Encoding source environment}
    {countable : Key index} {body : Code (index :: context) .sfin ty}
    {ν : Measure result.space}
    (finite : (infer countable).isSome = true := by rfl)
    (bodyAnswer : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source countable.firstOrder.space)
      (FirstOrderContext.cons countable.firstOrder environment) result .sfin body
      (Kernel.const (Measure.Space.product source countable.firstOrder.space) ν)
      (Exact.Encoded.Encoding.extend countable.firstOrder (inner := encoding))) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result .sfin
      (.superpose countable body) (Kernel.const source ν) encoding := by
  have refEq : Kernel.const (Measure.Space.product source countable.firstOrder.space) ν =
      (Kernel.const source ν).precomp Prod.fst
        (Measure.Space.first_measurable source countable.firstOrder.space) := by
    apply Kernel.ext
    intro _
    rfl
  exact superposeDensity finite (refEq ▸ bodyAnswer)

attribute [decompose superpose integral] superposeIntegral
attribute [decompose superpose integral (rank := 900)] superposeIntegralAt
attribute [decompose superpose density (rank := 1100)] superposeDensityConst
attribute [decompose superpose density] superposeDensity

section LawDensity

private noncomputable def weightAddHom :
    Hom (QuasiBorel.Space.product SFinite.weightSpace SFinite.weightSpace) SFinite.weightSpace where
  toFun := fun pair => ENNReal.add pair.1 pair.2
  map_random := by
    intro random accepted
    exact ((ENNRealMeasurable.of_measurableMap accepted.1).add
      (ENNRealMeasurable.of_measurableMap accepted.2)).measurableMap

private noncomputable def sumWeights {Z : Core.Law.QSpace} :
    List (Hom Z SFinite.weightSpace) → Hom Z SFinite.weightSpace
  | [] => Hom.constant Z SFinite.weightSpace ENNReal.zero
  | head :: tail => Hom.comp weightAddHom (QuasiBorel.Space.pair head (sumWeights tail))

private theorem sumWeights_apply {Z : Core.Law.QSpace}
    (weights : List (Hom Z SFinite.weightSpace)) (z : Z.Carrier) :
    sumWeights weights z = ENNReal.additiveLaws.listSum (weights.map fun w => w z) := by
  induction weights with
  | nil => rfl
  | cons head tail ih =>
      change ENNReal.add (head z) (sumWeights tail z) =
        ENNReal.add (head z) (ENNReal.additiveLaws.listSum (tail.map fun w => w z))
      rw [ih]

def scalarInstantiateBeneath {context : Ctx} {point index : Ty}
    (scalar : Scalar (point :: index :: context)) (arg : Val context index)
    (argPure : Ch.Syntax.Core.Pure arg) : Scalar (point :: context) where
  value := scalar.value.subst (liftSingle arg)
  executable := by
    refine Phrase.admitted_subst scalar.value ?_ scalar.executable
    intro ty boundVar hTotal
    cases boundVar with
    | head => exact hTotal
    | tail rest =>
        cases rest with
        | head => exact (Phrase.admitted_rename arg _).trans argPure
        | tail _ => exact hTotal

private theorem scalarInstantiateBeneath_eval {context : Ctx} {point index : Ty}
    (scalar : Scalar (point :: index :: context)) (arg : Val context index)
    (argPure : Ch.Syntax.Core.Pure arg)
    (value : (Space.Types.space point).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    (scalarInstantiateBeneath scalar arg argPure).eval (value, input) =
      scalar.eval (value, Safe.Meaning.meaning arg (Safe.of_pure argPure Measure.Set.univ) input,
        input) := by
  have images : ∀ {ty : Ty} (boundVar : Var (point :: index :: context) ty),
      Safe (liftSingle (point := point) arg boundVar) Measure.Set.univ := by
    intro ty boundVar
    cases boundVar with
    | head => exact Safe.var .head
    | tail rest =>
        cases rest with
        | head =>
            exact Safe.rename arg (Renaming.weaken point) (Safe.of_pure argPure Measure.Set.univ)
        | tail inner => exact Safe.var (.tail inner)
  refine Safe.Meaning.subst_at scalar.value scalar.safe (liftSingle arg) images
    (scalarInstantiateBeneath scalar arg argPure).safe (value, input)
    (value, Safe.Meaning.meaning arg (Safe.of_pure argPure Measure.Set.univ) input, input) ?_
  intro ty boundVar
  cases boundVar with
  | head => exact Safe.Values.var_apply (context := point :: context) .head _ (value, input)
  | tail rest =>
      cases rest with
      | head =>
          exact Safe.Meaning.rename_at arg (Safe.of_pure argPure Measure.Set.univ)
            (Renaming.weaken point) (images (.tail .head)) (value, input) input (fun _ => rfl)
      | tail inner =>
          exact Safe.Values.var_apply (context := point :: context) (.tail inner) _ (value, input)

private theorem sumDensityCodes_law {context : Ctx} {point : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)} :
    (terms : List (Code (point :: context) .prob (.real .nonneg) ×
      Hom (QuasiBorel.Space.product (Space.Types.space point) X) SFinite.weightSpace)) →
    (∀ entry ∈ terms, (Density.Law.codeDelivery encode point).realizes entry.1 entry.2) →
    (Density.Law.codeDelivery encode point).realizes
      (sumDensityCodes (terms.map Prod.fst))
      (sumWeights (terms.map Prod.snd))
  | [], _ => by
      refine ⟨Safe.ret (Safe.literal (.real .nonneg) zeroNonnegLit), fun x value => ?_⟩
      refine ⟨NNReal.zero, ?_, rfl⟩
      change Safe.Meaning.meaning
          (Phrase.ret (context := point :: context) (Phrase.literal (.real .nonneg) zeroNonnegLit))
          (Safe.ret (Safe.literal (.real .nonneg) zeroNonnegLit)) (value, encode x) = _
      rw [Safe.Rules.ret_everywhere_of _ _ (Safe.literal (.real .nonneg) zeroNonnegLit),
        Safe.Rules.literal_apply (.real .nonneg) zeroNonnegLit, zeroNonnegLit_point]
  | (code, w) :: tail, allRealize => by
      obtain ⟨headSafe, headReal⟩ := allRealize (code, w) List.mem_cons_self
      obtain ⟨tailSafe, tailReal⟩ := sumDensityCodes_law tail
        (fun entry mem => allRealize entry (List.mem_cons_of_mem _ mem))
      let tailCode := sumDensityCodes (tail.map Prod.fst)
      let tailWeaken := tailCode.weaken (.real .nonneg)
      have weakenSafe : Safe tailWeaken Measure.Set.univ :=
        Safe.rename tailCode (Renaming.weaken (.real .nonneg)) tailSafe
      let addVal : Val (.real .nonneg :: .real .nonneg :: point :: context) (.real .nonneg) :=
        Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
          (Phrase.var (.tail .head)) (Phrase.var .head)
      have addSafe : Safe addVal Measure.Set.univ :=
        Safe.binary (.add (d := .nonneg) (e := .nonneg) rfl)
          (Safe.var (.tail .head)) (Safe.var .head)
      have innerSafe : Safe (Phrase.bind tailWeaken (Phrase.ret addVal)) Measure.Set.univ :=
        Safe.bind weakenSafe (Safe.ret addSafe)
      have wholeSafe : Safe (Phrase.bind code (Phrase.bind tailWeaken (Phrase.ret addVal)))
          Measure.Set.univ :=
        Safe.bind headSafe innerSafe
      refine ⟨wholeSafe, fun x value => ?_⟩
      obtain ⟨hw, hLaw, hFin⟩ := headReal x value
      obtain ⟨tw, tLaw, tFin⟩ := tailReal x value
      refine ⟨NNReal.add hw tw, ?_, ?_⟩
      · apply Space.Monad.Laws.embed_injective .prob (Space.Types.space (.real .nonneg))
        erw [Safe.Meaning.bind_embed_everywhere code (Phrase.bind tailWeaken (Phrase.ret addVal))
            wholeSafe headSafe innerSafe (value, encode x),
          hLaw, Space.Laws.embed_unit, SFinite.pure_bind]
        change Space.Monad.Laws.embed .prob (Space.Types.space (.real .nonneg))
            (Safe.Meaning.meaning (Phrase.bind tailWeaken (Phrase.ret addVal)) innerSafe
              (hw, value, encode x)) = _
        erw [Safe.Meaning.bind_embed_everywhere tailWeaken (Phrase.ret addVal) innerSafe
            weakenSafe (Safe.ret addSafe) (hw, value, encode x),
          Safe.Meaning.weaken (bound := .real .nonneg) tailCode tailSafe weakenSafe hw
            (value, encode x),
          tLaw, Space.Laws.embed_unit, SFinite.pure_bind]
        change Space.Monad.Laws.embed .prob (Space.Types.space (.real .nonneg))
            (Safe.Meaning.meaning (Phrase.ret addVal) (Safe.ret addSafe) (tw, hw, value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of addVal (Safe.ret addSafe) addSafe (tw, hw, value, encode x),
          Safe.Values.binary_apply (.add (d := .nonneg) (e := .nonneg) rfl)
            (Phrase.var (.tail .head)) (Phrase.var .head) addSafe
            (Safe.var (.tail .head)) (Safe.var .head) (tw, hw, value, encode x),
          Safe.Values.var_apply (context := .real .nonneg :: .real .nonneg :: point :: context)
            (.tail .head) (Safe.var (.tail .head)) (tw, hw, value, encode x),
          Safe.Values.var_apply (context := .real .nonneg :: .real .nonneg :: point :: context)
            .head (Safe.var .head) (tw, hw, value, encode x)]
        rfl
      · change ENNReal.add (ENNReal.finite hw) (ENNReal.finite tw) =
          ENNReal.add (w (value, x)) (sumWeights (tail.map Prod.snd) (value, x))
        rw [hFin, tFin]

private theorem subst_density_law {context : Ctx} {index point : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)}
    (countable : Key index) (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (fkKey : fk.key = countable)
    {code : Code (point :: index :: context) .prob (.real .nonneg)}
    {weight : Hom (QuasiBorel.Space.product (Space.Types.space point)
      (QuasiBorel.Space.product (Space.Types.space index) X)) SFinite.weightSpace}
    (realized : (Density.Law.codeDelivery (Weighted.Law.extendEncoding index encode) point).realizes
      code weight)
    (value : index.denote base) :
    (Density.Law.codeDelivery encode point).realizes
      (code.subst (liftSingle (FiniteKey.quote fk value)))
      (Hom.comp weight (QuasiBorel.Space.productMap (Hom.identity (Space.Types.space point))
        (QuasiBorel.Space.pair
          (Hom.constant X (Space.Types.space index)
            (Space.Comparison.ofAtomic countable.firstOrder value))
          (Hom.identity X)))) := by
  subst fkKey
  obtain ⟨codeSafe, codeLaw⟩ := realized
  have images : ∀ {ty : Ty} (boundVar : Var (point :: index :: context) ty),
      Safe (liftSingle (FiniteKey.quote (context := context) fk value) boundVar) Measure.Set.univ := by
    intro ty boundVar
    cases boundVar with
    | head => exact Safe.var .head
    | tail rest =>
        cases rest with
        | head =>
            exact Safe.rename _ (Renaming.weaken point)
              (Safe.of_pure (FiniteKey.quote_pure fk value) Measure.Set.univ)
        | tail inner => exact Safe.var (.tail inner)
  have subSafe : Safe (code.subst (liftSingle (FiniteKey.quote fk value))) Measure.Set.univ :=
    Safe.subst code (liftSingle (FiniteKey.quote fk value)) images codeSafe
  refine ⟨subSafe, fun x y => ?_⟩
  obtain ⟨w, hLaw, hFin⟩ := codeLaw (Space.Comparison.ofAtomic fk.key.firstOrder value, x) y
  refine ⟨w, ?_, hFin⟩
  have hSub : Safe.Meaning.meaning (code.subst (liftSingle (FiniteKey.quote fk value))) subSafe
        (y, encode x) =
      Safe.Meaning.meaning code codeSafe
        (y, Space.Comparison.ofAtomic fk.key.firstOrder value, encode x) := by
    refine Safe.Meaning.subst_at code codeSafe (liftSingle (FiniteKey.quote fk value)) images
      subSafe (y, encode x)
      (y, Space.Comparison.ofAtomic fk.key.firstOrder value, encode x) ?_
    intro ty boundVar
    cases boundVar with
    | head => exact Safe.Values.var_apply (context := point :: context) .head _ (y, encode x)
    | tail rest =>
        cases rest with
        | head =>
            have hRen := Safe.Meaning.rename_at (FiniteKey.quote fk value)
              (Safe.of_pure (FiniteKey.quote_pure fk value) Measure.Set.univ)
              (Renaming.weaken point) (images (.tail .head)) (y, encode x) (encode x) (fun _ => rfl)
            exact hRen.trans (finiteKey_quote_meaning fk value (encode x))
        | tail inner =>
            exact Safe.Values.var_apply (context := point :: context) (.tail inner) _ (y, encode x)
  exact hSub.trans hLaw

private theorem superpose_density_target_eq {context : Ctx} {index ty : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (Space.Types.environment context)} {countable : Key index}
    {body : Code (index :: context) .sfin ty}
    {reference : X.Carrier → SFinite.Law (Space.Types.space ty)}
    (finite : (infer countable).isSome = true)
    (bodySafe : Safe body Measure.Set.univ)
    (bodyWitness : Hom (QuasiBorel.Space.product (Space.Types.space ty)
      (QuasiBorel.Space.product (Space.Types.space index) X)) SFinite.weightSpace)
    (bodySat : ∀ p : (Space.Types.space index).Carrier × X.Carrier,
      Safe.Meaning.meaning body bodySafe (p.1, encode p.2) =
        SFinite.weight (Density.Law.sectionWeight bodyWitness p) (reference p.2))
    (safe : Safe (.superpose countable body) Measure.Set.univ) (x : X.Carrier) :
    let fk := (infer countable).get finite
    let fin := FiniteKey.finite fk
    let weights := fin.values.map fun value =>
      Hom.comp bodyWitness (QuasiBorel.Space.productMap (Hom.identity (Space.Types.space ty))
        (QuasiBorel.Space.pair
          (Hom.constant X (Space.Types.space index)
            (Space.Comparison.ofAtomic countable.firstOrder value))
          (Hom.identity X)))
    Safe.Meaning.meaning (.superpose countable body) safe (encode x) =
      SFinite.weight (Density.Law.sectionWeight (sumWeights weights) x) (reference x) := by
  intro fk fin weights
  apply SFinite.Law.ext
  rw [Safe.Meaning.superpose_everywhere countable body safe bodySafe,
    Space.Countable.superposeValue_apply, SFinite.Law.sum_val, SFinite.weight_val]
  have zeroDensity : Measure.IsDensity (Measure.zero (Space.Types.space ty).toMeasurable)
      (reference x).val (fun _ => ENNReal.zero) := by
    change Measure.zero (Space.Types.space ty).toMeasurable =
      (reference x).val.withDensity (fun _ => ENNReal.zero)
    apply Measure.ext
    intro s hs
    rw [Measure.withDensity_apply (reference x).val _ hs, Measure.lintegral_zero]
    exact Measure.zero_apply s
  have supDens := Kernel.density_superpose (reference x).val
    (fun position => (match (countable.enumeration base).decode position with
      | some value =>
          Safe.Meaning.meaning body bodySafe
            (Space.Comparison.ofAtomic countable.firstOrder value, encode x)
      | none => SFinite.zero (Space.Types.space ty)).val)
    (fun position y => match (countable.enumeration base).decode position with
      | some value =>
          bodyWitness (y, Space.Comparison.ofAtomic countable.firstOrder value, x)
      | none => ENNReal.zero)
    (fun position => by
      cases (countable.enumeration base).decode position with
      | none => exact ENNRealMeasurable.constant _ ENNReal.zero
      | some value =>
          exact SFinite.weight_measurable
            (Density.Law.sectionWeight bodyWitness
              (Space.Comparison.ofAtomic countable.firstOrder value, x)))
    (fun position => by
      cases (countable.enumeration base).decode position with
      | none => exact zeroDensity
      | some value =>
          change (Safe.Meaning.meaning body bodySafe
              (Space.Comparison.ofAtomic countable.firstOrder value, encode x)).val =
            (reference x).val.withDensity _
          rw [bodySat (Space.Comparison.ofAtomic countable.firstOrder value, x), SFinite.weight_val]
          rfl)
  refine supDens.trans (congrArg (reference x).val.withDensity (funext fun y => ?_))
  refine (ENNReal.tsum_congr fun position => ?_).trans
    ((Exact.Check.Enumeration.tsum_decode (countable.enumeration base) fin.lists
      (fun value => bodyWitness (y, Space.Comparison.ofAtomic countable.firstOrder value, x))).trans
      ((listSum_eq _).trans ?_))
  · cases (countable.enumeration base).decode position <;> rfl
  · change ENNReal.additiveLaws.listSum _ = sumWeights weights (y, x)
    rw [sumWeights_apply]
    simp only [weights, List.map_map]
    rfl

/-- Sum-D at arbitrary QBS encoding and result type (scalar delivery). -/
@[macro_inline, algorithm, trust_claim] def superposeDensityAt {context : Ctx} {index ty : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (Space.Types.environment context)}
    {countable : Key index} {body : Code (index :: context) .sfin ty}
    {reference : X.Carrier → SFinite.Law (Space.Types.space ty)}
    (finite : (infer countable).isSome = true := by rfl)
    (bodyAnswer : Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding index encode) ty
        (fun pair => reference pair.2))
      body) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty reference)
      (.superpose countable body) :=
  let fk := (infer countable).get finite
  let fin := FiniteKey.finite fk
  let exhibit : Scalar (ty :: context) :=
    sumScalars (fin.values.map fun value =>
      scalarInstantiateBeneath bodyAnswer.exhibit (fin.quote value) (fin.quote_pure value))
  ⟨exhibit, by
    obtain ⟨_, bodyWitness, ⟨bodySafe, rfl⟩, bodySat, bodyReal⟩ := bodyAnswer.holds
    let bodyW : Hom (QuasiBorel.Space.product (Space.Types.space ty)
        (QuasiBorel.Space.product (Space.Types.space index) X)) SFinite.weightSpace := bodyWitness
    have safe : Safe (.superpose countable body) Measure.Set.univ :=
      Safe.superpose countable (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have fkKey : fk.key = countable := infer_key_eq (Option.some_get finite).symm
    let weights := fin.values.map fun value =>
      Hom.comp bodyW (QuasiBorel.Space.productMap (Hom.identity (Space.Types.space ty))
        (QuasiBorel.Space.pair
          (Hom.constant X (Space.Types.space index)
            (Space.Comparison.ofAtomic countable.firstOrder value))
          (Hom.identity X)))
    refine ⟨_, sumWeights weights, Core.Law.lawDenotation _ safe, fun x =>
      superpose_density_target_eq finite bodySafe bodyW bodySat safe x, fun x y => ?_⟩
    dsimp only [exhibit]
    rw [sumScalars_eval_finite, sumWeights_apply]
    simp only [weights, List.map_map]
    refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun value _ => ?_)
    change ENNReal.finite ((scalarInstantiateBeneath bodyAnswer.exhibit (fin.quote value)
        (fin.quote_pure value)).eval (y, encode x)) =
      bodyW (y, Space.Comparison.ofAtomic countable.firstOrder value, x)
    rw [scalarInstantiateBeneath_eval bodyAnswer.exhibit (fin.quote value) (fin.quote_pure value)]
    erw [finiteKey_quote_meaning_of_eq countable fk fkKey value (encode x)]
    exact bodyReal (Space.Comparison.ofAtomic countable.firstOrder value, x) y⟩

/-- Sum-D at arbitrary QBS encoding and result type (code delivery). -/
@[macro_inline, algorithm, trust_claim] def superposeDensityCodeAt {context : Ctx} {index ty : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (Space.Types.environment context)}
    {countable : Key index} {body : Code (index :: context) .sfin ty}
    {reference : X.Carrier → SFinite.Law (Space.Types.space ty)}
    (finite : (infer countable).isSome = true := by rfl)
    (bodyAnswer : Core.Law.LawAnswer
      (Density.Law.densityCodeAt (Weighted.Law.extendEncoding index encode) ty
        (fun pair => reference pair.2))
      body) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference)
      (.superpose countable body) :=
  let fk := (infer countable).get finite
  let fin := FiniteKey.finite fk
  let exhibit : Code (ty :: context) .prob (.real .nonneg) :=
    sumDensityCodes (fin.values.map fun value =>
      bodyAnswer.exhibit.subst (liftSingle (fin.quote value)))
  ⟨exhibit, by
    obtain ⟨_, bodyWitness, ⟨bodySafe, rfl⟩, bodySat, bodyReal⟩ := bodyAnswer.holds
    let bodyW : Hom (QuasiBorel.Space.product (Space.Types.space ty)
        (QuasiBorel.Space.product (Space.Types.space index) X)) SFinite.weightSpace := bodyWitness
    have safe : Safe (.superpose countable body) Measure.Set.univ :=
      Safe.superpose countable (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have fkKey : fk.key = countable := infer_key_eq (Option.some_get finite).symm
    let entries : List (Code (ty :: context) .prob (.real .nonneg) ×
        Hom (QuasiBorel.Space.product (Space.Types.space ty) X) SFinite.weightSpace) :=
      fin.values.map fun value =>
        (bodyAnswer.exhibit.subst (liftSingle (fin.quote value)),
          Hom.comp bodyW (QuasiBorel.Space.productMap (Hom.identity (Space.Types.space ty))
            (QuasiBorel.Space.pair
              (Hom.constant X (Space.Types.space index)
                (Space.Comparison.ofAtomic countable.firstOrder value))
              (Hom.identity X))))
    have mapFst : entries.map Prod.fst =
        fin.values.map fun value => bodyAnswer.exhibit.subst (liftSingle (fin.quote value)) := by
      simp [entries, List.map_map]
    have mapSnd : entries.map Prod.snd =
        fin.values.map fun value =>
          Hom.comp bodyW (QuasiBorel.Space.productMap (Hom.identity (Space.Types.space ty))
            (QuasiBorel.Space.pair
              (Hom.constant X (Space.Types.space index)
                (Space.Comparison.ofAtomic countable.firstOrder value))
              (Hom.identity X))) := by
      simp [entries, List.map_map]
    have realized := sumDensityCodes_law (encode := encode) entries (fun entry mem => by
      obtain ⟨value, _, rfl⟩ := List.mem_map.mp mem
      exact subst_density_law countable fk fkKey bodyReal value)
    rw [mapFst, mapSnd] at realized
    refine ⟨_, sumWeights (fin.values.map fun value =>
        Hom.comp bodyW (QuasiBorel.Space.productMap (Hom.identity (Space.Types.space ty))
          (QuasiBorel.Space.pair
            (Hom.constant X (Space.Types.space index)
              (Space.Comparison.ofAtomic countable.firstOrder value))
            (Hom.identity X)))),
      Core.Law.lawDenotation _ safe,
      fun x => superpose_density_target_eq finite bodySafe bodyW bodySat safe x,
      realized⟩⟩

end LawDensity

end RePPL.Inference.Weighted.Cells.Superpose

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
