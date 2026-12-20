module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Density.Distributions.GeometricLaw
public import RePPL.Distributions.Functions.LogComplement
public import RePPL.Inference.Density.Request
public import RePPL.Inference.Exact.Deterministic
import RePPL.Inference.Density.Registry
public import RePPL.Distributions.Count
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

/-! # The geometric mass

The geometric law is the counting measure on `ℕ` with density
`Count.Geometric.mass p`, by its definition, so a call's mass certificate needs
only the safe call's kernel (`geometric_kernel`). The certificate is stated against
the stock reference on `ℕ`, the counting measure (`Count.counting_stock`).

A model scores an observed count with the Church function `geometricMass`, and
`massValue` is its body at any success probability. The body reads
`(1 - p)^k` as `e^(k log(1 - p))` where `1 - p` is positive, through
`toPositive?`, and as zero past `k = 0` where it is not, so it agrees with
the mass at every `p` in the unit interval and every count (`mass_eval`).

The mass expressions use the library's total extension at zero, which is the
Dirac mass at zero. They do not describe the raw sampler's zero law at that
parameter. The registered certificate describes a safely promoted call, whose
safety forces its actual success parameter to be positive.

The log mass `log p + k log(1 - p)` is the logarithm of the mass on its support
(`geometricLogMass_realizes`). It has no registry kind yet, so it stays a tagged
claim.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Geometric

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Countable RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Request RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm
open Probability.Analysis.Real.SignedSeries (power power_zero power_succ power_nonnegative)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-! ### The mass as Church code -/

/-- The geometric mass at a success probability, read at the count at the head
of the context: `p` at count zero (one at `p = 0`), `p e^(k log(1 - p))` where
`1 - p` is positive, and zero otherwise. -/
@[trust_claim] def massValue (success : context ⊢ 𝕀) : (context, ℕ) ⊢ ℝ≥0 :=
  let successAfterGap := (success.weaken .nat).weaken (.real .aboveMinusOne)
  ch% count ⊢
    if count == 0 then
      if 0 < toReal success then (success : ℝ≥0) else 1
    else match toAboveMinusOne? (-toReal success) with
      | inl rejected => 0
      | inr gap => (successAfterGap : ℝ≥0) * toNNReal (exp (toReal count * log1p gap) : ℝ>0)

/-- The mass value at a delivered success probability, as a delivered value
over the count. -/
@[trust_claim] def mass (success : ChurchValue environment (.real .unitInterval)) :
    ChurchValue (FirstOrderContext.cons .nat environment) (.real .nonneg) where
  value := massValue success.value
  evidence :=
    ⟨_,
      ValueMeasurable.ite
        (ValueMeasurable.binary .natEq (ValueMeasurable.var _ .head) (ValueMeasurable.nat _ _))
        (ValueMeasurable.ite
          (ValueMeasurable.binary (.lt .all) (ValueMeasurable.literal _ (.real .all) ⟨0,
                by decide⟩)
            (ValueMeasurable.unary (.widen (e := .all) rfl)
              (success.weaken .nat).evidence.measurable))
          (ValueMeasurable.unary (.widen rfl) (success.weaken .nat).evidence.measurable)
          (ValueMeasurable.literal _ (.real .nonneg) ⟨1,
              by decide⟩))
        (ValueMeasurable.sumCases .unit (.real .aboveMinusOne)
          (ValueMeasurable.unary (.classify .aboveMinusOne)
            (ValueMeasurable.unary .neg
              (ValueMeasurable.unary (.widen (e := .all) rfl)
                (success.weaken .nat).evidence.measurable)))
          (ValueMeasurable.literal _ (.real .nonneg) ⟨0,
              by decide⟩)
          (ValueMeasurable.binary (.mul rfl)
            (ValueMeasurable.unary (.widen rfl)
              ((success.weaken .nat).weaken (.real .aboveMinusOne)).evidence.measurable)
            (ValueMeasurable.unary (.widen rfl)
              (ValueMeasurable.unary .exp
                (ValueMeasurable.binary (.mul rfl)
                  (ValueMeasurable.unary .natToReal (ValueMeasurable.var _ (.tail .head)))
                  (ValueMeasurable.unary .log1p (ValueMeasurable.var _ .head)))))))⟩

/-- `e^(k log q)` is `q^k` at a positive `q`. -/
private theorem exp_count_log {failure : Carrier} (positive : lt zero failure) (count : Nat) :
    Probability.Analysis.exp (mul (selection.ofRat (count : Rat)) (logIntegral failure)) =
      power failure count := by
  rw [← Probability.Analysis.rpow_of_positive positive, Probability.Analysis.rpow_nat positive.1]

/-- A success probability whose failure probability is not positive is one. -/
private theorem unit_of_not_inside (success : UnitInterval)
    (inside : ¬lt zero (sub one success.val)) : success.val = one :=
  le_antisymm success.property.2 (not_lt_iff_le.mp fun below => inside (sub_positive_iff.mpr below))

/-- The mass value is Probability's geometric mass at every success probability in
the unit interval and every count. -/
@[trust_claim] theorem mass_eval (success : ChurchValue environment (.real .unitInterval))
    (count : Nat) (input : Env base context) :
    (mass success).eval (count, input) =
      Probability.Analysis.Count.Geometric.mass (success.eval input).val count := by
  have read : ∀ pure,
      Phrase.eval base (Phrase.weaken Ty.nat success.value) pure (count, input) =
        success.eval input := fun _ => success.weaken_eval .nat count input
  have readTwice : ∀ (pure) (point : base.Refined .aboveMinusOne),
      Phrase.eval base (Phrase.weaken (Ty.real .aboveMinusOne) (Phrase.weaken Ty.nat success.value))
          pure (point, count, input) = success.eval input := fun _ point =>
            ((success.weaken .nat).weaken_eval (.real .aboveMinusOne) point (count, input)).trans
              (success.weaken_eval .nat count input)
  have pure : Pure (massValue success.value) := (mass success).evidence.pure
  have unfolding : ∀ {first second : (context, ℕ) ⊢ ℝ≥0} (same : first = second)
      (evidence : Pure first),
      first.eval base evidence (count, input) =
        second.eval base (same ▸ evidence) (count, input) := by
    intro first second same evidence
    subst same
    rfl
  rw [show (mass success).eval (count, input) =
      (massValue success.value).eval base pure (count, input)
      from rfl,
    unfolding (massValue.eq_1 success.value) pure]
  generalize probability : success.eval input = p at read readTwice
  simp only [phrase_eval, read, readTwice, UnaryOp.eval, LiteralForm.denote]
  cases count with
  | zero =>
      have zeroTest : BinaryOp.eval base BinaryOp.natEq
            (Var.get base Var.head (((0 : Nat) : Ty.nat.denote base), input))
            ((0 : Nat) : Ty.nat.denote base) = true := rfl
      simp only [zeroTest]
      by_cases positive : lt zero p.val
      · have test : base.lt (base.rat 0) p.val = true := by
          show Probability.Measure.boolIndicator (fun point => lt point p.val) (selection.ofRat 0) =
            true
          simp only [Probability.Measure.boolIndicator, decide_eq_true_eq]
          rw [ofRat_zero]
          exact positive
        simp only [test]
        rw [Probability.Analysis.Count.Geometric.mass_of_positive positive, power_zero, mul_one]
        apply NNReal.ext
        show p.val = _
        rw [NNReal.toReal_ofReal p.property.1]
      · have test : base.lt (base.rat 0) p.val = false := by
          show Probability.Measure.boolIndicator (fun point => lt point p.val) (selection.ofRat 0) =
            false
          simp only [Probability.Measure.boolIndicator, decide_eq_false_iff_not]
          rw [ofRat_zero]
          exact positive
        simp only [test]
        rw [Probability.Analysis.Count.Geometric.mass_of_nonpositive positive, ite_eq_left rfl]
        exact NNReal.ofRat_one
  | succ count =>
      have succTest : BinaryOp.eval base BinaryOp.natEq
            (Var.get base Var.head (((count + 1 : Nat) : Ty.nat.denote base), input))
            ((0 : Nat) : Ty.nat.denote base) = false := rfl
      simp only [succTest]
      by_cases inside : lt zero (sub one p.val)
      · have chosen : base.classify .aboveMinusOne (base.neg p.val) =
            .inr ⟨base.neg p.val,
              (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff p.val).mpr inside⟩ :=
          classify_of_holds _
        simp only [chosen]
        apply NNReal.ext
        change mul p.val (Probability.Analysis.exp
          (mul (selection.ofRat ((count + 1 : Nat) : Rat))
            (logIntegral (add (selection.ofRat 1) (neg p.val))))) = _
        rw [ofRat_one, ← sub_eq_add_neg, exp_count_log inside]
        by_cases positive : lt zero p.val
        · rw [Probability.Analysis.Count.Geometric.mass_of_positive positive,
            NNReal.toReal_ofReal (mul_nonnegative p.property.1 (power_nonnegative inside.1 _))]
        · rw [Probability.Analysis.Count.Geometric.mass_of_nonpositive positive,
            ite_eq_right (Nat.succ_ne_zero count),
            le_antisymm (not_lt_iff_le.mp positive) p.property.1, zero_mul]
          rfl
      · have chosen : base.classify .aboveMinusOne (base.neg p.val) = .inl () :=
          classify_of_not_holds (fun holds =>
            inside ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff p.val).mp holds))
        simp only [chosen]
        have unit := unit_of_not_inside p inside
        rw [unit, Probability.Analysis.Count.Geometric.mass_of_positive one_positive, sub_self,
          power_succ, zero_mul, mul_zero, NNReal.ofReal_zero]
        exact NNReal.ofRat_zero

/-- The mass as a Church function of a success probability and a count, which a
model calls to score an observed count. -/
@[trust_claim] def geometricMass : Val [.nat, .real .unitInterval] (.real .nonneg) :=
  massValue (ch% success ⊢ success)

/-! ### At a call -/

/-- The geometric mass at a call's success probability, at every encoded point. -/
noncomputable def geometricCallMass (argument : context ⊢ 𝕀)
    (evidence : ValueEvidence environment (.real .unitInterval) argument)
    (encode : α → Env base context) : α → Nat → ENNReal :=
  fun parameter count =>
    ENNReal.finite (Probability.Analysis.Count.Geometric.mass
      (argument.eval base evidence.pure (encode parameter)).val count)

/-- A call's mass is jointly measurable: it is the measurable mass value at the
call's success probability. -/
@[trust_claim] theorem geometricCallMass_measurable (argument : context ⊢ 𝕀)
    (evidence : ValueEvidence environment (.real .unitInterval) argument)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source (Space.discrete Nat))
      (fun pair => geometricCallMass argument evidence encode pair.1 pair.2) := by
  refine (congrArg (ENNRealMeasurable _) (funext fun pair => ?_)).mp (ennreal_of_nnreal_measurable
    (fun {region} measured =>
      (MeasurableMap.comp (mass ⟨argument, evidence⟩).evidence.measurable
          (Space.pair_measurable (Space.second_measurable source (Space.discrete Nat))
            (MeasurableMap.comp measurable (Space.first_measurable source (Space.discrete Nat)))))
        (by
          change (realSpace .nonneg).Measurable region

          exact measured)))
  exact congrArg ENNReal.finite (mass_eval ⟨argument, evidence⟩ pair.2 (encode pair.1))

/-- The mass of a safe promoted call against counting at every encoded
point. The call's safety excludes zero success; certain success is included.
No global promoted probability reading is assumed. -/
@[church, trust_claim]
noncomputable def geometricCallCertificate {argument : context ⊢ 𝕀}
    (evidence : ValueEvidence environment (.real .unitInterval) argument)
    (argumentSafe : Meaning.Safe argument Probability.Measure.Set.univ)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (ch% RePPL.Distributions.Geometric.Code.geometric argument : Code context .prob .nat))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (meaning.kernel.precomp encode measurable)
      (Kernel.const source (Carrier.Stock.Discrete.discrete Enumeration.nat).measure) where
  density := geometricCallMass argument evidence encode
  density_measurable := geometricCallMass_measurable argument evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (meaning.kernel (encode parameter)) _ _
    rw [RePPL.Distributions.Geometric.Kernel.geometric_kernel evidence.pure argumentSafe meaning,
      RePPL.Distributions.Count.counting_stock]
    rfl

/-- A call's mass as Church code: `massValue` at the call's success
probability. -/
@[church, macro_inline, trust_claim]
def geometricCallRealizer {argument : context ⊢ 𝕀}
    {evidence : ValueEvidence environment (.real .unitInterval) argument}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment .nat encode)
      (geometricCallMass argument evidence encode) :=
  densityCodeRealizer (mass ⟨argument, evidence⟩).toCode
    (fun pair => (mass ⟨argument, evidence⟩).eval (densityEncode encode pair))
    ((mass ⟨argument, evidence⟩).toCode_realizes fun _ => rfl) (fun parameter count =>
      congrArg ENNReal.finite (mass_eval ⟨argument, evidence⟩ count (encode parameter)))

/-! ### The log mass -/

/-- The log mass as Church code over a count and a success probability,
`log p + k log(1 - p)`, each logarithm read where its argument is positive and
zero elsewhere. At either degenerate library boundary with `k > 0`, the
mass is zero and the zero arm is not the log of the mass: the function makes
no claim there. The library extension at `p = 0, k = 0` is an auxiliary
mathematical value, not a probability claim for the sampler. -/
@[trust_claim] def geometricLogMass : Val [.nat, .real .unitInterval] (.real .all) :=
  let complement : Val [.nat, .real .unitInterval] (.real .all) :=
    RePPL.Distributions.Functions.LogComplement.logComplement.instantiate (ch% success, count ⊢ toReal success)
  ch% success, count ⊢
    (match toPositive? (toReal success) with
      | inl rejected => 0
      | inr positive => log positive) + toReal count * complement

/-- Where the mass is positive, the code is its logarithm. -/
@[trust_claim] theorem geometricLogMass_realizes (pure : Pure geometricLogMass)
    (success : base.Refined .unitInterval) (count : Nat)
    (support : lt zero (Probability.Analysis.Count.Geometric.mass success.val count).toReal) :
    (geometricLogMass.eval base pure (count, success, ())).val =
      logIntegral (Probability.Analysis.Count.Geometric.mass success.val count).toReal := by
  have complementRead : ∀ evidence,
      ((RePPL.Distributions.Functions.LogComplement.logComplement.instantiate (.widen (e := .all) rfl
            (.var (.tail .head)) : Val [.nat, .real .unitInterval] (.real .all))).eval
          base evidence (count, success, ())).val =
        Sum.elim (fun _ => selection.ofRat 0) (fun positive => logIntegral positive.val)
          (base.classify .positive (sub one success.val)) := fun evidence => by
    rw [RePPL.Distributions.Functions.LogComplement.logComplement_eval _ rfl evidence (count, success, ())]
    simp only [phrase_eval, UnaryOp.eval, Var.get]
  simp only [geometricLogMass, complementRead, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval,
    LiteralForm.denote]
  by_cases positive : lt zero success.val
  · have chosen : base.classify .positive success.val = .inr ⟨success.val, positive⟩ :=
      toPositive_of_positive positive
    simp only [chosen]
    rw [Probability.Analysis.Count.Geometric.mass_of_positive positive] at support ⊢
    by_cases inside : lt zero (sub one success.val)
    · have failure : base.classify .positive (sub one success.val) =
          .inr ⟨sub one success.val, inside⟩ := toPositive_of_positive inside
      simp only [failure]
      show add (logIntegral success.val)
          (mul (selection.ofRat (count : Rat)) (logIntegral (sub one success.val))) = _
      rw [NNReal.toReal_ofReal (mul_nonnegative success.property.1 (power_nonnegative inside.1 _)),
        log_mul _ _ positive
          (by rw [← exp_count_log inside]; exact Probability.Analysis.exp_positive _),
        ← exp_count_log inside, Probability.Analysis.log_exp]
    · have failure : base.classify .positive (sub one success.val) = .inl () :=
        toPositive_of_not_positive inside
      simp only [failure]
      cases count with
      | zero =>
          show add (logIntegral success.val)
              (mul (selection.ofRat ((0 : Nat) : Rat)) (selection.ofRat 0)) = _
          rw [power_zero, mul_one, NNReal.toReal_ofReal success.property.1, ofRat_zero, mul_zero,
            add_zero]
      | succ count =>
          rw [unit_of_not_inside success inside, sub_self, power_succ, zero_mul, mul_zero,
            NNReal.toReal_ofReal (le_refl zero)] at support
          exact absurd support (lt_irrefl zero)
  · have chosen : base.classify .positive success.val = .inl () :=
      toPositive_of_not_positive positive
    simp only [chosen]
    rw [Probability.Analysis.Count.Geometric.mass_of_nonpositive positive] at support ⊢
    cases count with
    | zero =>
        have origin : success.val = zero :=
          le_antisymm (not_lt_iff_le.mp positive) success.property.1
        have failure : base.classify .positive (sub one success.val) =
            .inr ⟨sub one success.val, by rw [origin, sub_zero]; exact one_positive⟩ :=
          toPositive_of_positive _
        simp only [failure, ↓reduceIte]
        show add (selection.ofRat 0)
            (mul (selection.ofRat ((0 : Nat) : Rat)) (logIntegral (sub one success.val))) = _
        rw [origin, sub_zero, log_one, mul_zero, ofRat_zero, add_zero]
        exact log_one.symm
    | succ count =>
        rw [ite_eq_right (Nat.succ_ne_zero count)] at support
        exact absurd support (lt_irrefl zero)

end RePPL.Inference.Density.Distributions.Geometric

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
