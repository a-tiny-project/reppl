import RePPL.Distributions.Geometric.Law
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Registry
import RePPL.Ch.Stock
import RePPL.Distributions.Count
import Trust.Claim

/-! # The geometric mass

The geometric law is the counting measure on `ℕ` with density
`Count.Geometric.mass p`, by its definition, so a call's mass certificate needs
only the call's kernel (`geometric_kernel`). The certificate is stated against
the stock reference on `ℕ`, the counting measure (`Count.counting_stock`).

A model scores an observed count with the Church function `geometricMass`, and
`massValue` is its body at any success probability. The body reads
`(1 - p)^k` as `e^(k log(1 - p))` where `1 - p` is positive, through
`toPositive?`, and as zero past `k = 0` where it is not, so it agrees with
the mass at every `p` in the unit interval and every count (`mass_eval`).

The log mass `log p + k log(1 - p)` is the logarithm of the mass on its support
(`geometricLogMass_realizes`). It has no registry kind yet, so it stays a tagged
claim.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Geometric

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Logarithm
open Problib.Analysis.Real.SignedSeries (power power_zero power_succ power_nonnegative)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-! ### The mass as Church code -/

/-- The geometric mass at a success probability, read at the count at the head
of the context: `p` at count zero (one at `p = 0`), `p e^(k log(1 - p))` where
`1 - p` is positive, and zero otherwise. -/
@[trust_claim] def massValue (success : context ⊢ 𝕀) : (context, ℕ) ⊢ ℝ≥0 :=
  .ite (.natEq (.var .head) (.nat 0))
    (.ite (.realLt (.real 0) (.intervalToReal (success.weaken .nat)))
      (.intervalToNNReal (success.weaken .nat)) (.nnrat 1))
    (.valueSumCases (.toPositive (.realSub (.real 1) (.intervalToReal (success.weaken .nat))))
      (.nnrat 0)
      (.nnrealMul (.intervalToNNReal ((success.weaken .nat).weaken .positive))
        (.positiveToNNReal (.expPositive
          (.realMul (.natToReal (.var (.tail .head))) (.logPositive (.var .head)))))))

/-- The mass value at a delivered success probability, as a delivered value
over the count. -/
@[trust_claim] def mass (success : ChurchValue environment .unitInterval) :
    ChurchValue (FirstOrderContext.cons .nat environment) .nnreal where
  value := massValue success.value
  evidence :=
    ⟨_, ValueMeasurable.ite
      (ValueMeasurable.natEq (ValueMeasurable.var _ .head) (ValueMeasurable.nat _ _))
      (ValueMeasurable.ite
        (ValueMeasurable.realLt (ValueMeasurable.real _ _)
          (ValueMeasurable.intervalToReal (success.weaken .nat).evidence.measurable))
        (ValueMeasurable.intervalToNNReal (success.weaken .nat).evidence.measurable)
        (ValueMeasurable.nnrat _ _))
      (ValueMeasurable.sumCases FirstOrder.unit FirstOrder.positive
        (ValueMeasurable.toPositive (ValueMeasurable.realSub (ValueMeasurable.real _ _)
          (ValueMeasurable.intervalToReal (success.weaken .nat).evidence.measurable)))
        (ValueMeasurable.nnrat _ _)
        (ValueMeasurable.nnrealMul
          (ValueMeasurable.intervalToNNReal
            ((success.weaken .nat).weaken .positive).evidence.measurable)
          (ValueMeasurable.positiveToNNReal (ValueMeasurable.expPositive
            (ValueMeasurable.realMul (ValueMeasurable.natToReal (ValueMeasurable.var _ (.tail .head)))
              (ValueMeasurable.logPositive (ValueMeasurable.var _ .head)))))))⟩

/-- `e^(k log q)` is `q^k` at a positive `q`. -/
private theorem exp_count_log {failure : Carrier} (positive : lt zero failure) (count : Nat) :
    Problib.Analysis.exp (mul (selection.ofRat (count : Rat)) (logIntegral failure)) =
      power failure count := by
  rw [← Problib.Analysis.rpow_of_positive positive, Problib.Analysis.rpow_nat positive.1]

/-- A success probability whose failure probability is not positive is one. -/
private theorem unit_of_not_inside (success : UnitInterval) (inside : ¬lt zero (sub one success.val)) :
    success.val = one :=
  le_antisymm success.property.2 (not_lt_iff_le.mp fun below => inside (sub_positive_iff.mpr below))

/-- The mass value is Problib's geometric mass at every success probability in
the unit interval and every count. -/
@[trust_claim] theorem mass_eval (success : ChurchValue environment .unitInterval) (count : Nat)
    (input : Env base context) :
    (mass success).eval (count, input) =
      Problib.Analysis.Count.Geometric.mass (success.eval input).val count := by
  have read : ∀ pure, Phrase.eval base (Phrase.weaken Ty.nat success.value) pure (count, input) =
      success.eval input := fun _ => success.weaken_eval .nat count input
  have readTwice : ∀ (pure) (point : base.positive),
      Phrase.eval base (Phrase.weaken Ty.positive (Phrase.weaken Ty.nat success.value)) pure
        (point, count, input) = success.eval input :=
    fun _ point => ((success.weaken .nat).weaken_eval .positive point (count, input)).trans
      (success.weaken_eval .nat count input)
  generalize probability : success.eval input = p at read readTwice
  simp only [mass, massValue, ChurchValue.eval, Phrase.eval, read, readTwice]
  cases count with
  | zero =>
      have zeroTest : BinaryOp.eval base BinaryOp.natEq
          (Var.get base Var.head (((0 : Nat) : Ty.nat.denote base), input))
          ((0 : Nat) : Ty.nat.denote base) = true := rfl
      simp only [zeroTest]
      by_cases positive : lt zero p.val
      · have test : BinaryOp.eval base BinaryOp.realLt (base.realLiteral 0)
            (UnaryOp.eval base UnaryOp.intervalToReal p) = true := by
          show Problib.Measure.boolIndicator (fun point => lt point p.val) (selection.ofRat 0) = true
          simp only [Problib.Measure.boolIndicator, decide_eq_true_eq]
          rw [ofRat_zero]
          exact positive
        simp only [test]
        rw [Problib.Analysis.Count.Geometric.mass_of_positive positive, power_zero, mul_one]
        apply NNReal.ext
        show p.val = _
        rw [NNReal.toReal_ofReal p.property.1]
      · have test : BinaryOp.eval base BinaryOp.realLt (base.realLiteral 0)
            (UnaryOp.eval base UnaryOp.intervalToReal p) = false := by
          show Problib.Measure.boolIndicator (fun point => lt point p.val) (selection.ofRat 0) = false
          simp only [Problib.Measure.boolIndicator, decide_eq_false_iff_not]
          rw [ofRat_zero]
          exact positive
        simp only [test]
        rw [Problib.Analysis.Count.Geometric.mass_of_nonpositive positive, ite_eq_left rfl]
        exact NNReal.ofRat_one
  | succ count =>
      have succTest : BinaryOp.eval base BinaryOp.natEq
          (Var.get base Var.head (((count + 1 : Nat) : Ty.nat.denote base), input))
          ((0 : Nat) : Ty.nat.denote base) = false := rfl
      have gap : BinaryOp.eval base BinaryOp.realSub (base.realLiteral 1)
          (UnaryOp.eval base UnaryOp.intervalToReal p) = sub one p.val := by
        show sub (selection.ofRat 1) p.val = _
        rw [ofRat_one]
      simp only [succTest, gap]
      by_cases inside : lt zero (sub one p.val)
      · have chosen : UnaryOp.eval base UnaryOp.toPositive (sub one p.val) =
            .inr ⟨sub one p.val, inside⟩ := toPositive_of_positive inside
        simp only [chosen]
        apply NNReal.ext
        show mul p.val (Problib.Analysis.exp
          (mul (selection.ofRat ((count + 1 : Nat) : Rat)) (logIntegral (sub one p.val)))) = _
        rw [exp_count_log inside]
        by_cases positive : lt zero p.val
        · rw [Problib.Analysis.Count.Geometric.mass_of_positive positive,
            NNReal.toReal_ofReal (mul_nonnegative p.property.1 (power_nonnegative inside.1 _))]
        · rw [Problib.Analysis.Count.Geometric.mass_of_nonpositive positive,
            ite_eq_right (Nat.succ_ne_zero count),
            le_antisymm (not_lt_iff_le.mp positive) p.property.1, zero_mul]
          rfl
      · have chosen : UnaryOp.eval base UnaryOp.toPositive (sub one p.val) = .inl () :=
          toPositive_of_not_positive inside
        simp only [chosen]
        have unit := unit_of_not_inside p inside
        rw [unit, Problib.Analysis.Count.Geometric.mass_of_positive one_positive, sub_self,
          power_succ, zero_mul, mul_zero, NNReal.ofReal_zero]
        exact NNReal.ofRat_zero

/-- The mass as a Church function of a success probability and a count, which a
model calls to score an observed count. -/
@[trust_claim] def geometricMass : Val [.nat, .unitInterval] .nnreal :=
  massValue (.var .head)

/-! ### At a call -/

/-- The geometric mass at a call's success probability, at every encoded point. -/
noncomputable def geometricCallMass (argument : context ⊢ 𝕀)
    (evidence : ValueEvidence environment .unitInterval argument) (encode : α → Env base context) :
    α → Nat → ENNReal :=
  fun parameter count => ENNReal.finite (Problib.Analysis.Count.Geometric.mass
    (argument.eval base evidence.pure (encode parameter)).val count)

/-- A call's mass is jointly measurable: it is the measurable mass value at the
call's success probability. -/
@[trust_claim] theorem geometricCallMass_measurable (argument : context ⊢ 𝕀)
    (evidence : ValueEvidence environment .unitInterval argument) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source (Space.discrete Nat))
      (fun pair => geometricCallMass argument evidence encode pair.1 pair.2) := by
  refine (congrArg (ENNRealMeasurable _) (funext fun pair => ?_)).mp
    (ennreal_of_nnreal_measurable (MeasurableMap.comp (mass ⟨argument, evidence⟩).evidence.measurable
      (Space.pair_measurable (Space.second_measurable source (Space.discrete Nat))
        (MeasurableMap.comp measurable (Space.first_measurable source (Space.discrete Nat))))))
  exact congrArg ENNReal.finite (mass_eval ⟨argument, evidence⟩ pair.2 (encode pair.1))

/-- The mass of `geometric argument` against counting, at every encoded point,
stated over the call's first-order kernel. It reads that kernel through
`geometric_kernel`. -/
@[church, trust_claim]
noncomputable def geometricCallCertificate {argument : context ⊢ 𝕀}
    (evidence : ValueEvidence environment .unitInterval argument)
    (meaning : HigherOrder.FirstOrderInterpretation environment .nat (call argument))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (meaning.kernel.precomp encode measurable)
      (Kernel.const source (Stock.discrete Enumeration.nat).measure) where
  density := geometricCallMass argument evidence encode
  density_measurable := geometricCallMass_measurable argument evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (meaning.kernel (encode parameter)) _ _
    rw [geometric_kernel evidence.pure meaning, RePPL.Distributions.Count.counting_stock]
    rfl

/-- A call's mass as Church code: `massValue` at the call's success
probability. -/
@[church, macro_inline, trust_claim]
def geometricCallRealizer {argument : context ⊢ 𝕀}
    {evidence : ValueEvidence environment .unitInterval argument} {encode : α → Env base context} :
    Realizer (churchDensityCode environment .nat encode)
      (geometricCallMass argument evidence encode) :=
  densityCodeRealizer (mass ⟨argument, evidence⟩).toCode
    (fun pair => (mass ⟨argument, evidence⟩).eval (densityEncode encode pair))
    ((mass ⟨argument, evidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter count => congrArg ENNReal.finite (mass_eval ⟨argument, evidence⟩ count
      (encode parameter)))

/-! ### The log mass -/

/-- The log mass as Church code over a count and a success probability,
`log p + k log(1 - p)`, each logarithm read where its argument is positive and
zero elsewhere. -/
@[trust_claim] def geometricLogMass : Val [.nat, .unitInterval] .real :=
  .realAdd
    (.valueSumCases (.toPositive (.intervalToReal (.var (.tail .head)))) (.real 0)
      (.logPositive (.var .head)))
    (.realMul (.natToReal (.var .head))
      (.valueSumCases (.toPositive (.realSub (.real 1) (.intervalToReal (.var (.tail .head)))))
        (.real 0) (.logPositive (.var .head))))

/-- Where the mass is positive, the code is its logarithm. -/
@[trust_claim] theorem geometricLogMass_realizes (pure : Pure geometricLogMass)
    (success : base.unitInterval) (count : Nat)
    (support : lt zero (Problib.Analysis.Count.Geometric.mass success.val count).toReal) :
    geometricLogMass.eval base pure (count, success, ()) =
      logIntegral (Problib.Analysis.Count.Geometric.mass success.val count).toReal := by
  have read : UnaryOp.eval base UnaryOp.intervalToReal (Var.get base (Var.tail Var.head)
      ((count, success, ()) : Env base [.nat, .unitInterval])) = success.val := rfl
  have gap : BinaryOp.eval base BinaryOp.realSub (base.realLiteral 1) success.val =
      sub one success.val := by
    show sub (selection.ofRat 1) success.val = _
    rw [ofRat_one]
  simp only [geometricLogMass, Phrase.eval, read, gap]
  by_cases positive : lt zero success.val
  · have chosen : UnaryOp.eval base UnaryOp.toPositive success.val =
        .inr ⟨success.val, positive⟩ := toPositive_of_positive positive
    simp only [chosen]
    rw [Problib.Analysis.Count.Geometric.mass_of_positive positive] at support ⊢
    by_cases inside : lt zero (sub one success.val)
    · have failure : UnaryOp.eval base UnaryOp.toPositive (sub one success.val) =
          .inr ⟨sub one success.val, inside⟩ := toPositive_of_positive inside
      simp only [failure]
      show add (logIntegral success.val)
        (mul (selection.ofRat (count : Rat)) (logIntegral (sub one success.val))) = _
      rw [NNReal.toReal_ofReal (mul_nonnegative success.property.1 (power_nonnegative inside.1 _)),
        log_mul _ _ positive (by rw [← exp_count_log inside]; exact Problib.Analysis.exp_positive _),
        ← exp_count_log inside, Problib.Analysis.log_exp]
    · have failure : UnaryOp.eval base UnaryOp.toPositive (sub one success.val) = .inl () :=
        toPositive_of_not_positive inside
      simp only [failure]
      cases count with
      | zero =>
          show add (logIntegral success.val) (mul (selection.ofRat ((0 : Nat) : Rat))
            (selection.ofRat 0)) = _
          rw [power_zero, mul_one, NNReal.toReal_ofReal success.property.1, ofRat_zero, mul_zero,
            add_zero]
      | succ count =>
          rw [unit_of_not_inside success inside, sub_self, power_succ, zero_mul, mul_zero,
            NNReal.toReal_ofReal (le_refl zero)] at support
          exact absurd support (lt_irrefl zero)
  · have chosen : UnaryOp.eval base UnaryOp.toPositive success.val = .inl () :=
      toPositive_of_not_positive positive
    simp only [chosen]
    rw [Problib.Analysis.Count.Geometric.mass_of_nonpositive positive] at support ⊢
    cases count with
    | zero =>
        have origin : success.val = zero :=
          le_antisymm (not_lt_iff_le.mp positive) success.property.1
        have failure : UnaryOp.eval base UnaryOp.toPositive (sub one success.val) =
            .inr ⟨sub one success.val, by rw [origin, sub_zero]; exact one_positive⟩ :=
          toPositive_of_positive _
        simp only [failure, ↓reduceIte]
        show add (selection.ofRat 0) (mul (selection.ofRat ((0 : Nat) : Rat))
          (logIntegral (sub one success.val))) = _
        rw [origin, sub_zero, log_one, mul_zero, ofRat_zero, add_zero]
        exact log_one.symm
    | succ count =>
        rw [ite_eq_right (Nat.succ_ne_zero count)] at support
        exact absurd support (lt_irrefl zero)

end RePPL.Distributions.Geometric
