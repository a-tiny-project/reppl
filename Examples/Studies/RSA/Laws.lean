module
import RePPL.Inference.Density.Likelihood
public import RePPL.Inference.Exact.Inner.Client
import RePPL.Inference.Core.Tactic.LoadFault
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.RSA
import RePPL.Inference.Exact.Inner
public import RePPL.Inference.Exact.Inner.Readiness
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Meaning.Safe.Call
public import Probability.Analysis.Exponential
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
meta import RePPL.Inference.Exact.Inner
meta import RePPL.Meta.Kernel

@[expose] public section

set_option autoImplicit false

open Examples.Studies.RSA (half literalListener sharpen)

namespace Examples.Studies.RSA.Laws

open RePPL RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Meta.Kernel RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Exact.Inner RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.Call RePPL.Inference.Exact.Enumerate.Discrete RePPL.Inference.Exact.Enumerate RePPL.Inference.Exact.Enumerate.Form
open RePPL.Inference.Exact.Enumerate.Threshold RePPL.Inference.Exact.Enumerate.Walk RePPL.Inference.Exact.Enumerate.ListOps RePPL.Inference.Exact.Inner.Readiness RePPL.Inference.Exact.Inner.Normalize RePPL.Inference.Exact.Inner.Runtime
open Probability.Discrete Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Rat

theorem rsaClosed : FirstOrderContext [] := True.intro

theorem rsaEnvironment : FirstOrderContext [.bool] := ⟨.bool, True.intro⟩

private noncomputable abbrev halfMass : NNReal := NNReal.ofRat (1 / 2) (by decide +kernel)

private theorem halfMass_nonzero : halfMass ≠ NNReal.zero := by
  intro equal
  have ratEqual := congrArg NNReal.toReal equal
  rw [NNReal.toReal_ofRat, NNReal.toReal_zero, ← ofRat_zero] at ratEqual
  exact (by decide +kernel : (1 / 2 : Rat) ≠ 0) (ofRat_injective ratEqual)

private theorem threshold_halfMass :
    thresholdMass (Carrier.Threshold.thresholdValue half) = halfMass :=
  rfl

def utility : Exact.Term.Expression := .exp (.mul (.rat (3 / 2)) (.log (.rat (1 / 2))))

def literalLaw : Bool → Bool → Exact.Term.Expression
  | false, _ => .rat (1 / 2)
  | true, true => .rat 1
  | true, false => .rat 0

def speakerLaw : Bool → Bool → Exact.Term.Expression
  | true, false =>
      .div (.mul (.rat (1 / 2)) utility) (.add (.mul (.rat (1 / 2)) utility) (.rat (1 / 2)))
  | true, true => .div (.rat (1 / 2)) (.add (.mul (.rat (1 / 2)) utility) (.rat (1 / 2)))
  | false, false => .rat 1
  | false, true => .rat 0

def pragmaticLaw : Bool → Bool → Exact.Term.Expression
  | false, true =>
      .div (.mul (.rat (1 / 2)) (speakerLaw true false))
        (.add (.rat (1 / 2)) (.mul (.rat (1 / 2)) (speakerLaw true false)))
  | false, false =>
      .div (.rat (1 / 2)) (.add (.rat (1 / 2)) (.mul (.rat (1 / 2)) (speakerLaw true false)))
  | true, true => .rat 1
  | true, false => .rat 0

theorem literalLaw_nonnegative (word state : Bool) : le zero (literalLaw word state).denote := by
  cases word <;> cases state <;> simp only [literalLaw, Exact.Term.Expression.denote]
  all_goals rw [← ofRat_zero]
  all_goals exact (ofRat_le_iff _ _).mpr (by decide +kernel)

abbrev literalBody : Code [.bool] .sfin .bool :=
  ch% word ⊢ do
    let state ← Code.flip half
    score (if word then (if state then 1 else 0) else 1)
    return state

def literalBodyEmission (ops : Carrier) := tableOf ops literalBody

theorem literalBody_total (ops : Carrier) (input : Env base [.bool]) :
    (totalCode ops (literalBodyEmission ops).val).eval base
        (totalCode_pure ops rfl (literalBodyEmission ops).property.pure) input =
      if input.1 = true then NNReal.ofRat (1 / 2) (by decide +kernel) else NNReal.one := by
  rw [condition_flip_total ops rfl (literalBodyEmission ops).property rsaEnvironment]
  rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
      from by decide +kernel]
  rcases input with ⟨word, rest⟩
  cases word <;> simp only [phrase_eval, Var.get]
  · change NNReal.add (NNReal.mul (NNReal.ofRat (1 / 2) (by decide +kernel)) (NNReal.ofRat 1 (by decide +kernel)))
      (NNReal.mul (NNReal.ofRat (1 / 2) (by decide +kernel)) (NNReal.ofRat 1 (by decide +kernel))) = NNReal.one
    rw [NNReal.ofRat_one, NNReal.mul_one, ← NNReal.ofRat_add]
    exact (NNReal.ofRat_congr (by decide +kernel : (1 / 2 + 1 / 2 : Rat) = 1)).trans
      NNReal.ofRat_one
  · change NNReal.add (NNReal.mul _ (NNReal.ofRat 0 (by decide +kernel)))
      (NNReal.mul _ (NNReal.ofRat 1 (by decide +kernel))) = NNReal.ofRat (1 / 2) (by decide +kernel)
    rw [NNReal.ofRat_zero, NNReal.ofRat_one, NNReal.mul_zero, NNReal.mul_one, NNReal.zero_add]
    rfl

theorem literalBody_nonzero (ops : Carrier) (input : Env base [.bool]) :
    (totalCode ops (literalBodyEmission ops).val).eval base
        (totalCode_pure ops rfl (literalBodyEmission ops).property.pure) input ≠ NNReal.zero := by
  apply condition_flip_nonzero ops rfl (literalBodyEmission ops).property rsaEnvironment
  intro input
  right
  constructor
  · change NNReal.ofRat (1 / 2) (by decide +kernel) ≠ NNReal.zero
    intro equal
    have ratEqual := congrArg NNReal.toReal equal
    rw [NNReal.toReal_ofRat, NNReal.toReal_zero,
      ← Probability.Real.Construction.Dedekind.ofRat_zero] at ratEqual
    have := Probability.Real.Construction.Dedekind.ofRat_injective ratEqual
    exact (by decide +kernel : (1 / 2 : Rat) ≠ 0) this
  · rcases input with ⟨word, rest⟩
    cases word <;> simp only [phrase_eval, Var.get]
    all_goals change NNReal.ofRat 1 (by decide +kernel) ≠ NNReal.zero
    all_goals rw [NNReal.ofRat_one]; exact NNReal.one_ne_zero

def literalListenerEmission (ops : Carrier) :
    {code : Val [.bool] (Accum ops .bool) // Emits ops literalListener code} :=
  ⟨_, emits_promoteNormalizeOk ops rfl (literalBodyEmission ops).property (literalBody_nonzero ops)⟩

theorem literalListener_readout (ops : Carrier) :
    ∃ reading : FirstOrderInterpretation rsaEnvironment .bool literalListener,
      ∀ input,
        ENNReal.finite
            ((discretePointCode ops .bool (literalListenerEmission ops).val (.var .head)).eval base
              (discretePointCode_pure ops .bool (literalListenerEmission ops).property.pure rfl)
              input) = reading.kernel input (Set.singleton input.1) := by
  simpa only [phrase_eval, Var.get] using discretePointCode_correct ops .bool
    (literalListenerEmission ops).property rsaEnvironment (point := .var .head) rfl

@[trust_claim] theorem literal_point
    (reading : FirstOrderInterpretation rsaEnvironment .bool literalListener) (word state : Bool) :
    reading.kernel (word, ()) (Set.singleton state) =
      ENNReal.finite (NNReal.ofReal (literalLaw word state).denote) := by
  obtain ⟨bodyReading, emissionLaw⟩ := (literalBodyEmission listCarrier).property.sound
    rsaEnvironment .bool
  have law := promoted_point listCarrier (literalBodyEmission listCarrier).property bodyReading
    reading (word, ()) state (literalBody_nonzero listCarrier _) _
    (condition_flip_point rfl bodyReading (word, ()) state)
  refine law.trans ?_
  rw [literalBody_total]
  rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
      from by decide +kernel,
    threshold_halfMass]
  cases word <;>
    simp only [phrase_eval, Var.get, literalLaw, Exact.Term.Expression.denote, ite_true, ite_self]
  · change ENNReal.finite (NNReal.mul (NNReal.div NNReal.one NNReal.one)
      (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) halfMass)) =
        ENNReal.finite (NNReal.ofReal (selection.ofRat (1 / 2)))
    rw [NNReal.div_one, NNReal.ofRat_one, NNReal.one_mul, NNReal.one_mul,
      NNReal.ofReal_ofRat_of_nonnegative (by decide +kernel)]
  · cases state <;> simp only [phrase_eval]
    · change ENNReal.finite (NNReal.mul (NNReal.div NNReal.one halfMass)
        (NNReal.mul (NNReal.ofRat 0 (by decide +kernel)) halfMass)) =
          ENNReal.finite (NNReal.ofReal (selection.ofRat 0))
      rw [NNReal.ofRat_zero, NNReal.zero_mul, NNReal.mul_zero,
        NNReal.ofReal_ofRat_of_nonnegative (by decide +kernel), NNReal.ofRat_zero]
    · change ENNReal.finite (NNReal.mul (NNReal.div NNReal.one halfMass)
        (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) halfMass)) =
          ENNReal.finite (NNReal.ofReal (selection.ofRat 1))
      rw [NNReal.ofRat_one, NNReal.one_mul, NNReal.div_mul_cancel _ halfMass_nonzero,
        NNReal.ofReal_ofRat_of_nonnegative (by decide +kernel), NNReal.ofRat_one]

def literalReceipt : Client.RuntimeSource literalListener :=
  Client.RuntimeSource.ofEmission listCarrier (literalListenerEmission listCarrier)

ch def speakerHeard (state : 𝔹) (word : 𝔹) ⊢ ℝ≥0 :=
  prob (emission := literalReceipt) (literalListener word) state

theorem speakerHeard_pure : Syntax.Core.Pure speakerHeard := by kernel_rfl

theorem speakerHeard_eval (word state : Bool) :
    speakerHeard.eval base speakerHeard_pure (word, state, ()) =
      NNReal.ofReal (literalLaw word state).denote := by
  obtain ⟨reading, _⟩ := (literalListenerEmission listCarrier).property.sound
    rsaEnvironment .bool
  have argumentRead : (callSite (.var .head : Val [.bool, .bool] .bool) .head).eval base rfl
        (word, state, ()) = word := by
    exact (congrFun (Inference.Density.Likelihood.eval_congr (callSite_head _) rfl rfl) _).trans
      (by simp only [phrase_eval, Var.get])
  have law := literalReceipt.probability_eval .bool rsaEnvironment (.cons .bool rsaEnvironment)
    (callSite (.var .head : Val [.bool, .bool] .bool)) (callSite_pure rfl) (.var (.tail .head)) rfl
    reading (fun input point => NNReal.ofReal (literalLaw input.1 point).denote)
    (fun input point => literal_point reading input.1 point) (word, state, ())
  simp only [Substitution.eval, Env.tabulate] at law
  rw [argumentRead] at law
  have codeEq : speakerHeard =
      literalReceipt.probability .bool (callSite (.var .head : Val [.bool, .bool] .bool))
        (.var (.tail .head)) := rfl
  exact (congrFun (Inference.Density.Likelihood.eval_congr codeEq rfl _) _).trans
    (by simpa only [phrase_eval, Var.get] using law)

@[trust_claim] theorem utility_positive : lt zero utility.denote :=
  Probability.Analysis.exp_positive _

ch def speakerLikelihood (state : 𝔹) (word : 𝔹) ⊢ ℝ≥0 :=
  sharpen (toReal speakerHeard)

theorem speakerLikelihood_pure : Syntax.Core.Pure speakerLikelihood := by kernel_rfl

abbrev speakerBody : Code [.bool] .sfin .bool :=
  ch% state ⊢ do
    let word ← Code.flip half
    score speakerLikelihood
    return word

ch def speaker (state : 𝔹) ⊢ Prob 𝔹 := promote (normalizeOk speakerBody)

theorem speaker_body : speaker = .promote (Code.normalizeOk speakerBody) := rfl

def speakerBodyEmission (ops : Carrier) := tableOf ops speakerBody

theorem sharpen_eval_positive (heard : Probability.Real.Construction.Dedekind.selection.Carrier)
    (positive : Probability.Real.Construction.Dedekind.lt
      Probability.Real.Construction.Dedekind.zero heard) :
    sharpen.eval base rfl () (Carrier.Stock.Real.realLift heard) =
      NNReal.ofReal (Probability.Analysis.exp (Probability.Real.Construction.Dedekind.mul
        (Probability.Real.Construction.Dedekind.selection.ofRat (3 /. 2))
        (Probability.Analysis.Logarithm.logIntegral heard))) := by
  simp only [sharpen, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, Ty.share]
  rw [show (Carrier.Stock.Real.realLift heard).val = heard from rfl,
    toPositive_of_positive positive]
  dsimp only [base]
  exact (NNReal.ofReal_of_nonnegative
    (Probability.Real.Construction.Dedekind.le_of_lt (Probability.Analysis.exp_positive _))).symm

theorem sharpen_half_nonzero :
    sharpen.eval base rfl ()
        (Carrier.Stock.Real.realLift (NNReal.toReal (NNReal.ofRat (1 / 2) (by decide +kernel)))) ≠
      NNReal.zero := by
  have positive : Probability.Real.Construction.Dedekind.lt
      Probability.Real.Construction.Dedekind.zero
      (Probability.Real.Construction.Dedekind.selection.ofRat (1 / 2)) := by
    rw [← Probability.Real.Construction.Dedekind.ofRat_zero]
    exact (Probability.Real.Construction.Dedekind.ofRat_lt_iff _ _).mpr (by decide +kernel)
  rw [NNReal.toReal_ofRat, sharpen_eval_positive _ positive]
  rw [show (3 /. 2 : Rat) = 3 / 2 from by decide +kernel]
  change NNReal.ofReal utility.denote ≠ NNReal.zero
  intro equal
  have equalReal := congrArg NNReal.toReal equal
  rw [NNReal.toReal_ofReal (Probability.Real.Construction.Dedekind.le_of_lt utility_positive),
    NNReal.toReal_zero] at equalReal
  exact Probability.Real.Construction.Dedekind.nonzero_of_positive utility_positive equalReal

theorem sharpen_zero :
    sharpen.eval base rfl () (Carrier.Stock.Real.realLift zero) = NNReal.zero := by
  simp only [sharpen, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, Ty.share]
  rw [show (Carrier.Stock.Real.realLift zero).val = zero from rfl,
    toPositive_of_not_positive (lt_irrefl zero)]
  exact NNReal.ofRat_zero

theorem sharpen_one : sharpen.eval base rfl () (Carrier.Stock.Real.realLift one) = NNReal.one := by
  rw [sharpen_eval_positive _ one_positive, Probability.Analysis.Logarithm.log_one, mul_zero,
    Probability.Analysis.exp_zero]
  rw [← ofRat_one, NNReal.ofReal_ofRat_of_nonnegative (by decide +kernel), NNReal.ofRat_one]

noncomputable def speakerWeight (state word : Bool) : NNReal :=
  if word then (if state then NNReal.one else NNReal.zero) else NNReal.ofReal utility.denote

theorem speakerLikelihood_eval (word state : Bool) :
    speakerLikelihood.eval base speakerLikelihood_pure (word, state, ()) = speakerWeight state word := by
  simp only [speakerLikelihood, phrase_eval, UnaryOp.eval, Phrase.eval_rename, JDen.comap,
    Renaming.eval_skip, Renaming.eval_weaken]
  change sharpen.eval base rfl ()
    (Carrier.Stock.Real.realLift (NNReal.toReal (speakerHeard.eval base speakerHeard_pure (word, state, ())))) = _
  rw [speakerHeard_eval]
  cases word
  · change sharpen.eval base rfl ()
      (Carrier.Stock.Real.realLift (NNReal.toReal (NNReal.ofReal (selection.ofRat (1 / 2))))) = _
    rw [NNReal.ofReal_ofRat_of_nonnegative
        (by decide +kernel), NNReal.toReal_ofRat,
      sharpen_eval_positive _
        (by rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr (by decide +kernel))]
    rw [show (3 /. 2 : Rat) = 3 / 2 from by decide +kernel]
    rfl
  · cases state
    · change sharpen.eval base rfl ()
        (Carrier.Stock.Real.realLift (NNReal.toReal (NNReal.ofReal (selection.ofRat 0)))) = _
      rw [NNReal.ofReal_ofRat_of_nonnegative
          (by decide +kernel), NNReal.ofRat_zero, NNReal.toReal_zero, sharpen_zero]
      rfl
    · change sharpen.eval base rfl ()
        (Carrier.Stock.Real.realLift (NNReal.toReal (NNReal.ofReal (selection.ofRat 1)))) = _
      rw [NNReal.ofReal_ofRat_of_nonnegative
          (by decide +kernel), NNReal.ofRat_one, NNReal.toReal_one, sharpen_one]
      rfl

theorem speakerBody_nonzero (ops : Carrier) (input : Env base [.bool]) :
    (totalCode ops (speakerBodyEmission ops).val).eval base
        (totalCode_pure ops rfl (speakerBodyEmission ops).property.pure) input ≠ NNReal.zero := by
  apply condition_flip_nonzero ops speakerLikelihood_pure (speakerBodyEmission ops).property rsaEnvironment
  intro input
  left
  constructor
  · rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
        from by decide +kernel]
    change NNReal.ofRat (1 / 2) (by decide +kernel) ≠ NNReal.zero
    intro equal
    have ratEqual := congrArg NNReal.toReal equal
    rw [NNReal.toReal_ofRat, NNReal.toReal_zero,
      ← Probability.Real.Construction.Dedekind.ofRat_zero] at ratEqual
    exact (by decide +kernel : (1 / 2 : Rat) ≠ 0)
      (Probability.Real.Construction.Dedekind.ofRat_injective ratEqual)
  · rcases input with ⟨state, rest⟩
    cases rest
    simp only [speakerLikelihood, phrase_eval, UnaryOp.eval, Phrase.eval_rename, JDen.comap,
      Renaming.eval_skip, Renaming.eval_weaken]
    change sharpen.eval base rfl ()
      (Carrier.Stock.Real.realLift (NNReal.toReal (speakerHeard.eval base speakerHeard_pure (false, state, ())))) ≠ NNReal.zero
    rw [speakerHeard_eval]
    change sharpen.eval base rfl ()
      (Carrier.Stock.Real.realLift (NNReal.toReal (NNReal.ofReal (Probability.Real.Construction.Dedekind.selection.ofRat
        (1 / 2))))) ≠ NNReal.zero
    rw [NNReal.ofReal_ofRat_of_nonnegative (by decide +kernel)]
    exact sharpen_half_nonzero

def speakerEmission (ops : Carrier) :
    {code : Val [.bool] (Accum ops .bool) // Emits ops speaker code} :=
  ⟨_, emits_promoteNormalizeOk ops rfl (speakerBodyEmission ops).property (speakerBody_nonzero ops)⟩

theorem speaker_readout (ops : Carrier) (point : Val [.bool] .bool)
    (pure : Syntax.Core.Pure point) :
    ∃ reading : FirstOrderInterpretation rsaEnvironment .bool speaker,
      ∀ input,
        ENNReal.finite ((discretePointCode ops .bool (speakerEmission ops).val point).eval base
            (discretePointCode_pure ops .bool (speakerEmission ops).property.pure pure) input) =
          reading.kernel input (Set.singleton (point.eval base pure input)) :=
  discretePointCode_correct ops .bool (speakerEmission ops).property rsaEnvironment pure

private theorem nnreal_eq_of_real (value : NNReal) (real : selection.Carrier)
    (same : value.toReal = real) : value = NNReal.ofReal real :=
  (NNReal.ofReal_toReal value).symm.trans (congrArg NNReal.ofReal same)

@[trust_claim] theorem speaker_point
    (reading : FirstOrderInterpretation rsaEnvironment .bool speaker) (state word : Bool) :
    reading.kernel (state, ()) (Set.singleton word) =
      ENNReal.finite (NNReal.ofReal (speakerLaw state word).denote) := by
  obtain ⟨bodyReading, emissionLaw⟩ := (speakerBodyEmission listCarrier).property.sound
    rsaEnvironment .bool
  have law := promoted_point listCarrier (speakerBodyEmission listCarrier).property bodyReading
    reading (state, ()) word (speakerBody_nonzero listCarrier _) _
    (condition_flip_point speakerLikelihood_pure bodyReading (state, ()) word)
  refine law.trans ?_
  rw [condition_flip_total listCarrier speakerLikelihood_pure (speakerBodyEmission listCarrier).property
      rsaEnvironment,
    speakerLikelihood_eval, speakerLikelihood_eval, speakerLikelihood_eval]
  rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
      from by decide +kernel,
    threshold_halfMass]
  apply congrArg ENNReal.finite
  apply nnreal_eq_of_real
  clear reading bodyReading law emissionLaw
  have positive := utility_positive
  cases state <;>
    cases word <;>
    simp only [speakerWeight, speakerLaw, Exact.Term.Expression.denote, Bool.false_eq_true,
      ite_false, ite_true, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_add,
      NNReal.toReal_one, NNReal.toReal_zero, NNReal.toReal_ofReal (le_of_lt utility_positive)]
  all_goals simp only [halfMass, NNReal.toReal_ofRat,
    ofRat_div, ofRat_one]
  all_goals real_grind

def speakerReceipt : Client.RuntimeSource speaker :=
  Client.RuntimeSource.ofEmission listCarrier (speakerEmission listCarrier)

ch def pragmaticHeard (word : 𝔹) (state : 𝔹) ⊢ ℝ≥0 :=
  prob (emission := speakerReceipt) (speaker state) word

theorem pragmaticHeard_pure : Syntax.Core.Pure pragmaticHeard := by kernel_rfl

theorem pragmaticHeard_eval (state word : Bool) :
    pragmaticHeard.eval base pragmaticHeard_pure (state, word, ()) =
      NNReal.ofReal (speakerLaw state word).denote := by
  let reading := speakerReceipt.reading rsaEnvironment .bool
  have argumentRead : (callSite (.var .head : Val [.bool, .bool] .bool) .head).eval base rfl
        (state, word, ()) = state := by
    exact (congrFun (Inference.Density.Likelihood.eval_congr (callSite_head _) rfl rfl) _).trans
      (by simp only [phrase_eval, Var.get])
  have law := speakerReceipt.probability_eval .bool rsaEnvironment (.cons .bool rsaEnvironment)
    (callSite (.var .head : Val [.bool, .bool] .bool)) (callSite_pure rfl) (.var (.tail .head)) rfl
    reading (fun input point => NNReal.ofReal (speakerLaw input.1 point).denote)
    (fun input point => speaker_point reading input.1 point) (state, word, ())
  simp only [Substitution.eval, Env.tabulate] at law
  rw [argumentRead] at law
  have codeEq : pragmaticHeard =
      speakerReceipt.probability .bool (callSite (.var .head : Val [.bool, .bool] .bool))
        (.var (.tail .head)) := rfl
  have probabilityPure := speakerReceipt.probability_pure .bool
    (callSite (.var .head : Val [.bool, .bool] .bool)) (callSite_pure rfl)
    (.var (.tail .head)) rfl
  have sourcePure : Syntax.Core.Pure pragmaticHeard :=
    (congrArg (fun code => Syntax.Core.Pure code) codeEq).mpr probabilityPure
  exact (congrFun (Inference.Density.Likelihood.eval_congr codeEq sourcePure probabilityPure) _).trans
    (by simpa only [phrase_eval, Var.get] using law)

abbrev pragmaticBody : Code [.bool] .sfin .bool :=
  ch% word ⊢ do
    let state ← Code.flip half
    score pragmaticHeard
    return state

ch def pragmaticListener (word : 𝔹) ⊢ Prob 𝔹 := promote (normalizeOk pragmaticBody)

theorem pragmaticListener_body : pragmaticListener = .promote (Code.normalizeOk pragmaticBody) :=
  rfl

def pragmaticBodyEmission (ops : Carrier) := tableOf ops pragmaticBody

theorem pragmaticBody_total (ops : Carrier) (input : Env base [.bool]) :
    (totalCode ops (pragmaticBodyEmission ops).val).eval base
        (totalCode_pure ops rfl (pragmaticBodyEmission ops).property.pure) input =
      NNReal.add
        (NNReal.mul (NNReal.ofRat (1 / 2)
            (by decide +kernel)) (NNReal.ofReal (speakerLaw false input.1).denote))
        (NNReal.mul (NNReal.ofRat (1 / 2)
            (by decide +kernel)) (NNReal.ofReal (speakerLaw true input.1).denote)) := by
  rw [condition_flip_total ops pragmaticHeard_pure (pragmaticBodyEmission ops).property rsaEnvironment]
  rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
      from by decide +kernel]
  rcases input with ⟨word, rest⟩
  cases rest
  rw [pragmaticHeard_eval, pragmaticHeard_eval]
  rfl

open Probability.Real.Construction.Dedekind in
theorem speaker_true_positive :
    Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
      (speakerLaw true true).denote := by
  have halfPositive : lt zero (selection.ofRat (1 / 2)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr (by decide +kernel)
  exact div_positive halfPositive
    (add_positive (mul_positive halfPositive utility_positive) halfPositive)

theorem pragmaticBody_nonzero (ops : Carrier) (input : Env base [.bool]) :
    (totalCode ops (pragmaticBodyEmission ops).val).eval base
        (totalCode_pure ops rfl (pragmaticBodyEmission ops).property.pure) input ≠ NNReal.zero := by
  apply condition_flip_nonzero ops pragmaticHeard_pure (pragmaticBodyEmission ops).property rsaEnvironment
  intro input
  have prior : thresholdMass (Carrier.Threshold.thresholdValue half) ≠ NNReal.zero := by
    change NNReal.ofRat (1 / 2) (by decide +kernel) ≠ NNReal.zero
    intro equal
    have ratEqual := congrArg NNReal.toReal equal
    rw [NNReal.toReal_ofRat, NNReal.toReal_zero,
      ← Probability.Real.Construction.Dedekind.ofRat_zero] at ratEqual
    exact (by decide +kernel : (1 / 2 : Rat) ≠ 0)
      (Probability.Real.Construction.Dedekind.ofRat_injective ratEqual)
  rcases input with ⟨word, rest⟩
  cases rest
  cases word
  · left
    refine ⟨?_, ?_⟩
    · rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
          from by decide +kernel]
      exact prior
    · rw [pragmaticHeard_eval]
      change NNReal.ofReal (Probability.Real.Construction.Dedekind.selection.ofRat 1) ≠ NNReal.zero
      rw [NNReal.ofReal_ofRat_of_nonnegative (by decide +kernel), NNReal.ofRat_one]
      exact NNReal.one_ne_zero
  · right
    refine ⟨prior, ?_⟩
    rw [pragmaticHeard_eval]
    intro equal
    have realEqual := congrArg NNReal.toReal equal
    rw [NNReal.toReal_ofReal
        (Probability.Real.Construction.Dedekind.le_of_lt speaker_true_positive),
      NNReal.toReal_zero] at realEqual
    exact Probability.Real.Construction.Dedekind.nonzero_of_positive speaker_true_positive realEqual

def pragmaticListenerEmission (ops : Carrier) :
    {code : Val [.bool] (Accum ops .bool) // Emits ops pragmaticListener code} :=
  ⟨_,
    emits_promoteNormalizeOk ops rfl (pragmaticBodyEmission ops).property
      (pragmaticBody_nonzero ops)⟩

theorem pragmaticListener_readout (ops : Carrier) (point : Val [.bool] .bool)
    (pure : Syntax.Core.Pure point) :
    ∃ reading : FirstOrderInterpretation rsaEnvironment .bool pragmaticListener,
      ∀ input,
        ENNReal.finite ((discretePointCode ops .bool (pragmaticListenerEmission ops).val point).eval
            base
            (discretePointCode_pure ops .bool (pragmaticListenerEmission ops).property.pure pure)
            input) = reading.kernel input (Set.singleton (point.eval base pure input)) :=
  discretePointCode_correct ops .bool (pragmaticListenerEmission ops).property rsaEnvironment pure

theorem speakerLaw_nonnegative (state word : Bool) : le zero (speakerLaw state word).denote := by
  have positive := utility_positive
  have halfPositive : lt zero (selection.ofRat (1 / 2)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr (by decide +kernel)
  cases state <;> cases word <;> simp only [speakerLaw, Exact.Term.Expression.denote]
  · rw [ofRat_one]; exact le_of_lt one_positive
  · rw [ofRat_zero]; exact le_refl zero
  · exact le_of_lt (div_positive (mul_positive halfPositive positive)
      (add_positive (mul_positive halfPositive positive) halfPositive))
  · exact le_of_lt
      (div_positive halfPositive (add_positive (mul_positive halfPositive positive) halfPositive))

theorem pragmaticLaw_nonnegative (word state : Bool) :
    le zero (pragmaticLaw word state).denote := by
  have halfNonnegative : le zero (selection.ofRat (1 / 2)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff _ _).mpr (by decide +kernel)
  have heardNonnegative := speakerLaw_nonnegative true false
  have totalNonnegative :=
    add_nonnegative halfNonnegative (mul_nonnegative halfNonnegative heardNonnegative)
  cases word <;> cases state <;> simp only [pragmaticLaw, Exact.Term.Expression.denote]
  · exact div_nonnegative halfNonnegative totalNonnegative
  · exact div_nonnegative (mul_nonnegative halfNonnegative heardNonnegative) totalNonnegative
  · rw [ofRat_zero]; exact le_refl zero
  · rw [ofRat_one]; exact le_of_lt one_positive

@[trust_claim] theorem pragmatic_point
    (reading : FirstOrderInterpretation rsaEnvironment .bool pragmaticListener)
    (word state : Bool) :
    reading.kernel (word, ()) (Set.singleton state) =
      ENNReal.finite (NNReal.ofReal (pragmaticLaw word state).denote) := by
  obtain ⟨bodyReading, emissionLaw⟩ := (pragmaticBodyEmission listCarrier).property.sound rsaEnvironment .bool
  have law := promoted_point listCarrier (pragmaticBodyEmission listCarrier).property bodyReading
    reading (word, ()) state (pragmaticBody_nonzero listCarrier _) _
    (condition_flip_point pragmaticHeard_pure bodyReading (word, ()) state)
  refine law.trans ?_
  rw [pragmaticBody_total, pragmaticHeard_eval]
  rw [show Carrier.Threshold.thresholdComplement half = Carrier.Threshold.thresholdValue half
      from by decide +kernel,
    threshold_halfMass]
  apply congrArg ENNReal.finite
  apply nnreal_eq_of_real
  clear reading bodyReading law emissionLaw
  simp only [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_add, NNReal.toReal_one, halfMass,
    NNReal.toReal_ofRat, NNReal.toReal_ofReal (speakerLaw_nonnegative _ _)]
  have positive := utility_positive
  cases word <;> cases state <;> simp only [pragmaticLaw, speakerLaw, Exact.Term.Expression.denote]
  all_goals simp only [NNReal.toReal, NNReal.ofRat, ofRat_div, ofRat_one, ofRat_zero]
  all_goals real_grind

def pragmaticReceipt : Client.RuntimeSource pragmaticListener :=
  Client.RuntimeSource.ofEmission listCarrier (pragmaticListenerEmission listCarrier)

@[trust_claim] theorem literalListener_law (word state : Bool)
    (reading : FirstOrderInterpretation rsaClosed .bool
      (.bind (.ret (.bool word)) literalListener)) :
    reading.kernel () (Set.singleton state) =
      ENNReal.finite (NNReal.ofReal (literalLaw word state).denote) := by
  obtain ⟨openReading, _⟩ := (literalListenerEmission listCarrier).property.sound rsaEnvironment .bool
  rw [FirstOrderInterpretation.kernel_ret_bind .bool rfl reading openReading ()]
  simpa only [phrase_eval, LiteralForm.denote] using literal_point openReading word state

@[trust_claim] theorem speaker_law (state word : Bool)
    (reading : FirstOrderInterpretation rsaClosed .bool (.bind (.ret (.bool state)) speaker)) :
    reading.kernel () (Set.singleton word) =
      ENNReal.finite (NNReal.ofReal (speakerLaw state word).denote) := by
  obtain ⟨openReading, _⟩ := (speakerEmission listCarrier).property.sound rsaEnvironment .bool
  rw [FirstOrderInterpretation.kernel_ret_bind .bool rfl reading openReading ()]
  simpa only [phrase_eval, LiteralForm.denote] using speaker_point openReading state word

@[trust_claim] theorem pragmaticListener_law (word state : Bool)
    (reading : FirstOrderInterpretation rsaClosed .bool
      (.bind (.ret (.bool word)) pragmaticListener)) :
    reading.kernel () (Set.singleton state) =
      ENNReal.finite (NNReal.ofReal (pragmaticLaw word state).denote) := by
  obtain ⟨openReading, _⟩ := (pragmaticListenerEmission listCarrier).property.sound rsaEnvironment .bool
  rw [FirstOrderInterpretation.kernel_ret_bind .bool rfl reading openReading ()]
  simpa only [phrase_eval, LiteralForm.denote] using pragmatic_point openReading word state

theorem speakerHeard_readout (word state : Bool)
    (reading : FirstOrderInterpretation rsaClosed .bool
      (.bind (.ret (.bool word)) literalListener)) :
    ENNReal.finite (speakerHeard.eval base speakerHeard_pure (word, state, ())) =
      reading.kernel () (Set.singleton state) := by
  rw [speakerHeard_eval, literalListener_law word state reading]

theorem pragmaticHeard_readout (state word : Bool)
    (reading : FirstOrderInterpretation rsaClosed .bool (.bind (.ret (.bool state)) speaker)) :
    ENNReal.finite (pragmaticHeard.eval base pragmaticHeard_pure (state, word, ())) =
      reading.kernel () (Set.singleton word) := by
  rw [pragmaticHeard_eval, speaker_law state word reading]

section Simplified

open Probability.Real.Construction.Dedekind

def speakerFalse : Exact.Term.Expression := .div utility (.add (.rat 1) utility)

def speakerTrue : Exact.Term.Expression := .div (.rat 1) (.add (.rat 1) utility)

def pragmaticTrue : Exact.Term.Expression := .div utility (.add (.rat 1) (.mul (.rat 2) utility))

def pragmaticFalse : Exact.Term.Expression :=
  .div (.add (.rat 1) utility) (.add (.rat 1) (.mul (.rat 2) utility))

private theorem div_eq_div {first second third fourth : selection.Carrier}
    (secondNonzero : second ≠ zero) (fourthNonzero : fourth ≠ zero)
    (cross : mul first fourth = mul third second) : div first second = div third fourth := by
  have secondCancel := mul_inverse_cancel secondNonzero
  have fourthCancel := mul_inverse_cancel fourthNonzero
  show mul first (inverse second) = mul third (inverse fourth)
  real_grind

@[trust_claim] theorem utility_square :
    mul utility.denote utility.denote = selection.ofRat (1 / 8) := by
  have halfPositive : lt zero (selection.ofRat (1 / 2)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr (by decide +kernel)
  have tripled : ∀ logarithm : selection.Carrier,
      add (mul (selection.ofRat (3 / 2)) logarithm) (mul (selection.ofRat (3 / 2)) logarithm) =
        add logarithm (add logarithm logarithm) := by
    intro logarithm
    rw [ofRat_div]
    real_grind
  show mul
      (Probability.Analysis.exp (mul (selection.ofRat (3 / 2))
        (Probability.Analysis.Logarithm.logIntegral (selection.ofRat (1 / 2)))))
      (Probability.Analysis.exp (mul (selection.ofRat (3 / 2))
        (Probability.Analysis.Logarithm.logIntegral (selection.ofRat (1 / 2))))) = _
  rw [← Probability.Analysis.exp_add, tripled, Probability.Analysis.exp_add,
    Probability.Analysis.exp_add, Probability.Analysis.exp_log _ halfPositive, ← ofRat_mul,
    ← ofRat_mul]
  exact congrArg selection.ofRat (by decide +kernel)

@[trust_claim] theorem speaker_simplified :
    (speakerLaw true false).denote = speakerFalse.denote ∧
      (speakerLaw true true).denote = speakerTrue.denote := by
  have positive := utility_positive
  simp only [speakerLaw, speakerFalse, speakerTrue, Exact.Term.Expression.denote]
  generalize utility.denote = c at positive ⊢
  rw [ofRat_div, ofRat_one]
  have sumNonzero : add one c ≠ zero := nonzero_of_positive (by real_grind)
  have halvedNonzero : add (mul (div one (selection.ofRat 2)) c) (div one (selection.ofRat 2)) ≠
      zero := nonzero_of_positive (by real_grind)
  exact ⟨div_eq_div halvedNonzero sumNonzero
      (by real_grind), div_eq_div halvedNonzero sumNonzero (by real_grind)⟩

@[trust_claim] theorem pragmatic_simplified :
    (pragmaticLaw false true).denote = pragmaticTrue.denote ∧
      (pragmaticLaw false false).denote = pragmaticFalse.denote := by
  have positive := utility_positive
  simp only [pragmaticLaw, pragmaticTrue, pragmaticFalse, Exact.Term.Expression.denote]
  rw [speaker_simplified.1]
  simp only [speakerFalse, Exact.Term.Expression.denote]
  generalize utility.denote = c at positive ⊢
  rw [ofRat_div, ofRat_one]
  have sumPositive : lt zero (add one c) := by real_grind
  have quotientPositive : lt zero (div c (add one c)) :=
    mul_positive positive (inverse_of_positive_positive sumPositive)
  have cleared : mul (div c (add one c)) (add one c) = c := by
    have cancel := mul_inverse_cancel (nonzero_of_positive sumPositive)
    show mul (mul c (inverse (add one c))) (add one c) = c
    real_grind
  have doubledNonzero : add one (mul (selection.ofRat 2) c) ≠ zero :=
    nonzero_of_positive (by real_grind)
  have heardNonzero : add (div one (selection.ofRat 2))
        (mul (div one (selection.ofRat 2)) (div c (add one c))) ≠ zero :=
    nonzero_of_positive (by real_grind)
  exact ⟨div_eq_div heardNonzero doubledNonzero
      (by real_grind), div_eq_div heardNonzero doubledNonzero (by real_grind)⟩

end Simplified

end Examples.Studies.RSA.Laws
