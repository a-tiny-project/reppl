module
public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.Circuits.Weight
public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Surface.Derived.Bool
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Extraction.Fragment

open Probability.Inference.KnowledgeCompilation
open Probability.Discrete
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type
open Carrier.Threshold (thresholdMeasure)
open Carrier.Base (base)

/-- Syntactic evidence for the Boolean values admitted by circuit extraction. -/
inductive Boolean : {context : Ctx} → (context ⊢ 𝔹) → Type where
  | var {context : Ctx} (bound : Var context (ty% 𝔹)) : Boolean (Val.var bound)
  | literal {context : Ctx} (value : Bool) : Boolean (Val.bool (context := context) value)
  | ite {context : Ctx} {condition left right : context ⊢ 𝔹} :
      Boolean condition → Boolean left → Boolean right →
      Boolean (Val.ite condition left right)

/-- Admitted Boolean syntax is thunk-free, so it evaluates. -/
theorem Boolean.pure {context : Ctx} {value : context ⊢ 𝔹} : Boolean value → Pure value
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right =>
      Bool.and_eq_true_iff.mpr ⟨condition.pure, Bool.and_eq_true_iff.mpr ⟨left.pure, right.pure⟩⟩

/-- Admitted Boolean syntax uses no scalar row, so every row it uses is exact. -/
@[trust_claim] theorem Boolean.exact {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean value → Exact value
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right =>
      Bool.and_eq_true_iff.mpr ⟨condition.exact, Bool.and_eq_true_iff.mpr ⟨left.exact, right.exact⟩⟩

/-- What recognition can return at a judgment: Boolean evidence for a Boolean
value, and nothing anywhere else. -/
def Boolean.Candidate (context : Ctx) : (judgment : Judgment) → Phrase context judgment → Type
  | .val .bool, value => Boolean value
  | _, _ => Empty

def Boolean.recognizeAt :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      Option (Boolean.Candidate context judgment phrase)
  | _, _, .var (ty := .bool) bound => some (Boolean.var bound)
  | _, _, .bool value => some (Boolean.literal value)
  | _, _, .ite (result := .bool) condition left right =>
      do
        let condition : Boolean condition ← recognizeAt condition
        let left : Boolean left ← recognizeAt left
        let right : Boolean right ← recognizeAt right
        return Boolean.ite condition left right
  | _, _, _ => none
termination_by structural _ _ phrase => phrase

/-- Recognition inspects syntax and never accepts a semantic equivalence premise. -/
def Boolean.recognize {context : Ctx} (value : context ⊢ 𝔹) : Option (Boolean value) :=
  Boolean.recognizeAt value

/-- The first circuit fragment admits a fixed sequence of independent draws.
Pure branches may depend on every earlier draw. -/
inductive Program : {context : Ctx} → (context ⊢ Prob 𝔹) → Type where
  | ret {context : Ctx} {value : context ⊢ 𝔹} :
      Boolean value → Program (Code.ret value)
  | threshold {context : Ctx} (literal : RatIn .unitInterval) :
      Program (Code.flip (context := context) literal)
  | sample {context : Ctx} (literal : RatIn .unitInterval)
      {body : (context, 𝔹) ⊢ Prob 𝔹} :
      Program body → Program (Code.bind (Code.flip literal) body)
  | letBool {context : Ctx} {value : context ⊢ 𝔹}
      {body : (context, 𝔹) ⊢ Prob 𝔹} :
      Boolean value → Program body → Program (Code.bind (Code.ret value) body)
  | branch {context : Ctx} {condition : context ⊢ 𝔹}
      {left right : (context, Unit) ⊢ 𝔹} :
      Boolean condition → Boolean left → Boolean right →
      Program (Code.sumCases (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit))
        (Code.ret left) (Code.ret right))

inductive Summary : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Type where
  | program {context : Ctx} {source : context ⊢ Prob 𝔹} :
      Program source → Summary source
  | booleanReturn {context : Ctx} {value : context ⊢ 𝔹} :
      Boolean value → Summary (Code.ret value)
  | threshold {context : Ctx} (literal : RatIn .unitInterval) :
      Summary (Code.flip (context := context) literal)
  | uniform {context : Ctx} : Summary (Uniform (context := context))
  | thresholdResult {context : Ctx} (literal : RatIn .unitInterval) :
      Summary (Code.ret (Val.lt .unitInterval
        (Val.var (.head : Var (.real .unitInterval :: context) (ty% 𝕀)))
        (Val.rat .unitInterval literal)))

def summarizeReturn {context : Ctx} :
    {result : Ty} → (value : context ⊢ result) → Option (Summary (Code.ret value))
  | _, .lt .unitInterval (.var .head) (.rat .unitInterval literal) =>
      some (.thresholdResult literal)
  | .bool, value => return .booleanReturn (← Boolean.recognize value)
  | _, _ => none

def Summary.asProgram {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Summary source → Option (Program source)
  | .program witness => some witness
  | .booleanReturn value => some (.ret value)
  | .threshold literal => some (.threshold literal)
  | _ => none

def summarize :
    {context : Ctx} →
      {judgment : Judgment} →
      (source : Phrase context judgment) →
      Option (Summary source)
  | _, _, .ret value => summarizeReturn value
  | _, _, .prim .uniform .argsNil => some .uniform
  | _, _, .bind first body =>
      do
        match (dependent := true) ← summarize first, ← summarize body with
        | .uniform, .thresholdResult literal => return .threshold literal
        | .threshold literal, .program continuation =>
            return .program (.sample literal continuation)
        | .threshold literal, .booleanReturn value => return .program (.sample literal (.ret value))
        | .threshold literal, .threshold next => return .program (.sample literal (.threshold next))
        | .booleanReturn value, .program continuation =>
            return .program (.letBool value continuation)
        | .booleanReturn value, .booleanReturn result =>
            return .program (.letBool value (.ret result))
        | .booleanReturn value, .threshold literal =>
            return .program (.letBool value (.threshold literal))
        | _, _ => none
  | _, _, .sumCases scrutinee left right =>
      do
        match (dependent := true) scrutinee, ← summarize left, ← summarize right with
        | .ite condition (.inl .unit) (.inr .unit),
            .booleanReturn leftValue, .booleanReturn rightValue =>
            return .program (.branch (← Boolean.recognize condition) leftValue rightValue)
        | _, _, _ => none
  | _, _, _ => none
termination_by structural _ _ source => source

/-- Weighted, branch-local random, and higher-order forms remain explicit failures. -/
def Program.recognize {context : Ctx} (source : context ⊢ Prob 𝔹) : Option (Program source) := do
  (← summarize source).asProgram

/-- Parameters follow source draw order, including probabilities zero and one. -/
def Program.parameters {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Program source → List (RatIn .unitInterval)
  | .ret _ => []
  | .threshold literal => [literal]
  | .sample literal body => literal :: body.parameters
  | .letBool _ body => body.parameters
  | .branch _ _ _ => []

/-- Circuit coordinates correspond one-for-one with admitted source draws. -/
abbrev Program.variables {context : Ctx} {source : context ⊢ Prob 𝔹} (program : Program source) :
    Nat :=
  program.parameters.length

/-- Interpret the source using selected Boolean coordinates. -/
noncomputable def Program.run {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Program source → Nat → Env base context → (Nat → Bool) → Bool
  | .ret (value := value) expression, _, environment, _ =>
      value.eval base expression.pure environment
  | .threshold _, offset, _, assignment => assignment offset
  | .sample _ body, offset, environment, assignment =>
      body.run (offset + 1) (assignment offset, environment) assignment
  | .letBool (value := value) expression body, offset, environment, assignment =>
      body.run offset (value.eval base expression.pure environment, environment) assignment
  | .branch (condition := condition) (left := left) (right := right)
      conditionExpression leftExpression rightExpression, _, environment, _ =>
      cond (condition.eval base conditionExpression.pure environment)
        (left.eval base leftExpression.pure ((), environment))
        (right.eval base rightExpression.pure ((), environment))

/-- The source's finite law: each draw's threshold law, bound through the rest
of the program. Extraction never evaluates this semantic reference. -/
noncomputable def Program.measure {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Program source → Env base context → FiniteMeasure Bool
  | .ret (value := value) expression, environment =>
      FiniteMeasure.dirac (value.eval base expression.pure environment)
  | .threshold literal, _ => thresholdMeasure literal
  | .sample literal body, environment =>
      FiniteMeasure.bind (thresholdMeasure literal) fun value => body.measure (value, environment)
  | .letBool (value := value) expression body, environment =>
      FiniteMeasure.bind (FiniteMeasure.dirac (value.eval base expression.pure environment))
        fun value => body.measure (value, environment)
  | .branch (condition := condition) (left := left) (right := right)
      conditionExpression leftExpression rightExpression, environment =>
      FiniteMeasure.dirac (cond (condition.eval base conditionExpression.pure environment)
        (left.eval base leftExpression.pure ((), environment))
        (right.eval base rightExpression.pure ((), environment)))

/-- Input probabilities agree with source literals on the selected interval. -/
def Program.ParametersMatch {context : Ctx} {source : context ⊢ Prob 𝔹} (program : Program source)
    (probabilities : Weight.Probabilities) (offset : Nat) : Prop :=
  ∀ index : Fin program.variables, probabilities (offset + index.val) = program.parameters[index]

/-- A threshold law integrates by its two rows. -/
theorem threshold_integral (literal : RatIn .unitInterval) (payoff : Bool → NNRat) :
    (thresholdMeasure literal).integral payoff =
      Carrier.Threshold.thresholdComplement literal * payoff false +
        Carrier.Threshold.thresholdValue literal * payoff true := by
  change _ + (_ + 0) = _
  rw [NNRat.add_zero]

private theorem match_head {context : Ctx} {body : (context, 𝔹) ⊢ Prob 𝔹}
    (literal : RatIn .unitInterval) (program : Program body) (probabilities : Weight.Probabilities)
    (offset : Nat)
    (aligned : (Program.sample literal program).ParametersMatch probabilities offset) :
    probabilities offset = literal := by
  simpa [Program.parameters] using aligned ⟨0, by simp [Program.variables, Program.parameters]⟩

private theorem match_tail {context : Ctx} {body : (context, 𝔹) ⊢ Prob 𝔹}
    (literal : RatIn .unitInterval) (program : Program body) (probabilities : Weight.Probabilities)
    (offset : Nat)
    (aligned : (Program.sample literal program).ParametersMatch probabilities offset) :
    program.ParametersMatch probabilities (offset + 1) := by
  intro index
  have selected := aligned ⟨index.val + 1,
    by
      simpa only [Program.variables, Program.parameters, List.length_cons] using Nat.succ_lt_succ
        index.isLt⟩
  simpa [Program.parameters, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using selected

@[trust_claim] theorem Program.run_integral {context : Ctx} {source : context ⊢ Prob 𝔹}
    (program : Program source) (probabilities : Weight.Probabilities) (offset : Nat)
    (aligned : program.ParametersMatch probabilities offset) (environment : Env base context)
    (assignment : Nat → Bool) (payoff : Bool → NNRat) :
    (inputLaw probabilities.weights (List.range' offset program.variables) assignment).integral
        (fun input => payoff (program.run offset environment input)) =
      (program.measure environment).integral payoff := by
  induction program generalizing offset assignment with
  | ret value =>
      simp [Program.variables, Program.parameters, inputLaw, Program.run, Program.measure]
  | threshold literal =>
      have matched : probabilities offset = literal := by
        simpa [Program.parameters] using aligned
          ⟨0, by simp [Program.variables, Program.parameters]⟩
      simp [Program.variables, Program.parameters, Program.run, Program.measure, inputLaw,
        Weight.Probabilities.weights, FiniteMeasure.integral_add, FiniteMeasure.integral_scale,
        assign, matched, threshold_integral]
  | sample literal body induction =>
      have head := match_head literal body probabilities offset aligned
      have tail := match_tail literal body probabilities offset aligned
      change (inputLaw probabilities.weights (List.range' offset (body.variables + 1)) assignment).integral
          (fun input => payoff (body.run (offset + 1) (input offset, environment) input)) = _
      have branch : (fun input =>
            payoff (body.run (offset + 1) (input offset, environment) input)) =
          (fun input =>
            if input offset then payoff (body.run (offset + 1) (true, environment) input)
            else payoff (body.run (offset + 1) (false, environment) input)) := by
        funext input
        cases input offset <;> rfl
      rw [branch, List.range'_succ, inputLaw_integral_cons,
        inputLaw_integral_branch probabilities.weights _ offset
          (by simp only [List.mem_range']; omega),
        inputLaw_integral_branch probabilities.weights _ offset
          (by simp only [List.mem_range']; omega)]
      simp only [assign, ↓reduceIte, Bool.false_eq_true]
      rw [induction (offset + 1) tail, induction (offset + 1) tail]
      simp only [Weight.Probabilities.weights, head]
      rw [Program.measure, FiniteMeasure.integral_bind, threshold_integral]
  | letBool value body induction =>
      simp only [Program.variables, Program.parameters, Program.run, Program.measure,
        FiniteMeasure.integral_bind]
      rw [FiniteMeasure.integral_dirac]
      exact induction offset aligned (environment := (_, environment)) assignment
  | branch condition left right =>
      simp [Program.variables, Program.parameters, inputLaw, Program.run, Program.measure]

end RePPL.Inference.Circuits.Extraction.Fragment
