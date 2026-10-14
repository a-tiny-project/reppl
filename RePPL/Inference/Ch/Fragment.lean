import RePPL.Inference.Weight
import RePPL.Ch.Finite.View
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Inference.Ch

open Problib.Probability
open RePPL.Ch
open RePPL.Ch.Finite (base thresholdMeasure)

/-- Syntactic evidence for the Boolean values admitted by circuit extraction. -/
inductive Boolean : {context : Ctx} → (context ⊢ 𝔹) → Type where
  | var {context : Ctx} (bound : Var context (ty% 𝔹)) : Boolean (Val.var bound)
  | literal {context : Ctx} (value : Bool) : Boolean (Val.bool (context := context) value)
  | ite {context : Ctx} {condition left right : context ⊢ 𝔹} :
      Boolean condition → Boolean left → Boolean right →
      Boolean (Val.ite condition left right)

/-- Admitted Boolean syntax is thunk-free, so it evaluates. -/
theorem Boolean.pure {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean value → Pure value
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right =>
      Bool.and_eq_true_iff.mpr ⟨condition.pure,
        Bool.and_eq_true_iff.mpr ⟨left.pure, right.pure⟩⟩

/-- Admitted Boolean syntax uses no scalar row, so every row it uses is exact. -/
@[trust_claim] theorem Boolean.exact {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean value → Exact value
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right =>
      Bool.and_eq_true_iff.mpr ⟨condition.exact,
        Bool.and_eq_true_iff.mpr ⟨left.exact, right.exact⟩⟩

/-- Admitted Boolean syntax makes no comparison. -/
@[trust_claim] theorem Boolean.comparisonFree {context : Ctx} {value : context ⊢ 𝔹} :
    Boolean value → value.comparisonFree = true
  | .var _ => rfl
  | .literal _ => rfl
  | .ite condition left right => by
      show (_ && _ && _) = true
      rw [condition.comparisonFree, left.comparisonFree, right.comparisonFree]
      rfl

/-- The term evaluator's checker passes admitted Boolean syntax at every
environment. -/
@[trust_claim] theorem Boolean.checks {context : Ctx} {value : context ⊢ 𝔹} :
    (boolean : Boolean value) → (environment : Env base context) →
    (certs : Finite.EnvCert context) →
    (Finite.check value boolean.pure environment certs).isSome = true
  | .var _, _, _ => rfl
  | .literal _, _, _ => rfl
  | .ite condition left right, environment, certs => by
      obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp (condition.checks environment certs)
      have leftChecks := left.checks environment certs
      have rightChecks := right.checks environment certs
      simp only [Finite.check, found, Option.bind_eq_bind, Option.bind_some]
      split
      · exact leftChecks
      · exact rightChecks

/-- The term evaluator accepts admitted Boolean syntax at every environment. -/
@[trust_claim] theorem Boolean.accepted {context : Ctx} {value : context ⊢ 𝔹} (boolean : Boolean value)
    (environment : Env base context) :
    Finite.accepts value boolean.pure environment = true := by
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp
    (boolean.checks environment (Finite.EnvCert.trusted context))
  exact Finite.accepts_of_comparisonFree found boolean.comparisonFree

/-- What recognition can return at a judgment: Boolean evidence for a Boolean
value, and nothing anywhere else. -/
def Boolean.Candidate (context : Ctx) : (judgment : Judgment) → Phrase context judgment → Type
  | .val .bool, value => Boolean value
  | _, _ => Empty

private def Boolean.recognizeAt : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Option (Boolean.Candidate context judgment phrase)
  | _, _, .var (ty := .bool) bound => some (Boolean.var bound)
  | _, _, .bool value => some (Boolean.literal value)
  | _, _, .ite (result := .bool) condition left right => do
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
  | threshold {context : Ctx} (literal : IntervalLiteral) :
      Program (Code.flip (context := context) literal)
  | sample {context : Ctx} (literal : IntervalLiteral)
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

private inductive Summary : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Type where
  | program {context : Ctx} {source : context ⊢ Prob 𝔹} :
      Program source → Summary source
  | booleanReturn {context : Ctx} {value : context ⊢ 𝔹} :
      Boolean value → Summary (Code.ret value)
  | threshold {context : Ctx} (literal : IntervalLiteral) :
      Summary (Code.flip (context := context) literal)
  | uniform {context : Ctx} : Summary (Uniform (context := context))
  | thresholdResult {context : Ctx} (literal : IntervalLiteral) :
      Summary (Code.ret (Val.intervalLt
        (Val.var (.head : Var (.unitInterval :: context) (ty% 𝕀))) (Val.interval literal)))

private def summarizeReturn {context : Ctx} : {result : Ty} →
    (value : context ⊢ result) → Option (Summary (Code.ret value))
  | _, .intervalLt (.var .head) (.interval literal) => some (.thresholdResult literal)
  | .bool, value => return .booleanReturn (← Boolean.recognize value)
  | _, _ => none

private def Summary.asProgram {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Summary source → Option (Program source)
  | .program witness => some witness
  | .booleanReturn value => some (.ret value)
  | .threshold literal => some (.threshold literal)
  | _ => none

private def summarize : {context : Ctx} → {judgment : Judgment} →
    (source : Phrase context judgment) → Option (Summary source)
  | _, _, .ret value => summarizeReturn value
  | _, _, .prim .uniform .argsNil => some .uniform
  | _, _, .bind first body => do
      match (dependent := true) ← summarize first, ← summarize body with
      | .uniform, .thresholdResult literal => return .threshold literal
      | .threshold literal, .program continuation =>
          return .program (.sample literal continuation)
      | .threshold literal, .booleanReturn value =>
          return .program (.sample literal (.ret value))
      | .threshold literal, .threshold next =>
          return .program (.sample literal (.threshold next))
      | .booleanReturn value, .program continuation =>
          return .program (.letBool value continuation)
      | .booleanReturn value, .booleanReturn result =>
          return .program (.letBool value (.ret result))
      | .booleanReturn value, .threshold literal =>
          return .program (.letBool value (.threshold literal))
      | _, _ => none
  | _, _, .sumCases scrutinee left right => do
      match (dependent := true) scrutinee, ← summarize left, ← summarize right with
      | .ite condition (.inl .unit) (.inr .unit),
          .booleanReturn leftValue, .booleanReturn rightValue =>
          return .program (.branch (← Boolean.recognize condition) leftValue rightValue)
      | _, _, _ => none
  | _, _, _ => none
termination_by structural _ _ source => source

/-- Weighted, branch-local random, and higher-order forms remain explicit failures. -/
def Program.recognize {context : Ctx} (source : context ⊢ Prob 𝔹) :
    Option (Program source) := do
  (← summarize source).asProgram

/-- Parameters follow source draw order, including probabilities zero and one. -/
def Program.parameters {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Program source → List IntervalLiteral
  | .ret _ => []
  | .threshold literal => [literal]
  | .sample literal body => literal :: body.parameters
  | .letBool _ body => body.parameters
  | .branch _ _ _ => []

/-- Circuit coordinates correspond one-for-one with admitted source draws. -/
abbrev Program.variables {context : Ctx} {source : context ⊢ Prob 𝔹}
    (program : Program source) : Nat := program.parameters.length

/-- Interpret the source using selected Boolean coordinates. -/
def Program.run {context : Ctx} {source : context ⊢ Prob 𝔹} :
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

/-- This measure is a semantic reference. Extraction never evaluates it. -/
def Program.measure {context : Ctx} {source : context ⊢ Prob 𝔹} :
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
      FiniteMeasure.dirac
        (cond (condition.eval base conditionExpression.pure environment)
          (left.eval base leftExpression.pure ((), environment))
          (right.eval base rightExpression.pure ((), environment)))

/-- Admitted syntax has a rational table on the term evaluator: the table of
its literal draws. -/
@[trust_claim] theorem Program.out {context : Ctx} {source : context ⊢ Prob 𝔹}
    (program : Program source) (environment : Env base context) :
    Finite.RationalOut source environment (program.measure environment) := by
  induction program with
  | ret value => exact Finite.RationalOut.ret _ value.pure _ (value.accepted _)
  | threshold literal => exact Finite.RationalOut.uniform_threshold _ _
  | sample literal body induction =>
      exact Finite.RationalOut.bind (Finite.RationalOut.uniform_threshold literal environment)
        fun value => induction _
  | letBool value body induction =>
      exact Finite.RationalOut.bind
        (Finite.RationalOut.ret _ value.pure environment (value.accepted environment))
        fun value => induction _
  | @branch context condition left right conditionExpression leftExpression rightExpression =>
      have scrutinee : Pure (Val.ite condition (Val.inl (right := .unit) Val.unit)
          (Val.inr (left := .unit) Val.unit)) :=
        Bool.and_eq_true_iff.mpr ⟨conditionExpression.pure, rfl⟩
      have scrutineeAccepted : Finite.accepts (Val.ite condition (Val.inl (right := .unit) Val.unit)
          (Val.inr (left := .unit) Val.unit)) scrutinee environment = true := by
        obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp
          (conditionExpression.checks environment (Finite.EnvCert.trusted context))
        have checked : (Finite.check (Val.ite condition (Val.inl (right := .unit) Val.unit)
            (Val.inr (left := .unit) Val.unit)) scrutinee environment
              (Finite.EnvCert.trusted context)).isSome = true := by
          simp only [Finite.check, found, Option.bind_eq_bind, Option.bind_some]
          split <;> rfl
        obtain ⟨scrutineeCert, scrutineeFound⟩ := Option.isSome_iff_exists.mp checked
        refine Finite.accepts_of_comparisonFree scrutineeFound ?_
        show (_ && _ && _) = true
        rw [conditionExpression.comparisonFree]
        rfl
      have selected := Finite.RationalOut.sumCases (environment := environment) scrutinee
        scrutineeAccepted
        (fun value => Finite.RationalOut.ret left leftExpression.pure (value, environment)
          (leftExpression.accepted _))
        (fun value => Finite.RationalOut.ret right rightExpression.pure (value, environment)
          (rightExpression.accepted _))
      have same : Sum.elim
            (fun value => FiniteMeasure.dirac (left.eval base leftExpression.pure (value, environment)))
            (fun value => FiniteMeasure.dirac (right.eval base rightExpression.pure (value, environment)))
            ((Val.ite condition (Val.inl (right := .unit) Val.unit)
              (Val.inr (left := .unit) Val.unit)).eval base scrutinee environment) =
          (Program.branch conditionExpression leftExpression rightExpression).measure environment := by
        have evaluated : (Val.ite condition (Val.inl (right := .unit) Val.unit)
            (Val.inr (left := .unit) Val.unit)).eval base scrutinee environment =
            cond (condition.eval base conditionExpression.pure environment)
              (Sum.inl ()) (Sum.inr ()) := by
          cases selected : condition.eval base conditionExpression.pure environment <;>
            simp [Phrase.eval, selected] <;> rfl
        rw [evaluated, Program.measure]
        cases condition.eval base conditionExpression.pure environment <;> rfl
      exact same ▸ selected

/-- Input probabilities agree with source literals on the selected interval. -/
def Program.ParametersMatch {context : Ctx} {source : context ⊢ Prob 𝔹}
    (program : Program source) (probabilities : Probabilities) (offset : Nat) : Prop :=
  ∀ index : Fin program.variables,
    probabilities (offset + index.val) = program.parameters[index]

private theorem threshold_integral (literal : IntervalLiteral) (payoff : Bool → NNRat) :
    (thresholdMeasure literal).integral payoff =
      Finite.IntervalLiteral.complement literal * payoff false + literal.value * payoff true := by
  change _ + (_ + 0) = _
  rw [NNRat.add_zero]

private theorem match_head {context : Ctx} {body : (context, 𝔹) ⊢ Prob 𝔹}
    (literal : IntervalLiteral) (program : Program body) (probabilities : Probabilities)
    (offset : Nat) (aligned : (Program.sample literal program).ParametersMatch probabilities offset) :
    probabilities offset = literal := by
  simpa [Program.parameters] using aligned ⟨0, by simp [Program.variables, Program.parameters]⟩

private theorem match_tail {context : Ctx} {body : (context, 𝔹) ⊢ Prob 𝔹}
    (literal : IntervalLiteral) (program : Program body) (probabilities : Probabilities)
    (offset : Nat) (aligned : (Program.sample literal program).ParametersMatch probabilities offset) :
    program.ParametersMatch probabilities (offset + 1) := by
  intro index
  have selected := aligned ⟨index.val + 1, by simpa only [Program.variables, Program.parameters, List.length_cons] using Nat.succ_lt_succ index.isLt⟩
  simpa [Program.parameters, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using selected

/-- Independent coordinates realize the selected Church source law.
Assignment enumeration occurs only in the semantic reference from Weight. -/
@[trust_claim] theorem Program.run_integral {context : Ctx} {source : context ⊢ Prob 𝔹}
    (program : Program source) (probabilities : Probabilities) (offset : Nat)
    (aligned : program.ParametersMatch probabilities offset)
    (environment : Env base context) (assignment : Nat → Bool) (payoff : Bool → NNRat) :
    (assignmentLaw probabilities program.variables offset assignment).integral
        (fun input => payoff (program.run offset environment input)) =
      (program.measure environment).integral payoff := by
  induction program generalizing offset assignment with
  | ret value => simp [Program.variables, Program.parameters, assignmentLaw, Program.run, Program.measure]
  | threshold literal =>
      have matched : probabilities offset = literal := by
        simpa [Program.parameters] using aligned ⟨0, by simp [Program.variables, Program.parameters]⟩
      simp [Program.variables, Program.parameters, Program.run, Program.measure,
        assignmentLaw, FiniteMeasure.integral_add, FiniteMeasure.integral_scale,
        assign, matched, threshold_integral]
  | sample literal body induction =>
      have head := match_head literal body probabilities offset aligned
      have tail := match_tail literal body probabilities offset aligned
      change (assignmentLaw probabilities (body.variables + 1) offset assignment).integral
          (fun input => payoff (body.run (offset + 1) (input offset, environment) input)) = _
      have branch : (fun input => payoff (body.run (offset + 1) (input offset, environment) input)) =
          (fun input => if input offset then payoff (body.run (offset + 1) (true, environment) input)
            else payoff (body.run (offset + 1) (false, environment) input)) := by
        funext input
        cases input offset <;> rfl
      rw [branch, assignmentLaw_integral_succ,
        assignmentLaw_integral_branch probabilities body.variables (offset + 1) offset (by omega),
        assignmentLaw_integral_branch probabilities body.variables (offset + 1) offset (by omega)]
      simp only [assign, ↓reduceIte, Bool.false_eq_true]
      rw [induction (offset + 1) tail, induction (offset + 1) tail, head]
      rw [Program.measure, FiniteMeasure.integral_bind, threshold_integral]
  | letBool value body induction =>
      simpa only [Program.variables, Program.parameters, Program.run, Program.measure,
        FiniteMeasure.integral_bind, FiniteMeasure.integral_dirac] using
        induction offset aligned (environment := (_, environment)) assignment
  | branch condition left right =>
      simp [Program.variables, Program.parameters, assignmentLaw, Program.run, Program.measure]

end RePPL.Inference.Ch
