import RePPL.Ag.Finite.Rows.Law
import RePPL.Ag.Templates.ExactBlock

/-! Uniform draws read through one threshold.

`let u ← uniform; next` is finite when the rows of `next` read `u` only by
comparing it with one threshold. Every comparison of the draw then has one
answer, so each row has two settled forms: every comparison `true`, at the
threshold's probability, and every comparison `false`, at its complement.
Repeated comparisons of the same draw stay correlated, never independent
coins. Linkage's name draw is the motivating case:
`return (if u < 1/2 then "Smith" else "Smyth")`.

A threshold is a literal or an interval parameter of the outer context, so the
two weights stay Church values over that context. Any other reading of `u`
(arithmetic on it, two different thresholds, or `u` returned itself) has no
rows here, and the row compiler refuses it as continuous dependence. -/

set_option autoImplicit false

namespace RePPL.Ag.Rows

open RePPL.Ch RePPL.Ch.Semantics Problib.Measure Problib.Real Problib.Probability
open Problib.Measure.Real (uniform01 uniform01_isProbability unitThreshold
  unitThreshold_measurable)
open RePPL.Ag.Reflection.Discrete (thresholdLaw)
open RePPL.Ag.Templates (trueMass falseMass trueMass_eval falseMass_eval)

/-- A threshold a draw is compared against: a literal, or an interval
parameter of the outer context. -/
inductive Cut (context : Ctx) where
  | literal (value : IntervalLiteral)
  | parameter (bound : Var context (ty% 𝕀))

namespace Cut

variable {context : Ctx}

/-- The threshold as a value of the outer context. -/
def value : Cut context → (context ⊢ 𝕀)
  | .literal given => .interval given
  | .parameter bound => .var bound

/-- The threshold as written beneath the draw. -/
def beneath : Cut context → ((context, 𝕀) ⊢ 𝕀)
  | .literal given => .interval given
  | .parameter bound => .var (.tail bound)

/-- Whether two thresholds are one threshold. -/
def same : Cut context → Cut context → Bool
  | .literal left, .literal right => decide (left.value = right.value)
  | .parameter left, .parameter right => decide (left = right)
  | _, _ => false

theorem value_pure (cut : Cut context) : Pure cut.value := by
  cases cut <;> rfl

theorem beneath_pure (cut : Cut context) : Pure cut.beneath := by
  cases cut <;> rfl

theorem beneath_eval (cut : Cut context) (draw : base.unitInterval) (input : Env base context) :
    cut.beneath.eval base cut.beneath_pure (draw, input) =
      cut.value.eval base cut.value_pure input := by
  cases cut <;> rfl

theorem same_eval {left right : Cut context} (same : left.same right = true)
    (input : Env base context) :
    left.value.eval base left.value_pure input = right.value.eval base right.value_pure input := by
  cases left with
  | literal first =>
      cases right with
      | literal second =>
          obtain ⟨firstValue, _⟩ := first
          obtain ⟨secondValue, _⟩ := second
          have equal : firstValue = secondValue := of_decide_eq_true same
          subst equal
          rfl
      | parameter _ => exact Bool.noConfusion same
  | parameter first =>
      cases right with
      | literal _ => exact Bool.noConfusion same
      | parameter second =>
          have equal : first = second := of_decide_eq_true same
          subst equal
          rfl

end Cut

/-- A value beneath a draw that reads the draw only through threshold
comparisons. -/
@[trust_claim] inductive Decoded {rest : Ctx} : {ty : Ty} → ((rest, 𝕀) ⊢ ty) → Type where
  | var {ty : Ty} (bound : Var rest ty) : Decoded (Val.var (.tail bound))
  | unit : Decoded Val.unit
  | bool (value : Bool) : Decoded (Val.bool value)
  | atom (value : String) : Decoded (Val.atom value)
  | nat (value : Nat) : Decoded (Val.nat value)
  | real (value : Rat) : Decoded (Val.real value)
  | nnrat (value : NNRat) : Decoded (Val.nnrat value)
  | interval (value : IntervalLiteral) : Decoded (Val.interval value)
  | cut (threshold : Cut rest) :
      Decoded (Val.intervalLt (Val.var .head) threshold.beneath)
  | pair {left right : Ty} {first : (rest, 𝕀) ⊢ left} {second : (rest, 𝕀) ⊢ right} :
      Decoded first → Decoded second → Decoded (Val.pair first second)
  | ite {ty : Ty} {condition : (rest, 𝕀) ⊢ 𝔹} {high low : (rest, 𝕀) ⊢ ty} :
      Decoded condition → Decoded high → Decoded low → Decoded (Val.ite condition high low)
  | atomEq {first second : (rest, 𝕀) ⊢ .atom} :
      Decoded first → Decoded second → Decoded (Phrase.atomEq first second)
  | unary {argument result : Ty} (op : UnaryOp argument result) {operand : (rest, 𝕀) ⊢ argument} :
      Decoded operand → Decoded (Phrase.unary op operand)
  | binary {left right result : Ty} (op : BinaryOp left right result)
      {first : (rest, 𝕀) ⊢ left} {second : (rest, 𝕀) ⊢ right} :
      Decoded first → Decoded second → Decoded (Phrase.binary op first second)

namespace Decoded

variable {rest : Ctx}

/-- Every threshold the value compares the draw against. -/
def cuts {ty : Ty} {value : (rest, 𝕀) ⊢ ty} : Decoded value → List (Cut rest)
  | .var _ | .unit | .bool _ | .atom _ | .nat _ | .real _ | .nnrat _ | .interval _ => []
  | .cut threshold => [threshold]
  | .pair first second => first.cuts ++ second.cuts
  | .ite condition high low => condition.cuts ++ (high.cuts ++ low.cuts)
  | .atomEq first second => first.cuts ++ second.cuts
  | .unary _ operand => operand.cuts
  | .binary _ first second => first.cuts ++ second.cuts

/-- The value with every comparison against the draw answered. -/
def settle {ty : Ty} {value : (rest, 𝕀) ⊢ ty} : Decoded value → Bool → (rest ⊢ ty)
  | .var bound, _ => .var bound
  | .unit, _ => .unit
  | .bool given, _ => .bool given
  | .atom given, _ => .atom given
  | .nat given, _ => .nat given
  | .real given, _ => .real given
  | .nnrat given, _ => .nnrat given
  | .interval given, _ => .interval given
  | .cut _, answer => .bool answer
  | .pair first second, answer => .pair (first.settle answer) (second.settle answer)
  | .ite condition high low, answer =>
      .ite (condition.settle answer) (high.settle answer) (low.settle answer)
  | .atomEq first second, answer => .atomEq (first.settle answer) (second.settle answer)
  | .unary op operand, answer => .unary op (operand.settle answer)
  | .binary op first second, answer => .binary op (first.settle answer) (second.settle answer)

/-- Where every threshold's comparison has one answer, the value is its
settled form. -/
@[trust_claim] theorem settle_eval {ty : Ty} {value : (rest, 𝕀) ⊢ ty} (decoded : Decoded value)
    (answer : Bool) (draw : base.unitInterval) (input : Env base rest)
    (agree : ∀ threshold, threshold ∈ decoded.cuts →
      base.intervalLt draw (threshold.value.eval base threshold.value_pure input) = answer)
    (pure : Pure value) (settled : Pure (decoded.settle answer)) :
    value.eval base pure (draw, input) = (decoded.settle answer).eval base settled input := by
  induction decoded with
  | var _ | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | interval _ => rfl
  | cut threshold =>
      have agrees := agree threshold List.mem_cons_self
      change base.intervalLt draw (threshold.beneath.eval base (Pure.right pure) (draw, input)) = _
      rw [Cut.beneath_eval]
      exact agrees
  | pair first second firstEq secondEq =>
      simp only [cuts, List.mem_append] at agree
      simp only [settle, Phrase.eval]
      rw [firstEq (fun threshold member => agree threshold (Or.inl member))
          (Pure.left pure) (Pure.left settled),
        secondEq (fun threshold member => agree threshold (Or.inr member))
          (Pure.right pure) (Pure.right settled)]
  | ite condition high low conditionEq highEq lowEq =>
      simp only [cuts, List.mem_append] at agree
      simp only [settle, Phrase.eval]
      rw [conditionEq (fun threshold member => agree threshold (Or.inl member))
          (Pure.left pure) (Pure.left settled),
        highEq (fun threshold member => agree threshold (Or.inr (Or.inl member)))
          (Pure.left (Pure.right pure)) (Pure.left (Pure.right settled)),
        lowEq (fun threshold member => agree threshold (Or.inr (Or.inr member)))
          (Pure.right (Pure.right pure)) (Pure.right (Pure.right settled))]
  | atomEq first second firstEq secondEq =>
      simp only [cuts, List.mem_append] at agree
      simp only [settle, Phrase.eval]
      rw [firstEq (fun threshold member => agree threshold (Or.inl member))
          (Pure.left pure) (Pure.left settled),
        secondEq (fun threshold member => agree threshold (Or.inr member))
          (Pure.right pure) (Pure.right settled)]
  | unary op operand operandEq =>
      simp only [cuts] at agree
      simp only [settle, Phrase.eval]
      rw [operandEq agree pure settled]
  | binary op first second firstEq secondEq =>
      simp only [cuts, List.mem_append] at agree
      simp only [settle, Phrase.eval]
      rw [firstEq (fun threshold member => agree threshold (Or.inl member))
          (Pure.left pure) (Pure.left settled),
        secondEq (fun threshold member => agree threshold (Or.inr member))
          (Pure.right pure) (Pure.right settled)]

/-- Settling a pure value leaves it pure: a comparison becomes a Boolean
literal and every other node keeps its children. -/
theorem settle_pure {ty : Ty} {value : (rest, 𝕀) ⊢ ty} (decoded : Decoded value)
    (answer : Bool) (pure : Pure value) : Pure (decoded.settle answer) := by
  induction decoded with
  | var _ => exact pure
  | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | interval _ | cut _ => rfl
  | pair _ _ firstPure secondPure | atomEq _ _ firstPure secondPure
  | binary _ _ _ firstPure secondPure =>
      exact Bool.and_eq_true_iff.mpr ⟨firstPure (Pure.left pure), secondPure (Pure.right pure)⟩
  | ite _ _ _ conditionPure highPure lowPure =>
      exact Bool.and_eq_true_iff.mpr ⟨conditionPure (Pure.left pure),
        Bool.and_eq_true_iff.mpr ⟨highPure (Pure.left (Pure.right pure)),
          lowPure (Pure.right (Pure.right pure))⟩⟩
  | unary _ _ operandPure => exact operandPure pure

/-! ### Recognition -/

/-- What recognition can return at a judgment: decoding evidence for a value
beneath a draw, and nothing anywhere else. -/
def Candidate : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Type
  | .unitInterval :: _, .val _, value => Decoded value
  | _, _, _ => Empty

private def recognizeAt : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Option (Candidate context judgment phrase)
  | .unitInterval :: _, .val _, .var (.tail bound) => some (Decoded.var bound)
  | .unitInterval :: _, .val _, .unit => some Decoded.unit
  | .unitInterval :: _, .val _, .bool given => some (Decoded.bool given)
  | .unitInterval :: _, .val _, .atom given => some (Decoded.atom given)
  | .unitInterval :: _, .val _, .nat given => some (Decoded.nat given)
  | .unitInterval :: _, .val _, .real given => some (Decoded.real given)
  | .unitInterval :: _, .val _, .nnrat given => some (Decoded.nnrat given)
  | .unitInterval :: _, .val _, .interval given => some (Decoded.interval given)
  | .unitInterval :: _, .val _, .binary .intervalLt (.var .head) (.interval given) =>
      some (Decoded.cut (.literal given))
  | .unitInterval :: _, .val _, .binary .intervalLt (.var .head) (.var (.tail bound)) =>
      some (Decoded.cut (.parameter bound))
  | .unitInterval :: _, .val _, .pair first second => do
      let first : Decoded first ← recognizeAt first
      let second : Decoded second ← recognizeAt second
      return Decoded.pair first second
  | .unitInterval :: _, .val _, .ite condition high low => do
      let condition : Decoded condition ← recognizeAt condition
      let high : Decoded high ← recognizeAt high
      let low : Decoded low ← recognizeAt low
      return Decoded.ite condition high low
  | .unitInterval :: _, .val _, .atomEq first second => do
      let first : Decoded first ← recognizeAt first
      let second : Decoded second ← recognizeAt second
      return Decoded.atomEq first second
  | .unitInterval :: _, .val _, .unary op operand => do
      let operand : Decoded operand ← recognizeAt operand
      return Decoded.unary op operand
  | .unitInterval :: _, .val _, .binary op first second => do
      let first : Decoded first ← recognizeAt first
      let second : Decoded second ← recognizeAt second
      return Decoded.binary op first second
  | _, _, _ => none
termination_by structural _ _ phrase => phrase

/-- Recognize a value beneath a draw that reads the draw only through
threshold comparisons. -/
def recognize {ty : Ty} (value : (rest, 𝕀) ⊢ ty) : Option (Decoded value) :=
  recognizeAt value

end Decoded


/-! ### Rows beneath a draw -/

theorem Cut.truePure {rest : Ctx} (threshold : Cut rest) : Pure (trueMass threshold.value) := by
  cases threshold <;> rfl

theorem Cut.falsePure {rest : Ctx} (threshold : Cut rest) : Pure (falseMass threshold.value) := by
  cases threshold <;> rfl

/-- One threshold for every comparison, when there is any comparison. -/
def commonCut {rest : Ctx} : List (Cut rest) → Option (Option (Cut rest))
  | [] => some none
  | first :: others => if others.all first.same then some (some first) else none

theorem commonCut_agree {rest : Ctx} {cuts : List (Cut rest)} {first : Cut rest}
    (common : commonCut cuts = some (some first)) (input : Env base rest) :
    ∀ threshold, threshold ∈ cuts →
      threshold.value.eval base threshold.value_pure input =
        first.value.eval base first.value_pure input := by
  intro threshold member
  cases cuts with
  | nil => exact absurd member List.not_mem_nil
  | cons head others =>
      simp only [commonCut] at common
      split at common
      · rename_i all
        obtain rfl := Option.some.inj (Option.some.inj common)
        rcases List.mem_cons.mp member with equal | inOthers
        · rw [equal]
        · exact (Cut.same_eval (List.all_eq_true.mp all threshold inOthers) input).symm
      · cases common

theorem commonCut_none {rest : Ctx} {cuts : List (Cut rest)}
    (common : commonCut cuts = some none) : cuts = [] := by
  cases cuts with
  | nil => rfl
  | cons head others =>
      simp only [commonCut] at common
      split at common <;> cases common

/-- A row beneath a draw whose outcome and weight read the draw only through
threshold comparisons. -/
structure Drawn (rest : Ctx) (ty : Ty) where
  row : Row (.unitInterval :: rest) ty
  outcome : Decoded row.outcome
  weight : Decoded row.weight

namespace Drawn

variable {rest : Ctx} {ty : Ty}

/-- Every threshold the row compares the draw against. -/
def cuts (drawn : Drawn rest ty) : List (Cut rest) :=
  drawn.outcome.cuts ++ drawn.weight.cuts

/-- The row with every comparison against the draw answered. -/
def settle (drawn : Drawn rest ty) (answer : Bool) : Row rest ty where
  outcome := drawn.outcome.settle answer
  weight := drawn.weight.settle answer
  outcomePure := drawn.outcome.settle_pure answer drawn.row.outcomePure
  weightPure := drawn.weight.settle_pure answer drawn.row.weightPure

/-- Where every comparison of the row has one answer, its point mass is its
settled row's. -/
@[trust_claim] theorem settle_measure (result : FirstOrder ty) (drawn : Drawn rest ty)
    (answer : Bool) (draw : base.unitInterval) (input : Env base rest)
    (agree : ∀ threshold, threshold ∈ drawn.cuts →
      base.intervalLt draw (threshold.value.eval base threshold.value_pure input) = answer) :
    drawn.row.measure result (draw, input) = (drawn.settle answer).measure result input := by
  unfold Row.measure
  rw [drawn.outcome.settle_eval answer draw input
      (fun threshold member => agree threshold (List.mem_append_left _ member))
      drawn.row.outcomePure (drawn.settle answer).outcomePure,
    drawn.weight.settle_eval answer draw input
      (fun threshold member => agree threshold (List.mem_append_right _ member))
      drawn.row.weightPure (drawn.settle answer).weightPure]
  rfl

/-- Decode every row beneath a draw, or none. -/
def decodeAll : List (Row (.unitInterval :: rest) ty) → Option (List (Drawn rest ty))
  | [] => some []
  | row :: rows =>
      match Decoded.recognize row.outcome, Decoded.recognize row.weight, decodeAll rows with
      | some outcome, some weight, some drawn => some (⟨row, outcome, weight⟩ :: drawn)
      | _, _, _ => none

theorem decodeAll_rows : (rows : List (Row (.unitInterval :: rest) ty)) →
    {drawn : List (Drawn rest ty)} → decodeAll rows = some drawn → drawn.map Drawn.row = rows
  | [], _, decoded => by cases decoded; rfl
  | row :: rows, _, decoded => by
      simp only [decodeAll] at decoded
      revert decoded
      cases Decoded.recognize row.outcome <;> cases Decoded.recognize row.weight <;>
        cases tail : decodeAll rows <;> intro decoded <;> cases decoded
      exact congrArg (List.cons row) (decodeAll_rows rows tail)

/-- Every threshold any row compares the draw against. -/
def allCuts (drawn : List (Drawn rest ty)) : List (Cut rest) :=
  drawn.flatMap Drawn.cuts

/-- The rows of a draw read through its threshold. With no comparison each
row is settled once. With one threshold each row is settled both ways, at the
threshold's probability and at its complement, so repeated comparisons of one
draw keep one answer. -/
def drawRows : Option (Cut rest) → List (Drawn rest ty) → List (Row rest ty)
  | none, drawn => drawn.map (·.settle true)
  | some threshold, drawn => drawn.flatMap fun row =>
      [(row.settle true).scale (trueMass threshold.value) threshold.truePure,
        (row.settle false).scale (falseMass threshold.value) threshold.falsePure]

end Drawn

/-- The table beneath a draw, when every row reads the draw only through one
threshold. -/
def drawTable? {rest : Ctx} {ty : Ty} (inner : Table (.unitInterval :: rest) ty) :
    Option (Table rest ty) :=
  match Drawn.decodeAll inner.rows with
  | none => none
  | some drawn =>
      match commonCut (Drawn.allCuts drawn) with
      | none => none
      | some cut =>
          match Drawn.drawRows cut drawn with
          | [] => none
          | first :: others => some ⟨first :: others, List.cons_ne_nil _ _⟩

theorem drawTable?_spec {rest : Ctx} {ty : Ty} {inner : Table (.unitInterval :: rest) ty}
    {table : Table rest ty} (found : drawTable? inner = some table) :
    ∃ drawn cut, Drawn.decodeAll inner.rows = some drawn ∧
      commonCut (Drawn.allCuts drawn) = some cut ∧ table.rows = Drawn.drawRows cut drawn := by
  unfold drawTable? at found
  split at found
  · cases found
  · rename_i drawn decoded
    split at found
    · cases found
    · rename_i cut common
      split at found
      · cases found
      · rename_i first others built
        cases found
        exact ⟨drawn, cut, decoded, common, built.symm⟩

private theorem discrete_measurable {α : Type} (function : α → ENNReal) :
    ENNRealMeasurable (Space.discrete α) function :=
  fun _ => True.intro

private theorem add_left_comm {α : Type} {space : Space α} (first second third : Measure space) :
    Measure.add first (Measure.add second third) =
      Measure.add second (Measure.add first third) := by
  rw [← Measure.add_assoc, Measure.add_comm first second, Measure.add_assoc]

private theorem add_swap_middle {α : Type} {space : Space α} (first second third fourth : Measure space) :
    Measure.add (Measure.add first second) (Measure.add third fourth) =
      Measure.add (Measure.add first third) (Measure.add second fourth) := by
  rw [Measure.add_assoc, add_left_comm second third fourth, ← Measure.add_assoc]

/-- Both settlings of every row, weighted by the threshold's two
probabilities, sum to the two settled tables so weighted. -/
private theorem drawRows_measure {rest : Ctx} {ty : Ty} (result : FirstOrder ty)
    (threshold : Cut rest) (input : Env base rest) :
    (drawn : List (Drawn rest ty)) →
    Measure.listSum ((Drawn.drawRows (some threshold) drawn).map
        fun row => row.measure result input) =
      Measure.add
        (Measure.smul (ENNReal.finite ((trueMass threshold.value).eval base threshold.truePure input))
          (Measure.listSum (drawn.map fun row => (row.settle true).measure result input)))
        (Measure.smul (ENNReal.finite ((falseMass threshold.value).eval base threshold.falsePure input))
          (Measure.listSum (drawn.map fun row => (row.settle false).measure result input)))
  | [] => by
      change Measure.zero _ = Measure.add (Measure.smul _ (Measure.listSum []))
        (Measure.smul _ (Measure.listSum []))
      rw [smul_listSum, smul_listSum]
      exact (Measure.add_zero _).symm
  | row :: rest => by
      have tail := drawRows_measure result threshold input rest
      simp only [Drawn.drawRows, List.flatMap_cons, List.map_append] at tail ⊢
      rw [listSum_append, tail]
      change Measure.add (Measure.add ((Row.scale _ _ (row.settle true)).measure result input)
          (Measure.add ((Row.scale _ _ (row.settle false)).measure result input) (Measure.zero _))) _ =
        Measure.add (Measure.smul _ (Measure.add _ _)) (Measure.smul _ (Measure.add _ _))
      rw [Row.scale_measure, Row.scale_measure, Measure.add_zero, Measure.smul_add, Measure.smul_add]
      exact add_swap_middle _ _ _ _

/-- A draw read through its rows' one threshold is its draw table. -/
@[trust_claim] theorem draw_rows {rest : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext rest} (result : FirstOrder ty)
    {next : Code (.unitInterval :: rest) grade ty} {inner : Table (.unitInterval :: rest) ty}
    {table : Table rest ty}
    (innerRows : ∀ intervalType : FirstOrder .unitInterval,
      RowsFor (FirstOrderContext.cons intervalType environment) result next inner)
    (found : drawTable? inner = some table) :
    RowsFor environment result (Code.bind (Code.prim .uniform .argsNil) next) table := by
  obtain ⟨drawn, cut, decoded, common, rows⟩ := drawTable?_spec found
  intro meaning derivation input
  obtain ⟨intervalType, sourceMeaning, continuationMeaning, sourceDerivation,
    continuationDerivation, equal⟩ := derivation
  have inside := innerRows intervalType continuationMeaning continuationDerivation
  have listed := Drawn.decodeAll_rows inner.rows decoded
  rw [equal, Meaning.bind_apply]
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable]
  change lintegral (sourceMeaning.kernel input)
    (fun draw => continuationMeaning.kernel (draw, input) set) = _
  rw [sourceDerivation]
  simp only [inside]
  change lintegral uniform01 (fun draw => inner.measure result (draw, input) set) = _
  unfold Table.measure
  rw [rows, ← listed]
  cases cut with
  | none =>
      have noCuts := commonCut_none common
      have constant : ∀ draw : base.unitInterval,
          Measure.listSum ((drawn.map Drawn.row).map fun row => row.measure result (draw, input)) =
            Measure.listSum (drawn.map fun row => (row.settle true).measure result input) := by
        intro draw
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro row member
        refine row.settle_measure result true draw input fun threshold inRow => ?_
        have inAll : threshold ∈ Drawn.allCuts drawn := List.mem_flatMap.mpr ⟨row, member, inRow⟩
        rw [noCuts] at inAll
        exact absurd inAll List.not_mem_nil
      simp only [constant]
      rw [lintegral_const, uniform01_isProbability.univ_eq_one, ENNReal.mul_one]
      simp only [Drawn.drawRows, List.map_map]
      rfl
  | some threshold =>
      let level := threshold.value.eval base threshold.value_pure input
      have split : ∀ draw : base.unitInterval,
          Measure.listSum ((drawn.map Drawn.row).map fun row => row.measure result (draw, input)) =
            cond (unitThreshold level draw)
              (Measure.listSum (drawn.map fun row => (row.settle true).measure result input))
              (Measure.listSum (drawn.map fun row => (row.settle false).measure result input)) := by
        intro draw
        rw [List.map_map]
        cases answer : unitThreshold level draw <;>
        · change _ = Measure.listSum _
          congr 1
          apply List.map_congr_left
          intro row member
          refine row.settle_measure result _ draw input fun other inRow => ?_
          rw [commonCut_agree common input other (List.mem_flatMap.mpr ⟨row, member, inRow⟩)]
          exact answer
      simp only [split]
      rw [← lintegral_map uniform01 (unitThreshold level) (unitThreshold_measurable level)
        (integrand := fun answer => cond answer
          (Measure.listSum (drawn.map fun row => (row.settle true).measure result input))
          (Measure.listSum (drawn.map fun row => (row.settle false).measure result input)) set)
        (discrete_measurable _)]
      change lintegral (thresholdLaw level) _ = _
      rw [lintegral_bool, drawRows_measure, Measure.add_apply_measurable _ _ setMeasurable,
        Measure.smul_apply_measurable _ _ setMeasurable,
        Measure.smul_apply_measurable _ _ setMeasurable,
        trueMass_eval threshold.value threshold.value_pure _ input,
        falseMass_eval threshold.value threshold.value_pure _ input, ENNReal.add_comm]
      rfl

end RePPL.Ag.Rows
