import RePPL.Inference.Certificate
import Problib.Inference.Generative
import RePPL.Ch.Finite.Threshold
import Trust.Claim

namespace RePPL.Inference

open Problib.Probability
open RePPL.Ch
open RePPL.Ch.Finite

/-- Independent Bernoulli inputs carry exact normalized rational parameters. -/
abbrev Probabilities := Nat → IntervalLiteral

/-- Replace one input coordinate while preserving every other coordinate. -/
def assign (assignment : Nat → Bool) (key : Nat) (value : Bool) : Nat → Bool :=
  fun input => if input = key then value else assignment input

/-- The finite product input law. This semantic reference enumerates its support. -/
def assignmentLaw (probabilities : Probabilities) :
    Nat → Nat → (Nat → Bool) → FiniteMeasure (Nat → Bool)
  | 0, _, assignment => FiniteMeasure.dirac assignment
  | count + 1, offset, assignment =>
      FiniteMeasure.scale (IntervalLiteral.complement (probabilities offset))
        (assignmentLaw probabilities count (offset + 1) (assign assignment offset false)) +
      FiniteMeasure.scale (probabilities offset).value
        (assignmentLaw probabilities count (offset + 1) (assign assignment offset true))

theorem assignmentLaw_integral_succ (probabilities : Probabilities) (count offset : Nat)
    (assignment : Nat → Bool) (integrand : (Nat → Bool) → NNRat) :
    (assignmentLaw probabilities (count + 1) offset assignment).integral integrand =
      IntervalLiteral.complement (probabilities offset) *
        (assignmentLaw probabilities count (offset + 1)
          (assign assignment offset false)).integral integrand +
      (probabilities offset).value *
        (assignmentLaw probabilities count (offset + 1)
          (assign assignment offset true)).integral integrand := by
  rw [assignmentLaw, FiniteMeasure.integral_add, FiniteMeasure.integral_scale,
    FiniteMeasure.integral_scale]

/-- Normalized Bernoulli inputs preserve every constant integrand. -/
theorem assignmentLaw_integral_constant (probabilities : Probabilities) (count offset : Nat)
    (assignment : Nat → Bool) (constant : NNRat) :
    (assignmentLaw probabilities count offset assignment).integral (fun _ => constant) =
      constant := by
  induction count generalizing offset assignment with
  | zero => exact FiniteMeasure.integral_dirac assignment _
  | succ count induction =>
      rw [assignmentLaw_integral_succ, induction, induction,
        ← NNRat.add_mul, IntervalLiteral.complement_add, NNRat.one_mul]

/-- The product input reference is a probability law, including degenerate parameters. -/
theorem assignmentLaw_total (probabilities : Probabilities) (count offset : Nat)
    (assignment : Nat → Bool) :
    (assignmentLaw probabilities count offset assignment).total = 1 := by
  rw [← FiniteMeasure.integral_one]
  exact assignmentLaw_integral_constant probabilities count offset assignment 1

/-- Randomizing later coordinates preserves a previously selected decision. -/
theorem assignmentLaw_integral_branch (probabilities : Probabilities) (count offset key : Nat)
    (before : key < offset) (assignment : Nat → Bool)
    (whenTrue whenFalse : (Nat → Bool) → NNRat) :
    (assignmentLaw probabilities count offset assignment).integral
      (fun input => if input key then whenTrue input else whenFalse input) =
      if assignment key then
        (assignmentLaw probabilities count offset assignment).integral whenTrue
      else (assignmentLaw probabilities count offset assignment).integral whenFalse := by
  induction count generalizing offset assignment with
  | zero => simp [assignmentLaw]
  | succ count induction =>
      rw [assignmentLaw_integral_succ,
        induction (offset + 1) (by omega), induction (offset + 1) (by omega)]
      have distinct : key ≠ offset := by omega
      simp only [assign, ite_eq_right distinct]
      cases assignment key <;> simp [assignmentLaw_integral_succ]

/-- Acyclic diagram evaluation with exact rational arithmetic and arbitrary Boolean payoff. -/
def Diagram.integrate (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) (reference : Nat) : NNRat :=
  match reference with
  | 0 => payoff false
  | 1 => payoff true
  | index + 2 =>
      match diagram.nodes[index]? with
      | none => 0
      | some node =>
          if _bound : node.low < index + 2 ∧ node.high < index + 2 then
            IntervalLiteral.complement (probabilities node.key) * diagram.integrate probabilities payoff node.low +
              (probabilities node.key).value * diagram.integrate probabilities payoff node.high
          else 0
termination_by reference

theorem Diagram.integrate_node (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) {reference : Nat} {node : Node}
    (found : diagram.node? reference = some node)
    (bounds : node.low < reference ∧ node.high < reference) :
    diagram.integrate probabilities payoff reference =
      IntervalLiteral.complement (probabilities node.key) * diagram.integrate probabilities payoff node.low +
        (probabilities node.key).value * diagram.integrate probabilities payoff node.high := by
  cases reference with
  | zero => simp [Diagram.node?] at found
  | succ reference =>
      cases reference with
      | zero => simp [Diagram.node?] at found
      | succ index =>
          change diagram.nodes[index]? = some node at found
          rw [integrate]
          simp only [found, dite_eq_left bounds]

/-- An unvisited root starts at or after the next fresh input coordinate. -/
def Diagram.AtLeast (diagram : Diagram) (offset reference : Nat) : Prop :=
  match diagram.node? reference with
  | none => True
  | some node => offset ≤ node.key

/-- Strict decision ordering advances both children past the current coordinate. -/
theorem Diagram.after_atLeast (diagram : Diagram) {offset key reference : Nat}
    (lower : offset ≤ key + 1) (after : diagram.After key reference) :
    diagram.AtLeast offset reference := by
  unfold After at after
  unfold AtLeast
  split at after <;> simp_all <;> omega

/-- After a root coordinate is fixed, its selected child carries the remaining integral. -/
theorem Diagram.assignmentLaw_node (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) {reference : Nat} {node : Node}
    (found : diagram.node? reference = some node)
    (bounds : node.low < reference ∧ node.high < reference)
    (count offset : Nat) (before : node.key < offset) (assignment : Nat → Bool) :
    (assignmentLaw probabilities count offset assignment).integral
      (fun input => payoff (diagram.eval input reference)) =
      if assignment node.key then
        (assignmentLaw probabilities count offset assignment).integral
          (fun input => payoff (diagram.eval input node.high))
      else
        (assignmentLaw probabilities count offset assignment).integral
          (fun input => payoff (diagram.eval input node.low)) := by
  calc
    _ = (assignmentLaw probabilities count offset assignment).integral
        (fun input => if input node.key then payoff (diagram.eval input node.high)
          else payoff (diagram.eval input node.low)) := by
      apply FiniteMeasure.integral_congr
      intro input
      rw [diagram.eval_node input found bounds]
      cases input node.key <;> rfl
    _ = _ := assignmentLaw_integral_branch probabilities count offset node.key before
      assignment _ _

/-- Ordered diagram integration equals integration under independent normalized inputs.
Skipped coordinates integrate to one. No assignment enumeration occurs in diagram integration. -/
@[trust_claim] theorem Diagram.integrate_correct (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) {variables : Nat} (valid : diagram.Valid variables)
    (count offset : Nat) (covered : variables ≤ offset + count)
    (assignment : Nat → Bool) (reference : Nat)
    (bound : reference < diagram.nodes.size + 2) (lower : diagram.AtLeast offset reference) :
    (assignmentLaw probabilities count offset assignment).integral
      (fun input => payoff (diagram.eval input reference)) =
      diagram.integrate probabilities payoff reference := by
  induction count generalizing offset assignment reference with
  | zero =>
      cases reference with
      | zero => simp [assignmentLaw, Diagram.eval, Diagram.integrate]
      | succ reference =>
          cases reference with
          | zero => simp [assignmentLaw, Diagram.eval, Diagram.integrate]
          | succ index =>
              have nodeBound : index < diagram.nodes.size := by omega
              have found : diagram.node? (index + 2) = some diagram.nodes[index] := by
                simp [Diagram.node?, nodeBound]
              have localValid := diagram.valid_node valid found
              have after : offset ≤ diagram.nodes[index].key := by
                simpa only [Diagram.AtLeast, found] using lower
              omega
  | succ count induction =>
      cases reference with
      | zero =>
          simpa only [Nat.zero_add, Diagram.eval, Diagram.integrate] using
            assignmentLaw_integral_constant probabilities (count + 1) offset assignment (payoff false)
      | succ reference =>
          cases reference with
          | zero =>
              simpa only [Nat.zero_add, Diagram.eval, Diagram.integrate] using
                assignmentLaw_integral_constant probabilities (count + 1) offset assignment (payoff true)
          | succ index =>
              have nodeBound : index < diagram.nodes.size := by omega
              let node := diagram.nodes[index]
              have found : diagram.node? (index + 2) = some node := by
                simp [Diagram.node?, node, nodeBound]
              have localValid := diagram.valid_node valid found
              have after : offset ≤ node.key := by
                simpa only [Diagram.AtLeast, found] using lower
              have bounds : node.low < index + 2 ∧ node.high < index + 2 :=
                ⟨localValid.2.1, localValid.2.2.1⟩
              by_cases current : node.key = offset
              · rw [assignmentLaw_integral_succ,
                  diagram.assignmentLaw_node probabilities payoff found bounds count (offset + 1)
                    (by omega),
                  diagram.assignmentLaw_node probabilities payoff found bounds count (offset + 1)
                    (by omega)]
                simp only [assign, current, Bool.false_eq_true, ↓reduceIte]
                rw [induction (offset + 1) (by omega) _ node.low (by omega)
                    (diagram.after_atLeast (by omega) localValid.2.2.2.2.1),
                  induction (offset + 1) (by omega) _ node.high (by omega)
                    (diagram.after_atLeast (by omega) localValid.2.2.2.2.2),
                  diagram.integrate_node probabilities payoff found bounds, current]
              · have next : diagram.AtLeast (offset + 1) (index + 2) := by
                  simp only [Diagram.AtLeast, found]
                  omega
                rw [assignmentLaw_integral_succ,
                  induction (offset + 1) (by omega) _ (index + 2) bound next,
                  induction (offset + 1) (by omega) _ (index + 2) bound next,
                  ← NNRat.add_mul, IntervalLiteral.complement_add, NNRat.one_mul]

/-- Evaluate each shared node once, retaining exact rational results by reference. -/
def Diagram.valuesPrefix (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) : Nat → Array NNRat
  | 0 => #[payoff false, payoff true]
  | count + 1 =>
      let values := diagram.valuesPrefix probabilities payoff count
      let value := match diagram.nodes[count]? with
        | none => 0
        | some node =>
            IntervalLiteral.complement (probabilities node.key) * (values[node.low]?.getD 0) +
              (probabilities node.key).value * (values[node.high]?.getD 0)
      values.push value

theorem Diagram.valuesPrefix_size (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) (count : Nat) :
    (diagram.valuesPrefix probabilities payoff count).size = count + 2 := by
  induction count with
  | zero => rfl
  | succ count induction => simp only [valuesPrefix, Array.size_push, induction]

/-- Shared-node evaluation agrees with the semantic recurrence at every retained root. -/
theorem Diagram.valuesPrefix_correct (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) {variables : Nat} (valid : diagram.Valid variables)
    (count : Nat) (within : count ≤ diagram.nodes.size) (reference : Nat)
    (bound : reference < count + 2) :
    (diagram.valuesPrefix probabilities payoff count)[reference]?.getD 0 =
      diagram.integrate probabilities payoff reference := by
  induction count generalizing reference with
  | zero =>
      have terminal : reference = 0 ∨ reference = 1 := by omega
      rcases terminal with terminal | terminal <;> subst reference <;>
        simp [valuesPrefix, integrate]
  | succ count induction =>
      have nodeBound : count < diagram.nodes.size := by omega
      let node := diagram.nodes[count]
      have found : diagram.node? (count + 2) = some node := by
        simp [Diagram.node?, node, nodeBound]
      have localValid := diagram.valid_node valid found
      rw [valuesPrefix]
      simp only [Array.getElem?_push, valuesPrefix_size]
      by_cases last : reference = count + 2
      · subst reference
        simp only [↓reduceIte, Option.getD_some, Array.getElem?_eq_getElem nodeBound]
        rw [induction (by omega) node.low localValid.2.1,
          induction (by omega) node.high localValid.2.2.1]
        exact (diagram.integrate_node probabilities payoff found
          ⟨localValid.2.1, localValid.2.2.1⟩).symm
      · simp only [ite_eq_right last]
        exact induction (by omega) reference (by omega)

/-- One pass over the diagram computes the requested exact Boolean integral. -/
def Diagram.evaluate (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) (reference : Nat) : NNRat :=
  (diagram.valuesPrefix probabilities payoff diagram.nodes.size)[reference]?.getD 0

@[trust_claim] theorem Diagram.evaluate_eq_integrate (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) {variables : Nat} (valid : diagram.Valid variables)
    (reference : Nat) (bound : reference < diagram.nodes.size + 2) :
    diagram.evaluate probabilities payoff reference =
      diagram.integrate probabilities payoff reference :=
  diagram.valuesPrefix_correct probabilities payoff valid diagram.nodes.size (by omega) reference bound

/-- The true-event probability uses exact arithmetic and reuses every shared node. -/
def Diagram.weight (diagram : Diagram) (probabilities : Probabilities) (reference : Nat) : NNRat :=
  diagram.evaluate probabilities (fun value => if value then 1 else 0) reference

/-- Boolean integration is determined by its two exact event weights. -/
theorem Diagram.integrate_decompose (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) (reference : Nat) :
    diagram.integrate probabilities payoff reference =
      diagram.integrate probabilities (fun value => if value then 0 else 1) reference *
          payoff false +
        diagram.integrate probabilities (fun value => if value then 1 else 0) reference *
          payoff true := by
  induction reference using Nat.strongRecOn with
  | ind reference induction =>
      cases reference with
      | zero => simp [integrate]
      | succ reference =>
          cases reference with
          | zero => simp [integrate]
          | succ index =>
              simp only [integrate]
              split
              · simp
              · rename_i node found
                split
                · rename_i bounds
                  rw [induction node.low bounds.1, induction node.high bounds.2]
                  simp only [NNRat.mul_add, NNRat.add_mul, NNRat.mul_assoc]
                  exact NNRat.add_add_add_comm _ _ _ _
                · simp

/-- The compressed Boolean output law contains two exact rational rows. -/
def Diagram.law (diagram : Diagram) (probabilities : Probabilities)
    (reference : Nat) : FiniteMeasure Bool :=
  FiniteMeasure.scale
      (diagram.evaluate probabilities (fun value => if value then 0 else 1) reference)
      (FiniteMeasure.dirac false) +
    FiniteMeasure.scale (diagram.weight probabilities reference) (FiniteMeasure.dirac true)

/-- Compression preserves arbitrary Boolean payoffs. -/
theorem Diagram.law_integral (diagram : Diagram) (probabilities : Probabilities)
    (payoff : Bool → NNRat) {variables : Nat} (valid : diagram.Valid variables)
    (reference : Nat) (bound : reference < diagram.nodes.size + 2) :
    (diagram.law probabilities reference).integral payoff =
      diagram.integrate probabilities payoff reference := by
  rw [law, FiniteMeasure.integral_add, FiniteMeasure.integral_scale,
    FiniteMeasure.integral_scale, FiniteMeasure.integral_dirac, FiniteMeasure.integral_dirac,
    weight, evaluate_eq_integrate diagram probabilities _ valid reference bound,
    evaluate_eq_integrate diagram probabilities _ valid reference bound]
  exact (diagram.integrate_decompose probabilities payoff reference).symm

/-- Independent normalized Bernoulli inputs give the source circuit its output measure. -/
def Circuit.law (source : Circuit) (probabilities : Probabilities) : FiniteMeasure Bool :=
  FiniteMeasure.map source.eval
    (assignmentLaw probabilities source.variables 0 (fun _ => false))

@[trust_claim] theorem Circuit.law_total (source : Circuit) (probabilities : Probabilities) :
    (source.law probabilities).total = 1 := by
  rw [law, FiniteMeasure.total_map, assignmentLaw_total]

/-- A checked compilation computes every source integral through shared-node arithmetic. -/
theorem checkCompilation_integral {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true)
    (probabilities : Probabilities) (payoff : Bool → NNRat) :
    compilation.diagram.evaluate probabilities payoff (compilation.rootAt source.root) =
      (source.law probabilities).integral payoff := by
  have valid := checkCompilation_valid accepted
  have bound := compilation.rootAt_bound valid source.root valid.1.1
  have lower : compilation.diagram.AtLeast 0 (compilation.rootAt source.root) := by
    unfold Diagram.AtLeast
    split <;> simp
  rw [Diagram.evaluate_eq_integrate _ _ _ valid.2.1 _ bound]
  rw [← compilation.diagram.integrate_correct probabilities payoff valid.2.1
    source.variables 0 (by omega) (fun _ => false) _ bound lower]
  rw [Circuit.law, FiniteMeasure.integral_map]
  apply FiniteMeasure.integral_congr
  intro assignment
  rw [checkCompilation_sound accepted]

/-- Accepted compilation and exact weighting preserve the complete source probability law. -/
@[trust_claim] theorem checkCompilation_law {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true) (probabilities : Probabilities) :
    compilation.diagram.law probabilities (compilation.rootAt source.root) ≈ₘ
      source.law probabilities := by
  have valid := checkCompilation_valid accepted
  have bound := compilation.rootAt_bound valid source.root valid.1.1
  intro payoff
  rw [Diagram.law_integral _ _ _ valid.2.1 _ bound,
    ← Diagram.evaluate_eq_integrate _ _ _ valid.2.1 _ bound]
  exact checkCompilation_integral accepted probabilities payoff

/-- The returned exact true weight is the source event probability. -/
@[trust_claim] theorem checkCompilation_weight {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true) (probabilities : Probabilities) :
    compilation.diagram.weight probabilities (compilation.rootAt source.root) =
      (source.law probabilities).mass true := by
  rw [Diagram.weight, checkCompilation_integral accepted,
    FiniteMeasure.mass_eq_integral_indicator]

/-- Accepted compilation transports any finite input measure, including dependent inputs. -/
@[trust_claim] theorem checkCompilation_measure {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true)
    (inputs : FiniteMeasure (Nat → Bool)) :
    FiniteMeasure.map (compilation.diagram.eval · (compilation.rootAt source.root)) inputs ≈ₘ
      FiniteMeasure.map source.eval inputs := by
  intro payoff
  rw [FiniteMeasure.integral_map, FiniteMeasure.integral_map]
  apply FiniteMeasure.integral_congr
  intro assignment
  rw [checkCompilation_sound accepted]

end RePPL.Inference
