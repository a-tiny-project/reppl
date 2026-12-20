module

public import Probability.Inference.KnowledgeCompilation.Count
public import Probability.Discrete.Finite.Measure
public import Probability.Discrete.NNRat

@[expose] public section

namespace Probability.Inference.KnowledgeCompilation

open Probability.Discrete

/-- With one omitted Boolean input, on-path counting gives one but exact counting gives two. -/
theorem countOmitting_necessary :
    ∃ (diagram : Diagram) (order : List Nat) (weights : Weights NNRat),
      diagram.Valid order ∧
      diagram.countOmitting NNRat.semiring weights (fun _ => 1) 1 ≠
        diagram.countAt NNRat.semiring order weights (fun _ => 1) 1 := by
  apply countOmitting_necessary_of_nonidempotent NNRat.semiring
  intro equal
  have rational := congrArg NNRat.val equal
  simp [NNRat.semiring, NNRat.val_add, NNRat.val_one] at rational
  have two : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
  rw [two] at rational
  exact (by decide : (2 : Rat) ≠ 1) rational

def Normalized (weights : Weights NNRat) : Prop :=
  ∀ key, (weights key).1 + (weights key).2 = 1

def inputLaw (weights : Weights NNRat) :
    List Nat → (Nat → Bool) → FiniteMeasure (Nat → Bool)
  | [], assignment => FiniteMeasure.dirac assignment
  | key :: rest, assignment =>
      FiniteMeasure.scale (weights key).1 (inputLaw weights rest (assign assignment key false)) +
      FiniteMeasure.scale (weights key).2 (inputLaw weights rest (assign assignment key true))

theorem inputLaw_integral_cons (weights : Weights NNRat) (key : Nat) (rest : List Nat)
    (assignment : Nat → Bool) (integrand : (Nat → Bool) → NNRat) :
    (inputLaw weights (key :: rest) assignment).integral integrand =
      (weights key).1 * (inputLaw weights rest (assign assignment key false)).integral integrand +
      (weights key).2 * (inputLaw weights rest (assign assignment key true)).integral integrand := by
  rw [inputLaw, FiniteMeasure.integral_add, FiniteMeasure.integral_scale,
    FiniteMeasure.integral_scale]

theorem inputLaw_integral (weights : Weights NNRat) (order : List Nat)
    (assignment : Nat → Bool) (integrand : (Nat → Bool) → NNRat) :
    (inputLaw weights order assignment).integral integrand =
      orderedSum NNRat.semiring weights order assignment integrand := by
  induction order generalizing assignment with
  | nil => exact FiniteMeasure.integral_dirac assignment integrand
  | cons key rest induction =>
      rw [inputLaw_integral_cons, induction, induction]
      rfl

theorem inputLaw_integral_constant {weights : Weights NNRat} (normalized : Normalized weights)
    (order : List Nat) (assignment : Nat → Bool) (constant : NNRat) :
    (inputLaw weights order assignment).integral (fun _ => constant) = constant := by
  induction order generalizing assignment with
  | nil => exact FiniteMeasure.integral_dirac assignment _
  | cons key rest induction =>
      rw [inputLaw_integral_cons, induction, induction, ← NNRat.add_mul, normalized key,
        NNRat.one_mul]

theorem inputLaw_total {weights : Weights NNRat} (normalized : Normalized weights)
    (order : List Nat) (assignment : Nat → Bool) :
    (inputLaw weights order assignment).total = 1 := by
  rw [← FiniteMeasure.integral_one]
  exact inputLaw_integral_constant normalized order assignment 1

theorem inputLaw_integral_branch (weights : Weights NNRat) (order : List Nat) (key : Nat)
    (outside : key ∉ order) (assignment : Nat → Bool)
    (whenTrue whenFalse : (Nat → Bool) → NNRat) :
    (inputLaw weights order assignment).integral
      (fun input => if input key then whenTrue input else whenFalse input) =
      if assignment key then (inputLaw weights order assignment).integral whenTrue
      else (inputLaw weights order assignment).integral whenFalse := by
  induction order generalizing assignment with
  | nil => simp [inputLaw]
  | cons label rest induction =>
      have distinct : key ≠ label := fun same => outside (same ▸ List.mem_cons_self)
      have later : key ∉ rest := fun member => outside (List.mem_cons_of_mem _ member)
      rw [inputLaw_integral_cons, induction later, induction later]
      simp only [assign, ite_eq_right distinct]
      cases assignment key <;> simp [inputLaw_integral_cons]

def Circuit.law (source : Circuit) (weights : Weights NNRat) : FiniteMeasure Bool :=
  FiniteMeasure.map source.eval
    (inputLaw weights (List.range source.variables) (fun _ => false))

theorem Circuit.law_total (source : Circuit) {weights : Weights NNRat}
    (normalized : Normalized weights) : (source.law weights).total = 1 := by
  rw [Circuit.law, FiniteMeasure.total_map, inputLaw_total normalized]

def Diagram.weight (diagram : Diagram) (weights : Weights NNRat) (reference : Nat) : NNRat :=
  diagram.countOmitting NNRat.semiring weights (fun value => if value then 1 else 0) reference

def Diagram.law (diagram : Diagram) (weights : Weights NNRat)
    (reference : Nat) : FiniteMeasure Bool :=
  FiniteMeasure.scale
      (diagram.countOmitting NNRat.semiring weights (fun value => if value then 0 else 1) reference)
      (FiniteMeasure.dirac false) +
    FiniteMeasure.scale (diagram.weight weights reference) (FiniteMeasure.dirac true)

theorem integral_bool_decompose (measure : FiniteMeasure Bool) (payoff : Bool → NNRat) :
    measure.integral payoff =
      measure.integral (fun value => if value then 0 else 1) * payoff false +
        measure.integral (fun value => if value then 1 else 0) * payoff true := by
  rcases measure with ⟨rows⟩
  induction rows with
  | nil => simp [FiniteMeasure.integral, integralWeights]
  | cons row rest induction =>
      rcases row with ⟨value, weight⟩
      simp only [FiniteMeasure.integral, integralWeights] at induction ⊢
      rw [induction, NNRat.add_mul, NNRat.add_mul]
      cases value
      · simp
        exact (NNRat.add_assoc _ _ _).symm
      · simp
        exact NNRat.add_left_comm _ _ _

theorem checkCompilation_integral {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true)
    {weights : Weights NNRat} (normalized : Normalized weights) (payoff : Bool → NNRat) :
    compilation.diagram.countOmitting NNRat.semiring weights payoff
        (compilation.rootAt source.root) =
      (source.law weights).integral payoff := by
  have valid := checkCompilation_valid accepted
  have permutation := List.isPerm_iff.mp valid.2.1
  have nodup := permutation.nodup_iff.mpr List.nodup_range
  have bound := compilation.rootAt_bound valid source.root valid.1.1
  rw [countOmitting_eq _ NNRat.semiring compilation.order weights payoff _
      (fun key _ => normalized key),
    weighted_count_sound NNRat.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    orderedSum_perm NNRat.semiring weights permutation, Circuit.law, FiniteMeasure.integral_map,
    inputLaw_integral]
  apply orderedSum_congr
  intro assignment
  rw [checkCompilation_sound accepted]

theorem checkCompilation_law {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true)
    {weights : Weights NNRat} (normalized : Normalized weights) :
    compilation.diagram.law weights (compilation.rootAt source.root) ≈ₘ source.law weights := by
  intro payoff
  rw [Diagram.law, FiniteMeasure.integral_add, FiniteMeasure.integral_scale,
    FiniteMeasure.integral_scale, FiniteMeasure.integral_dirac, FiniteMeasure.integral_dirac,
    Diagram.weight, checkCompilation_integral accepted normalized,
    checkCompilation_integral accepted normalized]
  exact (integral_bool_decompose _ payoff).symm

theorem checkCompilation_weight {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true)
    {weights : Weights NNRat} (normalized : Normalized weights) :
    compilation.diagram.weight weights (compilation.rootAt source.root) =
      (source.law weights).mass true := by
  rw [Diagram.weight, checkCompilation_integral accepted normalized,
    FiniteMeasure.mass_eq_integral_indicator]

theorem checkCompilation_measure {source : Circuit} {compilation : Compilation}
    (accepted : checkCompilation source compilation = true)
    (inputs : FiniteMeasure (Nat → Bool)) :
    FiniteMeasure.map (compilation.diagram.eval · (compilation.rootAt source.root)) inputs ≈ₘ
      FiniteMeasure.map source.eval inputs := by
  intro payoff
  rw [FiniteMeasure.integral_map, FiniteMeasure.integral_map]
  apply FiniteMeasure.integral_congr
  intro assignment
  rw [checkCompilation_sound accepted]

end Probability.Inference.KnowledgeCompilation
