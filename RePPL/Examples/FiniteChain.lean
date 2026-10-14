import RePPL.Examples.Categorical
import RePPL.Ag.Elimination
import Trust.Claim

/-! A scored three-state chain with exact forward marginalization.

At each step a new category is drawn from the same base distribution, then
weighted using both the previous and new state. The retained state is the new
category; all earlier latent states can therefore be eliminated. Church uses
only Uniform draws. The representation proves the law of the original program
for every chain length, rather than reflecting one fixed unrolling.
-/

set_option autoImplicit false

namespace RePPL.Examples.FiniteChain

open Ch Ag Problib.Probability

ch def transition (previous : ℝ) ⊢ Measure ℝ := do
  let next ← Categorical.prior
  score (if previous < next then Categorical.two else Categorical.one)
  return next

/-- The three categories, the only states the chain reaches. -/
def states : List Finite.Term := [.rat 0, .rat 1, .rat 2]

def Reaches (value : Finite.Term) : Prop := value ∈ states

/-- The three outgoing rows of a category, as the term evaluator tables them.
They still depend on the previous category. -/
def transitionTable (previous : Finite.Term) : Finite.Table Finite.Term :=
  (Finite.table? transition (previous, ()) : Option _).getD 0

@[trust_claim] theorem transition_tabled :
    ∀ previous ∈ states, (Finite.table? transition (previous, ()) : Option _).isSome = true := by
  decide +kernel

@[trust_claim] theorem transition_out (previous : Finite.Term) (reached : Reaches previous) :
    Finite.Out transition (previous, ()) (transitionTable previous) := by
  obtain ⟨table, found⟩ := Option.isSome_iff_exists.mp (transition_tabled previous reached)
  show _ = some ((Finite.table? transition (previous, ()) : Option _).getD 0)
  rw [found]
  rfl

/-- Every row of a category's transition is a category with a rational weight. -/
@[trust_claim] theorem transition_rows :
    ∀ previous ∈ states, ∀ row ∈ (transitionTable previous).weights,
      row.1 ∈ states ∧ row.2.rational?.isSome = true := by
  decide +kernel

@[trust_claim] def kernel : FiniteKernel (ty% ℝ) Reaches where
  code := transition
  table := transitionTable
  correct := transition_out
  closed previous reached row member := (transition_rows previous reached row member).1

ch def initial : Measure ℝ := lift Categorical.prior
@[trust_claim] def initialTable : FiniteTable initial := ⟨Categorical.priorTable.val, Categorical.priorTable.property⟩

@[trust_claim] theorem initial_rows :
    ∀ row ∈ initialTable.val.weights, row.1 ∈ states ∧ row.2.rational?.isSome = true := by
  decide +kernel

def kernels (steps : Nat) : List (FiniteKernel (ty% ℝ) Reaches) := List.replicate steps kernel

def model (steps : Nat) : ⊢ Measure ℝ := Elimination.source initial (kernels steps)

def enumerated (steps : Nat) : Finite.Table Finite.Term :=
  Elimination.enumerate initialTable.val ((kernels steps).map FiniteKernel.table)

@[trust_claim] def compact (steps : Nat) : FiniteRepresentation (model steps) (enumerated steps) :=
  Elimination.representation initial initialTable (kernels steps)
    fun row member => (initial_rows row member).1

/-- At every length the compact table holds categories with rational weights. -/
@[trust_claim] theorem compact_holds (steps : Nat) :
    Elimination.Holds Reaches (compact steps).table.weights :=
  Elimination.holds_run true initialTable.val ((kernels steps).map FiniteKernel.table)
    initial_rows fun other member => by
    obtain ⟨chosen, chosenMember, rfl⟩ := List.mem_map.mp member
    rw [List.eq_of_mem_replicate chosenMember]
    exact transition_rows

/-- At every length the compact table delivers an integral whose weights are
rational at the three categories. -/
@[trust_claim] theorem compact_delivers (steps : Nat) (weight? : Finite.Term → Option Finite.NNTerm)
    (rational : ∀ category ∈ states,
      ∃ weight, weight? category = some weight ∧ Elimination.Literal weight) :
    (integralDelivery? (compact steps).table weight?).toOption.isSome = true :=
  Elimination.delivers _ weight? fun row member =>
    ⟨(compact_holds steps row member).2, rational row.1 (compact_holds steps row member).1⟩

/-- Both requests consume the same marginal and retain the original source. -/
@[trust_claim] def mass (steps : Nat) : MassAnswer (model steps) := by
  have := compact_delivers steps (ExactIntegrand.one .real).weight? fun _ _ =>
    ⟨_, rfl, Elimination.literal_ofNNRat 1⟩
  derive only using [compact steps]

def finalCategory (point : Rat) : NNRat :=
  if point = 0 then 0 else if point = 1 then 1 else Categorical.two

/-- This is an unnormalized expectation; division by mass gives the posterior mean. -/
@[trust_claim] def moment (steps : Nat) : IntegralAnswer (model steps) (.ofRational finalCategory) := by
  have := compact_delivers steps (ExactIntegrand.ofRational finalCategory).weight? fun _ member => by
    simp only [states, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact ⟨_, rfl, Elimination.literal_ofNNRat _⟩
  derive only using [compact steps]

/-- Clients compiling the scalar need not materialize the enumerated target. -/
def massCode (steps : Nat) : ⊢ ℝ≥0 := (mass steps).exhibit
def momentCode (steps : Nat) : ⊢ ℝ≥0 := (moment steps).exhibit

end RePPL.Examples.FiniteChain
