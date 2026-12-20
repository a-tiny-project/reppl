module

public import RePPL.Choir.Lower
public import RePPL.Choir.Dialect.Inspect
public import RePPL.Choir.Dialect.Limits
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Lower.Selection

inductive Refusal where
  | lowering (reason : LowerRefusal)
  | admission (reason : Dialect.Limits.Admission)
  | policy (reason : String)
  deriving DecidableEq

structure Assessment (α : Type) where
  candidate : α
  result : Except Refusal (Dialect.Module × Nat)

structure Choice (α : Type) where
  candidate : α
  output : Dialect.Module
  cost : Nat

variable {α : Type}

def assess (lower : α → Except LowerRefusal Dialect.Module) (limits : Dialect.Limits)
    (score : α → Dialect.Module → Except String Nat) (candidate : α) : Assessment α where
  candidate := candidate
  result := do
    let m ← (lower candidate).mapError Refusal.lowering
    m.admit limits |>.mapError Refusal.admission
    let cost ← (score candidate m).mapError Refusal.policy
    return (m, cost)

def Assessment.describe (a : Assessment α) : String :=
  match a.result with
  | .ok (_, n) => s!"cost {n}"
  | .error (.lowering reason) => reason.label
  | .error (.admission (.bound reason)) => reason.describe
  | .error (.admission .tensorAttributes) => "noncanonical tensor literal attributes"
  | .error (.policy reason) => reason

def Assessment.rated? (a : Assessment α) : Option (Choice α) :=
  a.result.toOption.map fun (m, cost) => ⟨a.candidate, m, cost⟩

def best? (results : List (Assessment α)) : Option (Choice α) :=
  (results.filterMap Assessment.rated?).minOn? Choice.cost

variable {lower : α → Except LowerRefusal Dialect.Module} {limits : Dialect.Limits}
  {score : α → Dialect.Module → Except String Nat} {candidates : List α} {winner : Choice α}

theorem rated_iff :
    winner ∈ (candidates.map (assess lower limits score)).filterMap Assessment.rated? ↔
      winner.candidate ∈ candidates ∧
        (assess lower limits score winner.candidate).result = .ok (winner.output, winner.cost) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, member, rated⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    unfold Assessment.rated? at rated
    cases h : (assess lower limits score x).result with
    | error => rw [h] at rated; contradiction
    | ok pair =>
      obtain ⟨m, n⟩ := pair
      rw [h] at rated
      change some (Choice.mk x m n) = some winner at rated
      cases rated
      exact ⟨hx, h⟩
  · rintro ⟨member, paid⟩
    exact ⟨_, List.mem_map_of_mem member, by unfold Assessment.rated?; rw [paid]; rfl⟩

theorem assess_ok {x : α} {m : Dialect.Module} {cost : Nat}
    (ok : (assess lower limits score x).result = .ok (m, cost)) :
    lower x = .ok m ∧ m.admit limits = .ok () ∧ score x m = .ok cost := by
  unfold assess at ok
  cases lowered : lower x with
  | error => rw [lowered] at ok; contradiction
  | ok program =>
    rw [lowered] at ok
    change (do
      program.admit limits |>.mapError Refusal.admission
      let cost ← (score x program).mapError Refusal.policy
      return (program, cost)) = .ok (m, cost) at ok
    cases admitted : program.admit limits with
    | error => rw [admitted] at ok; contradiction
    | ok receipt =>
      cases receipt
      rw [admitted] at ok
      cases paid : score x program with
      | error => rw [paid] at ok; contradiction
      | ok n =>
        rw [paid] at ok
        change Except.ok (ε := Refusal) (program, n) = .ok (m, cost) at ok
        cases ok
        exact ⟨rfl, admitted, paid⟩

@[trust_claim] theorem best?_spec
    (chosen : best? (candidates.map (assess lower limits score)) = some winner) :
    winner.candidate ∈ candidates ∧ lower winner.candidate = .ok winner.output ∧
      winner.output.admit limits = .ok () ∧ score winner.candidate winner.output = .ok winner.cost ∧
      ∀ other ∈ candidates, ∀ m n,
        (assess lower limits score other).result = .ok (m, n) → winner.cost ≤ n := by
  unfold best? at chosen
  obtain ⟨member, ok⟩ := rated_iff.mp (List.minOn?_mem chosen)
  obtain ⟨lowered, admitted, scored⟩ := assess_ok ok
  refine ⟨member, lowered, admitted, scored, ?_⟩
  intro other present m n priced
  have bound := List.apply_get_minOn?_le_of_mem (f := Choice.cost)
    ((rated_iff (winner := ⟨other, m, n⟩)).mpr ⟨present, priced⟩)
  rw [Option.get_of_eq_some _ chosen] at bound
  exact bound

@[trust_claim] theorem best?_none
    (refused : best? (candidates.map (assess lower limits score)) = none)
    (x : α) (member : x ∈ candidates) (m : Dialect.Module) (n : Nat) :
    (assess lower limits score x).result ≠ .ok (m, n) := by
  intro priced
  have chosen : (best? (candidates.map (assess lower limits score))).isSome :=
    List.isSome_minOn?_of_mem (f := Choice.cost) ((rated_iff (winner := ⟨x, m, n⟩)).mpr ⟨member, priced⟩)
  rw [refused] at chosen
  contradiction

end RePPL.Choir.Lower.Selection
