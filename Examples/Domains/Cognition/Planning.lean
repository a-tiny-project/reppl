module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Categorical.Code
meta import RePPL.Ch.Surface.Notation

@[expose] public section

namespace Examples.Domains.Cognition.Planning

open scoped RePPL
open RePPL.Ch

ch def actionValues {s a : Nat}
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀) (value : ℝ^[s])
    ⊢ (ℝ^[a])^[s] :=
  ⟨state action ↦ reward[state, action] + toReal discount *
    ∑ next, toReal transition[state, action, next] * value[next]⟩

ch def bellman {s a : Nat}
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀) (value : ℝ^[s])
    ⊢ ℝ^[s] :=
  let q := actionValues transition reward discount value
  ⟨state ↦ maximum q[state]⟩

ch def iterate {s a : Nat}
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀)
    (initial : ℝ^[s]) (steps : Count) ⊢ ℝ^[s] :=
  steps.repeat (fun (value : ℝ^[s]) =>
    bellman transition reward discount value) initial

ch def sparseActionValues {s a k : Nat}
    (nextStates : (((Fin [s])^[k])^[a])^[s])
    (weights : ((ℝ≥0^[k])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀) (value : ℝ^[s])
    ⊢ (ℝ^[a])^[s] :=
  ⟨state action ↦ reward[state, action] + toReal discount *
    ∑ entry, toReal weights[state, action, entry] *
      value[nextStates[state, action, entry]]⟩

ch def sparseBellman {s a k : Nat}
    (nextStates : (((Fin [s])^[k])^[a])^[s])
    (weights : ((ℝ≥0^[k])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀) (value : ℝ^[s])
    ⊢ ℝ^[s] :=
  let q := sparseActionValues nextStates weights reward discount value
  ⟨state ↦ maximum q[state]⟩

ch def sparseIterate {s a k : Nat}
    (nextStates : (((Fin [s])^[k])^[a])^[s])
    (weights : ((ℝ≥0^[k])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀)
    (initial : ℝ^[s]) (steps : Count) ⊢ ℝ^[s] :=
  steps.repeat (fun (value : ℝ^[s]) =>
    sparseBellman nextStates weights reward discount value) initial

ch def softmaxWeights {a : Nat} (beta : ℝ≥0)
    (q : ℝ^[a]) (allowed : 𝔹^[a]) ⊢ ℝ≥0^[a] :=
  let lowest := minimum q
  let reference := ⨆ action, if allowed[action] then q[action] else lowest
  ⟨action ↦
    if allowed[action] then
      toNNReal (exp (toReal beta * (q[action] - reference)) : ℝ>0)
    else 0⟩

ch def policy {a : Nat} [NeZero a] (beta : ℝ≥0)
    (q : ℝ^[a]) (allowed : 𝔹^[a]) ⊢ Prob (Fin [a]) :=
  categorical (softmaxWeights beta q allowed)

ch def act {s a : Nat} [NeZero s] [NeZero a]
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (q : (ℝ^[a])^[s]) (allowed : (𝔹^[a])^[s])
    (beta : ℝ≥0) (state : Fin [s]) ⊢ Prob (Fin [s]) := do
  let action ← policy beta q[state] allowed[state]
  categorical (transition[state])[action]

ch def actionProbabilities {a : Nat} (beta : ℝ≥0)
    (q : ℝ^[a]) (allowed : 𝔹^[a]) ⊢ ℝ≥0^[a] :=
  let weights := softmaxWeights beta q allowed
  match toPositive? (toReal (sum weights)) with
  | inl empty => ⟨action ↦ 0⟩
  | inr total => ⟨action ↦ toNNReal (toReal weights[action] / total)⟩

ch def boltzmannBellman {s a : Nat}
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀) (beta : ℝ≥0)
    (allowed : (𝔹^[a])^[s]) (value : ℝ^[s]) ⊢ ℝ^[s] :=
  let q := actionValues transition reward discount value
  ⟨state ↦
    let probabilities := actionProbabilities beta q[state] allowed[state]
    ∑ action, toReal probabilities[action] * q[state, action]⟩

ch def boltzmannIterate {s a : Nat}
    (transition : ((ℝ≥0^[s])^[a])^[s])
    (reward : (ℝ^[a])^[s]) (discount : 𝕀) (beta : ℝ≥0)
    (allowed : (𝔹^[a])^[s]) (initial : ℝ^[s]) (steps : Count)
    ⊢ ℝ^[s] :=
  steps.repeat (fun (value : ℝ^[s]) =>
    boltzmannBellman transition reward discount beta allowed value) initial

ch def updateWeights {w : Nat} (prior : ℝ≥0^[w])
    (likelihood : ℝ≥0^[w]) ⊢ ℝ≥0^[w] :=
  prior * likelihood

ch def normalizeWeights {w : Nat} (weights : ℝ≥0^[w]) ⊢ ℝ≥0^[w] :=
  match toPositive? (toReal (sum weights)) with
  | inl empty => ⟨world ↦ 0⟩
  | inr total => ⟨world ↦ toNNReal (toReal weights[world] / total)⟩

ch def beliefUpdate {w : Nat} (prior : ℝ≥0^[w])
    (observation : ℝ≥0^[w]) ⊢ ℝ≥0^[w] :=
  normalizeWeights (updateWeights prior observation)

ch def posterior {h : Nat} [NeZero h]
    (prior : ℝ≥0^[h]) (likelihood : ℝ≥0^[h]) ⊢ Measure (Fin [h]) := do
  let hypothesis ← categorical prior
  score likelihood[hypothesis]
  return hypothesis

ch def reverseIndices {s : Nat} (values : List (Fin [s])) ⊢ List (Fin [s]) :=
  (foldr (fun (head : Fin [s]) =>
    fun (continuation : (List (Fin [s])) → (List (Fin [s]))) =>
    fun (rest : List (Fin [s])) => continuation (head :: rest))
    (fun (rest : List (Fin [s])) => rest) values) []

end Examples.Domains.Cognition.Planning
