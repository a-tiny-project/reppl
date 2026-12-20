module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Categorical.Runtime.Call
meta import RePPL.Ch.Surface.Notation

/-! # Generative grammars

This file expands runtime weighted productions and returns terminal IDs and the production
trace. Nontermination can lose mass, so the source is a measure.
`Examples/Papers/ODonnellEtAl2009/Model.lean` instantiates the grammar and its shared Gamma
production weights. -/

@[expose] public section

set_option autoImplicit false

namespace Examples.Domains.Cognition.Grammar.PCFG

open scoped RePPL

open RePPL.Ch

ch data Symbol where
  | word : ℕ → Symbol
  | call : ℕ → Symbol

open Examples.Domains.Cognition.Grammar.PCFG.Symbol

ch data Production where
  | production : ℕ → List Symbol → ℝ≥0 → Production

open Examples.Domains.Cognition.Grammar.PCFG.Production

ch def append (front : List Symbol) (back : List Symbol) ⊢ List Symbol := front ++ back

ch def weights (head : ℕ) (grammar : List Production) ⊢ List ℝ≥0 :=
  grammar.map fun rule =>
    fold rule fun | production lhs rhs weight => if lhs == head then weight else 0

ch def total (values : List ℝ≥0) ⊢ ℝ≥0 := ∑ value ∈ values, value

ch def size (grammar : List Production) ⊢ ℕ := grammar.length

ch def body (position : ℕ) (grammar : List Production) ⊢ List Symbol :=
  let count := size grammar
  (foldr (fun (rule : Production) => fun (state : ℕ × List Symbol) =>
    (state.1 + 1, if state.1 + position + 1 == count then
      fold rule fun | production lhs rhs weight => rhs
    else state.2)) ((0 : ℕ), ([] : List Symbol)) grammar).2

ch def derivation (grammar : List Production) (start : ℕ) ⊢ Measure (List ℕ × List ℕ) :=
  fix (([call start] : List Symbol), (([] : List ℕ), ([] : List ℕ))) fun state again =>
    match state.1 with
    | [] => lift (pure state.2)
    | symbol :: rest =>
      force ((fold symbol fun
      | word token => thunk (force (again (rest, (token :: state.2.1, state.2.2))))
      | call head => thunk (do
        let choices := weights head grammar
        if 0 < total choices then
          let selected ← categorical choices
          force (again (append (body selected grammar) rest, (state.2.1, selected :: state.2.2)))
        else
          score 0
          return state.2) : Thunk (Measure (List ℕ × List ℕ))))

end Examples.Domains.Cognition.Grammar.PCFG
