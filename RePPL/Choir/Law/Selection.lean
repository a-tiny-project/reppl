module

public import RePPL.Choir.Law.Refinement
public import RePPL.Choir.Lower.Selection
public import RePPL.Choir.Law.Plain
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law

open Probability Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Monad Ch.Meaning.Space.Types Lower

variable {α : Type} {argument result : Ty} {candidates : List α}
  {limits : Dialect.Limits} {score : α → Dialect.Module → Except String Nat}

def plainScore {context : Ctx} (emit : α → Code context .prob result)
    (rank : α → Dialect.Module → Except String Nat) (a : α) (m : Dialect.Module) : Except String Nat :=
  if Loop.Plain (emit a) then rank a m else .error "outside the plain exact fragment"

theorem exact_of_plainScore {winner : α} {context : Ctx} {emit : α → Code context .prob result}
    {m : Dialect.Module} {n : Nat} (ok : plainScore emit score winner m = .ok n) :
    Loop.ExactLaw (emit winner) := by
  unfold plainScore at ok
  split at ok
  · exact (Loop.ExactLaw.plain (by assumption)).2
  · contradiction

variable {winner : Selection.Choice α} [Fusion.Fusions] [Fusion.Fusions.Lawful]

@[trust_claim] theorem Open.selected_refines {source : [argument] ⊢ Prob result}
    {emit : α → Code [argument] .prob result}
    (chosen : Selection.best? (candidates.map (Selection.assess
      (fun a => lowerWithinAtResult .exact (emit a)) limits score)) = some winner)
    (safe : Safe source Measure.Set.univ)
    (valid : ∀ a ∈ candidates, Rewrite.LawRefines source (emit a))
    (exact : score winner.candidate winner.output = .ok winner.cost → Loop.ExactLaw (emit winner.candidate)) :
    lowerWithinAtResult .exact (emit winner.candidate) = .ok winner.output ∧
      winner.output.admit limits = .ok () ∧
      Dialect.Module.lawAt argument result winner.output =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning source safe)) := by
  obtain ⟨member, lowered, admitted, scored, _⟩ := Selection.best?_spec chosen
  obtain ⟨isModule, law⟩ := lowerWithinAt_refines (valid winner.candidate member) safe (exact scored)
  refine ⟨lowered, admitted, ?_⟩
  unfold lowerWithinAt at isModule
  rw [lowered] at isModule
  exact (Option.some.inj isModule).symm ▸ law

@[trust_claim] theorem Loop.selected_refines {source : ⊢ Prob result} {emit : α → Code [] .prob result}
    (chosen : Selection.best? (candidates.map (Selection.assess
      (fun a => lowerWithinResult .exact (emit a)) limits score)) = some winner)
    (safe : Safe source Measure.Set.univ)
    (valid : ∀ a ∈ candidates, Rewrite.LawRefines source (emit a))
    (exact : score winner.candidate winner.output = .ok winner.cost → Loop.ExactLaw (emit winner.candidate)) :
    lowerWithinResult .exact (emit winner.candidate) = .ok winner.output ∧
      winner.output.admit limits = .ok () ∧
      Dialect.Module.law result winner.output =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning source safe)) := by
  obtain ⟨member, lowered, admitted, scored, _⟩ := Selection.best?_spec chosen
  obtain ⟨isModule, law⟩ := lowerWithin_refines (valid winner.candidate member) safe (exact scored)
  refine ⟨lowered, admitted, ?_⟩
  unfold lowerWithin at isModule
  rw [lowered] at isModule
  exact (Option.some.inj isModule).symm ▸ law

def assessPlainWith {context : Ctx} {source : Code context .prob result}
    (lower : Code context .prob result → Except LowerRefusal Dialect.Module)
    (candidates : List α)
    (implement : α → {code // Rewrite.LawRefines source code}) (limits : Dialect.Limits)
    (rank : α → Dialect.Module → Except String Nat) : List (Selection.Assessment α) :=
  let emit := fun a => (implement a).val
  candidates.map (Selection.assess (fun a => lower (emit a)) limits (plainScore emit rank))

namespace Loop

variable {source : ⊢ Prob result}

abbrev assessPlain (candidates : List α) :=
  assessPlainWith (source := source) (lowerWithinResult .exact) candidates

@[trust_claim] theorem selectedPlain_refines {implement : α → {code // Rewrite.LawRefines source code}}
    (chosen : Selection.best? (assessPlain candidates implement limits score) = some winner)
    (safe : Safe source Measure.Set.univ) :
    lowerWithinResult .exact (implement winner.candidate).val = .ok winner.output ∧
      winner.output.admit limits = .ok () ∧
      Dialect.Module.law result winner.output =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning source safe)) :=
  selected_refines (emit := fun a => (implement a).val) (candidates := candidates) (limits := limits)
    (score := plainScore (fun a => (implement a).val) score) chosen safe
    (fun a _ => (implement a).property) exact_of_plainScore

end Loop

namespace Open

variable {source : [argument] ⊢ Prob result}

abbrev assessPlain (candidates : List α) :=
  assessPlainWith (source := source) (lowerWithinAtResult .exact) candidates

@[trust_claim] theorem selectedPlain_refines {implement : α → {code // Rewrite.LawRefines source code}}
    (chosen : Selection.best? (assessPlain candidates implement limits score) = some winner)
    (safe : Safe source Measure.Set.univ) :
    lowerWithinAtResult .exact (implement winner.candidate).val = .ok winner.output ∧
      winner.output.admit limits = .ok () ∧
      Dialect.Module.lawAt argument result winner.output =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning source safe)) :=
  selected_refines (emit := fun a => (implement a).val) (candidates := candidates) (limits := limits)
    (score := plainScore (fun a => (implement a).val) score) chosen safe
    (fun a _ => (implement a).property) exact_of_plainScore

end Open

end RePPL.Choir.Law
