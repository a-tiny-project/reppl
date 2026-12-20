module

public import RePPL.Ch.Data.IndexedStore.Dense
public import RePPL.Ch.Data.IndexedStore.Radix
public import RePPL.Ch.Data.IndexedStore.Projection
public import RePPL.Choir.Law.Refinement
public import RePPL.Choir.Law.Fusion.Default
public import RePPL.Choir.Dialect.Inspect
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.ProjectedUpdates

open Probability RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Data Ch.Meaning
open Ch.Data.IndexedStore Ch.Data.IndexedStore.Projection
open Ch.Meaning.Space.Monad Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Choir Choir.Lower

abbrev Input (n : Nat) : Ty := ty% Fin [n] × List (Update [n] .nat)
abbrev Answer : Ty := ty% Option ℕ

variable {n : Nat}

def key (n : Nat) : [Input n] ⊢ Prob (Fin [n]) := ch% input ⊢ pure input.1

def changes (n : Nat) : [Input n, Fin [n]] ⊢ List (Update [n] .nat) :=
  ch% input, _ ⊢ input.2

theorem key_safe (n : Nat) : Safe (key n) Measure.Set.univ := Safe.ret (Safe.projectFirst (Safe.var _))
theorem changes_safe (n : Nat) : Safe (changes n) Measure.Set.univ := Safe.projectSecond (Safe.var _)

def materialize (store : IndexedStore [n] .nat) : [Input n] ⊢ Prob Answer :=
  ch% input ⊢ do
    let selected ← key n
    (full store).run (changes n input selected)

def projected (n : Nat) : [Input n] ⊢ Prob Answer :=
  ch% input ⊢ do
    let selected ← key n
    single.run (changes n input selected)

@[trust_claim] theorem project (store : IndexedStore [n] .nat) :
    Rewrite.LawRefines (materialize store) (projected n) :=
  Rewrite.bind_congr_lawRefines _ (Projection.refines store (changes_safe n))

theorem materialize_safe (store : IndexedStore [n] .nat) : Safe (materialize store) Measure.Set.univ :=
  Safe.bind (key_safe n) ((full store).run_safe (changes_safe n))

theorem projected_exact (n : Nat) : Choir.Law.Loop.ExactLaw (projected n) := by
  refine .bind (.lowered rfl) ?_ (key_safe n) (single.run_safe (changes_safe n))
  exact .program single ⟨rfl, rfl⟩ rfl (.lowered rfl) (.lowered rfl) (.lowered rfl)

@[trust_claim] theorem moduleLaw (store : IndexedStore [n] .nat) :
    lowerWithinAt .exact (projected n) = some (moduleAt .exact (projected n)) ∧
      Dialect.Module.lawAt (Input n) Answer (moduleAt .exact (projected n)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space Answer))
          (meaning (materialize store) (materialize_safe store))) :=
  Choir.Law.Open.lowerWithinAt_refines (project store) (materialize_safe store) (projected_exact n)

end Examples.ProjectedUpdates
