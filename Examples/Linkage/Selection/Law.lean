module

public import Examples.Linkage.Selection
public import RePPL.Choir.Exact.Weights.Law
public import RePPL.Choir.Law.Fusion.Default
public import RePPL.Choir.Law.Plain
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage.Selection

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Inference.Weighted Ch.Exact Choir.Law.Loop
open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open Choir.Exact (chooseByMoments)
open Choir.Exact.Law (Describes chooseByMoments_spec)
open Plans

theorem linkageSafe : Safe linkage Set.univ :=
  ((Inference.Core.Law.sem_churchLaw_iff linkage _).mp sample.denotation).choose

theorem joint {answer : Estimate} {stats : Moments} (known : Describes answer stats) :
    lintegral (Law.law linkage linkageSafe ()).val
      (Inference.Exact.Encoded.Observable.lawIntegrand firstSmyth) = stats.mean.toENNReal :=
  (expectedScore answer linkageSafe (by rfl) ()).symm.trans known.2.1

theorem plain_alternatives (entry : String × Estimate) (member : entry ∈ alternatives) :
    Plain entry.2.exhibit = true := by
  have all : alternatives.all (fun pair => Plain pair.2.exhibit) = true := by decide +kernel
  exact List.all_eq_true.mp all entry member

@[trust_claim] theorem selectedLaw {β : Type} [LE β] [DecidableLE β] [Std.IsLinearPreorder β]
    {entries : List (String × Estimate)}
    {loss : String → Moments → β} {winner : String × Estimate}
    (eligible : entries ⊆ alternatives)
    (selected : chooseByMoments entries loss = .ok (some winner)) :
    winner ∈ entries ∧ ∃ stats, Describes winner.2 stats ∧
      ∀ entry ∈ entries, ∃ other, Describes entry.2 other ∧
        loss winner.1 stats ≤ loss entry.1 other :=
  chooseByMoments_spec rfl
    (fun entry h => (ExactLaw.plain (plain_alternatives entry (eligible h))).2) selected

@[trust_claim] theorem preferredLaw :
    preferred.exhibit = selected ∧ ∃ stats, Describes preferred stats ∧
      lintegral (Law.law linkage linkageSafe ()).val
        (Inference.Exact.Encoded.Observable.lawIntegrand firstSmyth) = stats.mean.toENNReal ∧
      ∀ entry ∈ reuseChoices, ∃ other, Describes entry.2 other ∧
        estimateCost 4 fourEstimates.1 stats ≤ estimateCost 4 entry.1 other := by
  have found : forEstimates 4 = .ok (some fourEstimates) := Choir.winner_spec
  rw [forEstimates, readings.choose_eq] at found
  have subset : reuseChoices ⊆ alternatives := List.filter_sublist.subset
  obtain ⟨_, stats, spec, bound⟩ := selectedLaw (loss := estimateCost 4) subset found
  exact ⟨rfl, stats, spec, joint spec, bound⟩

end Examples.Linkage.Selection
