module

public import RePPL.Choir.Exact.Weights
public import RePPL.Ch.Meaning.FirstOrder.Weight
public import RePPL.Inference.Weighted.Observable
public import RePPL.Choir.Exact.Moments
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Exact.Law

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Ch.Exact (Moments)
open Inference.Core.Law Inference.Exact.Law Inference.Weighted Choir.Law.Loop
open Probability Probability.Measure Probability.Real Probability.QuasiBorel

variable [Lower.Fusion.Fusions] {A : Ty}
  {g : Grade} {model : Code [] g A} {X : QSpace} {encode : Hom X (environment [])}

def Describes (answer : LawAnswer (weightedSamplerAt encode A) model) (stats : Moments) : Prop :=
  let drawn := (samplingLaw answer ()).val
  (∀ x, SFinite.mass (space A) (answer.target (encode x)) = stats.mean.toENNReal) ∧
  lintegral drawn (fun draw => ENNReal.finite draw.2) = stats.mean.toENNReal ∧
  lintegral drawn (fun draw => ENNReal.mul (.finite draw.2) (.finite draw.2)) =
    stats.second.toENNReal

@[trust_claim] theorem weightMoments_spec [Lower.Fusion.Fusions.Lawful]
    {answer : LawAnswer (weightedSamplerAt encode A) model} {stats : Moments}
    (ground : Semantics.Ground (.product A (.real .nonneg)) = true)
    (exactLaw : ExactLaw answer.exhibit) (measured : weightMoments answer = .ok stats) :
    Describes answer stats := by
  have found : ((checkedClosed answer.exhibit).toOption.bind fun t =>
      t.moments? Prod.snd) = some stats := by
    unfold weightMoments at measured
    cases ht : checkedClosed answer.exhibit with
    | error e => rw [ht] at measured; cases measured
    | ok table =>
      rw [ht] at measured
      exact Ch.Exact.Table.readMoments_ok measured
  obtain ⟨safe, _⟩ := answer.realization
  have m := law_moments (.refl answer.exhibit) safe exactLaw ground found
    (Hom.comp finiteWeight (QuasiBorel.Space.second (space A) (space (.real .nonneg))))
    (fun _ => rfl)
  unfold Describes
  rw [samplingLaw_eq answer safe]
  refine ⟨fun x => ?_, m⟩
  have first := expectedWeight answer x
  rw [samplingLaw_eq answer safe] at first
  exact first.symm.trans m.1

variable {α β : Type} [LE β] [DecidableLE β] [Std.IsLinearPreorder β]
  {plans : List (α × LawAnswer (weightedSamplerAt encode A) model)} {loss : α → Moments → β}
  {winner : α × LawAnswer (weightedSamplerAt encode A) model}

theorem chooseByMoments_minimal
    (selected : chooseByMoments plans loss = .ok (some winner)) :
    winner ∈ plans ∧ ∃ stats, weightMoments winner.2 = .ok stats ∧
      ∀ entry ∈ plans, ∃ other, weightMoments entry.2 = .ok other ∧
        loss winner.1 stats ≤ loss entry.1 other := by
  unfold chooseByMoments labeledMoments at selected
  obtain ⟨member, cost, value, bound⟩ := Minimum.select_spec selected
  cases hw : weightMoments winner.2 <;> rw [hw] at value
  · cases value
  cases value
  refine ⟨member, _, rfl, ?_⟩
  intro entry h
  obtain ⟨other, eq, le⟩ := bound entry h
  cases ht : weightMoments entry.2 <;> rw [ht] at eq
  · cases eq
  cases eq
  exact ⟨_, rfl, le⟩

@[trust_claim] theorem chooseByMoments_spec [Lower.Fusion.Fusions.Lawful]
    (ground : Semantics.Ground (.product A (.real .nonneg)) = true)
    (lawful : ∀ entry ∈ plans, ExactLaw entry.2.exhibit)
    (selected : chooseByMoments plans loss = .ok (some winner)) :
    winner ∈ plans ∧ ∃ stats, Describes winner.2 stats ∧
      ∀ entry ∈ plans, ∃ other, Describes entry.2 other ∧
        loss winner.1 stats ≤ loss entry.1 other := by
  obtain ⟨member, stats, measured, best⟩ := chooseByMoments_minimal selected
  refine ⟨member, stats, weightMoments_spec ground (lawful _ member) measured, ?_⟩
  intro entry h
  obtain ⟨other, found, le⟩ := best entry h
  exact ⟨other, weightMoments_spec ground (lawful _ h) found, le⟩

end RePPL.Choir.Exact.Law
