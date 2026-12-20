module

public import RePPL.Inference.Core.Identification
public import Probability.Measure.Kernel.Square
public import Probability.Measure.Exchangeable.Summary
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Transfers

open RePPL.Inference.Core Probability.Measure
open Probability.Measure.Exchangeable

noncomputable section

universe u

variable {ρ σ α β : Type u} {states : Space ρ} {results : Space σ} {space : Space α}
  {result : Space β}

@[implicit_reducible] def kernelDelivery (space : Space α) (result : Space β) :
    Request.Interface (Measure space → Measure result) :=
  ⟨Kernel space result, fun k f => (fun μ => μ.bind k) = f⟩

variable (entry : Kernel states space) (exit : Kernel results result) (step : Kernel states results)

abbrev stepped : Request (Measure states → Prop) :=
  ((Algebra.exactLawRequest (W := Measure result) Request.Interface.unread).pullback
    (fun μ : Measure states => (μ.bind step).bind exit)).identify
    (fun μ => μ.bind entry) (kernelDelivery space result)

@[trust_claim] theorem square_iff (move : Kernel space result) :
    Over entry exit step move ↔
      Request.Sat (stepped entry exit step) (fun _ => True) (fun μ => μ.bind move) := by
  constructor
  · exact fun h μ _ => (h.carries μ).symm
  · intro h
    unfold Over
    apply Kernel.ext
    intro x
    have eq : ((Measure.dirac states x).bind step).bind exit =
        ((Measure.dirac states x).bind entry).bind move := (h _ trivial).symm
    rw [Measure.dirac_bind, Measure.dirac_bind] at eq
    exact eq

@[trust_claim] theorem square_delivery_iff :
    Nonempty (Answer.CoreAnswer (stepped entry exit step) (fun _ => True)) ↔
      ∃ move, Over entry exit step move := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨_, ok, rfl⟩ := a.holds
    exact ⟨a.exhibit, (square_iff _ _ _ _).mpr ok⟩
  · rintro ⟨move, h⟩
    exact ⟨⟨move, fun μ : Measure space => μ.bind move, (square_iff _ _ _ move).mp h, rfl⟩⟩

variable {X : Type} {Y : Space X} {U : Urn.{0,0} Y}

abbrev sequenceDensity (U : Urn.{0,0} Y) : Request U.Stat :=
  (Algebra.exactLawRequest Request.Interface.unread).pullback U.chain

@[trust_claim] theorem summary_identifies (S : U.Summary) :
    (sequenceDensity U).Identifiable S.summary (fun _ => True) :=
  ⟨(Urn.ofSummary S).chain, fun q _ => funext (Urn.ofSummary_chain S q)⟩

@[trust_claim] theorem summary_transfer {D : Type} (S : U.Summary) (data : U.Stat → D)
    (decode : D → S.Value) (ok : ∀ q, decode (data q) = S.summary q) :
    (sequenceDensity U).Identifiable data (fun _ => True) :=
  (summary_identifies S).of_finer data decode fun q _ => ok q

end

end Examples.Observables.Transfers
