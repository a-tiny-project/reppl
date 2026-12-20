module

public import RePPL.Inference.Core.Identification
public import RePPL.Inference.Exact.Requests
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Counterfactual

open RePPL.Inference.Core RePPL.Inference.Exact.Requests

structure Cells where
  p00 : Rat
  p01 : Rat
  p10 : Rat
  p11 : Rat

def marginals (t : Cells) : Rat × Rat := (t.p10 + t.p11, t.p01 + t.p11)
def conditional (t : Cells) : Rat := t.p11 / (t.p01 + t.p11)

def valid (t : Cells) : Prop :=
  0 ≤ t.p00 ∧ 0 ≤ t.p01 ∧ 0 ≤ t.p10 ∧ 0 ≤ t.p11 ∧
  t.p00 + t.p01 + t.p10 + t.p11 = 1 ∧ 0 < t.p01 + t.p11

def monotone (t : Cells) : Prop := valid t ∧ t.p10 = 0

abbrev exactConditional : Request (Cells → Prop) :=
  ((Algebra.exactLawRequest (semanticValue Rat)).pullback conditional).identify marginals
    (semanticValue (Rat × Rat → Rat))

def fromMarginals (d : Rat × Rat) : Rat := d.1 / d.2

@[trust_claim] def identified :
    Answer (Answer.identitySubject (Cells → Prop)) exactConditional monotone where
  exhibit := fromMarginals
  holds := by
    refine ⟨monotone, fromMarginals, rfl, ?_, rfl⟩
    intro t h
    change fromMarginals (marginals t) = conditional t
    unfold fromMarginals marginals conditional
    rw [h.2, Rat.zero_add]

def upper : Cells := ⟨1/4, 1/4, 0, 1/2⟩
def lower : Cells := ⟨0, 1/2, 1/4, 1/4⟩

@[trust_claim] theorem not_identified : ¬ ∃ f, Request.Sat exactConditional valid f := by
  rintro ⟨f, ok⟩
  have atData := (Request.identify_iff_identifiedSet
    (Algebra.exactLawRequest (semanticValue Rat)) marginals conditional
    (semanticValue (Rat × Rat → Rat)) valid f).mp ok (1/2, 3/4)
  have a : f (1/2, 3/4) = (2/3 : Rat) :=
    atData (2/3) ⟨upper, by unfold valid upper; decide +kernel, by decide +kernel, by decide +kernel⟩
  have b : f (1/2, 3/4) = (1/3 : Rat) :=
    atData (1/3) ⟨lower, by unfold valid lower; decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (by decide +kernel : (2/3 : Rat) ≠ 1/3) (a.symm.trans b)

abbrev interval : Request (Rat → Prop) :=
  Request.request (semanticValue (Rat × Rat)) fun possible bounds =>
    ∀ θ, possible θ ↔ bounds.1 ≤ θ ∧ θ ≤ bounds.2

abbrev sharpInterval : Request (Cells → Prop) :=
  Request.sections (fun (_ : Cells → Prop) (d : Rat × Rat) => 0 < d.2)
    (fun admissible d _ => identifiedSet marginals conditional admissible d)
    interval (semanticValue (Rat × Rat → Rat × Rat)) (fun f d => f d)

def endpoints (d : Rat × Rat) : Rat × Rat :=
  (max 0 (d.1 + d.2 - 1) / d.2, min d.1 d.2 / d.2)

private theorem feasible (p q j : Rat) :
    (∃ t : Cells, valid t ∧ marginals t = (p, q) ∧ t.p11 = j) ↔
    0 < q ∧ 0 ≤ j ∧ p + q - 1 ≤ j ∧ j ≤ p ∧ j ≤ q := by
  constructor
  · rintro ⟨t, hv, h, rfl⟩
    unfold marginals at h
    unfold valid at hv
    grind
  · intro h
    refine ⟨⟨1 - p - q + j, q - j, p - j, j⟩, ?_, ?_, rfl⟩
    · simp only [valid]
      grind
    · simp only [marginals, Prod.mk.injEq]
      grind

private theorem scaled (a b q : Rat) (hq : 0 < q) : a / q ≤ b / q ↔ a ≤ b := by
  have hi := Rat.inv_pos.mpr hq
  exact ⟨fun h => Rat.le_of_mul_le_mul_right h hi,
    fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hi)⟩

@[trust_claim] def bounded : Answer (Answer.identitySubject (Cells → Prop)) sharpInterval valid where
  exhibit := endpoints
  holds := by
    refine ⟨valid, endpoints, rfl, ?_, rfl⟩
    rintro ⟨p, q⟩ hq θ
    change 0 < q at hq
    change identifiedSet marginals conditional valid (p, q) θ ↔
      max 0 (p + q - 1) / q ≤ θ ∧ θ ≤ min p q / q
    constructor
    · rintro ⟨t, hv, hd, rfl⟩
      have hj := (feasible p q t.p11).mp ⟨t, hv, hd, rfl⟩
      have eq : t.p01 + t.p11 = q := congrArg Prod.snd hd
      rw [conditional, eq, scaled _ _ q hq, scaled _ _ q hq]
      grind
    · intro h
      have hn : q ≠ 0 := by grind
      have h' : max 0 (p + q - 1) / q ≤ θ * q / q ∧ θ * q / q ≤ min p q / q := by
        rw [Rat.mul_div_cancel hn]
        exact h
      rw [scaled _ _ q hq, scaled _ _ q hq] at h'
      obtain ⟨t, hv, hd, hj⟩ := (feasible p q (θ * q)).mpr (by grind)
      refine ⟨t, hv, hd, ?_⟩
      have eq : t.p01 + t.p11 = q := congrArg Prod.snd hd
      rw [conditional, eq, hj, Rat.mul_div_cancel hn]

end Examples.Counterfactual
