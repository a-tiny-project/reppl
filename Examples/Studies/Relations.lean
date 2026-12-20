module

public import Examples.Studies.World
meta import Trust.Claim
meta import RePPL.Inference.Memo.Deliver
meta import RePPL.Inference.Derive

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Relations

open RePPL
open Ch Ch.Syntax.Core Ch.Carrier.Base Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder
open Probability.Measure Probability.Measure.Real Probability.Real

/-- An ordered entity pair identifies a directed relationship. -/
def relationKey : Key (ty% ℕ × ℕ) := .product .nat .nat

/-- All edges share a captured propensity, with one Boolean fact per ordered pair. -/
ch def edges (propensity : 𝕀) ⊢ Prob (ℕ × ℕ → 𝔹) :=
  mem (pair : ℕ × ℕ) ↦ do
    let draw ← uniform
    return draw < propensity

ch def edgeBody (propensity : 𝕀) (pair : ℕ × ℕ) ⊢ Prob 𝔹 := do
  let draw ← uniform
  return draw < propensity

@[trust_claim] theorem edges_core : edges = Code.mem relationKey edgeBody := rfl

theorem bodyMeaning :
    FirstOrderInterpretation (FirstOrderContext.cons (.product .nat .nat) World.captured) .bool
      edgeBody := by
  derive

theorem edgesMeaning : FirstOrderInterpretation World.captured (.memo relationKey .bool) edges := by
  derive

/-- Reading a relation twice shares its fact; reversing its arguments selects another key. -/
ch def twoEntities (propensity : 𝕀) (target : ℕ) (source : ℕ) ⊢ Prob (𝔹 × 𝔹 × 𝔹) := do
  let follows ← mem (pair : ℕ × ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  return (follows (source, target), (follows (target, source), follows (source, target)))

example :
    FirstOrderInterpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) twoEntities := by
  derive

/-- `twoEntities`' three reads, one lane each. At `source = target` all three
keys are equal and every site reads the first lane. -/
def twoEntitiesSampler :
    Code [.nat, .nat, (.real .unitInterval)] .prob (.product .bool (.product .bool .bool)) :=
  (Inference.Memo.Plan.memReads? twoEntities).get rfl

@[trust_claim] theorem twoEntities_sites : Inference.Memo.Plan.memReadsSites? twoEntities = some 3 := rfl

/-- `derive` delivers `twoEntitiesSampler` with `twoEntities`' law, including at a
self-edge, where the reversed read shares the first read's draw. -/
@[trust_claim] noncomputable def twoEntitiesDelivery
    (source : FirstOrderInterpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) twoEntities) :
    Inference.Exact.Plan.Deliverable
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) .prob source.kernel := by
  derive

theorem twoEntitiesDelivery_program
    (source : FirstOrderInterpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) twoEntities) :
    (twoEntitiesDelivery source).program = twoEntitiesSampler :=
  rfl

/-- Positive first answers are repeated; negative answers query the reverse edge. -/
def adaptive (source target : Nat) : Memo.Query (Bool × Bool) (Nat × Nat) :=
  .ask (source, target) (.ask (target, source) (.ret (false, false)) (.ret (false, true)))
    (.ask (source, target) (.ret (true, false)) (.ret (true, true)))

@[trust_claim] theorem adaptive_law (source target : Nat) (propensity : UnitInterval)
    (event : Set (Bool × Bool)) :
    (edgesMeaning).kernel (propensity, ()) (Set.preimage (adaptive source target).eval event) =
      Memo.Sparse.run (Memo.bodyBias bodyMeaning.kernel (propensity, ())) []
        (adaptive source target) event :=
  FirstOrderInterpretation.kernel_mem_lazy relationKey edgesMeaning bodyMeaning (propensity, ())
    (adaptive source target) event

@[trust_claim] theorem coordinate_law (propensity : UnitInterval) (source target : Nat) :
    ((edgesMeaning).kernel (propensity, ())).map (fun world => world (source, target))
        (Space.coordinate_measurable (fun _ : Nat × Nat => Space.discrete Bool) (source, target)) =
      (bodyMeaning).kernel ((source, target), propensity, ()) :=
  FirstOrderInterpretation.kernel_mem_coordinate relationKey edgesMeaning bodyMeaning
    (propensity, ()) (source, target)

/-- Distinct directed edges are independent after fixing their shared propensity. -/
@[trust_claim] theorem reverse_independent (source target : Nat) (different : source ≠ target)
    (propensity : UnitInterval) :
    (edgesMeaning).kernel (propensity, ())
        (fun world => world (source, target) = true ∧ world (target, source) = true) =
      ENNReal.mul
        (ENNReal.ofReal (Memo.bodyBias bodyMeaning.kernel (propensity, ()) (source, target)).val)
        (ENNReal.ofReal
          (Memo.bodyBias bodyMeaning.kernel (propensity, ()) (target, source)).val) := by
  rw [show (edgesMeaning).kernel =
      Memo.Indexed.ofBody (relationKey.enumeration base).encode
        (relationKey.enumeration base).decode bodyMeaning.kernel
      from FirstOrderInterpretation.kernel_mem_bool relationKey edgesMeaning bodyMeaning]
  have law := Memo.Indexed.ofBody_apply (relationKey.enumeration base).encode
    (relationKey.enumeration base).decode bodyMeaning.kernel (propensity, ())
  exact (congrArg
      (fun measure =>
        measure (fun world => world (source, target) = true ∧ world (target, source) = true))
      law).trans
    (Memo.Indexed.pair_true _ _ (relationKey.enumeration base).decode_encode _ _ _
      (fun equal => different (congrArg Prod.snd equal)))

/-- The encoding preserves direction whenever the entity identifiers differ. -/
@[trust_claim] theorem directed_keys (source target : Nat) (different : source ≠ target) :
    (relationKey.enumeration base).encode (source, target) ≠
      (relationKey.enumeration base).encode (target, source) := by
  intro equal
  exact different (congrArg Prod.fst ((relationKey.enumeration base).encode_injective _ _ equal))

end Examples.Studies.Relations
