import RePPL.Examples.World
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Examples.Relations
open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real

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

noncomputable def bodyMeaning :
    Interpretation (FirstOrderContext.cons (.product .nat .nat) World.captured) .bool edgeBody :=
  Interpretation.built _ _ edgeBody (by repeat constructor)

noncomputable def edgesMeaning : Interpretation World.captured (.memo relationKey .bool) edges :=
  bodyMeaning.mem relationKey (environment := World.captured)

noncomputable def edgesBuilt : Interpretation World.captured (.memo relationKey .bool) edges :=
  Interpretation.built _ _ edges (by repeat constructor)

@[trust_claim] theorem edgesBuilt_law : ⟦edgesBuilt⟧ = ⟦edgesMeaning⟧ := Interpretation.unique _ _

/-- Reading a relation twice shares its fact; reversing its arguments selects another key. -/
ch def twoEntities (propensity : 𝕀) (target : ℕ) (source : ℕ) ⊢ Prob (𝔹 × 𝔹 × 𝔹) := do
  let follows ← mem (pair : ℕ × ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  return (follows (source, target), (follows (target, source), follows (source, target)))

noncomputable example :
    Interpretation (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) twoEntities :=
  Interpretation.built _ _ twoEntities (by repeat constructor)

/-- `twoEntities`' three reads, one lane each. At `source = target` all three
keys are equal and every site reads the first lane. -/
def twoEntitiesSampler :
    Code [.nat, .nat, .unitInterval] .prob (.product .bool (.product .bool .bool)) :=
  (Ag.Memo.memReads? twoEntities).get rfl

@[trust_claim] theorem twoEntities_sites : Ag.Memo.memReadsSites? twoEntities = some 3 := rfl

/-- The sampler has `twoEntities`' law, including at a self-edge, where the
reversed read shares the first read's draw. -/
@[trust_claim] theorem twoEntitiesSampler_law
    (source : Interpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) twoEntities)
    (target : Interpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat World.captured))
      (.product .bool (.product .bool .bool)) twoEntitiesSampler) :
    ⟦target⟧ = ⟦source⟧ :=
  Ag.Memo.memReads_sound rfl (by decide +kernel) .bool source target

/-- Positive first answers are repeated; negative answers query the reverse edge. -/
def adaptive (source target : Nat) : Memo.Query (Bool × Bool) (Nat × Nat) :=
  .ask (source, target)
    (.ask (target, source) (.ret (false, false)) (.ret (false, true)))
    (.ask (source, target) (.ret (true, false)) (.ret (true, true)))

@[trust_claim] theorem adaptive_law (source target : Nat) (propensity : UnitInterval) (event : Set (Bool × Bool)) :
    ⟦edgesMeaning⟧ (propensity, ()) (Set.preimage (adaptive source target).eval event) =
      Memo.Sparse.run (Memo.bodyBias bodyMeaning.meaning.kernel (propensity, ())) []
        (adaptive source target) event :=
  Interpretation.mem_lazy relationKey bodyMeaning (environment := World.captured)
    (propensity, ()) (adaptive source target) event

@[trust_claim] theorem coordinate_law (propensity : UnitInterval) (source target : Nat) :
    (⟦edgesMeaning⟧ (propensity, ())).map (fun world => world (source, target))
      (Space.coordinate_measurable (fun _ : Nat × Nat => Space.discrete Bool) (source, target)) =
        ⟦bodyMeaning⟧ ((source, target), propensity, ()) :=
  Interpretation.mem_coordinate relationKey bodyMeaning (environment := World.captured)
    (propensity, ()) (source, target)

/-- A repeat cannot contradict the first answer, including a self-edge. -/
@[trust_claim] theorem repeated_impossible (source target : Nat) (propensity : UnitInterval) :
    ⟦edgesMeaning⟧ (propensity, ())
      (Set.preimage (adaptive source target).eval (Set.singleton (true, false))) = ENNReal.zero := by
  have equal : Set.preimage (adaptive source target).eval (Set.singleton (true, false)) = Set.empty := by
    apply Set.ext
    intro world
    simp only [adaptive, Memo.Query.eval, Set.preimage, Set.singleton, Set.empty]
    cases world (source, target) <;> cases world (target, source) <;> simp
  exact (congrArg (fun event => ⟦edgesMeaning⟧ (propensity, ()) event) equal).trans
    (Measure.empty_apply _)

/-- Distinct directed edges are independent after fixing their shared propensity. -/
@[trust_claim] theorem reverse_independent (source target : Nat) (different : source ≠ target)
    (propensity : UnitInterval) :
    ⟦edgesMeaning⟧ (propensity, ())
      (fun world => world (source, target) = true ∧ world (target, source) = true) =
      ENNReal.mul
        (ENNReal.ofReal (Memo.bodyBias bodyMeaning.meaning.kernel (propensity, ()) (source, target)).val)
        (ENNReal.ofReal (Memo.bodyBias bodyMeaning.meaning.kernel (propensity, ()) (target, source)).val) := by
  rw [show ⟦edgesMeaning⟧ = Memo.Indexed.ofBody (relationKey.countable.enumeration base).encode
      (relationKey.countable.enumeration base).decode bodyMeaning.meaning.kernel from
    Interpretation.mem_bool relationKey bodyMeaning (environment := World.captured)]
  have law := Memo.Indexed.ofBody_apply (relationKey.countable.enumeration base).encode
    (relationKey.countable.enumeration base).decode bodyMeaning.meaning.kernel (propensity, ())
  exact (congrArg (fun measure => measure
    (fun world => world (source, target) = true ∧ world (target, source) = true)) law).trans
    (Memo.Indexed.pair_true _ _ (relationKey.countable.enumeration base).decode_encode _ _ _
      (fun equal => different (congrArg Prod.snd equal)))

/-- The encoding preserves direction whenever the entity identifiers differ. -/
@[trust_claim] theorem directed_keys (source target : Nat) (different : source ≠ target) :
    (relationKey.countable.enumeration base).encode (source, target) ≠
      (relationKey.countable.enumeration base).encode (target, source) := by
  intro equal
  exact different (congrArg Prod.fst ((relationKey.countable.enumeration base).encode_injective _ _ equal))

end RePPL.Examples.Relations
