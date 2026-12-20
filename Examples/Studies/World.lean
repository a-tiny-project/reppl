module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Meaning.Memo.Read
public import Probability.Measure.Uniform
public import RePPL.Inference.Memo.Reads
public import RePPL.Inference.Memo.Deliver
public import RePPL.Inference.Derive
meta import Trust.Claim
meta import RePPL.Inference.Memo.Deliver
meta import RePPL.Inference.Derive

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.World

open RePPL
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder
open Probability.Measure Probability.Measure.Real Probability.Real

/-- One Boolean fact per entity, with a shared captured propensity. -/
ch def facts (propensity : 𝕀) ⊢ Prob (ℕ → 𝔹) :=
  mem (entity : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity

ch def factBody (propensity : 𝕀) (entity : ℕ) ⊢ Prob 𝔹 := do
  let draw ← uniform
  return draw < propensity

@[trust_claim] theorem facts_core : facts = Code.mem .nat factBody := rfl

theorem captured : FirstOrderContext [.real .unitInterval] := ⟨.real .unitInterval, trivial⟩

theorem bodyMeaning :
    FirstOrderInterpretation (FirstOrderContext.cons .nat captured) .bool factBody := by
  derive

theorem factsMeaning : FirstOrderInterpretation captured (.memo .nat .bool) facts := by
  derive

/-- The facts table is the product of the body's laws at the entities. This is
the table law of every memoizer, here at a `Bool` result. -/
@[trust_claim] theorem facts_law (propensity : UnitInterval) :
    Pi.IsProduct ((factsMeaning).kernel (propensity, ())) fun entity =>
      (bodyMeaning).kernel (entity, propensity, ()) :=
  FirstOrderInterpretation.kernel_mem_isProduct .nat factsMeaning bodyMeaning (propensity, ())

/-- Reading the same entity twice shares one fact. -/
ch def repeated (propensity : 𝕀) (entity : ℕ) ⊢ Prob (𝔹 × 𝔹) := do
  let world ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  return (world entity, world entity)

example :
    FirstOrderInterpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeated := by
  derive

ch def repeatedRead (propensity : 𝕀) (entity : ℕ) (world : ℕ → 𝔹) ⊢ 𝔹 × 𝔹 :=
  (world entity, world entity)

@[trust_claim] theorem repeated_read (world : Nat → Bool) (entity : Nat)
    (propensity : UnitInterval) :
    (repeatedRead.eval base rfl (world, entity, propensity, ())).1 =
      (repeatedRead.eval base rfl (world, entity, propensity, ())).2 := by
  simp only [repeatedRead, phrase_eval, Var.get]

/-- Two allocations create distinct tables; a key is local to its memoizer. -/
ch def twoWorlds (propensity : 𝕀) (entity : ℕ) ⊢ Prob (𝔹 × 𝔹) := do
  let first ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  let second ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  return (first entity, second entity)

example :
    FirstOrderInterpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      twoWorlds := by
  derive

/-- Out-of-order queries can choose later keys using earlier answers. -/
def adaptive : Memo.Query (Bool × Bool) Nat :=
  .ask 17 (.ask 3 (.ret (false, false)) (.ret (false, true)))
    (.ask 17 (.ret (true, false)) (.ret (true, true)))

@[trust_claim] theorem adaptive_law (propensity : UnitInterval) (event : Set (Bool × Bool)) :
    (factsMeaning).kernel (propensity, ()) (Set.preimage adaptive.eval event) =
      Memo.Sparse.run (Memo.bodyBias bodyMeaning.kernel (propensity, ())) [] adaptive event :=
  FirstOrderInterpretation.kernel_mem_lazy .nat factsMeaning bodyMeaning (propensity, ()) adaptive
    event

/-- Every coordinate is the body's law at the same captured propensity. -/
@[trust_claim] theorem coordinate_law (propensity : UnitInterval) (entity : Nat) :
    ((factsMeaning).kernel (propensity, ())).map (fun world => world entity)
        (Space.coordinate_measurable (fun _ : Nat => Space.discrete Bool) entity) =
      (bodyMeaning).kernel (entity, propensity, ()) :=
  FirstOrderInterpretation.kernel_mem_coordinate .nat factsMeaning bodyMeaning (propensity, ())
    entity

/-! ### A real attribute

A table holds any first-order value, so an entity can carry a real attribute.
Each entity's height is drawn once, uniform on the unit interval and read as a
real, and distinct entities draw independently.
-/

/-- One real height per entity, uniform on the unit interval. -/
ch def heights ⊢ Prob (ℕ → ℝ) :=
  mem (entity : ℕ) ↦ do
    let draw ← uniform
    return toReal draw

/-- Each entity's height is the derived real Uniform. -/
@[trust_claim] theorem heights_core : heights = Code.mem .nat Code.uniformReal := rfl

/-- A closed program captures nothing. -/
theorem closed : FirstOrderContext [] := trivial

theorem heightsMeaning : FirstOrderInterpretation closed (.memo .nat (.real .all)) heights := by
  derive

/-- The heights table's law: every entity's height has Lebesgue measure on the
unit interval as its law, and distinct entities' heights are independent. -/
@[trust_claim] theorem heights_law :
    Pi.IsProduct ((heightsMeaning).kernel ()) fun _ : Nat =>
      restrictedUnit.comap (Carrier.Stock.Real.refinedInclusion .all) := by
  have height : FirstOrderInterpretation (FirstOrderContext.cons .nat closed) (.real .all)
      Code.uniformReal := by derive
  exact (FirstOrderInterpretation.kernel_mem_isProduct .nat heightsMeaning height ()).congr_laws
    fun entity => FirstOrderInterpretation.kernel_uniformReal_apply height (entity, ())

/-- Every entity's height is uniform on the unit interval. -/
@[trust_claim] theorem height_law (entity : Nat) :
    ((heightsMeaning).kernel ()).map (fun world => world entity)
        (Space.coordinate_measurable (fun _ : Nat => (FirstOrder.real .all).space) entity) =
      restrictedUnit.comap (Carrier.Stock.Real.refinedInclusion .all) :=
  heights_law.coordinate entity

/-- Two distinct entities' heights have the product of two unit uniforms as
their joint law. -/
@[trust_claim] theorem heights_independent {first second : Nat} (different : first ≠ second) :
    ((heightsMeaning).kernel ()).map (fun world => (world first, world second))
        (Space.pair_measurable
          (Space.coordinate_measurable (fun _ : Nat => (FirstOrder.real .all).space) first)
          (Space.coordinate_measurable (fun _ : Nat => (FirstOrder.real .all).space) second)) =
      Measure.prod (restrictedUnit.comap (Carrier.Stock.Real.refinedInclusion .all))
        (restrictedUnit.comap (Carrier.Stock.Real.refinedInclusion .all))
        (Measure.SigmaFinite.ofFinite (restrictedUnit_isProbability.comap
          Carrier.Stock.Real.realEquivalence).to_finite).toSFinite :=
  heights_law.pair_prod different

/-! ### Samplers for reads at given keys

A program that reads its table only at keys it already holds has a sampler
without the table, and `derive` delivers it. `Inference.Memo.memReads?` draws the body once per read site, as a
`vmap` over the sites' keys, and each site reads the lane of the first site
with its key, so a repeated key reads one draw. `Inference.Memo.memReads_sound` gives
the delivery the program's law. Each site names its lane by an index literal,
which Choir lowers.
-/

/-- `repeated`'s two reads, one lane each. -/
def repeatedSampler : Code [.nat, .real .unitInterval] .prob (.product .bool .bool) :=
  (Inference.Memo.Plan.memReads? repeated).get rfl

@[trust_claim] theorem repeated_sites : Inference.Memo.Plan.memReadsSites? repeated = some 2 := rfl

/-- `derive` delivers `repeatedSampler` with `repeated`'s law: the second read takes
the first read's lane, so the two answers are one fact. -/
@[trust_claim] noncomputable def repeatedDelivery
    (source : FirstOrderInterpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeated) :
    Inference.Exact.Plan.Deliverable (FirstOrderContext.cons .nat captured) (.product .bool .bool) .prob
      source.kernel := by
  derive

theorem repeatedDelivery_program
    (source : FirstOrderInterpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeated) : (repeatedDelivery source).program = repeatedSampler :=
  rfl

example :
    FirstOrderInterpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeatedSampler := by
  derive

/-- Two entities' heights, read from one table. -/
ch def twoHeights (first : ℕ) (second : ℕ) ⊢ Prob (ℝ × ℝ) := do
  let height ← mem (entity : ℕ) ↦ do
    let draw ← uniform
    return toReal draw
  return (height first, height second)

@[trust_claim] theorem twoHeights_core :
    twoHeights =
      .bind (Code.mem .nat (Code.uniformReal.rename (Renaming.lift (Renaming.weaken _))))
        (.ret (.pair (.app (.var .head) (.var (.tail (.tail .head))))
          (.app (.var .head) (.var (.tail .head))))) :=
  rfl

def twoHeightsSampler : Code [.nat, .nat] .prob (.product (.real .all) (.real .all)) :=
  (Inference.Memo.Plan.memReads? twoHeights).get rfl

@[trust_claim] theorem twoHeights_sites : Inference.Memo.Plan.memReadsSites? twoHeights = some 2 := rfl

/-- `derive` delivers `twoHeightsSampler` with `twoHeights`' law, at equal entities
as at distinct ones. -/
@[trust_claim] noncomputable def twoHeightsDelivery
    (source : FirstOrderInterpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat closed))
      (.product (.real .all) (.real .all)) twoHeights) :
    Inference.Exact.Plan.Deliverable (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat closed))
      (.product (.real .all) (.real .all)) .prob source.kernel := by
  derive

theorem twoHeightsDelivery_program
    (source : FirstOrderInterpretation
      (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat closed))
      (.product (.real .all) (.real .all)) twoHeights) :
    (twoHeightsDelivery source).program = twoHeightsSampler :=
  rfl

/-- Two facts, each observed through a score before it is returned. The
rewrite holds at any grade, so the scores stay where they are. -/
ch def observedFacts (propensity : 𝕀) (hit : ℝ≥0) (miss : ℝ≥0) (first : ℕ) (second : ℕ) ⊢
    Measure (𝔹 × 𝔹) := do
  let world ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  score (if world first then hit else miss)
  score (if world second then hit else miss)
  return (world first, world second)

def observedFactsSampler :
    Code [.nat, .nat, .real .nonneg, .real .nonneg, .real .unitInterval] .sfin
      (.product .bool .bool) :=
  (Inference.Memo.Plan.memReads? observedFacts).get rfl

@[trust_claim] theorem observedFacts_sites : Inference.Memo.Plan.memReadsSites? observedFacts = some 4 :=
  rfl

/-- `derive` delivers `observedFactsSampler` with `observedFacts`' law, at the source's
grade. -/
@[trust_claim] noncomputable def observedFactsDelivery
    {environment : FirstOrderContext
      [.nat, .nat, .real .nonneg, .real .nonneg, .real .unitInterval]}
    (source : FirstOrderInterpretation environment (.product .bool .bool) observedFacts) :
    Inference.Exact.Plan.Deliverable environment (.product .bool .bool) .sfin source.kernel := by
  derive

theorem observedFactsDelivery_program
    {environment : FirstOrderContext
      [.nat, .nat, .real .nonneg, .real .nonneg, .real .unitInterval]}
    (source : FirstOrderInterpretation environment (.product .bool .bool) observedFacts) :
    (observedFactsDelivery source).program = observedFactsSampler :=
  rfl

end Examples.Studies.World
