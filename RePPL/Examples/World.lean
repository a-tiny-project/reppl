import RePPL.Ch.Surface.Notation
import RePPL.Ch.Semantics.CountableMemo
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ag.Memo.Reads
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Examples.World
open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real

/-- One Boolean fact per entity, with a shared captured propensity. -/
ch def facts (propensity : 𝕀) ⊢ Prob (ℕ → 𝔹) :=
  mem (entity : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity

ch def factBody (propensity : 𝕀) (entity : ℕ) ⊢ Prob 𝔹 := do
  let draw ← uniform
  return draw < propensity

@[trust_claim] theorem facts_core : facts = Code.mem .nat factBody := rfl

theorem captured : FirstOrderContext [.unitInterval] := ⟨.unitInterval, trivial⟩

noncomputable def bodyMeaning :
    Interpretation (FirstOrderContext.cons .nat captured) .bool factBody :=
  Interpretation.built _ _ factBody ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

noncomputable def factsMeaning : Interpretation captured (.memo .nat .bool) facts :=
  bodyMeaning.mem .nat (environment := captured)

/-- Reflection reaches the same table law without an extra semantic premise. -/
noncomputable def factsBuilt : Interpretation captured (.memo .nat .bool) facts :=
  Interpretation.built _ _ facts ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

@[trust_claim] theorem factsBuilt_law : ⟦factsBuilt⟧ = ⟦factsMeaning⟧ := Interpretation.unique _ _

/-- The facts table is the product of the body's laws at the entities. This is
the table law of every memoizer, here at a `Bool` result. -/
@[trust_claim] theorem facts_law (propensity : UnitInterval) :
    Pi.IsProduct (⟦factsMeaning⟧ (propensity, ()))
      fun entity => ⟦bodyMeaning⟧ (entity, propensity, ()) :=
  Interpretation.mem_isProduct .nat bodyMeaning (environment := captured) (propensity, ())

/-- Reading the same entity twice shares one fact. -/
ch def repeated (propensity : 𝕀) (entity : ℕ) ⊢ Prob (𝔹 × 𝔹) := do
  let world ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  return (world entity, world entity)

noncomputable example :
    Interpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool) repeated :=
  Interpretation.built _ _ repeated (by repeat constructor)

ch def repeatedRead (propensity : 𝕀) (entity : ℕ) (world : ℕ → 𝔹) ⊢ 𝔹 × 𝔹 :=
  (world entity, world entity)

@[trust_claim] theorem repeated_read (world : Nat → Bool) (entity : Nat) (propensity : UnitInterval) :
    (repeatedRead.eval base rfl (world, entity, propensity, ())).1 =
      (repeatedRead.eval base rfl (world, entity, propensity, ())).2 := rfl

/-- Two allocations create distinct tables; a key is local to its memoizer. -/
ch def twoWorlds (propensity : 𝕀) (entity : ℕ) ⊢ Prob (𝔹 × 𝔹) := do
  let first ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  let second ← mem (other : ℕ) ↦ do
    let draw ← uniform
    return draw < propensity
  return (first entity, second entity)

noncomputable example :
    Interpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool) twoWorlds :=
  Interpretation.built _ _ twoWorlds (by repeat constructor)

/-- Out-of-order queries can choose later keys using earlier answers. -/
def adaptive : Memo.Query (Bool × Bool) Nat :=
  .ask 17
    (.ask 3 (.ret (false, false)) (.ret (false, true)))
    (.ask 17 (.ret (true, false)) (.ret (true, true)))

@[trust_claim] theorem adaptive_law (propensity : UnitInterval) (event : Set (Bool × Bool)) :
    ⟦factsMeaning⟧ (propensity, ()) (Set.preimage adaptive.eval event) =
      Memo.Sparse.run (Memo.bodyBias bodyMeaning.meaning.kernel (propensity, ())) [] adaptive event :=
  Interpretation.mem_lazy .nat bodyMeaning (environment := captured) (propensity, ()) adaptive event

/-- Every coordinate is the body's law at the same captured propensity. -/
@[trust_claim] theorem coordinate_law (propensity : UnitInterval) (entity : Nat) :
    (⟦factsMeaning⟧ (propensity, ())).map (fun world => world entity)
      (Space.coordinate_measurable (fun _ : Nat => Space.discrete Bool) entity) =
        ⟦bodyMeaning⟧ (entity, propensity, ()) :=
  Interpretation.mem_coordinate .nat bodyMeaning (environment := captured) (propensity, ()) entity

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

noncomputable def heightsMeaning : Interpretation closed (.memo .nat .real) heights :=
  (Interpretation.uniformReal (FirstOrderContext.cons .nat closed)).mem .nat
    (environment := closed)

/-- Reflection reaches the same table law without an extra semantic premise. -/
noncomputable def heightsBuilt : Interpretation closed (.memo .nat .real) heights :=
  Interpretation.built _ _ heights (by repeat constructor)

@[trust_claim] theorem heightsBuilt_law : ⟦heightsBuilt⟧ = ⟦heightsMeaning⟧ := Interpretation.unique _ _

/-- The heights table's law: every entity's height has Lebesgue measure on the
unit interval as its law, and distinct entities' heights are independent. -/
@[trust_claim] theorem heights_law : Pi.IsProduct (⟦heightsMeaning⟧ ()) fun _ : Nat => restrictedUnit :=
  (Interpretation.mem_isProduct .nat (Interpretation.uniformReal _) (environment := closed)
    ()).congr_laws fun entity =>
      Interpretation.uniformReal_law (FirstOrderContext.cons .nat closed) (entity, ())

/-- Every entity's height is uniform on the unit interval. -/
@[trust_claim] theorem height_law (entity : Nat) :
    (⟦heightsMeaning⟧ ()).map (fun world => world entity)
      (Space.coordinate_measurable (fun _ : Nat => borel) entity) = restrictedUnit :=
  heights_law.coordinate entity

/-- Two distinct entities' heights have the product of two unit uniforms as
their joint law. -/
@[trust_claim] theorem heights_independent {first second : Nat} (different : first ≠ second) :
    (⟦heightsMeaning⟧ ()).map (fun world => (world first, world second))
        (Space.pair_measurable (Space.coordinate_measurable (fun _ : Nat => borel) first)
          (Space.coordinate_measurable (fun _ : Nat => borel) second)) =
      Measure.prod restrictedUnit restrictedUnit
        (Measure.SigmaFinite.ofFinite restrictedUnit_isProbability.to_finite).toSFinite :=
  heights_law.pair_prod different

/-! ### Samplers for reads at given keys

A program that reads its table only at keys it already holds has a sampler
without the table. `Ag.Memo.memReads?` draws the body once per read site, as a
`vmap` over the sites' keys, and each site reads the lane of the first site
with its key, so a repeated key reads one draw. `Ag.Memo.memReads_sound` gives
the sampler the program's law. Each site names its lane by an index literal,
which Choir lowers.
-/

/-- `repeated`'s two reads, one lane each. -/
def repeatedSampler : Code [.nat, .unitInterval] .prob (.product .bool .bool) :=
  (Ag.Memo.memReads? repeated).get rfl

@[trust_claim] theorem repeated_sites : Ag.Memo.memReadsSites? repeated = some 2 := rfl

/-- The sampler has `repeated`'s law: the second read takes the first read's
lane, so the two answers are one fact. -/
@[trust_claim] theorem repeatedSampler_law
    (source : Interpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeated)
    (target : Interpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeatedSampler) :
    ⟦target⟧ = ⟦source⟧ :=
  Ag.Memo.memReads_sound rfl (by decide +kernel) .bool source target

noncomputable example :
    Interpretation (FirstOrderContext.cons .nat captured) (.product .bool .bool)
      repeatedSampler :=
  Interpretation.ofBuildable _ _ repeatedSampler (by decide +kernel)

/-- Two entities' heights, read from one table. -/
ch def twoHeights (first : ℕ) (second : ℕ) ⊢ Prob (ℝ × ℝ) := do
  let height ← mem (entity : ℕ) ↦ do
    let draw ← uniform
    return toReal draw
  return (height first, height second)

@[trust_claim] theorem twoHeights_core :
    twoHeights = .bind (Code.mem .nat (Code.uniformReal.rename (Renaming.lift (Renaming.weaken _))))
      (.ret (.pair (.app (.var .head) (.var (.tail (.tail .head))))
        (.app (.var .head) (.var (.tail .head))))) := rfl

def twoHeightsSampler : Code [.nat, .nat] .prob (.product .real .real) :=
  (Ag.Memo.memReads? twoHeights).get rfl

@[trust_claim] theorem twoHeights_sites : Ag.Memo.memReadsSites? twoHeights = some 2 := rfl

/-- The sampler has `twoHeights`' law, at equal entities as at distinct ones. -/
@[trust_claim] theorem twoHeightsSampler_law
    (source : Interpretation (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat closed))
      (.product .real .real) twoHeights)
    (target : Interpretation (FirstOrderContext.cons .nat (FirstOrderContext.cons .nat closed))
      (.product .real .real) twoHeightsSampler) :
    ⟦target⟧ = ⟦source⟧ :=
  Ag.Memo.memReads_sound rfl (by decide +kernel) .real source target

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
    Code [.nat, .nat, .nnreal, .nnreal, .unitInterval] .sfin (.product .bool .bool) :=
  (Ag.Memo.memReads? observedFacts).get rfl

@[trust_claim] theorem observedFacts_sites : Ag.Memo.memReadsSites? observedFacts = some 4 := rfl

@[trust_claim] theorem observedFactsSampler_law
    {environment : FirstOrderContext [.nat, .nat, .nnreal, .nnreal, .unitInterval]}
    (source : Interpretation environment (.product .bool .bool) observedFacts)
    (target : Interpretation environment (.product .bool .bool) observedFactsSampler) :
    ⟦target⟧ = ⟦source⟧ :=
  Ag.Memo.memReads_sound rfl (by decide +kernel) .bool source target

end RePPL.Examples.World
