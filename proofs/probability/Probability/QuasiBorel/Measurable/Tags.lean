module

public import Probability.QuasiBorel.Measurable.Countable
public import Probability.QuasiBorel.Sum
public import Probability.Countable.Coding

/-!
# QBS-discrete indices over measurable sources

Over a measurable source, every plot of the QBS-discrete index `Space.tags` is
a measurable map into the discrete measurable space, for any index type and
with no inhabitant. For an index with an injective natural code and a point,
these are all the plots, and over `Nat` they are the source's partitions. The
point is needed: over the empty source the empty map into the empty index is
measurable, but every `SigmaRandom` derivation starts from a generator at some
tag.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel

public section

universe u v w

namespace Space

open Probability.Measure (MeasurableMap)

variable {Ω : Type u}

/-- Every tag plot over a measurable source is measurable into the discrete
measurable space: a generator is constant, a reparameterization composes, and
gluing is `MeasurableMap.countable_piecewise`. -/
theorem tags_random_measurable (space : Probability.Measure.Space Ω) {ι : Type w} {index : Ω → ι}
    (accepted : (tags (Source.ofMeasurable space) ι).Random index) :
    MeasurableMap space (Probability.Measure.Space.discrete ι) index := by
  have general : ∀ {random : Ω → Σ _ : ι, (terminal (Source.ofMeasurable space)).Carrier},
      SigmaRandom (fun _ : ι => terminal (Source.ofMeasurable space)) random →
        MeasurableMap space (Probability.Measure.Space.discrete ι) (fun seed => (random seed).1) := by
    intro random generated
    induction generated with
    | mk tag _ => exact MeasurableMap.constant space _ tag
    | reparam measurable _ induction => exact MeasurableMap.comp induction measurable
    | piecewise partition _ induction => exact MeasurableMap.countable_piecewise partition induction
  intro _ measurable
  exact general accepted measurable

/-- For an index with an injective natural code and a point, the tag plots are
exactly the measurable maps into the discrete measurable space. Backward, a
measurable index selects among the constant tag plots. -/
theorem tags_random_iff (space : Probability.Measure.Space Ω) {ι : Type w} (code : ι → Nat)
    (injective : Function.Injective code) (inhabited : Nonempty ι) (index : Ω → ι) :
    (tags (Source.ofMeasurable space) ι).Random index ↔
      MeasurableMap space (Probability.Measure.Space.discrete ι) index :=
  ⟨tags_random_measurable space, fun measurable =>
    selects_of_point ⟨code, injective⟩ (fun _ => True.intro) (Classical.choice inhabited)
      (tags (Source.ofMeasurable space) ι) measurable (fun tag _ => tag)
      (fun tag => (tags (Source.ofMeasurable space) ι).constant tag)⟩

/-- Over natural tags the plots are the source's partitions. -/
theorem tags_nat_random_iff (space : Probability.Measure.Space Ω) (index : Ω → Nat) :
    (tags (Source.ofMeasurable space) Nat).Random index ↔
      (Source.ofMeasurable space).Partition index := by
  rw [tags_random_iff space id (fun _ _ same => same) ⟨0⟩ index]
  constructor
  · intro measurable coded
    exact measurable (set := fun tag => tag = coded) True.intro
  · intro partition
    exact MeasurableMap.countable_piecewise (branches := fun coded _ => coded) partition
      fun coded => MeasurableMap.constant space _ coded

/-- A tag plot's range has an injective natural code whose pieces are
measurable. A code picks an enumeration index of each tag
(`sigma_random_countable_range`), and a piece is the preimage of a set of tags
(`tags_random_measurable`). No inhabitant is needed. The code is inverted by
`decodeOf` where it is used (`random_of_tags_pieces`). -/
theorem tags_partition (space : Probability.Measure.Space Ω) {ι : Type w} {index : Ω → ι}
    (accepted : (tags (Source.ofMeasurable space) ι).Random index) :
    ∃ code : {tag : ι // ∃ seed, index seed = tag} → Nat, Function.Injective code ∧
      ∀ number, space.Measurable (fun seed => code ⟨index seed, seed, rfl⟩ = number) := by
  obtain ⟨enumerate, covered⟩ :=
    sigma_random_countable_range (fun _ : ι => terminal (Source.ofMeasurable space)) accepted
  have enumerated : ∀ tag : {tag : ι // ∃ seed, index seed = tag},
      ∃ number, tag.val = enumerate number := by
    rintro ⟨tag, seed, rfl⟩
    exact covered seed
  let code : {tag : ι // ∃ seed, index seed = tag} → Nat := fun tag =>
    Classical.choose (enumerated tag)
  have decoded : ∀ tag, enumerate (code tag) = tag.val := fun tag =>
    (Classical.choose_spec (enumerated tag)).symm
  refine ⟨code, fun first second same => Subtype.ext ?_, fun number => ?_⟩
  · rw [← decoded first, ← decoded second, same]
  · have piece := tags_random_measurable space accepted
      (set := fun tag => ∃ found : (∃ seed, index seed = tag), code ⟨tag, found⟩ = number)
      True.intro
    have equal : Probability.Measure.Set.preimage index
          (fun tag => ∃ found : (∃ seed, index seed = tag), code ⟨tag, found⟩ = number) =
        fun seed => code ⟨index seed, seed, rfl⟩ = number :=
      Probability.Measure.Set.ext fun seed => ⟨fun ⟨_, coded⟩ => coded, fun coded => ⟨⟨seed, rfl⟩, coded⟩⟩
    rw [equal] at piece
    exact piece

open Classical in
/-- Piece restriction by anchor and patch. Over an inhabited measurable source,
a family is random when, for every tag and every anchor in its piece, the family
patched to its anchor value outside that piece is random. Each code of the
partition is decoded by `decodeOf`; a decoded tag takes an anchor from its range
witness, and a code that names no tag takes the constant plot at a fixed seed,
which the inhabitant supplies. -/
theorem random_of_tags_pieces (space : Probability.Measure.Space Ω) (inhabited : Nonempty Ω)
    (target : Space.{u, v} (Source.ofMeasurable space)) {ι : Type w} {index : Ω → ι}
    (accepted : (tags (Source.ofMeasurable space) ι).Random index) {family : Ω → target.Carrier}
    (onPiece : ∀ (tag : ι) (anchor : Ω), index anchor = tag →
      target.Random (fun seed => if index seed = tag then family seed else family anchor)) :
    target.Random family := by
  obtain ⟨code, injective, pieces⟩ := tags_partition space accepted
  obtain ⟨fallback⟩ := inhabited
  let patched : {tag : ι // ∃ seed, index seed = tag} → Ω → target.Carrier := fun tag seed =>
    if index seed = tag.val then family seed else family (Classical.choose tag.property)
  let branch : Nat → Ω → target.Carrier := fun number =>
    Option.elim (Probability.Countable.decodeOf code number) (fun _ => family fallback) patched
  have branchRandom : ∀ number, target.Random (branch number) := by
    intro number
    show target.Random (Option.elim (Probability.Countable.decodeOf code number) (fun _ => family fallback)
      patched)
    cases Probability.Countable.decodeOf code number with
    | none => exact target.constant _
    | some tag => exact onPiece tag.val _ (Classical.choose_spec tag.property)
  have glued := target.piecewise (partition := fun seed => code ⟨index seed, seed, rfl⟩)
    pieces branchRandom
  have same : (fun seed => branch (code ⟨index seed, seed, rfl⟩) seed) = family := by
    funext seed
    show Option.elim (Probability.Countable.decodeOf code (code ⟨index seed, seed, rfl⟩))
      (fun _ => family fallback) patched seed = family seed
    rw [Probability.Countable.decodeOf_code injective]
    exact ite_eq_left rfl
  rw [← same]
  exact glued

/-- The point is needed: over the empty source the empty map into the empty
index is measurable but is not a tag plot, since every `SigmaRandom`
derivation reaches a generator at some tag. -/
theorem tags_random_needs_inhabitant :
    MeasurableMap (Probability.Measure.Space.discrete PEmpty.{u + 1})
        (Probability.Measure.Space.discrete PEmpty.{w + 1}) (fun seed => seed.elim) ∧
      ¬ (tags (Source.ofMeasurable (Probability.Measure.Space.discrete PEmpty.{u + 1}))
          PEmpty.{w + 1}).Random (fun seed => seed.elim) := by
  refine ⟨fun _ => True.intro, ?_⟩
  intro accepted
  have untagged : ∀ {random : PEmpty.{u + 1} → Σ _ : PEmpty.{w + 1},
      (terminal (Source.ofMeasurable (Probability.Measure.Space.discrete PEmpty.{u + 1}))).Carrier},
      SigmaRandom (fun _ : PEmpty.{w + 1} =>
        terminal (Source.ofMeasurable (Probability.Measure.Space.discrete PEmpty.{u + 1}))) random →
        False := by
    intro random generated
    induction generated with
    | mk tag _ => exact tag.elim
    | reparam _ _ induction => exact induction
    | piecewise _ _ induction => exact induction 0
  exact untagged accepted

end Space

end

end Probability.QuasiBorel
