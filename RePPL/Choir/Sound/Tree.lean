import RePPL.Choir.Sound.Store
import Trust.Claim

/-! The draw fragment's bands and decision trees.

A uniform draw lowers to a tree of threshold comparisons over bands of the unit
interval. This module reads a tree at a real point, integrates it over a band
of the reals, relates that integral to the table `integrate` computes, and
grows a tree leaf by leaf.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability
open Problib.Real Problib.Measure.Real Problib.Real.Construction

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### The draw fragment: bands and decision trees

A `church.uniform` operation opens a live draw, and the block that closes it at
the next `church.ret` is run symbolically: every operation runs at every leaf of
a decision tree, and the one operation that can read the draw -- a comparison
against a stored threshold -- splits the leaf it runs at. `integrate` turns that
tree into the table of its leaves, weighted by the width of the band each leaf
covers.

The graph answers the same bind with `uniformValueTable?`, which refines
`[lower, upper]` by the same `min?` and `max?` and stops at the same empty-band
check. The two do not produce the same rows. A lowered `ite` evaluates both arms,
so an arm that compares the draw again splits a band the graph covers in one
piece. They produce the same mass at the same values. `mass` is that mass, read
over the reals the endpoints and thresholds denote: a tree's shape is invisible
to an integrand that does not vary across its leaves, and the width of a band is
the sum of the widths of the two a threshold cuts it into. -/

/-- The smaller of two reals, chosen as `Term.min?` chooses between the terms
that name them. -/
noncomputable def smaller (upper threshold : Carrier) : Carrier :=
  open Classical in if Dedekind.lt upper threshold then upper else threshold

/-- The larger of two reals, chosen as `Term.max?` chooses. -/
noncomputable def larger (lower threshold : Carrier) : Carrier :=
  open Classical in if Dedekind.lt lower threshold then threshold else lower

theorem smaller_left {first second : Carrier} (order : Dedekind.le first second) :
    smaller first second = first := by
  unfold smaller
  split
  · rfl
  · rename_i reverse
    exact Dedekind.le_antisymm (not_lt_iff_le.mp reverse) order

theorem smaller_right {first second : Carrier} (order : Dedekind.le second first) :
    smaller first second = second := by
  unfold smaller
  split
  · rename_i less
    exact absurd order (Dedekind.not_le_of_lt less)
  · rfl

theorem larger_left {first second : Carrier} (order : Dedekind.le second first) :
    larger first second = first := by
  unfold larger
  split
  · rename_i less
    exact absurd order (Dedekind.not_le_of_lt less)
  · rfl

theorem larger_right {first second : Carrier} (order : Dedekind.le first second) :
    larger first second = second := by
  unfold larger
  split
  · rfl
  · rename_i reverse
    exact Dedekind.le_antisymm order (not_lt_iff_le.mp reverse)

/-- Below the smaller of two reals is below both. -/
theorem le_smaller_iff {value first second : Carrier} :
    Dedekind.le value (smaller first second) ↔
      Dedekind.le value first ∧ Dedekind.le value second := by
  rcases Dedekind.le_total first second with order | order
  · rw [smaller_left order]
    exact ⟨fun below => ⟨below, Dedekind.le_trans below order⟩, fun both => both.1⟩
  · rw [smaller_right order]
    exact ⟨fun below => ⟨Dedekind.le_trans below order, below⟩, fun both => both.2⟩

theorem lt_smaller_iff {value first second : Carrier} :
    Dedekind.lt value (smaller first second) ↔
      Dedekind.lt value first ∧ Dedekind.lt value second := by
  rcases Dedekind.le_total first second with order | order
  · rw [smaller_left order]
    exact ⟨fun below => ⟨below, Dedekind.lt_of_lt_of_le below order⟩, fun both => both.1⟩
  · rw [smaller_right order]
    exact ⟨fun below => ⟨Dedekind.lt_of_lt_of_le below order, below⟩, fun both => both.2⟩

/-- Above the larger of two reals is above both. -/
theorem larger_le_iff {value first second : Carrier} :
    Dedekind.le (larger first second) value ↔
      Dedekind.le first value ∧ Dedekind.le second value := by
  rcases Dedekind.le_total first second with order | order
  · rw [larger_right order]
    exact ⟨fun above => ⟨Dedekind.le_trans order above, above⟩, fun both => both.2⟩
  · rw [larger_left order]
    exact ⟨fun above => ⟨above, Dedekind.le_trans order above⟩, fun both => both.1⟩

theorem smaller_le_left (first second : Carrier) : Dedekind.le (smaller first second) first :=
  (le_smaller_iff.mp (Dedekind.le_refl _)).1

theorem smaller_le_right (first second : Carrier) : Dedekind.le (smaller first second) second :=
  (le_smaller_iff.mp (Dedekind.le_refl _)).2

theorem left_le_larger (first second : Carrier) : Dedekind.le first (larger first second) :=
  (larger_le_iff.mp (Dedekind.le_refl _)).1

theorem right_le_larger (first second : Carrier) : Dedekind.le second (larger first second) :=
  (larger_le_iff.mp (Dedekind.le_refl _)).2

theorem smaller_smaller_swap (first second third : Carrier) :
    smaller (smaller first second) third = smaller (smaller first third) second := by
  have swap : ∀ first second third : Carrier,
      Dedekind.le (smaller (smaller first second) third)
        (smaller (smaller first third) second) := by
    intro first second third
    obtain ⟨inner, last⟩ := le_smaller_iff.mp (Dedekind.le_refl (smaller (smaller first second) third))
    obtain ⟨head, middle⟩ := le_smaller_iff.mp inner
    exact le_smaller_iff.mpr ⟨le_smaller_iff.mpr ⟨head, last⟩, middle⟩
  exact Dedekind.le_antisymm (swap first second third) (swap first third second)

theorem larger_larger_swap (first second third : Carrier) :
    larger (larger first second) third = larger (larger first third) second := by
  have swap : ∀ first second third : Carrier,
      Dedekind.le (larger (larger first third) second)
        (larger (larger first second) third) := by
    intro first second third
    obtain ⟨inner, last⟩ := larger_le_iff.mp (Dedekind.le_refl (larger (larger first second) third))
    obtain ⟨head, middle⟩ := larger_le_iff.mp inner
    exact larger_le_iff.mpr ⟨larger_le_iff.mpr ⟨head, last⟩, middle⟩
  exact Dedekind.le_antisymm (swap first third second) (swap first second third)

/-- The term `Term.min?` answers names the smaller real. -/
theorem smaller_denote {upper threshold cut : Finite.Term}
    (found : Finite.Term.min? upper threshold = some cut) :
    cut.denote = smaller upper.denote threshold.denote := by
  unfold Finite.Term.min? at found
  cases decided : Finite.Term.lt? upper threshold with
  | none => rw [decided] at found; cases found
  | some less =>
      rw [decided] at found
      cases found
      have sound := Finite.Term.lt?_sound _ _ less decided
      cases less
      · exact (smaller_right (not_lt_iff_le.mp fun strict =>
          Bool.false_ne_true (sound.mpr strict))).symm
      · exact (smaller_left (Dedekind.le_of_lt (sound.mp rfl))).symm

/-- The term `Term.max?` answers names the larger real. -/
theorem larger_denote {lower threshold rise : Finite.Term}
    (found : Finite.Term.max? lower threshold = some rise) :
    rise.denote = larger lower.denote threshold.denote := by
  unfold Finite.Term.max? at found
  cases decided : Finite.Term.lt? lower threshold with
  | none => rw [decided] at found; cases found
  | some less =>
      rw [decided] at found
      cases found
      have sound := Finite.Term.lt?_sound _ _ less decided
      cases less
      · exact (larger_left (not_lt_iff_le.mp fun strict =>
          Bool.false_ne_true (sound.mpr strict))).symm
      · exact (larger_right (Dedekind.le_of_lt (sound.mp rfl))).symm

/-- The mass a band carries. -/
noncomputable def width (lower upper : Carrier) : NNReal :=
  open Classical in
  if empty : Dedekind.le upper lower then NNReal.zero
  else ⟨Dedekind.sub upper lower, Dedekind.sub_nonnegative (Dedekind.le_of_not_le empty)⟩

theorem width_empty {lower upper : Carrier} (empty : Dedekind.le upper lower) :
    width lower upper = NNReal.zero := by
  unfold width
  rw [dite_eq_left empty]

theorem width_toReal {lower upper : Carrier} (wide : ¬Dedekind.le upper lower) :
    NNReal.toReal (width lower upper) = Dedekind.sub upper lower := by
  unfold width
  rw [dite_eq_right wide]
  rfl

/-- An ordered band's width is the distance between its ends, empty or not. -/
theorem width_of_le {lower upper : Carrier} (order : Dedekind.le lower upper) :
    NNReal.toReal (width lower upper) = Dedekind.sub upper lower := by
  by_cases empty : Dedekind.le upper lower
  · rw [width_empty empty, Dedekind.le_antisymm empty order, Dedekind.sub_self]
    rfl
  · exact width_toReal empty

theorem width_split (lower upper threshold : Carrier) :
    NNReal.add (width lower (smaller upper threshold)) (width (larger lower threshold) upper) =
      width lower upper := by
  by_cases high : Dedekind.le upper threshold
  · rw [smaller_left high]
    by_cases small : Dedekind.le threshold lower
    · rw [larger_left small, width_empty (Dedekind.le_trans high small), NNReal.add_zero]
    · rw [larger_right (Dedekind.le_of_not_le small), width_empty high, NNReal.add_zero]
  · have low : Dedekind.le threshold upper := Dedekind.le_of_not_le high
    rw [smaller_right low]
    by_cases small : Dedekind.le threshold lower
    · rw [larger_left small, width_empty small, NNReal.zero_add]
    · have wide : ¬Dedekind.le upper lower := fun bad => small (Dedekind.le_trans low bad)
      rw [larger_right (Dedekind.le_of_not_le small)]
      apply NNReal.ext
      rw [NNReal.toReal_add, width_toReal small, width_toReal high, width_toReal wide,
        Dedekind.add_comm (Dedekind.sub threshold lower), Dedekind.sub_add_sub]

theorem add_add_add_comm (first second third fourth : NNReal) :
    NNReal.add (NNReal.add first second) (NNReal.add third fourth) =
      NNReal.add (NNReal.add first third) (NNReal.add second fourth) := by
  rw [NNReal.add_assoc, ← NNReal.add_assoc second, NNReal.add_comm second third,
    NNReal.add_assoc third, ← NNReal.add_assoc first]

/-! ### Trees -/

/-- A tree's leaves, left to right. -/
def Step.leaves {α : Type} : Step α → List α
  | .leaf value => [value]
  | .branch _ below above => leaves below ++ leaves above

/-- The leaf a tree selects at one point of the draw's range. Below a threshold
it descends into the first subtree, and at or above it into the second: the
half-open split `integrate` refines a band by. -/
noncomputable def Step.at {α : Type} (point : Carrier) : Step α → α
  | .leaf value => value
  | .branch threshold below above =>
      open Classical in
      if Dedekind.lt point threshold.denote then Step.at point below else Step.at point above

theorem Step.at_mem_leaves {α : Type} (point : Carrier) :
    (tree : Step α) → tree.at point ∈ tree.leaves
  | .leaf value => by simp [Step.at, Step.leaves]
  | .branch threshold below above => by
      simp only [Step.at, Step.leaves, List.mem_append]
      split
      · exact Or.inl (Step.at_mem_leaves point below)
      · exact Or.inr (Step.at_mem_leaves point above)

/-- A tree's integral over a band of the reals: the width of each leaf's band
times the integrand there. It refines the band as `integrate` does, by the reals
its endpoints and thresholds denote, so it is defined at every band. -/
noncomputable def mass {α : Type} (integrand : α → NNReal) (lower upper : Carrier) :
    Step α → NNReal
  | .leaf value => NNReal.mul (width lower upper) (integrand value)
  | .branch threshold below above =>
      open Classical in
      if Dedekind.le upper lower then NNReal.zero
      else NNReal.add (mass integrand lower (smaller upper threshold.denote) below)
        (mass integrand (larger lower threshold.denote) upper above)

/-- An empty band carries no mass, whatever the tree. -/
theorem mass_empty {α : Type} (integrand : α → NNReal) {lower upper : Carrier}
    (empty : Dedekind.le upper lower) : (tree : Step α) → mass integrand lower upper tree = NNReal.zero
  | .leaf _ => by rw [mass, width_empty empty, NNReal.zero_mul]
  | .branch _ _ _ => by rw [mass, ite_eq_left empty]

/-- A branch integrates as its two subtrees over the two halves of the band its
threshold cuts, empty or not. -/
theorem mass_branch {α : Type} (integrand : α → NNReal) (threshold : Finite.Term)
    (below above : Step α) (lower upper : Carrier) :
    mass integrand lower upper (.branch threshold below above) =
      NNReal.add (mass integrand lower (smaller upper threshold.denote) below)
        (mass integrand (larger lower threshold.denote) upper above) := by
  by_cases empty : Dedekind.le upper lower
  · rw [mass_empty integrand empty,
      mass_empty integrand (Dedekind.le_trans (smaller_le_left _ _) empty),
      mass_empty integrand (Dedekind.le_trans empty (left_le_larger _ _)), NNReal.add_zero]
  · rw [mass, ite_eq_right empty]

/-- An integrand that is constant across a tree's leaves sees only the band the
tree covers, and never the tree's shape. -/
theorem mass_of_const {α : Type} (integrand : α → NNReal) (constant : NNReal) :
    (tree : Step α) → (∀ value ∈ Step.leaves tree, integrand value = constant) →
    ∀ lower upper : Carrier,
      mass integrand lower upper tree = NNReal.mul (width lower upper) constant
  | .leaf value, each, lower, upper => by
      rw [mass, each value (by simp [Step.leaves])]
  | .branch threshold below above, each, lower, upper => by
      rw [mass_branch,
        mass_of_const integrand constant below
          (fun value inside => each value (by
            simp only [Step.leaves, List.mem_append]; exact Or.inl inside)),
        mass_of_const integrand constant above
          (fun value inside => each value (by
            simp only [Step.leaves, List.mem_append]; exact Or.inr inside)),
        ← NNReal.add_mul, width_split]

/-- A tree's mass is additive across any cut: the mass over a band is the mass
below the threshold plus the mass above it. -/
theorem mass_split {α : Type} (integrand : α → NNReal) :
    (tree : Step α) → ∀ lower upper threshold : Carrier,
      mass integrand lower upper tree =
        NNReal.add (mass integrand lower (smaller upper threshold) tree)
          (mass integrand (larger lower threshold) upper tree)
  | .leaf value, lower, upper, threshold => by
      rw [mass, mass, mass, ← NNReal.add_mul, width_split]
  | .branch cut below above, lower, upper, threshold => by
      rw [mass_branch, mass_branch, mass_branch,
        mass_split integrand below lower (smaller upper cut.denote) threshold,
        mass_split integrand above (larger lower cut.denote) upper threshold,
        smaller_smaller_swap upper threshold cut.denote,
        larger_larger_swap lower threshold cut.denote, add_add_add_comm]

/-- A tree whose integrand is one constant at every point of a band integrates
to that constant times the band's width. -/
theorem mass_const_at {α : Type} (integrand : α → NNReal) (constant : NNReal) :
    (tree : Step α) → ∀ lower upper : Carrier,
      (∀ point, Dedekind.le lower point → Dedekind.lt point upper →
        integrand (tree.at point) = constant) →
      mass integrand lower upper tree = NNReal.mul (width lower upper) constant
  | .leaf value, lower, upper, each => by
      by_cases empty : Dedekind.le upper lower
      · rw [mass_empty integrand empty, width_empty empty, NNReal.zero_mul]
      · rw [mass, show integrand value = constant from
          each lower (Dedekind.le_refl _) (Dedekind.lt_of_not_le empty)]
  | .branch threshold below above, lower, upper, each => by
      rw [mass_branch,
        mass_const_at integrand constant below lower (smaller upper threshold.denote)
          (fun point low high => by
            have both := lt_smaller_iff.mp high
            have inside := each point low both.1
            rwa [Step.at, ite_eq_left both.2] at inside),
        mass_const_at integrand constant above (larger lower threshold.denote) upper
          (fun point low high => by
            have both := larger_le_iff.mp low
            have inside := each point both.1 high
            rwa [Step.at, ite_eq_right (not_lt_iff_le.mpr both.2)] at inside),
        ← NNReal.add_mul, width_split]

/-- Two trees that select related leaves at every point of a band integrate
alike over it, however differently they split it. -/
theorem mass_at {α β : Type} (left : α → NNReal) (right : β → NNReal)
    (graph : Step β) : (tree : Step α) → ∀ lower upper : Carrier,
      (∀ point, Dedekind.le lower point → Dedekind.lt point upper →
        left (tree.at point) = right (graph.at point)) →
      mass left lower upper tree = mass right lower upper graph
  | .leaf value, lower, upper, each => by
      rw [mass, mass_const_at right (left value) graph lower upper
        (fun point low high => (each point low high).symm)]
  | .branch threshold below above, lower, upper, each => by
      rw [mass_branch,
        mass_at left right graph below lower (smaller upper threshold.denote)
          (fun point low high => by
            have both := lt_smaller_iff.mp high
            have inside := each point low both.1
            rwa [Step.at, ite_eq_left both.2] at inside),
        mass_at left right graph above (larger lower threshold.denote) upper
          (fun point low high => by
            have both := larger_le_iff.mp low
            have inside := each point both.1 high
            rwa [Step.at, ite_eq_right (not_lt_iff_le.mpr both.2)] at inside),
        ← mass_split right graph lower upper threshold.denote]

/-! ### The table a tree integrates to

`integrate` decides each band's emptiness and each cut on the terms, and refuses
where a comparison is not decided. Where it answers, the inversions below name
what it decided, and its table's integral is the tree's `mass` over the reals
its endpoints denote. -/

/-- What `integrate` decided at a leaf. -/
theorem integrate_leaf {α : Type} {lower upper : Finite.Term} {value : α}
    {table : Finite.Table α} (found : integrate lower upper (.leaf value) = some table) :
    (Dedekind.le upper.denote lower.denote ∧ table = 0) ∨
      ∃ nonempty : Finite.Term.le? upper lower = some false,
        ¬Dedekind.le upper.denote lower.denote ∧
          table = ⟨[(value, Finite.bandWidth lower upper nonempty)]⟩ := by
  rw [integrate] at found
  split at found
  · rename_i empty
    cases found
    exact Or.inl ⟨(Finite.Term.le?_sound empty).mp rfl, rfl⟩
  · rename_i nonempty
    cases found
    exact Or.inr ⟨nonempty,
      fun ordered => Bool.false_ne_true ((Finite.Term.le?_sound nonempty).mpr ordered), rfl⟩
  · cases found

/-- What `integrate` decided at a branch. -/
theorem integrate_branch {α : Type} {lower upper threshold : Finite.Term}
    {below above : Step α} {table : Finite.Table α}
    (found : integrate lower upper (.branch threshold below above) = some table) :
    (Dedekind.le upper.denote lower.denote ∧ table = 0) ∨
      (¬Dedekind.le upper.denote lower.denote ∧
        ∃ cut rise first second,
          Finite.Term.min? upper threshold = some cut ∧
          Finite.Term.max? lower threshold = some rise ∧
          integrate lower cut below = some first ∧
          integrate rise upper above = some second ∧
          table = first + second) := by
  rw [integrate] at found
  obtain ⟨answer, empty, found⟩ := Option.bind_eq_some_iff.mp found
  have sound := Finite.Term.le?_sound empty
  cases answer with
  | true =>
      cases found
      exact Or.inl ⟨sound.mp rfl, rfl⟩
  | false =>
      obtain ⟨cut, cutFound, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨first, firstFound, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨rise, riseFound, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨second, secondFound, found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      exact Or.inr ⟨fun ordered => Bool.false_ne_true (sound.mpr ordered),
        cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩

/-- The table `integrate` answers integrates to the tree's mass. -/
@[trust_claim] theorem integral_integrate {α : Type} (integrand : α → Finite.NNTerm) :
    (tree : Step α) → ∀ (lower upper : Finite.Term) {table : Finite.Table α},
      integrate lower upper tree = some table →
      (table.integral integrand).denote =
        mass (fun value => (integrand value).denote) lower.denote upper.denote tree
  | .leaf value, lower, upper, table, found => by
      rcases integrate_leaf found with ⟨empty, rfl⟩ | ⟨nonempty, wide, rfl⟩
      · rw [Finite.Table.integral_zero, mass_empty _ empty]
      · rw [Finite.Table.integral_cons, Finite.Table.integral_nil, NNReal.add_zero, mass]
        congr 1
        apply NNReal.ext
        rw [width_toReal wide]
        exact Finite.Term.denote_difference upper lower
  | .branch threshold below above, lower, upper, table, found => by
      rcases integrate_branch found with ⟨empty, rfl⟩ |
          ⟨wide, cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩
      · rw [Finite.Table.integral_zero, mass_empty _ empty]
      · rw [Finite.Table.integral_add, integral_integrate integrand below lower cut firstFound,
          integral_integrate integrand above rise upper secondFound,
          smaller_denote cutFound, larger_denote riseFound, mass, ite_eq_right wide]

/-- Every row an integral produces stands at a leaf. -/
theorem mem_integrate {α : Type} :
    (tree : Step α) → ∀ (lower upper : Finite.Term) {table : Finite.Table α},
      integrate lower upper tree = some table →
      ∀ row ∈ table.weights, row.1 ∈ Step.leaves tree
  | .leaf value, lower, upper, table, found, row, member => by
      rcases integrate_leaf found with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · exact (List.not_mem_nil member).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        subst member
        simp [Step.leaves]
  | .branch threshold below above, lower, upper, table, found, row, member => by
      simp only [Step.leaves]
      rcases integrate_branch found with ⟨_, rfl⟩ |
          ⟨_, cut, rise, first, second, _, _, firstFound, secondFound, rfl⟩
      · exact (List.not_mem_nil member).elim
      · rcases List.mem_append.mp member with head | tail
        · exact List.mem_append_left _ (mem_integrate below lower cut firstFound row head)
        · exact List.mem_append_right _ (mem_integrate above rise upper secondFound row tail)

/-- Every row an integral produces is the leaf the tree selects at some point of
the band. -/
theorem mem_integrate_at {α : Type} :
    (tree : Step α) → ∀ (lower upper : Finite.Term) {table : Finite.Table α},
      integrate lower upper tree = some table →
      ∀ row ∈ table.weights, ∃ point, Dedekind.le lower.denote point ∧
        Dedekind.lt point upper.denote ∧ tree.at point = row.1
  | .leaf value, lower, upper, table, found, row, member => by
      rcases integrate_leaf found with ⟨_, rfl⟩ | ⟨_, wide, rfl⟩
      · exact (List.not_mem_nil member).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        subst member
        exact ⟨lower.denote, Dedekind.le_refl _, Dedekind.lt_of_not_le wide, rfl⟩
  | .branch threshold below above, lower, upper, table, found, row, member => by
      rcases integrate_branch found with ⟨_, rfl⟩ |
          ⟨_, cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩
      · exact (List.not_mem_nil member).elim
      · rcases List.mem_append.mp member with head | tail
        · obtain ⟨point, low, high, equal⟩ :=
            mem_integrate_at below lower cut firstFound row head
          rw [smaller_denote cutFound] at high
          have both := lt_smaller_iff.mp high
          refine ⟨point, low, both.1, ?_⟩
          rw [Step.at, ite_eq_left both.2]
          exact equal
        · obtain ⟨point, low, high, equal⟩ :=
            mem_integrate_at above rise upper secondFound row tail
          rw [larger_denote riseFound] at low
          have both := larger_le_iff.mp low
          refine ⟨point, both.1, high, ?_⟩
          rw [Step.at, ite_eq_right (not_lt_iff_le.mpr both.2)]
          exact equal

/-- The leaf a tree selects at a point of a band is one of the values its
integral over that band carries. -/
theorem supported_at {α : Type} :
    (tree : Step α) → ∀ (lower upper : Finite.Term) {table : Finite.Table α},
      integrate lower upper tree = some table →
      ∀ point, Dedekind.le lower.denote point → Dedekind.lt point upper.denote →
        Supported table (tree.at point)
  | .leaf value, lower, upper, table, found, point, low, high => by
      rcases integrate_leaf found with ⟨empty, _⟩ | ⟨_, _, rfl⟩
      · exact absurd (Dedekind.le_trans empty low) (Dedekind.not_le_of_lt high)
      · exact ⟨_, List.mem_cons_self .., rfl⟩
  | .branch threshold below above, lower, upper, table, found, point, low, high => by
      rcases integrate_branch found with ⟨empty, _⟩ |
          ⟨_, cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩
      · exact absurd (Dedekind.le_trans empty low) (Dedekind.not_le_of_lt high)
      · rw [Step.at]
        split
        · rename_i under
          obtain ⟨row, member, name⟩ := supported_at below lower cut firstFound point low
            (by rw [smaller_denote cutFound]; exact lt_smaller_iff.mpr ⟨high, under⟩)
          exact ⟨row, List.mem_append_left _ member, name⟩
        · rename_i over
          obtain ⟨row, member, name⟩ := supported_at above rise upper secondFound point
            (by rw [larger_denote riseFound]; exact larger_le_iff.mpr ⟨low, not_lt_iff_le.mp over⟩)
            high
          exact ⟨row, List.mem_append_right _ member, name⟩

/-! ### Trees at literal thresholds

A tree whose thresholds are all literals integrates over every band between
literals: every comparison `integrate` makes is between two rationals, and the
term order decides those. The draw fragment's trees are of this kind, because
the only comparison of the draw it lowers is against an `IntervalLiteral`. -/

/-- Every threshold of a tree is a literal. -/
def Step.Literal {α : Type} : Step α → Prop
  | .leaf _ => True
  | .branch threshold below above =>
      (∃ value : Rat, threshold = .rat value) ∧ Step.Literal below ∧ Step.Literal above

theorem min?_rat (first second : Rat) : ∃ value : Rat,
    Finite.Term.min? (.rat first) (.rat second) = some (.rat value) := by
  cases order : decide (first < second)
  · exact ⟨second, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩
  · exact ⟨first, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩

theorem max?_rat (first second : Rat) : ∃ value : Rat,
    Finite.Term.max? (.rat first) (.rat second) = some (.rat value) := by
  cases order : decide (first < second)
  · exact ⟨first, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩
  · exact ⟨second, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩

@[trust_claim] theorem integrate_literal {α : Type} :
    (tree : Step α) → tree.Literal → ∀ lower upper : Rat,
      ∃ table, integrate (.rat lower) (.rat upper) tree = some table
  | .leaf value, _, lower, upper => by
      have ordered : Finite.Term.le? (.rat upper) (.rat lower) =
          some (!decide (lower < upper)) := rfl
      rw [integrate]
      split
      · exact ⟨0, rfl⟩
      · exact ⟨_, rfl⟩
      · rename_i undecided
        rw [ordered] at undecided
        cases undecided
  | .branch threshold below above, ⟨⟨cut, isCut⟩, belowLiteral, aboveLiteral⟩, lower, upper => by
      subst isCut
      have ordered : Finite.Term.le? (.rat upper) (.rat lower) =
          some (!decide (lower < upper)) := rfl
      rw [integrate]
      cases order : decide (lower < upper)
      · rw [order] at ordered
        exact ⟨0, Option.bind_eq_some_iff.mpr ⟨true, ordered, rfl⟩⟩
      · rw [order] at ordered
        obtain ⟨smallest, cutFound⟩ := min?_rat upper cut
        obtain ⟨largest, riseFound⟩ := max?_rat lower cut
        obtain ⟨first, firstFound⟩ := integrate_literal below belowLiteral lower smallest
        obtain ⟨second, secondFound⟩ := integrate_literal above aboveLiteral largest upper
        refine ⟨first + second, ?_⟩
        rw [ordered]
        simp [cutFound, firstFound, riseFound, secondFound]

/-! ### Growing every leaf -/

theorem bindM_leaf {α β : Type} (value : α) (continuation : α → Option (Step β)) :
    Step.bindM (.leaf value) continuation = continuation value := by
  rw [Step.bindM, Step.mapM]
  cases continuation value with
  | none => rfl
  | some sub => rfl

theorem bindM_branch {α β : Type} (threshold : Finite.Term) (below above : Step α)
    (continuation : α → Option (Step β)) :
    Step.bindM (.branch threshold below above) continuation
      = (Step.bindM below continuation).bind fun first =>
          (Step.bindM above continuation).map fun second =>
            Step.branch threshold first second := by
  simp only [Step.bindM, Step.mapM]
  cases Step.mapM continuation below with
  | none => rfl
  | some first =>
      cases Step.mapM continuation above with
      | none => rfl
      | some second => rfl

/-! ### Running a block under a live draw -/

theorem symOps_nil (draw next : Nat) (tree : Step Store) :
    symOps draw next [] tree = some tree := rfl

theorem symOps_cons (draw next : Nat) (op : Op) (rest : List Op) (tree : Step Store) :
    symOps draw next (op :: rest) tree
      = (tree.bindM fun store => symOp draw store next op).bind fun grown =>
          symOps draw (next + op.levels) rest grown := rfl

theorem symOps_append (draw : Nat) :
    (left right : List Op) → (next : Nat) → (tree grown : Step Store) →
    symOps draw next left tree = some grown →
    symOps draw next (left ++ right) tree
      = symOps draw (next + Op.levelsOf left) right grown
  | [], right, next, tree, grown, ran => by
      obtain rfl := Option.some.inj ran
      rw [List.nil_append, Op.levelsOf, Nat.add_zero]
  | op :: rest, right, next, tree, grown, ran => by
      rw [symOps_cons] at ran
      cases step : Step.bindM tree (fun store => symOp draw store next op) with
      | none => rw [step] at ran; simp at ran
      | some middle =>
          rw [step, Option.bind_some] at ran
          rw [List.cons_append, symOps_cons, step, Option.bind_some,
            symOps_append draw rest right (next + op.levels) middle grown ran,
            Op.levelsOf, ← Nat.add_assoc]

/-- An operation that does not compare the draw against a stored threshold. -/
def Blind (draw : Nat) (op : Op) : Prop :=
  ∀ (left right : Nat) (attributes : List (String × Attr)),
    op = .mk .intervalLt [left, right] .bool attributes [] → left ≠ draw

theorem symOp_of_blind (draw : Nat) (op : Op) (store : Store) (next : Nat) :
    Blind draw op →
    symOp draw store next op
      = (evalOp store next op).map fun entry => Step.leaf (store.set next entry) := by
  unfold symOp
  split
  · rename_i left right attributes
    exact fun blind => by rw [ite_eq_right (blind left right attributes rfl)]
  · exact fun _ => rfl

/-- A block that never compares the draw runs deterministically: one leaf. -/
theorem symOps_of_blind (draw : Nat) :
    (ops : List Op) → (∀ op ∈ ops, Blind draw op) → (store : Store) → (next : Nat) →
    symOps draw next ops (.leaf store) = (evalOps store next ops).map Step.leaf
  | [], _, store, next => by rw [symOps_nil, evalOps, Option.map_some]
  | op :: rest, blind, store, next => by
      rw [symOps_cons, bindM_leaf,
        symOp_of_blind draw op store next (blind op (List.mem_cons_self ..)),
        evalOps]
      cases evalOp store next op with
      | none => rfl
      | some entry =>
          rw [Option.map_some, Option.bind_some, Option.bind_some,
            symOps_of_blind draw rest
              (fun other inside => blind other (List.mem_cons_of_mem _ inside))
              (store.set next entry) (next + op.levels)]

/-! ### Growing a tree leaf by leaf

A lowered `ite` under a live draw runs each arm at every leaf the draw's tree
has when the arm starts, so the tree an arm leaves behind is the old tree with a
subtree grafted at each leaf. `bindM_exists` is that graft with its bookkeeping:
it is defined when every graft is, each new leaf came out of one graft, and at
every point the grown tree reads what the graft at that point's old leaf reads.
`symOps_graft` says a run of operations over a tree is exactly such a graft. -/

theorem bindM_exists {α β : Type} (continuation : α → Option (Step β))
    (property : α → Step β → Prop) :
    (tree : Step α) →
    (∀ source ∈ tree.leaves, ∃ sub, continuation source = some sub ∧ property source sub) →
    ∃ grown, tree.bindM continuation = some grown ∧
      (∀ leaf ∈ grown.leaves, ∃ source ∈ tree.leaves, ∃ sub,
        continuation source = some sub ∧ property source sub ∧ leaf ∈ sub.leaves) ∧
      ∀ point, ∃ sub, continuation (tree.at point) = some sub ∧
        property (tree.at point) sub ∧ grown.at point = sub.at point
  | .leaf value, each => by
      obtain ⟨sub, found, holds⟩ := each value (by simp [Step.leaves])
      refine ⟨sub, by rw [bindM_leaf, found], ?_, ?_⟩
      · intro leaf member
        exact ⟨value, by simp [Step.leaves], sub, found, holds, member⟩
      · intro point
        exact ⟨sub, found, holds, rfl⟩
  | .branch threshold below above, each => by
      obtain ⟨belowGrown, belowRan, belowLeaves, belowAt⟩ :=
        bindM_exists continuation property below fun source member =>
          each source (by simp only [Step.leaves, List.mem_append]; exact Or.inl member)
      obtain ⟨aboveGrown, aboveRan, aboveLeaves, aboveAt⟩ :=
        bindM_exists continuation property above fun source member =>
          each source (by simp only [Step.leaves, List.mem_append]; exact Or.inr member)
      refine ⟨.branch threshold belowGrown aboveGrown, ?_, ?_, ?_⟩
      · rw [bindM_branch, belowRan, aboveRan]
        rfl
      · intro leaf member
        simp only [Step.leaves, List.mem_append] at member
        rcases member with head | tail
        · obtain ⟨source, inside, sub, found, holds, leafIn⟩ := belowLeaves leaf head
          exact ⟨source, by simp only [Step.leaves, List.mem_append]; exact Or.inl inside,
            sub, found, holds, leafIn⟩
        · obtain ⟨source, inside, sub, found, holds, leafIn⟩ := aboveLeaves leaf tail
          exact ⟨source, by simp only [Step.leaves, List.mem_append]; exact Or.inr inside,
            sub, found, holds, leafIn⟩
      · intro point
        by_cases under : Dedekind.lt point threshold.denote
        · obtain ⟨sub, found, holds, equal⟩ := belowAt point
          refine ⟨sub, ?_, ?_, ?_⟩ <;> simp only [Step.at, ite_eq_left under] <;> assumption
        · obtain ⟨sub, found, holds, equal⟩ := aboveAt point
          refine ⟨sub, ?_, ?_, ?_⟩ <;> simp only [Step.at, ite_eq_right under] <;> assumption

theorem bindM_pure {α : Type} : (tree : Step α) →
    tree.bindM (fun value => some (.leaf value)) = some tree
  | .leaf value => bindM_leaf value _
  | .branch threshold below above => by
      rw [bindM_branch, bindM_pure below, bindM_pure above]
      rfl

theorem bindM_assoc {α β γ : Type} (first : α → Option (Step β))
    (second : β → Option (Step γ)) : (tree : Step α) →
    (tree.bindM first).bind (fun grown => grown.bindM second) =
      tree.bindM fun value => (first value).bind fun sub => sub.bindM second
  | .leaf value => by rw [bindM_leaf, bindM_leaf]
  | .branch threshold below above => by
      rw [bindM_branch, bindM_branch, ← bindM_assoc first second below,
        ← bindM_assoc first second above]
      cases Step.bindM below first with
      | none => rfl
      | some belowGrown =>
          cases Step.bindM above first with
          | none =>
              simp only [Option.bind_some, Option.bind_none, Option.map_none]
              cases Step.bindM belowGrown second <;> rfl
          | some aboveGrown =>
              simp only [Option.bind_some, Option.map_some]
              rw [bindM_branch]

/-- A run of operations over a tree is that run grafted at every leaf. -/
theorem symOps_graft (draw : Nat) : (ops : List Op) → (next : Nat) → (tree : Step Store) →
    symOps draw next ops tree = tree.bindM fun store => symOps draw next ops (.leaf store)
  | [], next, tree => by
      rw [symOps_nil]
      exact (bindM_pure tree).symm
  | op :: rest, next, tree => by
      have inner : ∀ grown, symOps draw (next + op.levels) rest grown =
          grown.bindM fun store => symOps draw (next + op.levels) rest (.leaf store) :=
        fun grown => symOps_graft draw rest (next + op.levels) grown
      calc symOps draw next (op :: rest) tree
          = (tree.bindM fun store => symOp draw store next op).bind (fun grown =>
              grown.bindM fun store => symOps draw (next + op.levels) rest (.leaf store)) := by
            rw [symOps_cons]
            exact congrArg _ (funext inner)
        _ = tree.bindM fun value => (symOp draw value next op).bind fun sub =>
              sub.bindM fun store => symOps draw (next + op.levels) rest (.leaf store) :=
            bindM_assoc _ _ tree
        _ = tree.bindM fun store => symOps draw next (op :: rest) (.leaf store) := by
            congr 1
            funext store
            rw [symOps_cons, bindM_leaf]
            exact congrArg _ (funext fun grown => (inner grown).symm)

/-- One operation that does not compare the draw, defined at every leaf, writes
its answer at every leaf and splits nothing. -/
theorem symOps_blind_one (draw next : Nat) (op : Op) (blind : Blind draw op)
    (tree : Step Store)
    (defined : ∀ store ∈ tree.leaves, ∃ entry, evalOp store next op = some entry) :
    ∃ grown, symOps draw next [op] tree = some grown ∧
      (∀ leaf ∈ grown.leaves, ∃ store ∈ tree.leaves, ∃ entry,
        evalOp store next op = some entry ∧ leaf = store.set next entry) ∧
      ∀ point, ∃ entry, evalOp (tree.at point) next op = some entry ∧
        grown.at point = (tree.at point).set next entry := by
  obtain ⟨grown, ran, leaves, pointwise⟩ :=
    bindM_exists (fun store => symOp draw store next op)
      (fun store sub => ∃ entry, evalOp store next op = some entry ∧
        sub = .leaf (store.set next entry))
      tree fun store member => by
        obtain ⟨entry, found⟩ := defined store member
        exact ⟨_, by rw [symOp_of_blind draw op store next blind, found]; rfl, entry, found, rfl⟩
  refine ⟨grown, ?_, ?_, ?_⟩
  · rw [symOps_cons, ran, Option.bind_some, symOps_nil]
  · intro leaf member
    obtain ⟨store, inside, sub, _, ⟨entry, found, rfl⟩, leafIn⟩ := leaves leaf member
    simp only [Step.leaves, List.mem_cons, List.not_mem_nil, or_false] at leafIn
    exact ⟨store, inside, entry, found, leafIn⟩
  · intro point
    obtain ⟨sub, _, ⟨entry, found, rfl⟩, equal⟩ := pointwise point
    exact ⟨entry, found, equal⟩

/-- Growing every leaf by literal grafts keeps every threshold a literal. -/
theorem bindM_literal {α β : Type} (continuation : α → Option (Step β)) :
    (tree : Step α) → tree.Literal →
    (∀ source ∈ tree.leaves, ∀ sub, continuation source = some sub → sub.Literal) →
    ∀ grown, tree.bindM continuation = some grown → grown.Literal
  | .leaf value, _, each, grown, ran => by
      rw [bindM_leaf] at ran
      exact each value (by simp [Step.leaves]) grown ran
  | .branch threshold below above, ⟨literal, belowLiteral, aboveLiteral⟩, each, grown, ran => by
      rw [bindM_branch] at ran
      obtain ⟨first, firstRan, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨second, secondRan, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact ⟨literal,
        bindM_literal continuation below belowLiteral
          (fun source member => each source (by
            simp only [Step.leaves, List.mem_append]; exact Or.inl member)) first firstRan,
        bindM_literal continuation above aboveLiteral
          (fun source member => each source (by
            simp only [Step.leaves, List.mem_append]; exact Or.inr member)) second secondRan⟩

/-- An operation that does not compare the draw splits nothing, so it keeps
every threshold a literal. -/
theorem symOps_blind_literal (draw next : Nat) (op : Op) (blind : Blind draw op)
    {tree grown : Step Store} (literal : tree.Literal)
    (ran : symOps draw next [op] tree = some grown) : grown.Literal := by
  rw [symOps_cons] at ran
  obtain ⟨middle, middleRan, ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [symOps_nil] at ran
  cases ran
  exact bindM_literal (fun store => symOp draw store next op) tree literal
    (fun store _ sub found => by
      rw [symOp_of_blind draw op store next blind] at found
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
      trivial) grown middleRan

/-- Replacing every leaf by a value is growing every leaf into a one-leaf tree. -/
theorem mapM_eq_bindM {α β : Type} (transform : α → Option β) : (tree : Step α) →
    tree.mapM transform = tree.bindM fun value => (transform value).map Step.leaf
  | .leaf value => by rw [bindM_leaf, Step.mapM]
  | .branch threshold below above => by
      rw [bindM_branch, Step.mapM, mapM_eq_bindM transform below, mapM_eq_bindM transform above]

end RePPL.Choir
