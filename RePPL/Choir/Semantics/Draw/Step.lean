module

public import RePPL.Choir.Semantics.Control
public import RePPL.Ch.Carrier.UniformPartition
meta import Trust.Claim

@[expose] public section

/-! The draw fragment's bands and decision trees.

A uniform draw lowers to a tree of threshold comparisons over bands of the unit
interval. This module reads a tree at a real point, integrates it over a band
of the reals, relates that integral to the table `integrate` computes, and
grows a tree leaf by leaf.
-/

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Draw.Step

open RePPL.Ch
open Probability.Discrete
open Probability.Real Probability.Measure.Real Probability.Real.Construction

variable {budget : Dialect.Loops}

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

export Carrier.UniformPartition (smaller larger smaller_left smaller_right larger_left larger_right
  le_smaller_iff lt_smaller_iff larger_le_iff smaller_le_left left_le_larger
  smaller_smaller_swap larger_larger_swap)

/-- The term `Term.min?` answers names the smaller real. -/
theorem smaller_denote {upper threshold cut : Exact.Term}
    (found : Exact.Term.min? upper threshold = some cut) :
    cut.denote = smaller upper.denote threshold.denote := by
  unfold Exact.Term.min? at found
  cases decided : Exact.Term.lt? upper threshold with
  | none => rw [decided] at found; cases found
  | some less =>
      rw [decided] at found
      cases found
      have sound := Exact.Term.lt?_sound _ _ less decided
      cases less
      · exact (smaller_right
          (not_lt_iff_le.mp fun strict => Bool.false_ne_true (sound.mpr strict))).symm
      · exact (smaller_left (Dedekind.le_of_lt (sound.mp rfl))).symm

/-- The term `Term.max?` answers names the larger real. -/
theorem larger_denote {lower threshold rise : Exact.Term}
    (found : Exact.Term.max? lower threshold = some rise) :
    rise.denote = larger lower.denote threshold.denote := by
  unfold Exact.Term.max? at found
  cases decided : Exact.Term.lt? lower threshold with
  | none => rw [decided] at found; cases found
  | some less =>
      rw [decided] at found
      cases found
      have sound := Exact.Term.lt?_sound _ _ less decided
      cases less
      · exact (larger_left
          (not_lt_iff_le.mp fun strict => Bool.false_ne_true (sound.mpr strict))).symm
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
def Core.Step.leaves {α : Type} : Step α → List α
  | .leaf value => [value]
  | .branch _ below above => leaves below ++ leaves above

/-- The leaf a tree selects at one point of the draw's range. Below a threshold
it descends into the first subtree, and at or above it into the second: the
half-open split `integrate` refines a band by. -/
noncomputable def Core.Step.at {α : Type} (point : Carrier) : Step α → α
  | .leaf value => value
  | .branch threshold below above =>
      open Classical in
      if Dedekind.lt point threshold.denote then Core.Step.at point below else Core.Step.at point above

/-- A tree's integral over a band of the reals: the width of each leaf's band
times the integrand there. It refines the band as `integrate` does, by the reals
its endpoints and thresholds denote, so it is defined at every band. -/
noncomputable def mass {α : Type} (integrand : α → NNReal) (lower upper : Carrier) :
    Core.Step α → NNReal
  | .leaf value => NNReal.mul (width lower upper) (integrand value)
  | .branch threshold below above =>
      open Classical in
      if Dedekind.le upper lower then NNReal.zero
      else NNReal.add (mass integrand lower (smaller upper threshold.denote) below)
        (mass integrand (larger lower threshold.denote) upper above)

/-- An empty band carries no mass, whatever the tree. -/
theorem mass_empty {α : Type} (integrand : α → NNReal) {lower upper : Carrier}
    (empty : Dedekind.le upper lower) :
    (tree : Core.Step α) → mass integrand lower upper tree = NNReal.zero
  | .leaf _ => by rw [mass, width_empty empty, NNReal.zero_mul]
  | .branch _ _ _ => by rw [mass, ite_eq_left empty]

/-- A branch integrates as its two subtrees over the two halves of the band its
threshold cuts, empty or not. -/
theorem mass_branch {α : Type} (integrand : α → NNReal) (threshold : Exact.Term)
    (below above : Core.Step α) (lower upper : Carrier) :
    mass integrand lower upper (.branch threshold below above) =
      NNReal.add (mass integrand lower (smaller upper threshold.denote) below)
        (mass integrand (larger lower threshold.denote) upper above) := by
  by_cases empty : Dedekind.le upper lower
  · rw [mass_empty integrand empty,
      mass_empty integrand (Dedekind.le_trans (smaller_le_left _ _) empty),
      mass_empty integrand (Dedekind.le_trans empty (left_le_larger _ _)), NNReal.add_zero]
  · rw [mass, ite_eq_right empty]

/-- A tree's mass is additive across any cut: the mass over a band is the mass
below the threshold plus the mass above it. -/
theorem mass_split {α : Type} (integrand : α → NNReal) :
    (tree : Core.Step α) →
      ∀ lower upper threshold : Carrier,
        mass integrand lower upper tree =
          NNReal.add (mass integrand lower (smaller upper threshold) tree)
            (mass integrand (larger lower threshold) upper tree)
  | .leaf value, lower, upper, threshold => by rw [mass, mass, mass, ← NNReal.add_mul, width_split]
  | .branch cut below above, lower, upper, threshold => by
      rw [mass_branch, mass_branch, mass_branch,
        mass_split integrand below lower (smaller upper cut.denote) threshold,
        mass_split integrand above (larger lower cut.denote) upper threshold,
        smaller_smaller_swap upper threshold cut.denote,
        larger_larger_swap lower threshold cut.denote, add_add_add_comm]

/-- A tree whose integrand is one constant at every point of a band integrates
to that constant times the band's width. -/
theorem mass_const_at {α : Type} (integrand : α → NNReal) (constant : NNReal) :
    (tree : Core.Step α) →
      ∀ lower upper : Carrier,
        (∀ point,
            Dedekind.le lower point →
              Dedekind.lt point upper →
              integrand (tree.at point) = constant) →
          mass integrand lower upper tree = NNReal.mul (width lower upper) constant
  | .leaf value, lower, upper, each => by
      by_cases empty : Dedekind.le upper lower
      · rw [mass_empty integrand empty, width_empty empty, NNReal.zero_mul]
      · rw [mass,
          show integrand value = constant
            from each lower (Dedekind.le_refl _) (Dedekind.lt_of_not_le empty)]
  | .branch threshold below above, lower, upper, each => by
      rw [mass_branch, mass_const_at integrand constant below lower (smaller upper threshold.denote)
          (fun point low high => by
            have both := lt_smaller_iff.mp high
            have inside := each point low both.1
            rwa [Core.Step.at, ite_eq_left both.2] at inside), mass_const_at integrand constant
          above (larger lower threshold.denote) upper (fun point low high => by
            have both := larger_le_iff.mp low
            have inside := each point both.1 high
            rwa [Core.Step.at, ite_eq_right (not_lt_iff_le.mpr both.2)] at inside),
        ← NNReal.add_mul, width_split]

/-! ### The table a tree integrates to

`integrate` decides each band's emptiness and each cut on the terms, and refuses
where a comparison is not decided. Where it answers, the inversions below name
what it decided, and its table's integral is the tree's `mass` over the reals
its endpoints denote. -/

/-- What `integrate` decided at a leaf. -/
theorem integrate_leaf {α : Type} {lower upper : Exact.Term} {value : α} {table : Exact.Table α}
    (found : Core.integrate lower upper (.leaf value) = some table) :
    (Dedekind.le upper.denote lower.denote ∧ table = 0) ∨
      ∃ nonempty : Exact.Term.le? upper lower = some false,
        ¬Dedekind.le upper.denote lower.denote ∧
          table = ⟨[(value, Exact.Term.Interval.bandWidth lower upper nonempty)]⟩ := by
  rw [Core.integrate] at found
  split at found
  · rename_i empty
    cases found
    exact Or.inl ⟨(Exact.Term.le?_sound empty).mp rfl, rfl⟩
  · rename_i nonempty
    cases found
    exact Or.inr ⟨nonempty,
      fun ordered => Bool.false_ne_true ((Exact.Term.le?_sound nonempty).mpr ordered), rfl⟩
  · cases found

/-- What `integrate` decided at a branch. -/
theorem integrate_branch {α : Type} {lower upper threshold : Exact.Term} {below above : Core.Step α}
    {table : Exact.Table α}
    (found : Core.integrate lower upper (.branch threshold below above) = some table) :
    (Dedekind.le upper.denote lower.denote ∧ table = 0) ∨
      (¬Dedekind.le upper.denote lower.denote ∧
        ∃ cut rise first second,
          Exact.Term.min? upper threshold = some cut ∧
            Exact.Term.max? lower threshold = some rise ∧
            Core.integrate lower cut below = some first ∧
            Core.integrate rise upper above = some second ∧
            table = first + second) := by
  rw [Core.integrate] at found
  obtain ⟨answer, empty, found⟩ := Option.bind_eq_some_iff.mp found
  have sound := Exact.Term.le?_sound empty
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
      exact Or.inr ⟨fun ordered => Bool.false_ne_true (sound.mpr ordered), cut, rise, first, second,
        cutFound, riseFound, firstFound, secondFound, rfl⟩

/-- The table `integrate` answers integrates to the tree's mass. -/
@[trust_claim] theorem integral_integrate {α : Type} (integrand : α → Exact.Term.NNTerm) :
    (tree : Core.Step α) →
      ∀ (lower upper : Exact.Term) {table : Exact.Table α},
        Core.integrate lower upper tree = some table →
          (table.integral integrand).denote =
            mass (fun value => (integrand value).denote) lower.denote upper.denote tree
  | .leaf value, lower, upper, table, found => by
      rcases integrate_leaf found with ⟨empty, rfl⟩ | ⟨nonempty, wide, rfl⟩
      · rw [Exact.Table.integral_zero, mass_empty _ empty]
      · rw [Exact.Table.integral_cons, Exact.Table.integral_nil, NNReal.add_zero, mass]
        congr 1
        apply NNReal.ext
        rw [width_toReal wide]
        exact Exact.Term.denote_difference upper lower
  | .branch threshold below above, lower, upper, table, found => by
      rcases integrate_branch found with ⟨empty, rfl⟩ |
          ⟨wide, cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩
      · rw [Exact.Table.integral_zero, mass_empty _ empty]
      · rw [Exact.Table.integral_add, integral_integrate integrand below lower cut firstFound,
          integral_integrate integrand above rise upper secondFound, smaller_denote cutFound,
          larger_denote riseFound, mass, ite_eq_right wide]

/-- A nonempty band's width is not the literal zero: its ends differ. -/
private theorem isNull_bandWidth (lower upper : Exact.Term)
    (nonempty : Exact.Term.le? upper lower = some false) :
    Exact.Table.isNull (Exact.Term.Interval.bandWidth lower upper nonempty) = false := by
  have distinct : upper.expression ≠ lower.expression := by
    intro same
    cases Exact.Term.ext same
    exact Bool.false_ne_true ((Exact.Term.le?_sound nonempty).mpr (Dedekind.le_refl _))
  show Exact.Table.nullTerm (Exact.Term.Expression.difference upper.expression lower.expression) =
    false
  generalize upper.expression = high at distinct ⊢
  generalize lower.expression = low at distinct ⊢
  cases high with
  | rat high =>
      cases low with
      | rat low =>
          have apart : high ≠ low := fun same => distinct (by rw [same])
          show (high - low == 0) = false
          rw [beq_eq_false_iff_ne]
          intro zero
          exact apart (by grind)
      | _ => rfl
  | _ =>
      cases low with
      | rat low =>
          unfold Exact.Term.Expression.difference
          dsimp only
          split <;> rfl
      | _ => rfl

/-- Every row of an integral over a band weighs a nonempty band's width, which is
not null. -/
theorem integrate_kept {α : Type} :
    (tree : Core.Step α) →
      ∀ (lower upper : Exact.Term) {table : Exact.Table α},
        Core.integrate lower upper tree = some table →
          ∀ row ∈ table.weights, Exact.Table.isNull row.2 = false
  | .leaf value, lower, upper, table, found, row, member => by
      rcases integrate_leaf found with ⟨_, rfl⟩ | ⟨nonempty, _, rfl⟩
      · exact (List.not_mem_nil member).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        subst member
        exact isNull_bandWidth lower upper nonempty
  | .branch threshold below above, lower, upper, table, found, row, member => by
      rcases integrate_branch found with ⟨_, rfl⟩ |
          ⟨_, cut, rise, first, second, _, _, firstFound, secondFound, rfl⟩
      · exact (List.not_mem_nil member).elim
      · rcases List.mem_append.mp member with head | tail
        · exact integrate_kept below lower cut firstFound row head
        · exact integrate_kept above rise upper secondFound row tail

/-- So an integral keeps all its rows. -/
theorem integrate_prune {α : Type} (tree : Core.Step α) (lower upper : Exact.Term)
    {table : Exact.Table α} (found : Core.integrate lower upper tree = some table) :
    table.prune = table := by
  obtain ⟨rows⟩ := table
  show Exact.Table.mk (rows.filter fun row => !Exact.Table.isNull row.2) = ⟨rows⟩
  rw [List.filter_eq_self.mpr
      fun row member => by rw [integrate_kept tree lower upper found row member]; rfl]

/-! ### Trees at literal thresholds

A tree whose thresholds are all literals integrates over every band between
literals: every comparison `integrate` makes is between two rationals, and the
term order decides those. The draw fragment's trees are of this kind, because
the only comparison of the draw it lowers is against an `IntervalLiteral`. -/

/-- Every threshold of a tree is a literal. -/
def Core.Step.Literal {α : Type} : Step α → Prop
  | .leaf _ => True
  | .branch threshold below above =>
      (∃ value : Rat, threshold = .rat value) ∧ Core.Step.Literal below ∧ Core.Step.Literal above

theorem min?_rat (first second : Rat) :
    ∃ value : Rat, Exact.Term.min? (.rat first) (.rat second) = some (.rat value) := by
  cases order : decide (first < second)
  · exact ⟨second, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩
  · exact ⟨first, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩

theorem max?_rat (first second : Rat) :
    ∃ value : Rat, Exact.Term.max? (.rat first) (.rat second) = some (.rat value) := by
  cases order : decide (first < second)
  · exact ⟨first, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩
  · exact ⟨second, by show (some (decide (first < second))).map _ = _; rw [order]; rfl⟩

@[trust_claim] theorem integrate_literal {α : Type} :
    (tree : Core.Step α) →
      tree.Literal →
      ∀ lower upper : Rat, ∃ table, Core.integrate (.rat lower) (.rat upper) tree = some table
  | .leaf value, _, lower, upper => by
      have ordered : Exact.Term.le? (.rat upper) (.rat lower) = some (!decide (lower < upper)) :=
        rfl
      rw [Core.integrate]
      split
      · exact ⟨0, rfl⟩
      · exact ⟨_, rfl⟩
      · rename_i undecided
        rw [ordered] at undecided
        cases undecided
  | .branch threshold below above, ⟨⟨cut, isCut⟩, belowLiteral, aboveLiteral⟩, lower, upper => by
      subst isCut
      have ordered : Exact.Term.le? (.rat upper) (.rat lower) = some (!decide (lower < upper)) :=
        rfl
      rw [Core.integrate]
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

theorem bindM_leaf {α β : Type} (value : α) (continuation : α → Option (Core.Step β)) :
    Core.Step.bindM (.leaf value) continuation = continuation value := by
  rw [Core.Step.bindM, Core.Step.mapM]
  cases continuation value with
  | none => rfl
  | some sub => rfl

theorem bindM_branch {α β : Type} (threshold : Exact.Term) (below above : Core.Step α)
    (continuation : α → Option (Core.Step β)) :
    Core.Step.bindM (.branch threshold below above) continuation =
      (Core.Step.bindM below continuation).bind fun first =>
        (Core.Step.bindM above continuation).map fun second =>
          Core.Step.branch threshold first second := by
  simp only [Core.Step.bindM, Core.Step.mapM]
  cases Core.Step.mapM continuation below with
  | none => rfl
  | some first =>
      cases Core.Step.mapM continuation above with
      | none => rfl
      | some second => rfl

theorem bindM_pure {α : Type} :
    (tree : Core.Step α) → tree.bindM (fun value => some (.leaf value)) = some tree
  | .leaf value => bindM_leaf value _
  | .branch threshold below above => by
      rw [bindM_branch, bindM_pure below, bindM_pure above]
      rfl

theorem bindM_assoc {α β γ : Type} (first : α → Option (Core.Step β))
    (second : β → Option (Core.Step γ)) :
    (tree : Core.Step α) →
      (tree.bindM first).bind (fun grown => grown.bindM second) = tree.bindM fun value =>
        (first value).bind fun sub => sub.bindM second
  | .leaf value => by rw [bindM_leaf, bindM_leaf]
  | .branch threshold below above => by
      rw [bindM_branch, bindM_branch, ← bindM_assoc first second below,
        ← bindM_assoc first second above]
      cases Core.Step.bindM below first with
      | none => rfl
      | some belowGrown =>
          cases Core.Step.bindM above first with
          | none =>
              simp only [Option.bind_some, Option.bind_none, Option.map_none]
              cases Core.Step.bindM belowGrown second <;> rfl
          | some aboveGrown =>
              simp only [Option.bind_some, Option.map_some]
              rw [bindM_branch]

/-- Replacing every leaf by a value is growing every leaf into a one-leaf tree. -/
theorem mapM_eq_bindM {α β : Type} (transform : α → Option β) :
    (tree : Core.Step α) →
      tree.mapM transform = tree.bindM fun value => (transform value).map Core.Step.leaf
  | .leaf value => by rw [bindM_leaf, Core.Step.mapM]
  | .branch threshold below above => by
      rw [bindM_branch, Core.Step.mapM, mapM_eq_bindM transform below,
        mapM_eq_bindM transform above]

end RePPL.Choir.Semantics.Draw.Step
