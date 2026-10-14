import Problib.Measure.Kernel.Pi.Collapse
import Trust.Claim

set_option autoImplicit false

/-!
# The per-key product of a read view

A read view whose atoms each read one key weights a product table by the
product of the atoms' likelihoods at their keys. Each used key's law, weighted
by the product of its own atoms' likelihoods, is a mass times a posterior law.
The weighted table is then the product of the used keys' masses times the
product table whose used keys have the posterior and whose other keys keep the
prior (`read_view_per_key`). The atoms are a host list, so their number, their
order and their repeats are the list's.

Both sides agree on every finite cylinder, including cylinders over keys no
atom reads and the empty list of atoms, and cylinders determine finite
measures. `Problib`'s `IsProduct.collapse` states the same identity after the
read of the atoms' keys; this one keeps the whole table.
-/

namespace RePPL.Ch.HigherOrder.PerKey

open Problib Problib.Real Problib.Measure Problib.Measure.Measure Problib.Measure.Pi

universe u v w

variable {ι : Type u} {α : Type v} {β : Type w} {space : Space α}

/-- A product over a list without repeats is the product over any list
without repeats inside it, when the extra keys contribute one. -/
theorem massProduct_inside {outer inner : List ι} (outerNodup : outer.Nodup) (innerNodup : inner.Nodup)
    (inside : ∀ key ∈ inner, key ∈ outer) {mass : ι → ENNReal}
    (others : ∀ key ∈ outer, key ∉ inner → mass key = ENNReal.one) :
    massProduct outer mass = massProduct inner mass := by
  induction outer generalizing inner with
  | nil =>
      cases inner with
      | nil => rfl
      | cons key _ => exact nomatch inside key (List.Mem.head _)
  | cons key rest induction =>
      have split := List.nodup_cons.mp outerNodup
      by_cases member : key ∈ inner
      · obtain ⟨before, after, rfl⟩ := List.append_of_mem member
        have fresh : key ∉ before ++ after := by
          intro held
          rcases List.mem_append.mp held with inBefore | inAfter
          · exact (List.nodup_append.mp innerNodup).2.2 _ inBefore _ (List.Mem.head _) rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp innerNodup).2.1).1 inAfter
        have restNodup : (before ++ after).Nodup := by
          have whole := List.nodup_append.mp innerNodup
          exact List.nodup_append.mpr ⟨whole.1, (List.nodup_cons.mp whole.2.1).2,
            fun first inFirst second inSecond => whole.2.2 first inFirst second (List.Mem.tail _ inSecond)⟩
        rw [massProduct_cons, massProduct_middle, induction split.2 restNodup
          (fun other held => by
            have outerMember := inside other (by
              rcases List.mem_append.mp held with inBefore | inAfter
              · exact List.mem_append_left _ inBefore
              · exact List.mem_append_right _ (List.Mem.tail _ inAfter))
            rcases List.mem_cons.mp outerMember with same | inRest
            · exact absurd (same ▸ held) fresh
            · exact inRest)
          (fun other inRest outside => others other (List.Mem.tail _ inRest) fun held => by
            rcases List.mem_append.mp held with inBefore | inAfter
            · exact outside (List.mem_append_left _ inBefore)
            · rcases List.mem_cons.mp inAfter with same | inAfter
              · exact split.1 (same ▸ inRest)
              · exact outside (List.mem_append_right _ inAfter))]
      · rw [massProduct_cons, others key (List.Mem.head _) member, ENNReal.one_mul]
        exact induction split.2 innerNodup (fun other held => by
          rcases List.mem_cons.mp (inside other held) with same | inRest
          · exact absurd (same ▸ held) member
          · exact inRest)
          fun other inRest outside => others other (List.Mem.tail _ inRest) outside

variable [DecidableEq ι]

/-- The product of the likelihoods of the atoms that read one key. -/
noncomputable def keyScore (atoms : List β) (keyOf : β → ι) (score : β → α → ENNReal) (key : ι)
    (value : α) : ENNReal :=
  massProduct atoms fun atom => if keyOf atom = key then score atom value else ENNReal.one

/-- The keys the atoms read. -/
noncomputable def used (atoms : List β) (keyOf : β → ι) : List ι :=
  distinct (atoms.map keyOf)

theorem keyScore_unused {atoms : List β} {keyOf : β → ι} {score : β → α → ENNReal} {key : ι}
    (unused : key ∉ atoms.map keyOf) (value : α) : keyScore atoms keyOf score key value = ENNReal.one :=
  (massProduct_congr fun atom member => ite_eq_right fun same =>
    unused (by rw [← same]; exact List.mem_map_of_mem member)).trans (massProduct_one atoms)

theorem keyScore_measurable {atoms : List β} {keyOf : β → ι} {score : β → α → ENNReal}
    (measurable : ∀ atom ∈ atoms, ENNRealMeasurable space (score atom)) (key : ι) :
    ENNRealMeasurable space (keyScore atoms keyOf score key) :=
  massProduct_measurable atoms fun atom member => by
    by_cases same : keyOf atom = key
    · simp only [same, ite_true]
      exact measurable atom member
    · simp only [same, ite_false]
      exact ENNRealMeasurable.constant space ENNReal.one

/-- The atoms' likelihoods at a table, grouped by the keys they read. -/
theorem massProduct_atoms (atoms : List β) (keyOf : β → ι) (score : β → α → ENNReal) (point : ι → α) :
    (massProduct atoms fun atom => score atom (point (keyOf atom))) =
      massProduct (used atoms keyOf) fun key => keyScore atoms keyOf score key (point key) :=
  massProduct_group atoms keyOf fun atom key => score atom (point key)

/-- The prior at keys no atom reads, the posterior at the used keys. -/
noncomputable def posteriorLaws (atoms : List β) (keyOf : β → ι) (laws posteriors : ι → Measure space)
    (key : ι) : Measure space :=
  if key ∈ atoms.map keyOf then posteriors key else laws key

/-- The per-key product of a read view whose atoms each read one key. The
prior table weighted by the atoms' likelihoods is the product of the used
keys' masses times the table whose used keys have their posterior and whose
other keys keep their prior. -/
@[trust_claim] theorem read_view_per_key {measure : Measure (Space.pi fun _ : ι => space)}
    {laws : ι → Measure space} (product : IsProduct measure laws) (atoms : List β) (keyOf : β → ι)
    {score : β → α → ENNReal} (scoreMeasurable : ∀ atom ∈ atoms, ENNRealMeasurable space (score atom))
    {mass : ι → ENNReal} (massFinite : ∀ key ∈ atoms.map keyOf, ENNReal.Finite (mass key))
    {posteriors : ι → Measure space}
    (factor : ∀ key ∈ atoms.map keyOf, (laws key).withDensity (keyScore atoms keyOf score key) =
      Measure.smul (mass key) (posteriors key))
    {table : Measure (Space.pi fun _ : ι => space)}
    (tableProduct : IsProduct table (posteriorLaws atoms keyOf laws posteriors)) :
    measure.withDensity (fun point => massProduct atoms fun atom => score atom (point (keyOf atom))) =
      Measure.smul (massProduct (used atoms keyOf) mass) table := by
  let total := massProduct (used atoms keyOf) mass
  have density : ENNRealMeasurable (Space.pi fun _ : ι => space) fun point =>
      massProduct atoms fun atom => score atom (point (keyOf atom)) :=
    massProduct_measurable atoms fun atom member =>
      (scoreMeasurable atom member).comp (Space.coordinate_measurable (fun _ : ι => space) (keyOf atom))
  have agree : ∀ set, cylinders ι space set →
      measure.withDensity (fun point => massProduct atoms fun atom => score atom (point (keyOf atom))) set =
        Measure.smul total table set := by
    rintro _ ⟨keys, sets, setsMeasurable, rfl⟩
    -- Every key the cylinder or an atom reads, once.
    let every := distinct (keys ++ atoms.map keyOf)
    have everyNodup : every.Nodup := nodup_distinct _
    let whole : ι → Set α := fun key value => key ∈ keys → sets key value
    have wholeMeasurable : ∀ key, space.Measurable (whole key) := by
      intro key
      by_cases member : key ∈ keys
      · have equal : whole key = sets key :=
          funext fun value => propext ⟨fun implied => implied member, fun held _ => held⟩
        rw [equal]
        exact setsMeasurable key member
      · have equal : whole key = Set.univ :=
          funext fun value => propext ⟨fun _ => True.intro, fun _ held => absurd held member⟩
        rw [equal]
        exact space.univ
    have sameCylinder : cylinder keys sets = cylinder every whole :=
      Set.ext fun point => ⟨fun held key _ member => held key member,
        fun held key member => held key (mem_distinct.mpr (List.mem_append_left _ member)) member⟩
    have cylinderMeasurable := cylinder_measurable (space := space) (keys := keys) setsMeasurable
    have usedInside : ∀ key ∈ used atoms keyOf, key ∈ every := fun key member =>
      mem_distinct.mpr (List.mem_append_right _ (mem_distinct.mp member))
    have unusedOne : ∀ key ∈ every, key ∉ used atoms keyOf →
        ∀ value, keyScore atoms keyOf score key value = ENNReal.one :=
      fun key _ outside => keyScore_unused fun member => outside (mem_distinct.mpr member)
    -- The scored indicator of the cylinder, key by key.
    have indicate : ∀ point : ι → α,
        ennrealIndicator (cylinder keys sets)
            (fun point => massProduct atoms fun atom => score atom (point (keyOf atom))) point =
          massProduct every fun key =>
            ennrealIndicator (whole key) (keyScore atoms keyOf score key) (point key) := by
      intro point
      rw [massProduct_indicator every whole, sameCylinder]
      congr 1
      funext point
      rw [massProduct_atoms]
      exact (massProduct_inside everyNodup (nodup_distinct _) usedInside
        fun key member outside => unusedOne key member outside (point key)).symm
    -- One key's integral: its mass times its posterior's mass if used, its prior's mass if not.
    have atKey : ∀ key, lintegral (laws key) (ennrealIndicator (whole key) (keyScore atoms keyOf score key)) =
        ENNReal.mul (if key ∈ atoms.map keyOf then mass key else ENNReal.one)
          (posteriorLaws atoms keyOf laws posteriors key (whole key)) := by
      intro key
      have split : ennrealIndicator (whole key) (keyScore atoms keyOf score key) = fun value =>
          ENNReal.mul (keyScore atoms keyOf score key value)
            (ennrealIndicator (whole key) (fun _ => ENNReal.one) value) := by
        funext value
        by_cases held : whole key value
        · rw [ennrealIndicator_of_mem held, ennrealIndicator_of_mem held, ENNReal.mul_one]
        · rw [ennrealIndicator_of_not_mem held, ennrealIndicator_of_not_mem held, ENNReal.mul_zero]
      have indicatorMeasurable : ENNRealMeasurable space (ennrealIndicator (whole key) fun _ => ENNReal.one) :=
        ENNRealMeasurable.indicator (wholeMeasurable key) (ENNRealMeasurable.constant space ENNReal.one)
      have massOf : ∀ law : Measure space,
          lintegral law (ennrealIndicator (whole key) fun _ => ENNReal.one) = law (whole key) := by
        intro law
        rw [lintegral_indicator _ _ (wholeMeasurable key), lintegral_const, Measure.restrict_apply_univ,
          ENNReal.one_mul]
      unfold posteriorLaws
      by_cases member : key ∈ atoms.map keyOf
      · rw [ite_eq_left member, ite_eq_left member, split,
          ← lintegral_withDensity _ (keyScore_measurable scoreMeasurable key) indicatorMeasurable,
          factor key member, lintegral_smul_measure, massOf]
      · rw [ite_eq_right member, ite_eq_right member, ENNReal.one_mul, ← massOf]
        exact lintegral_congr _ fun value => by
          by_cases held : whole key value
          · rw [ennrealIndicator_of_mem held, ennrealIndicator_of_mem held, keyScore_unused member]
          · rw [ennrealIndicator_of_not_mem held, ennrealIndicator_of_not_mem held]
    have masses : (massProduct every fun key =>
        if key ∈ atoms.map keyOf then mass key else ENNReal.one) = total :=
      (massProduct_inside everyNodup (nodup_distinct _) usedInside fun key _ outside =>
          ite_eq_right fun member => outside (mem_distinct.mpr member)).trans
        (massProduct_congr fun key member => ite_eq_left (mem_distinct.mp member))
    rw [Measure.withDensity_apply _ _ cylinderMeasurable, ← lintegral_indicator _ _ cylinderMeasurable,
      lintegral_congr measure indicate,
      product.lintegral_massProduct everyNodup fun key _ =>
        ENNRealMeasurable.indicator (wholeMeasurable key) (keyScore_measurable scoreMeasurable key),
      massProduct_congr fun key _ => atKey key, massProduct_mul, masses,
      Measure.smul_apply_measurable _ _ cylinderMeasurable, sameCylinder,
      tableProduct every everyNodup whole fun key _ => wholeMeasurable key]
  have rightFinite : Measure.IsFinite (Measure.smul total table) :=
    Measure.IsFinite.smul total (massProduct_finite fun key member => massFinite key (mem_distinct.mp member))
      tableProduct.probability.to_finite
  have leftFinite : Measure.IsFinite
      (measure.withDensity fun point => massProduct atoms fun atom => score atom (point (keyOf atom))) :=
    ⟨by rw [agree Set.univ cylinders_univ]; exact rightFinite.univ_finite⟩
  exact Measure.ext_of_generate (cylinders ι space) cylinders_generate cylinders_pi cylinders_univ
    leftFinite rightFinite agree

end RePPL.Ch.HigherOrder.PerKey
