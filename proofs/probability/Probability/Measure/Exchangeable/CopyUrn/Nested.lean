module

public import Probability.Measure.Exchangeable.CopyUrn

@[expose] public section

/-! Nested copy urns. Keys are pairs of a context and an index; every context runs the copy urn
over its own indices, and a context with a parent draws its fresh values by reading the parent's
entries at `slot context index` rather than from a base. Hierarchical and backoff language models
have this shape.

A table of independent fresh values is `Invariant` when its reads at any distinct indices have one
law; a copy urn over an invariant table is invariant (`copy_invariant`), and so every context of a
nested urn is invariant once `slot` is injective in the index and parents sit lower
(`nested_invariant`). A layered law whose body copies through `hop` is the nested urn
(`nested_representation`). -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.CopyUrn

open Probability.Real Probability.Measure Probability.Measure.Kernel
open Probability.Measure.Exchangeable.PitmanYor
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

section Invariant

universe w
variable {β : Type w} {target : Space β}

/-- A table whose reads at any two tuples of distinct indices have one law. -/
def Invariant (table : Measure (Space.pi fun _ : Nat => target)) : Prop :=
  ∀ (n : Nat) (keys other : Fin n → Nat), Function.Injective keys → Function.Injective other →
    table.map (fun values position => values (keys position))
        (Space.pi_reindex (fun _ : Nat => target) keys) =
      table.map (fun values position => values (other position))
        (Space.pi_reindex (fun _ : Nat => target) other)

/-- Two tuples that repeat alike factor through one labelling of their distinct entries. -/
theorem exists_factor {n : Nat} (keys other : Fin n → Nat)
    (same : ∀ k j, keys k = keys j ↔ other k = other j) :
    ∃ (m : Nat) (left right : Fin m → Nat) (labels : Fin n → Fin m),
      Function.Injective left ∧ Function.Injective right ∧
        (∀ k, keys k = left (labels k)) ∧ (∀ k, other k = right (labels k)) := by
  let G := firstUse (List.ofFn keys)
  have memberKeys : ∀ k, keys k ∈ G := fun k =>
    (mem_firstUse _ _).mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have memberAll : ∀ l : Fin G.length, G[l] ∈ List.ofFn keys := fun l =>
    (mem_firstUse _ _).mp (List.getElem_mem l.isLt)
  let left : Fin G.length → Nat := fun l => G[l]
  let labels : Fin n → Fin G.length := fun k =>
    ⟨G.idxOf (keys k), List.idxOf_lt_length_of_mem (memberKeys k)⟩
  have positionBound : ∀ l : Fin G.length, (List.ofFn keys).idxOf G[l] < n := fun l => by
    have inside := List.idxOf_lt_length_of_mem (memberAll l)
    rwa [List.length_ofFn] at inside
  let position : Fin G.length → Fin n := fun l => ⟨(List.ofFn keys).idxOf G[l], positionBound l⟩
  have keysPosition : ∀ l, keys (position l) = left l := fun l => by
    have read := List.getElem_idxOf (List.idxOf_lt_length_of_mem (memberAll l))
    rw [List.getElem_ofFn] at read
    exact read
  have keysLabels : ∀ k, keys k = left (labels k) := fun k =>
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (memberKeys k))).symm
  have leftInjective : Function.Injective left := fun l l' equal =>
    Fin.ext (List.nodup_iff_eq_of_getElem_eq.mp (firstUse_nodup _) l l' l.isLt l'.isLt equal)
  refine ⟨G.length, left, fun l => other (position l), labels, leftInjective, ?_, keysLabels, ?_⟩
  · intro l l' equal
    apply leftInjective
    rw [← keysPosition, ← keysPosition]
    exact (same _ _).mpr equal
  · intro k
    show other k = other (position (labels k))
    exact ((same _ _).mp ((keysPosition (labels k)).trans (keysLabels k).symm)).symm

/-- An invariant table reads alike at any two tuples that repeat alike. -/
theorem Invariant.congr {table : Measure (Space.pi fun _ : Nat => target)} (invariant : Invariant table)
    {n : Nat} (keys other : Fin n → Nat) (same : ∀ k j, keys k = keys j ↔ other k = other j) :
    table.map (fun values position => values (keys position))
        (Space.pi_reindex (fun _ : Nat => target) keys) =
      table.map (fun values position => values (other position))
        (Space.pi_reindex (fun _ : Nat => target) other) := by
  obtain ⟨m, left, right, labels, leftInjective, rightInjective, keysLabels, otherLabels⟩ :=
    exists_factor keys other same
  have keysEqual : (fun values : Nat → β => fun position => values (keys position)) =
      fun values position => (fun label => values (left label)) (labels position) :=
    funext fun values => funext fun position => by rw [keysLabels]
  have otherEqual : (fun values : Nat → β => fun position => values (other position)) =
      fun values position => (fun label => values (right label)) (labels position) :=
    funext fun values => funext fun position => by rw [otherLabels]
  have keysSplit : table.map (fun values position => values (keys position))
      (Space.pi_reindex (fun _ : Nat => target) keys) =
      (table.map (fun values label => values (left label))
        (Space.pi_reindex (fun _ : Nat => target) left)).map
        (fun values position => values (labels position))
        (Space.pi_reindex (fun _ : Fin m => target) labels) :=
    (Measure.map_congr_function table _ _ keysEqual).trans (Measure.map_comp table
      (fun values label => values (left label)) (fun values position => values (labels position))
      (Space.pi_reindex (fun _ : Nat => target) left)
      (Space.pi_reindex (fun _ : Fin m => target) labels)).symm
  have otherSplit : table.map (fun values position => values (other position))
      (Space.pi_reindex (fun _ : Nat => target) other) =
      (table.map (fun values label => values (right label))
        (Space.pi_reindex (fun _ : Nat => target) right)).map
        (fun values position => values (labels position))
        (Space.pi_reindex (fun _ : Fin m => target) labels) :=
    (Measure.map_congr_function table _ _ otherEqual).trans (Measure.map_comp table
      (fun values label => values (right label)) (fun values position => values (labels position))
      (Space.pi_reindex (fun _ : Nat => target) right)
      (Space.pi_reindex (fun _ : Fin m => target) labels)).symm
  rw [keysSplit, otherSplit, invariant m left right leftInjective rightInjective]

/-- Reading an invariant table along an injection keeps it invariant. -/
theorem Invariant.reindex {table : Measure (Space.pi fun _ : Nat => target)} (invariant : Invariant table)
    (slot : Nat → Nat) (injective : Function.Injective slot) :
    Invariant (table.map (fun values index => values (slot index))
      (Space.pi_reindex (fun _ : Nat => target) slot)) := by
  intro n keys other keysInjective otherInjective
  exact (Measure.map_comp table (fun values index => values (slot index))
    (fun values position => values (keys position)) (Space.pi_reindex (fun _ : Nat => target) slot)
    (Space.pi_reindex (fun _ : Nat => target) keys)).trans
    ((invariant n (fun position => slot (keys position))
    (fun position => slot (other position)) (fun _ _ equal => keysInjective (injective equal))
    (fun _ _ equal => otherInjective (injective equal))).trans
    (Measure.map_comp table (fun values index => values (slot index))
      (fun values position => values (other position)) (Space.pi_reindex (fun _ : Nat => target) slot)
      (Space.pi_reindex (fun _ : Nat => target) other)).symm)

/-- Independent draws from one law are invariant. -/
theorem invariant_of_isProduct {fresh : Measure (Space.pi fun _ : Nat => target)} {law : Measure target}
    (product : Pi.IsProduct fresh fun _ => law) : Invariant fresh := by
  intro n keys other keysInjective otherInjective
  have drawsProduct := product.reindex (fun position : Fin n => position.val)
    (fun _ _ equal => Fin.ext equal)
  exact product.reads_congr keys other (fun k j =>
    ⟨fun equal => congrArg other (keysInjective equal),
      fun equal => congrArg keys (otherInjective equal)⟩) drawsProduct

end Invariant

section Spread

universe w
variable {β : Type w} {target : Space β}

/-- Pointers with the urn's law, beside an independent invariant table, read at the roots: the
reads at distinct indices have one law at any of them. -/
theorem reads_reindex_invariant {α : selection.Carrier} (positive : 0 < α)
    {pointers : Measure Pointers} (product : Pi.IsProduct pointers (urnPointer α))
    {fresh : Measure (Space.pi fun _ : Nat => target)} (invariant : Invariant fresh)
    (freshFinite : Measure.SFinite fresh)
    {n : Nat} (keys other : Fin n → Nat)
    (injective : Function.Injective keys) (otherInjective : Function.Injective other) :
    (Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (keys position))) (reads_measurable keys) =
      (Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (other position))) (reads_measurable other) := by
  have mixture : ∀ (indices : Fin n → Nat) (distinct : Function.Injective indices) set,
      (Space.pi fun _ : Fin n => target).Measurable set →
      ((Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (indices position)))
          (reads_measurable indices)) set =
        lintegral (pointers.map (rootPattern indices) (rootPattern_measurable indices)) fun history =>
          (fresh.map (fun point position => point (history position))
            (Space.pi_reindex (fun _ : Nat => target) history)) set := by
    intro indices distinct set measurable
    rw [Measure.map_apply _ _ _ measurable, Measure.prod_apply _ _ _ (reads_measurable indices measurable),
      lintegral_map _ _ _ (history_ennrealMeasurable _)]
    apply lintegral_congr
    intro a
    have repeated : ∀ k j, nroot a (indices k) = nroot a (indices j) ↔
        rootPattern indices a k = rootPattern indices a j := by
      intro k j
      have member : ∀ position, nroot a (indices position) ∈
          firstUse ((List.ofFn indices).map (nroot a)) := fun position =>
        (mem_firstUse _ _).mpr (List.mem_map.mpr ⟨indices position,
          List.mem_ofFn.mpr ⟨position, rfl⟩, rfl⟩)
      constructor
      · intro equal
        show (firstUse _).idxOf _ = (firstUse _).idxOf _
        rw [equal]
      · exact idxOf_injective (member k) (member j)
    have congr := invariant.congr (fun position => nroot a (indices position))
      (rootPattern indices a) repeated
    rw [← congr, Measure.map_apply _ _ _ measurable]
    rfl
  apply Measure.ext
  intro set measurable
  rw [mixture keys injective set measurable, mixture other otherInjective set measurable,
    rootPattern_reindex positive product keys other injective otherInjective]

/-- The copy urn over an invariant table of fresh values is invariant. -/
theorem copy_invariant {α : selection.Carrier} (positive : 0 < α)
    {pointers : Measure Pointers} (product : Pi.IsProduct pointers (urnPointer α))
    {fresh : Measure (Space.pi fun _ : Nat => target)} (invariant : Invariant fresh)
    (freshFinite : Measure.SFinite fresh) :
    Invariant ((Measure.prod pointers fresh freshFinite).map
      (fun pair key => pair.2 (nroot pair.1 key)) copyTable_nat_measurable) := by
  intro n keys other injective otherInjective
  rw [Measure.map_comp, Measure.map_comp]
  · exact reads_reindex_invariant positive product invariant freshFinite keys other injective
      otherInjective
  all_goals exact Space.pi_reindex (fun _ : Nat => target) _

end Spread

section Nested

universe u v
variable {ι : Type u} {κ : Type v}

/-- A key's root depends only on the pointers at keys not above it. -/
theorem root_congr (order : WellOrder ι) (rank : κ → ι) {pointers other : κ → κ} (key : κ)
    (agree : ∀ point, ¬order.lt (rank key) (rank point) → pointers point = other point) :
    root order rank pointers key = root order rank other key := by
  induction key using (InvImage.wf rank order.wf).induction with
  | h key previous =>
      have here : pointers key = other key := agree key (order.irrefl _)
      rw [root_unfold order rank pointers key, root_unfold order rank other key, here]
      by_cases below : order.lt (rank (other key)) (rank key)
      · rw [ite_eq_left below, ite_eq_left below]
        refine previous (other key) below fun point notAbove => agree point fun above =>
          notAbove (order.trans below above)
      · rw [ite_eq_right below, ite_eq_right below]

variable {C : Type} (depth : C → Nat) (parent : C → Option C) (slot : C → Nat → Nat)

/-- Keys of contexts, ranked by the context's depth and then the index within it. -/
def nestedRank (key : C × Nat) : Nat × Nat := (depth key.1, key.2)

/-- The key an urn pointer `j` at `key` names: an earlier index of its context, or at its own
index the parent context's key at `slot`, or the key itself at a context without a parent. -/
def hop (key : C × Nat) (j : Nat) : C × Nat :=
  if j < key.2 then (key.1, j) else
    match parent key.1 with
    | none => key
    | some up => (up, slot key.1 key.2)

/-- The pointer field that urn pointers name. -/
def hops (pointers : C × Nat → Nat) (key : C × Nat) : C × Nat := hop parent slot key (pointers key)

/-- The pointers within one context. -/
def within (pointers : C × Nat → Nat) (context : C) (index : Nat) : Nat := pointers (context, index)

noncomputable abbrev nestedRoot (pointers : C × Nat → Nat) : C × Nat → C × Nat :=
  root (WellOrder.lex WellOrder.nat WellOrder.nat) (nestedRank depth) (hops parent slot pointers)

theorem nestedRoot_none (pointers : C × Nat → Nat) {context : C} (top : parent context = none)
    (k : Nat) :
    nestedRoot depth parent slot pointers (context, k) =
      (context, nroot (within pointers context) k) := by
  induction k using Nat.strongRecOn with
  | ind k previous =>
      unfold nestedRoot at previous ⊢
      rw [root_unfold, nroot_unfold]
      by_cases below : pointers (context, k) < k
      · have step : hops parent slot pointers (context, k) = (context, pointers (context, k)) := by
          simp [hops, hop, below]
        rw [step, ite_eq_left (show (WellOrder.lex WellOrder.nat WellOrder.nat).lt
          (nestedRank depth (context, pointers (context, k))) (nestedRank depth (context, k)) from
            Or.inr ⟨rfl, below⟩), ite_eq_left (show within pointers context k < k from below)]
        exact previous _ below
      · have step : hops parent slot pointers (context, k) = (context, k) := by
          simp [hops, hop, below, top]
        rw [step, ite_eq_right ((WellOrder.lex WellOrder.nat WellOrder.nat).irrefl _),
          ite_eq_right (show ¬within pointers context k < k from below)]

theorem nestedRoot_some (descends : ∀ context up, parent context = some up → depth up < depth context)
    (pointers : C × Nat → Nat) {context up : C} (step : parent context = some up) (k : Nat) :
    nestedRoot depth parent slot pointers (context, k) =
      nestedRoot depth parent slot pointers (up, slot context (nroot (within pointers context) k)) := by
  induction k using Nat.strongRecOn with
  | ind k previous =>
      unfold nestedRoot at previous ⊢
      rw [root_unfold (WellOrder.lex WellOrder.nat WellOrder.nat) (nestedRank depth)
        (hops parent slot pointers) (context, k), nroot_unfold]
      by_cases below : pointers (context, k) < k
      · have hopped : hops parent slot pointers (context, k) = (context, pointers (context, k)) := by
          simp [hops, hop, below]
        rw [hopped, ite_eq_left (show (WellOrder.lex WellOrder.nat WellOrder.nat).lt
          (nestedRank depth (context, pointers (context, k))) (nestedRank depth (context, k)) from
            Or.inr ⟨rfl, below⟩), ite_eq_left (show within pointers context k < k from below)]
        exact previous _ below
      · have hopped : hops parent slot pointers (context, k) = (up, slot context k) := by
          simp [hops, hop, below, step]
        rw [hopped, ite_eq_left (show (WellOrder.lex WellOrder.nat WellOrder.nat).lt
          (nestedRank depth (up, slot context k)) (nestedRank depth (context, k)) from
            Or.inl (descends context up step)),
          ite_eq_right (show ¬within pointers context k < k from below)]

end Nested

section NestedLaw

universe w
variable {β : Type w} {target : Space β}
variable {C : Type} (depth : C → Nat) (parent : C → Option C) (slot : C → Nat → Nat)

attribute [local instance] Classical.propDecidable

abbrev KeyPointers (C : Type) : Space (C × Nat → Nat) := Space.pi fun _ : C × Nat => Space.discrete Nat

theorem copyResolve_measurable {γ : Type} {source : Space γ} {κ : Type} (code : κ → Nat)
    (injective : Function.Injective code) :
    MeasurableMap (Space.product (RecSource (Space.discrete κ) source target)
      (Space.product (Space.discrete κ) target)) target copyResolve := by
  have indexed : MeasurableMap (Space.product (Space.discrete κ)
      (Space.product (maskedSpace κ target) target)) target
      (fun pair : κ × (Masked κ β × β) => Sum.elim (fun _ => pair.2.2) id (pair.2.1 pair.1)) :=
    MeasurableMap.uncurry_of_countable_first
    (source := Space.product (maskedSpace κ target) target) (target := target) code injective
    (function := fun index (pair : Masked κ β × β) => Sum.elim (fun _ => pair.2) id (pair.1 index))
    fun index => MeasurableMap.comp (before := fun pair : Masked κ β × β => (pair.1 index, pair.2))
      fallback_measurable
      (Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable
          (fun _ : κ => Space.sum (Space.discrete Unit) target) index) (Space.first_measurable _ _))
        (Space.second_measurable _ _))
  have composite : MeasurableMap (Space.product (RecSource (Space.discrete κ) source target)
      (Space.product (Space.discrete κ) target)) target
      (fun pair : (κ × Masked κ β × γ) × (κ × β) =>
        Sum.elim (fun _ => pair.2.2) id (pair.1.2.1 pair.2.1)) :=
    MeasurableMap.comp (before := fun pair : (κ × Masked κ β × γ) × (κ × β) =>
      (pair.2.1, (pair.1.2.1, pair.2.2))) indexed
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable _ _)
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
  exact @composite

theorem hops_measurable :
    MeasurableMap (KeyPointers C) (Space.pi fun _ : C × Nat => Space.discrete (C × Nat))
      (hops parent slot) :=
  Space.pi_measurable fun key => MeasurableMap.comp
    (MeasurableMap.from_discrete (Space.discrete (C × Nat)) (hop parent slot key))
    (Space.coordinate_measurable (fun _ : C × Nat => Space.discrete Nat) key)

theorem nestedTable_measurable (code : C × Nat → Nat) (injective : Function.Injective code) :
    MeasurableMap (Space.product (KeyPointers C) (Space.pi fun _ : C × Nat => target))
      (Space.pi fun _ : C × Nat => target)
      (fun pair key => pair.2 (nestedRoot depth parent slot pair.1 key)) :=
  MeasurableMap.comp (before := fun pair : (C × Nat → Nat) × (C × Nat → β) =>
      (hops parent slot pair.1, pair.2))
    (copyTable_measurable (WellOrder.lex WellOrder.nat WellOrder.nat) (nestedRank depth) ()
      (copyResolve_measurable (source := Space.discrete Unit) code injective))
    (Space.product_map (hops_measurable parent slot) (MeasurableMap.identity _))

/-- The table of a nested copy urn: fresh values read at the roots of keyed urn pointers. -/
noncomputable def nestedTable (code : C × Nat → Nat) (injective : Function.Injective code)
    (pointers : Measure (KeyPointers C)) (fresh : Measure (Space.pi fun _ : C × Nat => target))
    (freshFinite : Measure.SFinite fresh) : Measure (Space.pi fun _ : C × Nat => target) :=
  (Measure.prod pointers fresh freshFinite).map
    (fun pair key => pair.2 (nestedRoot depth parent slot pair.1 key))
    (nestedTable_measurable depth parent slot code injective)

/-- The pointers of one context from a first field, and every other context's from a second. -/
noncomputable def mixAt (context : C) (pair : (C × Nat → Nat) × (C × Nat → Nat)) : C × Nat → Nat :=
  fun key => if key.1 = context then pair.1 key else pair.2 key

theorem mixAt_measurable (context : C) :
    MeasurableMap (Space.product (KeyPointers C) (KeyPointers C)) (KeyPointers C) (mixAt context) :=
  Space.pi_measurable fun key => by
    by_cases inside : key.1 = context
    · have equal : (fun pair : (C × Nat → Nat) × (C × Nat → Nat) => mixAt context pair key) =
          fun pair => pair.1 key := funext fun pair => by simp [mixAt, inside]
      rw [equal]
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : C × Nat => Space.discrete Nat) key)
        (Space.first_measurable (KeyPointers C) (KeyPointers C))
    · have equal : (fun pair : (C × Nat → Nat) × (C × Nat → Nat) => mixAt context pair key) =
          fun pair => pair.2 key := funext fun pair => by simp [mixAt, inside]
      rw [equal]
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : C × Nat => Space.discrete Nat) key)
        (Space.second_measurable (KeyPointers C) (KeyPointers C))

/-- Mixing two independent copies of a product, one context from the first and the rest from
the second, gives the product back. -/
theorem mix_eq (context : C) {pointers : Measure (KeyPointers C)}
    {laws : C × Nat → Measure (Space.discrete Nat)} (product : Pi.IsProduct pointers laws)
    (finite : Measure.SFinite pointers) (lawsFinite : ∀ key, Measure.SFinite (laws key))
    (lawsProbability : ∀ key, (laws key).IsProbability) :
    (Measure.prod pointers pointers finite).map (mixAt context) (mixAt_measurable context) =
      pointers := by
  let choose : C × Nat → Nat × Nat → Nat := fun key => if key.1 = context then Prod.fst else Prod.snd
  have chooseMeasurable : ∀ key, MeasurableMap (Space.product (Space.discrete Nat) (Space.discrete Nat))
      (Space.discrete Nat) (choose key) := fun key => by
    by_cases inside : key.1 = context
    · have equal : choose key = Prod.fst := ite_eq_left inside
      rw [equal]
      exact Space.first_measurable _ _
    · have equal : choose key = Prod.snd := ite_eq_right inside
      rw [equal]
      exact Space.second_measurable _ _
  have mapped := (product.zip product finite lawsFinite).map choose chooseMeasurable
  have lawsSame : ∀ key, (Measure.prod (laws key) (laws key) (lawsFinite key)).map (choose key)
      (chooseMeasurable key) = laws key := by
    intro key
    by_cases inside : key.1 = context
    · rw [Measure.map_congr_function _ (chooseMeasurable key) (Space.first_measurable _ _)
        (ite_eq_left inside), Measure.prod_map_first, (lawsProbability key).univ_eq_one, Measure.one_smul]
    · rw [Measure.map_congr_function _ (chooseMeasurable key) (Space.second_measurable _ _)
        (ite_eq_right inside), prod_map_second, (lawsProbability key).univ_eq_one, Measure.one_smul]
  have composed : ((Measure.prod pointers pointers finite).map (fun pair key => (pair.1 key, pair.2 key))
      Pi.IsProduct.zip_measurable).map (fun point key => choose key (point key))
      (Space.pi_map chooseMeasurable) =
      (Measure.prod pointers pointers finite).map (mixAt context) (mixAt_measurable context) :=
    (Measure.map_comp _ _ _ _ _).trans (Measure.map_congr_function _ _ _ (funext fun pair =>
      funext fun key => by by_cases inside : key.1 = context <;> simp [mixAt, choose, inside]))
  rw [← composed]
  exact (mapped.congr_laws lawsSame).ext product

theorem hops_mixAt (context : C) (pair : (C × Nat → Nat) × (C × Nat → Nat)) (point : C × Nat)
    (outside : point.1 ≠ context) : hops parent slot (mixAt context pair) point = hops parent slot pair.2 point := by
  simp [hops, mixAt, outside]

theorem within_mixAt (context : C) (pair : (C × Nat → Nat) × (C × Nat → Nat)) :
    within (mixAt context pair) context = within pair.1 context :=
  funext fun index => by simp [within, mixAt]

/-- Every context of a nested copy urn is invariant: its entries at any distinct indices have one
law. The proof climbs the contexts by depth: a context without a parent is the copy urn over
independent fresh values, and any other is the copy urn over its parent's entries at `slot`,
which are invariant once the parent is. -/
theorem nested_invariant (code : C × Nat → Nat) (injective : Function.Injective code)
    (descends : ∀ context up, parent context = some up → depth up < depth context)
    (slotInjective : ∀ context, Function.Injective (slot context))
    {α : selection.Carrier} (positive : 0 < α)
    {pointers : Measure (KeyPointers C)} (pointersProduct : Pi.IsProduct pointers fun key => urnPointer α key.2)
    {law : Measure target} {fresh : Measure (Space.pi fun _ : C × Nat => target)}
    (freshProduct : Pi.IsProduct fresh fun _ => law) (freshFinite : Measure.SFinite fresh) (context : C) :
    Invariant ((nestedTable depth parent slot code injective pointers fresh freshFinite).map
      (fun values index => values (context, index))
      (Space.pi_reindex (fun _ : C × Nat => target) fun index => (context, index))) := by
  have pointersFinite : Measure.SFinite pointers :=
    Measure.SFinite.ofFinite pointersProduct.probability.to_finite
  have lawsFinite : ∀ key : C × Nat, Measure.SFinite (urnPointer α key.2) := fun key =>
    Measure.SFinite.ofFinite (urnPointer_probability positive key.2).to_finite
  have restricted : ∀ context : C, Pi.IsProduct (pointers.map (fun a index => a (context, index))
      (Space.pi_reindex (fun _ : C × Nat => Space.discrete Nat) fun index => (context, index)))
      (urnPointer α) := fun context =>
    pointersProduct.reindex (fun index => (context, index)) (fun _ _ equal => (Prod.mk.inj equal).2)
  suffices ∀ d (context : C), depth context = d →
      Invariant ((nestedTable depth parent slot code injective pointers fresh freshFinite).map
        (fun values index => values (context, index))
        (Space.pi_reindex (fun _ : C × Nat => target) fun index => (context, index))) from
    this _ context rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d previous =>
  intro context atDepth
  cases step : parent context with
  | none =>
      have freshRestricted := freshProduct.reindex (fun index => (context, index))
        (fun _ _ equal => (Prod.mk.inj equal).2)
      have equal : (nestedTable depth parent slot code injective pointers fresh freshFinite).map
          (fun values index => values (context, index))
          (Space.pi_reindex (fun _ : C × Nat => target) fun index => (context, index)) =
          (Measure.prod (pointers.map (fun a index => a (context, index))
            (Space.pi_reindex (fun _ : C × Nat => Space.discrete Nat) fun index => (context, index)))
            (fresh.map (fun values index => values (context, index))
              (Space.pi_reindex (fun _ : C × Nat => target) fun index => (context, index)))
            (freshFinite.map _ (Space.pi_reindex (fun _ : C × Nat => target) fun index => (context, index)))).map
            (fun pair key => pair.2 (nroot pair.1 key)) copyTable_nat_measurable := by
        rw [← Measure.prod_map]
        unfold nestedTable
        refine (Measure.map_comp _ _ _ _ _).trans ((Measure.map_congr_function _ _ _ (funext fun pair =>
          funext fun index => ?_)).trans (Measure.map_comp _ _ _ _ _).symm)
        show pair.2 (nestedRoot depth parent slot pair.1 (context, index)) =
          pair.2 (context, nroot (within pair.1 context) index)
        rw [nestedRoot_none depth parent slot pair.1 step index]
      rw [equal]
      exact copy_invariant positive (restricted context) (invariant_of_isProduct freshRestricted) _
  | some up =>
      have upInvariant := previous (depth up) (atDepth ▸ descends context up step) up rfl
      have slotted := upInvariant.reindex (slot context) (slotInjective context)
      let Φ := fun pair : (C × Nat → Nat) × (C × Nat → β) => fun key =>
        pair.2 (nestedRoot depth parent slot pair.1 key)
      have hΦ : MeasurableMap (Space.product (KeyPointers C) (Space.pi fun _ : C × Nat => target))
          (Space.pi fun _ : C × Nat => target) Φ :=
        nestedTable_measurable depth parent slot code injective
      let sliceAt := fun (place : C) (values : C × Nat → β) (index : Nat) => values (place, index)
      have hSlice : ∀ place : C, MeasurableMap (Space.pi fun _ : C × Nat => target)
          (Space.pi fun _ : Nat => target) (sliceAt place) := fun place =>
        Space.pi_reindex (fun _ : C × Nat => target) fun index => (place, index)
      let slotRead := fun (values : Nat → β) (index : Nat) => values (slot context index)
      have hSlot : MeasurableMap (Space.pi fun _ : Nat => target) (Space.pi fun _ : Nat => target)
          slotRead := Space.pi_reindex (fun _ : Nat => target) (slot context)
      let W := fun pair : (C × Nat → Nat) × (C × Nat → β) => slotRead (sliceAt up (Φ pair))
      have hW : MeasurableMap (Space.product (KeyPointers C) (Space.pi fun _ : C × Nat => target))
          (Space.pi fun _ : Nat => target) W :=
        MeasurableMap.comp hSlot (MeasurableMap.comp (hSlice up) hΦ)
      let readPointers := fun (a : C × Nat → Nat) (index : Nat) => a (context, index)
      have hRead : MeasurableMap (KeyPointers C) Pointers readPointers :=
        Space.pi_reindex (fun _ : C × Nat => Space.discrete Nat) fun index => (context, index)
      have freshSame : (Measure.prod pointers fresh freshFinite).map W hW =
          (((Measure.prod pointers fresh freshFinite).map Φ hΦ).map (sliceAt up) (hSlice up)).map
            slotRead hSlot := by
        rw [Measure.map_comp (Measure.prod pointers fresh freshFinite) Φ (sliceAt up) hΦ (hSlice up),
          Measure.map_comp (Measure.prod pointers fresh freshFinite) (fun pair => sliceAt up (Φ pair))
            slotRead (MeasurableMap.comp (hSlice up) hΦ) hSlot]
      have mixed := mix_eq context pointersProduct pointersFinite lawsFinite
        (fun key => urnPointer_probability positive key.2)
      let joint := Measure.prod pointers (Measure.prod pointers fresh freshFinite)
        (pointersFinite.prod freshFinite)
      let T := fun triple : (C × Nat → Nat) × ((C × Nat → Nat) × (C × Nat → β)) =>
        (mixAt context (triple.1, triple.2.1), triple.2.2)
      have hT : MeasurableMap (Space.product (KeyPointers C)
          (Space.product (KeyPointers C) (Space.pi fun _ : C × Nat => target)))
          (Space.product (KeyPointers C) (Space.pi fun _ : C × Nat => target)) T :=
        MeasurableMap.comp (Space.product_map (mixAt_measurable context) (MeasurableMap.identity _))
          (Space.unassociate_measurable _ _ _)
      have represented : Measure.prod pointers fresh freshFinite = joint.map T hT := by
        calc Measure.prod pointers fresh freshFinite
            = Measure.prod ((Measure.prod pointers pointers pointersFinite).map (mixAt context)
                (mixAt_measurable context)) fresh freshFinite := by rw [mixed]
          _ = (Measure.prod (Measure.prod pointers pointers pointersFinite) fresh freshFinite).map
                (fun pair => (mixAt context pair.1, pair.2))
                (Space.product_map (mixAt_measurable context) (MeasurableMap.identity _)) :=
              Measure.prod_map_left _ _ _ _ _
          _ = (joint.map (fun value => ((value.1, value.2.1), value.2.2))
                (Space.unassociate_measurable _ _ _)).map
                (fun pair => (mixAt context pair.1, pair.2))
                (Space.product_map (mixAt_measurable context) (MeasurableMap.identity _)) := by
              rw [Measure.prod_associate]
          _ = joint.map T hT := Measure.map_comp joint _ _ _ _
      let copy := fun pair : (Nat → Nat) × (Nat → β) => fun key => pair.2 (nroot pair.1 key)
      have equal : (nestedTable depth parent slot code injective pointers fresh freshFinite).map
          (sliceAt context) (hSlice context) =
          (Measure.prod (pointers.map readPointers hRead)
            ((Measure.prod pointers fresh freshFinite).map W hW)
            ((pointersFinite.prod freshFinite).map W hW)).map copy copyTable_nat_measurable := by
        unfold nestedTable
        calc ((Measure.prod pointers fresh freshFinite).map Φ hΦ).map (sliceAt context) (hSlice context)
            = ((joint.map T hT).map Φ hΦ).map (sliceAt context) (hSlice context) :=
              congrArg (fun table : Measure (Space.product (KeyPointers C)
                  (Space.pi fun _ : C × Nat => target)) =>
                (table.map Φ hΦ).map (sliceAt context) (hSlice context)) represented
          _ = (joint.map (fun triple => Φ (T triple)) (MeasurableMap.comp hΦ hT)).map
                (sliceAt context) (hSlice context) := by
              rw [Measure.map_comp joint T Φ hT hΦ]
          _ = joint.map (fun triple => sliceAt context (Φ (T triple)))
                (MeasurableMap.comp (hSlice context) (MeasurableMap.comp hΦ hT)) :=
              Measure.map_comp joint _ _ _ _
          _ = joint.map (fun triple => copy (readPointers triple.1, W triple.2))
                (MeasurableMap.comp copyTable_nat_measurable (Space.product_map hRead hW)) :=
              Measure.map_congr_function _ _ _ (funext fun triple => funext fun index => by
                show triple.2.2 (nestedRoot depth parent slot (mixAt context (triple.1, triple.2.1))
                    (context, index)) =
                  triple.2.2 (nestedRoot depth parent slot triple.2.1
                    (up, slot context (nroot (within triple.1 context) index)))
                rw [nestedRoot_some depth parent slot descends _ step index, within_mixAt]
                refine congrArg triple.2.2 ?_
                unfold nestedRoot
                refine root_congr _ _ _ fun point notAbove =>
                  hops_mixAt parent slot context (triple.1, triple.2.1) point ?_
                intro same
                apply notAbove
                refine Or.inl ?_
                show depth up < depth point.1
                rw [same]
                exact descends context up step)
          _ = (joint.map (fun triple => (readPointers triple.1, W triple.2))
                (Space.product_map hRead hW)).map copy copyTable_nat_measurable :=
              (Measure.map_comp joint _ _ _ _).symm
          _ = _ := by rw [Measure.prod_map]
      rw [equal]
      exact copy_invariant positive (restricted context) (by rw [freshSame]; exact slotted) _

end NestedLaw

section Representation

/-- On a countable type whose points are measurable, every set is measurable. -/
theorem measurable_of_countable {κ : Type} {space : Space κ} (code : κ → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ value, space.Measurable (Set.singleton value)) (set : Set κ) :
    space.Measurable set :=
  countable_measurable code injective singletons set

universe w
variable {β : Type w} {target : Space β}
variable {C : Type} (depth : C → Nat) (parent : C → Option C) (slot : C → Nat → Nat)
variable {γ : Type} {source : Space γ}

theorem hopResolve_measurable (key : C × Nat) (lower : Masked (C × Nat) β) (input : γ) :
    MeasurableMap (Space.product (Space.discrete Nat) target) target
      (fun value : Nat × β => copyResolve ((key, lower, input), (hop parent slot key value.1, value.2))) :=
  MeasurableMap.uncurry_of_countable_first (source := target) (target := target) id (fun _ _ equal => equal)
    (function := fun j value => copyResolve ((key, lower, input), (hop parent slot key j, value)))
    fun j => by
      show MeasurableMap target target
        (fun value => Sum.elim (fun _ => value) id (lower (hop parent slot key j)))
      cases lower (hop parent slot key j) with
      | inl _ => exact MeasurableMap.identity _
      | inr value => exact MeasurableMap.constant _ _ value

/-- A layered law over countable keys whose body, at lower tables, draws an urn pointer `j` at
index `key.2` and copies the entry `hop key j` names, or draws fresh from `law`, is the nested
copy urn. -/
theorem nested_representation (code : C × Nat → Nat) (injective : Function.Injective code)
    {α : selection.Carrier} (positive : 0 < α)
    {keySpace : Space (C × Nat)} (allMeasurable : ∀ set, keySpace.Measurable set)
    {body : Kernel (RecSource keySpace source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : C × Nat => target)}
    (layered : IsLayered (WellOrder.lex WellOrder.nat WellOrder.nat) (nestedRank depth) body input table)
    (probability : table.IsProbability)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (presentation : StandardBorel target)
    (copies : ∀ key table, body (key, lowerTable (WellOrder.lex WellOrder.nat WellOrder.nat)
        (nestedRank depth) (nestedRank depth key) table, input) =
      (Measure.prod (urnPointer α key.2) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable (WellOrder.lex WellOrder.nat WellOrder.nat)
          (nestedRank depth) (nestedRank depth key) table, input), (hop parent slot key value.1, value.2)))
        (hopResolve_measurable parent slot key _ input)) :
    ∃ (pointers : Measure (KeyPointers C)) (fresh : Measure (Space.pi fun _ : C × Nat => target))
      (freshFinite : Measure.SFinite fresh),
      Pi.IsProduct pointers (fun key => urnPointer α key.2) ∧ Pi.IsProduct fresh (fun _ => law) ∧
        table = nestedTable depth parent slot code injective pointers fresh freshFinite := by
  have same : keySpace = Space.discrete (C × Nat) :=
    Space.ext fun set => ⟨fun _ => trivial, fun _ => allMeasurable set⟩
  subst same
  have measurable : MeasurableMap (Space.product (RecSource (Space.discrete (C × Nat)) source target)
      (Space.product (Space.discrete (C × Nat)) target)) target copyResolve :=
    copyResolve_measurable code injective
  let pointerLaw : C × Nat → Measure (Space.discrete (C × Nat)) := fun key =>
    (urnPointer α key.2).map (hop parent slot key) (MeasurableMap.from_discrete _ _)
  have pointerProbability : ∀ key, (pointerLaw key).IsProbability := fun key =>
    ⟨by rw [Measure.map_apply _ _ _ trivial]; exact (urnPointer_probability positive key.2).univ_eq_one⟩
  let choice : Kernel (Space.product (Space.discrete (C × Nat)) source)
      (Space.product (Space.discrete (C × Nat)) target) :=
    { toFun := fun point => Measure.prod (pointerLaw point.1) law lawFinite
      measurable := fun {set} _ => (ENNRealMeasurable.from_discrete
        (fun key => Measure.prod (pointerLaw key) law lawFinite set)).comp (Space.first_measurable _ _) }
  have choiceProbability : ∀ point, (choice point).IsProbability := fun point =>
    prod_probability' lawFinite (pointerProbability point.1) lawProbability
  let selection := Randomizer.ofStandardBorel choice
    (StandardBorel.product (StandardBorel.ofNatInjection code injective) presentation) choiceProbability
  let urnKernel : Kernel (Space.product (Space.discrete (C × Nat)) source) (Space.discrete Nat) :=
    { toFun := fun point => urnPointer α point.1.2
      measurable := fun {set} _ => (ENNRealMeasurable.from_discrete
        (fun key : C × Nat => urnPointer α key.2 set)).comp (Space.first_measurable _ _) }
  let urnSelection := Randomizer.ofStandardBorel urnKernel StandardBorel.natural
    fun point => urnPointer_probability positive point.1.2
  have pointersProduct : Pi.IsProduct (Kernel.pi code urnSelection input) fun key => urnPointer α key.2 :=
    pi_isProduct code injective urnSelection input
  have hopped := pointersProduct.map (fun key => hop parent slot key)
    (fun key => MeasurableMap.from_discrete (Space.discrete (C × Nat)) (hop parent slot key))
  have choices := pi_isProduct code injective selection input
  have freshProduct := (choices.map (fun _ pair => pair.2)
    (fun _ => Space.second_measurable _ _)).congr_laws (other := fun _ => law) fun key => by
      show (Measure.prod (pointerLaw key) law lawFinite).map (fun pair => pair.2)
        (Space.second_measurable _ _) = law
      rw [prod_map_second, (pointerProbability key).univ_eq_one, Measure.one_smul]
  have freshFinite := Measure.SFinite.ofFinite freshProduct.probability.to_finite
  have chosen : ∀ key lower, (choice (key, input)).map
      (fun value => copyResolve ((key, lower, input), value))
      (resolve_section_measurable measurable (key, lower, input)) =
      (Measure.prod (urnPointer α key.2) law lawFinite).map
        (fun value => copyResolve ((key, lower, input), (hop parent slot key value.1, value.2)))
        (hopResolve_measurable parent slot key lower input) := by
    intro key lower
    show (Measure.prod (pointerLaw key) law lawFinite).map _ _ = _
    rw [Measure.prod_map_left]
    exact Measure.map_comp _ _ _ _ _
  have resolvedLayered : IsLayered (WellOrder.lex WellOrder.nat WellOrder.nat) (nestedRank depth)
      (resolvedBody selection measurable) input table :=
    layered.congr_lower fun key table =>
      (resolvedBody_apply selection measurable _).trans ((chosen key _).trans (copies key table).symm)
  have represented := resolvedLayered.eq_copy probability code injective selection measurable
    (pointerLaws := pointerLaw) (freshLaws := fun _ => law) (fun _ => lawFinite) (fun _ => rfl)
    hopped freshProduct freshFinite fun key lower => resolvedBody_apply selection measurable (key, lower, input)
  refine ⟨_, _, freshFinite, pointersProduct, freshProduct, represented.trans ?_⟩
  unfold nestedTable
  rw [Measure.prod_map_left]
  exact Measure.map_comp _ _ _ _ _

end Representation

end Probability.Measure.Exchangeable.CopyUrn
