module

public import RePPL.Ch.MemScope.Cache

/-!
# Worlds

The source allocates a whole table at `mem`. The cache allocates an identity and
reads cells on demand. A world names the tables allocated so far, each with its
law, and a world's points hold the mathematical tables (`Omega`). A heap's cells
fix some coordinates of those tables, and `overlayWorld` writes them over a
point, so the tables compatible with a heap are the world's prior read through
the overlay (`run`). The one-read law lifts from a table to a world
(`read_world`): reading an unread coordinate through the overlay is the same law
as drawing it from the table's body and storing it in the heap.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.World

open Probability Probability.QuasiBorel

/-- One allocated table: its key and result, the law of each of its cells, and
its product law. -/
structure Entry where
  key : Syntax.Type.Ty
  result : Syntax.Type.Ty
  keyEvidence : Syntax.Core.Key key
  resultEvidence : Syntax.FirstOrder result
  resultData : Cache.Data result
  body : (Meaning.Space.Types.space key).Carrier → (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)).Carrier
  law : (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (.arrow key result))).Carrier
  product : Measure.Pi.IsProduct (Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultEvidence) law)
    fun value => Meaning.FirstOrder.Values.lawMeasure .prob resultEvidence (body (Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder value))

/-- The tables of an entry. -/
noncomputable abbrev Entry.table (entry : Entry) : Space Meaning.Space.Types.randomSource :=
  Meaning.Space.Types.space (.arrow entry.key entry.result)

/-- The tables allocated so far, newest first. An entry's identity is the length
of the world below it. -/
abbrev _root_.RePPL.Ch.MemScope.World := List Entry

/-- A world's points: one mathematical table per allocation. -/
@[reducible] noncomputable def Omega : World → Space Meaning.Space.Types.randomSource
  | [] => Space.terminal Meaning.Space.Types.randomSource
  | entry :: world => Space.product entry.table (Omega world)

/-- The law of a world's tables: independent given what each captured. -/
noncomputable def prior : (world : World) → (SFinite.object (Omega world)).Carrier
  | [] => SFinite.pure _ ()
  | entry :: world => SFinite.product _ _ (SFinite.ofProbability entry.law, prior world)

theorem prior_probability : (world : World) → Measure.Measure.IsProbability (prior world).val
  | [] => by
      have equal : prior [] = SFinite.ofProbability (Probability.pure (Omega []) PUnit.unit) :=
        (SFinite.ofProbability_pure (domain := Omega []) PUnit.unit).symm
      rw [equal]
      exact SFinite.ofProbability_probability _
  | entry :: world =>
      SFinite.product_probability _ _ (SFinite.ofProbability_probability _)
        (prior_probability world)

/-- Binding a probability law to a constant is that constant. -/
theorem bind_constant_of_probability {X Z : Space Meaning.Space.Types.randomSource}
    (law : (SFinite.object X).Carrier) (probability : Measure.Measure.IsProbability law.val)
    (other : (SFinite.object Z).Carrier) : SFinite.bind law (Hom.constant _ _ other) = other := by
  rw [SFinite.bind_const]
  have mass : SFinite.mass X law = Real.ENNReal.one := probability.univ_eq_one
  rw [mass, SFinite.scale_one]

/-! ### The overlay -/

section Overlay

variable (key result : Syntax.Type.Ty)

/-- Read a table through a cell map: a stored cell wins. -/
noncomputable def overlayTable :
    Hom
      (Space.product (Meaning.Space.Types.space (Cache.cellTag key result))
        (Meaning.Space.Types.space (.arrow key result)))
      (Meaning.Space.Types.space (.arrow key result)) :=
  Space.curry (Cache.caseSum
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))
    (Space.second _ _)
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
        (Hom.comp (Space.second _ _) (Space.first _ _)))))

variable {key result}

theorem overlayTable_hit {cellMap : (Meaning.Space.Types.space (Cache.cellTag key result)).Carrier}
    (table : (Meaning.Space.Types.space (.arrow key result)).Carrier)
    {at_ : (Meaning.Space.Types.space key).Carrier}
    {value : (Meaning.Space.Types.space result).Carrier} (hit : cellMap at_ = Sum.inl value) :
    overlayTable key result (cellMap, table) at_ = value :=
  Cache.caseSum_inl hit

theorem overlayTable_miss {cellMap : (Meaning.Space.Types.space (Cache.cellTag key result)).Carrier}
    (table : (Meaning.Space.Types.space (.arrow key result)).Carrier)
    {at_ : (Meaning.Space.Types.space key).Carrier}
    {unit_ : (Meaning.Space.Types.space .unit).Carrier} (miss : cellMap at_ = Sum.inr unit_) :
    overlayTable key result (cellMap, table) at_ = table at_ :=
  Cache.caseSum_inr miss

theorem cell_cases (cellMap : (Meaning.Space.Types.space (Cache.cellTag key result)).Carrier)
    (at_ : (Meaning.Space.Types.space key).Carrier) :
    (∃ value, cellMap at_ = Sum.inl value) ∨ cellMap at_ = Sum.inr () := by
  cases cellMap at_ with
  | inl value => exact Or.inl ⟨value, rfl⟩
  | inr _ => exact Or.inr rfl

/-- Reading through a cell map twice is reading through it once. -/
theorem overlayTable_idem (cellMap : (Meaning.Space.Types.space (Cache.cellTag key result)).Carrier)
    (table : (Meaning.Space.Types.space (.arrow key result)).Carrier) :
    overlayTable key result (cellMap, overlayTable key result (cellMap, table)) =
      overlayTable key result (cellMap, table) := by
  apply Hom.ext
  intro at_
  rcases cell_cases cellMap at_ with ⟨value, hit⟩ | miss
  · rw [overlayTable_hit _ hit, overlayTable_hit _ hit]
  · rw [overlayTable_miss _ miss]

/-- The empty cell map reads a table as itself. -/
theorem overlayTable_allMiss (table : (Meaning.Space.Types.space (.arrow key result)).Carrier) :
    overlayTable key result (Cache.allMiss key result, table) = table :=
  Hom.ext fun _ => overlayTable_miss (unit_ := ()) table rfl

/-- Storing a cell and reading the table is reading the overwritten table. -/
theorem overlayTable_store (equality : KeyEquality (Meaning.Space.Types.space key))
    (cellMap : (Meaning.Space.Types.space (Cache.cellTag key result)).Carrier)
    {at_ : (Meaning.Space.Types.space key).Carrier} (miss : cellMap at_ = Sum.inr ())
    (value : (Meaning.Space.Types.space result).Carrier)
    (table : (Meaning.Space.Types.space (.arrow key result)).Carrier) :
    overlayTable key result (Table.overwrite equality ((cellMap, at_), Sum.inl value), table) =
      overlayTable key result (cellMap, Table.overwrite equality ((table, at_), value)) := by
  apply Hom.ext
  intro other
  by_cases same : other = at_
  · subst same
    rw [overlayTable_hit (value := value) _ (Table.overwrite_same _ _ _ _),
      overlayTable_miss _ miss, Table.overwrite_same]
  · have kept := Table.overwrite_other equality cellMap (Sum.inl value) same
    rcases cell_cases cellMap other with ⟨stored, hit⟩ | away
    · rw [overlayTable_hit (value := stored) _ (kept.trans hit), overlayTable_hit _ hit]
    · rw [overlayTable_miss (unit_ := ()) _ (kept.trans away), overlayTable_miss _ away,
        Table.overwrite_other _ _ _ same]

/-- Storing a cell absorbs reading through the old cells. -/
theorem overlayTable_absorb (equality : KeyEquality (Meaning.Space.Types.space key))
    (cellMap : (Meaning.Space.Types.space (Cache.cellTag key result)).Carrier)
    {at_ : (Meaning.Space.Types.space key).Carrier} (miss : cellMap at_ = Sum.inr ())
    (value : (Meaning.Space.Types.space result).Carrier)
    (table : (Meaning.Space.Types.space (.arrow key result)).Carrier) :
    overlayTable key result
        (cellMap,
          overlayTable key result
            (Table.overwrite equality ((cellMap, at_), Sum.inl value), table)) =
      overlayTable key result
        (Table.overwrite equality ((cellMap, at_), Sum.inl value), table) := by
  apply Hom.ext
  intro other
  rcases cell_cases cellMap other with ⟨stored, hit⟩ | away
  · have different : other ≠ at_ := by
      intro same
      rw [same, miss] at hit
      cases hit
    rw [overlayTable_hit _ hit,
      overlayTable_hit (value := stored) _
        ((Table.overwrite_other equality cellMap (Sum.inl value) different).trans hit)]
  · rw [overlayTable_miss _ away]

end Overlay

/-- Read a world's point through a heap's cells. -/
noncomputable def overlayWorld :
    (world : World) → Hom (Space.product Cache.Heap (Omega world)) (Omega world)
  | [] => Space.second _ _
  | entry :: world =>
      Space.pair
        (Hom.comp (overlayTable entry.key entry.result)
          (Space.pair
            (Hom.comp (Cache.cellsHom entry.key entry.result)
              (Space.pair (Space.first _ _)
                (Hom.constant _ (Meaning.Space.Types.space .nat) world.length)))
            (Hom.comp (Space.first _ _) (Space.second _ _))))
        (Hom.comp (overlayWorld world)
          (Space.productMap (Hom.identity Cache.Heap) (Space.second _ _)))

/-- The overlay at a fixed heap. -/
noncomputable def overlayAt (world : World) (heap : Cache.Heap.Carrier) :
    Hom (Omega world) (Omega world) :=
  Hom.comp (overlayWorld world) (Space.pair (Hom.constant _ Cache.Heap heap) (Hom.identity _))

theorem overlayAt_cons (entry : Entry) (world : World) (heap : Cache.Heap.Carrier)
    (point : (Omega (entry :: world)).Carrier) :
    overlayAt (entry :: world) heap point =
      (overlayTable entry.key entry.result
          (Cache.cells entry.key entry.result heap world.length, point.1),
        overlayAt world heap point.2) :=
  rfl

theorem overlayAt_idem :
    (world : World) →
      (heap : Cache.Heap.Carrier) →
      (point : (Omega world).Carrier) →
      overlayAt world heap (overlayAt world heap point) = overlayAt world heap point
  | [], _, _ => rfl
  | entry :: world, heap, point => by
      rw [overlayAt_cons, overlayAt_cons]
      exact Prod.ext (overlayTable_idem _ _) (overlayAt_idem world heap point.2)

/-! ### Extensions -/

/-- A later world extends an earlier one by new allocations. -/
inductive Ext : World → World → Type where
  | refl (world : World) : Ext world world
  | step {later earlier : World} (entry : Entry) : Ext later earlier → Ext (entry :: later) earlier

/-- Forget the newer tables. -/
noncomputable def Ext.proj :
    {later earlier : World} → Ext later earlier → Hom (Omega later) (Omega earlier)
  | _, _, .refl _ => Hom.identity _
  | _, _, .step _ rest => Hom.comp rest.proj (Space.second _ _)

/-- Extensions compose. -/
def Ext.trans : {third second first : World} → Ext third second → Ext second first → Ext third first
  | _, _, _, .refl _, earlier => earlier
  | _, _, _, .step entry rest, earlier => .step entry (rest.trans earlier)

theorem Ext.proj_trans :
    {third second first : World} →
      (later : Ext third second) →
      (earlier : Ext second first) →
      (point : (Omega third).Carrier) →
      (later.trans earlier).proj point = earlier.proj (later.proj point)
  | _, _, _, .refl _, _, _ => rfl
  | _, _, _, .step _ rest, earlier, point => Ext.proj_trans rest earlier point.2

theorem Ext.length_le : {later earlier : World} → Ext later earlier → earlier.length ≤ later.length
  | _, _, .refl _ => Nat.le_refl _
  | _, _, .step _ rest => Nat.le_succ_of_le rest.length_le

theorem Ext.proj_overlay :
    {later earlier : World} →
      (extension : Ext later earlier) →
      (heap : Cache.Heap.Carrier) →
      (point : (Omega later).Carrier) →
      extension.proj (overlayAt later heap point) = overlayAt earlier heap (extension.proj point)
  | _, _, .refl _, _, _ => rfl
  | _, _, .step _ rest, heap, point => Ext.proj_overlay rest heap point.2

/-! ### States -/

/-- A world and a heap that agree on the next identity, with every later
identity unwritten. -/
structure St where
  world : World
  heap : Cache.Heap.Carrier
  fresh : heap.1 = world.length
  clean : ∀ identity, world.length ≤ identity → heap.2 identity = Cache.junk

/-- A later state extends the world and fixes more cells: reading through the
earlier cells changes nothing the later cells have read. -/
structure Le (earlier later : St) where
  extension : Ext later.world earlier.world
  absorbs : ∀ point : (Omega later.world).Carrier,
    overlayAt earlier.world earlier.heap
        (extension.proj (overlayAt later.world later.heap point)) =
      extension.proj (overlayAt later.world later.heap point)

/-- A state extends itself. -/
noncomputable def Le.refl (state : St) : Le state state where
  extension := .refl _
  absorbs := fun point => overlayAt_idem _ _ point

/-- Extensions of states compose. -/
noncomputable def Le.trans {first second third : St} (earlier : Le first second)
    (later : Le second third) : Le first third where
  extension := later.extension.trans earlier.extension
  absorbs := fun point => by
    rw [Ext.proj_trans]
    have middle := later.absorbs point
    have this := earlier.absorbs (later.extension.proj (overlayAt third.world third.heap point))
    rw [middle] at this
    exact this

/-- A law read through a state: the world's prior, read through the heap. -/
noncomputable def run (state : St) {Z : Space Meaning.Space.Types.randomSource}
    (kernel : Hom (Omega state.world) (SFinite.object Z)) : (SFinite.object Z).Carrier :=
  SFinite.bind (prior state.world) (Hom.comp kernel (overlayAt state.world state.heap))

theorem run_congr (state : St) {Z : Space Meaning.Space.Types.randomSource}
    {first second : Hom (Omega state.world) (SFinite.object Z)}
    (same : ∀ point,
      first (overlayAt state.world state.heap point) =
        second (overlayAt state.world state.heap point)) : run state first = run state second :=
  SFinite.bind_congr rfl same

/-- A constant law through any state is that law. -/
theorem run_constant (state : St) {Z : Space Meaning.Space.Types.randomSource}
    (other : (SFinite.object Z).Carrier) : run state (Hom.constant _ _ other) = other :=
  bind_constant_of_probability _ (prior_probability _) other

/-! ### The one-read law on a world -/

/-- Bind a fixed law under a context. -/
noncomputable def under {X Y Z : Space Meaning.Space.Types.randomSource}
    (law : (SFinite.object Y).Carrier) (kernel : Hom (Space.product X Y) (SFinite.object Z)) :
    Hom X (SFinite.object Z) :=
  SFinite.bindContext (Hom.constant _ _ law) kernel

theorem under_apply {X Y Z : Space Meaning.Space.Types.randomSource}
    (law : (SFinite.object Y).Carrier) (kernel : Hom (Space.product X Y) (SFinite.object Z))
    (point : X.Carrier) :
    under law kernel point =
      SFinite.bind law (Hom.comp kernel (Space.pair (Hom.constant _ X point) (Hom.identity Y))) :=
  (SFinite.bindContext_apply _ _ point).trans (congrArg (SFinite.bind law) (Hom.ext fun _ => rfl))

/-- A product law, bound, is its factors bound in order. -/
theorem bind_product {X Y Z : Space Meaning.Space.Types.randomSource}
    (first : (SFinite.object X).Carrier) (second : (SFinite.object Y).Carrier)
    (kernel : Hom (Space.product X Y) (SFinite.object Z)) :
    SFinite.bind (SFinite.product X Y (first, second)) kernel =
      SFinite.bind first (under second kernel) :=
  SFinite.product_bind first second kernel

/-- Two independent laws bind in either order. -/
theorem bind_swap {X Y Z : Space Meaning.Space.Types.randomSource}
    (first : (SFinite.object X).Carrier) (second : (SFinite.object Y).Carrier)
    (kernel : Hom (Space.product X Y) (SFinite.object Z)) :
    SFinite.bind first (under second kernel) =
      SFinite.bind second (under first (Hom.comp kernel (Space.swap Y X))) :=
  SFinite.bind_comm first second kernel

/-- A store above a world leaves its overlay. -/
theorem overlayAt_store_above (key result : Syntax.Type.Ty)
    (equality : KeyEquality (Meaning.Space.Types.space key)) (heap : Cache.Heap.Carrier)
    (at_ : (Meaning.Space.Types.space key).Carrier)
    (value : (Meaning.Space.Types.space result).Carrier) {identity : Nat} :
    (world : World) →
      world.length ≤ identity →
      (point : (Omega world).Carrier) →
      overlayAt world (Cache.store key result equality heap identity at_ value) point =
        overlayAt world heap point
  | [], _, _ => rfl
  | entry :: world, above, point => by
      rw [overlayAt_cons, overlayAt_cons,
        Cache.cells_store_other key result _ _ equality heap at_ value
          (Nat.ne_of_lt (Nat.lt_of_succ_le above)),
        overlayAt_store_above key result equality heap at_ value world
          (Nat.le_of_succ_le above) point.2]

/-- A table read of a world's point. -/
noncomputable def tableRead {world lower : World} {entry : Entry}
    (extension : Ext world (entry :: lower)) (at_ : (Meaning.Space.Types.space entry.key).Carrier) :
    Hom (Omega world) (Meaning.Space.Types.space entry.result) :=
  Hom.comp (Space.evaluate _ _)
    (Space.pair (Hom.comp (Space.first _ _) extension.proj)
      (Hom.constant _ (Meaning.Space.Types.space entry.key) at_))

/-- The law after storing a value read at one key. -/
noncomputable def storedRun (entry : Entry) (lower : World)
    (equality : KeyEquality (Meaning.Space.Types.space entry.key))
    (at_ : (Meaning.Space.Types.space entry.key).Carrier) (world : World)
    (heap : Cache.Heap.Carrier) {Z : Space Meaning.Space.Types.randomSource}
    (kernel : Hom (Space.product (Omega world) (Meaning.Space.Types.space entry.result))
      (SFinite.object Z)) : Hom (Meaning.Space.Types.space entry.result) (SFinite.object Z) :=
  under (prior world)
    (Hom.comp kernel
      (Space.pair
        (Hom.comp (overlayWorld world)
          (Space.pair
            (Hom.comp (Cache.storeHom entry.key entry.result equality)
              (Space.pair (Hom.constant _ _ ((heap, lower.length), at_)) (Space.first _ _)))
            (Space.second _ _)))
        (Space.first _ _)))

theorem storedRun_apply (entry : Entry) (lower : World)
    (equality : KeyEquality (Meaning.Space.Types.space entry.key))
    (at_ : (Meaning.Space.Types.space entry.key).Carrier) (world : World)
    (heap : Cache.Heap.Carrier) {Z : Space Meaning.Space.Types.randomSource}
    (kernel : Hom (Space.product (Omega world) (Meaning.Space.Types.space entry.result))
      (SFinite.object Z))
    (value : (Meaning.Space.Types.space entry.result).Carrier) :
    storedRun entry lower equality at_ world heap kernel value =
      SFinite.bind (prior world)
        (Hom.comp kernel
          (Space.pair
            (overlayAt world
              (Cache.store entry.key entry.result equality heap lower.length at_ value))
            (Hom.constant _ _ value))) :=
  under_apply _ _ value

/-- **The one-read law on a world.** Reading an unread cell through the overlay
is drawing it from the table's body and storing it. Allocations above the
table commute past the draw. -/
theorem read_world (entry : Entry) (lower : World)
    (equality : KeyEquality (Meaning.Space.Types.space entry.key))
    (at_ : (Meaning.Space.Types.space entry.key).Carrier)
    {Z : Space Meaning.Space.Types.randomSource} :
    {world : World} →
      (extension : Ext world (entry :: lower)) →
      (heap : Cache.Heap.Carrier) →
      Cache.cells entry.key entry.result heap lower.length at_ = Sum.inr () →
      (kernel : Hom (Space.product (Omega world) (Meaning.Space.Types.space entry.result))
        (SFinite.object Z)) →
      SFinite.bind (prior world)
          (Hom.comp kernel
            (Space.pair (overlayAt world heap)
              (Hom.comp (tableRead extension at_) (overlayAt world heap)))) =
        SFinite.bind (SFinite.ofProbability (entry.body at_))
          (storedRun entry lower equality at_ world heap kernel)
  | _, .refl _, heap, miss, kernel => by
      let cellMap := Cache.cells entry.key entry.result heap lower.length
      -- The kernel of the value read and the table, under the lower world's prior.
      let reading : Hom (Space.product (Meaning.Space.Types.space entry.result) entry.table)
          (SFinite.object Z) :=
        under (prior lower)
          (Hom.comp kernel
            (Space.pair
              (Space.pair
                (Hom.comp (overlayTable entry.key entry.result)
                  (Space.pair (Hom.constant _ _ cellMap)
                    (Hom.comp (Space.second _ _) (Space.first _ _))))
                (Hom.comp (overlayAt lower heap) (Space.second _ _)))
              (Hom.comp (Space.first _ _) (Space.first _ _))))
      refine (bind_product _ _ _).trans ?_
      have first_step := Table.read_law entry.keyEvidence entry.resultEvidence entry.law entry.body
        entry.product equality at_ reading
      refine Eq.trans (SFinite.bind_congr rfl fun table => ?_) (first_step.trans ?_)
      · rw [under_apply]
        show _ = reading (table at_, table)
        rw [under_apply]
        refine SFinite.bind_congr rfl fun point => ?_
        show kernel (overlayAt (entry :: lower) heap (table, point),
            overlayAt (entry :: lower) heap (table, point) |>.1 at_) =
          kernel
            ((overlayTable entry.key entry.result (cellMap, table), overlayAt lower heap point),
              table at_)
        rw [overlayAt_cons]
        exact congrArg kernel (Prod.ext rfl (overlayTable_miss (unit_ := ()) table miss))
      · refine (bind_swap _ _ _).trans (SFinite.bind_congr rfl fun value => ?_)
        rw [storedRun_apply, under_apply]
        refine Eq.trans ?_ (bind_product _ _ _).symm
        refine SFinite.bind_congr rfl fun table => ?_
        show reading (value, Table.overwriteAt equality at_ (table, value)) = _
        rw [under_apply, under_apply]
        refine SFinite.bind_congr rfl fun point => ?_
        show kernel
            ((overlayTable entry.key entry.result
                  (cellMap, Table.overwriteAt equality at_ (table, value)),
                overlayAt lower heap point),
              value) =
          kernel
            (overlayAt (entry :: lower)
                (Cache.store entry.key entry.result equality heap lower.length at_
                  value)
                (table, point),
              value)
        rw [overlayAt_cons, Cache.cells_store_same, overlayTable_store equality _ miss,
          overlayAt_store_above entry.key entry.result equality heap at_ value lower
            (Nat.le_refl _) point]
        rfl
  | upper :: later, .step _ rest, heap, miss, kernel => by
      have below : lower.length < later.length := rest.length_le
      let upperCells := Cache.cells upper.key upper.result heap later.length
      let kernelAt : (Meaning.Space.Types.space (.arrow upper.key upper.result)).Carrier →
          Hom (Space.product (Omega later) (Meaning.Space.Types.space entry.result))
            (SFinite.object Z) := fun table =>
              Hom.comp kernel
                (Space.pair
                  (Space.pair
                    (Hom.constant _ _ (overlayTable upper.key upper.result (upperCells, table)))
                    (Space.first _ _))
                  (Space.second _ _))
      let joint : Hom (Space.product upper.table (Meaning.Space.Types.space entry.result))
          (SFinite.object Z) :=
        under (prior later)
          (Hom.comp kernel
            (Space.pair
              (Space.pair
                (Hom.comp (overlayTable upper.key upper.result)
                  (Space.pair (Hom.constant _ _ upperCells)
                    (Hom.comp (Space.first _ _) (Space.first _ _))))
                (Hom.comp (overlayWorld later)
                  (Space.pair
                    (Hom.comp (Cache.storeHom entry.key entry.result equality)
                      (Space.pair (Hom.constant _ _ ((heap, lower.length), at_))
                        (Hom.comp (Space.second _ _) (Space.first _ _))))
                    (Space.second _ _))))
              (Hom.comp (Space.second _ _) (Space.first _ _))))
      refine (bind_product _ _ _).trans ?_
      refine Eq.trans (SFinite.bind_congr rfl fun table => ?_)
        ((bind_swap _ _ joint).trans (SFinite.bind_congr rfl fun value => ?_))
      · rw [under_apply, under_apply]
        refine Eq.trans ?_
          ((read_world entry lower equality at_ rest heap miss (kernelAt table)).trans
            ?_)
        · exact SFinite.bind_congr rfl fun _ => rfl
        · refine SFinite.bind_congr rfl fun value => ?_
          rw [storedRun_apply]
          show _ = joint (table, value)
          rw [under_apply]
          exact SFinite.bind_congr rfl fun _ => rfl
      · rw [under_apply, storedRun_apply]
        refine Eq.trans ?_ (bind_product _ _ _).symm
        refine SFinite.bind_congr rfl fun table => ?_
        show joint (table, value) = _
        rw [under_apply, under_apply]
        refine SFinite.bind_congr rfl fun point => ?_
        show kernel
            ((overlayTable upper.key upper.result (upperCells, table),
                overlayAt later
                  (Cache.store entry.key entry.result equality heap lower.length at_
                    value)
                  point),
              value) =
          kernel
            (overlayAt (upper :: later)
                (Cache.store entry.key entry.result equality heap lower.length at_
                  value)
                (table, point),
              value)
        rw [overlayAt_cons,
          Cache.cells_store_other entry.key entry.result _ _ equality heap at_ value
            (Nat.ne_of_gt below)]

end RePPL.Ch.MemScope.World
