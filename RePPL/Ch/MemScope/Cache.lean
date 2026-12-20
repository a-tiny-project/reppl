module

public import RePPL.Ch.MemScope.Table

/-!
# The lazy cache

The reference state-passing semantics of a memoizing program. A heap holds a
fresh-allocation counter and one dynamically typed cell map per allocation, and
a cache computation is a law on results and heaps at each heap. A value of a
function or thunk type is a cache computation, because a source application of
a memo table is pure in the source and a read here. Every other value is its
source value. No process-wide state exists: a heap belongs to one execution.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Cache

open Probability Probability.QuasiBorel

/-- A dynamically typed value of any Church type. -/
noncomputable abbrev Dyn : Space Meaning.Space.Types.randomSource :=
  Space.sigma Meaning.Space.Types.space

/-- The heap: the next allocation's identity, and each allocation's cell map. -/
noncomputable abbrev Heap : Space Meaning.Space.Types.randomSource :=
  Space.product (Meaning.Space.Types.space .nat)
    (Space.exponential (Meaning.Space.Types.space .nat) Dyn)

/-- The cell type at an unwritten identity, which no cell map has. -/
def junk : Dyn.Carrier := ⟨.unit, ()⟩

/-- The empty heap. -/
noncomputable def emptyHeap : Heap.Carrier := ((0 : Nat), Hom.constant _ _ junk)

/-- A computation of the cache. -/
noncomputable abbrev _root_.RePPL.Ch.MemScope.Cache
    (result : Space Meaning.Space.Types.randomSource) : Space Meaning.Space.Types.randomSource :=
  Space.exponential Heap (SFinite.object (Space.product result Heap))

/-- The cache's value of a Church type. Functions and thunks compute. -/
@[reducible] noncomputable def CV : Syntax.Type.Ty → Space Meaning.Space.Types.randomSource
  | .product left right => Space.product (CV left) (CV right)
  | .arrow argument result => Space.exponential (CV argument) (Cache (CV result))
  | .thunk _ result => Cache (CV result)
  | ty => Meaning.Space.Types.space ty

/-- The cache's environment of a context. -/
@[reducible] noncomputable def CEnv : Syntax.Core.Ctx → Space Meaning.Space.Types.randomSource
  | [] => Space.terminal Meaning.Space.Types.randomSource
  | ty :: context => Space.product (CV ty) (CEnv context)

/-- Typed lookup in a cache environment. -/
noncomputable def clookup :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var context ty →
      Hom (CEnv context) (CV ty)
  | _, _, .head => Space.first _ _
  | _, _, .tail boundVar => Hom.comp (clookup boundVar) (Space.second _ _)

/-- The types whose cache values are their source values, up to pairing. -/
def Data : Syntax.Type.Ty → Prop
  | .product left right => Data left ∧ Data right
  | .arrow _ _ => False
  | .thunk _ _ => False
  | _ => True

/-- A data value of the cache as a source value. -/
noncomputable def toSpace :
    {ty : Syntax.Type.Ty} → Data ty → Hom (CV ty) (Meaning.Space.Types.space ty)
  | .unit, _ => Hom.identity _
  | .bool, _ => Hom.identity _
  | .atom, _ => Hom.identity _
  | .nat, _ => Hom.identity _
  | .real _, _ => Hom.identity _
  | .index _, _ => Hom.identity _
  | .sum _ _, _ => Hom.identity _
  | .tensor _ _, _ => Hom.identity _
  | .data _ _ _, _ => Hom.identity _
  | .product _ _, data => Space.productMap (toSpace data.1) (toSpace data.2)

/-- A source value of a data type as the cache's value. -/
noncomputable def ofSpace :
    {ty : Syntax.Type.Ty} → Data ty → Hom (Meaning.Space.Types.space ty) (CV ty)
  | .unit, _ => Hom.identity _
  | .bool, _ => Hom.identity _
  | .atom, _ => Hom.identity _
  | .nat, _ => Hom.identity _
  | .real _, _ => Hom.identity _
  | .index _, _ => Hom.identity _
  | .sum _ _, _ => Hom.identity _
  | .tensor _ _, _ => Hom.identity _
  | .data _ _ _, _ => Hom.identity _
  | .product _ _, data => Space.productMap (ofSpace data.1) (ofSpace data.2)

theorem toSpace_ofSpace :
    {ty : Syntax.Type.Ty} →
      (data : Data ty) →
      (value : (Meaning.Space.Types.space ty).Carrier) →
      toSpace data (ofSpace data value) = value
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .atom, _, _ => rfl
  | .nat, _, _ => rfl
  | .real _, _, _ => rfl
  | .index _, _, _ => rfl
  | .sum _ _, _, _ => rfl
  | .tensor _ _, _, _ => rfl
  | .data _ _ _, _, _ => rfl
  | .product _ _, data, value =>
      Prod.ext (toSpace_ofSpace data.1 value.1) (toSpace_ofSpace data.2 value.2)

theorem ofSpace_toSpace :
    {ty : Syntax.Type.Ty} →
      (data : Data ty) →
      (value : (CV ty).Carrier) →
      ofSpace data (toSpace data value) = value
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .atom, _, _ => rfl
  | .nat, _, _ => rfl
  | .real _, _, _ => rfl
  | .index _, _, _ => rfl
  | .sum _ _, _, _ => rfl
  | .tensor _ _, _, _ => rfl
  | .data _ _ _, _, _ => rfl
  | .product _ _, data, value =>
      Prod.ext (ofSpace_toSpace data.1 value.1) (ofSpace_toSpace data.2 value.2)

/-- A key's type is data. -/
theorem keyData : {key : Syntax.Type.Ty} → Syntax.Core.Key key → Data key
  | _, .unit => trivial
  | _, .bool => trivial
  | _, .nat => trivial
  | _, .index _ => trivial
  | _, .product left right => ⟨keyData left, keyData right⟩
  | _, .sum _ _ => trivial
  | _, .tensor _ _ => trivial
  | _, .data _ _ => trivial

/-! ### The computation monad -/

variable {P A B : Space Meaning.Space.Types.randomSource}

/-- A pure value leaves the heap alone. -/
noncomputable def cunit (value : Hom P A) : Hom P (Cache A) :=
  Space.curry (Hom.comp (SFinite.unit _) (Space.productMap value (Hom.identity Heap)))

/-- Run a computation, then a continuation that reads its result. -/
noncomputable def cbind (source : Hom P (Cache A)) (next : Hom (Space.product P A) (Cache B)) :
    Hom P (Cache B) :=
  Space.curry (SFinite.bindContext (Space.uncurry source)
    (Hom.comp (Space.evaluate _ _)
      (Space.pair
        (Hom.comp next
          (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
            (Hom.comp (Space.first _ _) (Space.second _ _))))
        (Hom.comp (Space.second _ _) (Space.second _ _)))))

/-- The continuation of `cbind` at one point of the context. -/
noncomputable def ckont (next : Hom (Space.product P A) (Cache B)) (point : P.Carrier) :
    Hom (Space.product A Heap) (SFinite.object (Space.product B Heap)) :=
  Hom.comp (Space.evaluate _ _)
    (Space.pair (Hom.comp next (Space.pair (Hom.constant _ P point) (Space.first _ _)))
      (Space.second _ _))

theorem cbind_apply (source : Hom P (Cache A)) (next : Hom (Space.product P A) (Cache B))
    (point : P.Carrier) (heap : Heap.Carrier) :
    cbind source next point heap = SFinite.bind (source point heap) (ckont next point) := by
  refine (SFinite.bindContext_apply (Space.uncurry source) _ (point, heap)).trans ?_
  exact congrArg (SFinite.bind (source point heap)) (Hom.ext fun _ => rfl)

/-! ### Case analysis in context -/

/-- Eliminate a sum in context. -/
noncomputable def caseSum {X L R Y : Space Meaning.Space.Types.randomSource}
    (scrutinee : Hom X (Space.sum L R)) (left : Hom (Space.product X L) Y)
    (right : Hom (Space.product X R) Y) : Hom X Y :=
  Hom.comp (Space.evaluate _ _)
    (Space.pair
      (Hom.comp
        (Space.copair (Space.curry (Hom.comp left (Space.swap L X)))
          (Space.curry (Hom.comp right (Space.swap R X))))
        scrutinee)
      (Hom.identity X))

theorem caseSum_inl {X L R Y : Space Meaning.Space.Types.randomSource}
    {scrutinee : Hom X (Space.sum L R)} {left : Hom (Space.product X L) Y}
    {right : Hom (Space.product X R) Y} {point : X.Carrier} {value : L.Carrier}
    (same : scrutinee point = Sum.inl value) :
    caseSum scrutinee left right point = left (point, value) := by
  show Space.evaluate _ _
      (Space.copair (Space.curry (Hom.comp left (Space.swap L X)))
          (Space.curry (Hom.comp right (Space.swap R X))) (scrutinee point),
        point) = _
  rw [same]
  rfl

theorem caseSum_inr {X L R Y : Space Meaning.Space.Types.randomSource}
    {scrutinee : Hom X (Space.sum L R)} {left : Hom (Space.product X L) Y}
    {right : Hom (Space.product X R) Y} {point : X.Carrier} {value : R.Carrier}
    (same : scrutinee point = Sum.inr value) :
    caseSum scrutinee left right point = right (point, value) := by
  show Space.evaluate _ _
      (Space.copair (Space.curry (Hom.comp left (Space.swap L X)))
          (Space.curry (Hom.comp right (Space.swap R X))) (scrutinee point),
        point) = _
  rw [same]
  rfl

/-! ### Key equality -/

/-- Equality of a countable key is a morphism. -/
theorem keyEquality {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key) :
    KeyEquality (Meaning.Space.Types.space key) := by
  let carrier := keyEvidence.firstOrder
  let code := (keyEvidence.enumeration Carrier.Base.base).encode
  have injective : Function.Injective code := fun _ _ equal =>
    (keyEvidence.enumeration Carrier.Base.base).encode_injective _ _ equal
  have fibre : ∀ index, carrier.space.Measurable (fun value => code value = index) := by
    intro index
    by_cases found : ∃ value, code value = index
    · obtain ⟨value, same⟩ := found
      have equal : (fun other => code other = index) = Measure.Set.singleton value := by
        apply Measure.Set.ext
        intro other
        exact ⟨fun member => injective (member.trans same.symm), fun member => by
          have other_eq : other = value := member
          rw [other_eq]; exact same⟩
      rw [equal]
      exact carrier.singleton_measurable value
    · have equal : (fun other => code other = index) = Measure.Set.empty := by
        apply Measure.Set.ext
        intro other
        exact ⟨fun member => found ⟨other, member⟩, fun member => member.elim⟩
      rw [equal]
      exact carrier.space.empty
  have diagonal : (Measure.Space.product carrier.space carrier.space).Measurable
      (fun pair : _ × _ => pair.1 = pair.2) := by
    have equal : (fun pair : _ × _ => pair.1 = pair.2) =
        Measure.Set.iUnion (fun index =>
          Measure.Set.product (fun value => code value = index)
            (fun value => code value = index)) := by
      apply Measure.Set.ext
      intro pair
      constructor
      · intro same
        exact ⟨code pair.1, rfl, congrArg code same.symm⟩
      · rintro ⟨_, first, second⟩
        exact injective (first.trans second.symm)
    rw [equal]
    exact (Measure.Space.product carrier.space carrier.space).iUnion fun index =>
      Measure.Space.product_set_measurable _ _ (fibre index) (fibre index)
  have atomicEquality := KeyEquality.ofMeasurableDiagonal Measure.Real.borel carrier.space diagonal
  exact KeyEquality.of_test
    (Hom.comp atomicEquality.decide
      (Space.productMap (Meaning.Space.Comparison.toAtomic carrier)
        (Meaning.Space.Comparison.toAtomic carrier)))
    fun first second =>
      (atomicEquality.decide_iff _ _).trans ⟨fun same => by
          have carried : Meaning.Space.Comparison.ofAtomic carrier
                (Meaning.Space.Comparison.toAtomic carrier first) =
              Meaning.Space.Comparison.ofAtomic carrier
                (Meaning.Space.Comparison.toAtomic carrier second) :=
            congrArg (Meaning.Space.Comparison.ofAtomic carrier) same
          rwa [Meaning.Space.Comparison.ofAtomic_toAtomic, Meaning.Space.Comparison.ofAtomic_toAtomic] at carried,
        fun same => congrArg (Meaning.Space.Comparison.toAtomic carrier) same⟩

/-! ### Cells -/

section Cells

variable (key result : Syntax.Type.Ty)

/-- The tag of a table's cell map. -/
abbrev cellTag : Syntax.Type.Ty := .arrow key (.sum result .unit)

/-- The cell map with nothing read. -/
noncomputable def allMiss : (Meaning.Space.Types.space (cellTag key result)).Carrier :=
  Hom.constant _ _ (Sum.inr ())

open Classical in
/-- Read a dynamic value at a tag, with a fallback at every other tag. -/
noncomputable def project (tag : Syntax.Type.Ty)
    (fallback : (Meaning.Space.Types.space tag).Carrier) :
    Hom Dyn (Meaning.Space.Types.space tag) :=
  Space.sigmaCopair fun ty =>
    if same : ty = tag then cast (by rw [same]) (Hom.identity (Meaning.Space.Types.space tag))
    else Hom.constant _ _ fallback

theorem project_same (tag : Syntax.Type.Ty)
    (fallback value : (Meaning.Space.Types.space tag).Carrier) :
    project tag fallback ⟨tag, value⟩ = value := by
  show (if same : tag = tag then _ else _ : Hom _ _) value = value
  rw [dite_eq_left_of_eq_true (eq_self tag)]
  rfl

theorem project_other (tag : Syntax.Type.Ty) (fallback : (Meaning.Space.Types.space tag).Carrier)
    {other : Syntax.Type.Ty} (value : (Meaning.Space.Types.space other).Carrier)
    (different : other ≠ tag) : project tag fallback ⟨other, value⟩ = fallback := by
  show (if same : other = tag then _ else _ : Hom _ _) value = fallback
  rw [dite_eq_right_of_eq_false (eq_false different)]
  rfl

/-- The cell map an allocation holds in a heap, empty at any other tag. -/
noncomputable def cellsHom :
    Hom (Space.product Heap (Meaning.Space.Types.space .nat))
      (Meaning.Space.Types.space (cellTag key result)) :=
  Hom.comp (project _ (allMiss key result))
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Hom.comp (Space.second _ _) (Space.first _ _)) (Space.second _ _)))

/-- The cell map of one allocation. -/
noncomputable def cells (heap : Heap.Carrier) (identity : Nat) :
    (Meaning.Space.Types.space (cellTag key result)).Carrier :=
  cellsHom key result (heap, identity)

theorem cells_junk {heap : Heap.Carrier} {identity : Nat} (blank : heap.2 identity = junk) :
    cells key result heap identity = allMiss key result := by
  show project (cellTag key result) (allMiss key result) (heap.2 identity) = _
  rw [blank]
  exact project_other _ _ _ (by intro same; cases same)

/-- Write one read value into a heap. -/
noncomputable def storeHom (equality : KeyEquality (Meaning.Space.Types.space key)) :
    Hom
      (Space.product
        (Space.product (Space.product Heap (Meaning.Space.Types.space .nat))
          (Meaning.Space.Types.space key))
        (Meaning.Space.Types.space result))
      Heap :=
  Space.pair
    (Hom.comp (Space.first _ _)
      (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _))))
    (Hom.comp (Table.overwrite (keyEquality .nat))
      (Space.pair
        (Space.pair
          (Hom.comp (Space.second _ _)
            (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _))))
          (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _))))
        (Hom.comp (Space.sigmaMk Meaning.Space.Types.space (cellTag key result))
          (Hom.comp (Table.overwrite equality)
            (Space.pair
              (Space.pair
                (Hom.comp (cellsHom key result) (Hom.comp (Space.first _ _) (Space.first _ _)))
                (Hom.comp (Space.second _ _) (Space.first _ _)))
              (Hom.comp (Space.inl _ _) (Space.second _ _)))))))

/-- Writing a read value into a heap. -/
noncomputable def store (equality : KeyEquality (Meaning.Space.Types.space key))
    (heap : Heap.Carrier) (identity : Nat)
    (at_ : (Meaning.Space.Types.space key).Carrier)
    (value : (Meaning.Space.Types.space result).Carrier) : Heap.Carrier :=
  storeHom key result equality (((heap, identity), at_), value)

theorem store_elsewhere (equality : KeyEquality (Meaning.Space.Types.space key))
    (heap : Heap.Carrier)
    {identity other : Nat} (at_ : (Meaning.Space.Types.space key).Carrier)
    (value : (Meaning.Space.Types.space result).Carrier) (different : other ≠ identity) :
    (store key result equality heap identity at_ value).2 other = heap.2 other :=
  Table.overwrite_other (keyEquality .nat) _ _ different

/-- Writing elsewhere leaves another allocation's cells. -/
theorem cells_store_other (key' result' : Syntax.Type.Ty)
    (equality : KeyEquality (Meaning.Space.Types.space key)) (heap : Heap.Carrier)
    {identity elsewhere : Nat} (at_ : (Meaning.Space.Types.space key).Carrier)
    (value : (Meaning.Space.Types.space result).Carrier) (different : elsewhere ≠ identity) :
    cells key' result' (store key result equality heap identity at_ value) elsewhere =
      cells key' result' heap elsewhere := by
  show project (cellTag key' result') (allMiss key' result')
      ((store key result equality heap identity at_ value).2 elsewhere) =
    project (cellTag key' result') (allMiss key' result') (heap.2 elsewhere)
  rw [store_elsewhere _ _ _ _ _ _ different]

/-- Writing here puts the value into the allocation's own cell map. -/
theorem cells_store_same (equality : KeyEquality (Meaning.Space.Types.space key))
    (heap : Heap.Carrier) (identity : Nat)
    (at_ : (Meaning.Space.Types.space key).Carrier)
    (value : (Meaning.Space.Types.space result).Carrier) :
    cells key result (store key result equality heap identity at_ value) identity =
      Table.overwrite equality ((cells key result heap identity, at_), Sum.inl value) := by
  show project (cellTag key result) (allMiss key result)
      ((store key result equality heap identity at_ value).2 identity) = _
  have written : (store key result equality heap identity at_ value).2 identity =
      ⟨cellTag key result,
        Table.overwrite equality ((cells key result heap identity, at_), Sum.inl value)⟩ :=
    Table.overwrite_same (keyEquality .nat) _ _ _
  rw [written]
  exact project_same _ _ _

end Cells

end RePPL.Ch.MemScope.Cache
