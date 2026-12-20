module

public import RePPL.Ch.MemScope.World

/-!
# The cache relation

A source value is a random variable of the world's tables, and it is related to
a cache value at a state (`V`). A source law at a state is related to a cache
computation when every continuation related at every later state sees one law
(`Comp`). That is a biorthogonal Kripke relation: the continuations quantify over
later allocations and later reads, and no value of a function type need be read
out of the cache. A source-side table is the coordinate of the world, and the
read law is the only fact about it.

`Comp.pure` and `Comp.bind` are the monad's rules. `Comp.sample` runs a law that
no table can reach. `read_related` and `alloc_related` are `mem`'s two rules.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Relation

open Probability Probability.QuasiBorel

/-- A source law and a cache computation, against every related continuation. -/
def Comp {ty : Syntax.Type.Ty}
    (related : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop)
    (state : World.St)
    (source : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space ty)))
    (cached : (Cache (Cache.CV ty)).Carrier) : Prop :=
  ∀ (Z : Space.{0, 0} Meaning.Space.Types.randomSource)
    (kernel : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
      (SFinite.object Z))
    (observer : Hom (Space.product (Cache.CV ty) Cache.Heap) (SFinite.object Z)),
    (∀ (later : World.St) (order : World.Le state later)
        (value : Hom (World.Omega later.world) (Meaning.Space.Types.space ty))
        (image : (Cache.CV ty).Carrier),
        related later value image →
          observer (image, later.heap) =
            World.run later (Hom.comp kernel (Space.pair order.extension.proj value))) →
      World.run state (SFinite.bindContext source kernel) =
        SFinite.bind (cached state.heap) observer

/-- A value no table reaches: fixed wherever the heap's overlay can land. -/
def Fixed {ty : Syntax.Type.Ty} (state : World.St)
    (value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty))
    (image : (Meaning.Space.Types.space ty).Carrier) : Prop :=
  ∀ point, value (World.overlayAt state.world state.heap point) = image

/-- The relation on values. -/
def V :
    (ty : Syntax.Type.Ty) →
      (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop
  | .unit, state, value, image => Fixed state value image
  | .bool, state, value, image => Fixed state value image
  | .atom, state, value, image => Fixed state value image
  | .nat, state, value, image => Fixed state value image
  | .real _, state, value, image => Fixed state value image
  | .index _, state, value, image => Fixed state value image
  | .sum _ _, state, value, image => Fixed state value image
  | .tensor _ _, state, value, image => Fixed state value image
  | .data _ _ _, state, value, image => Fixed state value image
  | .product left right, state, value, image =>
      V left state (Hom.comp (Space.first _ _) value) image.1 ∧
        V right state (Hom.comp (Space.second _ _) value) image.2
  | .arrow argument result, state, value, image =>
      ∀ (later : World.St) (order : World.Le state later)
        (input : Hom (World.Omega later.world) (Meaning.Space.Types.space argument))
        (given : (Cache.CV argument).Carrier),
        V argument later input given →
          Comp (V result) later
            (Hom.comp (SFinite.unit _)
              (Hom.comp (Space.evaluate _ _)
                (Space.pair (Hom.comp value order.extension.proj) input)))
            (image given)
  | .thunk grade result, state, value, image =>
      ∀ (later : World.St) (order : World.Le state later),
        Comp (V result) later
          (Hom.comp (Meaning.Space.Monad.Laws.embed grade _) (Hom.comp value order.extension.proj))
          image

theorem _root_.RePPL.Ch.MemScope.World.Le.trans_proj {first second third : World.St}
    (earlier : World.Le first second) (later : World.Le second third) :
    (earlier.trans later).extension.proj = Hom.comp earlier.extension.proj later.extension.proj :=
  Hom.ext fun point => World.Ext.proj_trans later.extension earlier.extension point

theorem bindContext_unit {P A Z : Space Meaning.Space.Types.randomSource} (value : Hom P A)
    (kernel : Hom (Space.product P A) (SFinite.object Z)) (point : P.Carrier) :
    SFinite.bindContext (Hom.comp (SFinite.unit _) value) kernel point =
      kernel (point, value point) :=
  (SFinite.bindContext_apply _ _ point).trans (SFinite.pure_bind _ _)

theorem bindContext_bindContext {P A B Z : Space Meaning.Space.Types.randomSource}
    (source : Hom P (SFinite.object A)) (body : Hom (Space.product P A) (SFinite.object B))
    (kernel : Hom (Space.product P B) (SFinite.object Z)) (point : P.Carrier) :
    SFinite.bindContext (SFinite.bindContext source body) kernel point =
      SFinite.bindContext source
        (SFinite.bindContext body
          (Hom.comp kernel
            (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _))))
        point := by
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bindContext_apply,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  refine Eq.trans ?_ (SFinite.bindContext_apply body _ (point, value)).symm
  exact SFinite.bind_congr rfl fun _ => rfl

theorem bindContext_shift {P' P A B Z : Space Meaning.Space.Types.randomSource} (proj : Hom P' P)
    (value : Hom P' A) (body : Hom (Space.product P A) (SFinite.object B))
    (kernel : Hom (Space.product P B) (SFinite.object Z)) (point : P'.Carrier) :
    SFinite.bindContext (Hom.comp body (Space.pair proj value))
        (Hom.comp kernel (Space.productMap proj (Hom.identity _))) point =
      SFinite.bindContext body
        (Hom.comp kernel
          (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))
        (proj point, value point) := by
  refine Eq.trans (SFinite.bindContext_apply _ _ _)
    (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
  exact SFinite.bind_congr rfl fun _ => rfl

theorem Comp.congr {ty : Syntax.Type.Ty}
    {related : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop}
    {state : World.St}
    {first second : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space ty))}
    {cached : (Cache (Cache.CV ty)).Carrier} (holds : Comp related state first cached)
    (same : ∀ point, first point = second point) : Comp related state second cached := by
  have equal : first = second := Hom.ext same
  subst equal
  exact holds

theorem Fixed.mono {ty : Syntax.Type.Ty} {state later : World.St} (order : World.Le state later)
    {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)}
    {image : (Meaning.Space.Types.space ty).Carrier} (fixed : Fixed state value image) :
    Fixed later (Hom.comp value order.extension.proj) image := fun point => by
  show value (order.extension.proj (World.overlayAt later.world later.heap point)) = image
  rw [← order.absorbs point]
  exact fixed _

/-- Relatedness persists at every later state. -/
theorem V.mono :
    (ty : Syntax.Type.Ty) →
      {state later : World.St} →
      (order : World.Le state later) →
      {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)} →
      {image : (Cache.CV ty).Carrier} →
      V ty state value image →
      V ty later (Hom.comp value order.extension.proj) image
  | .unit, _, _, order, _, _, held => Fixed.mono order held
  | .bool, _, _, order, _, _, held => Fixed.mono order held
  | .atom, _, _, order, _, _, held => Fixed.mono order held
  | .nat, _, _, order, _, _, held => Fixed.mono order held
  | .real _, _, _, order, _, _, held => Fixed.mono order held
  | .index _, _, _, order, _, _, held => Fixed.mono order held
  | .sum _ _, _, _, order, _, _, held => Fixed.mono order held
  | .tensor _ _, _, _, order, _, _, held => Fixed.mono order held
  | .data _ _ _, _, _, order, _, _, held => Fixed.mono order held
  | .product left right, _, _, order, _, _, held =>
      ⟨V.mono left order held.1, V.mono right order held.2⟩
  | .arrow _ _, _, _, order, value, _, held =>
      fun later next input given related =>
        Comp.congr (held later (order.trans next) input given related) fun point => by
          rw [World.Le.trans_proj order next]
          rfl
  | .thunk _ _, _, _, order, value, _, held =>
      fun later next => Comp.congr (held later (order.trans next)) fun point => by
        rw [World.Le.trans_proj order next]
        rfl

/-- A data value is related exactly when it is fixed at its source value. -/
theorem V.of_data :
    (ty : Syntax.Type.Ty) →
      (data : Cache.Data ty) →
      {state : World.St} →
      {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)} →
      {image : (Cache.CV ty).Carrier} →
      Fixed state value (Cache.toSpace data image) →
      V ty state value image
  | .unit, _, _, _, _, held => held
  | .bool, _, _, _, _, held => held
  | .atom, _, _, _, _, held => held
  | .nat, _, _, _, _, held => held
  | .real _, _, _, _, _, held => held
  | .index _, _, _, _, _, held => held
  | .sum _ _, _, _, _, _, held => held
  | .tensor _ _, _, _, _, _, held => held
  | .data _ _ _, _, _, _, _, held => held
  | .product left right, data, _, _, _, held =>
      ⟨V.of_data left data.1 fun point => congrArg Prod.fst (held point),
        V.of_data right data.2 fun point => congrArg Prod.snd (held point)⟩

theorem V.to_data :
    (ty : Syntax.Type.Ty) →
      (data : Cache.Data ty) →
      {state : World.St} →
      {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)} →
      {image : (Cache.CV ty).Carrier} →
      V ty state value image →
      Fixed state value (Cache.toSpace data image)
  | .unit, _, _, _, _, held => held
  | .bool, _, _, _, _, held => held
  | .atom, _, _, _, _, held => held
  | .nat, _, _, _, _, held => held
  | .real _, _, _, _, _, held => held
  | .index _, _, _, _, _, held => held
  | .sum _ _, _, _, _, _, held => held
  | .tensor _ _, _, _, _, _, held => held
  | .data _ _ _, _, _, _, _, held => held
  | .product left right, data, _, _, _, held =>
      fun point =>
        Prod.ext (V.to_data left data.1 held.1 point) (V.to_data right data.2 held.2 point)

/-- A constant data value is related to its own image. -/
theorem V.constant (ty : Syntax.Type.Ty) (data : Cache.Data ty) (state : World.St)
    (point : (Meaning.Space.Types.space ty).Carrier) :
    V ty state (Hom.constant _ _ point) (Cache.ofSpace data point) :=
  V.of_data ty data fun _ => (Cache.toSpace_ofSpace data point).symm

/-! ### The monad's rules -/

section Monad

variable {ty result : Syntax.Type.Ty}
  {related : (state : World.St) →
    Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
    (Cache.CV ty).Carrier →
    Prop}
  {further : (state : World.St) →
    Hom (World.Omega state.world) (Meaning.Space.Types.space result) →
    (Cache.CV result).Carrier →
    Prop}

/-- The cache's return at one value. -/
noncomputable def cret {A : Space Meaning.Space.Types.randomSource} (value : A.Carrier) :
    (Cache A).Carrier :=
  Cache.cunit (Hom.identity A) value

/-- A related value returned is a related computation. -/
theorem Comp.pure {state : World.St}
    {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)}
    {image : (Cache.CV ty).Carrier} (held : related state value image) :
    Comp related state (Hom.comp (SFinite.unit _) value) (cret image) := by
  intro Z kernel observer hypothesis
  refine Eq.trans ?_ (SFinite.pure_bind _ observer).symm
  refine Eq.trans ?_ (hypothesis state (World.Le.refl state) value image held).symm
  exact World.run_congr state fun point => bindContext_unit value kernel _

/-- Sequencing a law with a continuation at every later related value. -/
theorem Comp.bind {state : World.St}
    {source : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space ty))}
    {cached : (Cache (Cache.CV ty)).Carrier} (first : Comp related state source cached)
    (body : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
      (SFinite.object (Meaning.Space.Types.space result)))
    (next : Hom (Space.product (Cache.CV ty) Cache.Heap)
      (SFinite.object (Space.product (Cache.CV result) Cache.Heap)))
    (nextAt : (Cache.CV ty).Carrier → (Cache (Cache.CV result)).Carrier)
    (nextSame : ∀ image heap, next (image, heap) = nextAt image heap)
    (rest : ∀ (later : World.St) (order : World.Le state later)
      (value : Hom (World.Omega later.world) (Meaning.Space.Types.space ty))
      (image : (Cache.CV ty).Carrier),
      related later value image →
        Comp further later (Hom.comp body (Space.pair order.extension.proj value)) (nextAt image))
    (bound : (Cache (Cache.CV result)).Carrier)
    (boundSame : ∀ heap, bound heap = SFinite.bind (cached heap) next) :
    Comp further state (SFinite.bindContext source body) bound := by
  intro Z kernel observer hypothesis
  let lifted : Hom
      (Space.product (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
        (Meaning.Space.Types.space result))
      (Space.product (World.Omega state.world) (Meaning.Space.Types.space result)) :=
    Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)
  let inner : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
      (SFinite.object Z) := SFinite.bindContext body (Hom.comp kernel lifted)
  let innerObserver : Hom (Space.product (Cache.CV ty) Cache.Heap) (SFinite.object Z) :=
    Hom.comp (SFinite.extend observer) next
  have outer := first Z inner innerObserver fun later order value image held => by
    refine Eq.trans (congrArg (fun law => SFinite.bind law observer) (nextSame image later.heap)) ?_
    refine Eq.trans
      (rest later order value image held Z
        (Hom.comp kernel (Space.productMap order.extension.proj (Hom.identity _))) observer
        (fun later' order' value' image' held' => ?_)).symm
      ?_
    · refine (hypothesis later' (order.trans order') value' image' held').trans ?_
      rw [World.Le.trans_proj order order']
      exact SFinite.bind_congr rfl fun _ => rfl
    · exact World.run_congr later fun point =>
        bindContext_shift order.extension.proj value body kernel _
  refine Eq.trans (World.run_congr state fun point => ?_) (Eq.trans outer ?_)
  · exact bindContext_bindContext source body kernel _
  · rw [boundSame, SFinite.bind_assoc]

end Monad

/-! ### Laws no table reaches -/

/-- A law that does not move across the heap's overlay is drawn by the cache as
it stands, whatever else the world holds. -/
theorem Comp.sample (ty : Syntax.Type.Ty) (data : Cache.Data ty) (state : World.St)
    (source : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space ty)))
    (law : (SFinite.object (Meaning.Space.Types.space ty)).Carrier)
    (cached : (Cache (Cache.CV ty)).Carrier)
    (fixed : ∀ point, source (World.overlayAt state.world state.heap point) = law)
    (same : cached state.heap =
      SFinite.map (Space.pair (Cache.ofSpace data) (Hom.constant _ Cache.Heap state.heap)) law) :
    Comp (V ty) state source cached := by
  intro Z kernel observer hypothesis
  let joint : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
      (SFinite.object Z) :=
    Hom.comp kernel
      (Space.pair (Hom.comp (World.overlayAt state.world state.heap) (Space.first _ _))
        (Space.second _ _))
  rw [same, SFinite.bind_map]
  refine Eq.trans (SFinite.bind_congr rfl fun point => ?_)
    ((World.bind_swap (World.prior state.world) law joint).trans
      (SFinite.bind_congr rfl fun value => ?_))
  · rw [Hom.comp_apply]
    show SFinite.bindContext source kernel (World.overlayAt state.world state.heap point) =
      World.under law joint point
    rw [SFinite.bindContext_apply, fixed, World.under_apply]
    exact SFinite.bind_congr rfl fun _ => rfl
  · rw [World.under_apply]
    refine Eq.trans ?_
      (hypothesis state (World.Le.refl state) (Hom.constant _ _ value) (Cache.ofSpace data value)
        (V.constant ty data state value)).symm
    exact SFinite.bind_congr rfl fun _ => rfl

/-! ### Reading a table -/

section Read

variable (entry : World.Entry) (lower : World)
  (equality : KeyEquality (Meaning.Space.Types.space entry.key))
  (at_ : (Meaning.Space.Types.space entry.key).Carrier)

/-- Storing an unread cell absorbs the overlay it extends. -/
theorem overlay_absorb_store (value : (Meaning.Space.Types.space entry.result).Carrier) :
    {world : World} →
      (extension : World.Ext world (entry :: lower)) →
      (heap : Cache.Heap.Carrier) →
      Cache.cells entry.key entry.result heap lower.length at_ = Sum.inr () →
      (point : (World.Omega world).Carrier) →
      World.overlayAt world heap
          (World.overlayAt world
            (Cache.store entry.key entry.result equality heap lower.length at_ value)
            point) =
        World.overlayAt world
          (Cache.store entry.key entry.result equality heap lower.length at_ value)
          point
  | _, .refl _, heap, miss, point => by
      rw [World.overlayAt_cons, World.overlayAt_cons, Cache.cells_store_same,
        World.overlayAt_store_above entry.key entry.result equality heap at_ value lower
          (Nat.le_refl _) point.2]
      exact Prod.ext (World.overlayTable_absorb equality _ miss value point.1)
        (World.overlayAt_idem _ _ _)
  | upper :: later, .step _ rest, heap, miss, point => by
      have below : lower.length < later.length := rest.length_le
      rw [World.overlayAt_cons, World.overlayAt_cons,
        Cache.cells_store_other entry.key entry.result _ _ equality heap at_ value
          (Nat.ne_of_gt below)]
      exact Prod.ext (World.overlayTable_idem _ _)
        (overlay_absorb_store value rest heap miss point.2)

/-- A state after one more cell is read. -/
noncomputable def _root_.RePPL.Ch.MemScope.World.St.stored (later : World.St)
    (below : lower.length < later.world.length)
    (value : (Meaning.Space.Types.space entry.result).Carrier) : World.St where
  world := later.world
  heap := Cache.store entry.key entry.result equality later.heap lower.length at_ value
  fresh := later.fresh
  clean := fun identity above =>
    (Cache.store_elsewhere entry.key entry.result equality later.heap at_ value
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le below above))).trans
      (later.clean identity above)

/-- The cell a table read returns: the overlay's value there. -/
theorem tableRead_overlay {world : World} (extension : World.Ext world (entry :: lower))
    (heap : Cache.Heap.Carrier) (point : (World.Omega world).Carrier) :
    World.tableRead extension at_ (World.overlayAt world heap point) =
      World.overlayTable entry.key entry.result
        (Cache.cells entry.key entry.result heap lower.length, (extension.proj point).1) at_ := by
  show (extension.proj (World.overlayAt world heap point)).1 at_ = _
  rw [World.Ext.proj_overlay, World.overlayAt_cons]

end Read

/-- **The read rule.** A table handle's read at a related key is related to the
source's application of the table. It returns a stored cell, or draws from the
table's body and stores the value. -/
theorem read_related (entry : World.Entry) (lower : World)
    (equality : KeyEquality (Meaning.Space.Types.space entry.key)) (later : World.St)
    (extension : World.Ext later.world (entry :: lower))
    (input : Hom (World.Omega later.world) (Meaning.Space.Types.space entry.key))
    (given : (Cache.CV entry.key).Carrier) (keyIsData : Cache.Data entry.key)
    (held : V entry.key later input given) (reading : (Cache (Cache.CV entry.result)).Carrier)
    (hit : ∀ value,
      Cache.cells entry.key entry.result later.heap lower.length (Cache.toSpace keyIsData given) =
          Sum.inl value →
        reading later.heap = SFinite.pure _ (Cache.ofSpace entry.resultData value, later.heap))
    (miss : Cache.cells entry.key entry.result later.heap lower.length
          (Cache.toSpace keyIsData given) = Sum.inr () →
      reading later.heap =
        SFinite.map
          (Space.pair (Cache.ofSpace entry.resultData)
            (Hom.comp (Cache.storeHom entry.key entry.result equality)
              (Space.pair
                (Hom.constant _ _ ((later.heap, lower.length), Cache.toSpace keyIsData given))
                (Hom.identity _))))
          (SFinite.ofProbability (entry.body (Cache.toSpace keyIsData given)))) :
    Comp (V entry.result) later
      (Hom.comp (SFinite.unit _)
        (Hom.comp (Space.evaluate _ _)
          (Space.pair (Hom.comp (Space.first _ _) extension.proj) input)))
      reading := by
  intro Z kernel observer hypothesis
  let at_ := Cache.toSpace keyIsData given
  have keyFixed : Fixed later input at_ := V.to_data _ keyIsData held
  have below : lower.length < later.world.length := extension.length_le
  have reduced : World.run later
        (SFinite.bindContext
          (Hom.comp (SFinite.unit _)
            (Hom.comp (Space.evaluate _ _)
              (Space.pair (Hom.comp (Space.first _ _) extension.proj) input)))
          kernel) =
      SFinite.bind (World.prior later.world)
        (Hom.comp kernel
          (Space.pair (World.overlayAt later.world later.heap)
            (Hom.comp (World.tableRead extension at_)
              (World.overlayAt later.world later.heap)))) := by
    refine SFinite.bind_congr rfl fun point => ?_
    rw [Hom.comp_apply]
    refine (bindContext_unit
        (Hom.comp (Space.evaluate _ _)
          (Space.pair (Hom.comp (Space.first _ _) extension.proj) input))
        kernel (World.overlayAt later.world later.heap point)).trans
      ?_
    have atKey : input (World.overlayAt later.world later.heap point) = at_ := keyFixed point
    show kernel (World.overlayAt later.world later.heap point,
        (extension.proj (World.overlayAt later.world later.heap point)).1
          (input (World.overlayAt later.world later.heap point))) =
      kernel (World.overlayAt later.world later.heap point,
        (extension.proj (World.overlayAt later.world later.heap point)).1 at_)
    rw [atKey]
  refine reduced.trans ?_
  rcases World.cell_cases (Cache.cells entry.key entry.result later.heap lower.length) at_ with
    ⟨value, stored⟩ | unread
  · refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law observer) (hit value stored)).symm
    refine Eq.trans ?_ (SFinite.pure_bind _ observer).symm
    refine Eq.trans ?_
      (hypothesis later (World.Le.refl later) (Hom.constant _ _ value)
        (Cache.ofSpace entry.resultData value) (V.constant _ _ _ _)).symm
    refine SFinite.bind_congr rfl fun point => ?_
    exact congrArg (fun read => kernel (World.overlayAt later.world later.heap point, read))
      ((tableRead_overlay entry lower at_ extension later.heap point).trans
        (World.overlayTable_hit _ stored))
  · refine (World.read_world entry lower equality at_ extension later.heap unread
        kernel).trans
      ?_
    refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law observer) (miss unread)).symm
    refine Eq.trans ?_ (SFinite.bind_map _ _ _).symm
    refine SFinite.bind_congr rfl fun value => ?_
    refine (World.storedRun_apply entry lower equality at_ later.world later.heap kernel
        value).trans
      ?_
    let after := World.St.stored entry lower equality at_ later below value
    let order : World.Le later after :=
      { extension := .refl _
        absorbs := fun point =>
          overlay_absorb_store entry lower equality at_ value extension later.heap
            unread point }
    refine Eq.trans ?_
      (hypothesis after order (Hom.constant _ _ value) (Cache.ofSpace entry.resultData value)
        (V.constant _ _ _ _)).symm
    exact SFinite.bind_congr rfl fun _ => rfl

/-! ### Allocating a table -/

/-- The heap after allocating one identity. -/
def bump (heap : Cache.Heap.Carrier) : Cache.Heap.Carrier := (Nat.succ heap.1, heap.2)

theorem overlayAt_bump :
    (world : World) →
      (heap : Cache.Heap.Carrier) →
      (point : (World.Omega world).Carrier) →
      World.overlayAt world (bump heap) point = World.overlayAt world heap point
  | [], _, _ => rfl
  | entry :: world, heap, point => by
      rw [World.overlayAt_cons, World.overlayAt_cons, overlayAt_bump world heap point.2]
      rfl

/-- The state after allocating one table. -/
def _root_.RePPL.Ch.MemScope.World.St.allocated (state : World.St) (entry : World.Entry) :
    World.St where
  world := entry :: state.world
  heap := bump state.heap
  fresh := congrArg Nat.succ state.fresh
  clean := fun identity above => state.clean identity (Nat.le_of_succ_le above)

/-- An allocation only extends the world. -/
noncomputable def _root_.RePPL.Ch.MemScope.World.St.allocatedOrder (state : World.St)
    (entry : World.Entry) : World.Le state (state.allocated entry) where
  extension := .step entry (.refl _)
  absorbs := fun point => by
    show World.overlayAt state.world state.heap
        (World.overlayAt state.world (bump state.heap) point.2) =
      World.overlayAt state.world (bump state.heap) point.2
    rw [overlayAt_bump]
    exact World.overlayAt_idem _ _ _

/-- **The allocation rule.** A source table is a coordinate of the world extended
by its entry, and a handle related there is what the cache returns. -/
theorem alloc_related (state : World.St) (entry : World.Entry)
    (source : Hom (World.Omega state.world)
      (SFinite.object (Meaning.Space.Types.space (.arrow entry.key entry.result))))
    (fixed : ∀ point,
      source (World.overlayAt state.world state.heap point) = SFinite.ofProbability entry.law)
    (handle : (Cache.CV (.arrow entry.key entry.result)).Carrier)
    (handleRelated : ∀ (later : World.St) (extension : World.Ext later.world (entry :: state.world))
      (input : Hom (World.Omega later.world) (Meaning.Space.Types.space entry.key))
      (given : (Cache.CV entry.key).Carrier),
      V entry.key later input given →
        Comp (V entry.result) later
          (Hom.comp (SFinite.unit _)
            (Hom.comp (Space.evaluate _ _)
              (Space.pair (Hom.comp (Space.first _ _) extension.proj) input)))
          (handle given))
    (cached : (Cache (Cache.CV (.arrow entry.key entry.result))).Carrier)
    (same : cached state.heap = SFinite.pure _ (handle, bump state.heap)) :
    Comp (V (.arrow entry.key entry.result)) state source cached := by
  intro Z kernel observer hypothesis
  let after := state.allocated entry
  let order := state.allocatedOrder entry
  have related : V (.arrow entry.key entry.result) after (Space.first _ _)
      handle := fun later next input given held =>
        handleRelated later next.extension input given held
  refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law observer) same).symm
  refine Eq.trans ?_ (SFinite.pure_bind _ observer).symm
  refine Eq.trans ?_ (hypothesis after order (Space.first _ _) handle related).symm
  have blank : Cache.cells entry.key entry.result (bump state.heap) state.world.length =
      Cache.allMiss entry.key entry.result := Cache.cells_junk _ _ (state.clean _ (Nat.le_refl _))
  let joint : Hom (Space.product entry.table (World.Omega state.world)) (SFinite.object Z) :=
    Hom.comp kernel
      (Space.pair (Hom.comp (World.overlayAt state.world state.heap) (Space.second _ _))
        (Space.first _ _))
  refine Eq.trans (SFinite.bind_congr rfl fun point => ?_)
    (Eq.trans
      (World.bind_swap (SFinite.ofProbability entry.law) (World.prior state.world) joint).symm
      (Eq.trans (World.bind_product _ _ joint).symm (SFinite.bind_congr rfl fun point => ?_)))
  · rw [Hom.comp_apply]
    refine (SFinite.bindContext_apply source kernel _).trans ?_
    refine Eq.trans (congrArg (fun law => SFinite.bind law _) (fixed point)) ?_
    refine Eq.trans ?_ (World.under_apply _ _ point).symm
    exact SFinite.bind_congr rfl fun _ => rfl
  · show kernel (World.overlayAt state.world state.heap point.2, point.1) =
      kernel (World.overlayAt state.world (bump state.heap) point.2,
        World.overlayTable entry.key entry.result
          (Cache.cells entry.key entry.result (bump state.heap) state.world.length, point.1))
    rw [blank, World.overlayTable_allMiss, overlayAt_bump]

end RePPL.Ch.MemScope.Relation
