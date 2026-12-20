module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Sound
public import RePPL.Ch.Meaning.Memo.Translate.ReadFamily
public import RePPL.Ch.Meaning.Memo.Recursive.Allocate
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Multi-store single-pass memo translation

A spine of memo allocations (`mem`, `memRec`, and pure bindings) can share one
product store (`StoreTree`) so every table body and the continuation are walked
once instead of once per outer table.

Each table `i` occupies a disjoint leaf `Slot` in the shared `StoreTree` and is
represented in the target context by a store-passing fetch
`FetchS S K_i V_i = (K_i × S) → Thunk .prob (V_i × S)`. Earlier tables appear as
`Hole.reading` entries in the existing typed translation (`TranslatesAtWith none`),
so all table reads, closures, folds, and promoted loops translate in a single pass
without touching `Typed/Sound.lean`.

Soundness proceeds by induction along the spine: each table's fetch only mutates
slots `1..i` (leaving slots `> i` equal in `treeWorld`), so earlier fetches lift
across each newly added conditional table law in one lemma (`square_lift_tail`),
`mem` steps use `Keyed.lazyRead`, and `memRec` steps reuse `Recursive`'s residual
splitting and pinning (`bind_held`, `bind_split`, `bind_pin`).
-/

namespace RePPL.Ch.Meaning.Memo.Translate.Bundle

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding FirstOrder.MemoCache

attribute [local instance] Classical.propDecidable

/-! ### Balanced product stores and slot lenses -/

/-- A binary tree of keyed memo stores carried together as one product type. -/
inductive StoreTree where
  | leaf (key result : Ty)
  | node (left right : StoreTree)

/-- The `Ch` product type realizing a `StoreTree`. -/
def StoreTree.ty : StoreTree → Ty
  | .leaf k r => Store k r
  | .node l r => .product l.ty r.ty

/-- The empty store value for a `StoreTree`. -/
def StoreTree.empty {context : Ctx} : (tree : StoreTree) → Val context tree.ty
  | .leaf _ _ => .listNil
  | .node l r => .pair l.empty r.empty

theorem StoreTree.empty_safe {context : Ctx} (tree : StoreTree) :
    Safe (tree.empty (context := context)) Measure.Set.univ := by
  induction tree with
  | leaf _ _ => exact Safe.listNil
  | node l r ihl ihr => exact Safe.pair ihl ihr

/-- The empty store carrier element for a `StoreTree`. -/
noncomputable def StoreTree.emptyVal : (tree : StoreTree) → (Space.Types.space tree.ty).Carrier
  | .leaf k r => FirstOrder.List.encode (element := .product k r) []
  | .node l r => (l.emptyVal, r.emptyVal)

theorem StoreTree.empty_apply {context : Ctx} (tree : StoreTree)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (tree.empty (context := context)) (tree.empty_safe) input =
      tree.emptyVal := by
  induction tree with
  | leaf k r =>
      exact Safe.Rules.listNil_apply (context := context) (element := .product k r) Safe.listNil input
  | node l r ihl ihr =>
      refine (Safe.Rules.pair_apply _ _ (StoreTree.empty_safe (.node l r)) l.empty_safe r.empty_safe input).trans ?_
      exact Prod.ext ihl ihr

/-- Path to a leaf slot in a `StoreTree`. -/
inductive Slot : StoreTree → Ty → Ty → Type where
  | here {k r : Ty} : Slot (.leaf k r) k r
  | left {l rt : StoreTree} {k r : Ty} (inner : Slot l k r) : Slot (.node l rt) k r
  | right {l rt : StoreTree} {k r : Ty} (inner : Slot rt k r) : Slot (.node l rt) k r

/-- Binary address of a leaf slot. -/
def Slot.path : {tree : StoreTree} → {k r : Ty} → Slot tree k r → List Bool
  | _, _, _, .here => []
  | _, _, _, .left inner => false :: inner.path
  | _, _, _, .right inner => true :: inner.path

/-- Project a leaf store out of a `StoreTree` value. -/
def Slot.get {context : Ctx} : {tree : StoreTree} → {k r : Ty} →
    Slot tree k r → Val context tree.ty → Val context (Store k r)
  | _, _, _, .here, s => s
  | _, _, _, .left inner, s => inner.get (.projectFirst s)
  | _, _, _, .right inner, s => inner.get (.projectSecond s)

/-- Replace a leaf store inside a `StoreTree` value. -/
def Slot.set {context : Ctx} : {tree : StoreTree} → {k r : Ty} →
    Slot tree k r → Val context tree.ty → Val context (Store k r) → Val context tree.ty
  | _, _, _, .here, _, v => v
  | _, _, _, .left inner, s, v => .pair (inner.set (.projectFirst s) v) (.projectSecond s)
  | _, _, _, .right inner, s, v => .pair (.projectFirst s) (inner.set (.projectSecond s) v)

/-- Read a leaf store from a `StoreTree` carrier element. -/
noncomputable def Slot.read : {tree : StoreTree} → {k r : Ty} →
    Slot tree k r → (Space.Types.space tree.ty).Carrier → (Space.Types.space (Store k r)).Carrier
  | _, _, _, .here, s => s
  | _, _, _, .left inner, s => inner.read s.1
  | _, _, _, .right inner, s => inner.read s.2

/-- Write a leaf store into a `StoreTree` carrier element. -/
noncomputable def Slot.write : {tree : StoreTree} → {k r : Ty} →
    Slot tree k r → (Space.Types.space tree.ty).Carrier →
      (Space.Types.space (Store k r)).Carrier → (Space.Types.space tree.ty).Carrier
  | _, _, _, .here, _, v => v
  | _, _, _, .left inner, s, v => (inner.write s.1 v, s.2)
  | _, _, _, .right inner, s, v => (s.1, inner.write s.2 v)

/-- Measurable morphism reading a leaf slot. -/
noncomputable def Slot.readHom : {tree : StoreTree} → {k r : Ty} →
    Slot tree k r → Hom (Space.Types.space tree.ty) (Space.Types.space (Store k r))
  | _, _, _, .here => Hom.identity _
  | _, _, _, .left inner => Hom.comp inner.readHom (Space.first _ _)
  | _, _, _, .right inner => Hom.comp inner.readHom (Space.second _ _)

theorem Slot.readHom_apply {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    (s : (Space.Types.space tree.ty).Carrier) :
    slot.readHom s = slot.read s := by
  induction slot with
  | here => rfl
  | left inner ih => exact ih s.1
  | right inner ih => exact ih s.2

/-- Measurable morphism writing a leaf slot. -/
noncomputable def Slot.writeHom : {tree : StoreTree} → {k r : Ty} →
    Slot tree k r → Hom (Space.product (Space.Types.space tree.ty) (Space.Types.space (Store k r)))
      (Space.Types.space tree.ty)
  | _, _, _, .here => Space.second _ _
  | _, _, _, .left inner =>
      Space.pair (Hom.comp inner.writeHom (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))
        (Hom.comp (Space.second _ _) (Space.first _ _))
  | _, _, _, .right inner =>
      Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
        (Hom.comp inner.writeHom (Space.pair (Hom.comp (Space.second _ _) (Space.first _ _)) (Space.second _ _)))

theorem Slot.writeHom_apply {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    (s : (Space.Types.space tree.ty).Carrier) (v : (Space.Types.space (Store k r)).Carrier) :
    slot.writeHom (s, v) = slot.write s v := by
  induction slot with
  | here => rfl
  | left inner ih => exact Prod.ext (ih s.1 v) rfl
  | right inner ih => exact Prod.ext rfl (ih s.2 v)

theorem Slot.get_safe {context : Ctx} {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    {s : Val context tree.ty} (sSafe : Safe s Measure.Set.univ) :
    Safe (slot.get s) Measure.Set.univ := by
  induction slot with
  | here => exact sSafe
  | left inner ih => exact ih (Safe.projectFirst sSafe)
  | right inner ih => exact ih (Safe.projectSecond sSafe)

theorem Slot.set_safe {context : Ctx} {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    {s : Val context tree.ty} {v : Val context (Store k r)}
    (sSafe : Safe s Measure.Set.univ) (vSafe : Safe v Measure.Set.univ) :
    Safe (slot.set s v) Measure.Set.univ := by
  induction slot with
  | here => exact vSafe
  | left inner ih => exact Safe.pair (ih (Safe.projectFirst sSafe) vSafe) (Safe.projectSecond sSafe)
  | right inner ih => exact Safe.pair (Safe.projectFirst sSafe) (ih (Safe.projectSecond sSafe) vSafe)

theorem Slot.get_apply {context : Ctx} {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    {s : Val context tree.ty} (sSafe : Safe s Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (slot.get s) (slot.get_safe sSafe) input =
      slot.read (Safe.Meaning.meaning s sSafe input) := by
  induction slot with
  | here => rfl
  | left inner ih =>
      refine (ih (Safe.projectFirst sSafe)).trans ?_
      rw [Safe.Rules.projectFirst_apply _ _ sSafe input]
      rfl
  | right inner ih =>
      refine (ih (Safe.projectSecond sSafe)).trans ?_
      rw [Safe.Rules.projectSecond_apply _ _ sSafe input]
      rfl

theorem Slot.set_apply {context : Ctx} {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    {s : Val context tree.ty} {v : Val context (Store k r)}
    (sSafe : Safe s Measure.Set.univ) (vSafe : Safe v Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (slot.set s v) (slot.set_safe sSafe vSafe) input =
      slot.write (Safe.Meaning.meaning s sSafe input) (Safe.Meaning.meaning v vSafe input) := by
  induction slot with
  | here => rfl
  | left inner ih =>
      refine (Safe.Rules.pair_apply _ _ (Slot.set_safe (.left inner) sSafe vSafe)
        (inner.set_safe (Safe.projectFirst sSafe) vSafe) (Safe.projectSecond sSafe) input).trans ?_
      refine Prod.ext ((ih (Safe.projectFirst sSafe) vSafe).trans ?_)
        (Safe.Rules.projectSecond_apply _ _ sSafe input)
      exact congrArg (fun a => inner.write a _) (Safe.Rules.projectFirst_apply _ _ sSafe input)
  | right inner ih =>
      refine (Safe.Rules.pair_apply _ _ (Slot.set_safe (.right inner) sSafe vSafe)
        (Safe.projectFirst sSafe) (inner.set_safe (Safe.projectSecond sSafe) vSafe) input).trans ?_
      refine Prod.ext (Safe.Rules.projectFirst_apply _ _ sSafe input)
        ((ih (Safe.projectSecond sSafe) vSafe).trans ?_)
      exact congrArg (fun a => inner.write a _) (Safe.Rules.projectSecond_apply _ _ sSafe input)

theorem Slot.read_write_same {tree : StoreTree} {k r : Ty} (slot : Slot tree k r)
    (s : (Space.Types.space tree.ty).Carrier) (v : (Space.Types.space (Store k r)).Carrier) :
    slot.read (slot.write s v) = v := by
  induction slot with
  | here => rfl
  | left inner ih => exact ih s.1 v
  | right inner ih => exact ih s.2 v

theorem Slot.read_write_other {tree : StoreTree} {k1 r1 k2 r2 : Ty}
    (slot : Slot tree k1 r1) (other : Slot tree k2 r2) (diff : slot.path ≠ other.path)
    (s : (Space.Types.space tree.ty).Carrier) (v : (Space.Types.space (Store k1 r1)).Carrier) :
    other.read (slot.write s v) = other.read s := by
  induction slot with
  | here =>
      cases other with
      | here => exact absurd rfl diff
  | left inner ih =>
      cases other with
      | left oinner =>
          exact ih oinner (fun h => diff (congrArg (false :: ·) h)) s.1 v
      | right _ => rfl
  | right inner ih =>
      cases other with
      | left _ => rfl
      | right oinner =>
          exact ih oinner (fun h => diff (congrArg (true :: ·) h)) s.2 v

theorem Slot.read_emptyVal {tree : StoreTree} {k r : Ty} (slot : Slot tree k r) :
    slot.read tree.emptyVal = FirstOrder.List.encode (element := .product k r) [] := by
  induction slot with
  | here => rfl
  | left inner ih => exact ih
  | right inner ih => exact ih

/-- Run a store-passing code from `tree.empty` and project its result. -/
def projectTree (tree : StoreTree) {target : Ctx} {ty : Ty} : {grade : Grade} →
    Code (tree.ty :: target) grade (.product ty tree.ty) → Code target grade ty :=
  fun {_} code => projectFrom tree.empty code

theorem projectTree_safe (tree : StoreTree) {target : Ctx} {grade : Grade} {ty : Ty}
    {out : Code (tree.ty :: target) grade (.product ty tree.ty)} (outSafe : Safe out Measure.Set.univ) :
    Safe (projectTree tree out) Measure.Set.univ :=
  Sound.projectFrom_safe tree.empty_safe outSafe

theorem projectTree_embed (tree : StoreTree) {target : Ctx} {grade : Grade} {ty : Ty}
    (out : Code (tree.ty :: target) grade (.product ty tree.ty))
    (outSafe : Safe out Measure.Set.univ) (safe : Safe (projectTree tree out) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space ty)
        (Safe.Meaning.meaning (projectTree tree out) safe input) =
      SFinite.bind
        (Space.Monad.Laws.embed grade (Space.Types.space (.product ty tree.ty))
          (Safe.Meaning.meaning out outSafe (tree.emptyVal, input)))
        (Hom.comp (SFinite.unit _) (Space.first _ _)) := by
  refine (Sound.projectFrom_embed tree.empty_safe outSafe safe input).trans ?_
  rw [tree.empty_apply]

/-! ### Worlds on a shared `StoreTree` -/

/-- Stores where active slots grow by cache extension and inactive slots stay unchanged. -/
def treeWorld (tree : StoreTree) (active : List (List Bool)) :
    Simulate.World (Sound.StoreSpace tree.ty) where
  le earlier later :=
    ∀ {k r : Ty} (slot : Slot tree k r),
      if slot.path ∈ active then
        Keyed.cacheExtends (Recursive.entries (slot.read earlier)) (Recursive.entries (slot.read later))
      else
        slot.read later = slot.read earlier
  refl s _ _ slot := by
    split
    · exact Keyed.cacheExtends_refl _
    · rfl
  trans h1 h2 _ _ slot := by
    have a := h1 slot
    have b := h2 slot
    split at a
    · rename_i mem
      simp only [mem, ↓reduceIte] at b ⊢
      exact Keyed.cacheExtends_trans a b
    · rename_i notMem
      simp only [notMem, ↓reduceIte] at b ⊢
      exact b.trans a

/-- World during a `memRec` body at `bound`: slot `p0` grows only below `bound`,
earlier `active` slots grow by extension, and later slots stay unchanged. -/
def treeBelowWorld (tree : StoreTree) (active : List (List Bool)) {k0 r0 rankTy : Ty}
    (p0 : Slot tree k0 r0) (keyed : Key k0) (order : RankType rankTy) (rank : Val [k0] rankTy)
    (bound : (Space.Types.space k0).Carrier) :
    Simulate.World (Sound.StoreSpace tree.ty) where
  le earlier later :=
    (Recursive.belowWorld keyed order rank bound).le (p0.read earlier) (p0.read later) ∧
    ∀ {k r : Ty} (slot : Slot tree k r),
      slot.path ≠ p0.path →
      if slot.path ∈ active then
        Keyed.cacheExtends (Recursive.entries (slot.read earlier)) (Recursive.entries (slot.read later))
      else
        slot.read later = slot.read earlier
  refl s := ⟨(Recursive.belowWorld keyed order rank bound).refl _, fun slot _ => by
    split
    · exact Keyed.cacheExtends_refl _
    · rfl⟩
  trans h1 h2 := ⟨(Recursive.belowWorld keyed order rank bound).trans h1.1 h2.1, fun slot ne => by
    have a := h1.2 slot ne
    have b := h2.2 slot ne
    split at a
    · rename_i mem
      simp only [mem, ↓reduceIte] at b ⊢
      exact Keyed.cacheExtends_trans a b
    · rename_i notMem
      simp only [notMem, ↓reduceIte] at b ⊢
      exact b.trans a⟩

/-- World for a `memRec` fetch at `bound`: slot `p0` grows at keys ranked at most
`bound`, earlier `active` slots grow by extension, and later slots stay unchanged. -/
def treeAtMostWorld (tree : StoreTree) (active : List (List Bool)) {k0 r0 rankTy : Ty}
    (p0 : Slot tree k0 r0) (keyed : Key k0) (order : RankType rankTy) (rank : Val [k0] rankTy)
    (bound : (Space.Types.space k0).Carrier) :
    Simulate.World (Sound.StoreSpace tree.ty) where
  le earlier later :=
    (Recursive.atMostWorld keyed order rank bound).le (p0.read earlier) (p0.read later) ∧
    ∀ {k r : Ty} (slot : Slot tree k r),
      slot.path ≠ p0.path →
      if slot.path ∈ active then
        Keyed.cacheExtends (Recursive.entries (slot.read earlier)) (Recursive.entries (slot.read later))
      else
        slot.read later = slot.read earlier
  refl s := ⟨(Recursive.atMostWorld keyed order rank bound).refl _, fun slot _ => by
    split
    · exact Keyed.cacheExtends_refl _
    · rfl⟩
  trans h1 h2 := ⟨(Recursive.atMostWorld keyed order rank bound).trans h1.1 h2.1, fun slot ne => by
    have a := h1.2 slot ne
    have b := h2.2 slot ne
    split at a
    · rename_i mem
      simp only [mem, ↓reduceIte] at b ⊢
      exact Keyed.cacheExtends_trans a b
    · rename_i notMem
      simp only [notMem, ↓reduceIte] at b ⊢
      exact b.trans a⟩

theorem Slot.eq_of_path {tree : StoreTree} {k1 r1 k2 r2 : Ty}
    (p : Slot tree k1 r1) (q : Slot tree k2 r2) (h : p.path = q.path)
    (s1 s2 : (Space.Types.space tree.ty).Carrier)
    (P : {k r : Ty} → (Space.Types.space (Store k r)).Carrier →
      (Space.Types.space (Store k r)).Carrier → Prop) :
    P (p.read s1) (p.read s2) → P (q.read s1) (q.read s2) := by
  induction p with
  | here =>
      cases q with
      | here => exact id
  | left inner ih =>
      cases q with
      | left qinner => exact ih qinner (List.cons.inj h).2 s1.1 s2.1
      | right _ => cases h
  | right inner ih =>
      cases q with
      | left _ => cases h
      | right qinner => exact ih qinner (List.cons.inj h).2 s1.2 s2.2

theorem treeWorld_le_cons {tree : StoreTree} {active : List (List Bool)} {k0 r0 : Ty}
    (p0 : Slot tree k0 r0) {s1 s2 : (Space.Types.space tree.ty).Carrier}
    (h : (treeWorld tree active).le s1 s2) :
    (treeWorld tree (p0.path :: active)).le s1 s2 := by
  intro k r slot
  have hs := h slot
  by_cases mem : slot.path ∈ active
  · have mem' : slot.path ∈ p0.path :: active := List.mem_cons_of_mem _ mem
    simp only [mem, ↓reduceIte] at hs
    simp only [mem', ↓reduceIte]
    exact hs
  · simp only [mem, ↓reduceIte] at hs
    by_cases eq : slot.path = p0.path
    · have mem' : slot.path ∈ p0.path :: active := eq ▸ List.mem_cons_self
      simp only [mem', ↓reduceIte]
      rw [hs]
      exact Keyed.cacheExtends_refl _
    · have notMem' : slot.path ∉ p0.path :: active := by
        intro hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · exact eq hhead
        · exact mem htail
      simp only [notMem', ↓reduceIte]
      exact hs

theorem treeWorld_le_below {tree : StoreTree} {active : List (List Bool)} {k0 r0 rankTy : Ty}
    (p0 : Slot tree k0 r0) (fresh : p0.path ∉ active)
    (keyed : Key k0) (order : RankType rankTy) (rank : Val [k0] rankTy)
    (bound : (Space.Types.space k0).Carrier) {s1 s2 : (Space.Types.space tree.ty).Carrier}
    (h : (treeWorld tree active).le s1 s2) :
    (treeBelowWorld tree active p0 keyed order rank bound).le s1 s2 := by
  refine ⟨?_, fun slot _ => h slot⟩
  have h0 := h p0
  simp only [fresh, ↓reduceIte] at h0
  rw [h0]
  exact (Recursive.belowWorld keyed order rank bound).refl _

theorem treeAtMost_le_below {tree : StoreTree} {active : List (List Bool)} {k0 r0 rankTy : Ty}
    (p0 : Slot tree k0 r0) (keyed : Key k0) (order : RankType rankTy) (rank : Val [k0] rankTy)
    {lower upper : (Space.Types.space k0).Carrier}
    (less : (order.order Carrier.Base.base).lt
      (Recursive.rankOf rank (Recursive.keyPoint keyed lower))
      (Recursive.rankOf rank (Recursive.keyPoint keyed upper)))
    {s1 s2 : (Space.Types.space tree.ty).Carrier}
    (h : (treeAtMostWorld tree active p0 keyed order rank lower).le s1 s2) :
    (treeBelowWorld tree active p0 keyed order rank upper).le s1 s2 :=
  ⟨Recursive.belowWorld_of_atMost keyed order rank less h.1, h.2⟩

theorem treeAtMost_le_cons {tree : StoreTree} {active : List (List Bool)} {k0 r0 rankTy : Ty}
    (p0 : Slot tree k0 r0) (keyed : Key k0) (order : RankType rankTy) (rank : Val [k0] rankTy)
    (bound : (Space.Types.space k0).Carrier) {s1 s2 : (Space.Types.space tree.ty).Carrier}
    (h : (treeAtMostWorld tree active p0 keyed order rank bound).le s1 s2) :
    (treeWorld tree (p0.path :: active)).le s1 s2 := by
  intro k r slot
  by_cases eq : slot.path = p0.path
  · have mem' : slot.path ∈ p0.path :: active := eq ▸ List.mem_cons_self
    simp only [mem', ↓reduceIte]
    exact Slot.eq_of_path p0 slot eq.symm s1 s2
      (fun a b => Keyed.cacheExtends (Recursive.entries a) (Recursive.entries b)) h.1.1
  · have hs := h.2 slot eq
    by_cases mem : slot.path ∈ active
    · have mem' : slot.path ∈ p0.path :: active := List.mem_cons_of_mem _ mem
      simp only [mem, ↓reduceIte] at hs
      simp only [mem', ↓reduceIte]
      exact hs
    · have notMem' : slot.path ∉ p0.path :: active := by
        intro hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · exact eq hhead
        · exact mem htail
      simp only [mem, ↓reduceIte] at hs
      simp only [notMem', ↓reduceIte]
      exact hs

theorem treeWorld_append_mem {tree : StoreTree} {active : List (List Bool)} {k0 r0 : Ty}
    (p0 : Slot tree k0 r0) (fresh : p0.path ∉ active)
    {s1 s2 : (Space.Types.space tree.ty).Carrier}
    (h : (treeWorld tree active).le s1 s2)
    (point : (Space.Types.space k0).Carrier) (val : (Space.Types.space r0).Carrier) :
    (treeWorld tree (p0.path :: active)).le s1
      (p0.write s2 (Recursive.appendStore (p0.read s2) point val)) := by
  intro k r slot
  by_cases eq : slot.path = p0.path
  · have mem' : slot.path ∈ p0.path :: active := eq ▸ List.mem_cons_self
    simp only [mem', ↓reduceIte]
    have h0 := h p0
    simp only [fresh, ↓reduceIte] at h0
    have grown : Keyed.cacheExtends (Recursive.entries (p0.read s1))
        (Recursive.entries (p0.read (p0.write s2 (Recursive.appendStore (p0.read s2) point val)))) := by
      rw [p0.read_write_same, h0]
      unfold Recursive.appendStore
      rw [Recursive.entries_encode]
      exact Keyed.cacheExtends_append _ _ _
    exact Slot.eq_of_path p0 slot eq.symm s1 _
      (fun a b => Keyed.cacheExtends (Recursive.entries a) (Recursive.entries b)) grown
  · have hs := h slot
    rw [p0.read_write_other slot (Ne.symm eq)]
    by_cases mem : slot.path ∈ active
    · have mem' : slot.path ∈ p0.path :: active := List.mem_cons_of_mem _ mem
      simp only [mem, ↓reduceIte] at hs
      simp only [mem', ↓reduceIte]
      exact hs
    · have notMem' : slot.path ∉ p0.path :: active := by
        intro hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · exact eq hhead
        · exact mem htail
      simp only [mem, ↓reduceIte] at hs
      simp only [notMem', ↓reduceIte]
      exact hs

theorem treeBelow_append_rec {tree : StoreTree} {active : List (List Bool)} {k0 r0 rankTy : Ty}
    (p0 : Slot tree k0 r0) (keyed : Key k0) (order : RankType rankTy) (rank : Val [k0] rankTy)
    (bound : (Space.Types.space k0).Carrier)
    {s1 s2 : (Space.Types.space tree.ty).Carrier}
    (h : (treeBelowWorld tree active p0 keyed order rank bound).le s1 s2)
    (val : (Space.Types.space r0).Carrier) :
    (treeAtMostWorld tree active p0 keyed order rank bound).le s1
      (p0.write s2 (Recursive.appendStore (p0.read s2) bound val)) := by
  refine ⟨?_, fun slot ne => ?_⟩
  · rw [p0.read_write_same]
    exact Recursive.atMost_append keyed order rank h.1 val
  · rw [p0.read_write_other slot (Ne.symm ne)]
    exact h.2 slot ne

/-! ### Generic store-parameterized fetch combinators -/

/-- State passed into any table fetch sharing store `store`. -/
abbrev FetchStateS (store key : Ty) : Ty := .product key store

/-- Outer fetch type for a table sharing store `store`. -/
abbrev FetchS (store key result : Ty) : Ty :=
  Evaluation.Arrow store .reads key result

/-- Masked recursive fetch type sharing store `store`. -/
abbrev MaskedFetchS (store key result : Ty) : Ty :=
  Evaluation.Arrow store .reads key (.sum .unit result)

/-- `rankFix` recursive handle type sharing store `store`. -/
abbrev AgainS (store key result : Ty) : Ty :=
  .arrow (FetchStateS store key) (.thunk .prob (.sum .unit (.product result store)))

/-- Key rank lifted to `(key, store)`. -/
def fetchRankS (store : Ty) {key rankTy : Ty} (rank : Val [key] rankTy) :
    Val [FetchStateS store key] rankTy := Recursive.rankAt rank (ch% state ⊢ state.1)

theorem fetchRankS_safe (store : Ty) {key rankTy : Ty} (rank : Val [key] rankTy)
    (rankSafe : Safe rank Measure.Set.univ) :
    Safe (fetchRankS store rank) Measure.Set.univ :=
  Recursive.rankAt_safe rank rankSafe (Safe.projectFirst (Safe.var _))

theorem fetchRankS_apply (store : Ty) {key rankTy : Ty} (rank : Val [key] rankTy)
    (rankSafe : Safe rank Measure.Set.univ)
    (state : (Space.Types.space (FetchStateS store key)).Carrier) :
    Safe.Meaning.meaning (fetchRankS store rank) (fetchRankS_safe store rank rankSafe) (state, ()) =
      Safe.Meaning.meaning rank rankSafe (state.1, ()) :=
  let headVar : Var [FetchStateS store key] (FetchStateS store key) := .head
  let headSafe := Safe.var headVar
  (Recursive.rankAt_apply rank rankSafe (Safe.projectFirst headSafe) (state, ())).trans
    (congrArg (fun k => Safe.Meaning.meaning rank rankSafe (k, ()))
      ((Safe.Rules.projectFirst_apply _ _ headSafe (state, ())).trans
        (congrArg Prod.fst (Safe.Values.var_apply headVar headSafe (state, ())))))

/-- Adapt a `rankFix` handle over shared store `store` into a `MaskedFetchS`. -/
def maskedFetchS {context : Ctx} {store key result : Ty} (again : Var context (AgainS store key result)) :
    Val context (MaskedFetchS store key result) :=
  maskedReader (store := store) (state := key) (answer := result) (.var again)

theorem maskedFetchSBody_safe {context : Ctx} {store key result : Ty}
    (again : Var context (AgainS store key result)) :
    Safe (Phrase.bind (.force (.app (.var (.tail again)) (.var .head)))
      (.sumCases (.var .head)
        (.ret (.pair (.inl .unit) (.projectSecond (.var (.tail (.tail .head))))))
        (.ret (.pair (.inr (.projectFirst (.var .head))) (.projectSecond (.var .head))))) :
      Code (FetchStateS store key :: context) .prob
        (.product (.sum .unit result) store)) Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _
    (Safe.force (Safe.app (Safe.var _) (Safe.var _)))
    (Sound.sumCases_safe (Safe.var _)
      (Safe.ret (Safe.pair (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _))))
      (Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _)))
        (Safe.projectSecond (Safe.var _)))))

theorem maskedFetchS_safe {context : Ctx} {store key result : Ty}
    (again : Var context (AgainS store key result)) :
    Safe (maskedFetchS again) Measure.Set.univ :=
  Safe.lam (Safe.thunk (maskedFetchSBody_safe again))

/-- Showing a fetched `(result, store)` pair as `(Sum.inr result, store)`. -/
noncomputable def shownS (store result : Ty) :
    Hom (Space.Types.space (.product result store))
      (SFinite.object (Space.Types.space (.product (.sum .unit result) store))) :=
  Hom.comp (SFinite.unit _)
    (Space.pair (Hom.comp (Space.inr _ _) (Space.first _ _)) (Space.second _ _))

theorem shownS_apply (store result : Ty) (outcome : (Space.Types.space (.product result store)).Carrier) :
    shownS store result outcome =
      SFinite.pure _ ((Sum.inr outcome.1, outcome.2) :
        (Space.Types.space (.product (.sum .unit result) store)).Carrier) :=
  rfl

theorem maskedFetchS_inr {context : Ctx} {store key result : Ty}
    (again : Var context (AgainS store key result))
    (input : (Space.Types.environment context).Carrier)
    (argument : (Space.Types.space (FetchStateS store key)).Carrier)
    (law : (Space.Monad.laws .prob (Space.Types.space (.product result store))).Carrier)
    (answered :
      (show Hom (Space.Types.space (FetchStateS store key))
          (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product result store)))) from
        Space.Types.lookup again input) argument =
      Space.Ranking.wrapResult .prob (.product result store) law) :
    Space.Monad.Laws.embed .prob _
      ((show Hom (Space.Types.space (FetchStateS store key))
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) store))) from
        Safe.Meaning.meaning (maskedFetchS again) (maskedFetchS_safe again) input) argument) =
      SFinite.bind (Space.Monad.Laws.embed .prob _ law) (shownS store result) := by
  have callSafe : Safe (Phrase.force (.app (.var (.tail again)) (.var .head)) :
      Code (FetchStateS store key :: context) .prob _) Measure.Set.univ :=
    Safe.force (Safe.app (Safe.var _) (Safe.var _))
  have leftPairSafe : Safe (Phrase.pair (.inl (right := result) .unit)
      (.projectSecond (.var (.tail (.tail .head)))) :
      Val (.unit :: .sum .unit (.product result store) :: FetchStateS store key :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _))
  have rightPairSafe : Safe (Phrase.pair (.inr (left := .unit) (.projectFirst (.var .head)))
      (.projectSecond (.var .head)) :
      Val (.product result store :: .sum .unit (.product result store) :: FetchStateS store key :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))
  have casesSafe := Sound.sumCases_safe (Safe.var (.head :
      Var (.sum .unit (.product result store) :: FetchStateS store key :: context) _))
    (Safe.ret leftPairSafe) (Safe.ret rightPairSafe)
  have atArg :
      (show Hom (Space.Types.space (FetchStateS store key))
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) store))) from
        Safe.Meaning.meaning (maskedFetchS again) (maskedFetchS_safe again) input) argument =
      Safe.Meaning.meaning _ (maskedFetchSBody_safe again) (argument, input) :=
    (Safe.Values.lam_apply _ (maskedFetchS_safe again) (Safe.thunk (maskedFetchSBody_safe again))
        input argument).trans
      (Safe.Values.thunk_apply _ _ (maskedFetchSBody_safe again) (argument, input))
  rw [atArg]
  refine (Safe.Meaning.bind_embed_everywhere _ _ (maskedFetchSBody_safe again) callSafe casesSafe
    (argument, input)).trans ?_
  have callEq : Safe.Meaning.meaning _ callSafe (argument, input) =
      Space.Ranking.wrapResult .prob (.product result store) law := by
    rw [Safe.Values.force_apply _ callSafe (Safe.app (Safe.var _) (Safe.var _)),
      Safe.Values.app_apply _ _ (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    exact answered
  rw [callEq]
  show SFinite.bind (SFinite.ofProbability (Probability.map (Space.inr _ _) law)) _ = _
  rw [SFinite.ofProbability_map, SFinite.bind_map]
  refine SFinite.bind_congr rfl fun outcome => ?_
  show Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning _ casesSafe
        ((Sum.inr outcome : (Space.Types.space (.sum .unit (.product result store))).Carrier), argument, input)) = _
  rw [Safe.Meaning.sumCases_everywhere _ _ _ casesSafe (Safe.var _) (Safe.ret leftPairSafe)
      (Safe.ret rightPairSafe),
    Space.Operations.sumCases_apply, Safe.Values.var_apply]
  show Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning _ (Safe.ret rightPairSafe) (outcome,
        (Sum.inr outcome : (Space.Types.space (.sum .unit (.product result store))).Carrier), argument, input)) = _
  rw [Sound.ret_embed _ (Safe.ret rightPairSafe) rightPairSafe,
    Safe.Rules.pair_apply _ _ rightPairSafe (Safe.inr (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)),
    Safe.Rules.inr_apply _ _ (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  rfl

theorem maskedFetchS_inl {context : Ctx} {store key result : Ty}
    (again : Var context (AgainS store key result))
    (input : (Space.Types.environment context).Carrier)
    (argument : (Space.Types.space (FetchStateS store key)).Carrier)
    (blank :
      (show Hom (Space.Types.space (FetchStateS store key))
          (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product result store)))) from
        Space.Types.lookup again input) argument =
      Space.Ranking.blankLaw .prob (.product result store)) :
    Space.Monad.Laws.embed .prob _
      ((show Hom (Space.Types.space (FetchStateS store key))
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) store))) from
        Safe.Meaning.meaning (maskedFetchS again) (maskedFetchS_safe again) input) argument) =
      SFinite.pure _ ((Sum.inl (), argument.2) :
        (Space.Types.space (.product (.sum .unit result) store)).Carrier) := by
  have callSafe : Safe (Phrase.force (.app (.var (.tail again)) (.var .head)) :
      Code (FetchStateS store key :: context) .prob _) Measure.Set.univ :=
    Safe.force (Safe.app (Safe.var _) (Safe.var _))
  have leftPairSafe : Safe (Phrase.pair (.inl (right := result) .unit)
      (.projectSecond (.var (.tail (.tail .head)))) :
      Val (.unit :: .sum .unit (.product result store) :: FetchStateS store key :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _))
  have rightPairSafe : Safe (Phrase.pair (.inr (left := .unit) (.projectFirst (.var .head)))
      (.projectSecond (.var .head)) :
      Val (.product result store :: .sum .unit (.product result store) :: FetchStateS store key :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))
  have casesSafe := Sound.sumCases_safe (Safe.var (.head :
      Var (.sum .unit (.product result store) :: FetchStateS store key :: context) _))
    (Safe.ret leftPairSafe) (Safe.ret rightPairSafe)
  have atArg :
      (show Hom (Space.Types.space (FetchStateS store key))
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) store))) from
        Safe.Meaning.meaning (maskedFetchS again) (maskedFetchS_safe again) input) argument =
      Safe.Meaning.meaning _ (maskedFetchSBody_safe again) (argument, input) :=
    (Safe.Values.lam_apply _ (maskedFetchS_safe again) (Safe.thunk (maskedFetchSBody_safe again))
        input argument).trans
      (Safe.Values.thunk_apply _ _ (maskedFetchSBody_safe again) (argument, input))
  rw [atArg]
  refine (Safe.Meaning.bind_embed_everywhere _ _ (maskedFetchSBody_safe again) callSafe casesSafe
    (argument, input)).trans ?_
  have callEq : Safe.Meaning.meaning _ callSafe (argument, input) =
      Space.Ranking.blankLaw .prob (.product result store) := by
    rw [Safe.Values.force_apply _ callSafe (Safe.app (Safe.var _) (Safe.var _)),
      Safe.Values.app_apply _ _ (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    exact blank
  rw [callEq]
  have pureEq : SFinite.ofProbability (Probability.pure
      (Space.Types.space (.sum .unit (.product result store)))
      (Sum.inl () : (Space.Types.space (.sum .unit (.product result store))).Carrier)) =
      SFinite.pure (Space.Types.space (.sum .unit (.product result store)))
        (Sum.inl () : (Space.Types.space (.sum .unit (.product result store))).Carrier) :=
    SFinite.ofProbability_pure _
  refine (congrArg (fun law => SFinite.bind law _) pureEq).trans ?_
  refine (SFinite.pure_bind
    (domain := Space.Types.space (.sum .unit (.product result store)))
    (point := (Sum.inl () : (Space.Types.space (.sum .unit (.product result store))).Carrier)) _).trans ?_
  show Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning _ casesSafe
        ((Sum.inl () : (Space.Types.space (.sum .unit (.product result store))).Carrier), argument, input)) = _
  rw [Safe.Meaning.sumCases_everywhere _ _ _ casesSafe (Safe.var _) (Safe.ret leftPairSafe)
      (Safe.ret rightPairSafe),
    Space.Operations.sumCases_apply, Safe.Values.var_apply]
  show Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning _ (Safe.ret leftPairSafe) ((),
        (Sum.inl () : (Space.Types.space (.sum .unit (.product result store))).Carrier), argument, input)) = _
  rw [Sound.ret_embed _ (Safe.ret leftPairSafe) leftPairSafe,
    Safe.Rules.pair_apply _ _ leftPairSafe (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _)),
    Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply,
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
  rfl

/-- Appending `(point, value)` into `slot` of the shared store `tree`. -/
noncomputable def appendedSlot {tree : StoreTree} {key result : Ty} (slot : Slot tree key result)
    (point : (Space.Types.space key).Carrier) :
    Hom (Space.Types.space (.product result tree.ty))
      (Space.Types.space (.product result tree.ty)) :=
  Space.pair (Space.first _ _)
    (Hom.comp slot.writeHom
      (Space.pair (Space.second _ _)
        (Hom.comp
          (Hom.comp (Safe.Meaning.meaning (appendAt (.var (.tail .head)) (.var .head) :
              Val [.product key result, Store key result] (Store key result))
              (Cache.appendAt_safe (Safe.var _) (Safe.var _)))
            (Space.pair (Space.first _ _)
              (Space.pair (Space.second _ _) (Hom.constant _ (Space.Types.environment []) ()))))
          (Space.pair
            (Space.pair (Hom.constant _ _ point) (Space.first _ _))
            (Hom.comp slot.readHom (Space.second _ _))))))

theorem appendedSlot_apply {tree : StoreTree} {key result : Ty} (slot : Slot tree key result)
    (point : (Space.Types.space key).Carrier) (val : (Space.Types.space result).Carrier)
    (s : (Space.Types.space tree.ty).Carrier) :
    appendedSlot slot point (val, s) =
      (val, slot.write s (Recursive.appendStore (slot.read s) point val)) := by
  refine Prod.ext rfl ?_
  change slot.writeHom (s, Safe.Meaning.meaning (appendAt (.var (.tail .head)) (.var .head) :
      Val [.product key result, Store key result] (Store key result))
      (Cache.appendAt_safe (Safe.var _) (Safe.var _)) ((point, val), slot.readHom s, ())) = _
  rw [slot.writeHom_apply, slot.readHom_apply]
  congr 1
  rw [Safe.Values.appendAt_apply _ _ (Cache.appendAt_safe (Safe.var _) (Safe.var _))
    (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- Context where a translated `mem` body runs on a miss inside `memFetch`. -/
abbrev memMissCtx (tree : StoreTree) (tgt : Ctx) (key : Ty) : Ctx :=
  .unit :: FetchStateS tree.ty key :: tgt

/-- Place a translated `mem` body (`tree.ty :: key :: tgt`) into `memMissCtx`. -/
def memMissSubst {tree : StoreTree} {tgt : Ctx} {key : Ty} {ty : Ty} :
    Var (tree.ty :: key :: tgt) ty → Val (memMissCtx tree tgt key) ty
  | .head => .projectSecond (.var (.tail .head))
  | .tail .head => .projectFirst (.var (.tail .head))
  | .tail (.tail v) => .var (.tail (.tail v))

theorem memMissSubst_safe {tree : StoreTree} {tgt : Ctx} {key : Ty} :
    ∀ {ty : Ty} (v : Var (tree.ty :: key :: tgt) ty),
      Safe (memMissSubst (tree := tree) (tgt := tgt) (key := key) v) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => by simp only [memMissSubst]; exact Safe.var _

def remember {tree : StoreTree} {context : Ctx} {key result : Ty}
    (slot : Slot tree key result) (index : Val context key) (drawn : Val context (.product result tree.ty)) :
    Val context (.product result tree.ty) :=
  ch% (drawn.1, slot.set drawn.2 (appendAt (slot.get drawn.2) (index, drawn.1)))

/-- Fetch body for a non-recursive `mem` table at `slot` sharing store `tree`. -/
def memFetchCode {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    (body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty)) :
    Code (FetchStateS tree.ty key :: tgt) .prob (.product result tree.ty) :=
  ch% request ⊢
    match Keyed.lookupAt keyed request.1 (slot.get request.2) with
    | inl value => pure (value, request.2)
    | inr _ => do
      let drawn ← body'.subst memMissSubst
      return remember slot request.1 drawn

theorem memFetchCode_safe {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    {body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ) :
    Safe (memFetchCode slot keyed body') Measure.Set.univ :=
  Sound.sumCases_safe
    (Cache.Keyed.lookupAt_safe keyed (Safe.projectFirst (Safe.var _))
      (slot.get_safe (Safe.projectSecond (Safe.var _))))
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))
    (Safe.Meaning.bind_safe _ _ (Safe.subst body' memMissSubst memMissSubst_safe bodySafe')
      (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
        (slot.set_safe (Safe.projectSecond (Safe.var _))
          (Cache.appendAt_safe (slot.get_safe (Safe.projectSecond (Safe.var _)))
            (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _))))))))

/-- A certified fetch body holding its safety proof for O(1) downstream safety.
Lives under `RePPL.Ch.Meaning.Memo.Recursive` so `Materialize` treats it as an
opaque certified leaf just like `Recursive.certifiedFetch`. -/
def _root_.RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode {store key result : Ty} {tgt : Ctx}
    (code : Code (FetchStateS store key :: tgt) .prob (.product result store))
    (_safe : Safe code Measure.Set.univ) :
    Code (FetchStateS store key :: tgt) .prob (.product result store) :=
  code

theorem _root_.RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode_safe {store key result : Ty} {tgt : Ctx}
    {code : Code (FetchStateS store key :: tgt) .prob (.product result store)}
    {safe : Safe code Measure.Set.univ} :
    Safe (Recursive.certifiedFetchCode code safe) Measure.Set.univ :=
  safe

/-- Outer fetch value for a `mem` table sharing store `tree`. -/
def memFetchVal {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    (body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty))
    (bodySafe' : Safe body' Measure.Set.univ) :
    Val tgt (FetchS tree.ty key result) :=
  .lam (.thunk (Recursive.certifiedFetchCode (memFetchCode slot keyed body')
    (memFetchCode_safe slot keyed bodySafe')))

theorem memFetchCode_hit {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    {body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ)
    (point : (Space.Types.space key).Carrier) (s : (Space.Types.space tree.ty).Carrier)
    (input : (Space.Types.environment tgt).Carrier) (held : (Space.Types.space result).Carrier)
    (hit : Keyed.cacheRead (Recursive.entries (slot.read s)) point = Sum.inl held) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (memFetchCode slot keyed body') (memFetchCode_safe slot keyed bodySafe')
        ((point, s), input)) = SFinite.pure _ (held, s) := by
  have scrutSafe := Cache.Keyed.lookupAt_safe keyed (result := result)
    (Safe.projectFirst (Safe.var (.head : Var (FetchStateS tree.ty key :: tgt) _)))
    (slot.get_safe (Safe.projectSecond (Safe.var (.head : Var (FetchStateS tree.ty key :: tgt) _))))
  have hitSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (result :: FetchStateS tree.ty key :: tgt) .prob _) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  have missSafe : Safe (Phrase.bind (body'.subst memMissSubst)
      (.ret (.pair (.projectFirst (.var .head))
        (slot.set (.projectSecond (.var .head))
          (appendAt (slot.get (.projectSecond (.var .head)))
            (.pair (.projectFirst (.var (.tail (.tail .head)))) (.projectFirst (.var .head))))))) :
      Code (memMissCtx tree tgt key) .prob (.product result tree.ty)) Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.subst body' memMissSubst memMissSubst_safe bodySafe')
      (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
        (slot.set_safe (Safe.projectSecond (Safe.var _))
          (Cache.appendAt_safe (slot.get_safe (Safe.projectSecond (Safe.var _)))
            (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)))))))
  refine (congrArg (fun law => Space.Monad.Laws.embed .prob _ law)
    (Safe.Meaning.sumCases_everywhere _ _ _ (memFetchCode_safe slot keyed bodySafe')
      scrutSafe hitSafe missSafe _)).trans ?_
  rw [Space.Operations.sumCases_apply, Cache.Keyed.lookupAt_apply keyed _ _ scrutSafe
    (Safe.projectFirst (Safe.var _)) (slot.get_safe (Safe.projectSecond (Safe.var _))),
    slot.get_apply (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  split
  case h_2 val found => exact absurd (found.symm.trans hit) (fun same => by cases same)
  case h_1 val found =>
    cases (Sum.inl.inj (found.symm.trans hit) : val = held)
    rw [Sound.ret_embed _ hitSafe (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    rfl

theorem memFetchCode_miss {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    {body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ)
    (point : (Space.Types.space key).Carrier) (s : (Space.Types.space tree.ty).Carrier)
    (input : (Space.Types.environment tgt).Carrier)
    (miss : Keyed.cacheRead (Recursive.entries (slot.read s)) point = Sum.inr ()) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (memFetchCode slot keyed body') (memFetchCode_safe slot keyed bodySafe')
        ((point, s), input)) =
      SFinite.bind
        (Space.Monad.Laws.embed .prob _
          (Safe.Meaning.meaning body' bodySafe' (s, point, input)))
        (Hom.comp (SFinite.unit _) (appendedSlot slot point)) := by
  have scrutSafe := Cache.Keyed.lookupAt_safe keyed (result := result)
    (Safe.projectFirst (Safe.var (.head : Var (FetchStateS tree.ty key :: tgt) _)))
    (slot.get_safe (Safe.projectSecond (Safe.var (.head : Var (FetchStateS tree.ty key :: tgt) _))))
  have hitSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (result :: FetchStateS tree.ty key :: tgt) .prob _) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  have substSafe := Safe.subst body' memMissSubst memMissSubst_safe bodySafe'
  have entrySafe : Safe (Val.pair (.projectFirst (.var (.tail (.tail .head)))) (.projectFirst (.var .head)) :
      Val (.product result tree.ty :: memMissCtx tree tgt key) (.product key result)) Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _))
  have headVarSafe : Safe (Phrase.var (.head : Var (.product result tree.ty :: memMissCtx tree tgt key) _))
      Measure.Set.univ := Safe.var _
  have appSafe := Cache.appendAt_safe (slot.get_safe (Safe.projectSecond headVarSafe)) entrySafe
  have setSafe := slot.set_safe (Safe.projectSecond headVarSafe) appSafe
  have retValSafe := Safe.pair (Safe.projectFirst headVarSafe) setSafe
  have missSafe := Safe.Meaning.bind_safe _ _ substSafe (Safe.ret retValSafe)
  refine (congrArg (fun law => Space.Monad.Laws.embed .prob _ law)
    (Safe.Meaning.sumCases_everywhere _ _ _ (memFetchCode_safe slot keyed bodySafe')
      scrutSafe hitSafe missSafe _)).trans ?_
  rw [Space.Operations.sumCases_apply, Cache.Keyed.lookupAt_apply keyed _ _ scrutSafe
    (Safe.projectFirst (Safe.var _)) (slot.get_safe (Safe.projectSecond (Safe.var _))),
    slot.get_apply (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  split
  case h_1 val found => exact absurd (found.symm.trans miss) (fun same => by cases same)
  case h_2 val found =>
    change Unit at val
    cases val
    refine (Safe.Meaning.bind_embed_everywhere _ _ missSafe substSafe (Safe.ret retValSafe)
      ((), (point, s), input)).trans ?_
    refine SFinite.bind_congr ?_ fun outcome => ?_
    · refine congrArg (Space.Monad.Laws.embed .prob _).toFun ?_
      refine Safe.Meaning.subst_at body' bodySafe' memMissSubst memMissSubst_safe substSafe _ (s, point, input) ?_
      intro ty v
      cases v with
      | head =>
          simp only [memMissSubst]
          rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]; rfl
      | tail v =>
          cases v with
          | head =>
              simp only [memMissSubst]
              rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]; rfl
          | tail v =>
              simp only [memMissSubst]
              rw [Safe.Values.var_apply]; rfl
    · obtain ⟨val, s'⟩ := outcome
      show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning _ (Safe.ret retValSafe)
        ((val, s'), (), (point, s), input)) = SFinite.pure _ (appendedSlot slot point (val, s'))
      rw [Sound.ret_embed _ (Safe.ret retValSafe) retValSafe, appendedSlot_apply,
        Safe.Rules.pair_apply _ _ retValSafe (Safe.projectFirst (Safe.var _)) setSafe,
        Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        slot.set_apply (Safe.projectSecond (Safe.var _)) appSafe,
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.appendAt_apply _ _ appSafe (slot.get_safe (Safe.projectSecond (Safe.var _))) entrySafe,
        slot.get_apply (Safe.projectSecond (Safe.var _)),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Rules.pair_apply _ _ entrySafe (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)),
        Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      rfl

/-- Context where a translated `memRec` body runs on a miss inside `memRecStep`. -/
abbrev recMissCtx (tree : StoreTree) (tgt : Ctx) (key result : Ty) : Ctx :=
  MaskedFetchS tree.ty key result :: .unit :: FetchStateS tree.ty key ::
    AgainS tree.ty key result :: FetchStateS tree.ty key :: tgt

/-- Place a translated `memRec` body (`tree.ty :: key :: MaskedFetchS :: tgt`) into `recMissCtx`. -/
def recMissSubst {tree : StoreTree} {tgt : Ctx} {key result : Ty} :
    Substitution (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt)
      (recMissCtx tree tgt key result) :=
  Substitution.push
    (Substitution.push
      (Substitution.push
        (fun v => .var (.tail (.tail (.tail (.tail (.tail v))))))
        (.var .head))
      (.projectFirst (.var (.tail (.tail .head)))))
    (.projectSecond (.var (.tail (.tail .head))))

theorem recMissSubst_safe {tree : StoreTree} {tgt : Ctx} {key result : Ty} :
    ∀ {ty : Ty} (v : Var (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) ty),
      Safe (recMissSubst (tree := tree) (tgt := tgt) (key := key) (result := result) v) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail .head) => Safe.var _
  | _, .tail (.tail (.tail _)) => Safe.var _

/-- Step of a `memRec` table's `rankFix` fetch sharing store `tree`. -/
def memRecStep {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    (body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)) :
    Code (FetchStateS tree.ty key :: AgainS tree.ty key result :: FetchStateS tree.ty key :: tgt)
      .prob (.product result tree.ty) :=
  ch% again, request ⊢
    match Keyed.lookupAt keyed request.1 (slot.get request.2) with
    | inl value => pure (value, request.2)
    | inr _ => do
      let fetch := maskedReader again
      let drawn ← body'.subst recMissSubst
      return remember slot request.1 drawn

theorem memRecStep_safe {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    {body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ) :
    Safe (memRecStep slot keyed body') Measure.Set.univ :=
  Sound.sumCases_safe
    (Cache.Keyed.lookupAt_safe keyed (Safe.projectFirst (Safe.var _))
      (slot.get_safe (Safe.projectSecond (Safe.var _))))
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))
    (Safe.Meaning.bind_safe _ _ (Safe.ret (maskedFetchS_safe _))
      (Safe.Meaning.bind_safe _ _ (Safe.subst body' recMissSubst recMissSubst_safe bodySafe')
        (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
          (slot.set_safe (Safe.projectSecond (Safe.var _))
            (Cache.appendAt_safe (slot.get_safe (Safe.projectSecond (Safe.var _)))
              (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)))))))))

/-- Fetch body (`rankFix`) for a recursive `memRec` table sharing store `tree`. -/
def memRecFetchCode {tree : StoreTree} {tgt : Ctx} {key result rankTy : Ty}
    (slot : Slot tree key result) (keyed : Key key) (order : RankType rankTy) (rank : Val [key] rankTy)
    (body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)) :
    Code (FetchStateS tree.ty key :: tgt) .prob (.product result tree.ty) :=
  ch% request ⊢ Code.rankFix order (fetchRankS tree.ty rank) request (memRecStep slot keyed body')

theorem memRecFetchCode_safe {tree : StoreTree} {tgt : Ctx} {key result rankTy : Ty}
    (slot : Slot tree key result) (keyed : Key key) (order : RankType rankTy) (rank : Val [key] rankTy)
    (rankSafe : Safe rank Measure.Set.univ)
    {body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ) :
    Safe (memRecFetchCode slot keyed order rank body') Measure.Set.univ :=
  Safe.rankFixOn order (fetchRankS_safe tree.ty rank rankSafe) (Safe.var _)
    (Safe.safe_restrict _ (fun _ _ => trivial) (memRecStep_safe slot keyed bodySafe'))

/-- Outer fetch value for a `memRec` table sharing store `tree`. -/
def memRecFetchVal {tree : StoreTree} {tgt : Ctx} {key result rankTy : Ty}
    (slot : Slot tree key result) (keyed : Key key) (order : RankType rankTy) (rank : Val [key] rankTy)
    (rankSafe : Safe rank Measure.Set.univ)
    (body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty))
    (bodySafe' : Safe body' Measure.Set.univ) :
    Val tgt (FetchS tree.ty key result) :=
  .lam (.thunk (Recursive.certifiedFetchCode (memRecFetchCode slot keyed order rank body')
    (memRecFetchCode_safe slot keyed order rank rankSafe bodySafe')))

theorem memRecStep_hit {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    {body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ)
    (point : (Space.Types.space key).Carrier) (s : (Space.Types.space tree.ty).Carrier)
    (again : (Space.Types.space (AgainS tree.ty key result)).Carrier)
    (outerState : (Space.Types.space (FetchStateS tree.ty key)).Carrier)
    (input : (Space.Types.environment tgt).Carrier)
    (held : (Space.Types.space result).Carrier)
    (hit : Keyed.cacheRead (Recursive.entries (slot.read s)) point = Sum.inl held) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (memRecStep slot keyed body') (memRecStep_safe slot keyed bodySafe')
        ((point, s), again, outerState, input)) = SFinite.pure _ (held, s) := by
  have scrutSafe := Cache.Keyed.lookupAt_safe keyed (result := result)
    (Safe.projectFirst (Safe.var (.head : Var (FetchStateS tree.ty key :: AgainS tree.ty key result ::
      FetchStateS tree.ty key :: tgt) _)))
    (slot.get_safe (Safe.projectSecond (Safe.var (.head : Var (FetchStateS tree.ty key ::
      AgainS tree.ty key result :: FetchStateS tree.ty key :: tgt) _))))
  have hitSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (result :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
        FetchStateS tree.ty key :: tgt) .prob _) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  have missSafe : Safe (Phrase.bind (.ret (maskedFetchS (.tail (.tail .head))))
      (.bind (body'.subst recMissSubst)
        (.ret (.pair (.projectFirst (.var .head))
          (slot.set (.projectSecond (.var .head))
            (appendAt (slot.get (.projectSecond (.var .head)))
              (.pair (.projectFirst (.var (.tail (.tail (.tail .head))))) (.projectFirst (.var .head)))))))) :
      Code (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
        FetchStateS tree.ty key :: tgt) .prob (.product result tree.ty)) Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.ret (maskedFetchS_safe _))
      (Safe.Meaning.bind_safe _ _ (Safe.subst body' recMissSubst recMissSubst_safe bodySafe')
        (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
          (slot.set_safe (Safe.projectSecond (Safe.var _))
            (Cache.appendAt_safe (slot.get_safe (Safe.projectSecond (Safe.var _)))
              (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _))))))))
  refine (congrArg (fun law => Space.Monad.Laws.embed .prob _ law)
    (Safe.Meaning.sumCases_everywhere _ _ _ (memRecStep_safe slot keyed bodySafe')
      scrutSafe hitSafe missSafe _)).trans ?_
  rw [Space.Operations.sumCases_apply, Cache.Keyed.lookupAt_apply keyed _ _ scrutSafe
    (Safe.projectFirst (Safe.var _)) (slot.get_safe (Safe.projectSecond (Safe.var _))),
    slot.get_apply (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  split
  case h_2 val found => exact absurd (found.symm.trans hit) (fun same => by cases same)
  case h_1 val found =>
    cases (Sum.inl.inj (found.symm.trans hit) : val = held)
    rw [Sound.ret_embed _ hitSafe (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    rfl

theorem memRecStep_miss {tree : StoreTree} {tgt : Ctx} {key result : Ty}
    (slot : Slot tree key result) (keyed : Key key)
    {body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)}
    (bodySafe' : Safe body' Measure.Set.univ)
    (point : (Space.Types.space key).Carrier) (s : (Space.Types.space tree.ty).Carrier)
    (again : (Space.Types.space (AgainS tree.ty key result)).Carrier)
    (outerState : (Space.Types.space (FetchStateS tree.ty key)).Carrier)
    (input : (Space.Types.environment tgt).Carrier)
    (miss : Keyed.cacheRead (Recursive.entries (slot.read s)) point = Sum.inr ()) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (memRecStep slot keyed body') (memRecStep_safe slot keyed bodySafe')
        ((point, s), again, outerState, input)) =
      SFinite.bind
        (Space.Monad.Laws.embed .prob _
          (Safe.Meaning.meaning body' bodySafe'
            (s, point,
              Safe.Meaning.meaning
                (maskedFetchS (.tail (.tail .head) :
                  Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                    FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result)))
                (maskedFetchS_safe _) ((), (point, s), again, outerState, input),
              input)))
        (Hom.comp (SFinite.unit _) (appendedSlot slot point)) := by
  have scrutSafe := Cache.Keyed.lookupAt_safe keyed (result := result)
    (Safe.projectFirst (Safe.var (.head : Var (FetchStateS tree.ty key :: AgainS tree.ty key result ::
      FetchStateS tree.ty key :: tgt) _)))
    (slot.get_safe (Safe.projectSecond (Safe.var (.head : Var (FetchStateS tree.ty key ::
      AgainS tree.ty key result :: FetchStateS tree.ty key :: tgt) _))))
  have hitSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (result :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
        FetchStateS tree.ty key :: tgt) .prob _) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  have mfSafe : Safe (Code.ret (maskedFetchS (.tail (.tail .head))) :
      Code (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
        FetchStateS tree.ty key :: tgt) .prob (MaskedFetchS tree.ty key result)) Measure.Set.univ :=
    Safe.ret (maskedFetchS_safe _)
  have substSafe := Safe.subst body' recMissSubst recMissSubst_safe bodySafe'
  have entrySafe : Safe (Val.pair (.projectFirst (.var (.tail (.tail (.tail .head))))) (.projectFirst (.var .head)) :
      Val (.product result tree.ty :: recMissCtx tree tgt key result) (.product key result)) Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _))
  have headVarSafe : Safe (Phrase.var (.head : Var (.product result tree.ty :: recMissCtx tree tgt key result) _))
      Measure.Set.univ := Safe.var _
  have appSafe := Cache.appendAt_safe (slot.get_safe (Safe.projectSecond headVarSafe)) entrySafe
  have setSafe := slot.set_safe (Safe.projectSecond headVarSafe) appSafe
  have retValSafe := Safe.pair (Safe.projectFirst headVarSafe) setSafe
  have innerSafe := Safe.Meaning.bind_safe _ _ substSafe (Safe.ret retValSafe)
  have missSafe := Safe.Meaning.bind_safe _ _ mfSafe innerSafe
  refine (congrArg (fun law => Space.Monad.Laws.embed .prob _ law)
    (Safe.Meaning.sumCases_everywhere _ _ _ (memRecStep_safe slot keyed bodySafe')
      scrutSafe hitSafe missSafe _)).trans ?_
  rw [Space.Operations.sumCases_apply, Cache.Keyed.lookupAt_apply keyed _ _ scrutSafe
    (Safe.projectFirst (Safe.var _)) (slot.get_safe (Safe.projectSecond (Safe.var _))),
    slot.get_apply (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  split
  case h_1 val found => exact absurd (found.symm.trans miss) (fun same => by cases same)
  case h_2 val found =>
    change Unit at val
    cases val
    refine (Safe.Meaning.bind_embed_everywhere _ _ missSafe mfSafe innerSafe
      ((), (point, s), again, outerState, input)).trans ?_
    rw [Sound.ret_embed _ mfSafe (maskedFetchS_safe _), SFinite.pure_bind]
    refine (Safe.Meaning.bind_embed_everywhere _ _ innerSafe substSafe (Safe.ret retValSafe) _).trans ?_
    refine SFinite.bind_congr ?_ fun outcome => ?_
    · refine congrArg (Space.Monad.Laws.embed .prob _).toFun ?_
      refine Safe.Meaning.subst_at body' bodySafe' recMissSubst recMissSubst_safe substSafe _ _ ?_
      intro ty v
      cases v with
      | head =>
          dsimp only [recMissSubst, Substitution.push]
          exact (Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail .head) :
              Var (recMissCtx tree tgt key result) (.product key tree.ty))) _).trans
            (congrArg Prod.snd (Safe.Values.var_apply (.tail (.tail .head) :
              Var (recMissCtx tree tgt key result) (.product key tree.ty)) (Safe.var _) _))
      | tail v =>
          cases v with
          | head =>
              dsimp only [recMissSubst, Substitution.push]
              exact (Safe.Rules.projectFirst_apply _ _ (Safe.var (.tail (.tail .head) :
                  Var (recMissCtx tree tgt key result) (.product key tree.ty))) _).trans
                (congrArg Prod.fst (Safe.Values.var_apply (.tail (.tail .head) :
                  Var (recMissCtx tree tgt key result) (.product key tree.ty)) (Safe.var _) _))
          | tail v =>
              cases v with
              | head =>
                  dsimp only [recMissSubst, Substitution.push]
                  exact Safe.Values.var_apply (.head : Var (recMissCtx tree tgt key result) _) (Safe.var _) _
              | tail v =>
                  dsimp only [recMissSubst, Substitution.push]
                  exact Safe.Values.var_apply (.tail (.tail (.tail (.tail (.tail v)))) :
                    Var (recMissCtx tree tgt key result) _) (Safe.var _) _
    · obtain ⟨val, s'⟩ := outcome
      show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning _ (Safe.ret retValSafe)
        ((val, s'), _, (), (point, s), again, outerState, input)) =
        SFinite.pure _ (appendedSlot slot point (val, s'))
      rw [Sound.ret_embed _ (Safe.ret retValSafe) retValSafe, appendedSlot_apply,
        Safe.Rules.pair_apply _ _ retValSafe (Safe.projectFirst (Safe.var _)) setSafe,
        Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        slot.set_apply (Safe.projectSecond (Safe.var _)) appSafe,
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.appendAt_apply _ _ appSafe (slot.get_safe (Safe.projectSecond (Safe.var _))) entrySafe,
        slot.get_apply (Safe.projectSecond (Safe.var _)),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Rules.pair_apply _ _ entrySafe (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)),
        Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      rfl

/-! ### Prefix lifting and bundle simulation -/

/-- `Carried` descriptor for a bundle whose material is `Unit → tablesTy` and whose
store is `storeTy`. -/
abbrev bundleCarried (tablesTy storeTy : Ty) : Carried := ⟨.unit, tablesTy, storeTy⟩

/-- Embed `tablesTy` into `Unit → tablesTy`. -/
noncomputable def constArrow (tablesTy : Ty) :
    Hom (Space.Types.space tablesTy) (Space.Types.space (.arrow .unit tablesTy)) :=
  Space.curry (Space.first _ _)

/-- Evaluate `Unit → tablesTy` at `()`. -/
noncomputable def evalUnit (tablesTy : Ty) :
    Hom (Space.Types.space (.arrow .unit tablesTy)) (Space.Types.space tablesTy) :=
  Hom.comp (Space.evaluate _ _) (Space.pair (Hom.identity _) (Hom.constant _ _ ()))

theorem extend_unit_apply {A B C : Space SFinite.realSource}
    (f : Hom A B) (k : Hom B (SFinite.object C)) (a : A.Carrier) :
    Hom.comp (SFinite.extend k) (Hom.comp (SFinite.unit B) f) a = k (f a) :=
  SFinite.pure_bind (f a) k

theorem extend_comp_apply {A B C : Space SFinite.realSource}
    (g : Hom A (SFinite.object B)) (k : Hom B (SFinite.object C)) (a : A.Carrier) :
    Hom.comp (SFinite.extend k) g a = SFinite.bind (g a) k :=
  rfl

theorem bindContext_curry_apply {A B C D : Space SFinite.realSource}
    (laws : Hom (Space.product A B) (SFinite.object C))
    (k : Hom (Space.product (Space.product A B) C) (SFinite.object D))
    (a : A.Carrier) (b : B.Carrier) :
    (Space.curry (SFinite.bindContext laws k) a) b =
      SFinite.bind (laws (a, b)) (Space.curry k (a, b)) :=
  SFinite.bindContext_apply laws k (a, b)

theorem bindContext_comp_apply {A B C D : Space SFinite.realSource}
    (f : Hom A B) (laws : Hom B (SFinite.object C))
    (k : Hom (Space.product B C) (SFinite.object D)) (a : A.Carrier) :
    Hom.comp (SFinite.bindContext laws k) f a =
      SFinite.bind (laws (f a)) (Space.curry k (f a)) :=
  SFinite.bindContext_apply laws k (f a)

theorem bind_curry_unit {A B C D : Space SFinite.realSource}
    (f : Hom (Space.product A B) C) (k : Hom C (SFinite.object D))
    (a : A.Carrier) (b : B.Carrier) :
    SFinite.bind ((Space.curry (Hom.comp (SFinite.unit C) f) a) b) k = k (f (a, b)) :=
  SFinite.pure_bind (f (a, b)) k

theorem bind_comp_unit {A B C : Space SFinite.realSource}
    (f : Hom A B) (k : Hom B (SFinite.object C)) (a : A.Carrier) :
    SFinite.bind ((Hom.comp (SFinite.unit B) f) a) k = k (f a) :=
  SFinite.pure_bind (f a) k

theorem pair_hom_apply {A B C : Space SFinite.realSource} (f : Hom A B) (g : Hom A C) (a : A.Carrier) :
    Space.pair f g a = (f a, g a) :=
  rfl

theorem first_hom_apply {A B : Space SFinite.realSource} (p : A.Carrier × B.Carrier) :
    Space.first A B p = p.1 :=
  rfl

theorem second_hom_apply {A B : Space SFinite.realSource} (p : A.Carrier × B.Carrier) :
    Space.second A B p = p.2 :=
  rfl

theorem extend_apply {A B : Space SFinite.realSource}
    (k : Hom A (SFinite.object B)) (m : (SFinite.object A).Carrier) :
    SFinite.extend k m = SFinite.bind m k :=
  rfl

theorem curry_apply {A B C : Space SFinite.realSource}
    (f : Hom (Space.product A B) C) (a : A.Carrier) (b : B.Carrier) :
    Space.curry f a b = f (a, b) :=
  rfl

theorem unit_apply {A : Space SFinite.realSource} (a : A.Carrier) :
    SFinite.unit A a = SFinite.pure A a :=
  rfl

/-- Lift a realization on `tablesTy` into `TableSpace (bundleCarried tablesTy storeTy)`. -/
noncomputable def liftMaterial {tablesTy storeTy : Ty}
    (realize : Hom (Sound.StoreSpace storeTy) (SFinite.object (Space.Types.space tablesTy))) :
    Hom (Sound.StoreSpace storeTy) (SFinite.object (Sound.TableSpace (bundleCarried tablesTy storeTy))) :=
  Hom.comp (SFinite.extend (Hom.comp (SFinite.unit _) (constArrow tablesTy))) realize

theorem liftMaterial_apply {tablesTy storeTy : Ty}
    (realize : Hom (Sound.StoreSpace storeTy) (SFinite.object (Space.Types.space tablesTy)))
    (s : (Sound.StoreSpace storeTy).Carrier) :
    liftMaterial realize s = SFinite.bind (realize s) (Hom.comp (SFinite.unit _) (constArrow tablesTy)) :=
  rfl

theorem liftMaterial_prob {tablesTy storeTy : Ty}
    {realize : Hom (Sound.StoreSpace storeTy) (SFinite.object (Space.Types.space tablesTy))}
    (prob : ∀ s, (realize s).val.IsProbability) (s : (Sound.StoreSpace storeTy).Carrier) :
    (liftMaterial realize s).val.IsProbability :=
  SFinite.bind_probability _ _ (prob s) (fun _ => SFinite.pure_probability _ _)

/-- The pure latent effect of a reading table `key → answer`. -/
def tableLatent (key answer : Ty) : Latent Effect (.arrow key answer) :=
  (.reads, Latent.fill .pure key, Latent.fill .pure answer)

theorem tableLatent_passing (store key answer : Ty) :
    Latent.passing store (tableLatent key answer) = FetchS store key answer := by
  show Ty.arrow (Ty.product (Latent.passing store (Latent.fill .pure key)) store)
    (.thunk .prob (.product (Latent.passing store (Latent.fill .pure answer)) store)) = _
  rw [Latent.passing_fill_pure, Latent.passing_fill_pure]
  rfl

theorem tableV_of_square_aux {carried : Carried}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
    {world : Simulate.World (Sound.StoreSpace carried.store)}
    {key answer kTy aTy : Ty}
    (hk : kTy = key) (ha : aTy = answer)
    {source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow key answer))}
    {target : (Space.Types.space (FetchS carried.store key answer)).Carrier}
    {store : (Sound.StoreSpace carried.store).Carrier}
    (sim : ∀ later, world.le store later → ∀ (k : (Space.Types.space key).Carrier),
      Simulate.Square Simulate.Observation.equal realize world
        (Simulate.Realizes (Space.first _ _))
        (Hom.comp (SFinite.unit _) (Values.applyFamily source (Hom.constant _ _ k)))
        (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp target (Space.pairLeft _ _ k)))
        later) :
    ∀ later, world.le store later →
      ∀ (kFam : Hom (Sound.TableSpace carried) (Space.Types.space key))
        (kVal : (Space.Types.space kTy).Carrier),
        (kFam = Hom.constant _ _ (castValue hk kVal)) →
        Simulate.Square Simulate.Observation.equal realize world
          (fun v v' _ => v = Hom.constant _ _ (castValue ha v'))
          (Hom.comp (SFinite.unit _) (Values.applyFamily source kFam))
          (Hom.comp (Space.Monad.Laws.embed .prob _)
            (Hom.comp (castValue (show Ty.arrow (Ty.product kTy carried.store)
              (.thunk .prob (.product aTy carried.store)) = FetchS carried.store key answer by
              cases hk; cases ha; rfl).symm target) (Space.pairLeft _ _ kVal)))
          later := by
  cases hk
  cases ha
  intro later above kFam kVal kEq
  subst kEq
  exact sim later above kVal

/-- A reading function satisfies `V (tableLatent k r)` iff at every later store
and every key it simulates reading the table at that key. -/
theorem tableV_of_square {carried : Carried}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
    {world : Simulate.World (Sound.StoreSpace carried.store)}
    {key answer : Ty}
    {source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow key answer))}
    {target : (Space.Types.space (FetchS carried.store key answer)).Carrier}
    {store : (Sound.StoreSpace carried.store).Carrier}
    (sim : ∀ later, world.le store later → ∀ (k : (Space.Types.space key).Carrier),
      Simulate.Square Simulate.Observation.equal realize world
        (Simulate.Realizes (Space.first _ _))
        (Hom.comp (SFinite.unit _) (Values.applyFamily source (Hom.constant _ _ k)))
        (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp target (Space.pairLeft _ _ k)))
        later) :
    V carried realize world (tableLatent key answer) (tableLatent_passing carried.store key answer)
      source target store := by
  unfold V
  change Values carried realize world (.arrow key answer) (tableLatent key answer) source
    (castValue (tableLatent_passing carried.store key answer).symm target) store
  simp only [tableLatent, Values, Values.stableOr]
  intro later above kFam kVal kRel
  have kEq : kFam = Hom.constant _ _ (castValue (Latent.passing_fill_pure carried.store key) kVal) := by
    have h := (Values.stable carried realize world key (Latent.fill .pure key)
      (Latent.stable_fill_pure key) kFam kVal later).mp kRel
    exact h
  intro Observed continuation continuation' rel
  exact Simulate.Square.mono
    (fun v v' after r =>
      (Values.stable carried realize world answer (Latent.fill .pure answer)
        (Latent.stable_fill_pure answer) v v' after).mpr r)
    (tableV_of_square_aux (Latent.passing_fill_pure carried.store key)
      (Latent.passing_fill_pure carried.store answer) sim later above kFam kVal kEq)
    continuation continuation' rel

theorem square_of_tableV_aux {carried : Carried}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
    {world : Simulate.World (Sound.StoreSpace carried.store)}
    {key answer kTy aTy : Ty}
    (hk : kTy = key) (ha : aTy = answer)
    {source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow key answer))}
    {target : (Space.Types.space (FetchS carried.store key answer)).Carrier}
    {store : (Sound.StoreSpace carried.store).Carrier}
    (holds : ∀ later, world.le store later →
      ∀ (kFam : Hom (Sound.TableSpace carried) (Space.Types.space key))
        (kVal : (Space.Types.space kTy).Carrier),
        (kFam = Hom.constant _ _ (castValue hk kVal)) →
        Simulate.Square Simulate.Observation.equal realize world
          (fun v v' _ => v = Hom.constant _ _ (castValue ha v'))
          (Hom.comp (SFinite.unit _) (Values.applyFamily source kFam))
          (Hom.comp (Space.Monad.Laws.embed .prob _)
            (Hom.comp (castValue (show Ty.arrow (Ty.product kTy carried.store)
              (.thunk .prob (.product aTy carried.store)) = FetchS carried.store key answer by
              cases hk; cases ha; rfl).symm target) (Space.pairLeft _ _ kVal)))
          later)
    (k : (Space.Types.space key).Carrier) :
    Simulate.Square Simulate.Observation.equal realize world
      (Simulate.Realizes (Space.first _ _))
      (Hom.comp (SFinite.unit _) (Values.applyFamily source (Hom.constant _ _ k)))
      (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp target (Space.pairLeft _ _ k)))
      store := by
  cases hk
  cases ha
  exact holds store (world.refl store) (Hom.constant _ _ k) k rfl

/-- Extract a `Realizes`-simulation square at any key and store from `V (tableLatent k r)`. -/
theorem square_of_tableV {carried : Carried}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
    {world : Simulate.World (Sound.StoreSpace carried.store)}
    {key answer : Ty}
    {source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow key answer))}
    {target : (Space.Types.space (FetchS carried.store key answer)).Carrier}
    {store : (Sound.StoreSpace carried.store).Carrier}
    (holds : V carried realize world (tableLatent key answer) (tableLatent_passing carried.store key answer)
      source target store)
    (k : (Space.Types.space key).Carrier) :
    Simulate.Square Simulate.Observation.equal realize world
      (Simulate.Realizes (Space.first _ _))
      (Hom.comp (SFinite.unit _) (Values.applyFamily source (Hom.constant _ _ k)))
      (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp target (Space.pairLeft _ _ k)))
      store := by
  unfold V at holds
  simp only [tableLatent, Values, Values.stableOr] at holds
  refine square_of_tableV_aux (Latent.passing_fill_pure carried.store key)
    (Latent.passing_fill_pure carried.store answer) (fun later above kFam kVal kEq => ?_) k
  exact Simulate.Square.mono
    (fun v v' after rel =>
      (Values.stable carried realize world answer (Latent.fill .pure answer)
        (Latent.stable_fill_pure answer) v v' after).mp rel)
    (holds later above kFam kVal
      ((Values.stable carried realize world key (Latent.fill .pure key)
        (Latent.stable_fill_pure key) kFam kVal later).mpr kEq))

/-- Lifting a simulation square across an independent conditional tail law at an
untouched slot `p0`. If a computation simulates `read` under `(realize, small)`
where `small` preserves `p0.read`, then it simulates `read ∘ snd` under
`bind realize (fun prev => bind (tail (prev, p0.read s)) (fun e => pure (e, prev)))`
in any wider world `wide`. -/
theorem square_lift_tail {tree : StoreTree} {tablesTy extraTy valTy : Ty} {k0 r0 : Ty}
    (p0 : Slot tree k0 r0)
    (realize : Hom (Sound.StoreSpace tree.ty) (SFinite.object (Space.Types.space tablesTy)))
    (tail : Hom (Space.product (Space.Types.space tablesTy) (Space.Types.space (Store k0 r0)))
      (SFinite.object (Space.Types.space extraTy)))
    (small wide : Simulate.World (Sound.StoreSpace tree.ty))
    (preserves : ∀ s1 s2, small.le s1 s2 → p0.read s2 = p0.read s1)
    (widens : ∀ s1 s2, small.le s1 s2 → wide.le s1 s2)
    (read : Hom (Space.Types.space tablesTy) (Space.Types.space valTy))
    (target : Hom (Sound.StoreSpace tree.ty) (SFinite.object (Space.Types.space (.product valTy tree.ty))))
    (start : (Sound.StoreSpace tree.ty).Carrier)
    (sq : Simulate.Square Simulate.Observation.equal (liftMaterial realize) small
      (Simulate.Realizes (Space.first _ _))
      (Hom.comp (SFinite.unit _) (Hom.comp read (evalUnit tablesTy)))
      target start) :
    let extRealize : Hom (Sound.StoreSpace tree.ty)
        (SFinite.object (Space.Types.space (.product extraTy tablesTy))) :=
      SFinite.bindContext realize
        (SFinite.bindContext
          (Hom.comp tail (Space.pair (Space.second _ _) (Hom.comp p0.readHom (Space.first _ _))))
          (Hom.comp (SFinite.unit _) (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))
    Simulate.Square Simulate.Observation.equal (liftMaterial extRealize) wide
      (Simulate.Realizes (Space.first _ _))
      (Hom.comp (SFinite.unit _)
        (Hom.comp read (Hom.comp (Space.second _ _) (evalUnit (.product extraTy tablesTy)))))
      target start := by
  intro extRealize Observed continuation continuation' related
  let contSmall : Hom (Space.product (Space.Types.space valTy)
      (Sound.TableSpace (bundleCarried tablesTy tree.ty))) (SFinite.object Observed) :=
    SFinite.bindContext
      (Hom.comp tail (Space.pair (Hom.comp (evalUnit tablesTy) (Space.second _ _))
        (Hom.constant _ _ (p0.read start))))
      (Hom.comp continuation
        (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
          (Hom.comp (constArrow (.product extraTy tablesTy))
            (Space.pair (Space.second _ _)
              (Hom.comp (evalUnit tablesTy) (Hom.comp (Space.second _ _) (Space.first _ _)))))))
  have relSmall : Simulate.Related Simulate.Observation.equal (liftMaterial realize) small
      (Simulate.Realizes (Space.first _ _)) start contSmall continuation' := by
    intro v v' later grown realizes
    subst realizes
    have pEq : p0.read later = p0.read start := preserves start later grown
    have relBig := related (Hom.constant _ _ v') v' later (widens start later grown) rfl
    refine Eq.trans ?_ relBig
    rw [liftMaterial_apply, liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
    dsimp only [extRealize]
    rw [SFinite.bindContext_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun prev => ?_
    rw [extend_unit_apply, extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc]
    dsimp only [contSmall]
    rw [bindContext_comp_apply]
    have tailEq : tail (prev, p0.read start) = tail (prev, p0.readHom later) := by
      rw [p0.readHom_apply, pEq]
    refine SFinite.bind_congr tailEq fun e => ?_
    simp only [extend_comp_apply, bind_curry_unit, bind_comp_unit]
    rfl
  have run := sq contSmall continuation' relSmall
  refine Eq.trans ?_ run
  rw [Recursive.sourceRun_read, Recursive.sourceRun_read, liftMaterial_apply, liftMaterial_apply,
    SFinite.bind_assoc, SFinite.bind_assoc]
  dsimp only [extRealize]
  rw [SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun prev => ?_
  rw [extend_unit_apply, extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc]
  dsimp only [contSmall]
  rw [bindContext_comp_apply]
  have tailEq : tail (prev, p0.readHom start) = tail (prev, p0.read start) := by
    rw [p0.readHom_apply]
  refine SFinite.bind_congr tailEq fun e => ?_
  simp only [extend_comp_apply, bind_curry_unit, bind_comp_unit]
  rfl

/-! ### Bundle prefix holes and invariant -/

/-- A bundle prefix hole stacks only `reading` tables (at `tableLatent`) and
`there` pure bindings above `Hole.here`. -/
inductive PrefixHole (tree : StoreTree) (base : Ctx) :
    (tablesTy : Ty) → (src tgt : Ctx) → Type where
  | nil : PrefixHole tree base .unit base base
  | table {tablesTy : Ty} {src tgt : Ctx} (key result : Ty)
      (inner : PrefixHole tree base tablesTy src tgt) :
      PrefixHole tree base (.product (.arrow key result) tablesTy)
        (.arrow key result :: src) (FetchS tree.ty key result :: tgt)
  | pure {tablesTy : Ty} {src tgt : Ctx} (bound : Ty)
      (inner : PrefixHole tree base tablesTy src tgt) :
      PrefixHole tree base tablesTy (bound :: src) (bound :: tgt)

/-- The source context with the dummy `carried.table` inserted right above `base`. -/
def PrefixHole.holeSrc {tree : StoreTree} {base : Ctx} :
    {tablesTy : Ty} → {src tgt : Ctx} → PrefixHole tree base tablesTy src tgt → Ty → Ctx
  | _, _, _, .nil, dummy => dummy :: base
  | _, _, _, .table key result inner, dummy => .arrow key result :: inner.holeSrc dummy
  | _, _, _, .pure bound inner, dummy => bound :: inner.holeSrc dummy

/-- Build the `Hole` for a `PrefixHole` at any outer `carried` whose store is `tree.ty`. -/
def PrefixHole.toHole {tree : StoreTree} {base : Ctx} :
    {tablesTy : Ty} → {src tgt : Ctx} → (ph : PrefixHole tree base tablesTy src tgt) →
    (outerTables : Ty) →
    Hole (bundleCarried outerTables tree.ty) base
      (ph.holeSrc (bundleCarried outerTables tree.ty).table) tgt
  | _, _, _, .nil, _ => .here
  | _, _, _, .table key result inner, outerTables =>
      .reading (tableLatent key result) (tableLatent_passing tree.ty key result)
        (inner.toHole outerTables)
  | _, _, _, .pure bound inner, outerTables =>
      .there bound (inner.toHole outerTables)

/-- Weakening renaming that skips the dummy `carried.table` slot right above `base`. -/
def PrefixHole.weakenDummy {tree : StoreTree} {base : Ctx} :
    {tablesTy : Ty} → {src tgt : Ctx} → (ph : PrefixHole tree base tablesTy src tgt) →
    (dummy : Ty) → Renaming src (ph.holeSrc dummy)
  | _, _, _, .nil, dummy => Renaming.weaken dummy
  | _, _, _, .table _ _ inner, dummy => Renaming.lift (inner.weakenDummy dummy)
  | _, _, _, .pure _ inner, dummy => Renaming.lift (inner.weakenDummy dummy)

/-- Assemble the `holeSrc` environment from `(tables, dummy, baseEnv)` given pure
values matching `tgt`. -/
noncomputable def PrefixHole.assemble {tree : StoreTree} {base : Ctx} :
    {tablesTy : Ty} → {src tgt : Ctx} → (ph : PrefixHole tree base tablesTy src tgt) →
    (outerTables : Ty) →
    (Space.Types.environment tgt).Carrier →
    Hom (Space.Types.space (.arrow .unit outerTables)) (Space.Types.space tablesTy) →
    Hom (Space.Types.space (.arrow .unit outerTables))
      (Space.Types.environment (ph.holeSrc (bundleCarried outerTables tree.ty).table))
  | _, _, _, .nil, _, baseEnv, _ =>
      Space.pair (Hom.identity _) (Hom.constant _ _ baseEnv)
  | _, _, _, .table _ _ inner, outerTables, tgtEnv, proj =>
      Space.pair (Hom.comp (Space.first _ _) proj)
        (inner.assemble outerTables tgtEnv.2 (Hom.comp (Space.second _ _) proj))
  | _, _, _, .pure _ inner, outerTables, tgtEnv, proj =>
      Space.pair (Hom.constant _ _ tgtEnv.1)
        (inner.assemble outerTables tgtEnv.2 proj)

/-- Assemble the real source environment `src` from `(tables, tgtEnv)`. -/
noncomputable def PrefixHole.realEnv {tree : StoreTree} {base : Ctx} :
    {tablesTy : Ty} → {src tgt : Ctx} → (ph : PrefixHole tree base tablesTy src tgt) →
    (Space.Types.environment tgt).Carrier →
    Hom (Space.Types.space tablesTy) (Space.Types.environment src)
  | _, _, _, .nil, baseEnv => Hom.constant _ _ baseEnv
  | _, _, _, .table _ _ inner, tgtEnv =>
      Space.pair (Space.first _ _) (Hom.comp (inner.realEnv tgtEnv.2) (Space.second _ _))
  | _, _, _, .pure _ inner, tgtEnv =>
      Space.pair (Hom.constant _ _ tgtEnv.1) (inner.realEnv tgtEnv.2)

theorem PrefixHole.weakenDummy_assemble {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} (ph : PrefixHole tree base tablesTy src tgt)
    (outerTables : Ty) (tgtEnv : (Space.Types.environment tgt).Carrier)
    (proj : Hom (Space.Types.space (.arrow .unit outerTables)) (Space.Types.space tablesTy))
    (m : (Space.Types.space (.arrow .unit outerTables)).Carrier) :
    ∀ {ty : Ty} (v : Var src ty),
      Space.Types.lookup (ph.weakenDummy (bundleCarried outerTables tree.ty).table v)
        (ph.assemble outerTables tgtEnv proj m) =
      Space.Types.lookup v (ph.realEnv tgtEnv (proj m)) := by
  induction ph with
  | nil =>
      intro ty v; rfl
  | table key result inner ih =>
      intro ty v
      cases v with
      | head => rfl
      | tail v => exact ih tgtEnv.2 (Hom.comp (Space.second _ _) proj) v
  | pure bound inner ih =>
      intro ty v
      cases v with
      | head => rfl
      | tail v => exact ih tgtEnv.2 proj v

theorem PrefixHole.lowered_toHole {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} (ph : PrefixHole tree base tablesTy src tgt)
    (outerTables : Ty) (tgtEnv : (Space.Types.environment tgt).Carrier) :
    Sound.lowered (ph.toHole outerTables) tgtEnv =
      match ph with
      | .nil => tgtEnv
      | .table _ _ inner => Sound.lowered (inner.toHole outerTables) tgtEnv.2
      | .pure _ inner => Sound.lowered (inner.toHole outerTables) tgtEnv.2 := by
  cases ph with
  | nil => exact Sound.lowered_here tgtEnv
  | table _ _ inner => exact Sound.lowered_reading (inner.toHole outerTables) _ _ tgtEnv.1 tgtEnv.2
  | pure bound inner =>
      refine Safe.Substitution.environment_ext _ _ fun v => ?_
      exact (Space.Traversal.lookup_assemble
          (fun {_} w => Space.Types.lookup ((Hole.there bound (inner.toHole outerTables)).lower w)) v tgtEnv).trans
        (Space.Traversal.lookup_assemble
          (fun {_} w => Space.Types.lookup ((inner.toHole outerTables).lower w)) v tgtEnv.2).symm

/-- Extract the base environment from a target environment of `PrefixHole`. -/
noncomputable def PrefixHole.baseOf {tree : StoreTree} {base : Ctx} :
    {tablesTy : Ty} → {src tgt : Ctx} → PrefixHole tree base tablesTy src tgt →
    (Space.Types.environment tgt).Carrier → (Space.Types.environment base).Carrier
  | _, _, _, .nil, env => env
  | _, _, _, .table _ _ inner, env => inner.baseOf env.2
  | _, _, _, .pure _ inner, env => inner.baseOf env.2

theorem PrefixHole.lowered_eq_baseOf {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} (ph : PrefixHole tree base tablesTy src tgt)
    (outerTables : Ty) (tgtEnv : (Space.Types.environment tgt).Carrier) :
    Sound.lowered (ph.toHole outerTables) tgtEnv = ph.baseOf tgtEnv := by
  induction ph with
  | nil => exact Sound.lowered_here tgtEnv
  | table _ _ inner ih =>
      exact (Sound.lowered_reading (inner.toHole outerTables) _ _ tgtEnv.1 tgtEnv.2).trans (ih tgtEnv.2)
  | pure _ inner ih =>
      rw [PrefixHole.lowered_toHole]
      exact ih tgtEnv.2

/-- Every `table` entry in a `PrefixHole` satisfies `V` under `(liftMaterial realize, world)`
iff each fetch simulates reading its projected table at every store. -/
theorem PrefixHole.related_lift_tail {tree : StoreTree} {base : Ctx}
    {outerTables tablesTy extraTy : Ty} {src tgt : Ctx} {k0 r0 : Ty}
    (ph : PrefixHole tree base tablesTy src tgt) (p0 : Slot tree k0 r0)
    (realize : Hom (Sound.StoreSpace tree.ty) (SFinite.object (Space.Types.space outerTables)))
    (tail : Hom (Space.product (Space.Types.space outerTables) (Space.Types.space (Store k0 r0)))
      (SFinite.object (Space.Types.space extraTy)))
    (small wide : Simulate.World (Sound.StoreSpace tree.ty))
    (preserves : ∀ s1 s2, small.le s1 s2 → p0.read s2 = p0.read s1)
    (widens : ∀ s1 s2, small.le s1 s2 → wide.le s1 s2)
    (tgtEnv : (Space.Types.environment tgt).Carrier)
    (proj : Hom (Space.Types.space outerTables) (Space.Types.space tablesTy))
    (holds : ∀ s, Related (V (bundleCarried outerTables tree.ty) (liftMaterial realize) small)
      (ph.toHole outerTables) s tgtEnv
      (ph.assemble outerTables tgtEnv (Hom.comp proj (evalUnit outerTables)))) :
    let extRealize : Hom (Sound.StoreSpace tree.ty)
        (SFinite.object (Space.Types.space (.product extraTy outerTables))) :=
      SFinite.bindContext realize
        (SFinite.bindContext
          (Hom.comp tail (Space.pair (Space.second _ _) (Hom.comp p0.readHom (Space.first _ _))))
          (Hom.comp (SFinite.unit _) (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))
    ∀ s, Related (V (bundleCarried (.product extraTy outerTables) tree.ty) (liftMaterial extRealize) wide)
      (ph.toHole (.product extraTy outerTables)) s tgtEnv
      (ph.assemble (.product extraTy outerTables) tgtEnv
        (Hom.comp proj (Hom.comp (Space.second _ _) (evalUnit (.product extraTy outerTables))))) := by
  intro extRealize s
  induction ph with
  | nil => rfl
  | pure bound inner ih =>
      refine ⟨?_, ih tgtEnv.2 proj (fun s' => (holds s').2)⟩
      show Hom.comp (Space.first _ _) (Space.pair (Hom.constant _ _ tgtEnv.1) _) = Hom.constant _ _ tgtEnv.1
      exact Space.first_pair _ _
  | table key result inner ih =>
      refine ⟨?_, ih tgtEnv.2 (Hom.comp (Space.second _ _) proj) (fun s' => by
        have h : Related (V (bundleCarried outerTables tree.ty) (liftMaterial realize) small)
            (inner.toHole outerTables) s' tgtEnv.2
            (Hom.comp (Space.second _ _)
              (Space.pair (Hom.comp (Space.first _ _) (Hom.comp proj (evalUnit outerTables)))
                (inner.assemble outerTables tgtEnv.2
                  (Hom.comp (Space.second _ _) (Hom.comp proj (evalUnit outerTables)))))) :=
          (holds s').2
        rw [Space.second_pair] at h
        exact h)⟩
      show V (bundleCarried (.product extraTy outerTables) tree.ty) (liftMaterial extRealize) wide
        (tableLatent key result) (tableLatent_passing tree.ty key result)
        (Hom.comp (Space.first _ _) (Space.pair (Hom.comp (Space.first _ _) _) _)) tgtEnv.1 s
      rw [Space.first_pair]
      refine tableV_of_square fun later _ k => ?_
      have oldV : V (bundleCarried outerTables tree.ty) (liftMaterial realize) small
          (tableLatent key result) (tableLatent_passing tree.ty key result)
          (Hom.comp (Space.first _ _) (Hom.comp proj (evalUnit outerTables))) tgtEnv.1 later := by
        have h : V (bundleCarried outerTables tree.ty) (liftMaterial realize) small
            (tableLatent key result) (tableLatent_passing tree.ty key result)
            (Hom.comp (Space.first _ _)
              (Space.pair (Hom.comp (Space.first _ _) (Hom.comp proj (evalUnit outerTables))) _))
            tgtEnv.1 later :=
          (holds later).1
        rw [Space.first_pair] at h
        exact h
      let readHom : Hom (Space.Types.space outerTables) (Space.Types.space result) :=
        Hom.comp (Space.evaluate _ _)
          (Space.pair (Hom.comp (Space.first _ _) proj) (Hom.constant _ _ k))
      have readEq :
          (Values.applyFamily
            (carried := bundleCarried outerTables tree.ty)
            (Hom.comp (Space.first _ _) (Hom.comp proj (evalUnit outerTables)))
            (Hom.constant _ _ k) :
              Hom (Sound.TableSpace (bundleCarried outerTables tree.ty)) (Space.Types.space result)) =
          Hom.comp readHom (evalUnit outerTables) :=
        Hom.ext fun _ => rfl
      have readEq2 :
          (Values.applyFamily
            (carried := bundleCarried (.product extraTy outerTables) tree.ty)
            (Hom.comp (Space.first _ _)
              (Hom.comp proj (Hom.comp (Space.second _ _) (evalUnit (.product extraTy outerTables)))))
            (Hom.constant _ _ k) :
              Hom (Sound.TableSpace (bundleCarried (.product extraTy outerTables) tree.ty))
                (Space.Types.space result)) =
          Hom.comp readHom (Hom.comp (Space.second _ _) (evalUnit (.product extraTy outerTables))) :=
        Hom.ext fun _ => rfl
      rw [readEq2]
      intro Observed continuation continuation' rel
      refine square_lift_tail p0 realize tail small wide preserves widens readHom
        (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp tgtEnv.1 (Space.pairLeft _ _ k)))
        later ?_ continuation continuation' rel
      rw [← readEq]
      exact square_of_tableV oldV k

/-! ### Extension theorems: `mem`, `memRec`, and pure `let` -/

/-- Semantic invariant for a compiled prefix of a spine on `base` sharing `tree`. -/
structure PrefixInvariant (tree : StoreTree) (base : Ctx)
    (tablesTy : Ty) (src tgt : Ctx) (ph : PrefixHole tree base tablesTy src tgt)
    (active : List (List Bool)) where
  realize : (Space.Types.environment base).Carrier →
    Hom (Sound.StoreSpace tree.ty) (SFinite.object (Space.Types.space tablesTy))
  realize_prob : ∀ baseEnv s, (realize baseEnv s).val.IsProbability
  realize_indep : ∀ baseEnv s1 s2,
    (∀ {k r : Ty} (slot : Slot tree k r), slot.path ∈ active → slot.read s1 = slot.read s2) →
    realize baseEnv s1 = realize baseEnv s2
  tgtEnv : (Space.Types.environment base).Carrier → (Space.Types.environment tgt).Carrier
  baseOf_tgtEnv : ∀ baseEnv, ph.baseOf (tgtEnv baseEnv) = baseEnv
  related : ∀ baseEnv s,
    Related (V (bundleCarried tablesTy tree.ty) (liftMaterial (realize baseEnv)) (treeWorld tree active))
      (ph.toHole tablesTy) s (tgtEnv baseEnv)
      (ph.assemble tablesTy (tgtEnv baseEnv) (evalUnit tablesTy))

/-- Base invariant for the empty prefix. -/
noncomputable def PrefixInvariant.nil (tree : StoreTree) (base : Ctx) :
    PrefixInvariant tree base .unit base base .nil [] where
  realize _ := Hom.constant _ _ (SFinite.pure _ ())
  realize_prob _ _ := SFinite.pure_probability _ _
  realize_indep _ _ _ _ := rfl
  tgtEnv baseEnv := baseEnv
  baseOf_tgtEnv _ := rfl
  related _ _ := rfl

/-- Extend a `PrefixInvariant` with a non-recursive `mem` table at fresh slot `p0`. -/
noncomputable def PrefixInvariant.extendMem {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)}
    (inv : PrefixInvariant tree base tablesTy src tgt ph active)
    {key result : Ty} (p0 : Slot tree key result) (fresh : p0.path ∉ active)
    (keyed : Key key) (firstOrder : Syntax.FirstOrder result)
    (body : Code (key :: src) .prob result) (bodySafe : Safe body Measure.Set.univ)
    (body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty))
    (bodySafe' : Safe body' Measure.Set.univ)
    (bodyTranslates : TranslatesAtWith (base := base) none
      (.there key (ph.toHole tablesTy)) .reads (Latent.fill .pure result)
      (Latent.passing_fill_pure tree.ty result)
      (body.rename (Renaming.lift (ph.weakenDummy (bundleCarried tablesTy tree.ty).table))) body') :
    PrefixInvariant tree base (.product (.arrow key result) tablesTy)
      (.arrow key result :: src) (FetchS tree.ty key result :: tgt)
      (.table key result ph) (p0.path :: active) := by
  let fetchVal : Val tgt (FetchS tree.ty key result) := memFetchVal p0 keyed body' bodySafe'
  have fetchValSafe : Safe fetchVal Measure.Set.univ :=
    Safe.lam (Safe.thunk (memFetchCode_safe p0 keyed bodySafe'))
  let tail : (Space.Types.environment base).Carrier →
      Hom (Space.product (Space.Types.space tablesTy) (Space.Types.space (Store key result)))
        (SFinite.object (Space.Types.space (.arrow key result))) := fun baseEnv =>
    SFinite.bindContext
      (Hom.comp (Sound.tableLaw keyed firstOrder body bodySafe)
        (Hom.comp (ph.realEnv (inv.tgtEnv baseEnv)) (Space.first _ _)))
      (Hom.comp (SFinite.unit _)
        (Sound.overlaid keyed (Hom.comp (Space.second _ _) (Space.first _ _)) (Space.second _ _)))
  let extRealize : (Space.Types.environment base).Carrier →
      Hom (Sound.StoreSpace tree.ty) (SFinite.object (Space.Types.space (.product (.arrow key result) tablesTy))) :=
    fun baseEnv =>
      SFinite.bindContext (inv.realize baseEnv)
        (SFinite.bindContext
          (Hom.comp (tail baseEnv) (Space.pair (Space.second _ _) (Hom.comp p0.readHom (Space.first _ _))))
          (Hom.comp (SFinite.unit _) (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))
  have extProb : ∀ baseEnv s, (extRealize baseEnv s).val.IsProbability := fun baseEnv s => by
    dsimp only [extRealize]
    rw [SFinite.bindContext_apply]
    apply SFinite.bind_probability _ _ (inv.realize_prob baseEnv s)
    intro prev
    rw [bindContext_curry_apply]
    apply SFinite.bind_probability
    · dsimp only [tail]
      rw [bindContext_comp_apply]
      apply SFinite.bind_probability
      · show (Sound.tableLaw keyed firstOrder body bodySafe (ph.realEnv (inv.tgtEnv baseEnv) prev)).val.IsProbability
        rw [Sound.tableLaw_apply]
        exact SFinite.ofProbability_probability _
      · intro _
        exact SFinite.pure_probability _ _
    · intro _
      exact SFinite.pure_probability _ _
  have extIndep : ∀ baseEnv s1 s2,
      (∀ {k r : Ty} (slot : Slot tree k r), slot.path ∈ p0.path :: active → slot.read s1 = slot.read s2) →
      extRealize baseEnv s1 = extRealize baseEnv s2 := fun baseEnv s1 s2 agree => by
    dsimp only [extRealize]
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    refine SFinite.bind_congr (inv.realize_indep baseEnv s1 s2 fun slot hmem => agree slot (List.mem_cons_of_mem _ hmem))
      fun prev => ?_
    rw [bindContext_curry_apply, bindContext_curry_apply]
    have p0Eq : p0.readHom s1 = p0.readHom s2 := by
      rw [p0.readHom_apply, p0.readHom_apply]
      exact agree p0 List.mem_cons_self
    refine SFinite.bind_congr ?_ fun tbl => rfl
    show tail baseEnv (prev, p0.readHom s1) = tail baseEnv (prev, p0.readHom s2)
    rw [p0Eq]
  let prevModel : Typed.Model (bundleCarried tablesTy tree.ty) base :=
    { realize := fun b => liftMaterial (inv.realize b)
      world := fun _ => treeWorld tree active
      admits := fun _ => True }
  have bodySim := Typed.code_fundamental_noRead prevModel
    (fun b s => liftMaterial_prob (inv.realize_prob b) s) bodyTranslates
  refine
    { realize := extRealize
      realize_prob := extProb
      realize_indep := extIndep
      tgtEnv := fun baseEnv => (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv), inv.tgtEnv baseEnv)
      baseOf_tgtEnv := inv.baseOf_tgtEnv
      related := fun baseEnv s => ?_ }
  have liftedOld := ph.related_lift_tail p0 (inv.realize baseEnv) (tail baseEnv)
    (treeWorld tree active) (treeWorld tree (p0.path :: active))
    (fun s1 s2 h => by
      have h0 := h p0
      simp only [fresh, ↓reduceIte] at h0
      exact h0)
    (fun s1 s2 h => treeWorld_le_cons p0 h)
    (inv.tgtEnv baseEnv) (Hom.identity _)
    (fun s' => by
      rw [Hom.identity_left]
      exact inv.related baseEnv s')
    s
  refine ⟨?_, by
    change Related (V (bundleCarried (.product (.arrow key result) tablesTy) tree.ty)
        (liftMaterial (extRealize baseEnv)) (treeWorld tree (p0.path :: active)))
      (ph.toHole (.product (.arrow key result) tablesTy)) s (inv.tgtEnv baseEnv)
      (Hom.comp (Space.second _ _)
        (Space.pair (Hom.comp (Space.first _ _) (evalUnit _))
          (ph.assemble (.product (.arrow key result) tablesTy) (inv.tgtEnv baseEnv)
            (Hom.comp (Space.second _ _) (evalUnit _)))))
    rw [Space.second_pair]
    rw [Hom.identity_left] at liftedOld
    exact liftedOld⟩
  show V (bundleCarried (.product (.arrow key result) tablesTy) tree.ty)
    (liftMaterial (extRealize baseEnv)) (treeWorld tree (p0.path :: active))
    (tableLatent key result) (tableLatent_passing tree.ty key result)
    (Hom.comp (Space.first _ _) (Space.pair (Hom.comp (Space.first _ _) (evalUnit _)) _))
    (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv)) s
  rw [Space.first_pair]
  refine tableV_of_square fun later _ point => ?_
  intro Observed continuation continuation' related
  have fetchEq :
      (Hom.comp (Space.Monad.Laws.embed .prob _)
        (Hom.comp (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv))
          (Space.pairLeft _ _ point))) later =
      Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning (memFetchCode p0 keyed body') (memFetchCode_safe p0 keyed bodySafe')
          ((point, later), inv.tgtEnv baseEnv)) := by
    refine congrArg (Space.Monad.Laws.embed .prob _).toFun ?_
    exact (Safe.Values.lam_apply _ fetchValSafe (Safe.thunk (memFetchCode_safe p0 keyed bodySafe'))
        (inv.tgtEnv baseEnv) (point, later)).trans
      (Safe.Values.thunk_apply _ _ (memFetchCode_safe p0 keyed bodySafe') ((point, later), inv.tgtEnv baseEnv))
  rw [Recursive.sourceRun_read]
  unfold Simulate.targetRun
  rw [fetchEq]
  cases read : Keyed.cacheRead (Recursive.entries (p0.read later)) point with
  | inl held =>
      rw [memFetchCode_hit p0 keyed bodySafe' point later (inv.tgtEnv baseEnv) held read, SFinite.pure_bind]
      have relAt := related (Hom.constant _ _ held) held later
        ((treeWorld tree (p0.path :: active)).refl later) rfl
      refine Eq.trans ?_ relAt
      rw [liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
      dsimp only [extRealize]
      rw [SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun prev => ?_
      rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc, SFinite.bind_assoc]
      dsimp only [tail]
      rw [bindContext_comp_apply, SFinite.bind_assoc, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun tbl => ?_
      simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
        curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
      rw [Sound.overlaid_apply]
      simp only [Hom.comp_apply, first_hom_apply, second_hom_apply]
      rw [p0.readHom_apply]
      change continuation (Cache.Keyed.overlay keyed (Recursive.entries (p0.read later)) tbl point,
          constArrow (.product (.arrow key result) tablesTy)
            (Cache.Keyed.overlay keyed (Recursive.entries (p0.read later)) tbl, prev)) =
        continuation (held,
          constArrow (.product (.arrow key result) tablesTy)
            (Cache.Keyed.overlay keyed (Recursive.entries (p0.read later)) tbl, prev))
      rw [Cache.Keyed.overlay_hit keyed tbl read]
  | inr hidden =>
      cases hidden
      rw [memFetchCode_miss p0 keyed bodySafe' point later (inv.tgtEnv baseEnv) read, SFinite.bind_assoc]
      let renamedSafe := Safe.rename body (Renaming.lift (ph.weakenDummy (bundleCarried tablesTy tree.ty).table)) bodySafe
      have loweredEq : Sound.lowered (.there key (ph.toHole tablesTy)) (point, inv.tgtEnv baseEnv) = baseEnv := by
        have step1 : Sound.lowered (.there key (ph.toHole tablesTy)) (point, inv.tgtEnv baseEnv) =
            Sound.lowered (ph.toHole tablesTy) (inv.tgtEnv baseEnv) := by
          refine Safe.Substitution.environment_ext _ _ fun v => ?_
          exact (Space.Traversal.lookup_assemble
              (fun {_} w => Space.Types.lookup ((Hole.there key (ph.toHole tablesTy)).lower w)) v
              (point, inv.tgtEnv baseEnv)).trans
            (Space.Traversal.lookup_assemble
              (fun {_} w => Space.Types.lookup ((ph.toHole tablesTy).lower w)) v
              (inv.tgtEnv baseEnv)).symm
        exact step1.trans ((ph.lowered_eq_baseOf tablesTy (inv.tgtEnv baseEnv)).trans (inv.baseOf_tgtEnv baseEnv))
      have bodySq := @bodySim renamedSafe bodySafe' (point, inv.tgtEnv baseEnv) trivial later
        (Space.pair (Hom.constant _ _ point) (ph.assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy)))
        (by
          rw [loweredEq]
          exact Related.there point (inv.related baseEnv later))
      rw [loweredEq] at bodySq
      let bodyCont : Hom (Space.product (Space.Types.space result)
          (Sound.TableSpace (bundleCarried tablesTy tree.ty))) (SFinite.object Observed) :=
        SFinite.bindContext
          (Hom.comp (Sound.tableLaw keyed firstOrder body bodySafe)
            (Hom.comp (ph.realEnv (inv.tgtEnv baseEnv))
              (Hom.comp (evalUnit tablesTy) (Space.second _ _))))
          (Hom.comp continuation
            (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
              (Hom.comp (constArrow (.product (.arrow key result) tablesTy))
                (Space.pair
                  (Sound.overlaid keyed
                    (Hom.comp (Cache.Keyed.appendHom (Recursive.entries (p0.read later)) point)
                      (Hom.comp (Space.first _ _) (Space.first _ _)))
                    (Space.second _ _))
                  (Hom.comp (evalUnit tablesTy) (Hom.comp (Space.second _ _) (Space.first _ _)))))))
      have bodyRun := Simulate.Square.mono (wider := Simulate.Realizes (Space.first _ _))
        (fun v v' after rel => (V.pure (carried := bundleCarried tablesTy tree.ty)
          (liftMaterial (inv.realize baseEnv)) (treeWorld tree active) v v' after).mp rel)
        bodySq bodyCont (Hom.comp continuation' (appendedSlot p0 point))
        (fun v v' after grown realizes => by
          subst realizes
          have pSame : p0.read after = p0.read later := by
            have h0 := grown p0
            simp only [fresh, ↓reduceIte] at h0
            exact h0
          have relApp := related (Hom.constant _ _ v') v'
            (p0.write after (Recursive.appendStore (p0.read after) point v'))
            (treeWorld_append_mem p0 fresh grown point v') rfl
          refine Eq.trans ?_ (relApp.trans ?_)
          · rw [liftMaterial_apply, liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
            dsimp only [extRealize]
            rw [SFinite.bindContext_apply, SFinite.bind_assoc]
            have realEq : inv.realize baseEnv after =
                inv.realize baseEnv (p0.write after (Recursive.appendStore (p0.read after) point v')) :=
              inv.realize_indep baseEnv _ _ fun slot hmem =>
                (p0.read_write_other slot (fun eq => fresh (eq ▸ hmem)) after _).symm
            refine SFinite.bind_congr realEq fun prev => ?_
            rw [extend_unit_apply, extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc]
            dsimp only [bodyCont, tail]
            rw [bindContext_comp_apply, bindContext_comp_apply, SFinite.bind_assoc]
            refine SFinite.bind_congr rfl fun tbl => ?_
            simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
              curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
            rw [Sound.overlaid_apply, Sound.overlaid_apply]
            simp only [Hom.comp_apply, first_hom_apply, second_hom_apply]
            rw [p0.readHom_apply, p0.read_write_same, pSame]
            change continuation (v', constArrow (.product (.arrow key result) tablesTy)
                (Cache.Keyed.overlay keyed (Sound.entries (Cache.Keyed.appendHom (Recursive.entries (p0.read later)) point v')) tbl, prev)) =
              continuation (v', constArrow (.product (.arrow key result) tablesTy)
                (Cache.Keyed.overlay keyed (Sound.entries (Recursive.appendStore (p0.read later) point v')) tbl, prev))
            unfold Sound.entries Recursive.appendStore
            rw [Cache.Keyed.appendHom_apply, FirstOrder.List.decode_encode, FirstOrder.List.decode_encode]
            rfl
          · show continuation' _ = continuation' (appendedSlot p0 point (v', after))
            rw [appendedSlot_apply])
      refine Eq.trans ?_ (bodyRun.trans ?_)
      · rw [liftMaterial_apply, SFinite.bind_assoc]
        unfold Simulate.sourceRun
        rw [liftMaterial_apply, SFinite.bind_assoc]
        dsimp only [extRealize]
        rw [SFinite.bindContext_apply, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun prev => ?_
        rw [extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc, extend_unit_apply]
        have renameEq :
            Safe.Meaning.meaning
              (body.rename (Renaming.lift (ph.weakenDummy (bundleCarried tablesTy tree.ty).table)))
              renamedSafe (point, ph.assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev)) =
            Safe.Meaning.meaning body bodySafe (point, ph.realEnv (inv.tgtEnv baseEnv) prev) := by
          refine Safe.Meaning.rename_at body bodySafe _ renamedSafe _ _ fun v => ?_
          cases v with
          | head => rfl
          | tail v => exact ph.weakenDummy_assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev) v
        dsimp only [tail]
        rw [bindContext_comp_apply, SFinite.bind_assoc, SFinite.bindContext_apply]
        change SFinite.bind (Sound.tableLaw keyed firstOrder body bodySafe (ph.realEnv (inv.tgtEnv baseEnv) prev)) _ =
          SFinite.bind (Space.Monad.Laws.embed .prob _
            (Safe.Meaning.meaning _ renamedSafe
              (point, ph.assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev)))) _
        rw [renameEq]
        let kPrev : Hom (Space.product (Space.Types.space result) (Space.Types.space (.arrow key result)))
            (SFinite.object Observed) :=
          Hom.comp continuation
            (Space.pair (Space.first _ _)
              (Hom.comp (constArrow (.product (.arrow key result) tablesTy))
                (Space.pair (Space.second _ _) (Hom.constant _ _ prev))))
        have lazy := FirstOrder.MemoCache.Keyed.lazyRead keyed firstOrder
          (Safe.Meaning.meaning body bodySafe) (ph.realEnv (inv.tgtEnv baseEnv) prev) point
          (Sound.missKernel keyed (p0.read later) point kPrev)
          fun val tbl other agree => by
            rw [Sound.missKernel_apply, Sound.missKernel_apply,
              Cache.Keyed.overlay_append_agree keyed (Sound.entries (p0.read later)) _ val agree]
        refine Eq.trans ?_ (lazy.trans ?_)
        · rw [Sound.tableLaw_apply]
          refine SFinite.bind_congr rfl fun tbl => ?_
          simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
            curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
          rw [Sound.overlaid_apply, Sound.missKernel_apply]
          simp only [Hom.comp_apply, first_hom_apply, second_hom_apply]
          rw [p0.readHom_apply]
          change continuation (Cache.Keyed.overlay keyed (Recursive.entries (p0.read later)) tbl point,
              constArrow (.product (.arrow key result) tablesTy)
                (Cache.Keyed.overlay keyed (Recursive.entries (p0.read later)) tbl, prev)) =
            kPrev (tbl point, Cache.Keyed.overlay keyed (Recursive.entries (p0.read later) ++ [(point, tbl point)]) tbl)
          rw [Cache.Keyed.overlay_append_self keyed, Cache.Keyed.overlay_miss keyed tbl read]
          rfl
        · refine SFinite.bind_congr rfl fun val => ?_
          dsimp only [bodyCont]
          simp only [Hom.comp_apply, curry_apply, SFinite.bindContext_apply, second_hom_apply]
          refine SFinite.bind_congr (Sound.tableLaw_apply keyed firstOrder body bodySafe _).symm fun tbl => ?_
          simp only [Hom.comp_apply, curry_apply, pair_hom_apply, first_hom_apply, second_hom_apply]
          rw [Sound.missKernel_apply, Sound.overlaid_apply]
          simp only [Hom.comp_apply, first_hom_apply, second_hom_apply]
          change continuation (val, constArrow (.product (.arrow key result) tablesTy)
              (Cache.Keyed.overlay keyed (List.append (Sound.entries (p0.read later)) [(point, val)]) tbl, prev)) =
            continuation (val, constArrow (.product (.arrow key result) tablesTy)
              (Cache.Keyed.overlay keyed (Sound.entries (Cache.Keyed.appendHom (Recursive.entries (p0.read later)) point val)) tbl, prev))
          unfold Sound.entries
          rw [Cache.Keyed.appendHom_apply, FirstOrder.List.decode_encode]
          rfl
      · unfold Simulate.targetRun
        refine SFinite.bind_congr rfl fun outcome => ?_
        show _ = SFinite.bind (SFinite.pure _ (appendedSlot p0 point outcome)) continuation'
        rw [SFinite.pure_bind]
        rfl

/-- Extend a `PrefixInvariant` with a pure `bind (ret v)` binding (`Hole.there`). -/
noncomputable def PrefixInvariant.extendPure {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)}
    (inv : PrefixInvariant tree base tablesTy src tgt ph active)
    {bound : Ty} (val' : Val tgt bound) (valSafe' : Safe val' Measure.Set.univ) :
    PrefixInvariant tree base tablesTy (bound :: src) (bound :: tgt) (.pure bound ph) active := by
  refine
    { realize := inv.realize
      realize_prob := inv.realize_prob
      realize_indep := inv.realize_indep
      tgtEnv := fun baseEnv => (Safe.Meaning.meaning val' valSafe' (inv.tgtEnv baseEnv), inv.tgtEnv baseEnv)
      baseOf_tgtEnv := inv.baseOf_tgtEnv
      related := fun baseEnv s => Related.there _ (inv.related baseEnv s) }

/-- Extend a `PrefixInvariant` with a recursive `memRec` table at fresh slot `p0`. -/
noncomputable def PrefixInvariant.extendMemRec {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)}
    (inv : PrefixInvariant tree base tablesTy src tgt ph active)
    {key result rankTy : Ty} (p0 : Slot tree key result) (fresh : p0.path ∉ active)
    (keyed : Key key) (output : Syntax.FirstOrder result)
    (order : RankType rankTy) (rank : Val [key] rankTy)
    (rankSafe : Safe rank Measure.Set.univ) (pure : Pure rank)
    (body : Code (key :: Recursive.Masked key result :: src) .prob result)
    (bodySafe : Safe body Measure.Set.univ)
    (body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty))
    (bodySafe' : Safe body' Measure.Set.univ)
    (bodyTranslates : TranslatesAtWith (base := base) none
      (.there key (.reading (tableLatent key (.sum .unit result))
        (tableLatent_passing tree.ty key (.sum .unit result))
        (ph.toHole (.product (Recursive.Masked key result) tablesTy))))
      .reads (Latent.fill .pure result) (Latent.passing_fill_pure tree.ty result)
      (body.rename (Renaming.lift (Renaming.lift (ph.weakenDummy
        (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty).table))))
      body') :
    PrefixInvariant tree base (.product (.arrow key result) tablesTy)
      (.arrow key result :: src) (FetchS tree.ty key result :: tgt)
      (.table key result ph) (p0.path :: active) := by
  let fetchVal : Val tgt (FetchS tree.ty key result) :=
    memRecFetchVal p0 keyed order rank rankSafe body' bodySafe'
  have fetchCodeSafe := memRecFetchCode_safe p0 keyed order rank rankSafe bodySafe'
  have fetchValSafe : Safe fetchVal Measure.Set.univ :=
    Safe.lam (Safe.thunk fetchCodeSafe)
  let tail : (Space.Types.environment base).Carrier →
      Hom (Space.product (Space.Types.space tablesTy) (Space.Types.space (Store key result)))
        (SFinite.object (Space.Types.space (.arrow key result))) := fun baseEnv =>
    Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp
        (Space.RecursiveMemo.residual keyed output (order.order Carrier.Base.base)
          (Recursive.rankOf rank) (Safe.Meaning.meaning body bodySafe))
        (Space.pair (Hom.comp (ph.realEnv (inv.tgtEnv baseEnv)) (Space.first _ _))
          (Hom.comp (Recursive.clamp keyed) (Space.second _ _))))
  let extRealize : (Space.Types.environment base).Carrier →
      Hom (Sound.StoreSpace tree.ty) (SFinite.object (Space.Types.space (.product (.arrow key result) tablesTy))) :=
    fun baseEnv =>
      SFinite.bindContext (inv.realize baseEnv)
        (SFinite.bindContext
          (Hom.comp (tail baseEnv) (Space.pair (Space.second _ _) (Hom.comp p0.readHom (Space.first _ _))))
          (Hom.comp (SFinite.unit _) (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))
  have extProb : ∀ baseEnv s, (extRealize baseEnv s).val.IsProbability := fun baseEnv s => by
    dsimp only [extRealize]
    rw [SFinite.bindContext_apply]
    apply SFinite.bind_probability _ _ (inv.realize_prob baseEnv s)
    intro prev
    rw [bindContext_curry_apply]
    apply SFinite.bind_probability
    · exact SFinite.ofProbability_probability _
    · intro _
      exact SFinite.pure_probability _ _
  have extIndep : ∀ baseEnv s1 s2,
      (∀ {k r : Ty} (slot : Slot tree k r), slot.path ∈ p0.path :: active → slot.read s1 = slot.read s2) →
      extRealize baseEnv s1 = extRealize baseEnv s2 := fun baseEnv s1 s2 agree => by
    dsimp only [extRealize]
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    refine SFinite.bind_congr (inv.realize_indep baseEnv s1 s2 fun slot hmem => agree slot (List.mem_cons_of_mem _ hmem))
      fun prev => ?_
    rw [bindContext_curry_apply, bindContext_curry_apply]
    have p0Eq : p0.readHom s1 = p0.readHom s2 := by
      rw [p0.readHom_apply, p0.readHom_apply]
      exact agree p0 List.mem_cons_self
    refine SFinite.bind_congr ?_ fun tbl => rfl
    show tail baseEnv (prev, p0.readHom s1) = tail baseEnv (prev, p0.readHom s2)
    rw [p0Eq]
  let fetchRankHomS : Hom (Space.Types.space (FetchStateS tree.ty key)) (Space.Types.space rankTy) :=
    Hom.comp (Safe.meaningOn (fetchRankS tree.ty rank) Measure.Set.univ (fetchRankS_safe tree.ty rank rankSafe))
      (Safe.Region.closedState (FetchStateS tree.ty key))
  let fetchBodyHomS :
      Hom (Space.product (Space.Types.space (FetchStateS tree.ty key))
          (Space.product (Space.Types.space (AgainS tree.ty key result))
            (Safe.Region.space (Measure.Set.univ : Safe.Region (FetchStateS tree.ty key :: tgt)))))
        (Space.Monad.laws .prob (Space.Types.space (.product result tree.ty))) :=
    Hom.comp (Safe.meaningOn (memRecStep p0 keyed body') _
        (Safe.safe_restrict _ (fun _ _ => trivial) (memRecStep_safe p0 keyed bodySafe')))
      (Safe.Region.foldMap (Measure.Set.univ : Safe.Region (FetchStateS tree.ty key :: tgt))
        (AgainS tree.ty key result) (FetchStateS tree.ty key))
  let rankFetchFn (baseEnv : (Space.Types.environment base).Carrier)
      (outerState : (Space.Types.space (FetchStateS tree.ty key)).Carrier) :
      Hom (Space.Types.space (FetchStateS tree.ty key))
        (Space.Monad.laws .prob (Space.Types.space (.product result tree.ty))) :=
    Hom.comp (Space.Ranking.rankFixStates order .prob fetchRankHomS fetchBodyHomS)
      (Space.pair (Hom.identity _) (Hom.constant _ _ ⟨(outerState, inv.tgtEnv baseEnv), trivial⟩))
  let rankFetchMaskFn (baseEnv : (Space.Types.environment base).Carrier)
      (outerState : (Space.Types.space (FetchStateS tree.ty key)).Carrier)
      (st : (Space.Types.space (FetchStateS tree.ty key)).Carrier) :
      (Space.Types.space (AgainS tree.ty key result)).Carrier :=
    Space.Ranking.rankMask order .prob (.product result tree.ty) fetchRankHomS
      (Hom.comp (Space.Ranking.wrapResult .prob (.product result tree.ty))
        (Space.Ranking.rankFixStates order .prob fetchRankHomS fetchBodyHomS))
      (st, ⟨(outerState, inv.tgtEnv baseEnv), trivial⟩)
  have rankFixAt_eq : ∀ (baseEnv : (Space.Types.environment base).Carrier)
      (state : (Space.Types.space (FetchStateS tree.ty key)).Carrier),
      (show Hom (Space.Types.space (FetchStateS tree.ty key))
          (Space.Monad.laws .prob (Space.Types.space (.product result tree.ty))) from
        Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv)) state =
      rankFetchFn baseEnv state state := by
    intro baseEnv state
    refine (Safe.Values.lam_apply _ fetchValSafe (Safe.thunk fetchCodeSafe) (inv.tgtEnv baseEnv) state).trans ?_
    refine (Safe.Values.thunk_apply _ _ fetchCodeSafe (state, inv.tgtEnv baseEnv)).trans ?_
    let pt : (Safe.Region.space (Measure.Set.univ : Safe.Region (FetchStateS tree.ty key :: tgt))).Carrier :=
      ⟨(state, inv.tgtEnv baseEnv), trivial⟩
    refine (Safe.Meaning.meaningOn_eq_meaning _ fetchCodeSafe fetchCodeSafe pt).symm.trans ?_
    refine (Safe.rankFixOn_apply order (fetchRankS tree.ty rank) (.var .head)
      (memRecStep p0 keyed body') fetchCodeSafe pt).trans ?_
    refine (Space.Ranking.rankFixValue_apply order .prob _ _ _ pt).trans ?_
    have initEq : Safe.meaningOn (Phrase.var (.head : Var (FetchStateS tree.ty key :: tgt) _))
        Measure.Set.univ fetchCodeSafe.rankFix_init pt = state :=
      (Safe.Meaning.meaningOn_eq_meaning _ (Safe.var (.head : Var (FetchStateS tree.ty key :: tgt) _))
          fetchCodeSafe.rankFix_init pt).trans
        (Safe.Values.var_apply (.head : Var (FetchStateS tree.ty key :: tgt) _) (Safe.var _)
          (state, inv.tgtEnv baseEnv))
    rw [initEq]
    rfl
  have rankFetch_unfold : ∀ baseEnv outerState st,
      rankFetchFn baseEnv outerState st =
        Safe.Meaning.meaning (memRecStep p0 keyed body') (memRecStep_safe p0 keyed bodySafe')
          (st, rankFetchMaskFn baseEnv outerState st, outerState, inv.tgtEnv baseEnv) := by
    intro baseEnv outerState st
    refine (Space.Ranking.rankFixStates_unfold order .prob fetchRankHomS fetchBodyHomS
        st ⟨(outerState, inv.tgtEnv baseEnv), trivial⟩).trans ?_
    exact Safe.Meaning.meaningOn_eq_meaning (memRecStep p0 keyed body')
      (memRecStep_safe p0 keyed bodySafe') _ _
  have fetchRankEq : ∀ (st : (Space.Types.space (FetchStateS tree.ty key)).Carrier),
      Space.Ranking.rankValue order fetchRankHomS st =
      Recursive.rankOf rank (Recursive.keyPoint keyed st.1) := by
    intro st
    have meaningEq : fetchRankHomS st = Safe.Meaning.meaning rank rankSafe (st.1, ()) :=
      (Safe.Meaning.meaningOn_eq_meaning (fetchRankS tree.ty rank)
          (fetchRankS_safe tree.ty rank rankSafe) (fetchRankS_safe tree.ty rank rankSafe)
          ⟨(st, ()), trivial⟩).trans
        (fetchRankS_apply tree.ty rank rankSafe st)
    show Space.Comparison.toAtomic order.key.firstOrder (fetchRankHomS st) = _
    rw [meaningEq]
    have related := Safe.Relation.meaning_related rank pure rankSafe (st.1, ())
      (Recursive.keyPoint keyed st.1, ())
      ⟨(FirstOrder.Values.related_iff_toAtomic keyed.firstOrder st.1 _).mpr rfl, trivial⟩
    have atomicEq := (FirstOrder.Values.related_iff_toAtomic order.key.firstOrder _ _).mp related
    rw [Phrase.eval_eq_evalV] at atomicEq
    exact atomicEq
  have rankFetch_indep : ∀ baseEnv outer1 outer2 st,
      rankFetchFn baseEnv outer1 st = rankFetchFn baseEnv outer2 st := by
    intro baseEnv outer1 outer2 st
    refine WellFounded.induction
      (C := fun st => rankFetchFn baseEnv outer1 st = rankFetchFn baseEnv outer2 st)
      (InvImage.wf (fun st' : (Space.Types.space (FetchStateS tree.ty key)).Carrier =>
        Space.Ranking.rankValue order fetchRankHomS st')
      (order.order Carrier.Base.base).wf) st ?_
    intro st ih
    rw [rankFetch_unfold baseEnv outer1 st, rankFetch_unfold baseEnv outer2 st]
    have maskEq :
        rankFetchMaskFn baseEnv outer1 st =
        rankFetchMaskFn baseEnv outer2 st := by
      refine Hom.ext fun st' => ?_
      by_cases lt : (order.order Carrier.Base.base).lt
          (Space.Ranking.rankValue order fetchRankHomS st')
          (Space.Ranking.rankValue order fetchRankHomS st)
      · have h1 := Space.Ranking.rankMask_lt order .prob (.product result tree.ty) fetchRankHomS
          (Hom.comp (Space.Ranking.wrapResult .prob (.product result tree.ty))
            (Space.Ranking.rankFixStates order .prob fetchRankHomS fetchBodyHomS))
          ⟨(outer1, inv.tgtEnv baseEnv), trivial⟩ lt
        have h2 := Space.Ranking.rankMask_lt order .prob (.product result tree.ty) fetchRankHomS
          (Hom.comp (Space.Ranking.wrapResult .prob (.product result tree.ty))
            (Space.Ranking.rankFixStates order .prob fetchRankHomS fetchBodyHomS))
          ⟨(outer2, inv.tgtEnv baseEnv), trivial⟩ lt
        exact h1.trans ((congrArg (fun x => Space.Ranking.wrapResult .prob (.product result tree.ty) x) (ih st' lt)).trans h2.symm)
      · exact (Space.Ranking.rankMask_not_lt order .prob (.product result tree.ty) fetchRankHomS _ _ lt).trans
          (Space.Ranking.rankMask_not_lt order .prob (.product result tree.ty) fetchRankHomS _ _ lt).symm
    rw [maskEq]
    refine Space.Monad.Laws.embed_injective .prob _ ?_
    obtain ⟨k0, s0⟩ := st
    cases read : Keyed.cacheRead (Recursive.entries (p0.read s0)) k0 with
    | inl held =>
        rw [memRecStep_hit p0 keyed bodySafe' k0 s0 _ outer1 (inv.tgtEnv baseEnv) held read,
            memRecStep_hit p0 keyed bodySafe' k0 s0 _ outer2 (inv.tgtEnv baseEnv) held read]
    | inr hidden =>
        cases hidden
        rw [memRecStep_miss p0 keyed bodySafe' k0 s0 _ outer1 (inv.tgtEnv baseEnv) read,
            memRecStep_miss p0 keyed bodySafe' k0 s0 _ outer2 (inv.tgtEnv baseEnv) read]
        have mfEq :
            Safe.Meaning.meaning
              (maskedFetchS (.tail (.tail .head) :
                Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                  FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result)))
              (maskedFetchS_safe _)
              ((), (k0, s0), rankFetchMaskFn baseEnv outer2 (k0, s0),
                outer1, inv.tgtEnv baseEnv) =
            Safe.Meaning.meaning
              (maskedFetchS (.tail (.tail .head) :
                Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                  FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result)))
              (maskedFetchS_safe _)
              ((), (k0, s0), rankFetchMaskFn baseEnv outer2 (k0, s0),
                outer2, inv.tgtEnv baseEnv) := by
          refine Hom.ext fun arg => ?_
          refine Space.Monad.Laws.embed_injective .prob _ ?_
          by_cases lt : (order.order Carrier.Base.base).lt
              (Space.Ranking.rankValue order fetchRankHomS arg)
              (Space.Ranking.rankValue order fetchRankHomS (k0, s0))
          · have hlt : (show Hom (Space.Types.space (FetchStateS tree.ty key))
                (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product result tree.ty)))) from
                rankFetchMaskFn baseEnv outer2 (k0, s0)) arg =
              Space.Ranking.wrapResult .prob (.product result tree.ty) (rankFetchFn baseEnv outer2 arg) :=
              Space.Ranking.rankMask_lt order .prob (.product result tree.ty) fetchRankHomS _ _ lt
            rw [maskedFetchS_inr (.tail (.tail .head) :
                  Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                    FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result))
                  ((), (k0, s0), rankFetchMaskFn baseEnv outer2 (k0, s0), outer1, inv.tgtEnv baseEnv)
                  arg (rankFetchFn baseEnv outer2 arg) hlt,
                maskedFetchS_inr (.tail (.tail .head) :
                  Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                    FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result))
                  ((), (k0, s0), rankFetchMaskFn baseEnv outer2 (k0, s0), outer2, inv.tgtEnv baseEnv)
                  arg (rankFetchFn baseEnv outer2 arg) hlt]
          · have hnlt : (show Hom (Space.Types.space (FetchStateS tree.ty key))
                (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product result tree.ty)))) from
                rankFetchMaskFn baseEnv outer2 (k0, s0)) arg =
              Space.Ranking.blankLaw .prob (.product result tree.ty) :=
              Space.Ranking.rankMask_not_lt order .prob (.product result tree.ty) fetchRankHomS _ _ lt
            rw [maskedFetchS_inl (.tail (.tail .head) :
                  Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                    FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result))
                  ((), (k0, s0), rankFetchMaskFn baseEnv outer2 (k0, s0), outer1, inv.tgtEnv baseEnv)
                  arg hnlt,
                maskedFetchS_inl (.tail (.tail .head) :
                  Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                    FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result))
                  ((), (k0, s0), rankFetchMaskFn baseEnv outer2 (k0, s0), outer2, inv.tgtEnv baseEnv)
                  arg hnlt]
        rw [mfEq]
  have fetchSim : ∀ (baseEnv : (Space.Types.environment base).Carrier)
      (bound : (Space.Types.space key).Carrier) (s : (Space.Types.space tree.ty).Carrier),
      Simulate.Square Simulate.Observation.equal (liftMaterial (extRealize baseEnv))
        (treeAtMostWorld tree active p0 keyed order rank bound)
        (Simulate.Realizes (Space.first _ _))
        (Hom.comp (SFinite.unit _)
          (Values.applyFamily
            (Hom.comp (Space.first _ _) (evalUnit (.product (.arrow key result) tablesTy)))
            (Hom.constant _ _ bound)))
        (Hom.comp (Space.Monad.Laws.embed .prob _)
          (Hom.comp (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv))
            (Space.pairLeft _ _ bound))) s := by
    intro baseEnv bound
    refine WellFounded.induction
      (C := fun bound => ∀ (s : (Space.Types.space tree.ty).Carrier),
        Simulate.Square Simulate.Observation.equal (liftMaterial (extRealize baseEnv))
          (treeAtMostWorld tree active p0 keyed order rank bound)
          (Simulate.Realizes (Space.first _ _))
          (Hom.comp (SFinite.unit _)
            (Values.applyFamily
              (Hom.comp (Space.first _ _) (evalUnit (.product (.arrow key result) tablesTy)))
              (Hom.constant _ _ bound)))
          (Hom.comp (Space.Monad.Laws.embed .prob _)
            (Hom.comp (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv))
              (Space.pairLeft _ _ bound))) s)
      (InvImage.wf (fun pt : (Space.Types.space key).Carrier =>
        Recursive.rankOf rank (Recursive.keyPoint keyed pt))
      (order.order Carrier.Base.base).wf) bound ?_
    intro bound lowerFetches s Observed continuation continuation' related
    rw [Recursive.sourceRun_read]
    unfold Simulate.targetRun
    show _ = SFinite.bind (Space.Monad.Laws.embed .prob _
      ((show Hom (Space.Types.space (FetchStateS tree.ty key))
          (Space.Monad.laws .prob (Space.Types.space (.product result tree.ty))) from
        Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv)) (bound, s))) continuation'
    rw [rankFixAt_eq baseEnv (bound, s), rankFetch_unfold baseEnv (bound, s) (bound, s)]
    cases read : Keyed.cacheRead (Recursive.entries (p0.read s)) bound with
    | inl held =>
        rw [memRecStep_hit p0 keyed bodySafe' bound s _ (bound, s) (inv.tgtEnv baseEnv) held read,
          SFinite.pure_bind]
        have relAt := related (Hom.constant _ _ held) held s
          ((treeAtMostWorld tree active p0 keyed order rank bound).refl s) rfl
        refine Eq.trans ?_ relAt
        rw [liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
        dsimp only [extRealize]
        rw [SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun prev => ?_
        rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc, SFinite.bind_assoc]
        have heldEq := Recursive.bind_held keyed output (order.order Carrier.Base.base)
          (Recursive.rankOf rank) (Safe.Meaning.meaning body bodySafe)
          (ph.realEnv (inv.tgtEnv baseEnv) prev) (Recursive.clamp keyed (p0.read s)) bound held
          (by rw [Recursive.clamp_apply, read]; rfl)
          (Hom.comp continuation
            (Space.pair (Space.first _ _)
              (Hom.comp (constArrow (.product (.arrow key result) tablesTy))
                (Space.pair (Space.second _ _) (Hom.constant _ _ prev)))))
        refine Eq.trans ?_ (heldEq.trans ?_)
        · refine SFinite.bind_congr ?_ fun tbl => ?_
          · show Space.Monad.Laws.embed .prob _ (Space.RecursiveMemo.residual _ _ _ _ _ (_, Recursive.clamp keyed (p0.readHom s))) = _
            rw [p0.readHom_apply]; rfl
          · simp only [extend_comp_apply, bind_curry_unit, bind_comp_unit]
            rfl
        · refine SFinite.bind_congr ?_ fun tbl => ?_
          · show _ = Space.Monad.Laws.embed .prob _ (Space.RecursiveMemo.residual _ _ _ _ _ (_, Recursive.clamp keyed (p0.readHom s)))
            rw [p0.readHom_apply]; rfl
          · simp only [extend_comp_apply, bind_curry_unit, bind_comp_unit]
            rfl
    | inr hidden =>
        cases hidden
        rw [memRecStep_miss p0 keyed bodySafe' bound s _ (bound, s) (inv.tgtEnv baseEnv) read,
          SFinite.bind_assoc]
        let maskVal := rankFetchMaskFn baseEnv (bound, s) (bound, s)
        let mfVal := Safe.Meaning.meaning
          (maskedFetchS (.tail (.tail .head) :
            Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
              FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result)))
          (maskedFetchS_safe _) ((), (bound, s), maskVal, (bound, s), inv.tgtEnv baseEnv)
        let bodyTail : Hom (Space.product (Space.Types.space tablesTy) (Space.Types.space (Store key result)))
            (SFinite.object (Space.Types.space (Recursive.Masked key result))) :=
          Hom.comp (Space.Monad.Laws.embed .prob _)
            (Hom.comp (Probability.map (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound)))
              (Hom.comp
                (Space.RecursiveMemo.residual keyed output (order.order Carrier.Base.base)
                  (Recursive.rankOf rank) (Safe.Meaning.meaning body bodySafe))
                (Space.pair (Hom.comp (ph.realEnv (inv.tgtEnv baseEnv)) (Space.first _ _))
                  (Hom.comp (Recursive.clamp keyed) (Space.second _ _)))))
        let bodyRealize : Hom (Sound.StoreSpace tree.ty)
            (SFinite.object (Space.Types.space (.product (Recursive.Masked key result) tablesTy))) :=
          SFinite.bindContext (inv.realize baseEnv)
            (SFinite.bindContext
              (Hom.comp bodyTail (Space.pair (Space.second _ _) (Hom.comp p0.readHom (Space.first _ _))))
              (Hom.comp (SFinite.unit _) (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))
        have bodyRealize_prob : ∀ s', (bodyRealize s').val.IsProbability := fun s' => by
          dsimp only [bodyRealize]
          rw [SFinite.bindContext_apply]
          refine SFinite.bind_probability _ _ (inv.realize_prob baseEnv s') fun _ => ?_
          rw [bindContext_curry_apply]
          exact SFinite.bind_probability _ _ (SFinite.ofProbability_probability _) fun _ =>
            SFinite.pure_probability _ _
        let bodyModel : Typed.Model (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty) base :=
          { realize := fun _ => liftMaterial bodyRealize
            world := fun _ => treeBelowWorld tree active p0 keyed order rank bound
            admits := fun _ => True }
        have bodySim := Typed.code_fundamental_noRead bodyModel
          (fun _ s' => liftMaterial_prob bodyRealize_prob s') bodyTranslates
        have liftedOld := ph.related_lift_tail p0 (inv.realize baseEnv) bodyTail
          (treeWorld tree active) (treeBelowWorld tree active p0 keyed order rank bound)
          (fun s1 s2 h => by
            have h0 := h p0
            simp only [fresh, ↓reduceIte] at h0
            exact h0)
          (fun s1 s2 h => treeWorld_le_below p0 fresh keyed order rank bound h)
          (inv.tgtEnv baseEnv) (Hom.identity _)
          (fun s' => by rw [Hom.identity_left]; exact inv.related baseEnv s') s
        have mfV : V (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty)
            (liftMaterial bodyRealize) (treeBelowWorld tree active p0 keyed order rank bound)
            (tableLatent key (.sum .unit result)) (tableLatent_passing tree.ty key (.sum .unit result))
            (Hom.comp (Space.first _ _) (evalUnit _)) mfVal s := by
          refine tableV_of_square fun later _ pt => ?_
          intro Obs k1 k2 relK
          rw [Recursive.sourceRun_read]
          unfold Simulate.targetRun
          show _ = SFinite.bind (Space.Monad.Laws.embed .prob _
            ((show Hom (Space.Types.space (FetchStateS tree.ty key))
                (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) tree.ty))) from
              mfVal) (pt, later))) k2
          by_cases below : (order.order Carrier.Base.base).lt
              (Recursive.rankOf rank (Recursive.keyPoint keyed pt))
              (Recursive.rankOf rank (Recursive.keyPoint keyed bound))
          · have maskLt : maskVal (pt, later) =
                Space.Ranking.wrapResult .prob (.product result tree.ty)
                  (rankFetchFn baseEnv (bound, s) (pt, later)) := by
              apply Space.Ranking.rankMask_lt order .prob _ fetchRankHomS _ _
              rw [fetchRankEq (pt, later), fetchRankEq (bound, s)]
              exact below
            have mfEq := maskedFetchS_inr
              (.tail (.tail .head) :
                Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                  FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result))
              ((), (bound, s), maskVal, (bound, s), inv.tgtEnv baseEnv)
              (pt, later) (rankFetchFn baseEnv (bound, s) (pt, later)) maskLt
            rw [mfEq, SFinite.bind_assoc]
            have lowSq := lowerFetches pt below later
              (Hom.comp k1
                (Space.pair (Hom.comp (Space.inr _ _) (Space.first _ _))
                  (Hom.comp (constArrow (.product (Recursive.Masked key result) tablesTy))
                    (Space.pair
                      (Hom.comp (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound))
                        (Hom.comp (Space.first _ _) (Hom.comp (evalUnit _) (Space.second _ _))))
                      (Hom.comp (Space.second _ _) (Hom.comp (evalUnit _) (Space.second _ _)))))))
              (Hom.comp k2 (Space.pair (Hom.comp (Space.inr _ _) (Space.first _ _)) (Space.second _ _)))
              (fun v v' after above realizes => by
                subst realizes
                have rk := relK (Hom.constant _ _ (Sum.inr v')) (Sum.inr v') after
                  (treeAtMost_le_below p0 keyed order rank below above) rfl
                refine Eq.trans ?_ rk
                rw [liftMaterial_apply, liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
                dsimp only [extRealize, bodyRealize]
                rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
                refine SFinite.bind_congr rfl fun prev => ?_
                rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, bindContext_curry_apply,
                  SFinite.bind_assoc, SFinite.bind_assoc]
                show SFinite.bind (SFinite.ofProbability _) _ =
                  SFinite.bind (SFinite.ofProbability (Probability.map _ _)) _
                rw [SFinite.ofProbability_map, SFinite.bind_map]
                refine SFinite.bind_congr rfl fun tbl => ?_
                simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
                  curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
                rfl)
            rw [Recursive.sourceRun_read] at lowSq
            refine Eq.trans ?_ (lowSq.trans ?_)
            · rw [liftMaterial_apply, liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
              dsimp only [extRealize, bodyRealize]
              rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
              refine SFinite.bind_congr rfl fun prev => ?_
              rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, bindContext_curry_apply,
                SFinite.bind_assoc, SFinite.bind_assoc]
              show SFinite.bind (SFinite.ofProbability (Probability.map _ _)) _ =
                SFinite.bind (SFinite.ofProbability _) _
              rw [SFinite.ofProbability_map, SFinite.bind_map]
              refine SFinite.bind_congr rfl fun tbl => ?_
              simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
                curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
              change k1 (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl pt,
                  constArrow (.product (Recursive.Masked key result) tablesTy)
                    (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl, prev)) =
                k1 (Sum.inr (tbl pt),
                  constArrow (.product (Recursive.Masked key result) tablesTy)
                    (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl, prev))
              rw [Recursive.lower_apply keyed output order rank (Recursive.keyPoint keyed bound) tbl pt,
                ite_eq_left below]
            · unfold Simulate.targetRun
              have fnEq :
                  (show Hom (Space.Types.space (FetchStateS tree.ty key))
                      (Space.Monad.laws .prob (Space.Types.space (.product result tree.ty))) from
                    Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv)) (pt, later) =
                  rankFetchFn baseEnv (bound, s) (pt, later) :=
                (rankFixAt_eq baseEnv (pt, later)).trans (rankFetch_indep baseEnv (pt, later) (bound, s) (pt, later))
              show SFinite.bind (Space.Monad.Laws.embed .prob _
                  ((show Hom (Space.Types.space (FetchStateS tree.ty key))
                      (Space.Monad.laws .prob (Space.Types.space (.product result tree.ty))) from
                    Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv)) (pt, later))) _ = _
              rw [fnEq]
              refine SFinite.bind_congr rfl fun outcome => ?_
              rw [extend_comp_apply, shownS_apply, SFinite.pure_bind]
              rfl
          · have maskNotLt : maskVal (pt, later) =
                Space.Ranking.blankLaw .prob (.product result tree.ty) := by
              apply Space.Ranking.rankMask_not_lt order .prob _ fetchRankHomS _ _
              rw [fetchRankEq (pt, later), fetchRankEq (bound, s)]
              exact below
            have mfEq := maskedFetchS_inl
              (.tail (.tail .head) :
                Var (.unit :: FetchStateS tree.ty key :: AgainS tree.ty key result ::
                  FetchStateS tree.ty key :: tgt) (AgainS tree.ty key result))
              ((), (bound, s), maskVal, (bound, s), inv.tgtEnv baseEnv)
              (pt, later) maskNotLt
            rw [mfEq, SFinite.pure_bind]
            have rk := relK (Hom.constant _ _ (Sum.inl ())) (Sum.inl ()) later
              ((treeBelowWorld tree active p0 keyed order rank bound).refl later) rfl
            refine Eq.trans ?_ rk
            rw [liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
            dsimp only [bodyRealize]
            rw [SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
            refine SFinite.bind_congr rfl fun prev => ?_
            rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc, SFinite.bind_assoc]
            show SFinite.bind (SFinite.ofProbability (Probability.map _ _)) _ =
              SFinite.bind (SFinite.ofProbability (Probability.map _ _)) _
            rw [SFinite.ofProbability_map, SFinite.bind_map, SFinite.bind_map]
            refine SFinite.bind_congr rfl fun tbl => ?_
            simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
              curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
            change k1 (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl pt,
                constArrow (.product (Recursive.Masked key result) tablesTy)
                  (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl, prev)) =
              k1 (Sum.inl (),
                constArrow (.product (Recursive.Masked key result) tablesTy)
                  (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl, prev))
            rw [Recursive.lower_apply keyed output order rank (Recursive.keyPoint keyed bound) tbl pt,
              ite_eq_right below]
        have renamedSafe := Safe.rename body (Renaming.lift (Renaming.lift (ph.weakenDummy
          (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty).table))) bodySafe
        have bodySq := @bodySim renamedSafe bodySafe' (bound, mfVal, inv.tgtEnv baseEnv) trivial s
          (Space.pair (Hom.constant _ _ bound)
            (Space.pair (Hom.comp (Space.first _ _) (evalUnit _))
              (ph.assemble (.product (Recursive.Masked key result) tablesTy) (inv.tgtEnv baseEnv)
                (Hom.comp (Space.second _ _) (evalUnit _)))))
          (Related.there bound (Related.reading mfV (by rw [Hom.identity_left] at liftedOld; exact liftedOld)))
        let contAbove : Hom (Space.product (Space.Types.space result)
            (Sound.TableSpace (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty)))
            (SFinite.object Observed) :=
          SFinite.bindContext
            (Hom.comp (Space.Monad.Laws.embed .prob _)
              (Hom.comp
                (Space.RecursiveMemo.residual keyed output (order.order Carrier.Base.base)
                  (Recursive.rankOf rank) (Safe.Meaning.meaning body bodySafe))
                (Space.pair
                  (Hom.comp (ph.realEnv (inv.tgtEnv baseEnv))
                    (Hom.comp (Space.second _ _) (Hom.comp (evalUnit _) (Space.second _ _))))
                  (Hom.comp
                    (Recursive.pinOverlay keyed output (order.order Carrier.Base.base)
                      (Recursive.rankOf rank) (Recursive.clamp keyed (p0.read s)) bound)
                    (Space.pair
                      (Hom.comp (Space.first _ _) (Hom.comp (evalUnit _) (Space.second _ _)))
                      (Space.first _ _))))))
            (Hom.comp continuation
              (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
                (Hom.comp (constArrow (.product (.arrow key result) tablesTy))
                  (Space.pair (Space.second _ _)
                    (Hom.comp (Space.second _ _)
                      (Hom.comp (evalUnit _) (Hom.comp (Space.second _ _) (Space.first _ _))))))))
        have bodyRun := Simulate.Square.mono (wider := Simulate.Realizes (Space.first _ _))
          (fun v v' after rel => (V.pure (carried := bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty)
            (liftMaterial bodyRealize) (treeBelowWorld tree active p0 keyed order rank bound) v v' after).mp rel)
          bodySq contAbove (Hom.comp continuation' (appendedSlot p0 bound))
          (fun v v' after grown realizes => by
            subst realizes
            have missAfter : Keyed.cacheRead (Recursive.entries (p0.read after)) bound = Sum.inr () :=
              (grown.1.2 bound (fun less => Measure.Kernel.WellOrder.irrefl _ _ less)).trans read
            have relApp := related (Hom.constant _ _ v') v'
              (p0.write after (Recursive.appendStore (p0.read after) bound v'))
              (treeBelow_append_rec p0 keyed order rank bound grown v') rfl
            refine Eq.trans ?_ (relApp.trans ?_)
            · rw [liftMaterial_apply, liftMaterial_apply, SFinite.bind_assoc, SFinite.bind_assoc]
              dsimp only [bodyRealize, extRealize]
              rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
              have realEq : inv.realize baseEnv after =
                  inv.realize baseEnv (p0.write after (Recursive.appendStore (p0.read after) bound v')) :=
                inv.realize_indep baseEnv _ _ fun slot hmem =>
                  (p0.read_write_other slot (fun eq => fresh (eq ▸ hmem)) after _).symm
              refine SFinite.bind_congr realEq fun prev => ?_
              rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, bindContext_curry_apply,
                SFinite.bind_assoc, SFinite.bind_assoc]
              have pinEq := Recursive.bind_pin keyed output (order.order Carrier.Base.base)
                (Recursive.rankOf rank) (Safe.Meaning.meaning body bodySafe)
                (ph.realEnv (inv.tgtEnv baseEnv) prev) (Recursive.clamp keyed (p0.read s))
                (Recursive.clamp keyed (p0.read after))
                (Recursive.clamp keyed (Recursive.appendStore (p0.read after) bound v'))
                bound v'
                (fun entry notBelow => Recursive.clamp_same keyed output order rank grown.1 entry notBelow)
                (Recursive.clamp_append keyed output v' missAfter)
                (Hom.comp continuation
                  (Space.pair (Hom.constant _ _ v')
                    (Hom.comp (constArrow (.product (.arrow key result) tablesTy))
                      (Space.pair (Hom.identity _) (Hom.constant _ _ prev)))))
              refine Eq.trans ?_ (pinEq.symm.trans ?_)
              · show SFinite.bind (SFinite.ofProbability (Probability.map _ _)) _ = _
                rw [SFinite.ofProbability_map, SFinite.bind_map]
                refine SFinite.bind_congr ?_ fun tbl => ?_
                · show Space.Monad.Laws.embed .prob _
                      (Space.RecursiveMemo.residual _ _ _ _ _ (_, Recursive.clamp keyed (p0.readHom after))) = _
                  rw [p0.readHom_apply]; rfl
                · simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
                    curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
                  dsimp only [contAbove]
                  unfold Recursive.aboveThen Recursive.above
                  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
                  refine SFinite.bind_congr rfl fun tbl2 => ?_
                  rfl
              · refine SFinite.bind_congr ?_ fun tbl => ?_
                · show _ = Space.Monad.Laws.embed .prob _
                      (Space.RecursiveMemo.residual _ _ _ _ _
                        (_, Recursive.clamp keyed (p0.readHom (p0.write after (Recursive.appendStore (p0.read after) bound v')))))
                  rw [p0.readHom_apply, p0.read_write_same]; rfl
                · simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
                    curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
                  rfl
            · show continuation' _ = continuation' (appendedSlot p0 bound (v', after))
              rw [appendedSlot_apply])
        refine Eq.trans ?_ (bodyRun.trans ?_)
        · rw [liftMaterial_apply, SFinite.bind_assoc]
          unfold Simulate.sourceRun
          rw [liftMaterial_apply, SFinite.bind_assoc]
          dsimp only [extRealize, bodyRealize]
          rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
          refine SFinite.bind_congr rfl fun prev => ?_
          rw [extend_comp_apply, extend_comp_apply, bindContext_curry_apply, bindContext_curry_apply,
            SFinite.bind_assoc, SFinite.bind_assoc]
          have splitEq := Recursive.bind_split keyed output (order.order Carrier.Base.base)
            (Recursive.rankOf rank) (Safe.Meaning.meaning body bodySafe)
            (ph.realEnv (inv.tgtEnv baseEnv) prev) (Recursive.clamp keyed (p0.read s)) bound
            (by rw [Recursive.clamp_apply, read]; rfl)
            (Hom.comp continuation
              (Space.pair (Space.first _ _)
                (Hom.comp (constArrow (.product (.arrow key result) tablesTy))
                  (Space.pair (Space.second _ _) (Hom.constant _ _ prev)))))
          refine Eq.trans ?_ (splitEq.trans ?_)
          · refine SFinite.bind_congr ?_ fun tbl => ?_
            · show Space.Monad.Laws.embed .prob _
                  (Space.RecursiveMemo.residual _ _ _ _ _ (_, Recursive.clamp keyed (p0.readHom s))) = _
              rw [p0.readHom_apply]; rfl
            · simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
                curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
              rfl
          · show _ = SFinite.bind (SFinite.ofProbability (Probability.map _ _)) _
            rw [SFinite.ofProbability_map, SFinite.bind_map]
            refine SFinite.bind_congr ?_ fun tbl => ?_
            · show _ = Space.Monad.Laws.embed .prob _
                  (Space.RecursiveMemo.residual _ _ _ _ _ (_, Recursive.clamp keyed (p0.readHom s)))
              rw [p0.readHom_apply]; rfl
            · simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
                curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
              unfold Recursive.drawThen Recursive.aboveThen Recursive.above
              simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, SFinite.bindContext_apply]
              have renameEq :
                  Safe.Meaning.meaning
                    (body.rename (Renaming.lift (Renaming.lift (ph.weakenDummy
                      (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty).table))))
                    renamedSafe
                    (bound, Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl,
                      ph.assemble (.product (Recursive.Masked key result) tablesTy) (inv.tgtEnv baseEnv)
                        (Hom.comp (Space.second _ _) (evalUnit _))
                        (constArrow (.product (Recursive.Masked key result) tablesTy)
                          (Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl, prev))) =
                  Safe.Meaning.meaning body bodySafe
                    (bound, Recursive.lower keyed output order rank (Recursive.keyPoint keyed bound) tbl,
                      ph.realEnv (inv.tgtEnv baseEnv) prev) := by
                refine Safe.Meaning.rename_at body bodySafe _ renamedSafe _ _ fun v => ?_
                cases v with
                | head => rfl
                | tail v =>
                    cases v with
                    | head => rfl
                    | tail v =>
                        exact ph.weakenDummy_assemble (.product (Recursive.Masked key result) tablesTy)
                          (inv.tgtEnv baseEnv) (Hom.comp (Space.second _ _) (evalUnit _)) _ v
              refine SFinite.bind_congr (congrArg (Space.Monad.Laws.embed .prob _).toFun renameEq.symm) fun val => ?_
              simp only [curry_apply, Hom.comp_apply, SFinite.bindContext_apply]
              dsimp only [contAbove]
              rw [SFinite.bindContext_apply]
              refine SFinite.bind_congr rfl fun tbl2 => ?_
              rfl
        · unfold Simulate.targetRun
          refine SFinite.bind_congr rfl fun outcome => ?_
          show _ = SFinite.bind (SFinite.pure _ (appendedSlot p0 bound outcome)) continuation'
          rw [SFinite.pure_bind]
          rfl
  refine
    { realize := extRealize
      realize_prob := extProb
      realize_indep := extIndep
      tgtEnv := fun baseEnv => (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv), inv.tgtEnv baseEnv)
      baseOf_tgtEnv := inv.baseOf_tgtEnv
      related := fun baseEnv s => ?_ }
  have liftedOld := ph.related_lift_tail p0 (inv.realize baseEnv) (tail baseEnv)
    (treeWorld tree active) (treeWorld tree (p0.path :: active))
    (fun s1 s2 h => by
      have h0 := h p0
      simp only [fresh, ↓reduceIte] at h0
      exact h0)
    (fun s1 s2 h => treeWorld_le_cons p0 h)
    (inv.tgtEnv baseEnv) (Hom.identity _)
    (fun s' => by rw [Hom.identity_left]; exact inv.related baseEnv s') s
  refine ⟨?_, by
    change Related (V (bundleCarried (.product (.arrow key result) tablesTy) tree.ty)
        (liftMaterial (extRealize baseEnv)) (treeWorld tree (p0.path :: active)))
      (ph.toHole (.product (.arrow key result) tablesTy)) s (inv.tgtEnv baseEnv)
      (Hom.comp (Space.second _ _)
        (Space.pair (Hom.comp (Space.first _ _) (evalUnit _))
          (ph.assemble (.product (.arrow key result) tablesTy) (inv.tgtEnv baseEnv)
            (Hom.comp (Space.second _ _) (evalUnit _)))))
    rw [Space.second_pair]
    rw [Hom.identity_left] at liftedOld
    exact liftedOld⟩
  show V (bundleCarried (.product (.arrow key result) tablesTy) tree.ty)
    (liftMaterial (extRealize baseEnv)) (treeWorld tree (p0.path :: active))
    (tableLatent key result) (tableLatent_passing tree.ty key result)
    (Hom.comp (Space.first _ _) (Space.pair (Hom.comp (Space.first _ _) (evalUnit _)) _))
    (Safe.Meaning.meaning fetchVal fetchValSafe (inv.tgtEnv baseEnv)) s
  rw [Space.first_pair]
  refine tableV_of_square fun later _ point => ?_
  exact Recursive.square_world_mono (small := treeAtMostWorld tree active p0 keyed order rank point)
    (fun s1 s2 grown _ _ slot => treeAtMost_le_cons p0 keyed order rank point grown slot)
    (fetchSim baseEnv point later)

/-! ### Multi-store spine certificate and top-level `LawRefines` -/

/-- A single-pass multi-store translation derivation along a spine of `mem`,
`memRec`, and pure bindings sharing one `StoreTree`. -/
inductive Spine (tree : StoreTree) (base : Ctx) :
    {tablesTy : Ty} → {src tgt : Ctx} → (ph : PrefixHole tree base tablesTy src tgt) →
    (active : List (List Bool)) → {grade : Grade} → {ty : Ty} →
    Code src grade ty → Code tgt grade ty → Prop where
  | finish {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
      {active : List (List Bool)} {grade : Grade} {ty : Ty}
      {rest inner : Code src grade ty}
      {out : Code (tree.ty :: tgt) grade (.product ty tree.ty)}
      (restSafe : Safe rest Measure.Set.univ)
      (refines : Rewrite.LawRefines rest inner)
      (outSafe : Safe out Measure.Set.univ)
      (restAt : TranslatesAtWith (base := base) none (ph.toHole tablesTy) .reads
        (Latent.fill .pure ty) (Latent.passing_fill_pure tree.ty ty)
        (inner.rename (ph.weakenDummy (bundleCarried tablesTy tree.ty).table)) out) :
      Spine tree base ph active rest (projectTree tree out)
  | consMem {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
      {active : List (List Bool)} {key result : Ty} {grade : Grade} {ty : Ty}
      (p0 : Slot tree key result) (fresh : p0.path ∉ active)
      (keyed : Key key) (firstOrder : Syntax.FirstOrder result)
      {body : Code (key :: src) .prob result}
      {body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty)}
      {rest : Code (.arrow key result :: src) grade ty}
      {restOut : Code (FetchS tree.ty key result :: tgt) grade ty}
      (bodySafe : Safe body Measure.Set.univ)
      (restSafe : Safe rest Measure.Set.univ)
      (bodySafe' : Safe body' Measure.Set.univ)
      (bodyAt : TranslatesAtWith (base := base) none (.there key (ph.toHole tablesTy)) .reads
        (Latent.fill .pure result) (Latent.passing_fill_pure tree.ty result)
        (body.rename (Renaming.lift (ph.weakenDummy (bundleCarried tablesTy tree.ty).table))) body')
      (tail : Spine tree base (.table key result ph) (p0.path :: active) rest restOut) :
      Spine tree base ph active (.bind (.mem keyed body) rest)
        (.bind (.ret (memFetchVal p0 keyed body' bodySafe')) restOut)
  | consMemRec {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
      {active : List (List Bool)} {key result rankTy : Ty} {grade : Grade} {ty : Ty}
      (p0 : Slot tree key result) (fresh : p0.path ∉ active)
      (keyed : Key key) (output : Syntax.FirstOrder result)
      (order : RankType rankTy) (rank : Val [key] rankTy)
      {body : Code (key :: Recursive.Masked key result :: src) .prob result}
      {body' : Code (tree.ty :: key :: MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)}
      {rest : Code (.arrow key result :: src) grade ty}
      {restOut : Code (FetchS tree.ty key result :: tgt) grade ty}
      (rankSafe : Safe rank Measure.Set.univ) (pure : Pure rank)
      (bodySafe : Safe body Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
      (bodySafe' : Safe body' Measure.Set.univ)
      (bodyAt : TranslatesAtWith (base := base) none
        (.there key (.reading (tableLatent key (.sum .unit result))
          (tableLatent_passing tree.ty key (.sum .unit result))
          (ph.toHole (.product (Recursive.Masked key result) tablesTy))))
        .reads (Latent.fill .pure result) (Latent.passing_fill_pure tree.ty result)
        (body.rename (Renaming.lift (Renaming.lift (ph.weakenDummy
          (bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty).table))))
        body')
      (tail : Spine tree base (.table key result ph) (p0.path :: active) rest restOut) :
      Spine tree base ph active (.bind (.memRec keyed order rank body) rest)
        (.bind (.ret (memRecFetchVal p0 keyed order rank rankSafe body' bodySafe')) restOut)
  | consPure {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
      {active : List (List Bool)} {bound : Ty} {grade : Grade} {ty : Ty}
      {val : Val src bound} {val' : Val tgt bound}
      {rest : Code (bound :: src) grade ty}
      {restOut : Code (bound :: tgt) grade ty}
      (found : PartialRenaming.renameOption
        (val.rename (ph.weakenDummy (bundleCarried tablesTy tree.ty).table))
        (ph.toHole tablesTy).drop = some val')
      (valSafe : Safe val Measure.Set.univ) (valSafe' : Safe val' Measure.Set.univ)
      (restSafe : Safe rest Measure.Set.univ)
      (tail : Spine tree base (.pure bound ph) active rest restOut) :
      Spine tree base ph active (.bind (.ret val) rest) (.bind (.ret val') restOut)

theorem Spine.safe {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)} {grade : Grade} {ty : Ty}
    {program : Code src grade ty} {out : Code tgt grade ty}
    (spine : Spine tree base ph active program out) :
    Safe program Measure.Set.univ ∧ Safe out Measure.Set.univ := by
  induction spine with
  | finish restSafe _ outSafe _ =>
      exact ⟨restSafe, projectTree_safe tree outSafe⟩
  | consMem p0 _ keyed firstOrder bodySafe restSafe bodySafe' _ _ ih =>
      exact ⟨Safe.bind (Safe.mem_firstOrder keyed bodySafe firstOrder) restSafe,
        Safe.bind (Safe.ret (Safe.lam (Safe.thunk (memFetchCode_safe p0 keyed bodySafe')))) ih.2⟩
  | consMemRec p0 _ keyed output order rank rankSafe pure bodySafe restSafe bodySafe' _ _ ih =>
      exact ⟨Safe.bind (Safe.memRecOn keyed order pure output (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)) restSafe,
        Safe.bind (Safe.ret (Safe.lam (Safe.thunk (memRecFetchCode_safe p0 keyed order rank rankSafe bodySafe')))) ih.2⟩
  | consPure _ valSafe valSafe' restSafe _ ih =>
      exact ⟨Safe.bind (Safe.ret valSafe) restSafe, Safe.bind (Safe.ret valSafe') ih.2⟩

theorem Spine.embed {tree : StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)} {grade : Grade} {ty : Ty}
    {program : Code src grade ty} {out : Code tgt grade ty}
    (spine : Spine tree base ph active program out)
    (inv : PrefixInvariant tree base tablesTy src tgt ph active)
    (progSafe : Safe program Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (baseEnv : (Space.Types.environment base).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space ty)
        (Safe.Meaning.meaning out outSafe (inv.tgtEnv baseEnv)) =
      SFinite.bind (inv.realize baseEnv tree.emptyVal)
        (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space ty))
          (Hom.comp (Safe.Meaning.meaning program progSafe) (ph.realEnv (inv.tgtEnv baseEnv)))) := by
  induction spine with
  | @finish tablesTy src tgt ph active grade ty rest inner out' restSafe refines outSafe' restAt =>
      obtain ⟨innerSafe, innerEq⟩ := refines.meaning restSafe
      let model : Typed.Model (bundleCarried tablesTy tree.ty) base :=
        { realize := fun b => liftMaterial (inv.realize b)
          world := fun _ => treeWorld tree active
          admits := fun _ => True }
      have sim := Typed.code_fundamental_noRead model
        (fun b s => liftMaterial_prob (inv.realize_prob b) s) restAt
      have renamedSafe := Safe.rename inner (ph.weakenDummy (bundleCarried tablesTy tree.ty).table) innerSafe
      have sq := @sim renamedSafe outSafe' (inv.tgtEnv baseEnv) trivial tree.emptyVal
        (ph.assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy))
        (by
          rw [ph.lowered_eq_baseOf, inv.baseOf_tgtEnv]
          exact inv.related baseEnv tree.emptyVal)
      rw [ph.lowered_eq_baseOf, inv.baseOf_tgtEnv] at sq
      have compared := Simulate.Square.law (liftMaterial_prob (inv.realize_prob baseEnv))
        (Simulate.Square.mono (wider := Simulate.Realizes (Space.first _ _))
          (fun v v' after rel => (V.pure (carried := bundleCarried tablesTy tree.ty)
            (liftMaterial (inv.realize baseEnv)) (treeWorld tree active) v v' after).mp rel) sq)
      refine (projectTree_embed tree out' outSafe' outSafe (inv.tgtEnv baseEnv)).trans (compared.symm.trans ?_)
      rw [liftMaterial_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun prev => ?_
      rw [extend_unit_apply]
      simp only [Hom.comp_apply]
      refine congrArg (Space.Monad.Laws.embed grade _).toFun ?_
      have renEq : Safe.Meaning.meaning
          (inner.rename (ph.weakenDummy (bundleCarried tablesTy tree.ty).table))
          renamedSafe (ph.assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev)) =
          Safe.Meaning.meaning inner innerSafe (ph.realEnv (inv.tgtEnv baseEnv) prev) :=
        Safe.Meaning.rename_at inner innerSafe _ renamedSafe _ _ fun v =>
          ph.weakenDummy_assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev) v
      rw [renEq]
      exact congrFun (congrArg Hom.toFun innerEq) (ph.realEnv (inv.tgtEnv baseEnv) prev)
  | @consMem tablesTy src tgt ph active key result grade ty
      p0 fresh keyed firstOrder body body' rest restOut bodySafe restSafe bodySafe' bodyAt tail ih =>
      let inv' := inv.extendMem p0 fresh keyed firstOrder body bodySafe body' bodySafe' bodyAt
      have fetchValSafe : Safe (memFetchVal p0 keyed body' bodySafe') Measure.Set.univ :=
        Safe.lam (Safe.thunk (memFetchCode_safe p0 keyed bodySafe'))
      have restOutSafe := tail.safe.2
      have stepOut :
          Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning _ outSafe (inv.tgtEnv baseEnv)) =
          SFinite.bind (inv'.realize baseEnv tree.emptyVal)
            (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space ty))
              (Hom.comp (Safe.Meaning.meaning rest restSafe)
                ((PrefixHole.table key result ph).realEnv (inv'.tgtEnv baseEnv)))) := by
        refine (Safe.Meaning.bind_embed_everywhere _ _ outSafe (Safe.ret fetchValSafe)
          restOutSafe (inv.tgtEnv baseEnv)).trans ?_
        rw [Sound.ret_embed _ (Safe.ret fetchValSafe) fetchValSafe, SFinite.pure_bind]
        change Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning restOut restOutSafe (inv'.tgtEnv baseEnv)) = _
        exact ih inv' restSafe restOutSafe
      refine stepOut.trans ?_
      dsimp only [inv', PrefixInvariant.extendMem]
      rw [SFinite.bindContext_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun prev => ?_
      rw [extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc]
      have memSafe := Safe.mem_firstOrder keyed bodySafe firstOrder
      refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ progSafe memSafe restSafe
        (ph.realEnv (inv.tgtEnv baseEnv) prev)).symm
      rw [bindContext_comp_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun tbl => ?_
      simp only [Hom.comp_apply, pair_hom_apply, first_hom_apply, second_hom_apply,
        curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
      rw [Sound.overlaid_apply]
      simp only [Hom.comp_apply, first_hom_apply, second_hom_apply]
      rw [p0.readHom_apply, p0.read_emptyVal]
      change Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.Meaning.meaning rest restSafe
            (Cache.Keyed.overlay keyed (Sound.entries (FirstOrder.List.encode (element := .product key result) [])) tbl,
              ph.realEnv (inv.tgtEnv baseEnv) prev)) =
        Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.Meaning.meaning rest restSafe (tbl, ph.realEnv (inv.tgtEnv baseEnv) prev))
      unfold Sound.entries
      rw [FirstOrder.List.decode_encode, Cache.Keyed.overlay_nil keyed]
  | @consMemRec tablesTy src tgt ph active key result rankTy grade ty
      p0 fresh keyed output order rank body body' rest restOut rankSafe pure bodySafe restSafe bodySafe' bodyAt tail ih =>
      let inv' := inv.extendMemRec p0 fresh keyed output order rank rankSafe pure body bodySafe body' bodySafe' bodyAt
      have fetchValSafe : Safe (memRecFetchVal p0 keyed order rank rankSafe body' bodySafe') Measure.Set.univ :=
        Safe.lam (Safe.thunk (memRecFetchCode_safe p0 keyed order rank rankSafe bodySafe'))
      have restOutSafe := tail.safe.2
      have stepOut :
          Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning _ outSafe (inv.tgtEnv baseEnv)) =
          SFinite.bind (inv'.realize baseEnv tree.emptyVal)
            (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space ty))
              (Hom.comp (Safe.Meaning.meaning rest restSafe)
                ((PrefixHole.table key result ph).realEnv (inv'.tgtEnv baseEnv)))) := by
        refine (Safe.Meaning.bind_embed_everywhere _ _ outSafe (Safe.ret fetchValSafe)
          restOutSafe (inv.tgtEnv baseEnv)).trans ?_
        rw [Sound.ret_embed _ (Safe.ret fetchValSafe) fetchValSafe, SFinite.pure_bind]
        change Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning restOut restOutSafe (inv'.tgtEnv baseEnv)) = _
        exact ih inv' restSafe restOutSafe
      refine stepOut.trans ?_
      dsimp only [inv', PrefixInvariant.extendMemRec]
      rw [SFinite.bindContext_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun prev => ?_
      rw [extend_comp_apply, bindContext_curry_apply, SFinite.bind_assoc]
      have memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ :=
        Safe.memRecOn keyed order pure output (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)
      refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ progSafe memSafe restSafe
        (ph.realEnv (inv.tgtEnv baseEnv) prev)).symm
      refine SFinite.bind_congr ?_ fun tbl => ?_
      · show Space.Monad.Laws.embed .prob _
            (Space.RecursiveMemo.residual keyed output (order.order Carrier.Base.base) _ _
              (ph.realEnv (inv.tgtEnv baseEnv) prev, Recursive.clamp keyed (p0.readHom tree.emptyVal))) = _
        rw [p0.readHom_apply, p0.read_emptyVal]
        exact congrArg (Space.Monad.Laws.embed .prob _).toFun
          (Recursive.residualAt_empty keyed output order rank bodySafe memSafe (ph.realEnv (inv.tgtEnv baseEnv) prev))
      · simp only [Hom.comp_apply, curry_apply, extend_apply, unit_apply, SFinite.pure_bind]
        rfl
  | @consPure tablesTy src tgt ph active bound grade ty val val' rest restOut
      found valSafe valSafe' restSafe tail ih =>
      let inv' := inv.extendPure val' valSafe'
      have restOutSafe := tail.safe.2
      have stepOut :
          Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning _ outSafe (inv.tgtEnv baseEnv)) =
          SFinite.bind (inv'.realize baseEnv tree.emptyVal)
            (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space ty))
              (Hom.comp (Safe.Meaning.meaning rest restSafe)
                ((PrefixHole.pure bound ph).realEnv (inv'.tgtEnv baseEnv)))) := by
        refine (Safe.Meaning.bind_embed_everywhere _ _ outSafe (Safe.ret valSafe')
          restOutSafe (inv.tgtEnv baseEnv)).trans ?_
        rw [Sound.ret_embed _ (Safe.ret valSafe') valSafe', SFinite.pure_bind]
        exact ih inv' restSafe restOutSafe
      refine stepOut.trans ?_
      refine SFinite.bind_congr rfl fun prev => ?_
      have valEq : Safe.Meaning.meaning val valSafe (ph.realEnv (inv.tgtEnv baseEnv) prev) =
          Safe.Meaning.meaning val' valSafe' (inv.tgtEnv baseEnv) := by
        have renamedSafe := Safe.rename val (ph.weakenDummy (bundleCarried tablesTy tree.ty).table) valSafe
        have h1 : Safe.Meaning.meaning (val.rename (ph.weakenDummy (bundleCarried tablesTy tree.ty).table))
            renamedSafe (ph.assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev)) =
            Safe.Meaning.meaning val valSafe (ph.realEnv (inv.tgtEnv baseEnv) prev) :=
          Safe.Meaning.rename_at val valSafe _ renamedSafe _ _ fun v =>
            ph.weakenDummy_assemble tablesTy (inv.tgtEnv baseEnv) (evalUnit tablesTy) (constArrow tablesTy prev) v
        have h2 := congrArg (fun f => f (constArrow tablesTy prev))
          (Related.kept_meaning (inv.related baseEnv tree.emptyVal) found renamedSafe valSafe')
        exact h1.symm.trans h2
      refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ progSafe (Safe.ret valSafe) restSafe
        (ph.realEnv (inv.tgtEnv baseEnv) prev)).symm
      rw [Sound.ret_embed _ (Safe.ret valSafe) valSafe, SFinite.pure_bind, valEq]
      rfl

/-- SOUNDNESS. Any multi-store spine derivation refines its source program's law
on every safe region. -/
@[trust_claim] theorem Spine.lawRefines {tree : StoreTree} {base : Ctx} {grade : Grade} {ty : Ty}
    {program out : Code base grade ty} (spine : Spine tree base .nil [] program out) :
    Rewrite.LawRefines program out := by
  intro region _
  obtain ⟨progSafe, outSafe⟩ := spine.safe
  refine ⟨Safe.safe_restrict _ (fun _ _ => trivial) outSafe, Hom.ext fun point => ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning _ outSafe, Safe.Meaning.meaningOn_eq_meaning _ progSafe]
  refine Space.Monad.Laws.embed_injective grade _ ?_
  have emb := spine.embed (PrefixInvariant.nil tree base) progSafe outSafe point.val
  refine emb.trans ?_
  exact SFinite.pure_bind (domain := Space.Types.space .unit) (point := ()) _

end RePPL.Ch.Meaning.Memo.Translate.Bundle
