module

public import Probability.QuasiBorel.Domain.Store.World
public import Probability.QuasiBorel.Domain.Sum

/-!
# Heap families, futures and handles

A heap family gives each world a heap predomain, renamings acting on heaps,
and initialized contents for an appended block. Its operations are Homs on
products, so they are joint. A future of a value family at `w` is a returned
extension with a value and a heap there. Framing installs fresh data before a
future and moves the installed block past the returned one.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Store

public section

universe u w y v

open Probability.Domain
open Probability.QuasiBorel.Domain.Predomain

variable {Ω : Type u} {source : Source Ω} {Label : Type w}

open World

/-! ### Heap families -/

/-- Heaps at carrier `max w y`, as W's value families, with renamings,
initialized contents of appended blocks, and installation. -/
structure HeapFamily (source : Source Ω) (Label : Type w) where
  heap : World Label → Predomain.{u, max w y} source
  rename : {v v' : World Label} → Renaming v v' → Domain.Hom (heap v) (heap v')
  rename_identity : ∀ v, rename (Renaming.identity v) = Domain.Hom.identity (heap v)
  rename_comp : ∀ {v v' v''} (σ : Renaming v' v'') (ρ : Renaming v v'),
    rename (σ.comp ρ) = Domain.Hom.comp (rename σ) (rename ρ)
  /-- Initialized contents for the block `new` appended to `v`: covariant
  along every embedding of the old world and every renaming of the block. -/
  fresh : World Label → World Label → Predomain.{u, max w y} source
  freshMap : {v v' : World Label} → Embedding v v' → (new : World Label) →
    Domain.Hom (fresh v new) (fresh v' new)
  freshMap_identity : ∀ v new,
    freshMap (Embedding.identity v) new = Domain.Hom.identity (fresh v new)
  freshMap_comp : ∀ {v v' v''} (j : Embedding v' v'') (i : Embedding v v') new,
    freshMap (j.comp i) new = Domain.Hom.comp (freshMap j new) (freshMap i new)
  freshRelabel : (v : World Label) → {a a' : World Label} → Renaming a a' →
    Domain.Hom (fresh v a) (fresh v a')
  freshRelabel_identity : ∀ v a,
    freshRelabel v (Renaming.identity a) = Domain.Hom.identity (fresh v a)
  freshRelabel_comp : ∀ v {a a' a''} (τ : Renaming a' a'') (σ : Renaming a a'),
    freshRelabel v (τ.comp σ) = Domain.Hom.comp (freshRelabel v τ) (freshRelabel v σ)
  freshRelabel_natural : ∀ {v v'} (i : Embedding v v') {a a'} (σ : Renaming a a'),
    Domain.Hom.comp (freshMap i a') (freshRelabel v σ) =
      Domain.Hom.comp (freshRelabel v' σ) (freshMap i a)
  install : (v new : World Label) → Domain.Hom (product (heap v) (fresh v new)) (heap (v ++ new))
  install_rename : ∀ {v v'} (ρ : Renaming v v') new h z,
    rename (ρ.extend new) (install v new (h, z)) =
      install v' new (rename ρ h, freshMap ρ.forward new z)
  install_relabel : ∀ v {a a'} (σ : Renaming a a') h z,
    rename (Renaming.extendLeft σ v) (install v a (h, z)) = install v a' (h, freshRelabel v σ z)
  /-- The empty extension. Its laws name this datum; other inhabitants of
  `fresh v []` are not claimed to be units. -/
  freshEmpty : (v : World Label) → (fresh v []).space.Carrier
  freshEmpty_natural : ∀ {v v'} (i : Embedding v v'), freshMap i [] (freshEmpty v) = freshEmpty v'
  install_empty : ∀ v h, rename (Renaming.nil v) (install v [] (h, freshEmpty v)) = h
  freshAppend : (v a b : World Label) →
    Domain.Hom (product (fresh v a) (fresh (v ++ a) b)) (fresh v (a ++ b))
  install_append : ∀ v a b h z z',
    install v (a ++ b) (h, freshAppend v a b (z, z')) =
      rename (Renaming.assoc v a b) (install (v ++ a) b (install v a (h, z), z'))
  freshAppend_natural : ∀ {v v'} (i : Embedding v v') a b z z',
    freshMap i (a ++ b) (freshAppend v a b (z, z')) =
      freshAppend v' a b (freshMap i a z, freshMap (i.appendMap (Embedding.identity a)) b z')

/-- A Hom equation, at a point. -/
private theorem apply_of_eq {D E : Predomain.{u, v} source} {f g : Domain.Hom D E} (same : f = g)
    (point : D.space.Carrier) : f point = g point :=
  congrArg (fun k : Domain.Hom D E => k point) same

private theorem map_map (A : Family.{u, w, y} source Label) {a b c : World Label}
    (j : Embedding b c) (i : Embedding a b) (x : (A.obj a).space.Carrier) :
    A.map j (A.map i x) = A.map (j.comp i) x :=
  (apply_of_eq (A.map_comp j i) x).symm

private theorem map_identity_apply (A : Family.{u, w, y} source Label) (a : World Label)
    (x : (A.obj a).space.Carrier) : A.map (Embedding.identity a) x = x :=
  apply_of_eq (A.map_identity a) x

namespace HeapFamily

variable (H : HeapFamily.{u, w, y} source Label)

private theorem rename_rename {v v' v'' : World Label} (σ : Renaming v' v'') (ρ : Renaming v v')
    (h : (H.heap v).space.Carrier) : H.rename σ (H.rename ρ h) = H.rename (σ.comp ρ) h :=
  (apply_of_eq (H.rename_comp σ ρ) h).symm

private theorem rename_identity_apply (v : World Label) (h : (H.heap v).space.Carrier) :
    H.rename (Renaming.identity v) h = h :=
  apply_of_eq (H.rename_identity v) h

private theorem freshMap_freshMap {v v' v'' : World Label} (j : Embedding v' v'')
    (i : Embedding v v') (new : World Label) (z : (H.fresh v new).space.Carrier) :
    H.freshMap j new (H.freshMap i new z) = H.freshMap (j.comp i) new z :=
  (apply_of_eq (H.freshMap_comp j i new) z).symm

private theorem symm_comp {v v' : World Label} (ρ : Renaming v v') :
    ρ.symm.comp ρ = Renaming.identity v :=
  Renaming.ext (by rw [Renaming.comp_forward, Renaming.symm_forward, ρ.backward_forward,
    Renaming.identity_forward])

private theorem rename_symm_rename {v v' : World Label} (ρ : Renaming v v')
    (h : (H.heap v).space.Carrier) : H.rename ρ.symm (H.rename ρ h) = h := by
  rw [rename_rename, symm_comp, rename_identity_apply]

variable {H}

/-! ### Isomorphisms -/

/-- An isomorphism of heap families: pointwise isomorphisms of heaps and of
fresh contents commuting with every operation. -/
structure Iso (H H' : HeapFamily.{u, w, y} source Label) where
  heap : ∀ v, OrderCategory.Iso (totalCategory.{u, max w y} source) (H.heap v) (H'.heap v)
  fresh : ∀ v new,
    OrderCategory.Iso (totalCategory.{u, max w y} source) (H.fresh v new) (H'.fresh v new)
  rename : ∀ {v v'} (ρ : Renaming v v'),
    Domain.Hom.comp (heap v').hom (H.rename ρ) = Domain.Hom.comp (H'.rename ρ) (heap v).hom
  freshMap : ∀ {v v'} (i : Embedding v v') new,
    Domain.Hom.comp (fresh v' new).hom (H.freshMap i new) =
      Domain.Hom.comp (H'.freshMap i new) (fresh v new).hom
  freshRelabel : ∀ v {a a'} (σ : Renaming a a'),
    Domain.Hom.comp (fresh v a').hom (H.freshRelabel v σ) =
      Domain.Hom.comp (H'.freshRelabel v σ) (fresh v a).hom
  install : ∀ v new h z,
    (heap (v ++ new)).hom (H.install v new (h, z)) =
      H'.install v new ((heap v).hom h, (fresh v new).hom z)
  freshEmpty : ∀ v, (fresh v []).hom (H.freshEmpty v) = H'.freshEmpty v
  freshAppend : ∀ v a b z z',
    (fresh v (a ++ b)).hom (H.freshAppend v a b (z, z')) =
      H'.freshAppend v a b ((fresh v a).hom z, (fresh (v ++ a) b).hom z')

namespace Iso

variable {H H' H'' : HeapFamily.{u, w, y} source Label}

private theorem inv_hom_apply {D E : Predomain.{u, v} source}
    (e : OrderCategory.Iso (totalCategory.{u, v} source) D E) (point : D.space.Carrier) :
    e.inv (e.hom point) = point :=
  apply_of_eq e.inv_hom point

private theorem hom_inv_apply {D E : Predomain.{u, v} source}
    (e : OrderCategory.Iso (totalCategory.{u, v} source) D E) (point : E.space.Carrier) :
    e.hom (e.inv point) = point :=
  apply_of_eq e.hom_inv point

/-- A square of isomorphisms gives the square of their inverses. -/
private theorem inv_square {D E D' E' : Predomain.{u, v} source}
    (e : OrderCategory.Iso (totalCategory.{u, v} source) D E)
    (e' : OrderCategory.Iso (totalCategory.{u, v} source) D' E') {f : Domain.Hom D D'}
    {g : Domain.Hom E E'} (square : Domain.Hom.comp e'.hom f = Domain.Hom.comp g e.hom) :
    Domain.Hom.comp e'.inv g = Domain.Hom.comp f e.inv :=
  Domain.Hom.ext fun point =>
    calc e'.inv (g point) = e'.inv (g (e.hom (e.inv point))) := by rw [hom_inv_apply]
      _ = e'.inv (e'.hom (f (e.inv point))) :=
        congrArg (fun image => e'.inv image) (apply_of_eq square (e.inv point)).symm
      _ = f (e.inv point) := inv_hom_apply e' _

/-- The identity isomorphism of a predomain. -/
private def isoRefl (D : Predomain.{u, v} source) :
    OrderCategory.Iso (totalCategory.{u, v} source) D D :=
  ⟨Domain.Hom.identity D, Domain.Hom.identity D, Domain.Hom.identity_left _,
    Domain.Hom.identity_left _⟩

private def isoSymm {D E : Predomain.{u, v} source}
    (e : OrderCategory.Iso (totalCategory.{u, v} source) D E) :
    OrderCategory.Iso (totalCategory.{u, v} source) E D :=
  ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

private def isoTrans {D E F : Predomain.{u, v} source}
    (e : OrderCategory.Iso (totalCategory.{u, v} source) D E)
    (e' : OrderCategory.Iso (totalCategory.{u, v} source) E F) :
    OrderCategory.Iso (totalCategory.{u, v} source) D F :=
  ⟨Domain.Hom.comp e'.hom e.hom, Domain.Hom.comp e.inv e'.inv,
    Domain.Hom.ext fun point =>
      (congrArg (fun image => e.inv image) (inv_hom_apply e' (e.hom point))).trans
        (inv_hom_apply e point),
    Domain.Hom.ext fun point =>
      (congrArg (fun image => e'.hom image) (hom_inv_apply e (e'.inv point))).trans
        (hom_inv_apply e' point)⟩

def refl (H : HeapFamily.{u, w, y} source Label) : Iso H H :=
  ⟨fun v => isoRefl.{u, max w y} (H.heap v), fun v new => isoRefl.{u, max w y} (H.fresh v new),
    fun _ => Domain.Hom.ext fun _ => rfl, fun _ _ => Domain.Hom.ext fun _ => rfl,
    fun _ {_ _} _ => Domain.Hom.ext fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl,
    fun _ _ _ _ _ => rfl⟩

/-- The inverse equations, as used downstream. -/
theorem inv_rename (e : Iso H H') {v v' : World Label} (ρ : Renaming v v') :
    Domain.Hom.comp (e.heap v').inv (H'.rename ρ) = Domain.Hom.comp (H.rename ρ) (e.heap v).inv :=
  inv_square (e.heap v) (e.heap v') (e.rename ρ)

theorem inv_install (e : Iso H H') (v new : World Label) (h' : (H'.heap v).space.Carrier)
    (z' : (H'.fresh v new).space.Carrier) :
    (e.heap (v ++ new)).inv (H'.install v new (h', z')) =
      H.install v new ((e.heap v).inv h', (e.fresh v new).inv z') := by
  calc (e.heap (v ++ new)).inv (H'.install v new (h', z'))
      = (e.heap (v ++ new)).inv (H'.install v new
          ((e.heap v).hom ((e.heap v).inv h'), (e.fresh v new).hom ((e.fresh v new).inv z'))) := by
        rw [hom_inv_apply, hom_inv_apply]
    _ = (e.heap (v ++ new)).inv ((e.heap (v ++ new)).hom
          (H.install v new ((e.heap v).inv h', (e.fresh v new).inv z'))) := by rw [e.install]
    _ = _ := inv_hom_apply _ _

private theorem inv_freshEmpty (e : Iso H H') (v : World Label) :
    (e.fresh v []).inv (H'.freshEmpty v) = H.freshEmpty v := by
  rw [← e.freshEmpty v, inv_hom_apply]

private theorem inv_freshAppend (e : Iso H H') (v a b : World Label)
    (z : (H'.fresh v a).space.Carrier) (z' : (H'.fresh (v ++ a) b).space.Carrier) :
    (e.fresh v (a ++ b)).inv (H'.freshAppend v a b (z, z')) =
      H.freshAppend v a b ((e.fresh v a).inv z, (e.fresh (v ++ a) b).inv z') := by
  calc (e.fresh v (a ++ b)).inv (H'.freshAppend v a b (z, z'))
      = (e.fresh v (a ++ b)).inv (H'.freshAppend v a b
          ((e.fresh v a).hom ((e.fresh v a).inv z),
              (e.fresh (v ++ a) b).hom ((e.fresh (v ++ a) b).inv z'))) := by
        rw [hom_inv_apply, hom_inv_apply]
    _ = (e.fresh v (a ++ b)).inv ((e.fresh v (a ++ b)).hom
          (H.freshAppend v a b ((e.fresh v a).inv z, (e.fresh (v ++ a) b).inv z'))) := by
        rw [e.freshAppend]
    _ = _ := inv_hom_apply _ _

/-- Every inverse field is derived from the `hom` field, `inv_hom` and
`hom_inv`; none is assumed. -/
def symm (e : Iso H H') : Iso H' H :=
  ⟨fun v => isoSymm.{u, max w y} (e.heap v), fun v new => isoSymm.{u, max w y} (e.fresh v new),
    fun ρ => e.inv_rename ρ,
    fun i new => inv_square (e.fresh _ new) (e.fresh _ new) (e.freshMap i new),
    fun v {_ _} σ => inv_square (e.fresh v _) (e.fresh v _) (e.freshRelabel v σ),
    fun v new h z => e.inv_install v new h z, fun v => e.inv_freshEmpty v,
    fun v a b z z' => e.inv_freshAppend v a b z z'⟩

def trans (e : Iso H H') (e' : Iso H' H'') : Iso H H'' :=
  ⟨fun v => isoTrans.{u, max w y} (e.heap v) (e'.heap v),
    fun v new => isoTrans.{u, max w y} (e.fresh v new) (e'.fresh v new),
    fun ρ => Domain.Hom.ext fun h =>
      (congrArg (fun image => (e'.heap _).hom image) (apply_of_eq (e.rename ρ) h)).trans
        (apply_of_eq (e'.rename ρ) _),
    fun i new => Domain.Hom.ext fun z =>
      (congrArg (fun image => (e'.fresh _ new).hom image) (apply_of_eq (e.freshMap i new) z)).trans
        (apply_of_eq (e'.freshMap i new) _),
    fun v {_ _} σ => Domain.Hom.ext fun z =>
      (congrArg (fun image => (e'.fresh v _).hom image) (apply_of_eq (e.freshRelabel v σ) z)).trans
        (apply_of_eq (e'.freshRelabel v σ) _),
    fun v new h z =>
      (congrArg (fun image => (e'.heap (v ++ new)).hom image) (e.install v new h z)).trans
        (e'.install v new _ _),
    fun v => (congrArg (fun image => (e'.fresh v []).hom image) (e.freshEmpty v)).trans
      (e'.freshEmpty v),
    fun v a b z z' =>
      (congrArg (fun image => (e'.fresh v (a ++ b)).hom image) (e.freshAppend v a b z z')).trans
        (e'.freshAppend v a b _ _)⟩

theorem symm_heap (e : Iso H H') (v : World Label) : (e.symm.heap v).hom = (e.heap v).inv := id rfl
theorem symm_fresh (e : Iso H H') (v new : World Label) :
    (e.symm.fresh v new).hom = (e.fresh v new).inv := id rfl
theorem trans_heap (e : Iso H H') (e' : Iso H' H'') (v : World Label) :
    ((e.trans e').heap v).hom = Domain.Hom.comp (e'.heap v).hom (e.heap v).hom := id rfl
theorem trans_fresh (e : Iso H H') (e' : Iso H' H'') (v new : World Label) :
    ((e.trans e').fresh v new).hom =
      Domain.Hom.comp (e'.fresh v new).hom (e.fresh v new).hom := id rfl

/-- The isomorphism of an equation of heap families. -/
def ofEq (same : H = H') : Iso H H' := by
  subst same
  exact refl H

theorem ofEq_rfl : ofEq (rfl : H = H) = refl H := id rfl
theorem ofEq_symm (same : H = H') : ofEq same.symm = (ofEq same).symm := by
  subst same
  rfl
theorem ofEq_trans (same : H = H') (same' : H' = H'') :
    ofEq (same.trans same') = (ofEq same).trans (ofEq same') := by
  subst same same'
  rfl

end Iso

/-! ### State -/

/-- A heap family extended by a covariant value family. Both are at
`{u, w, y}`, and so is the result. -/
@[expose] def withState (H : HeapFamily.{u, w, y} source Label)
    (state : Family.{u, w, y} source Label) : HeapFamily.{u, w, y} source Label where
  heap v := product (H.heap v) (state.obj v)
  rename ρ := pair (Domain.Hom.comp (H.rename ρ) (first _ _))
    (Domain.Hom.comp (state.map ρ.forward) (second _ _))
  rename_identity v := Domain.Hom.ext fun point =>
    Prod.ext (congrArg (fun k : Domain.Hom _ _ => k point.1) (H.rename_identity v))
      ((congrArg (fun i => state.map i point.2) (Renaming.identity_forward v)).trans
        (congrArg (fun k : Domain.Hom _ _ => k point.2) (state.map_identity v)))
  rename_comp σ ρ := Domain.Hom.ext fun point =>
    Prod.ext (congrArg (fun k : Domain.Hom _ _ => k point.1) (H.rename_comp σ ρ))
      ((congrArg (fun i => state.map i point.2) (Renaming.comp_forward σ ρ)).trans
        (congrArg (fun k : Domain.Hom _ _ => k point.2) (state.map_comp σ.forward ρ.forward)))
  fresh := H.fresh
  freshMap := H.freshMap
  freshMap_identity := H.freshMap_identity
  freshMap_comp := H.freshMap_comp
  freshRelabel := H.freshRelabel
  freshRelabel_identity := H.freshRelabel_identity
  freshRelabel_comp := H.freshRelabel_comp
  freshRelabel_natural := H.freshRelabel_natural
  install v new := pair
    (Domain.Hom.comp (H.install v new)
      (pair (Domain.Hom.comp (first _ _) (first _ _)) (second _ _)))
    (Domain.Hom.comp (state.map (Embedding.append v new))
      (Domain.Hom.comp (second _ _) (first _ _)))
  install_rename := by
    rintro v v' ρ new ⟨h, s⟩ z
    refine Prod.ext (H.install_rename ρ new h z) ?_
    show state.map (ρ.extend new).forward (state.map (Embedding.append v new) s) =
      state.map (Embedding.append v' new) (state.map ρ.forward s)
    refine (congrArg (fun k : Domain.Hom _ _ => k s)
        (state.map_comp (ρ.extend new).forward (Embedding.append v new))).symm.trans
      ((congrArg (fun i => state.map i s) (Embedding.ext fun name => ?_)).trans
        (congrArg (fun k : Domain.Hom _ _ => k s)
          (state.map_comp (Embedding.append v' new) ρ.forward)))
    dsimp only [worldCategory]
    simp only [Embedding.comp_map, Embedding.append_map, Renaming.extend_forward_left]
  install_relabel := by
    rintro v a a' σ ⟨h, s⟩ z
    refine Prod.ext (H.install_relabel v σ h z) ?_
    show state.map (Renaming.extendLeft σ v).forward (state.map (Embedding.append v a) s) =
      state.map (Embedding.append v a') s
    refine (congrArg (fun k : Domain.Hom _ _ => k s)
        (state.map_comp (Renaming.extendLeft σ v).forward (Embedding.append v a))).symm.trans
      (congrArg (fun i => state.map i s) (Embedding.ext fun name => ?_))
    dsimp only [worldCategory]
    simp only [Embedding.comp_map, Embedding.append_map, Renaming.extendLeft_forward_left]
  freshEmpty := H.freshEmpty
  freshEmpty_natural := H.freshEmpty_natural
  install_empty := by
    rintro v ⟨h, s⟩
    refine Prod.ext (H.install_empty v h) ?_
    show state.map (Renaming.nil v).forward (state.map (Embedding.append v []) s) = s
    refine (congrArg (fun k : Domain.Hom _ _ => k s)
        (state.map_comp (Renaming.nil v).forward (Embedding.append v []))).symm.trans
      ((congrArg (fun i => state.map i s) (Embedding.ext fun name => ?_)).trans
        (congrArg (fun k : Domain.Hom _ _ => k s) (state.map_identity v)))
    dsimp only [worldCategory]
    simp only [Embedding.comp_map, Embedding.append_map, Renaming.nil_forward,
      Embedding.identity_map]
  freshAppend := H.freshAppend
  install_append := by
    rintro v a b ⟨h, s⟩ z z'
    refine Prod.ext (H.install_append v a b h z z') ?_
    show state.map (Embedding.append v (a ++ b)) s =
      state.map (Renaming.assoc v a b).forward
        (state.map (Embedding.append (v ++ a) b) (state.map (Embedding.append v a) s))
    refine (congrArg (fun i => state.map i s) (Renaming.assoc_append v a b)).symm.trans ?_
    refine (congrArg (fun k : Domain.Hom _ _ => k s) (state.map_comp (Renaming.assoc v a b).forward
        ((Embedding.append (v ++ a) b).comp (Embedding.append v a)))).trans ?_
    exact congrArg (fun image => state.map (Renaming.assoc v a b).forward image)
      (congrArg (fun k : Domain.Hom _ _ => k s)
        (state.map_comp (Embedding.append (v ++ a) b) (Embedding.append v a)))
  freshAppend_natural := H.freshAppend_natural

variable (H : HeapFamily.{u, w, y} source Label) (state : Family.{u, w, y} source Label)

theorem withState_heap (v : World Label) :
    (H.withState state).heap v = product (H.heap v) (state.obj v) :=
  rfl
theorem withState_rename {v v' : World Label} (ρ : Renaming v v') :
    (H.withState state).rename ρ = productMap (H.rename ρ) (state.map ρ.forward) :=
  Domain.Hom.ext fun point => (productMap_apply _ _ point.1 point.2).symm
theorem withState_fresh (v new : World Label) :
    (H.withState state).fresh v new = H.fresh v new := rfl
theorem withState_install (v new : World Label) (h : (H.heap v).space.Carrier)
    (s : (state.obj v).space.Carrier) (z : (H.fresh v new).space.Carrier) :
    (H.withState state).install v new ((h, s), z) =
      (H.install v new (h, z), state.map (Embedding.append v new) s) :=
  rfl

end HeapFamily

/-! ### Handles -/

/-- The handles of one label: names of the world carrying it, a QBS-discrete
value family at carrier `max w y`. -/
@[expose] def Family.handles (code : Label) : Family.{u, w, y} source Label where
  obj v := discrete (Space.tags source (ULift.{max w y} {n : Fin v.length // v[n] = code}))
  map i := discreteMap (Space.ofTags (fun handle =>
    ULift.up ⟨i.map handle.down.1, (i.label handle.down.1).trans handle.down.2⟩))
  map_identity v := Domain.Hom.ext fun handle =>
    (Space.ofTags_apply _ handle).trans
      (congrArg ULift.up (Subtype.ext (Embedding.identity_map v handle.down.1)))
  map_comp {a b c} j i := Domain.Hom.ext fun handle => by
    have inner := Space.ofTags_apply
        (K := Space.tags source (ULift.{max w y} {n : Fin b.length // b[n] = code}))
        (fun handle : ULift.{max w y} {n : Fin a.length // a[n] = code} =>
          (ULift.up ⟨i.map handle.down.1, (i.label handle.down.1).trans handle.down.2⟩ :
            ULift.{max w y} {n : Fin b.length // b[n] = code})) handle
    refine (Space.ofTags_apply _ handle).trans (Eq.trans ?_ (Space.ofTags_apply _ _).symm)
    refine congrArg ULift.up (Subtype.ext ((Embedding.comp_map j i _).trans (congrArg j.map ?_)))
    exact (congrArg (fun image => image.down.1) inner).symm

theorem Family.handles_map {code : Label} {v v' : World Label} (i : Embedding v v')
    (handle : ((Family.handles.{u, w, y} (source := source) code).obj v).space.Carrier) :
    (Family.handles code).map i handle =
      (ULift.up ⟨i.map handle.down.1, (i.label handle.down.1).trans handle.down.2⟩ :
        ULift.{max w y} {n : Fin v'.length // v'[n] = code}) :=
  Space.ofTags_apply _ _

/-- The handle of a name, at its own label. -/
def Family.handle (v : World Label) (n : Fin v.length) :
    ((Family.handles.{u, w, y} (source := source) v[n]).obj v).space.Carrier :=
  ULift.up ⟨n, rfl⟩

/-! ### Futures -/

variable (H : HeapFamily.{u, w, y} source Label) (A B : Family.{u, w, y} source Label)

/-- Futures of `A` at `v`: a returned extension, a value and a heap there. -/
@[expose] def future (v : World Label) : Predomain.{u, max w y} source :=
  sigma (fun ext : World Label => product (A.obj (v ++ ext)) (H.heap (v ++ ext)))

private theorem future_ext {v ext : World Label} {a a' : (A.obj (v ++ ext)).space.Carrier}
    {h h' : (H.heap (v ++ ext)).space.Carrier} (sameValue : a = a') (sameHeap : h = h') :
    (⟨ext, a, h⟩ : (future H A v).space.Carrier) = ⟨ext, a', h'⟩ := by
  subst sameValue sameHeap
  rfl

def futureRename {v v' : World Label} (ρ : Renaming v v') :
    Domain.Hom (future H A v) (future H A v') :=
  sigmaMap (fun ext => pair (Domain.Hom.comp (A.map (ρ.extend ext).forward) (first _ _))
    (Domain.Hom.comp (H.rename (ρ.extend ext)) (second _ _)))

theorem futureRename_apply {v v' : World Label} (ρ : Renaming v v') (ext : World Label)
    (a : (A.obj (v ++ ext)).space.Carrier) (h : (H.heap (v ++ ext)).space.Carrier) :
    futureRename H A ρ ⟨ext, a, h⟩ =
      ⟨ext, A.map (ρ.extend ext).forward a, H.rename (ρ.extend ext) h⟩ :=
  id rfl
theorem futureRename_identity (v : World Label) :
    futureRename H A (Renaming.identity v) = Domain.Hom.identity _ :=
  Domain.Hom.ext fun point => by
    obtain ⟨ext, a, h⟩ := point
    refine (futureRename_apply H A _ ext a h).trans (future_ext H A ?_ ?_)
    · rw [Renaming.extend_identity, Renaming.identity_forward]
      exact map_identity_apply A _ a
    · rw [Renaming.extend_identity]
      exact HeapFamily.rename_identity_apply H _ h
theorem futureRename_comp {v v' v'' : World Label} (σ : Renaming v' v'') (ρ : Renaming v v') :
    futureRename H A (σ.comp ρ) = Domain.Hom.comp (futureRename H A σ) (futureRename H A ρ) :=
  Domain.Hom.ext fun point => by
    obtain ⟨ext, a, h⟩ := point
    show futureRename H A (σ.comp ρ) ⟨ext, a, h⟩ =
      futureRename H A σ (futureRename H A ρ ⟨ext, a, h⟩)
    rw [futureRename_apply, futureRename_apply, futureRename_apply]
    refine future_ext H A ?_ ?_
    · rw [map_map, ← Renaming.comp_forward, ← Renaming.extend_comp]
    · rw [HeapFamily.rename_rename, ← Renaming.extend_comp]

/-- Flattening a future of a future, by reassociation. -/
def flatten (v : World Label) :
    Domain.Hom (sigma (fun e₁ : World Label => future H B (v ++ e₁))) (future H B v) :=
  sigmaCopair (fun e₁ => sigmaCopair (fun e₂ => Domain.Hom.comp (sigmaMk _ (e₁ ++ e₂))
    (pair (Domain.Hom.comp (B.map (Renaming.assoc v e₁ e₂).forward) (first _ _))
      (Domain.Hom.comp (H.rename (Renaming.assoc v e₁ e₂)) (second _ _)))))

theorem flatten_apply (v e₁ e₂ : World Label) (b : (B.obj ((v ++ e₁) ++ e₂)).space.Carrier)
    (h : (H.heap ((v ++ e₁) ++ e₂)).space.Carrier) :
    flatten H B v ⟨e₁, e₂, b, h⟩ =
      ⟨e₁ ++ e₂, B.map (Renaming.assoc v e₁ e₂).forward b,
        H.rename (Renaming.assoc v e₁ e₂) h⟩ :=
  id rfl

theorem future_index_eq {v e e' : World Label} (same : e = e') (a : (A.obj (v ++ e)).space.Carrier)
    (h : (H.heap (v ++ e)).space.Carrier) :
    (⟨e, a, h⟩ : (future H A v).space.Carrier) =
      ⟨e', A.map (Renaming.extendLeft (Renaming.ofEq same) v).forward a,
        H.rename (Renaming.extendLeft (Renaming.ofEq same) v) h⟩ := by
  subst same
  rw [Renaming.extendLeft_ofEq, Renaming.ofEq_rfl, Renaming.identity_forward, map_identity_apply,
    HeapFamily.rename_identity_apply]

theorem flatten_unit_left (v : World Label) (g : (future H B (v ++ [])).space.Carrier) :
    flatten H B v ⟨[], g⟩ = futureRename H B (Renaming.nil v) g := by
  obtain ⟨e₂, b, h⟩ := g
  rw [flatten_apply, futureRename_apply, Renaming.assoc_nil_triangle]
  rfl

theorem flatten_unit_right (v ext : World Label) (b : (B.obj ((v ++ ext) ++ [])).space.Carrier)
    (h : (H.heap ((v ++ ext) ++ [])).space.Carrier) :
    flatten H B v ⟨ext, [], b, h⟩ =
      ⟨ext, B.map (Renaming.nil (v ++ ext)).forward b,
        H.rename (Renaming.nil (v ++ ext)) h⟩ := by
  rw [flatten_apply, future_index_eq H B (List.append_nil ext), ← Renaming.nil_eq_ofEq, map_map,
    HeapFamily.rename_rename, ← Renaming.comp_forward, Renaming.assoc_nil_right]

theorem flatten_assoc (v a b : World Label) (g : (future H B ((v ++ a) ++ b)).space.Carrier) :
    flatten H B v ⟨a, flatten H B (v ++ a) ⟨b, g⟩⟩ =
      flatten H B v ⟨a ++ b, futureRename H B (Renaming.assoc v a b) g⟩ := by
  obtain ⟨c, x, h⟩ := g
  rw [flatten_apply, flatten_apply, futureRename_apply, flatten_apply,
    future_index_eq H B (List.append_assoc a b c), ← Renaming.assoc_eq_ofEq]
  have pentagon := Renaming.assoc_pentagon v a b c
  refine future_ext H B ?_ ?_
  · simp only [map_map]
    have forward := congrArg Renaming.forward pentagon
    simp only [Renaming.comp_forward] at forward
    simp only [Embedding.comp_assoc, forward]
  · simp only [HeapFamily.rename_rename]
    rw [pentagon, Renaming.comp_assoc]

theorem flatten_rename {v v' : World Label} (ρ : Renaming v v') (e : World Label)
    (g : (future H B (v ++ e)).space.Carrier) :
    futureRename H B ρ (flatten H B v ⟨e, g⟩) =
      flatten H B v' ⟨e, futureRename H B (ρ.extend e) g⟩ := by
  obtain ⟨e₂, b, h⟩ := g
  rw [flatten_apply, futureRename_apply, futureRename_apply, flatten_apply]
  have square : (ρ.extend (e ++ e₂)).comp (Renaming.assoc v e e₂) =
      (Renaming.assoc v' e e₂).comp ((ρ.extend e).extend e₂) := by
    refine Renaming.ext (Embedding.ext fun name => ?_)
    induction name using World.appendCases with
    | onLeft name =>
      induction name using World.appendCases with
      | onLeft name =>
        simp only [Embedding.comp_map, Renaming.comp_forward, Renaming.extend_forward_left,
            Renaming.assoc_old]
      | onRight name =>
        simp only [Embedding.comp_map, Renaming.comp_forward, Renaming.extend_forward_left,
            Renaming.extend_forward_right, Renaming.assoc_first]
    | onRight name =>
      simp only [Embedding.comp_map, Renaming.comp_forward, Renaming.extend_forward_right,
          Renaming.assoc_second]
  refine future_ext H B ?_ ?_
  · rw [map_map, map_map, ← Renaming.comp_forward, ← Renaming.comp_forward, square]
  · rw [HeapFamily.rename_rename, HeapFamily.rename_rename, square]

/-! ### Frames -/

/-- The old world and returned block, inside the framed world. -/
def frameEmbedding (v ext new : World Label) : Embedding (v ++ ext) ((v ++ new) ++ ext) :=
  (Renaming.swap v ext new).forward.comp (Embedding.append (v ++ ext) new)

/-- Install fresh data before a future, and move the installed block past the
returned one. -/
def frameFuture {v : World Label} (new : World Label) :
    Domain.Hom (product (H.fresh v new) (future H A v)) (future H A (v ++ new)) :=
  sigmaCopairWith (fun ext => Domain.Hom.comp (sigmaMk _ ext)
      (pair (Domain.Hom.comp (A.map (frameEmbedding v ext new))
          (Domain.Hom.comp (first _ _) (second _ _)))
        (Domain.Hom.comp (H.rename (Renaming.swap v ext new))
          (Domain.Hom.comp (H.install (v ++ ext) new)
            (pair (Domain.Hom.comp (second _ _) (second _ _))
              (Domain.Hom.comp (H.freshMap (Embedding.append v ext) new) (first _ _)))))))

theorem frameFuture_apply {v : World Label} (new : World Label) (z : (H.fresh v new).space.Carrier)
    (ext : World Label) (a : (A.obj (v ++ ext)).space.Carrier)
    (h : (H.heap (v ++ ext)).space.Carrier) :
    frameFuture H A new (z, ⟨ext, a, h⟩) =
      ⟨ext, A.map (frameEmbedding v ext new) a,
        H.rename (Renaming.swap v ext new)
          (H.install (v ++ ext) new (h, H.freshMap (Embedding.append v ext) new z))⟩ :=
  id rfl

theorem frameFuture_empty {v : World Label} (f : (future H A v).space.Carrier) :
    frameFuture H A [] (H.freshEmpty v, f) = futureRename H A (Renaming.nil v).symm f := by
  obtain ⟨ext, a, h⟩ := f
  rw [frameFuture_apply, futureRename_apply, H.freshEmpty_natural]
  have installed : H.install (v ++ ext) [] (h, H.freshEmpty (v ++ ext)) =
      H.rename (Renaming.nil (v ++ ext)).symm h :=
    (HeapFamily.rename_symm_rename H _ _).symm.trans
      (congrArg (fun image => H.rename (Renaming.nil (v ++ ext)).symm image) (H.install_empty _ h))
  refine future_ext H A ?_ ?_
  · refine congrArg (fun i => A.map i a) (Embedding.ext fun name => ?_)
    induction name using World.appendCases with
    | onLeft name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_left, Renaming.swap_old,
          Embedding.append_map, frameEmbedding, Renaming.symm_forward, Renaming.nil_backward]
    | onRight name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_right, Renaming.swap_first,
          Embedding.append_map, frameEmbedding]
  · rw [installed, HeapFamily.rename_rename, Renaming.swap_nil]

theorem frameFuture_append {v : World Label} (a b : World Label) (z : (H.fresh v a).space.Carrier)
    (z' : (H.fresh (v ++ a) b).space.Carrier) (f : (future H A v).space.Carrier) :
    frameFuture H A (a ++ b) (H.freshAppend v a b (z, z'), f) =
      futureRename H A (Renaming.assoc v a b)
        (frameFuture H A b (z', frameFuture H A a (z, f))) := by
  obtain ⟨ext, x, h⟩ := f
  rw [frameFuture_apply, frameFuture_apply, frameFuture_apply, futureRename_apply]
  have fresh : H.freshMap (Embedding.append (v ++ a) ext) b z' =
      H.freshMap (Renaming.swap v ext a).forward b
        (H.freshMap ((Embedding.append v ext).appendMap (Embedding.identity a)) b z') := by
    rw [HeapFamily.freshMap_freshMap, Renaming.swap_append_block]
  refine future_ext H A ?_ ?_
  · simp only [map_map]
    refine congrArg (fun i => A.map i x) (Embedding.ext fun name => ?_)
    induction name using World.appendCases with
    | onLeft name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_left, Renaming.assoc_old,
          Renaming.swap_old, Embedding.append_map, frameEmbedding]
    | onRight name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_right, Renaming.swap_first,
          Embedding.append_map, frameEmbedding]
  · rw [H.freshAppend_natural, H.install_append, fresh, ← H.install_rename]
    simp only [HeapFamily.rename_rename]
    rw [← Renaming.swap_hexagon, Renaming.comp_assoc]

theorem frameFuture_rename {v v' : World Label} (ρ : Renaming v v') (new : World Label)
    (z : (H.fresh v new).space.Carrier) (f : (future H A v).space.Carrier) :
    futureRename H A (ρ.extend new) (frameFuture H A new (z, f)) =
      frameFuture H A new (H.freshMap ρ.forward new z, futureRename H A ρ f) := by
  obtain ⟨ext, x, h⟩ := f
  rw [frameFuture_apply, futureRename_apply, futureRename_apply, frameFuture_apply]
  have fresh : H.freshMap (Embedding.append v' ext) new (H.freshMap ρ.forward new z) =
      H.freshMap (ρ.extend ext).forward new (H.freshMap (Embedding.append v ext) new z) := by
    rw [HeapFamily.freshMap_freshMap, HeapFamily.freshMap_freshMap]
    exact congrArg (fun i => H.freshMap i new z) (Embedding.ext fun name => by
      simp only [Embedding.comp_map, Embedding.append_map, Renaming.extend_forward_left])
  have square : ((ρ.extend new).extend ext).comp (Renaming.swap v ext new) =
      (Renaming.swap v' ext new).comp ((ρ.extend ext).extend new) := by
    refine Renaming.ext (Embedding.ext fun name => ?_)
    induction name using World.appendCases with
    | onLeft name =>
      induction name using World.appendCases with
      | onLeft name =>
        simp only [Embedding.comp_map, Renaming.comp_forward, Renaming.extend_forward_left,
            Renaming.swap_old]
      | onRight name =>
        simp only [Embedding.comp_map, Renaming.comp_forward, Renaming.extend_forward_left,
            Renaming.extend_forward_right, Renaming.swap_first]
    | onRight name =>
      simp only [Embedding.comp_map, Renaming.comp_forward, Renaming.extend_forward_left,
          Renaming.extend_forward_right, Renaming.swap_second]
  refine future_ext H A ?_ ?_
  · simp only [map_map]
    refine congrArg (fun i => A.map i x) (Embedding.ext fun name => ?_)
    induction name using World.appendCases with
    | onLeft name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_left, Renaming.swap_old,
          Embedding.append_map, frameEmbedding]
    | onRight name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_right, Renaming.swap_first,
          Embedding.append_map, frameEmbedding]
  · rw [fresh, ← H.install_rename, HeapFamily.rename_rename, HeapFamily.rename_rename, square]

theorem frameFuture_flatten {v : World Label} (new e₁ : World Label)
    (z : (H.fresh v new).space.Carrier) (g : (future H A (v ++ e₁)).space.Carrier) :
    frameFuture H A new (z, flatten H A v ⟨e₁, g⟩) =
      flatten H A (v ++ new) ⟨e₁, futureRename H A (Renaming.swap v e₁ new)
        (frameFuture H A new (H.freshMap (Embedding.append v e₁) new z, g))⟩ := by
  obtain ⟨e₂, x, h⟩ := g
  rw [flatten_apply, frameFuture_apply, frameFuture_apply, futureRename_apply, flatten_apply]
  have fresh : H.freshMap (Embedding.append v (e₁ ++ e₂)) new z =
      H.freshMap (Renaming.assoc v e₁ e₂).forward new
        (H.freshMap (Embedding.append (v ++ e₁) e₂) new
          (H.freshMap (Embedding.append v e₁) new z)) := by
    simp only [HeapFamily.freshMap_freshMap, Renaming.assoc_append]
  refine future_ext H A ?_ ?_
  · simp only [map_map]
    refine congrArg (fun i => A.map i x) (Embedding.ext fun name => ?_)
    induction name using World.appendCases with
    | onLeft name =>
      induction name using World.appendCases with
      | onLeft name =>
        simp only [Embedding.comp_map, Renaming.extend_forward_left, Renaming.assoc_old,
            Renaming.swap_old, Embedding.append_map, frameEmbedding]
      | onRight name =>
        simp only [Embedding.comp_map, Renaming.extend_forward_left, Renaming.assoc_first,
            Renaming.swap_old, Renaming.swap_first, Embedding.append_map, frameEmbedding]
    | onRight name =>
      simp only [Embedding.comp_map, Renaming.extend_forward_right, Renaming.assoc_second,
          Renaming.swap_first, Embedding.append_map, frameEmbedding]
  · rw [fresh, ← H.install_rename]
    simp only [HeapFamily.rename_rename]
    rw [Renaming.swap_hexagon_left, Renaming.comp_assoc]

end

end Probability.QuasiBorel.Domain.Store
