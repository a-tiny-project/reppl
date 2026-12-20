module

public import Probability.QuasiBorel.Domain.Exponential
public import Probability.QuasiBorel.Domain.Refinement

/-!
# Worlds, embeddings and value families

A world is a finite list of labels; its positions are the names, and a label is
a static descriptor (signature, permission). An embedding of worlds is a
label-preserving injection of names; its only datum is a finite map, so worlds
and embeddings form an order category with object universe `w`, hom universe
`0` and the discrete hom order (`worldCategory`).

Two embeddings act on the two blocks of appended worlds side by side
(`Embedding.appendMap`). A renaming is an embedding with an inverse embedding.
Allocation extends a world by an appended suffix; extending a renaming by the
identity on either block is the same block construction. Reassociation, the
empty block and the interchange of two appended blocks are renamings, with
their coherence laws. `Renaming.ofEq` is the renaming named by an equality of
worlds: its name map is `Fin.cast`, and a family or heap interprets it through
its own transport, never through an equality of carriers.

Every embedding is an appended complement followed by a renaming
(`Embedding.factor_append`), unique up to a renaming of the complement
(`Embedding.factor_unique`). This is a representation up to renaming, not an
equality of carriers, and no quotient is formed.

A value family (`Store.Family`, not the fibred `PredomainFamily` over a
quasi-Borel index) is a functor from worlds into predomains at carrier universe
`U = max w y`, with continuous transport along embeddings. Its type has
universe `max u (U + 1)`, and it takes values in `totalCategory`. Natural maps
between families are the general `OrderFunctor.Hom`. The Kripke arrow between
families is indexed by embeddings rather than endpoints, and refined by
naturality (`arrow`); it has the exponential laws of natural maps
(`arrowEvaluate_curry`, `arrowCurry_unique`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Store

public section

universe u w y

open Probability.Domain
open Probability.QuasiBorel.Domain.Predomain

variable {Label : Type w}

/-- A world: a finite list of labels, whose positions are the names. -/
abbrev World (Label : Type w) : Type w := List Label

namespace World

/-- A name of the left block of an appended world. -/
def left (first second : World Label) (name : Fin first.length) : Fin (first ++ second).length :=
  ⟨name.val, by simp only [List.length_append]; omega⟩

/-- A name of the right block of an appended world. -/
def right (first second : World Label) (name : Fin second.length) :
    Fin (first ++ second).length :=
  ⟨first.length + name.val, by simp only [List.length_append]; omega⟩

/-- A name of an appended world lies in one of the two blocks. -/
def split (first second : World Label) (name : Fin (first ++ second).length) :
    Fin first.length ⊕ Fin second.length :=
  if below : name.val < first.length then Sum.inl ⟨name.val, below⟩
  else Sum.inr ⟨name.val - first.length, by
    have bound := name.isLt
    simp only [List.length_append] at bound
    omega⟩

theorem left_val (first second : World Label) (name : Fin first.length) :
    (left first second name).val = name.val :=
  id rfl

theorem right_val (first second : World Label) (name : Fin second.length) :
    (right first second name).val = first.length + name.val :=
  id rfl

theorem getElem_left (first second : World Label) (name : Fin first.length) :
    (first ++ second)[left first second name] = first[name] := by
  simp only [Fin.getElem_fin, left_val, List.getElem_append_left name.isLt]

theorem getElem_right (first second : World Label) (name : Fin second.length) :
    (first ++ second)[right first second name] = second[name] := by
  simp only [Fin.getElem_fin, right_val,
    List.getElem_append_right (Nat.le_add_right first.length name.val), Nat.add_sub_cancel_left]

theorem split_left (first second : World Label) (name : Fin first.length) :
    split first second (left first second name) = Sum.inl name :=
  (dite_eq_left name.isLt).trans rfl

theorem split_right (first second : World Label) (name : Fin second.length) :
    split first second (right first second name) = Sum.inr name :=
  (dite_eq_right (fun below : first.length + name.val < first.length => by omega)).trans
    (congrArg Sum.inr (Fin.ext (by simp only [right_val, Nat.add_sub_cancel_left])))

/-- Every name of an appended world is reassembled from its block. -/
theorem split_reassemble (first second : World Label) (name : Fin (first ++ second).length) :
    Sum.elim (left first second) (right first second) (split first second name) = name := by
  by_cases below : name.val < first.length
  · rw [split, dite_eq_left below]
    rfl
  · rw [split, dite_eq_right below]
    exact Fin.ext (by simp only [Sum.elim_inr, right_val]; omega)

/-- A property of the names of an appended world holds when it holds on each
block. -/
@[elab_as_elim]
theorem appendCases {first second : World Label} {motive : Fin (first ++ second).length → Prop}
    (onLeft : ∀ name, motive (left first second name))
    (onRight : ∀ name, motive (right first second name)) (name : Fin (first ++ second).length) :
    motive name := by
  rw [← split_reassemble first second name]
  cases split first second name with
  | inl old => exact onLeft old
  | inr fresh => exact onRight fresh

theorem left_injective (first second : World Label) {a b : Fin first.length}
    (same : left first second a = left first second b) : a = b :=
  Fin.ext (by simpa only [left_val] using congrArg Fin.val same)

theorem right_injective (first second : World Label) {a b : Fin second.length}
    (same : right first second a = right first second b) : a = b :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val same))

theorem left_ne_right (first second : World Label) (a : Fin first.length)
    (b : Fin second.length) : left first second a ≠ right first second b := fun same => by
  have values := congrArg Fin.val same
  simp only [left_val, right_val] at values
  have bound := a.isLt
  omega

/-- A map out of an appended world, given on each block and glued by `split`. -/
def blockMap {first second : World Label} {Target : Type} (onLeft : Fin first.length → Target)
    (onRight : Fin second.length → Target) (name : Fin (first ++ second).length) : Target :=
  Sum.elim onLeft onRight (split first second name)

theorem blockMap_left {first second : World Label} {Target : Type}
    (onLeft : Fin first.length → Target) (onRight : Fin second.length → Target)
    (name : Fin first.length) : blockMap onLeft onRight (left first second name) = onLeft name := by
  simp only [blockMap, split_left, Sum.elim_inl]

theorem blockMap_right {first second : World Label} {Target : Type}
    (onLeft : Fin first.length → Target) (onRight : Fin second.length → Target)
    (name : Fin second.length) :
    blockMap onLeft onRight (right first second name) = onRight name := by
  simp only [blockMap, split_right, Sum.elim_inr]

end World

open World

/-- A label-preserving injection of names. -/
structure Embedding (first second : World Label) : Type where
  map : Fin first.length → Fin second.length
  injective : ∀ {a b}, map a = map b → a = b
  label : ∀ name, second[map name] = first[name]

namespace Embedding

variable {first second third fourth : World Label}

theorem ext {i j : Embedding first second} (equal : ∀ name, i.map name = j.map name) : i = j := by
  obtain ⟨map, _, _⟩ := i
  obtain ⟨map', _, _⟩ := j
  obtain rfl : map = map' := funext equal
  rfl

/-- An embedding from a map with a left inverse. -/
def ofInverse (map : Fin first.length → Fin second.length)
    (inverse : Fin second.length → Fin first.length)
    (inverse_map : ∀ name, inverse (map name) = name)
    (label : ∀ name, second[map name] = first[name]) : Embedding first second :=
  ⟨map, fun {a b} same =>
    (inverse_map a).symm.trans ((congrArg inverse same).trans (inverse_map b)), label⟩

theorem ofInverse_map (map : Fin first.length → Fin second.length)
    (inverse : Fin second.length → Fin first.length)
    (inverse_map : ∀ name, inverse (map name) = name)
    (label : ∀ name, second[map name] = first[name]) (name : Fin first.length) :
    (ofInverse map inverse inverse_map label).map name = map name :=
  id rfl

def identity (world : World Label) : Embedding world world :=
  ⟨fun name => name, fun same => same, fun _ => rfl⟩

def comp (after : Embedding second third) (before : Embedding first second) :
    Embedding first third :=
  ⟨fun name => after.map (before.map name), fun same => before.injective (after.injective same),
    fun name => (after.label _).trans (before.label name)⟩

theorem identity_map (world : World Label) (name : Fin world.length) :
    (identity world).map name = name :=
  id rfl

theorem comp_map (after : Embedding second third) (before : Embedding first second)
    (name : Fin first.length) : (after.comp before).map name = after.map (before.map name) :=
  id rfl

theorem identity_comp (i : Embedding first second) : (identity second).comp i = i :=
  ext fun _ => rfl

theorem comp_identity (i : Embedding first second) : i.comp (identity first) = i :=
  ext fun _ => rfl

theorem comp_assoc (k : Embedding third fourth) (j : Embedding second third)
    (i : Embedding first second) : (k.comp j).comp i = k.comp (j.comp i) :=
  ext fun _ => rfl

/-- The canonical fresh names: the old world is the left block of the extension. -/
def append (world new : World Label) : Embedding world (world ++ new) :=
  ⟨World.left world new, fun same => World.left_injective world new same,
    fun name => World.getElem_left world new name⟩

theorem append_map (world new : World Label) (name : Fin world.length) :
    (append world new).map name = World.left world new name :=
  id rfl

/-- Two embeddings acting side by side on the blocks of appended worlds. -/
def appendMap {first first' second second' : World Label} (i : Embedding first first')
    (j : Embedding second second') : Embedding (first ++ second) (first' ++ second') where
  map := World.blockMap (fun name => World.left first' second' (i.map name))
    (fun name => World.right first' second' (j.map name))
  injective := by
    intro a b
    induction a using World.appendCases with
    | onLeft a =>
      induction b using World.appendCases with
      | onLeft b =>
        simp only [World.blockMap_left]
        exact fun same => congrArg _ (i.injective (World.left_injective _ _ same))
      | onRight b =>
        simp only [World.blockMap_left, World.blockMap_right]
        exact fun same => absurd same (World.left_ne_right _ _ _ _)
    | onRight a =>
      induction b using World.appendCases with
      | onLeft b =>
        simp only [World.blockMap_left, World.blockMap_right]
        exact fun same => absurd same.symm (World.left_ne_right _ _ _ _)
      | onRight b =>
        simp only [World.blockMap_right]
        exact fun same => congrArg _ (j.injective (World.right_injective _ _ same))
  label := by
    intro name
    induction name using World.appendCases with
    | onLeft name => simp only [World.blockMap_left, World.getElem_left, i.label]
    | onRight name => simp only [World.blockMap_right, World.getElem_right, j.label]

section AppendMap

variable {first first' first'' second second' second'' : World Label}

theorem appendMap_left (i : Embedding first first') (j : Embedding second second')
    (name : Fin first.length) :
    (i.appendMap j).map (World.left first second name) = World.left first' second' (i.map name) :=
  World.blockMap_left _ _ name

theorem appendMap_right (i : Embedding first first') (j : Embedding second second')
    (name : Fin second.length) :
    (i.appendMap j).map (World.right first second name) =
      World.right first' second' (j.map name) :=
  World.blockMap_right _ _ name

theorem appendMap_identity (first second : World Label) :
    (identity first).appendMap (identity second) = identity (first ++ second) := by
  apply ext
  intro name
  induction name using World.appendCases with
  | onLeft name => exact appendMap_left _ _ name
  | onRight name => exact appendMap_right _ _ name

theorem appendMap_comp (i' : Embedding first' first'') (i : Embedding first first')
    (j' : Embedding second' second'') (j : Embedding second second') :
    (i'.comp i).appendMap (j'.comp j) = (i'.appendMap j').comp (i.appendMap j) := by
  apply ext
  intro name
  induction name using World.appendCases with
  | onLeft name => simp only [comp_map, appendMap_left]
  | onRight name => simp only [comp_map, appendMap_right]

theorem appendMap_append (i : Embedding first first') (j : Embedding second second') :
    (i.appendMap j).comp (append first second) = (append first' second').comp i :=
  ext fun name => by simp only [comp_map, append_map, appendMap_left]

end AppendMap

end Embedding

/-- A renaming: an embedding with an inverse embedding. -/
structure Renaming (first second : World Label) : Type where
  forward : Embedding first second
  backward : Embedding second first
  backward_forward : backward.comp forward = Embedding.identity first
  forward_backward : forward.comp backward = Embedding.identity second

namespace Renaming

variable {first second third : World Label}

theorem backward_forward_map (ρ : Renaming first second) (name : Fin first.length) :
    ρ.backward.map (ρ.forward.map name) = name :=
  congrArg (fun i : Embedding first first => i.map name) ρ.backward_forward

theorem forward_backward_map (ρ : Renaming first second) (name : Fin second.length) :
    ρ.forward.map (ρ.backward.map name) = name :=
  congrArg (fun i : Embedding second second => i.map name) ρ.forward_backward

theorem ext {ρ σ : Renaming first second} (equal : ρ.forward = σ.forward) : ρ = σ := by
  have backward : ρ.backward = σ.backward := Embedding.ext fun name =>
    (congrArg ρ.backward.map (σ.forward_backward_map name).symm).trans
      ((congrArg (fun i : Embedding first second => ρ.backward.map (i.map (σ.backward.map name)))
        equal.symm).trans (ρ.backward_forward_map _))
  obtain ⟨forward, backward', _, _⟩ := ρ
  obtain ⟨forward', backward'', _, _⟩ := σ
  dsimp only at equal backward
  subst equal backward
  rfl

/-- A renaming from mutually inverse name maps, the first preserving labels. -/
def ofMaps (forward : Fin first.length → Fin second.length)
    (backward : Fin second.length → Fin first.length)
    (backward_forward : ∀ name, backward (forward name) = name)
    (forward_backward : ∀ name, forward (backward name) = name)
    (label : ∀ name, second[forward name] = first[name]) : Renaming first second :=
  ⟨Embedding.ofInverse forward backward backward_forward label,
    Embedding.ofInverse backward forward forward_backward fun name =>
      (label (backward name)).symm.trans
        (congrArg (fun k : Fin second.length => second[k]) (forward_backward name)),
    Embedding.ext backward_forward, Embedding.ext forward_backward⟩

theorem ofMaps_forward (forward : Fin first.length → Fin second.length)
    (backward : Fin second.length → Fin first.length)
    (backward_forward : ∀ name, backward (forward name) = name)
    (forward_backward : ∀ name, forward (backward name) = name)
    (label : ∀ name, second[forward name] = first[name]) (name : Fin first.length) :
    (ofMaps forward backward backward_forward forward_backward label).forward.map name =
      forward name :=
  id rfl

theorem ofMaps_backward (forward : Fin first.length → Fin second.length)
    (backward : Fin second.length → Fin first.length)
    (backward_forward : ∀ name, backward (forward name) = name)
    (forward_backward : ∀ name, forward (backward name) = name)
    (label : ∀ name, second[forward name] = first[name]) (name : Fin second.length) :
    (ofMaps forward backward backward_forward forward_backward label).backward.map name =
      backward name :=
  id rfl

def identity (world : World Label) : Renaming world world :=
  ⟨Embedding.identity world, Embedding.identity world, Embedding.identity_comp _,
    Embedding.identity_comp _⟩

def comp (after : Renaming second third) (before : Renaming first second) : Renaming first third :=
  ⟨after.forward.comp before.forward, before.backward.comp after.backward,
    Embedding.ext fun name => by
      simp only [Embedding.comp_map, backward_forward_map, Embedding.identity_map],
    Embedding.ext fun name => by
      simp only [Embedding.comp_map, forward_backward_map, Embedding.identity_map]⟩

def symm (ρ : Renaming first second) : Renaming second first :=
  ⟨ρ.backward, ρ.forward, ρ.forward_backward, ρ.backward_forward⟩

theorem identity_forward (world : World Label) :
    (identity world).forward = Embedding.identity world :=
  id rfl

theorem identity_backward (world : World Label) :
    (identity world).backward = Embedding.identity world :=
  id rfl

theorem comp_forward (after : Renaming second third) (before : Renaming first second) :
    (after.comp before).forward = after.forward.comp before.forward :=
  id rfl

theorem comp_backward (after : Renaming second third) (before : Renaming first second) :
    (after.comp before).backward = before.backward.comp after.backward :=
  id rfl

theorem symm_forward (ρ : Renaming first second) : ρ.symm.forward = ρ.backward :=
  id rfl

theorem symm_backward (ρ : Renaming first second) : ρ.symm.backward = ρ.forward :=
  id rfl

theorem identity_comp (ρ : Renaming first second) : (identity second).comp ρ = ρ :=
  ext (Embedding.identity_comp _)

theorem comp_identity (ρ : Renaming first second) : ρ.comp (identity first) = ρ :=
  ext (Embedding.comp_identity _)

theorem comp_assoc {fourth : World Label} (σ : Renaming third fourth) (τ : Renaming second third)
    (ρ : Renaming first second) : (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) :=
  ext (Embedding.comp_assoc _ _ _)

/-! ### Block renamings -/

section Blocks

variable {first' second' : World Label}

/-- Two renamings acting side by side on the blocks of appended worlds. -/
def appendMap (ρ : Renaming first first') (σ : Renaming second second') :
    Renaming (first ++ second) (first' ++ second') :=
  ⟨ρ.forward.appendMap σ.forward, ρ.backward.appendMap σ.backward,
    by rw [← Embedding.appendMap_comp, ρ.backward_forward, σ.backward_forward,
      Embedding.appendMap_identity],
    by rw [← Embedding.appendMap_comp, ρ.forward_backward, σ.forward_backward,
      Embedding.appendMap_identity]⟩

theorem appendMap_forward (ρ : Renaming first first') (σ : Renaming second second') :
    (ρ.appendMap σ).forward = ρ.forward.appendMap σ.forward :=
  id rfl

theorem appendMap_symm (ρ : Renaming first first') (σ : Renaming second second') :
    (ρ.appendMap σ).symm = ρ.symm.appendMap σ.symm :=
  id rfl

/-- A renaming of the old world, extended by the identity on an appended block. -/
def extend (ρ : Renaming first first') (new : World Label) :
    Renaming (first ++ new) (first' ++ new) :=
  ρ.appendMap (identity new)

/-- A renaming of an appended block, extended by the identity on the old world. -/
def extendLeft (σ : Renaming second second') (world : World Label) :
    Renaming (world ++ second) (world ++ second') :=
  (identity world).appendMap σ

theorem extend_forward_left (ρ : Renaming first first') (new : World Label)
    (name : Fin first.length) :
    (ρ.extend new).forward.map (World.left first new name) =
      World.left first' new (ρ.forward.map name) :=
  Embedding.appendMap_left _ _ name

theorem extend_forward_right (ρ : Renaming first first') (new : World Label)
    (name : Fin new.length) :
    (ρ.extend new).forward.map (World.right first new name) = World.right first' new name :=
  Embedding.appendMap_right _ _ name

theorem extendLeft_forward_left (σ : Renaming second second') (world : World Label)
    (name : Fin world.length) :
    (σ.extendLeft world).forward.map (World.left world second name) =
      World.left world second' name :=
  Embedding.appendMap_left _ _ name

theorem extendLeft_forward_right (σ : Renaming second second') (world : World Label)
    (name : Fin second.length) :
    (σ.extendLeft world).forward.map (World.right world second name) =
      World.right world second' (σ.forward.map name) :=
  Embedding.appendMap_right _ _ name

theorem extend_symm (ρ : Renaming first first') (new : World Label) :
    (ρ.extend new).symm = ρ.symm.extend new :=
  id rfl

theorem extendLeft_symm (σ : Renaming second second') (world : World Label) :
    (σ.extendLeft world).symm = σ.symm.extendLeft world :=
  id rfl

end Blocks

theorem extend_identity (world new : World Label) :
    (identity world).extend new = identity (world ++ new) :=
  ext (Embedding.appendMap_identity world new)

theorem extend_comp (after : Renaming second third) (before : Renaming first second)
    (new : World Label) :
    (after.comp before).extend new = (after.extend new).comp (before.extend new) :=
  ext (by
    rw [comp_forward, extend, extend, extend, appendMap_forward, appendMap_forward,
      appendMap_forward, comp_forward, ← Embedding.appendMap_comp, identity_forward,
      Embedding.identity_comp])

/-- A renaming along an equality of worlds: the name map is `Fin.cast`. -/
def ofEq (same : first = second) : Renaming first second :=
  ofMaps (Fin.cast (congrArg List.length same)) (Fin.cast (congrArg List.length same.symm))
    (fun _ => rfl) (fun _ => rfl) (fun _ => by subst same; rfl)

theorem ofEq_forward_val (same : first = second) (name : Fin first.length) :
    ((ofEq same).forward.map name).val = name.val :=
  id rfl

theorem ofEq_backward_val (same : first = second) (name : Fin second.length) :
    ((ofEq same).backward.map name).val = name.val :=
  id rfl

theorem ofEq_rfl (world : World Label) : ofEq (rfl : world = world) = identity world :=
  ext (Embedding.ext fun _ => rfl)

theorem ofEq_comp {first second third : World Label} (after : second = third)
    (before : first = second) : (ofEq after).comp (ofEq before) = ofEq (before.trans after) := by
  subst after before
  rw [ofEq_rfl, identity_comp]

theorem ofEq_symm (same : first = second) : (ofEq same).symm = ofEq same.symm := by
  subst same
  rfl

theorem extend_ofEq {first first' : World Label} (same : first = first') (new : World Label) :
    (ofEq same).extend new = ofEq (congrArg (· ++ new) same) := by
  subst same
  rw [ofEq_rfl, extend_identity, ofEq_rfl]

theorem extendLeft_ofEq {second second' : World Label} (same : second = second')
    (world : World Label) : (ofEq same).extendLeft world = ofEq (congrArg (world ++ ·) same) := by
  subst same
  rw [ofEq_rfl, ofEq_rfl]
  exact ext (Embedding.appendMap_identity world second)

/-- Reassociation of two appended blocks. -/
def assoc (world first second : World Label) :
    Renaming ((world ++ first) ++ second) (world ++ (first ++ second)) :=
  ofEq (List.append_assoc world first second)

/-- The empty appended block. -/
def nil (world : World Label) : Renaming (world ++ []) world :=
  ofEq (List.append_nil world)

theorem assoc_eq_ofEq (world first second : World Label) :
    assoc world first second = ofEq (List.append_assoc world first second) :=
  id rfl

theorem nil_eq_ofEq (world : World Label) : nil world = ofEq (List.append_nil world) :=
  id rfl

section Names

variable (world first second : World Label)

theorem assoc_old (name : Fin world.length) :
    (assoc world first second).forward.map
        (World.left (world ++ first) second (World.left world first name)) =
      World.left world (first ++ second) name :=
  Fin.ext rfl

theorem assoc_first (name : Fin first.length) :
    (assoc world first second).forward.map
        (World.left (world ++ first) second (World.right world first name)) =
      World.right world (first ++ second) (World.left first second name) :=
  Fin.ext rfl

theorem assoc_second (name : Fin second.length) :
    (assoc world first second).forward.map (World.right (world ++ first) second name) =
      World.right world (first ++ second) (World.right first second name) :=
  Fin.ext (by
    simp only [ofEq_forward_val, assoc, World.right_val, List.length_append]
    omega)

theorem nil_forward (name : Fin world.length) :
    (nil world).forward.map (World.left world [] name) = name :=
  Fin.ext rfl

theorem nil_backward (name : Fin world.length) :
    (nil world).backward.map name = World.left world [] name :=
  Fin.ext rfl

end Names

/-! ### Interchange of two appended blocks -/

/-- The name map of the interchange: old names stay, the two blocks swap. -/
def swapMap (world first second : World Label) (name : Fin ((world ++ first) ++ second).length) :
    Fin ((world ++ second) ++ first).length :=
  World.blockMap
    (World.blockMap (fun name => World.left _ first (World.left world second name))
      (World.right (world ++ second) first))
    (fun name => World.left _ first (World.right world second name)) name

section Swap

variable (world first second : World Label)

theorem swapMap_old (name : Fin world.length) :
    swapMap world first second (World.left _ second (World.left world first name)) =
      World.left _ first (World.left world second name) := by
  simp only [swapMap, World.blockMap_left]

theorem swapMap_first (name : Fin first.length) :
    swapMap world first second (World.left _ second (World.right world first name)) =
      World.right (world ++ second) first name := by
  simp only [swapMap, World.blockMap_left, World.blockMap_right]

theorem swapMap_second (name : Fin second.length) :
    swapMap world first second (World.right (world ++ first) second name) =
      World.left _ first (World.right world second name) := by
  simp only [swapMap, World.blockMap_right]

theorem swapMap_swapMap (name : Fin ((world ++ first) ++ second).length) :
    swapMap world second first (swapMap world first second name) = name := by
  induction name using World.appendCases with
  | onLeft name =>
    induction name using World.appendCases with
    | onLeft name => simp only [swapMap_old]
    | onRight name => simp only [swapMap_first, swapMap_second]
  | onRight name => simp only [swapMap_second, swapMap_first]

theorem swapMap_label (name : Fin ((world ++ first) ++ second).length) :
    ((world ++ second) ++ first)[swapMap world first second name] =
      ((world ++ first) ++ second)[name] := by
  induction name using World.appendCases with
  | onLeft name =>
    induction name using World.appendCases with
    | onLeft name => simp only [swapMap_old, World.getElem_left]
    | onRight name => simp only [swapMap_first, World.getElem_left, World.getElem_right]
  | onRight name => simp only [swapMap_second, World.getElem_left, World.getElem_right]

end Swap

/-- The interchange of two appended blocks. -/
def swap (world first second : World Label) :
    Renaming ((world ++ first) ++ second) ((world ++ second) ++ first) :=
  ofMaps (swapMap world first second) (swapMap world second first)
    (swapMap_swapMap world first second) (swapMap_swapMap world second first)
    (swapMap_label world first second)

section SwapNames

variable (world first second : World Label)

theorem swap_old (name : Fin world.length) :
    (swap world first second).forward.map (World.left _ second (World.left world first name)) =
      World.left _ first (World.left world second name) :=
  swapMap_old world first second name

theorem swap_first (name : Fin first.length) :
    (swap world first second).forward.map (World.left _ second (World.right world first name)) =
      World.right (world ++ second) first name :=
  swapMap_first world first second name

theorem swap_second (name : Fin second.length) :
    (swap world first second).forward.map (World.right (world ++ first) second name) =
      World.left _ first (World.right world second name) :=
  swapMap_second world first second name

theorem swap_symm : (swap world first second).symm = swap world second first :=
  id rfl

end SwapNames

/-! ### Coherence -/

section Coherence

variable {world first second third : World Label}

theorem assoc_pentagon (world first second third : World Label) :
    (assoc world first (second ++ third)).comp (assoc (world ++ first) second third) =
      ((extendLeft (assoc first second third) world).comp
          (assoc world (first ++ second) third)).comp
        (extend (assoc world first second) third) := by
  simp only [assoc, extendLeft_ofEq, extend_ofEq, ofEq_comp]

theorem assoc_nil_triangle (world first : World Label) :
    assoc world [] first = extend (nil world) first := by
  simp only [assoc, nil, extend_ofEq]

theorem assoc_nil_right (world first : World Label) :
    (extendLeft (nil first) world).comp (assoc world first []) = nil (world ++ first) := by
  simp only [assoc, nil, extendLeft_ofEq, ofEq_comp]

theorem assoc_natural {world' first' second' : World Label} (i : Embedding world world')
    (j : Embedding first first') (k : Embedding second second') :
    (assoc world' first' second').forward.comp ((i.appendMap j).appendMap k) =
      (i.appendMap (j.appendMap k)).comp (assoc world first second).forward := by
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    induction name using World.appendCases with
    | onLeft name => simp only [Embedding.comp_map, Embedding.appendMap_left, assoc_old]
    | onRight name =>
      simp only [Embedding.comp_map, Embedding.appendMap_left, Embedding.appendMap_right,
        assoc_first]
  | onRight name =>
    simp only [Embedding.comp_map, Embedding.appendMap_right, assoc_second]

theorem swap_natural {world' first' second' : World Label} (i : Embedding world world')
    (j : Embedding first first') (k : Embedding second second') :
    (swap world' first' second').forward.comp ((i.appendMap j).appendMap k) =
      ((i.appendMap k).appendMap j).comp (swap world first second).forward := by
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    induction name using World.appendCases with
    | onLeft name => simp only [Embedding.comp_map, Embedding.appendMap_left, swap_old]
    | onRight name =>
      simp only [Embedding.comp_map, Embedding.appendMap_left, Embedding.appendMap_right,
        swap_first]
  | onRight name =>
    simp only [Embedding.comp_map, Embedding.appendMap_left, Embedding.appendMap_right,
      swap_second]

theorem swap_append (world first second : World Label) :
    ((swap world first second).forward).comp
        ((Embedding.append (world ++ first) second).comp (Embedding.append world first)) =
      (Embedding.append (world ++ second) first).comp (Embedding.append world second) :=
  Embedding.ext fun name => by simp only [Embedding.comp_map, Embedding.append_map, swap_old]

theorem swap_append_block (world fresh first : World Label) :
    (swap world fresh first).forward.comp
        ((Embedding.append world fresh).appendMap (Embedding.identity first)) =
      Embedding.append (world ++ first) fresh := by
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    simp only [Embedding.comp_map, Embedding.appendMap_left, Embedding.append_map, swap_old]
  | onRight name =>
    simp only [Embedding.comp_map, Embedding.appendMap_right, Embedding.append_map,
      Embedding.identity_map, swap_second]

theorem assoc_append (world first second : World Label) :
    (assoc world first second).forward.comp
        ((Embedding.append (world ++ first) second).comp (Embedding.append world first)) =
      Embedding.append world (first ++ second) :=
  Embedding.ext fun name => by simp only [Embedding.comp_map, Embedding.append_map, assoc_old]

theorem swap_nil (world fresh : World Label) :
    (swap world fresh []).comp (nil (world ++ fresh)).symm = extend (nil world).symm fresh := by
  apply ext
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    simp only [comp_forward, Embedding.comp_map, symm_forward, nil_backward, swap_old,
      extend_forward_left]
  | onRight name =>
    simp only [comp_forward, Embedding.comp_map, symm_forward, nil_backward, swap_first,
      extend_forward_right]

theorem swap_hexagon (world fresh first second : World Label) :
    ((extend (assoc world first second) fresh).comp (swap (world ++ first) fresh second)).comp
        (extend (swap world fresh first) second) =
      (swap world fresh (first ++ second)).comp (assoc (world ++ fresh) first second) := by
  apply ext
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    induction name using World.appendCases with
    | onLeft name =>
      induction name using World.appendCases with
      | onLeft name =>
        simp only [comp_forward, Embedding.comp_map, extend_forward_left, swap_old, assoc_old]
      | onRight name =>
        simp only [comp_forward, Embedding.comp_map, extend_forward_left, extend_forward_right,
          swap_first, assoc_old]
    | onRight name =>
      simp only [comp_forward, Embedding.comp_map, extend_forward_left, swap_second, swap_old,
        assoc_first]
  | onRight name =>
    simp only [comp_forward, Embedding.comp_map, extend_forward_right, swap_second,
      extend_forward_left, assoc_second]

theorem swap_hexagon_left (world first second fresh : World Label) :
    (swap world (first ++ second) fresh).comp (extend (assoc world first second) fresh) =
      ((assoc (world ++ fresh) first second).comp (extend (swap world first fresh) second)).comp
        (swap (world ++ first) second fresh) := by
  apply ext
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    induction name using World.appendCases with
    | onLeft name =>
      induction name using World.appendCases with
      | onLeft name =>
        simp only [comp_forward, Embedding.comp_map, extend_forward_left, swap_old, assoc_old]
      | onRight name =>
        simp only [comp_forward, Embedding.comp_map, extend_forward_left, swap_old, swap_first,
          assoc_first]
    | onRight name =>
      simp only [comp_forward, Embedding.comp_map, extend_forward_left, assoc_second, swap_first,
        extend_forward_right]
  | onRight name =>
    simp only [comp_forward, Embedding.comp_map, extend_forward_right, swap_second,
      extend_forward_left, assoc_old]

end Coherence

/-- A renaming that fixes the old block of appended worlds acts on the new block
alone. -/
theorem eq_extendLeft {world first second : World Label}
    (τ : Renaming (world ++ first) (world ++ second))
    (fixes : τ.forward.comp (Embedding.append world first) = Embedding.append world second) :
    ∃ σ : Renaming first second, τ = σ.extendLeft world := by
  have fixesBack :
      τ.backward.comp (Embedding.append world second) = Embedding.append world first := by
    rw [← fixes, ← Embedding.comp_assoc, τ.backward_forward, Embedding.identity_comp]
  have fixed : ∀ {a b : World Label} (e : Embedding (world ++ a) (world ++ b))
      (fixes : e.comp (Embedding.append world a) = Embedding.append world b)
      (name : Fin a.length),
      ∃ image, e.map (World.right world a name) = World.right world b image := by
    intro a b e fixes name
    generalize equal : e.map (World.right world a name) = image
    induction image using World.appendCases with
    | onLeft old =>
      have left : e.map (World.left world a old) = World.left world b old :=
        congrArg (fun i : Embedding world (world ++ b) => i.map old) fixes
      exact absurd (e.injective (equal.trans left.symm)).symm (World.left_ne_right _ _ _ _)
    | onRight image => exact ⟨image, rfl⟩
  obtain ⟨forward, hforward⟩ := Classical.axiomOfChoice (fixed τ.forward fixes)
  obtain ⟨backward, hbackward⟩ := Classical.axiomOfChoice (fixed τ.backward fixesBack)
  have backward_forward : ∀ name, backward (forward name) = name := fun name =>
    World.right_injective world first (by
      rw [← hbackward, ← hforward, τ.backward_forward_map])
  have forward_backward : ∀ name, forward (backward name) = name := fun name =>
    World.right_injective world second (by
      rw [← hforward, ← hbackward, τ.forward_backward_map])
  have label : ∀ name, second[forward name] = first[name] := fun name => by
    have equal := τ.forward.label (World.right world first name)
    simp only [hforward, World.getElem_right] at equal
    exact equal
  refine ⟨ofMaps forward backward backward_forward forward_backward label, ext ?_⟩
  apply Embedding.ext
  intro name
  induction name using World.appendCases with
  | onLeft name =>
    rw [extendLeft_forward_left]
    exact congrArg (fun i : Embedding world (world ++ second) => i.map name) fixes
  | onRight name => rw [extendLeft_forward_right, ofMaps_forward, hforward]

end Renaming

/-! ### Factorization through an appended complement -/

namespace Embedding

variable {first second : World Label}

open Classical in
/-- The names of the target outside the image, in order. -/
noncomputable def outside (i : Embedding first second) : List (Fin second.length) :=
  (List.finRange second.length).filter (fun name => !decide (∃ old, i.map old = name))

/-- The labels of the target outside the image, in order. -/
noncomputable def complement (i : Embedding first second) : World Label :=
  i.outside.map (fun name => second[name])

theorem length_complement (i : Embedding first second) :
    i.complement.length = i.outside.length :=
  List.length_map _

theorem outside_nodup (i : Embedding first second) : i.outside.Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)

theorem mem_outside (i : Embedding first second) (name : Fin second.length) :
    name ∈ i.outside ↔ ¬ ∃ old, i.map old = name := by
  simp [outside]

/-- The name outside the image at a position of the complement. -/
noncomputable def outsideAt (i : Embedding first second) (fresh : Fin i.complement.length) :
    Fin second.length :=
  i.outside[fresh.val]'(i.length_complement ▸ fresh.isLt)

theorem outsideAt_injective (i : Embedding first second) {a b : Fin i.complement.length}
    (same : i.outsideAt a = i.outsideAt b) : a = b :=
  Fin.ext ((List.Nodup.getElem_inj (i := a.val) (j := b.val)
    (hi := i.length_complement ▸ a.isLt) (hj := i.length_complement ▸ b.isLt)
    i.outside_nodup).mp same)

theorem outsideAt_not_image (i : Embedding first second) (fresh : Fin i.complement.length)
    (old : Fin first.length) : i.map old ≠ i.outsideAt fresh := fun same =>
  (i.mem_outside _).mp (List.getElem_mem (l := i.outside) (n := fresh.val) _) ⟨old, same⟩

theorem outsideAt_label (i : Embedding first second) (fresh : Fin i.complement.length) :
    second[i.outsideAt fresh] = i.complement[fresh] :=
  (List.getElem_map (fun name : Fin second.length => second[name])).symm

/-- The names of the complemented world, sent to the target: the old block along
the embedding, the complement block to the names outside the image. -/
noncomputable def factorMap (i : Embedding first second)
    (name : Fin (first ++ i.complement).length) : Fin second.length :=
  World.blockMap i.map i.outsideAt name

theorem factorMap_left (i : Embedding first second) (name : Fin first.length) :
    i.factorMap (World.left first i.complement name) = i.map name :=
  World.blockMap_left _ _ name

theorem factorMap_right (i : Embedding first second) (fresh : Fin i.complement.length) :
    i.factorMap (World.right first i.complement fresh) = i.outsideAt fresh :=
  World.blockMap_right _ _ fresh

theorem factorMap_injective (i : Embedding first second)
    {a b : Fin (first ++ i.complement).length} (same : i.factorMap a = i.factorMap b) : a = b := by
  revert same
  induction a using World.appendCases with
  | onLeft a =>
    induction b using World.appendCases with
    | onLeft b =>
      rw [factorMap_left, factorMap_left]
      exact fun same => congrArg _ (i.injective same)
    | onRight b =>
      rw [factorMap_left, factorMap_right]
      exact fun same => absurd same (i.outsideAt_not_image b a)
  | onRight a =>
    induction b using World.appendCases with
    | onLeft b =>
      rw [factorMap_left, factorMap_right]
      exact fun same => absurd same.symm (i.outsideAt_not_image a b)
    | onRight b =>
      rw [factorMap_right, factorMap_right]
      exact fun same => congrArg _ (i.outsideAt_injective same)

theorem factorMap_label (i : Embedding first second) (name : Fin (first ++ i.complement).length) :
    second[i.factorMap name] = (first ++ i.complement)[name] := by
  induction name using World.appendCases with
  | onLeft name => simp only [factorMap_left, World.getElem_left, i.label]
  | onRight name => simp only [factorMap_right, World.getElem_right, outsideAt_label]

theorem factorMap_surjective (i : Embedding first second) (name : Fin second.length) :
    ∃ origin, i.factorMap origin = name := by
  by_cases image : ∃ old, i.map old = name
  · obtain ⟨old, equal⟩ := image
    exact ⟨World.left first i.complement old, (i.factorMap_left old).trans equal⟩
  · obtain ⟨index, bound, equal⟩ := List.getElem_of_mem ((i.mem_outside name).mpr image)
    exact ⟨World.right first i.complement ⟨index, i.length_complement ▸ bound⟩,
      (i.factorMap_right _).trans equal⟩

/-- Every embedding is the canonical append into the complemented world followed by
a renaming. -/
noncomputable def factor (i : Embedding first second) : Renaming (first ++ i.complement) second :=
  Renaming.ofMaps i.factorMap (fun name => Classical.choose (i.factorMap_surjective name))
    (fun _ => i.factorMap_injective (Classical.choose_spec (i.factorMap_surjective _)))
    (fun name => Classical.choose_spec (i.factorMap_surjective name)) i.factorMap_label

theorem factor_append (i : Embedding first second) :
    (i.factor.forward).comp (append first i.complement) = i :=
  ext fun name => i.factorMap_left name

/-- The factorization is unique up to a renaming of the complement. -/
theorem factor_unique (i : Embedding first second) (new : World Label)
    (ρ : Renaming (first ++ new) second) (factors : ρ.forward.comp (append first new) = i) :
    ∃ σ : Renaming new i.complement, ρ = i.factor.comp (σ.extendLeft first) := by
  have fixes : (i.factor.symm.comp ρ).forward.comp (append first new) =
      append first i.complement := by
    rw [Renaming.comp_forward, comp_assoc, factors, Renaming.symm_forward]
    exact (congrArg i.factor.backward.comp i.factor_append.symm).trans (by
      rw [← comp_assoc, i.factor.backward_forward, identity_comp])
  obtain ⟨σ, equal⟩ := Renaming.eq_extendLeft _ fixes
  refine ⟨σ, ?_⟩
  rw [← equal, ← Renaming.comp_assoc]
  apply Renaming.ext
  rw [Renaming.comp_forward, Renaming.comp_forward, Renaming.symm_forward,
    i.factor.forward_backward, identity_comp]

end Embedding

/-! ### The world category and value families -/

/-- Worlds and embeddings, with the discrete hom order. -/
@[expose] def worldCategory (Label : Type w) : OrderCategory.{w, 0} (World Label) where
  Hom := Embedding
  order := fun _ _ => CPO.discrete _
  identity := Embedding.identity
  comp := Embedding.comp
  identity_left := Embedding.identity_comp
  identity_right := Embedding.comp_identity
  comp_assoc := Embedding.comp_assoc
  comp_continuous_left := fun _ => CPO.continuous_from_discrete _ _
  comp_continuous_right := fun _ => CPO.continuous_from_discrete _ _

theorem worldCategory_hom (first second : World Label) :
    (worldCategory Label).Hom first second = Embedding first second :=
  id rfl

variable {Ω : Type u} {source : Source Ω}

/-- Value families: functors from worlds into predomains at carrier universe
`max w y`, with continuous transport along embeddings. -/
abbrev Family (source : Source Ω) (Label : Type w) :=
  OrderFunctor (worldCategory Label) (totalCategory.{u, max w y} source)

/-- Natural maps between value families, the general natural transformations. -/
abbrev Family.Hom (A B : Family.{u, w, y} source Label) := OrderFunctor.Hom A B

namespace Family

/-! ### The Kripke arrow -/

/-- The future embeddings of a world. -/
abbrev Future (world : World Label) : Type w := Σ later : World Label, Embedding world later

/-- Naturality of a family of maps at the future embeddings of `world`. It is
closed under suprema, since both sides of each equation are continuous. -/
def arrowNatural (A B : Family.{u, w, y} source Label) (world : World Label) :
    Refinement (pi (fun i : Future world => exponential (A.obj i.1) (B.obj i.1))) :=
  ⟨fun f => ∀ (i : Future world) {later : World Label} (j : Embedding i.1 later),
      Domain.Hom.comp (B.map j) (f i) =
        Domain.Hom.comp (f (⟨later, j.comp i.2⟩ : Future world)) (A.map j),
    fun _ _ natural i {later} j => Domain.Hom.ext fun point =>
      ((B.map j).property.preserves _ _).trans
        ((B.obj later).order.sup_congr _ _ (funext fun index =>
          congrArg (fun f : Domain.Hom _ _ => f point) (natural index i j)))⟩

/-- The Kripke arrow at a world. -/
def arrowAt (A B : Family.{u, w, y} source Label) (world : World Label) :
    Predomain.{u, max w y} source :=
  Refine _ (arrowNatural A B world)

/-- The Kripke arrow as a family: transport precomposes the future index. -/
def arrow (A B : Family.{u, w, y} source Label) : Family.{u, w, y} source Label where
  obj := arrowAt A B
  map k := refine (Domain.Hom.comp
      (tuple (fun i : Future _ => project (fun i : Future _ => exponential (A.obj i.1) (B.obj i.1))
        (⟨i.1, i.2.comp k⟩ : Future _))) (forget _ _))
    (fun f i {_} j => f.property ⟨i.1, i.2.comp k⟩ j)
  map_identity _ := Domain.Hom.ext fun _ => rfl
  map_comp _ _ := Domain.Hom.ext fun _ => rfl

/-- The component of a Kripke arrow at a future embedding. -/
noncomputable def arrowApply {A B : Family.{u, w, y} source Label} {world : World Label}
    (k : ((arrow A B).obj world).space.Carrier) (j : Future world) :
    Domain.Hom (A.obj j.1) (B.obj j.1) :=
  Domain.Hom.comp (project (fun i : Future world => exponential (A.obj i.1) (B.obj i.1)) j)
    (forget _ (arrowNatural A B world)) k

theorem arrowApply_map {A B : Family.{u, w, y} source Label} {world world' : World Label}
    (i : Embedding world world') (k : ((arrow A B).obj world).space.Carrier) (j : Future world') :
    arrowApply ((arrow A B).map i k) j = arrowApply k ⟨j.1, j.2.comp i⟩ :=
  id rfl

/-- Evaluation: the component at the identity embedding. -/
def arrowEvaluate (A B : Family.{u, w, y} source Label) :
    Family.Hom (pointwiseProduct (arrow A B) A) B :=
  let evaluateAt : ∀ world : World Label,
      Domain.Hom ((pointwiseProduct (arrow A B) A).obj world) (B.obj world) :=
    fun world => Domain.Hom.comp (evaluate _ _)
      (pair (Domain.Hom.comp (project (fun i : Future world => exponential (A.obj i.1) (B.obj i.1))
            (⟨world, Embedding.identity world⟩ : Future world))
          (Domain.Hom.comp (forget _ _) (first _ _))) (second _ _))
  ⟨evaluateAt, fun i => Domain.Hom.ext fun point =>
      (congrArg (fun f : Domain.Hom _ _ => f point.2)
        (point.1.property ⟨_, Embedding.identity _⟩ i)).trans
        (congrArg (fun pair => evaluateAt _ pair)
          (productMap_apply ((arrow A B).map i) (A.map i) point.1 point.2)).symm⟩

/-- Currying: at the future embedding `i`, transport the captured argument by
`C.map i` before applying `f`. -/
def arrowCurry {A B C : Family.{u, w, y} source Label}
    (f : Family.Hom (pointwiseProduct C A) B) : Family.Hom C (arrow A B) :=
  ⟨fun world => refine (tuple (fun i : Future world => curry (Domain.Hom.comp (f.component i.1)
      (pair (Domain.Hom.comp (C.map i.2) (first _ _)) (second _ _)))))
      (fun captured i {later} j => Domain.Hom.ext fun argument =>
        (congrArg (fun g : Domain.Hom _ _ => g (C.map i.2 captured, argument)) (f.natural j)).trans
          ((congrArg (fun pair => f.component later pair)
            (productMap_apply (C.map j) (A.map j) (C.map i.2 captured) argument)).trans
          (congrArg (fun x => f.component later (x, A.map j argument))
            (congrArg (fun g : Domain.Hom _ _ => g captured) (C.map_comp j i.2)).symm))),
    fun k => Domain.Hom.ext fun captured => Subtype.ext (funext fun i =>
      Domain.Hom.ext fun argument =>
        congrArg (fun x => f.component i.1 (x, argument))
          (congrArg (fun g : Domain.Hom _ _ => g captured) (C.map_comp i.2 k)))⟩

theorem arrowEvaluate_curry {A B C : Family.{u, w, y} source Label}
    (f : Family.Hom (pointwiseProduct C A) B) :
    (arrowEvaluate A B).comp (pointwiseProductMap (arrowCurry f) (OrderFunctor.Hom.identity A)) =
      f :=
  OrderFunctor.Hom.ext fun world => Domain.Hom.ext fun point =>
    (congrArg (fun pair => (arrowEvaluate A B).component world pair)
      (productMap_apply ((arrowCurry f).component world)
        ((OrderFunctor.Hom.identity A).component world) point.1 point.2)).trans
    (congrArg (fun x => f.component world (x, point.2))
      (congrArg (fun g : Domain.Hom _ _ => g point.1) (C.map_identity world)))

theorem arrowCurry_unique {A B C : Family.{u, w, y} source Label}
    (f : Family.Hom (pointwiseProduct C A) B) (g : Family.Hom C (arrow A B))
    (equal : (arrowEvaluate A B).comp
      (pointwiseProductMap g (OrderFunctor.Hom.identity A)) = f) :
    g = arrowCurry f :=
  OrderFunctor.Hom.ext fun world => Domain.Hom.ext fun captured => Subtype.ext (funext fun i =>
    Domain.Hom.ext fun argument =>
      (congrArg (fun h : Domain.Hom (C.obj world) ((arrow A B).obj i.1) =>
          arrowApply (h captured) ⟨i.1, Embedding.identity i.1⟩ argument) (g.natural i.2)).trans
        ((congrArg (fun pair => (arrowEvaluate A B).component i.1 pair)
          (productMap_apply (g.component i.1) ((OrderFunctor.Hom.identity A).component i.1)
            (C.map i.2 captured) argument)).symm.trans
        (congrArg (fun h : Family.Hom (pointwiseProduct C A) B =>
          h.component i.1 (C.map i.2 captured, argument)) equal)))

end Family

end

end Probability.QuasiBorel.Domain.Store
