module

public import Probability.QuasiBorel.Domain.Relation.Admissible
public import Probability.QuasiBorel.Domain.Sum

/-!
# The coproduct-over-codes relation and its admissible closure

An existential package `∃ α. F α` over a universe of codes denotes the
same-tag coproduct `∐_i F(A_i)`. Two packages should be related when some
relation between their hidden representations relates their contents: the
naive clause `(i, a) ~ (j, b)` iff some witness `w` has `body i j w a b`.

The naive clause need not be admissible. Along a chain the tags stay fixed,
but the witness that relates stage `n` may change with `n`, and no single
witness need relate the suprema. `naive_not_admissible` exhibits this with
witnesses `Nat` and the relations "both sides lie in `[0, n)`"; the chain of
initial segments is related at every stage and its supremum `Nat` at none.
`union_not_admissible` is the same fact for a union of admissible relations.

`sigma` is the least admissible relation containing the naive clause. It
supports packing (`sigma_intro`) and unpacking into any admissible relation
between continuous images (`sigma_elim`). When every witness type is a
subsingleton the witness cannot change along a chain, and the naive clause is
already closed (`sigma_holds_of_subsingleton`). The same-tag coproduct clause
`coproduct` is the instance with `witness := Eq`.

The closure is the least admissible one, not the biorthogonal closure of
`Relation/Powerdomain.lean`. The latter can be strictly larger, and
with it `sigma_elim` and `sigma_holds_of_subsingleton` would fail.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Relation

public section

open Probability.Domain

universe u v w x y z t s

variable {Ω : Type u} {source : Source Ω}

section Codes

variable {ι : Type z} {κ : Type t}
  {A : ι → Predomain.{u, v} source} {B : κ → Predomain.{u, w} source}

/-- The naive existential clause: some witness relates the two components. -/
@[expose] def naive (witness : ι → κ → Sort x) (body : ∀ i j, witness i j → Relation (A i) (B j))
    (pair : (Predomain.product (Predomain.sigma A) (Predomain.sigma B)).space.Carrier) : Prop :=
  ∃ w : witness pair.1.1 pair.2.1, (body pair.1.1 pair.2.1 w).holds (pair.1.2, pair.2.2)

/-- The coproduct-over-codes clause (∃): the admissible closure of `naive`. -/
@[expose] def sigma (witness : ι → κ → Sort x) (body : ∀ i j, witness i j → Relation (A i) (B j)) :
    Relation (Predomain.sigma A) (Predomain.sigma B) :=
  Refinement.closure (naive witness body)

/-- Packing: related contents give related packages. -/
theorem sigma_intro (witness : ι → κ → Sort x) (body : ∀ i j, witness i j → Relation (A i) (B j))
    (i : ι) (j : κ) (w : witness i j) (a : (A i).space.Carrier) (b : (B j).space.Carrier)
    (related : (body i j w).holds (a, b)) : (sigma witness body).holds (⟨i, a⟩, ⟨j, b⟩) :=
  Refinement.closure_holds (naive witness body) (⟨i, a⟩, ⟨j, b⟩) ⟨w, related⟩

/-- Unpacking: an admissible relation between continuous images that holds on
every naively related pair holds on the clause. -/
theorem sigma_elim (witness : ι → κ → Sort x) (body : ∀ i j, witness i j → Relation (A i) (B j))
    {C : Predomain.{u, y} source} {D : Predomain.{u, s} source}
    (left : Hom (Predomain.sigma A) C) (right : Hom (Predomain.sigma B) D) (S : Relation C D)
    (respects : ∀ i j (w : witness i j) a b, (body i j w).holds (a, b) →
      S.holds (left ⟨i, a⟩, right ⟨j, b⟩))
    (p : (Predomain.sigma A).space.Carrier) (q : (Predomain.sigma B).space.Carrier)
    (related : (sigma witness body).holds (p, q)) : S.holds (left p, right q) :=
  (Refinement.closure_least (naive witness body) (comap left right S)
    (fun ⟨⟨i, a⟩, ⟨j, b⟩⟩ ⟨w, inside⟩ => respects i j w a b inside) :
      ∀ pair, (sigma witness body).holds pair → (comap left right S).holds pair) (p, q) related

/-- A chain of pairs of packages keeps one tag on each side. -/
theorem pair_chain_eq
    (chain : Nat → (Predomain.product (Predomain.sigma A) (Predomain.sigma B)).space.Carrier)
    (increasing : (Predomain.product (Predomain.sigma A) (Predomain.sigma B)).order.Chain chain) :
    ∃ (i : ι) (j : κ) (f : Nat → (A i).space.Carrier) (g : Nat → (B j).space.Carrier),
      (A i).order.Chain f ∧ (B j).order.Chain g ∧ chain = fun n => (⟨i, f n⟩, ⟨j, g n⟩) := by
  obtain ⟨i, f, fChain, fEqual⟩ := CPO.sigma_chain_eq (fun index => (A index).order)
    (fun n => (chain n).1) (fun low high order => (increasing low high order).1)
  obtain ⟨j, g, gChain, gEqual⟩ := CPO.sigma_chain_eq (fun index => (B index).order)
    (fun n => (chain n).2) (fun low high order => (increasing low high order).2)
  exact ⟨i, j, f, g, fChain, gChain,
    funext fun n => Prod.ext (congrFun fEqual n) (congrFun gEqual n)⟩

/-- With subsingleton witnesses the naive clause is admissible. -/
theorem naive_admissible (witness : ι → κ → Sort x)
    (body : ∀ i j, witness i j → Relation (A i) (B j)) (single : ∀ i j, Subsingleton (witness i j)) :
    (Predomain.product (Predomain.sigma A) (Predomain.sigma B)).order.Admissible
      (naive witness body) := by
  intro chain increasing inside
  obtain ⟨i, j, f, g, fChain, gChain, rfl⟩ := pair_chain_eq chain increasing
  obtain ⟨w, _⟩ := inside 0
  refine ⟨w, (body i j w).closed (fun n => (f n, g n))
    (fun low high order => ⟨fChain low high order, gChain low high order⟩) (fun n => ?_)⟩
  obtain ⟨stage, related⟩ := inside n
  rwa [Subsingleton.elim stage w] at related

/-- With subsingleton witnesses the clause is the naive clause. -/
theorem sigma_holds_of_subsingleton (witness : ι → κ → Sort x)
    (body : ∀ i j, witness i j → Relation (A i) (B j)) (single : ∀ i j, Subsingleton (witness i j))
    (pair : (Predomain.product (Predomain.sigma A) (Predomain.sigma B)).space.Carrier) :
    (sigma witness body).holds pair ↔ naive witness body pair :=
  ⟨fun related => (Refinement.closure_least (naive witness body)
      ⟨naive witness body, naive_admissible witness body single⟩ (fun _ inside => inside) :
        ∀ pair, (sigma witness body).holds pair → naive witness body pair) pair related,
   Refinement.closure_holds (naive witness body) pair⟩

end Codes

section SameTag

variable {ι : Type z} {A : ι → Predomain.{u, v} source} {B : ι → Predomain.{u, w} source}

/-- The same-tag coproduct clause, the `witness := Eq` instance of `sigma`. -/
@[expose] def coproduct (R : ∀ i, Relation (A i) (B i)) :
    Relation (Predomain.sigma A) (Predomain.sigma B) :=
  sigma (fun i j => i = j) (fun i _ e => e ▸ R i)

theorem coproduct_holds (R : ∀ i, Relation (A i) (B i)) (i j : ι)
    (a : (A i).space.Carrier) (b : (B j).space.Carrier) :
    (coproduct R).holds (⟨i, a⟩, ⟨j, b⟩) ↔ ∃ e : i = j, (R j).holds (e ▸ a, b) := by
  refine (sigma_holds_of_subsingleton (fun i j => i = j) (fun i _ e => e ▸ R i)
    (fun _ _ => inferInstance) (⟨i, a⟩, ⟨j, b⟩)).trans ?_
  constructor
  · rintro ⟨e, related⟩
    change i = j at e
    subst e
    exact ⟨rfl, related⟩
  · rintro ⟨e, related⟩
    subst e
    exact ⟨rfl, related⟩

end SameTag

section Witness

/-- Subsets of `Nat` bounded by `bound`, on both sides. -/
@[expose] def bounded (bound : Nat) :
    Relation (Predomain.powerset source Nat) (Predomain.powerset source Nat) where
  holds := fun pair => ∀ k, (pair.1 k ∨ pair.2 k) → k < bound
  closed := fun _ _ inside k member => by
    rcases member with ⟨n, inside'⟩ | ⟨n, inside'⟩
    · exact inside n k (Or.inl inside')
    · exact inside n k (Or.inr inside')

theorem bounded_holds (bound : Nat) (left right : Nat → Prop) :
    (bounded (source := source) bound).holds (left, right) ↔ ∀ k, (left k ∨ right k) → k < bound :=
  Iff.rfl

/-- A union of admissible relations need not be admissible. -/
theorem union_not_admissible :
    ¬ (Predomain.product (Predomain.powerset source Nat)
        (Predomain.powerset source Nat)).order.Admissible
      (fun pair => ∃ bound, (bounded (source := source) bound).holds pair) := by
  intro admissible
  obtain ⟨bound, below⟩ := admissible (fun n => (fun k => k < n, fun k => k < n))
    (fun _ _ order => ⟨fun _ less => Nat.lt_of_lt_of_le less order,
      fun _ less => Nat.lt_of_lt_of_le less order⟩)
    (fun n => ⟨n, fun _ member => member.elim id id⟩)
  exact Nat.lt_irrefl bound (below bound (Or.inl ⟨bound + 1, Nat.lt_succ_self bound⟩))

/-- The naive ∃ clause is not admissible when its witness changes along a
chain: one code on each side, witnesses `Nat`, and `bounded` as the body. -/
theorem naive_not_admissible :
    ¬ (Predomain.product
        (Predomain.sigma (fun _ : PUnit.{z + 1} => Predomain.powerset source Nat))
        (Predomain.sigma (fun _ : PUnit.{t + 1} => Predomain.powerset source Nat))).order.Admissible
      (naive (A := fun _ : PUnit.{z + 1} => Predomain.powerset source Nat)
        (B := fun _ : PUnit.{t + 1} => Predomain.powerset source Nat)
        (fun _ _ => Nat) (fun _ _ bound => bounded bound)) := by
  intro admissible
  obtain ⟨bound, below⟩ := admissible
    (fun n => (⟨PUnit.unit, fun k => k < n⟩, ⟨PUnit.unit, fun k => k < n⟩))
    (fun _ _ order =>
      ⟨(CPO.sigma_mk_le_mk _ _ _ _).mpr (fun _ less => Nat.lt_of_lt_of_le less order),
       (CPO.sigma_mk_le_mk _ _ _ _).mpr (fun _ less => Nat.lt_of_lt_of_le less order)⟩)
    (fun n => ⟨n, fun _ member => member.elim id id⟩)
  exact Nat.lt_irrefl bound (below bound (Or.inl ⟨bound + 1, Nat.lt_succ_self bound⟩))

end Witness

end

end Probability.QuasiBorel.Domain.Relation
