module

public import Probability.QuasiBorel.Domain.Family
public import Probability.QuasiBorel.Domain.Tree.Layer
public import Probability.QuasiBorel.Measurable.Tags
public import Probability.Tree.Vector
public import Probability.Tree.Term

/-!
# Tree families over countable sort indices

The trees of each sort form a predomain family over the QBS-discrete sort index
(`trees`). Vectors over a predomain are its instance at the vector signature,
indexed by length: the empty vector and cons are continuous maps, every vector
of length zero is empty, and cons is inverse to uncons. Typed terms are its
instance at the term signature, indexed by context and type, with the
constructors of `Probability.Tree.Term` as `treeNode` instances. Over a measurable
source, the random shapes and the random term sorts are the measurable maps
into the discrete measurable space, through injective natural codes.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

universe u v s c b

open Probability.Domain

variable {Ω : Type u} {source : Source Ω}

namespace PredomainFamily

/-- The trees of each sort, as a family over the QBS-discrete sort index. -/
@[expose] noncomputable def trees {Sorts : Type s} {signature : Signature.{s, c} Sorts}
    (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source) :
    PredomainFamily (Space.tags source Sorts) :=
  ofExternal (Predomain.treePredomain Field)

/-- The total predomain of the tree family is the same-tag coproduct of the
tree predomains. -/
theorem total_trees {Sorts : Type s} {signature : Signature.{s, c} Sorts}
    (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source) :
    (trees Field).total = Predomain.sigma (Predomain.treePredomain Field) :=
  total_ofExternal _

/-- The fields of vectors over `A`: a cons holds an `A`, and the empty vector
holds the empty tuple, the nullary product in `A`'s universe. -/
@[expose] def vectorField (A : Predomain.{u, v} source) :
    ∀ length, Signature.vector.Ctor length → Predomain.{u, v} source
  | _, .nil => Predomain.pi (fun _ : PEmpty.{v + 1} => A)
  | _, .cons _ => A

/-- Vectors over `A`, as a family over the natural lengths. -/
@[expose] noncomputable def vectors (A : Predomain.{u, v} source) :
    PredomainFamily (Space.tags source Nat) :=
  trees (signature := Signature.vector) (vectorField A)

/-- The empty vector. -/
@[expose] noncomputable def vectorNil (A : Predomain.{u, v} source) :
    Hom (Predomain.terminal source)
      (Predomain.treePredomain (signature := Signature.vector) (vectorField A) 0) :=
  Hom.comp (Predomain.treeNode (signature := Signature.vector) (vectorField A)
      Signature.Vector.Ctor.nil)
    (Predomain.pair (Predomain.tuple fun index => index.elim)
      (Predomain.tuple fun index => index.elim0))

/-- Cons, from a head and a tail. -/
@[expose] noncomputable def vectorCons (A : Predomain.{u, v} source) (length : Nat) :
    Hom (Predomain.product A
        (Predomain.treePredomain (signature := Signature.vector) (vectorField A) length))
      (Predomain.treePredomain (signature := Signature.vector) (vectorField A) (length + 1)) :=
  Hom.comp (Predomain.treeNode (signature := Signature.vector) (vectorField A)
      (Signature.Vector.Ctor.cons length))
    (Predomain.pair (Predomain.first _ _) (Predomain.tuple fun _ => Predomain.second _ _))

/-- Every vector of length zero is the empty vector: its constructor is `nil`,
and its field and children are empty functions. -/
theorem vector_zero (A : Predomain.{u, v} source)
    (vector : (Predomain.treePredomain (signature := Signature.vector) (vectorField A) 0).space.Carrier) :
    vector = vectorNil A () := by
  have unique : ∀ left right :
      (Predomain.treePredomain (signature := Signature.vector) (vectorField A) 0).space.Carrier,
      left = right := by
    intro left right
    cases left with
    | node ctor field children =>
        cases right with
        | node ctor' field' children' =>
            cases ctor
            cases ctor'
            have sameField : field = field' := funext fun index => index.elim
            have sameChildren : children = children' := funext fun index => index.elim0
            subst sameField sameChildren
            rfl
  exact unique _ _

/-- Uncons, the inverse of cons: `treeUnroll` at the one constructor of a
successor length. -/
@[expose] noncomputable def vectorUncons (A : Predomain.{u, v} source) (length : Nat) :
    Hom (Predomain.treePredomain (signature := Signature.vector) (vectorField A) (length + 1))
      (Predomain.product A
        (Predomain.treePredomain (signature := Signature.vector) (vectorField A) length)) :=
  Hom.comp
    (Predomain.sigmaCopair fun ctor =>
      match ctor with
      | .cons _ => Predomain.pair (Predomain.first _ _)
          (Hom.comp (Predomain.project _ ⟨0, Nat.zero_lt_one⟩) (Predomain.second _ _)))
    (Predomain.treeUnroll (signature := Signature.vector) (vectorField A) (length + 1))

theorem vectorUncons_vectorCons (A : Predomain.{u, v} source) (length : Nat) :
    Hom.comp (vectorUncons A length) (vectorCons A length) = Hom.identity _ :=
  Hom.ext fun _ => rfl

theorem vectorCons_vectorUncons (A : Predomain.{u, v} source) (length : Nat) :
    Hom.comp (vectorCons A length) (vectorUncons A length) = Hom.identity _ := by
  apply Hom.ext
  intro vector
  cases vector with
  | node ctor field children =>
      cases ctor
      have same : children = fun _ => children ⟨0, Nat.zero_lt_one⟩ :=
        funext fun index => by
          obtain ⟨value, bound⟩ := index
          obtain rfl : value = 0 := Nat.lt_one_iff.mp bound
          rfl
      conv => rhs; rw [same]
      rfl

/-- Typed terms over base types with constructor fields `Field`, as a family
over contexts and types. -/
@[expose] noncomputable def terms {Base : Type b}
    (Field : ∀ sort, (Signature.term Base).Ctor sort → Predomain.{u, v} source) :
    PredomainFamily
      (Space.tags source (List (Signature.Term.Ty Base) × Signature.Term.Ty Base)) :=
  trees Field

/-- Over a measurable source, the random shapes of one sort are the measurable
maps into the discrete measurable space, through `Tree.code` with unit field
codes. -/
theorem shapes_index_random_iff (space : Probability.Measure.Space Ω) {Sorts : Type s}
    (signature : Signature.{s, c} Sorts) (sort : Sorts) (coded : Nonempty signature.FibreCode)
    (inhabited : Nonempty (Probability.Tree.Shape signature sort))
    (index : Ω → Probability.Tree.Shape signature sort) :
    (QuasiBorel.Space.tags (Source.ofMeasurable space) (Probability.Tree.Shape signature sort)).Random
        index ↔
      Probability.Measure.MeasurableMap space (Probability.Measure.Space.discrete _) index :=
  coded.elim fun coding =>
    QuasiBorel.Space.tags_random_iff space (Probability.Tree.code coding fun _ _ _ => 0)
      (Probability.Tree.code_injective coding fun _ _ _ _ _ => rfl) inhabited index

/-- Over a measurable source, the random term sorts are the measurable maps into
the discrete measurable space, through `Signature.Term.sortCode`. A base type
gives the sort of that type in the empty context. -/
theorem terms_index_random_iff (space : Probability.Measure.Space Ω) {Base : Type b}
    (baseCode : Base → Nat) (injective : Function.Injective baseCode) (inhabited : Nonempty Base)
    (index : Ω → List (Signature.Term.Ty Base) × Signature.Term.Ty Base) :
    (QuasiBorel.Space.tags (Source.ofMeasurable space)
        (List (Signature.Term.Ty Base) × Signature.Term.Ty Base)).Random index ↔
      Probability.Measure.MeasurableMap space (Probability.Measure.Space.discrete _) index :=
  QuasiBorel.Space.tags_random_iff space (Signature.Term.sortCode baseCode)
    (Signature.Term.sortCode_injective injective)
    (inhabited.elim fun base => ⟨([], .base base)⟩) index

end PredomainFamily

end

end Probability.QuasiBorel.Domain
