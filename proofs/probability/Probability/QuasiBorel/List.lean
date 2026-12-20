module

public import Probability.QuasiBorel.Sum
public import Probability.QuasiBorel.CartesianClosed
public import Probability.QuasiBorel.Tree
public import Probability.Tree.List

set_option autoImplicit false

namespace Probability.QuasiBorel
public section
universe u v w
variable {Ω : Type u} {source : Source Ω}

/-- Finite list random elements, closed under reparameterization and countable
measurable gluing. Cons combines correlated head and tail random elements. -/
inductive ListRandom (element : Space.{u, v} source) :
    (Ω → List element.Carrier) → Prop where
  | nil : ListRandom element (fun _ => [])
  | cons {head tail} : element.Random head → ListRandom element tail →
      ListRandom element (fun seed => head seed :: tail seed)
  | reparam {parameter random} : source.Measurable parameter →
      ListRandom element random → ListRandom element (fun seed => random (parameter seed))
  | piecewise {partition : Ω → Nat} {branches : Nat → Ω → List element.Carrier} :
      source.Partition partition → (∀ index, ListRandom element (branches index)) →
      ListRandom element (fun seed => branches (partition seed) seed)

namespace Space

@[expose] def list (element : Space.{u, v} source) : Space source where
  Carrier := List element.Carrier
  Random := ListRandom element
  constant := by
    intro values
    induction values with
    | nil => exact .nil
    | cons head tail induction => exact .cons (element.constant head) induction
  reparam := ListRandom.reparam
  piecewise := ListRandom.piecewise

@[expose] def listCons (element : Space.{u, v} source) :
    Hom (product element (list element)) (list element) where
  toFun := fun input => input.1 :: input.2
  map_random := fun accepted => .cons accepted.1 accepted.2

@[expose] def listView (element : Space.{u, v} source) :
    Hom (list element) (sum (terminal source) (product element (list element))) where
  toFun := fun values => match values with
    | [] => .inl ()
    | head :: tail => .inr (head, tail)
  map_random := by
    intro random accepted
    induction accepted with
    | nil => exact SumRandom.inl trivial
    | cons head tail _ => exact SumRandom.inr ⟨head, tail⟩
    | reparam measurable _ induction => exact SumRandom.reparam measurable induction
    | piecewise measurable _ induction => exact SumRandom.piecewise measurable induction

/-- Apply a morphism to every entry of a list. -/
@[expose] def listMap {element : Space.{u, v} source} {target : Space.{u, w} source}
    (function : Hom element target) :
    Hom (list element) (list target) where
  toFun := List.map function
  map_random := by
    intro random accepted
    induction accepted with
    | nil => exact .nil
    | cons head _ induction => exact .cons (function.map_random head) induction
    | reparam measurable _ induction => exact .reparam measurable induction
    | piecewise measurable _ induction => exact .piecewise measurable induction

@[simp] theorem listMap_apply {element : Space.{u, v} source} {target : Space.{u, w} source}
    (function : Hom element target) (values : List element.Carrier) : listMap function values = values.map function := rfl

/-- Fold one finite list into a morphism that retains its captured parameter. -/
@[expose] def listFoldAt {element result parameter : Space source}
    (initial : Hom parameter result)
    (step : Hom (product element (product result parameter)) result) :
    List element.Carrier → Hom parameter result
  | [] => initial
  | head :: tail => Hom.comp step
      (pair (Hom.constant _ _ head) (pair (listFoldAt initial step tail) (Hom.identity _)))

@[simp] theorem listFoldAt_apply {element result parameter : Space source}
    (initial : Hom parameter result)
    (step : Hom (product element (product result parameter)) result)
    (values : List element.Carrier) (captured : parameter.Carrier) :
    listFoldAt initial step values captured =
      values.foldr (fun head rest => step (head, rest, captured)) (initial captured) := by
  induction values with
  | nil => rfl
  | cons head tail induction =>
      change step (head, listFoldAt initial step tail captured, captured) = _
      rw [induction]
      rfl

/-- A fold may share arbitrary parameters with its list and algebra maps. -/
@[expose] def listFold {element result parameter : Space source}
    (initial : Hom parameter result)
    (step : Hom (product element (product result parameter)) result) :
    Hom (product (list element) parameter) result :=
  uncurry {
    toFun := listFoldAt initial step
    map_random := by
      intro random accepted
      induction accepted with
      | nil => exact (exponential parameter result).constant initial
      | cons head tail induction =>
          intro randomPair valid
          exact step.map_random ⟨element.reparam valid.1 head, induction valid, valid.2⟩
      | @reparam mapping random measurable _ induction =>
          exact (exponential parameter result).reparam
            (random := fun seed => listFoldAt initial step (random seed)) measurable induction
      | piecewise measurable _ induction =>
          exact (exponential parameter result).piecewise measurable induction
  }

@[simp] theorem listFold_apply {element result parameter : Space source}
    (initial : Hom parameter result)
    (step : Hom (product element (product result parameter)) result)
    (values : List element.Carrier) (captured : parameter.Carrier) :
    listFold initial step (values, captured) =
      values.foldr (fun head rest => step (head, rest, captured)) (initial captured) :=
  listFoldAt_apply initial step values captured

end Space

/-- Native list random elements are the list-tree random elements, read through
the encoding. The certificate holds over any source and any list field family. -/
theorem listRandom_iff {fields : ∀ sort, Signature.list.Ctor sort → Space.{u, v} source}
    (empty : (fields () .nil).Carrier) (random : Ω → List (fields () .cons).Carrier) :
    ListRandom (fields () .cons) random ↔
      TreeRandom fields () (fun seed => Signature.listEncode empty (random seed)) := by
  constructor
  · intro accepted
    induction accepted with
    | nil =>
      exact TreeRandom.node (signature := Signature.list) (sort := ()) Signature.List.Ctor.nil
        (field := fun _ => empty)
        (children := fun index _ => index.elim0) ((fields () .nil).constant empty)
        (fun index => index.elim0)
    | cons head _ induction =>
      exact TreeRandom.node (signature := Signature.list) (sort := ()) Signature.List.Ctor.cons head
        (fun _ => induction)
    | reparam measurable _ induction => exact TreeRandom.reparam measurable induction
    | piecewise partition _ induction => exact TreeRandom.piecewise partition induction
  · intro accepted
    have decoded : ∀ {sort : Unit}
        {tree : Ω → Tree Signature.list (fun sort ctor => (fields sort ctor).Carrier) sort},
        TreeRandom fields sort tree →
          ListRandom (fields () .cons) (fun seed => Signature.listDecode (tree seed)) := by
      intro sort tree random
      induction random with
      | node ctor field _ induction =>
        cases ctor with
        | nil => exact ListRandom.nil
        | cons => exact ListRandom.cons field (induction ⟨0, Nat.one_pos⟩)
      | reparam measurable _ induction => exact ListRandom.reparam measurable induction
      | piecewise partition _ induction => exact ListRandom.piecewise partition induction
    have same : (fun seed => Signature.listDecode
        (Signature.listEncode (Field := fun sort ctor => (fields sort ctor).Carrier) empty (random seed))) =
        random :=
      funext fun seed =>
        Signature.listDecode_listEncode (Field := fun sort ctor => (fields sort ctor).Carrier) empty (random seed)
    exact same ▸ decoded accepted

end
end Probability.QuasiBorel
