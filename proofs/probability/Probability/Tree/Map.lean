module

public import Probability.Tree

set_option autoImplicit false

/-!
# Maps of a tree's fields

A family of functions on fields, one per sort and constructor, acts on trees
node by node and keeps the shape. `mapFields` is that action. It preserves
identities and composition, so an inverse pair of field families gives an
inverse pair of tree maps. It moves each observation's field and keeps its
path, sort and constructor (`moveObservation`).

`traverseOption` is the partial version: it succeeds exactly when every field's
function does, with the tree of their results, which is the lift of the
functions' graphs.
-/

namespace Probability

public section

universe s c v w x

/-- A family over positions with an optional value at each, read as an
optional family: present exactly when every position is. -/
@[expose] def Fin.optionPi : {count : Nat} → {Value : _root_.Fin count → Type w} →
    ((index : _root_.Fin count) → Option (Value index)) → Option ((index : _root_.Fin count) → Value index)
  | 0, _, _ => some fun index => index.elim0
  | _ + 1, _, values =>
      match values 0, Fin.optionPi fun index => values index.succ with
      | some head, some tail => some (Fin.cons head tail)
      | _, _ => none

theorem Fin.optionPi_some : {count : Nat} → {Value : _root_.Fin count → Type w} →
    (values : (index : _root_.Fin count) → Value index) →
      Fin.optionPi (fun index => some (values index)) = some values
  | 0, _, _ => congrArg some (funext fun index => index.elim0)
  | _ + 1, _, values => by
      simp only [Fin.optionPi, Fin.optionPi_some fun index => values index.succ]
      exact congrArg some (funext fun index => by cases index using _root_.Fin.cases <;> rfl)

/-- An optional family is present exactly when every position is, and then it
reads the positions' values. -/
theorem Fin.optionPi_eq_some : {count : Nat} → {Value : _root_.Fin count → Type w} →
    (values : (index : _root_.Fin count) → Option (Value index)) →
    (result : (index : _root_.Fin count) → Value index) →
      Fin.optionPi values = some result ↔ ∀ index, values index = some (result index)
  | 0, _, _, result => ⟨fun _ index => index.elim0, fun _ =>
      congrArg some (funext fun index => index.elim0)⟩
  | _ + 1, _, values, result => by
      constructor
      · intro found index
        simp only [Fin.optionPi] at found
        split at found
        · rename_i head tail same sameTail
          cases found
          cases index using _root_.Fin.cases with
          | zero => exact same
          | succ index => exact (Fin.optionPi_eq_some _ tail).mp sameTail index
        · cases found
      · intro every
        have tail := (Fin.optionPi_eq_some (fun index => values index.succ)
          (fun index => result index.succ)).mpr fun index => every index.succ
        simp only [Fin.optionPi, every 0, tail]
        exact congrArg some (funext fun index => by cases index using _root_.Fin.cases <;> rfl)

namespace Tree

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}
  {Image : (sort : Sorts) → signature.Ctor sort → Type w}
  {Final : (sort : Sorts) → signature.Ctor sort → Type x}

/-- Apply a function to every field of a tree, keeping its shape. -/
@[expose] def mapFields (function : ∀ sort ctor, Field sort ctor → Image sort ctor) :
    {sort : Sorts} → Tree signature Field sort → Tree signature Image sort
  | _, node ctor field children => node ctor (function _ ctor field) fun index =>
      mapFields function (children index)

theorem mapFields_identity {sort : Sorts} (tree : Tree signature Field sort) :
    mapFields (fun _ _ field => field) tree = tree := by
  induction tree with
  | node ctor field children induction =>
      exact congrArg (node ctor field) (funext induction)

theorem mapFields_mapFields (first : ∀ sort ctor, Field sort ctor → Image sort ctor)
    (second : ∀ sort ctor, Image sort ctor → Final sort ctor) {sort : Sorts}
    (tree : Tree signature Field sort) :
    mapFields second (mapFields first tree) =
      mapFields (fun sort ctor field => second sort ctor (first sort ctor field)) tree := by
  induction tree with
  | node ctor field children induction =>
      exact congrArg (node ctor _) (funext induction)

/-- Field maps inverse at every position give inverse tree maps. -/
theorem mapFields_inverse {forward : ∀ sort ctor, Field sort ctor → Image sort ctor}
    {inverse : ∀ sort ctor, Image sort ctor → Field sort ctor}
    (inverted : ∀ sort ctor field, inverse sort ctor (forward sort ctor field) = field)
    {sort : Sorts} (tree : Tree signature Field sort) :
    mapFields inverse (mapFields forward tree) = tree := by
  rw [mapFields_mapFields]
  conv => rhs; rw [← mapFields_identity tree]
  exact congrArg (fun function => mapFields function tree)
    (funext fun sort => funext fun ctor => funext fun field => inverted sort ctor field)

/-- An observation with its field moved, keeping its sort and constructor. -/
@[expose] def moveObservation (function : ∀ sort ctor, Field sort ctor → Image sort ctor) :
    Observation signature Field → Observation signature Image :=
  Sum.map id fun point => ⟨point.1, point.2.1, function point.1 point.2.1 point.2.2⟩

/-- The map moves each observed field and keeps every path's node. -/
theorem observe_mapFields (function : ∀ sort ctor, Field sort ctor → Image sort ctor) :
    (path : List Nat) → {sort : Sorts} → (tree : Tree signature Field sort) →
      observe path (mapFields function tree) = moveObservation function (observe path tree)
  | [], _, node _ _ _ => rfl
  | index :: path, _, node ctor _ children => by
      simp only [mapFields, observe]
      split
      · exact observe_mapFields function path _
      · rfl

/-- Apply a partial function to every field: present exactly when every
field's image is. -/
@[expose] def traverseOption (function : ∀ sort ctor, Field sort ctor → Option (Image sort ctor)) :
    {sort : Sorts} → Tree signature Field sort → Option (Tree signature Image sort)
  | _, node ctor field children =>
      match function _ ctor field, Fin.optionPi fun index => traverseOption function (children index) with
      | some image, some images => some (node ctor image images)
      | _, _ => none

/-- A traversal of total functions is their map. -/
theorem traverseOption_some (function : ∀ sort ctor, Field sort ctor → Image sort ctor)
    {sort : Sorts} (tree : Tree signature Field sort) :
    traverseOption (fun sort ctor field => some (function sort ctor field)) tree =
      some (mapFields function tree) := by
  induction tree with
  | node ctor field children induction =>
      simp only [traverseOption, mapFields]
      rw [show (fun index => traverseOption (fun sort ctor field => some (function sort ctor field))
          (children index)) = fun index => some (mapFields function (children index)) from
        funext induction, Fin.optionPi_some]

/-- Two trees of one shape whose corresponding fields are related. -/
inductive Lift (relation : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop) :
    {sort : Sorts} → Tree signature Field sort → Tree signature Image sort → Prop where
  | node {sort : Sorts} (ctor : signature.Ctor sort) {field : Field sort ctor}
      {image : Image sort ctor}
      {children : (index : _root_.Fin (signature.arity sort ctor)) →
        Tree signature Field (signature.childSort sort ctor index)}
      {images : (index : _root_.Fin (signature.arity sort ctor)) →
        Tree signature Image (signature.childSort sort ctor index)} :
      relation sort ctor field image → (∀ index, Lift relation (children index) (images index)) →
      Lift relation (node ctor field children) (node ctor image images)

/-- Over the graph of a field map, the lift is the graph of the tree map. -/
theorem lift_iff_mapFields {relation : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}
    {function : ∀ sort ctor, Field sort ctor → Image sort ctor}
    (graph : ∀ sort ctor field image, relation sort ctor field image ↔ function sort ctor field = image)
    {sort : Sorts} (tree : Tree signature Field sort) (other : Tree signature Image sort) :
    Lift relation tree other ↔ mapFields function tree = other := by
  induction tree with
  | node ctor field children induction =>
      cases other with
      | node otherCtor image images =>
          constructor
          · intro lifted
            cases lifted with
            | node _ related liftedChildren =>
                simp only [mapFields]
                rw [(graph _ _ _ _).mp related]
                congr 1
                funext index
                exact (induction index _).mp (liftedChildren index)
          · intro equal
            simp only [mapFields] at equal
            cases equal
            exact .node ctor ((graph _ _ _ _).mpr rfl)
              fun index => (induction index _).mpr rfl

/-- A traversal succeeds with a tree exactly when every field's function
succeeds with that tree's field. -/
theorem traverseOption_eq_some (function : ∀ sort ctor, Field sort ctor → Option (Image sort ctor))
    {sort : Sorts} (tree : Tree signature Field sort) (image : Tree signature Image sort) :
    traverseOption function tree = some image ↔
      Lift (fun sort ctor field result => function sort ctor field = some result) tree image := by
  induction tree with
  | node ctor field children induction =>
      cases image with
      | node otherCtor result images =>
          simp only [traverseOption]
          constructor
          · intro found
            split at found
            · rename_i head tail same sameTail
              cases found
              exact .node ctor same fun index =>
                (induction index _).mp ((Fin.optionPi_eq_some _ _).mp sameTail index)
            · cases found
          · intro lifted
            cases lifted with
            | node _ related liftedChildren =>
                have tail := (Fin.optionPi_eq_some
                  (fun index => traverseOption function (children index)) _).mpr
                  fun index => (induction index _).mpr (liftedChildren index)
                simp only [related, tail]

end Tree

end

end Probability
