module

public import Probability.Tree.Map

set_option autoImplicit false

namespace Probability

public section

universe s c v w x y z

namespace Tree

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}
  {Image : (sort : Sorts) → signature.Ctor sort → Type w}
  {Final : (sort : Sorts) → signature.Ctor sort → Type x}

section Layer

variable {Child : Sorts → Type x} {Other : Sorts → Type y} {Third : Sorts → Type z}

theorem Layer.map_identity {sort : Sorts} (layer : Layer signature Field Child sort) :
    layer.map (fun _ child => child) = layer :=
  rfl

theorem Layer.map_map (first : ∀ sort, Child sort → Other sort) (second : ∀ sort, Other sort → Third sort)
    {sort : Sorts} (layer : Layer signature Field Child sort) :
    (layer.map first).map second = layer.map fun sort child => second sort (first sort child) :=
  rfl

@[expose] def Layer.mapField (function : ∀ sort ctor, Field sort ctor → Image sort ctor) {sort : Sorts}
    (layer : Layer signature Field Child sort) : Layer signature Image Child sort :=
  ⟨layer.1, function sort layer.1 layer.2.1, layer.2.2⟩

inductive Layer.Lift (relation : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop)
    (related : ∀ sort, Child sort → Other sort → Prop) {sort : Sorts} :
    Layer signature Field Child sort → Layer signature Image Other sort → Prop where
  | mk (ctor : signature.Ctor sort) {field : Field sort ctor} {image : Image sort ctor}
      {children : (index : _root_.Fin (signature.arity sort ctor)) → Child (signature.childSort sort ctor index)}
      {images : (index : _root_.Fin (signature.arity sort ctor)) → Other (signature.childSort sort ctor index)} :
      relation sort ctor field image → (∀ index, related _ (children index) (images index)) →
      Layer.Lift relation related ⟨ctor, field, children⟩ ⟨ctor, image, images⟩

end Layer

section Fold

variable {Result : Sorts → Type x} {Target : Sorts → Type y}

theorem fold_identity {sort : Sorts} (tree : Tree signature Field sort) :
    fold (fun _ layer => roll layer) tree = tree :=
  (fold_unique (fun _ layer => roll layer) (fun _ tree => tree) (fun _ _ => rfl) tree).symm

theorem fold_fusion (algebra : ∀ sort, Layer signature Field Result sort → Result sort)
    (other : ∀ sort, Layer signature Field Target sort → Target sort)
    (morphism : ∀ sort, Result sort → Target sort)
    (square : ∀ sort layer, morphism sort (algebra sort layer) = other sort (layer.map morphism))
    {sort : Sorts} (tree : Tree signature Field sort) :
    morphism sort (fold algebra tree) = fold other tree :=
  fold_unique other (fun sort tree => morphism sort (fold algebra tree))
    (fun sort layer => square sort (layer.map fun _ => fold algebra)) tree

theorem fold_invariant (algebra : ∀ sort, Layer signature Field Result sort → Result sort)
    (valid : ∀ sort, Result sort → Prop)
    (closed : ∀ sort (layer : Layer signature Field Result sort),
      (∀ index, valid _ (layer.2.2 index)) → valid sort (algebra sort layer))
    {sort : Sorts} (tree : Tree signature Field sort) : valid sort (fold algebra tree) := by
  induction tree with
  | node ctor field children induction => exact closed _ _ induction

theorem fold_mapFields (function : ∀ sort ctor, Field sort ctor → Image sort ctor)
    (algebra : ∀ sort, Layer signature Image Result sort → Result sort)
    {sort : Sorts} (tree : Tree signature Field sort) :
    fold algebra (mapFields function tree) = fold (fun sort layer => algebra sort (layer.mapField function)) tree := by
  induction tree with
  | node ctor field children induction =>
      exact congrArg (fun images => algebra _ ⟨ctor, function _ ctor field, images⟩) (funext induction)

theorem traverseOption_eq_fold (function : ∀ sort ctor, Field sort ctor → Option (Image sort ctor))
    {sort : Sorts} (tree : Tree signature Field sort) :
    traverseOption function tree =
      fold (Result := fun sort => Option (Tree signature Image sort)) (fun _ layer =>
        match function _ layer.1 layer.2.1, Fin.optionPi layer.2.2 with
        | some image, some images => some (node layer.1 image images)
        | _, _ => none) tree := by
  induction tree with
  | node ctor field children induction =>
      simp only [traverseOption, fold, ← funext induction]
      cases function _ ctor field <;>
        cases Fin.optionPi (fun index => traverseOption function (children index)) <;> rfl

theorem shape_mapFields (function : ∀ sort ctor, Field sort ctor → Image sort ctor)
    {sort : Sorts} (tree : Tree signature Field sort) : shape (mapFields function tree) = shape tree :=
  fold_mapFields function _ tree

end Fold

namespace Lift

variable {relation : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}

theorem node_iff {sort : Sorts} {ctor : signature.Ctor sort} {field : Field sort ctor} {image : Image sort ctor}
    {children : (index : _root_.Fin (signature.arity sort ctor)) →
      Tree signature Field (signature.childSort sort ctor index)}
    {images : (index : _root_.Fin (signature.arity sort ctor)) →
      Tree signature Image (signature.childSort sort ctor index)} :
    Lift relation (Tree.node ctor field children) (Tree.node ctor image images) ↔
      relation sort ctor field image ∧ ∀ index, Lift relation (children index) (images index) := by
  constructor
  · intro lifted
    cases lifted with
    | node _ related below => exact ⟨related, below⟩
  · exact fun facts => .node ctor facts.1 facts.2

theorem mono {weaker : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}
    (implies : ∀ sort ctor field image, relation sort ctor field image → weaker sort ctor field image)
    {sort : Sorts} {tree : Tree signature Field sort} {other : Tree signature Image sort}
    (lifted : Lift relation tree other) : Lift weaker tree other := by
  induction lifted with
  | node ctor related _ induction => exact .node ctor (implies _ _ _ _ related) induction

theorem refl {relation : ∀ sort ctor, Field sort ctor → Field sort ctor → Prop}
    (reflexive : ∀ sort ctor field, relation sort ctor field field)
    {sort : Sorts} (tree : Tree signature Field sort) : Lift relation tree tree := by
  induction tree with
  | node ctor field children induction => exact .node ctor (reflexive _ _ _) induction

theorem converse {sort : Sorts} {tree : Tree signature Field sort} {other : Tree signature Image sort}
    (lifted : Lift relation tree other) :
    Lift (fun sort ctor image field => relation sort ctor field image) other tree := by
  induction lifted with
  | node ctor related _ induction => exact .node ctor related induction

theorem comp {next : ∀ sort ctor, Image sort ctor → Final sort ctor → Prop}
    {sort : Sorts} {tree : Tree signature Field sort} {middle : Tree signature Image sort}
    {other : Tree signature Final sort} (first : Lift relation tree middle) (second : Lift next middle other) :
    Lift (fun sort ctor field final => ∃ image, relation sort ctor field image ∧ next sort ctor image final)
      tree other := by
  induction first with
  | node ctor related _ induction =>
      cases second with
      | node _ nextRelated below =>
          exact .node ctor ⟨_, related, nextRelated⟩ fun index => induction index (below index)

theorem eq_iff {sort : Sorts} (tree other : Tree signature Field sort) :
    Lift (fun _ _ field image => field = image) tree other ↔ tree = other := by
  rw [lift_iff_mapFields (function := fun _ _ field => field) (fun _ _ _ _ => Iff.rfl), mapFields_identity]

theorem shape_eq {sort : Sorts} {tree : Tree signature Field sort} {other : Tree signature Image sort}
    (lifted : Lift relation tree other) : shape tree = shape other := by
  induction lifted with
  | node ctor _ _ induction => exact congrArg (Tree.node ctor ()) (funext induction)

theorem mapFields {after : ∀ sort ctor, Final sort ctor → Final sort ctor → Prop}
    {left : ∀ sort ctor, Field sort ctor → Final sort ctor} {right : ∀ sort ctor, Image sort ctor → Final sort ctor}
    (preserved : ∀ sort ctor field image, relation sort ctor field image →
      after sort ctor (left sort ctor field) (right sort ctor image))
    {sort : Sorts} {tree : Tree signature Field sort} {other : Tree signature Image sort}
    (lifted : Lift relation tree other) : Lift after (Tree.mapFields left tree) (Tree.mapFields right other) := by
  induction lifted with
  | node ctor related _ induction => exact .node ctor (preserved _ _ _ _ related) induction

theorem fold_related {Result : Sorts → Type x} {Target : Sorts → Type y}
    {related : ∀ sort, Result sort → Target sort → Prop}
    {left : ∀ sort, Layer signature Field Result sort → Result sort}
    {right : ∀ sort, Layer signature Image Target sort → Target sort}
    (square : ∀ sort layer other, Layer.Lift relation related layer other →
      related sort (left sort layer) (right sort other))
    {sort : Sorts} {tree : Tree signature Field sort} {other : Tree signature Image sort}
    (lifted : Lift relation tree other) : related sort (fold left tree) (fold right other) := by
  induction lifted with
  | node ctor fieldRelated _ induction => exact square _ _ _ (.mk ctor fieldRelated induction)

end Lift

end Tree

end

end Probability
