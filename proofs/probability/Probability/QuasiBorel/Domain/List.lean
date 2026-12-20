module

public import Probability.QuasiBorel.List
public import Probability.QuasiBorel.Domain.Tree.Layer
public import Probability.QuasiBorel.Domain.Lifting

/-!
# Lists of a predomain

`list D` is the native list space `Space.list D.space`, ordered at equal length
entrywise. Its order, suprema and closure of random elements under suprema are
those of the list-signature tree predomain, read through the certified encoding
of native lists as list trees. Its constructors and its action on maps keep the
quasi-Borel list maps.

`listFold` folds a list with an algebra that shares a parameter. Its
quasi-Borel map is `Space.listFold`, and it is continuous jointly in the list
and the parameter, by the parameterized tree fold of the list tree. `listMap`
and `listTraverse` are its instances. `listTraverse` applies a partial map to
every entry and fails if any entry fails: the fold that returns `up []` at the
empty list and pairs the head's result with the folded tail by `liftPair`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain

universe u v w x

variable {Ω : Type u}

set_option hygiene false in
set_option quotPrecheck false in
/-- The nullary product, the unit predomain at carrier universe `v`. -/
local notation "unit" =>
  Predomain.pi (fun index : PEmpty.{v + 1} => PEmpty.elim (C := Predomain.{u, v} _) index)

section Order

variable {source : Source Ω}

/-- Finite lists of `D`, over any source: the native list space, with the order
and suprema of the list-signature tree predomain whose fields are the nullary
product at the empty list and `D` at a cons. -/
@[expose] noncomputable def list (D : Predomain.{u, v} source) : Predomain.{u, v} source :=
  let fields : (sort : Unit) → Signature.list.Ctor sort → Predomain.{u, v} source :=
    fun _ ctor => Signature.List.Ctor.casesOn (motive := fun _ _ => Predomain.{u, v} source) ctor unit D
  let empty : (fields () Signature.List.Ctor.nil).space.Carrier := fun index => PEmpty.elim index
  letI : Subsingleton (fields () Signature.List.Ctor.nil).space.Carrier :=
    ⟨fun _ _ => funext fun index => PEmpty.elim index⟩
  { space := QuasiBorel.Space.list D.space
    order := CPO.ofInverse
      (Signature.listEncode (Field := fun sort ctor => (fields sort ctor).space.Carrier) empty)
      (Signature.listDecode (Field := fun sort ctor => (fields sort ctor).space.Carrier))
      (Signature.listDecode_listEncode (Field := fun sort ctor => (fields sort ctor).space.Carrier) empty)
      (Signature.listEncode_listDecode (Field := fun sort ctor => (fields sort ctor).space.Carrier) empty)
      (treeOrder fields ())
    random_sup := by
      intro chain increasing random
      refine (QuasiBorel.listRandom_iff (fields := fun sort ctor => (fields sort ctor).space) empty _).mpr ?_
      have rolled := tree_random_sup (Field := fields)
        (fun stage seed => Signature.listEncode (Field := fun sort ctor => (fields sort ctor).space.Carrier)
          empty (chain stage seed))
        increasing fun stage =>
          (QuasiBorel.listRandom_iff (fields := fun sort ctor => (fields sort ctor).space) empty (chain stage)).mp
            (random stage)
      refine (congrArg (TreeRandom (fun sort ctor => (fields sort ctor).space) ()) (funext fun seed => ?_)).mp rolled
      exact (Signature.listEncode_listDecode (Field := fun sort ctor => (fields sort ctor).space.Carrier)
        empty _).symm }

/-- The field family of `list D`. -/
private noncomputable def listFields (D : Predomain.{u, v} source) :
    (sort : Unit) → Signature.list.Ctor sort → Predomain.{u, v} source :=
  fun _ ctor => Signature.List.Ctor.casesOn (motive := fun _ _ => Predomain.{u, v} source) ctor unit D

/-- The carriers of `list D`'s fields. -/
private abbrev listCarriers (D : Predomain.{u, v} source) : (sort : Unit) → Signature.list.Ctor sort → Type v :=
  fun sort ctor => (listFields D sort ctor).space.Carrier

/-- The only field of the empty list. -/
private def listEmpty (D : Predomain.{u, v} source) : (listFields D () Signature.List.Ctor.nil).space.Carrier :=
  fun index => PEmpty.elim index

private instance listEmpty_subsingleton (D : Predomain.{u, v} source) :
    Subsingleton (listFields D () Signature.List.Ctor.nil).space.Carrier :=
  ⟨fun _ _ => funext fun index => PEmpty.elim index⟩

/-- A list as a list tree. -/
private noncomputable def listTree (D : Predomain.{u, v} source) : Hom (list D) (treePredomain (listFields D) ()) :=
  ⟨{ toFun := Signature.listEncode (Field := listCarriers D) (listEmpty D)
     map_random := fun accepted =>
       (QuasiBorel.listRandom_iff (fields := fun sort ctor => (listFields D sort ctor).space) (listEmpty D) _).mp
         accepted },
    { monotone := fun below => below
      preserves := fun _ _ => Signature.listEncode_listDecode (Field := listCarriers D) (listEmpty D) _ }⟩

/-- A list tree as a list. -/
private noncomputable def treeList (D : Predomain.{u, v} source) : Hom (treePredomain (listFields D) ()) (list D) :=
  ⟨{ toFun := Signature.listDecode (Field := listCarriers D)
     map_random := by
       intro random accepted
       refine (QuasiBorel.listRandom_iff (fields := fun sort ctor => (listFields D sort ctor).space)
         (listEmpty D) _).mpr ?_
       have same : (fun seed => Signature.listEncode (listEmpty D) (Signature.listDecode (random seed))) = random :=
         funext fun seed => Signature.listEncode_listDecode (listEmpty D) (random seed)
       rw [same]
       exact accepted },
    { monotone := by
        intro left right below
        have leftSame : Signature.listEncode (Field := listCarriers D) (listEmpty D) (Signature.listDecode left) =
            left :=
          Signature.listEncode_listDecode (listEmpty D) left
        have rightSame : Signature.listEncode (Field := listCarriers D) (listEmpty D) (Signature.listDecode right) =
            right :=
          Signature.listEncode_listDecode (listEmpty D) right
        show TreeBelow (listFields D)
          (Signature.listEncode (Field := listCarriers D) (listEmpty D) (Signature.listDecode left))
          (Signature.listEncode (Field := listCarriers D) (listEmpty D) (Signature.listDecode right))
        rw [leftSame, rightSame]
        exact below
      preserves := by
        intro chain increasing
        show Signature.listDecode ((treeOrder (listFields D) ()).sup chain increasing) =
          Signature.listDecode ((treeOrder (listFields D) ()).sup
            (fun stage => Signature.listEncode (listEmpty D) (Signature.listDecode (chain stage))) _)
        exact congrArg Signature.listDecode (CPO.sup_congr _ _ _
          (funext fun stage => (Signature.listEncode_listDecode (listEmpty D) (chain stage)).symm)) }⟩

/-- The empty list is below no cons. -/
private theorem nil_not_le_cons (D : Predomain.{u, v} source) (head : D.space.Carrier)
    (tail : _root_.List D.space.Carrier) : ¬ (list D).order.le [] (head :: tail) := by
  intro below
  have nodes : TreeBelow (listFields D)
      (Tree.node (signature := Signature.list) Signature.List.Ctor.nil (listEmpty D) fun index => index.elim0)
      (Tree.node (signature := Signature.list) Signature.List.Ctor.cons head
        fun _ => Signature.listEncode (listEmpty D) tail) := below
  cases nodes

/-- No cons is below the empty list. -/
private theorem cons_not_le_nil (D : Predomain.{u, v} source) (head : D.space.Carrier)
    (tail : _root_.List D.space.Carrier) : ¬ (list D).order.le (head :: tail) [] := by
  intro below
  have nodes : TreeBelow (listFields D)
      (Tree.node (signature := Signature.list) Signature.List.Ctor.cons head
        fun _ => Signature.listEncode (listEmpty D) tail)
      (Tree.node (signature := Signature.list) Signature.List.Ctor.nil (listEmpty D) fun index => index.elim0) :=
    below
  cases nodes

theorem list_le_cons (D : Predomain.{u, v} source) (head head' : D.space.Carrier)
    (tail tail' : _root_.List D.space.Carrier) :
    (list D).order.le (head :: tail) (head' :: tail') ↔
      D.order.le head head' ∧ (list D).order.le tail tail' := by
  constructor
  · intro below
    have nodes : TreeBelow (listFields D)
        (Tree.node (signature := Signature.list) Signature.List.Ctor.cons head
          fun _ => Signature.listEncode (listEmpty D) tail)
        (Tree.node (signature := Signature.list) Signature.List.Ctor.cons head'
          fun _ => Signature.listEncode (listEmpty D) tail') := below
    exact ⟨nodes.node_inv.1, nodes.node_inv.2 ⟨0, Nat.one_pos⟩⟩
  · intro ⟨headBelow, tailBelow⟩
    exact TreeBelow.node (Field := listFields D) Signature.List.Ctor.cons headBelow fun _ => tailBelow

/-- Lists compare at equal length, entrywise. -/
theorem list_le_iff (D : Predomain.{u, v} source) (left right : _root_.List D.space.Carrier) :
    (list D).order.le left right ↔
      left.length = right.length ∧
        ∀ (index : Nat) (inLeft : index < left.length) (inRight : index < right.length),
          D.order.le left[index] right[index] := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil =>
      exact ⟨fun _ => ⟨rfl, fun index inLeft => absurd inLeft (Nat.not_lt_zero index)⟩,
        fun _ => (list D).order.refl []⟩
    | cons head tail =>
      exact ⟨fun below => absurd below (nil_not_le_cons D head tail),
        fun ⟨same, _⟩ => absurd same (Nat.succ_ne_zero _).symm⟩
  | cons head tail induction =>
    cases right with
    | nil =>
      exact ⟨fun below => absurd below (cons_not_le_nil D head tail),
        fun ⟨same, _⟩ => absurd same (Nat.succ_ne_zero _)⟩
    | cons head' tail' =>
      rw [list_le_cons, induction tail']
      constructor
      · intro ⟨headBelow, same, entries⟩
        refine ⟨congrArg Nat.succ same, fun index inLeft inRight => ?_⟩
        cases index with
        | zero => exact headBelow
        | succ index => exact entries index (Nat.lt_of_succ_lt_succ inLeft) (Nat.lt_of_succ_lt_succ inRight)
      · intro ⟨same, entries⟩
        exact ⟨entries 0 (Nat.succ_pos _) (Nat.succ_pos _), Nat.succ.inj same,
          fun index inLeft inRight => entries (index + 1) (Nat.succ_lt_succ inLeft) (Nat.succ_lt_succ inRight)⟩

/-- A quasi-Borel map with the values of a continuous map is continuous. -/
private def ofValues {D : Predomain.{u, v} source} {E : Predomain.{u, w} source}
    (function : QuasiBorel.Hom D.space E.space) (morphism : Hom D E)
    (same : ∀ point, function.toFun point = morphism point) : Hom D E :=
  ⟨function, by
    have equal : function.toFun = morphism.val.toFun := funext same
    rw [equal]
    exact morphism.property⟩

/-- Cons, as a continuous map. -/
noncomputable def listCons (D : Predomain.{u, v} source) : Hom (product D (list D)) (list D) :=
  ofValues (QuasiBorel.Space.listCons D.space)
    (Hom.comp (treeList D) (Hom.comp (treeNode (listFields D) Signature.List.Ctor.cons)
      (pair (first D (list D)) (tuple fun _ => Hom.comp (listTree D) (second D (list D))))))
    fun point => congrArg (point.1 :: ·)
      (Signature.listDecode_listEncode (Field := listCarriers D) (listEmpty D) point.2).symm

@[simp] theorem listCons_apply (D : Predomain.{u, v} source) (head : D.space.Carrier)
    (tail : _root_.List D.space.Carrier) :
    listCons D (head, tail) = (head :: tail : _root_.List D.space.Carrier) := by
  rfl

/-- One layer of the fold on list trees: the empty list takes `initial` of the
parameter, and a cons takes `step` of its entry, its folded tail and the
parameter. -/
private noncomputable def listFoldStep {E : Predomain.{u, v} source} {Y : Predomain.{u, w} source}
    {C : Predomain.{u, x} source} (initial : Hom C Y) (step : Hom (product E (product Y C)) Y) :
    {sort : Unit} → (ctor : Signature.list.Ctor sort) →
      Hom (product C (product (listFields E sort ctor)
          (pi fun _ : Fin (Signature.list.arity sort ctor) => Y))) Y
  | _, Signature.List.Ctor.nil => Hom.comp initial (first _ _)
  | _, Signature.List.Ctor.cons =>
    Hom.comp step (pair (Hom.comp (first _ _) (second _ _))
      (pair (Hom.comp (project _ ⟨0, Nat.one_pos⟩) (Hom.comp (second _ _) (second _ _))) (first _ _)))

/-- The fold of a list by an algebra that shares a parameter, continuous jointly
in the list and the parameter. Its quasi-Borel map is `Space.listFold`, in that
fold's argument order: the list before the parameter, and a step on the entry,
the folded tail and the parameter. Continuity is the parameterized fold of the
list tree. -/
noncomputable def listFold {E : Predomain.{u, v} source} {Y : Predomain.{u, w} source}
    {C : Predomain.{u, x} source} (initial : Hom C Y) (step : Hom (product E (product Y C)) Y) :
    Hom (product (list E) C) Y :=
  ofValues (QuasiBorel.Space.listFold initial.val step.val)
    (Hom.comp
      (treeFold (listFields E) (result := fun _ => Y) (parameter := C)
        (fun _ => Hom.comp (sigmaCopairWith fun ctor => listFoldStep initial step ctor) (swap _ _)) ())
      (pair (Hom.comp (listTree E) (first _ _)) (second _ _)))
    fun point => by
      obtain ⟨values, captured⟩ := point
      induction values with
      | nil => rfl
      | cons head tail induction => exact congrArg (fun rest => step (head, rest, captured)) induction

theorem listFold_val {E : Predomain.{u, v} source} {Y : Predomain.{u, w} source}
    {C : Predomain.{u, x} source} (initial : Hom C Y) (step : Hom (product E (product Y C)) Y) :
    (listFold initial step).val = QuasiBorel.Space.listFold initial.val step.val :=
  id rfl

@[simp] theorem listFold_apply {E : Predomain.{u, v} source} {Y : Predomain.{u, w} source}
    {C : Predomain.{u, x} source} (initial : Hom C Y) (step : Hom (product E (product Y C)) Y)
    (values : _root_.List E.space.Carrier) (captured : C.space.Carrier) :
    listFold initial step (values, captured) =
      values.foldr (fun head rest => step (head, rest, captured)) (initial captured) :=
  QuasiBorel.Space.listFold_apply initial.val step.val values captured

/-- A continuous map applied to every entry. Its quasi-Borel map is
`Space.listMap`. -/
noncomputable def listMap {D : Predomain.{u, v} source} {E : Predomain.{u, w} source}
    (function : Hom D E) : Hom (list D) (list E) :=
  ofValues (QuasiBorel.Space.listMap function.val)
    (Hom.comp
      (listFold (Hom.constant (terminal source) (list E) ([] : _root_.List E.space.Carrier))
        (Hom.comp (listCons E) (pair (Hom.comp function (first _ _)) (Hom.comp (first _ _) (second _ _)))))
      (pair (Hom.identity (list D)) (terminate (list D))))
    fun values => by
      induction values with
      | nil => rfl
      | cons head tail induction => exact congrArg (function head :: ·) induction

@[simp] theorem listMap_apply {D : Predomain.{u, v} source} {E : Predomain.{u, w} source}
    (function : Hom D E) (values : _root_.List D.space.Carrier) :
    listMap function values = (values.map (fun value => function value) : _root_.List E.space.Carrier) := by
  rfl

theorem listMap_identity (D : Predomain.{u, v} source) :
    listMap (Hom.identity D) = Hom.identity (list D) :=
  Hom.ext fun values => by
    induction values with
    | nil => rfl
    | cons head tail induction => exact congrArg (head :: ·) induction

theorem listMap_comp {D : Predomain.{u, v} source} {E : Predomain.{u, w} source}
    {F : Predomain.{u, x} source} (second : Hom E F) (first : Hom D E) :
    listMap (Hom.comp second first) = Hom.comp (listMap second) (listMap first) :=
  Hom.ext fun values => by
    induction values with
    | nil => rfl
    | cons head tail induction => exact congrArg (second (first head) :: ·) induction

end Order

section Traverse

variable {source : Probability.Measure.Space Ω}

/-- Apply a partial map to every entry, failing if any entry fails: the fold
with `nil ↦ up []` and `cons ↦ liftMap listCons (liftPair (f head) tail)`,
whose parameter is the map. It is continuous jointly in the list and the map. -/
noncomputable def listTraverse (A : Predomain.{u, v} (Source.ofMeasurable source))
    (B : Predomain.{u, w} (Source.ofMeasurable source)) :
    Hom (product (list A) (exponential A (lift B))) (lift (list B)) :=
  listFold (Hom.constant _ _ (up (list B) ([] : _root_.List B.space.Carrier)))
    (Hom.comp (liftMap (listCons B)) (Hom.comp (liftPair B (list B))
      (pair (Hom.comp (evaluate A (lift B)) (pair (Hom.comp (second _ _) (second _ _)) (first _ _)))
        (Hom.comp (first _ _) (second _ _)))))

variable {A : Predomain.{u, v} (Source.ofMeasurable source)}
  {B : Predomain.{u, w} (Source.ofMeasurable source)}
  {C : Predomain.{u, x} (Source.ofMeasurable source)}

theorem listTraverse_nil (function : Hom A (lift B)) :
    listTraverse A B (([] : _root_.List A.space.Carrier), function) =
      up (list B) ([] : _root_.List B.space.Carrier) := by
  rfl

theorem listTraverse_cons (function : Hom A (lift B)) (head : A.space.Carrier)
    (tail : _root_.List A.space.Carrier) :
    listTraverse A B ((head :: tail : _root_.List A.space.Carrier), function) =
      liftMap (listCons B) (liftPair B (list B) (function head, listTraverse A B (tail, function))) := by
  rfl

/-- Traversing with a total map never fails: it is `up` after `listMap`. -/
theorem listTraverse_up (function : Hom A B) :
    Hom.comp (listTraverse A B)
        (pair (Hom.identity (list A)) (Hom.constant (list A) (exponential A (lift B)) (Hom.comp (up B) function))) =
      Hom.comp (up (list B)) (listMap function) :=
  Hom.ext fun values => by
    show listTraverse A B (values, Hom.comp (up B) function) = up (list B) (listMap function values)
    induction values with
    | nil => rfl
    | cons head tail induction =>
      rw [listTraverse_cons, induction]
      show liftMap (listCons B) (liftPair B (list B) (up B (function head), up (list B) (listMap function tail))) =
        up (list B) (listMap function (head :: tail))
      rw [liftPair_up]
      rfl

/-- Traversal with a fixed partial map. -/
private noncomputable def traverseWith (function : Hom B (lift C)) : Hom (list B) (lift (list C)) :=
  Hom.comp (listTraverse B C)
    (pair (Hom.identity (list B)) (Hom.constant (list B) (exponential B (lift C)) function))

/-- One cons of a traversal followed by a traversal. -/
private theorem traverseWith_cons (second : Hom B (lift C)) (entry : (lift B).space.Carrier)
    (rest : (lift (list B)).space.Carrier) :
    kleisli (traverseWith second) (liftMap (listCons B) (liftPair B (list B) (entry, rest))) =
      liftMap (listCons C) (liftPair C (list C) (kleisli second entry, kleisli (traverseWith second) rest)) := by
  cases entry with
  | inl failed =>
    cases failed
    show kleisli (traverseWith second)
        (liftMap (listCons B) (liftPair B (list B) ((liftPointed B).bottom, rest))) =
      liftMap (listCons C) (liftPair C (list C) ((liftPointed C).bottom, kleisli (traverseWith second) rest))
    rw [liftPair_bottom_left, liftPair_bottom_left]
    rfl
  | inr value =>
    cases rest with
    | inl failed =>
      cases failed
      show kleisli (traverseWith second)
          (liftMap (listCons B) (liftPair B (list B) (up B value, (liftPointed (list B)).bottom))) =
        liftMap (listCons C) (liftPair C (list C) (second value, (liftPointed (list C)).bottom))
      rw [liftPair_bottom_right, liftPair_bottom_right]
      rfl
    | inr values =>
      show kleisli (traverseWith second)
          (liftMap (listCons B) (liftPair B (list B) (up B value, up (list B) values))) =
        liftMap (listCons C) (liftPair C (list C) (second value, traverseWith second values))
      rw [liftPair_up]
      exact listTraverse_cons second value values

/-- Traversals compose by Kleisli extension. -/
theorem listTraverse_kleisli (first : Hom A (lift B)) (second : Hom B (lift C)) :
    Hom.comp (kleisli (Hom.comp (listTraverse B C)
        (pair (Hom.identity (list B)) (Hom.constant (list B) (exponential B (lift C)) second))))
      (Hom.comp (listTraverse A B)
        (pair (Hom.identity (list A)) (Hom.constant (list A) (exponential A (lift B)) first))) =
    Hom.comp (listTraverse A C)
      (pair (Hom.identity (list A))
        (Hom.constant (list A) (exponential A (lift C)) (Hom.comp (kleisli second) first))) :=
  Hom.ext fun values => by
    show kleisli (traverseWith second) (listTraverse A B (values, first)) =
      listTraverse A C (values, Hom.comp (kleisli second) first)
    induction values with
    | nil => rfl
    | cons head tail induction =>
      rw [listTraverse_cons, listTraverse_cons, ← induction]
      exact traverseWith_cons second (first head) (listTraverse A B (tail, first))

end Traverse

end

end Probability.QuasiBorel.Domain.Predomain
