module

public import RePPL.Ch.Meaning.Space.Data
public import RePPL.Ch.Syntax.List.Schema
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.FirstOrder.List

open Probability QuasiBorel

private theorem fieldSpace_eq (element : Syntax.Type.Ty) :
    (fun sort ctor =>
        (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
          ctor.val).Carrier) = Syntax.List.Schema.Field (Space.Types.space element).Carrier := by
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => rfl
          | succ ctor => cases ctor <;> rfl

theorem carrier_eq (element : Syntax.Type.Ty) :
    (Space.Types.space (.list element)).Carrier =
      Syntax.List.Schema.Carrier (Space.Types.space element).Carrier := by
  change Tree Syntax.List.Schema.signature
    (fun sort ctor => (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort ctor.val).Carrier) 0 = _
  apply congrArg (fun field : (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → Type =>
    Tree Syntax.List.Schema.signature field 0)
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => rfl
          | succ ctor => cases ctor <;> rfl

noncomputable def encode {element : Syntax.Type.Ty}
    (values : _root_.List (Space.Types.space element).Carrier) :
    (Space.Types.space (.list element)).Carrier :=
  cast (carrier_eq element).symm (Syntax.List.Schema.encode values)

noncomputable def decode {element : Syntax.Type.Ty}
    (values : (Space.Types.space (.list element)).Carrier) :
    _root_.List (Space.Types.space element).Carrier :=
  Syntax.List.Schema.decode (cast (carrier_eq element) values)

theorem decode_encode {element : Syntax.Type.Ty}
    (values : _root_.List (Space.Types.space element).Carrier) :
    decode (encode values) = values := by
  simp only [encode, decode, cast_cast, cast_eq, Syntax.List.Schema.decode_encode]

theorem encode_decode {element : Syntax.Type.Ty}
    (values : (Space.Types.space (.list element)).Carrier) : encode (decode values) = values := by
  simp only [encode, decode, Syntax.List.Schema.encode_decode, cast_cast, cast_eq]

theorem encode_nil (element : Syntax.Type.Ty) :
    encode (element := element) [] =
      Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor =>
          (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
            ctor.val).Carrier)
        (sort := 0) ⟨0, by decide⟩ () (fun index => index.elim0) := by
  change cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0)
    (fieldSpace_eq element).symm) (Tree.node ⟨0, by decide⟩ () (fun index => index.elim0)) = _
  rw [Syntax.List.Schema.castTree_node (fieldSpace_eq element).symm]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
        ctor.val).Carrier)
    (sort := 0) ⟨0, by decide⟩ ())
  funext index
  exact index.elim0

theorem encode_cons (element : Syntax.Type.Ty) (head : (Space.Types.space element).Carrier)
    (tail : _root_.List ((Space.Types.space element).Carrier)) :
    encode (element := element) (head :: tail) =
      Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor =>
          (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
            ctor.val).Carrier)
        (sort := 0) ⟨1, by decide⟩ head (fun index => by
          cases index with
          | mk index bound =>
              cases index with
              | zero => exact encode (element := element) tail
              | succ index =>
                  change index + 1 < 1 at bound
                  omega) := by
  change cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0)
    (fieldSpace_eq element).symm) (Syntax.List.Schema.cons head (Syntax.List.Schema.encode tail)) = _
  unfold Syntax.List.Schema.cons
  rw [Syntax.List.Schema.castTree_node (fieldSpace_eq element).symm]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
        ctor.val).Carrier)
    (sort := 0) ⟨1, by decide⟩ head)
  funext index
  cases index with
  | mk index bound =>
      cases index with
      | zero => rfl
      | succ index =>
          change index + 1 < 1 at bound
          omega

theorem roll_nil (element : Syntax.Type.Ty) :
    Space.Data.roll (Syntax.List.Declaration.fields element) 0 (Sum.inl ()) =
      encode (element := element) [] := by
  rw [encode_nil]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
        ctor.val).Carrier)
    (sort := 0) ⟨0, by decide⟩ ())
  funext index
  exact index.elim0

theorem roll_cons (element : Syntax.Type.Ty) (head : (Space.Types.space element).Carrier)
    (tail : _root_.List ((Space.Types.space element).Carrier)) :
    Space.Data.roll (Syntax.List.Declaration.fields element) 0 (Sum.inr (head, encode tail)) =
      encode (element := element) (head :: tail) := by
  rw [encode_cons]
  apply congrArg (Tree.node (signature := Syntax.List.Schema.signature)
    (Field := fun sort ctor =>
      (Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
        ctor.val).Carrier)
    (sort := 0) ⟨1, by decide⟩ head)
  funext index
  cases index with
  | mk index bound =>
      cases index with
      | zero => rfl
      | succ index =>
          change index + 1 < 1 at bound
          omega

noncomputable def algebra {element result : Syntax.Type.Ty}
    (step : (Space.Types.space (.arrow element (.arrow result result))).Carrier)
    (initial : (Space.Types.space result).Carrier) :
    (Space.Types.space
      (Syntax.Type.Ty.algebra (Syntax.List.Declaration.fields element) [result])).Carrier :=
  Space.copair (Hom.constant _ _ initial)
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Hom.comp step (Space.first _ _)) (Space.second _ _)))

theorem fold_encode {element result : Syntax.Type.Ty}
    (step : (Space.Types.space (.arrow element (.arrow result result))).Carrier)
    (initial : (Space.Types.space result).Carrier)
    (values : _root_.List (Space.Types.space element).Carrier) :
    Space.Data.fold (Syntax.List.Declaration.fields element) [result] 0
        (encode values, algebra step initial) =
      values.foldr (fun head tail => step head tail) initial := by
  induction values with
  | nil => rw [encode_nil]; rfl
  | cons head tail induction =>
      rw [encode_cons]
      change step head (Space.Data.fold (Syntax.List.Declaration.fields element) [result] 0
        (encode tail, algebra step initial)) = step head _
      exact congrArg (step head) induction

theorem fold_decode {element result : Syntax.Type.Ty}
    (step : (Space.Types.space (.arrow element (.arrow result result))).Carrier)
    (initial : (Space.Types.space result).Carrier)
    (values : (Space.Types.space (.list element)).Carrier) :
    Space.Data.fold (Syntax.List.Declaration.fields element) [result] 0
        (values, algebra step initial) =
      (decode values).foldr (fun head tail => step head tail) initial := by
  have folded := fold_encode step initial (decode values)
  rw [encode_decode] at folded
  exact folded

theorem unroll_encode {element : Syntax.Type.Ty}
    (values : _root_.List (Space.Types.space element).Carrier) :
    Space.Data.unroll (Syntax.List.Declaration.fields element) 0 (encode values) =
      match values with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, encode tail) := by
  cases values with
  | nil => rw [encode_nil]; rfl
  | cons head tail => rw [encode_cons]; rfl

theorem unroll_decode {element : Syntax.Type.Ty}
    (values : (Space.Types.space (.list element)).Carrier) :
    Space.Data.unroll (Syntax.List.Declaration.fields element) 0 values =
      match decode values with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, encode tail) := by
  have viewed := unroll_encode (decode values)
  rw [encode_decode] at viewed
  exact viewed

/-- One layer of a list fold into any space: the initial value at the empty
list, and the step at a head and the folded tail. -/
noncomputable def foldLayer {element : Syntax.Type.Ty} {X R : Space Space.Types.randomSource}
    (initial : Hom X R)
    (step : Hom (Space.product (Space.Types.space element) (Space.product R X)) R) :
    (sort : Nat) →
      (ctor : Syntax.List.Schema.signature.Ctor sort) →
      Hom
        (Space.product
          (Space.product
            (Space.Data.Fields.signatureFields (Syntax.List.Declaration.fields element) sort ctor)
            (Space.pi fun index : Fin (Syntax.List.Schema.signature.arity sort ctor) =>
              (fun _ : Nat => R) (Syntax.List.Schema.signature.childSort sort ctor index)))
          X)
        R
  | 0, ⟨1, _⟩ =>
      Hom.comp step
        (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
          (Space.pair
            (Hom.comp (Space.project _ ⟨0, Nat.zero_lt_one⟩)
              (Hom.comp (Space.second _ _) (Space.first _ _)))
            (Space.second _ _)))
  | _, _ => Hom.comp initial (Space.second _ _)

/-- A list fold into any space, the declaration's catamorphism at the list
schema. -/
noncomputable def foldHom {element : Syntax.Type.Ty} {X R : Space Space.Types.randomSource}
    (initial : Hom X R)
    (step : Hom (Space.product (Space.Types.space element) (Space.product R X)) R) :
    Hom (Space.product (Space.Types.space (.list element)) X) R :=
  Space.Data.foldHom (Syntax.List.Declaration.fields element) (result := fun _ => R)
    (fun sort =>
      Space.uncurry (Space.sigmaCopair fun ctor => Space.curry (foldLayer initial step sort ctor)))
    0

theorem foldHom_encode {element : Syntax.Type.Ty} {X R : Space Space.Types.randomSource}
    (initial : Hom X R)
    (step : Hom (Space.product (Space.Types.space element) (Space.product R X)) R)
    (values : _root_.List (Space.Types.space element).Carrier) (captured : X.Carrier) :
    foldHom initial step (encode values, captured) =
      values.foldr (fun head rest => step (head, (rest, captured))) (initial captured) := by
  induction values with
  | nil => rw [foldHom, Space.Data.foldHom_apply, encode_nil]; rfl
  | cons head tail induction =>
      rw [foldHom, Space.Data.foldHom_apply, encode_cons]
      exact congrArg (fun rest => step (head, (rest, captured))) induction

@[trust_claim] theorem foldHom_apply {element : Syntax.Type.Ty}
    {X R : Space Space.Types.randomSource} (initial : Hom X R)
    (step : Hom (Space.product (Space.Types.space element) (Space.product R X)) R)
    (values : (Space.Types.space (.list element)).Carrier) (captured : X.Carrier) :
    foldHom initial step (values, captured) =
      (decode values).foldr (fun head rest => step (head, (rest, captured)))
        (initial captured) := by
  have folded := foldHom_encode initial step (decode values) captured
  rw [encode_decode] at folded
  exact folded

end RePPL.Ch.Meaning.FirstOrder.List
