module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.ADEV.Dual.Core
public import RePPL.Ch.Surface.Derived.ListLaw

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Dual.Relation

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base

variable {side : Side}

def AgreeNear (side : Side) {α : Type} (first second : selection.Carrier → α) : Prop :=
  NearZeroOn side fun step => first step = second step

abbrev LocallyConstant (side : Side) {α : Type} (curve : selection.Carrier → α) : Prop :=
  AgreeNear side curve (fun _ => curve zero)

namespace LocallyConstant

variable {α β γ : Type}

theorem const (value : α) : LocallyConstant side (fun _ : selection.Carrier => value) :=
  NearZeroOn.of_forall fun _ => rfl

theorem congr {curve other : selection.Carrier → α} (constant : LocallyConstant side curve)
    (agree : AgreeNear side curve other) : LocallyConstant side other := by
  have atZero : curve zero = other zero := agree.at_zero
  show AgreeNear side other (fun _ => other zero)
  rw [← atZero]
  exact (agree.and constant).mono fun _ equal => equal.1.symm.trans equal.2

theorem combine {first : selection.Carrier → α} {second : selection.Carrier → β}
    (function : α → β → γ) (left : LocallyConstant side first)
    (right : LocallyConstant side second) :
    LocallyConstant side (fun step => function (first step) (second step)) :=
  (left.and right).mono fun _ equal => _root_.congr (congrArg function equal.1) equal.2

end LocallyConstant

def RelatedReal (side : Side) (domain : Domain) :
    (primal : Option Domain) →
      (selection.Carrier → (Ty.real domain).denote base) →
      (Core.dualReal domain primal).denote base →
      Prop
  | some _, curve, dual =>
      (curve zero).val = dual.1.val ∧
        HasDerivativeOn side (fun step => (curve step).val) zero dual.2.val
  | none, curve, dual => LocallyConstant side curve ∧ curve zero = dual

theorem RelatedReal.congr_near (domain : Domain) :
    (primal : Option Domain) →
      {curve other : selection.Carrier → (Ty.real domain).denote base} →
      {dual : (Core.dualReal domain primal).denote base} →
      AgreeNear side curve other →
      RelatedReal side domain primal curve dual →
      RelatedReal side domain primal other dual
  | some _, _, _, _, agree, related =>
      ⟨(congrArg Subtype.val agree.at_zero).symm.trans related.1,
        related.2.congr_near_zero (agree.mono fun _ equal => congrArg Subtype.val equal)⟩
  | none, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩

def RelatedList (side : Side) {α β : Type} (related : (selection.Carrier → α) → β → Prop) :
    (selection.Carrier → List α) → List β → Prop
  | curve, [] => AgreeNear side curve (fun _ => [])
  | curve, dual :: rest =>
      ∃ (head : selection.Carrier → α) (tail : selection.Carrier → List α),
        AgreeNear side curve (fun step => head step :: tail step) ∧
          related head dual ∧
          RelatedList side related tail rest

def relatedAlgebra (side : Side) :
    TyFold.Lazy.Algebra
      (fun ty => (selection.Carrier → ty.denote base) → (Core.dualTy ty).denote base → Prop)
      (fun fields =>
        (sort ctor : Nat) →
          (selection.Carrier → fields.fieldDenote base sort ctor) →
          (Core.dualFields fields).fieldDenote base sort ctor →
          Prop)
      (fun fields =>
        (ctor : Nat) →
          (selection.Carrier → fields.fieldDenote base ctor) →
          (Core.dualFieldList fields).fieldDenote base ctor →
          Prop) where
  unit := fun curve dual => LocallyConstant side curve ∧ curve zero = dual
  bool := fun curve dual => LocallyConstant side curve ∧ curve zero = dual
  atom := fun curve dual => LocallyConstant side curve ∧ curve zero = dual
  nat := fun curve dual => LocallyConstant side curve ∧ curve zero = dual
  real := fun domain => RelatedReal side domain domain.dualPrimal
  index := fun _ curve dual => LocallyConstant side curve ∧ curve zero = dual
  product := fun _ _ left right curve dual =>
    left () (fun step => (curve step).1) dual.1 ∧ right () (fun step => (curve step).2) dual.2
  sum := fun left right first second curve dual =>
    match dual with
    | Sum.inl dual =>
        ∃ branch : selection.Carrier → left.denote base,
          AgreeNear side curve (fun step => Sum.inl (branch step)) ∧ first () branch dual
    | Sum.inr dual =>
        ∃ branch : selection.Carrier → right.denote base,
          AgreeNear side curve (fun step => Sum.inr (branch step)) ∧ second () branch dual
  arrow := fun argument _ first second curve dual =>
    ∀ (input : selection.Carrier → argument.denote base)
      (dualInput : (Core.dualTy argument).denote base),
      first () input dualInput → second () (fun step => curve step (input step)) (dual dualInput)
  tensor := fun shape _ element curve dual =>
    ∀ index : Shape.Index shape, element () (fun step => curve step index) (dual index)
  thunk := fun _ _ _ _ _ => True
  data := fun children fields sort related curve dual =>
    ∃ curves : Probability.Tree (Children.signature children)
        (fun sort ctor => selection.Carrier → fields.fieldDenote base sort ctor.val) sort,
      AgreeNear side curve
          (fun step => Probability.Tree.mapFields (fun _ _ field => field step) curves) ∧
        Probability.Tree.Lift
          (fun sort (ctor : (Children.signature children).Ctor sort) => related () sort ctor.val)
          curves dual
  fieldsNil := fun _ _ _ _ => True
  fieldsCons := fun _ _ head tail sort =>
    match sort with
    | 0 => head ()
    | sort + 1 => tail () sort
  listNil := fun _ _ _ => True
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field ()
    | ctor + 1 => tail () ctor

def Related (side : Side) (ty : Ty) :
    (selection.Carrier → ty.denote base) → (Core.dualTy ty).denote base → Prop :=
  TyFold.Lazy.walk (relatedAlgebra side) ty

def RelatedFields (side : Side) {children : Children} (fields : Fields children) :
    (sort ctor : Nat) →
      (selection.Carrier → fields.fieldDenote base sort ctor) →
      (Core.dualFields fields).fieldDenote base sort ctor →
      Prop :=
  TyFold.Lazy.walkFields (relatedAlgebra side) fields

def RelatedFieldList (side : Side) {ctors : List (List Nat)} (fields : FieldList ctors) :
    (ctor : Nat) →
      (selection.Carrier → fields.fieldDenote base ctor) →
      (Core.dualFieldList fields).fieldDenote base ctor →
      Prop :=
  TyFold.Lazy.walkList (relatedAlgebra side) fields

run_meta FoldStep.addTyFoldUnfolding ``Related ``RelatedFields ``RelatedFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

def EnvRelated (side : Side) :
    (context : Ctx) →
      (selection.Carrier → Env base context) →
      Env base (Core.dualCtx context) →
      Prop
  | [], _, _ => True
  | ty :: rest, curve, dual =>
      Related side ty (fun step => (curve step).1) dual.1 ∧
        EnvRelated side rest (fun step => (curve step).2) dual.2

theorem EnvRelated.get :
    {context : Ctx} →
      {ty : Ty} →
      (boundVar : Var context ty) →
      {curve : selection.Carrier → Env base context} →
      {dual : Env base (Core.dualCtx context)} →
      EnvRelated side context curve dual →
      Related side ty (fun step => boundVar.get base (curve step))
        ((Core.dualVar boundVar).get base dual)
  | _ :: _, _, .head, _, _, related => related.1
  | _ :: _, _, .tail boundVar, _, _, related => EnvRelated.get boundVar related.2

theorem RelatedList.congr_near {α β : Type} {related : (selection.Carrier → α) → β → Prop} :
    {curve other : selection.Carrier → List α} →
      {dual : List β} →
      AgreeNear side curve other →
      RelatedList side related curve dual →
      RelatedList side related other dual
  | _, _, [], agree, near =>
      (agree.and (show AgreeNear side _ fun _ => [] from near)).mono fun _ equal =>
        equal.1.symm.trans equal.2
  | _, _, _ :: _, agree, ⟨head, tail, near, headRelated, tailRelated⟩ =>
      ⟨head, tail, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2, headRelated,
        tailRelated⟩

@[trust_claim] theorem Related.congr_near :
    (ty : Ty) →
      {curve other : selection.Carrier → ty.denote base} →
      {dual : (Core.dualTy ty).denote base} →
      AgreeNear side curve other →
      Related side ty curve dual →
      Related side ty other dual
  | .unit, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .bool, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .atom, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .nat, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .real domain, _, _, _, agree, related =>
      RelatedReal.congr_near domain domain.dualPrimal agree related
  | .index _, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .product left right, _, _, _, agree, related =>
      ⟨Related.congr_near left (agree.mono fun _ equal => congrArg Prod.fst equal) related.1,
        Related.congr_near right (agree.mono fun _ equal => congrArg Prod.snd equal) related.2⟩
  | .sum _ _, _, _, Sum.inl _, agree, ⟨branch, near, related⟩ =>
      ⟨branch, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2, related⟩
  | .sum _ _, _, _, Sum.inr _, agree, ⟨branch, near, related⟩ =>
      ⟨branch, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2, related⟩
  | .arrow _ result, _, _, _, agree, related =>
      fun input dualInput inputRelated =>
        Related.congr_near result
          (agree.mono fun step equal => congrArg (fun function => function (input step)) equal)
          (related input dualInput inputRelated)
  | .tensor _ element, _, _, _, agree, related =>
      fun index =>
        Related.congr_near element
          (agree.mono fun _ equal => congrArg (fun tensor => tensor index) equal) (related index)
  | .thunk _ _, _, _, _, _, _ => True.intro
  | .data _ _ _, _, _, _, agree, ⟨curves, near, lifted⟩ =>
      ⟨curves, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2, lifted⟩

abbrev ValueRelated (side : Side) {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Pure value) (curve : selection.Carrier → Env base context)
    (dual : Env base (Core.dualCtx context)) : Prop :=
  Related side ty (fun step => value.eval base pure (curve step))
    ((Core.dualValue value).eval base (Core.dualValue_pure pure) dual)

section

set_option backward.isDefEq.respectTransparency false

def denoteCast {ty other : Ty} (same : ty = other) (value : ty.denote base) : other.denote base :=
  same ▸ value

@[simp] theorem denoteCast_refl {ty : Ty} (value : ty.denote base) : denoteCast rfl value = value :=
  rfl

@[simp] theorem denoteCast_trans {first second third : Ty} (left : first = second)
    (right : second = third) (value : first.denote base) :
    denoteCast right (denoteCast left value) = denoteCast (left.trans right) value := by
  subst left; subst right; rfl

@[simp] theorem denoteCast_cancel {ty other : Ty} (forward : ty = other) (back : other = ty)
    (value : ty.denote base) : denoteCast back (denoteCast forward value) = value := by
  cases forward
  rfl

@[simp] theorem denoteCast_product {left right first second : Ty} (leftSame : left = first)
    (rightSame : right = second) (value : (Ty.product left right).denote base) :
    denoteCast (congr (congrArg Ty.product leftSame) rightSame) value =
      (denoteCast leftSame value.1, denoteCast rightSame value.2) := by
  subst leftSame; subst rightSame; rfl

@[simp] theorem denoteCast_sum_inl {left right first second : Ty} (leftSame : left = first)
    (rightSame : right = second) (value : left.denote base) :
    denoteCast (congr (congrArg Ty.sum leftSame) rightSame) (Sum.inl value) =
      Sum.inl (denoteCast leftSame value) := by
  subst leftSame; subst rightSame; rfl

@[simp] theorem denoteCast_sum_inr {left right first second : Ty} (leftSame : left = first)
    (rightSame : right = second) (value : right.denote base) :
    denoteCast (congr (congrArg Ty.sum leftSame) rightSame) (Sum.inr value) =
      Sum.inr (denoteCast rightSame value) := by
  subst leftSame; subst rightSame; rfl

theorem dualTy_layerOver (child : Nat → Ty) {children : Children} (fields : Fields children)
    (sort : Nat) :
    Core.dualTy (fields.layerOver child sort) =
      (Core.dualFields fields).layerOver (fun s => Core.dualTy (child s)) sort := by
  change Core.dualTy (Ty.sumOf ((fields.at sort).parts child)) = _
  rw [Core.dualTy_sumOf_parts, Fields.layerOver, Core.dualFields_at]

@[simp] theorem denoteCast_children_cons (child : Nat → Ty) (head next : Nat) (rest : List Nat)
    (dual : (Ty.children (fun s => Core.dualTy (child s)) head (next :: rest)).denote base) :
    denoteCast (Core.dualTy_children child head (next :: rest)).symm dual =
      (dual.1, denoteCast (Core.dualTy_children child next rest).symm dual.2) :=
  denoteCast_product rfl (Core.dualTy_children child next rest).symm dual

@[simp] theorem denoteCast_part_cons (child : Nat → Ty) (head : Nat) (rest : List Nat) (field : Ty)
    (dual : (Ty.part (fun s => Core.dualTy (child s)) (head :: rest) (Core.dualTy field)).denote
      base) :
    denoteCast (Core.dualTy_part child (head :: rest) field).symm dual =
      (dual.1, denoteCast (Core.dualTy_children child head rest).symm dual.2) :=
  denoteCast_product rfl (Core.dualTy_children child head rest).symm dual

namespace Related

theorem childrenAt (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      {curve : selection.Carrier → (Ty.children child head rest).denote base} →
      {dual : (Ty.children (fun s => Core.dualTy (child s)) head rest).denote base} →
      Related side (Ty.children child head rest) curve
        (denoteCast (Core.dualTy_children child head rest).symm dual) →
      (index : Fin (head :: rest).length) →
      Related side (child ((head :: rest).get index))
        (fun step => Ty.childrenAt base child head rest (curve step) index)
        (Ty.childrenAt base (fun s => Core.dualTy (child s)) head rest dual index)
  | _, [], _, _, related, ⟨0, _⟩ => related
  | _, [], _, _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, _, related, ⟨0, _⟩ => by
      simpa only [denoteCast_children_cons, Ty.childrenAt, List.get,
        List.getElem_cons_zero] using related.1
  | _, next :: rest, _, _, related, ⟨position + 1, bound⟩ => by
      apply childrenAt child next rest (index := ⟨position, Nat.lt_of_succ_lt_succ bound⟩)
      simpa only [denoteCast_children_cons] using related.2

theorem childrenOf (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      {curves : (index : Fin (head :: rest).length) →
        selection.Carrier →
        (child ((head :: rest).get index)).denote base} →
      {duals : (index : Fin (head :: rest).length) →
        (Core.dualTy (child ((head :: rest).get index))).denote base} →
      (∀ index, Related side _ (curves index) (duals index)) →
      Related side (Ty.children child head rest)
        (fun step => Ty.childrenOf base child head rest (fun index => curves index step))
        (denoteCast (Core.dualTy_children child head rest).symm
          (Ty.childrenOf base (fun s => Core.dualTy (child s)) head rest duals))
  | _, [], _, _, related => related ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, _, _, related => by
      rw [denoteCast_children_cons]
      refine ⟨?_,
        childrenOf child next rest
          (fun index => related ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)⟩
      simpa only [Ty.childrenOf, List.get, List.getElem_cons_zero] using related ⟨0, Nat.succ_pos _⟩

end Related

namespace Related

theorem openPart (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      {curve : selection.Carrier → (Ty.part child kids field).denote base} →
      {dual : (Ty.part (fun s => Core.dualTy (child s)) kids (Core.dualTy field)).denote base} →
      Related side (Ty.part child kids field) curve
        (denoteCast (Core.dualTy_part child kids field).symm dual) →
      Related side field (fun step => (Ty.openPart base child kids field (curve step)).1)
          (Ty.openPart base (fun s => Core.dualTy (child s)) kids (Core.dualTy field) dual).1 ∧
        ∀ index,
          Related side (child (kids.get index))
            (fun step => (Ty.openPart base child kids field (curve step)).2 index)
            ((Ty.openPart base (fun s => Core.dualTy (child s)) kids (Core.dualTy field) dual).2
              index)
  | [], _, _, _, related => ⟨related, fun index => index.elim0⟩
  | head :: rest, field, _, _, related => by
      simp only [denoteCast_part_cons] at related
      exact ⟨related.1, childrenAt child head rest related.2⟩

theorem closePart (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      {fieldCurve : selection.Carrier → field.denote base} →
      {dualField : (Core.dualTy field).denote base} →
      {curves : (index : Fin kids.length) →
        selection.Carrier →
        (child (kids.get index)).denote base} →
      {duals : (index : Fin kids.length) → (Core.dualTy (child (kids.get index))).denote base} →
      Related side field fieldCurve dualField →
      (∀ index, Related side _ (curves index) (duals index)) →
      Related side (Ty.part child kids field)
        (fun step =>
          Ty.closePart base child kids field (fieldCurve step, fun index => curves index step))
        (denoteCast (Core.dualTy_part child kids field).symm
          (Ty.closePart base (fun s => Core.dualTy (child s)) kids (Core.dualTy field)
            (dualField, duals)))
  | [], _, _, _, _, _, fieldRelated, _ => fieldRelated
  | head :: rest, _, _, _, _, _, fieldRelated, related => by
      rw [denoteCast_part_cons]
      exact ⟨fieldRelated, childrenOf child head rest related⟩

end Related

abbrev FieldListLayer (child : Nat → Ty) {ctors : List (List Nat)} (fields : FieldList ctors) :=
  Σ ctor : Fin ctors.length, fields.fieldDenote base ctor.val ×
    ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote base)

def FieldListLayerRelated (side : Side) (child : Nat → Ty) {ctors : List (List Nat)}
    (fields : FieldList ctors) (curve : selection.Carrier → FieldListLayer child fields)
    (dual : FieldListLayer (fun s => Core.dualTy (child s)) (Core.dualFieldList fields)) : Prop :=
  ∃ (ctor : Fin ctors.length)
    (field : selection.Carrier → fields.fieldDenote base ctor.val)
    (kids : (index : Fin (ctors.get ctor).length) → selection.Carrier →
      (child ((ctors.get ctor).get index)).denote base)
    (dualField : (Core.dualFieldList fields).fieldDenote base ctor.val)
    (dualKids : (index : Fin (ctors.get ctor).length) →
      (Core.dualTy (child ((ctors.get ctor).get index))).denote base),
    AgreeNear side curve (fun step => ⟨ctor, field step, fun index => kids index step⟩) ∧
      dual = ⟨ctor, dualField, dualKids⟩ ∧
      RelatedFieldList side fields ctor.val field dualField ∧
      ∀ index, Related side _ (kids index) (dualKids index)

namespace FieldListLayerRelated

theorem congr_near (child : Nat → Ty) {ctors : List (List Nat)} (fields : FieldList ctors)
    {curve other : selection.Carrier → FieldListLayer child fields}
    {dual : FieldListLayer (fun s => Core.dualTy (child s)) (Core.dualFieldList fields)}
    (agree : AgreeNear side curve other)
    (related : FieldListLayerRelated side child fields curve dual) :
    FieldListLayerRelated side child fields other dual := by
  obtain ⟨ctor, field, kids, dualField, dualKids, near, same, fieldRelated, kidsRelated⟩ := related
  exact ⟨ctor, field, kids, dualField, dualKids,
    (agree.and near).mono (fun _ equal => equal.1.symm.trans equal.2), same, fieldRelated,
    kidsRelated⟩

end FieldListLayerRelated

@[simp] theorem denoteCast_arrow {argument result first second : Ty}
    (argumentSame : argument = first) (resultSame : result = second)
    (value : (Ty.arrow argument result).denote base) :
    denoteCast (congr (congrArg Ty.arrow argumentSame) resultSame) value =
      fun input => denoteCast resultSame (value (denoteCast argumentSame.symm input)) := by
  subst argumentSame; subst resultSame; rfl

theorem denoteCast_algebra_singleton (child result : Nat → Ty) {ctors : List (List Nat)}
    (head : FieldList ctors)
    (dual :
      (Fields.algebraOver (fun s => Core.dualTy (child s)) (Core.dualFields (.cons head .nil))
          (fun s => Core.dualTy (result s))).denote
        base) :
    denoteCast (Core.dualTy_algebraOver child (.cons head .nil) result).symm dual =
      fun layer => dual (denoteCast (Core.dualTy_sumOf_parts child head) layer) := by
  exact denoteCast_arrow (Core.dualTy_sumOf_parts child head).symm rfl dual

theorem denoteCast_algebra_cons (child result : Nat → Ty) {ctors nextCtors : List (List Nat)}
    {others : Children} (head : FieldList ctors) (next : FieldList nextCtors) (rest : Fields others)
    (dual :
      (Fields.algebraOver (fun s => Core.dualTy (child s))
          (Core.dualFields (.cons head (.cons next rest))) (fun s => Core.dualTy (result s))).denote
        base) :
    denoteCast (Core.dualTy_algebraOver child (.cons head (.cons next rest)) result).symm dual =
      ((fun layer => dual.1 (denoteCast (Core.dualTy_sumOf_parts child head) layer)),
        denoteCast (Core.dualTy_algebraOver child (.cons next rest) (fun s => result (s + 1))).symm
          dual.2) := by
  have same := denoteCast_product
    (congr (congrArg Ty.arrow (Core.dualTy_sumOf_parts child head).symm)
      (Eq.refl (Core.dualTy (result 0))))
    (Core.dualTy_algebraOver child (.cons next rest) (fun s => result (s + 1))).symm dual
  rw [denoteCast_arrow (Core.dualTy_sumOf_parts child head).symm rfl] at same
  exact same

namespace Related

theorem algebraAt (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (result : Nat → Ty) →
      {curve : selection.Carrier → (Fields.algebraOver child fields result).denote base} →
      {dual :
        (Fields.algebraOver (fun s => Core.dualTy (child s)) (Core.dualFields fields)
            (fun s => Core.dualTy (result s))).denote
          base} →
      Related side (Fields.algebraOver child fields result) curve
        (denoteCast (Core.dualTy_algebraOver child fields result).symm dual) →
      (sort : Nat) →
      {layer : selection.Carrier → (fields.layerOver child sort).denote base} →
      {dualLayer : ((Core.dualFields fields).layerOver (fun s => Core.dualTy (child s)) sort).denote
        base} →
      Related side (fields.layerOver child sort) layer
        (denoteCast (dualTy_layerOver child fields sort).symm dualLayer) →
      Related side (result sort)
        (fun step => Fields.algebraAt base child fields result (curve step) sort (layer step))
        (Fields.algebraAt base (fun s => Core.dualTy (child s)) (Core.dualFields fields)
          (fun s => Core.dualTy (result s)) dual sort dualLayer) := by
  intro children
  induction children with
  | nil =>
      intro fields _ _ _ _ _ layer _ _
      cases fields
      exact (layer zero).1.elim0
  | cons _ _ ih =>
      intro fields result _ _ related sort layer _ layerRelated
      cases fields with
      | cons _ tail =>
          cases tail with
          | nil =>
              cases sort with
              | zero =>
                  rw [denoteCast_algebra_singleton] at related
                  have reduced := related _ _ layerRelated
                  simp only [denoteCast_cancel] at reduced
                  exact reduced
              | succ _ => exact (layer zero).1.elim0
          | cons next rest =>
              cases sort with
              | zero =>
                  rw [denoteCast_algebra_cons] at related
                  have reduced := related.1 _ _ layerRelated
                  simp only [denoteCast_cancel] at reduced
                  exact reduced
              | succ sort =>
                  apply ih (.cons next rest) (fun s => result (s + 1)) (sort := sort) (layer := _)
                    (dualLayer := _) _ layerRelated
                  rw [denoteCast_algebra_cons] at related
                  exact related.2

end Related

namespace AgreeNear

theorem symm {α : Type} {curve other : selection.Carrier → α} (agree : AgreeNear side curve other) :
    AgreeNear side other curve :=
  agree.mono fun _ equal => equal.symm

end AgreeNear

def shiftFieldListLayer (child : Nat → Ty) {kids other : List Nat} {others : List (List Nat)}
    (field : Ty) (rest : FieldList (other :: others)) (layer : FieldListLayer child rest) :
    FieldListLayer child (FieldList.cons (children := kids) field rest) :=
  ⟨⟨layer.1.val + 1, Nat.succ_lt_succ layer.1.isLt⟩, layer.2⟩

namespace FieldListLayerRelated

theorem shift (child : Nat → Ty) {kids other : List Nat} {others : List (List Nat)} (field : Ty)
    (rest : FieldList (other :: others)) {curve : selection.Carrier → FieldListLayer child rest}
    {dual : FieldListLayer (fun s => Core.dualTy (child s)) (Core.dualFieldList rest)}
    (related : FieldListLayerRelated side child rest curve dual) :
    FieldListLayerRelated side child (FieldList.cons (children := kids) field rest)
      (fun step => shiftFieldListLayer child field rest (curve step))
      (shiftFieldListLayer (fun s => Core.dualTy (child s)) (Core.dualTy field)
        (Core.dualFieldList rest) dual) := by
  obtain ⟨ctor, fieldCurve, curves, dualField, dualKids, near, rfl, fieldRelated, kidsRelated⟩ := related
  exact ⟨⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩, fieldCurve, curves, dualField, dualKids,
    near.mono (fun _ equal => congrArg (shiftFieldListLayer child field rest) equal), rfl,
    fieldRelated, kidsRelated⟩

end FieldListLayerRelated

theorem denoteCast_parts_inl (child : Nat → Ty) {kids other : List Nat} {others : List (List Nat)}
    (field next : Ty) (rest : FieldList others)
    (value : (Ty.part (fun s => Core.dualTy (child s)) kids (Core.dualTy field)).denote base) :
    denoteCast
        (Core.dualTy_sumOf_parts child
          (FieldList.cons (children := kids) field
            (FieldList.cons (children := other) next rest))).symm
        (Sum.inl value) = Sum.inl (denoteCast (Core.dualTy_part child kids field).symm value) :=
  denoteCast_sum_inl (Core.dualTy_part child kids field).symm
    (Core.dualTy_sumOf_parts child (FieldList.cons (children := other) next rest)).symm value

theorem denoteCast_parts_inr (child : Nat → Ty) {kids other : List Nat} {others : List (List Nat)}
    (field next : Ty) (rest : FieldList others)
    (value :
      (Ty.sumOf ((Core.dualFieldList (FieldList.cons (children := other) next rest)).parts
          (fun s => Core.dualTy (child s)))).denote
        base) :
    denoteCast
        (Core.dualTy_sumOf_parts child
          (FieldList.cons (children := kids) field
            (FieldList.cons (children := other) next rest))).symm
        (Sum.inr value) =
      Sum.inr (denoteCast
        (Core.dualTy_sumOf_parts child (FieldList.cons (children := other) next rest)).symm
        value) :=
  denoteCast_sum_inr (Core.dualTy_part child kids field).symm
    (Core.dualTy_sumOf_parts child (FieldList.cons (children := other) next rest)).symm value

namespace Related

theorem fieldList_openLayer (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (fields : FieldList ctors) →
      {curve : selection.Carrier → (Ty.sumOf (fields.parts child)).denote base} →
      {dual : (Ty.sumOf ((Core.dualFieldList fields).parts (fun s => Core.dualTy (child s)))).denote
        base} →
      Related side (Ty.sumOf (fields.parts child)) curve
        (denoteCast (Core.dualTy_sumOf_parts child fields).symm dual) →
      FieldListLayerRelated side child fields
        (fun step => FieldList.openLayer base child fields (curve step))
        (FieldList.openLayer base (fun s => Core.dualTy (child s)) (Core.dualFieldList fields)
          dual) := by
  intro ctors
  induction ctors with
  | nil =>
      intro fields curve _ _
      cases fields
      exact (curve zero).1.elim0
  | cons kids _ ih =>
      intro fields curve dual related
      cases fields with
      | cons field tail =>
          cases tail with
          | nil =>
              have opened := openPart child kids field related
              exact ⟨⟨0, Nat.succ_pos _⟩, _, _, _, _, NearZeroOn.of_forall (fun _ => rfl), rfl,
                opened.1, opened.2⟩
          | cons next rest =>
              cases dual with
              | inl dual =>
                  rw [denoteCast_parts_inl] at related
                  obtain ⟨branch, near, branchRelated⟩ := related
                  have opened := openPart child kids field branchRelated
                  apply FieldListLayerRelated.congr_near child (.cons field (.cons next rest))
                    (near.mono (fun _ equal =>
                      (congrArg (FieldList.openLayer base child (.cons field (.cons next rest)))
                        equal).symm))
                  exact ⟨⟨0, Nat.succ_pos _⟩, _, _, _, _, NearZeroOn.of_forall (fun _ => rfl), rfl,
                    opened.1, opened.2⟩
              | inr dual =>
                  rw [denoteCast_parts_inr] at related
                  obtain ⟨branch, near, branchRelated⟩ := related
                  have opened := ih (.cons next rest) branchRelated
                  apply FieldListLayerRelated.congr_near child (.cons field (.cons next rest))
                    (near.mono (fun _ equal =>
                      (congrArg (FieldList.openLayer base child (.cons field (.cons next rest)))
                        equal).symm))
                  exact FieldListLayerRelated.shift child field (.cons next rest) opened

end Related

theorem closeFieldListLayer_head (child : Nat → Ty) {kids other : List Nat}
    {others : List (List Nat)} (field next : Ty) (rest : FieldList others)
    (opened : field.denote base ×
      ((index : Fin kids.length) → (child (kids.get index)).denote base)) :
    FieldList.closeLayer base child
        (FieldList.cons (children := kids) field (FieldList.cons (children := other) next rest))
        ⟨⟨0, Nat.succ_pos _⟩, opened⟩ = Sum.inl (Ty.closePart base child kids field opened) :=
  rfl

theorem closeFieldListLayer_tail (child : Nat → Ty) {kids other : List Nat}
    {others : List (List Nat)} (field next : Ty) (rest : FieldList others)
    (ctor : Fin (other :: others).length)
    (opened : (FieldList.cons (children := other) next rest).fieldDenote base ctor.val ×
      ((index : Fin ((other :: others).get ctor).length) →
        (child (((other :: others).get ctor).get index)).denote base)) :
    FieldList.closeLayer base child
        (FieldList.cons (children := kids) field (FieldList.cons (children := other) next rest))
        ⟨⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩, opened⟩ =
      Sum.inr (FieldList.closeLayer base child (.cons next rest) ⟨ctor, opened⟩) :=
  rfl

namespace Related

theorem fieldList_closeLayer (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (fields : FieldList ctors) →
      {curve : selection.Carrier → FieldListLayer child fields} →
      {dual : FieldListLayer (fun s => Core.dualTy (child s)) (Core.dualFieldList fields)} →
      FieldListLayerRelated side child fields curve dual →
      Related side (Ty.sumOf (fields.parts child))
        (fun step => FieldList.closeLayer base child fields (curve step))
        (denoteCast (Core.dualTy_sumOf_parts child fields).symm
          (FieldList.closeLayer base (fun s => Core.dualTy (child s)) (Core.dualFieldList fields)
            dual)) := by
  intro ctors
  induction ctors with
  | nil =>
      intro fields _ _ related
      obtain ⟨ctor, _⟩ := related
      cases fields
      exact ctor.elim0
  | cons kidsSorts otherCtors ih =>
      intro fields curve dual related
      obtain ⟨ctor, field, kids, dualField, dualKids, near, rfl, fieldRelated, kidsRelated⟩ := related
      apply Related.congr_near _
        (near.mono (fun _ equal => (congrArg (FieldList.closeLayer base child fields) equal).symm))
      cases fields with
      | cons fieldTy rest =>
          cases rest with
          | nil =>
              cases ctor with
              | mk position bound =>
                  cases position with
                  | zero => exact closePart child _ fieldTy fieldRelated kidsRelated
                  | succ position => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
          | @cons nextSorts tailCtors next rest =>
              cases ctor with
              | mk position bound =>
                  cases position with
                  | zero =>
                      rw [closeFieldListLayer_head (fun s => Core.dualTy (child s))
                          (kids := kidsSorts) (other := nextSorts) (Core.dualTy fieldTy)
                          (Core.dualTy next) (Core.dualFieldList rest) (dualField, dualKids),
                        denoteCast_parts_inl child (kids := kidsSorts) (other := nextSorts) fieldTy
                          next rest]
                      exact ⟨_, NearZeroOn.of_forall (fun _ => rfl),
                        closePart child _ fieldTy fieldRelated kidsRelated⟩
                  | succ position =>
                      rw [closeFieldListLayer_tail (fun s => Core.dualTy (child s))
                          (kids := kidsSorts) (other := nextSorts) (Core.dualTy fieldTy)
                          (Core.dualTy next) (Core.dualFieldList rest)
                          ⟨position, Nat.lt_of_succ_lt_succ bound⟩ (dualField, dualKids),
                        denoteCast_parts_inr child (kids := kidsSorts) (other := nextSorts) fieldTy
                          next rest]
                      refine ⟨_, NearZeroOn.of_forall (fun _ => rfl), ?_⟩
                      exact ih (.cons next rest)
                        ⟨⟨position, Nat.lt_of_succ_lt_succ bound⟩, field, kids, dualField, dualKids,
                          NearZeroOn.of_forall (fun _ => rfl), rfl, fieldRelated, kidsRelated⟩

end Related

abbrev DataLayer (child : Nat → Ty) {children : Children} (fields : Fields children) (sort : Nat) :=
  Probability.Tree.Layer (Children.signature children)
    (fun sort ctor => fields.fieldDenote base sort ctor.val) (fun s => (child s).denote base) sort

def LayerRelated (side : Side) (child : Nat → Ty) {children : Children} (fields : Fields children)
    (sort : Nat) (curve : selection.Carrier → DataLayer child fields sort)
    (dual : DataLayer (fun s => Core.dualTy (child s)) (Core.dualFields fields) sort) : Prop :=
  ∃ (ctor : (Children.signature children).Ctor sort)
    (field : selection.Carrier → fields.fieldDenote base sort ctor.val)
    (kids : (index : Fin ((Children.signature children).arity sort ctor)) → selection.Carrier →
      (child ((Children.signature children).childSort sort ctor index)).denote base)
    (dualField : (Core.dualFields fields).fieldDenote base sort ctor.val)
    (dualKids : (index : Fin ((Children.signature children).arity sort ctor)) →
      (Core.dualTy (child ((Children.signature children).childSort sort ctor index))).denote base),
    AgreeNear side curve (fun step => ⟨ctor, field step, fun index => kids index step⟩) ∧
      dual = ⟨ctor, dualField, dualKids⟩ ∧
      RelatedFields side fields sort ctor.val field dualField ∧
      ∀ index, Related side _ (kids index) (dualKids index)

namespace Related

theorem openLayer (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (sort : Nat) →
      {curve : selection.Carrier → (fields.layerOver child sort).denote base} →
      {dual : ((Core.dualFields fields).layerOver (fun s => Core.dualTy (child s)) sort).denote
        base} →
      Related side (fields.layerOver child sort) curve
        (denoteCast (dualTy_layerOver child fields sort).symm dual) →
      LayerRelated side child fields sort
        (fun step => Fields.openLayer base child fields sort (curve step))
        (Fields.openLayer base (fun s => Core.dualTy (child s)) (Core.dualFields fields) sort
          dual) := by
  intro children
  induction children with
  | nil =>
      intro fields _ curve _ _
      cases fields
      exact (curve zero).1.elim0
  | cons _ _ ih =>
      intro fields sort _ _ related
      cases fields with
      | cons head tail =>
          cases sort with
          | zero => exact fieldList_openLayer child head related
          | succ sort => exact ih tail sort related

theorem closeLayer (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (sort : Nat) →
      {curve : selection.Carrier → DataLayer child fields sort} →
      {dual : DataLayer (fun s => Core.dualTy (child s)) (Core.dualFields fields) sort} →
      LayerRelated side child fields sort curve dual →
      Related side (fields.layerOver child sort)
        (fun step => Fields.closeLayer base child fields sort (curve step))
        (denoteCast (dualTy_layerOver child fields sort).symm
          (Fields.closeLayer base (fun s => Core.dualTy (child s)) (Core.dualFields fields) sort
            dual)) := by
  intro children
  induction children with
  | nil =>
      intro fields _ _ _ related
      obtain ⟨ctor, _⟩ := related
      cases fields
      exact ctor.elim0
  | cons _ _ ih =>
      intro fields sort _ _ related
      cases fields with
      | cons head tail =>
          cases sort with
          | zero => exact fieldList_closeLayer child head related
          | succ sort => exact ih tail sort related

end Related

private theorem near_fin :
    (count : Nat) →
      (fact : Fin count → selection.Carrier → Prop) →
      (∀ index, NearZeroOn side (fact index)) →
      NearZeroOn side (fun step => ∀ index, fact index step)
  | 0, _, _ => NearZeroOn.of_forall fun _ index => index.elim0
  | count + 1, fact, near =>
      ((near ⟨0, Nat.succ_pos _⟩).and
          (near_fin count (fun index => fact index.succ) (fun index => near index.succ))).mono
        fun _ both index => Fin.cases both.1 (fun index => both.2 index) index

namespace LayerRelated

theorem roll {children : Children} {fields : Fields children} {sort : Nat}
    {curve : selection.Carrier → DataLayer (.data children fields) fields sort}
    {dual : DataLayer (.data children (Core.dualFields fields)) (Core.dualFields fields) sort}
    (related : LayerRelated side (.data children fields) fields sort curve dual) :
    Related side (.data children fields sort) (fun step => Probability.Tree.roll (curve step))
      (Probability.Tree.roll dual) := by
  classical
  obtain ⟨ctor, field, kids, dualField, dualKids, near, rfl, fieldRelated, kidsRelated⟩ := related
  let trees := fun index => Classical.choose (kidsRelated index)
  have nearKids := near_fin ((Children.signature children).arity sort ctor)
    (fun index step => kids index step = Probability.Tree.mapFields (fun _ _ field => field step) (trees index))
    (fun index => (Classical.choose_spec (kidsRelated index)).1)
  refine ⟨Probability.Tree.node ctor field trees, ?_,
    .node ctor fieldRelated (fun index => (Classical.choose_spec (kidsRelated index)).2)⟩
  exact (near.and nearKids).mono fun step both => by
    change Probability.Tree.roll (curve step) = _
    rw [both.1]
    exact congrArg (Probability.Tree.node ctor (field step)) (funext both.2)

end LayerRelated

namespace Related

theorem roll {children : Children} (fields : Fields children) (sort : Nat)
    {curve : selection.Carrier → (Ty.layer children fields sort).denote base}
    {dual : (Core.dualTy (Ty.layer children fields sort)).denote base}
    (related : Related side (Ty.layer children fields sort) curve dual) :
    Related side (.data children fields sort)
      (fun step =>
        Probability.Tree.roll
          (Fields.openLayer base (.data children fields) fields sort (curve step)))
      (Probability.Tree.roll (Fields.openLayer base (.data children (Core.dualFields fields))
        (Core.dualFields fields) sort
        (denoteCast (Core.dualTy_layer children fields sort) dual))) := by
  apply LayerRelated.roll
  apply openLayer (.data children fields) fields sort
  simpa only [denoteCast_cancel, Ty.layer] using related

theorem unrollLayer {children : Children} (fields : Fields children) (sort : Nat)
    {curve : selection.Carrier → (Ty.data children fields sort).denote base}
    {dual : (Core.dualTy (.data children fields sort)).denote base}
    (related : Related side (.data children fields sort) curve dual) :
    LayerRelated side (.data children fields) fields sort
      (fun step => Probability.Tree.unroll (curve step)) (Probability.Tree.unroll dual) := by
  obtain ⟨curves, near, lifted⟩ := related
  cases lifted with
  | node ctor fieldRelated kidsRelated =>
      exact ⟨ctor, _, _, _, _, near.mono (fun _ equal => congrArg Probability.Tree.unroll equal),
        rfl, fieldRelated, fun index => ⟨_, NearZeroOn.of_forall (fun _ => rfl), kidsRelated index⟩⟩

theorem unroll {children : Children} (fields : Fields children) (sort : Nat)
    {curve : selection.Carrier → (Ty.data children fields sort).denote base}
    {dual : (Core.dualTy (.data children fields sort)).denote base}
    (related : Related side (.data children fields sort) curve dual) :
    Related side (Ty.layer children fields sort)
      (fun step =>
        Fields.closeLayer base (.data children fields) fields sort
          (Probability.Tree.unroll (curve step)))
      (denoteCast (Core.dualTy_layer children fields sort).symm
        (Fields.closeLayer base (.data children (Core.dualFields fields)) (Core.dualFields fields)
          sort (Probability.Tree.unroll dual))) :=
  closeLayer (.data children fields) fields sort (unrollLayer fields sort related)

theorem foldOver {children : Children} (fields : Fields children) (result : Nat → Ty)
    {algebra : selection.Carrier → (Fields.algebraOver result fields result).denote base}
    {dualAlgebra :
      (Fields.algebraOver (fun s => Core.dualTy (result s)) (Core.dualFields fields)
          (fun s => Core.dualTy (result s))).denote
        base}
    (algebraRelated : Related side (Fields.algebraOver result fields result) algebra
      (denoteCast (Core.dualTy_algebraOver result fields result).symm dualAlgebra))
    {sort : Nat} {curve : selection.Carrier → (Ty.data children fields sort).denote base}
    {dual : (Core.dualTy (.data children fields sort)).denote base}
    (related : Related side (.data children fields sort) curve dual) :
    Related side (result sort)
      (fun step =>
        Probability.Tree.fold
          (fun sort layer =>
            Fields.algebraAt base result fields result (algebra step) sort
              (Fields.closeLayer base result fields sort layer))
          (curve step))
      (Probability.Tree.fold
        (fun sort layer =>
          Fields.algebraAt base (fun s => Core.dualTy (result s)) (Core.dualFields fields)
            (fun s => Core.dualTy (result s)) dualAlgebra sort
            (Fields.closeLayer base (fun s => Core.dualTy (result s)) (Core.dualFields fields) sort
              layer))
        dual) := by
  obtain ⟨curves, near, lifted⟩ := related
  have folded : Related side (result sort)
      (fun step =>
        Probability.Tree.fold
          (fun sort layer =>
            Fields.algebraAt base result fields result (algebra step) sort
              (Fields.closeLayer base result fields sort layer))
          (Probability.Tree.mapFields (fun _ _ field => field step) curves))
      (Probability.Tree.fold
        (fun sort layer =>
          Fields.algebraAt base (fun s => Core.dualTy (result s)) (Core.dualFields fields)
            (fun s => Core.dualTy (result s)) dualAlgebra sort
            (Fields.closeLayer base (fun s => Core.dualTy (result s)) (Core.dualFields fields) sort
              layer))
        dual) := by
    clear near curve
    induction lifted with
    | node ctor fieldRelated kidsRelated induction =>
        exact algebraAt result fields result algebraRelated _
          (closeLayer result fields _
            ⟨ctor, _, _, _, _, NearZeroOn.of_forall (fun _ => rfl), rfl, fieldRelated, induction⟩)
  exact Related.congr_near _
    (near.mono (fun step equal =>
      (congrArg
        (Probability.Tree.fold (fun sort layer =>
          Fields.algebraAt base result fields result (algebra step) sort
            (Fields.closeLayer base result fields sort layer)))
        equal).symm))
    folded

end Related

theorem dualTy_algebraOver_cast {children : Children} (fields : Fields children)
    (result dualResult : Nat → Ty) (same : ∀ sort, Core.dualTy (result sort) = dualResult sort) :
    Core.dualTy (Fields.algebraOver result fields result) =
      Fields.algebraOver dualResult (Core.dualFields fields) dualResult :=
  (Core.dualTy_algebraOver result fields result).trans (congrArg
    (fun family => Fields.algebraOver family (Core.dualFields fields) family) (funext same))

namespace Related

theorem foldOver_cast {children : Children} (fields : Fields children)
    (result dualResult : Nat → Ty) (same : ∀ sort, Core.dualTy (result sort) = dualResult sort)
    {algebra : selection.Carrier → (Fields.algebraOver result fields result).denote base}
    {dualAlgebra : (Fields.algebraOver dualResult (Core.dualFields fields) dualResult).denote base}
    (algebraRelated : Related side (Fields.algebraOver result fields result) algebra
      (denoteCast (dualTy_algebraOver_cast fields result dualResult same).symm dualAlgebra))
    {sort : Nat} {curve : selection.Carrier → (Ty.data children fields sort).denote base}
    {dual : (Core.dualTy (.data children fields sort)).denote base}
    (related : Related side (.data children fields sort) curve dual) :
    Related side (result sort)
      (fun step =>
        Probability.Tree.fold
          (fun sort layer =>
            Fields.algebraAt base result fields result (algebra step) sort
              (Fields.closeLayer base result fields sort layer))
          (curve step))
      (denoteCast (same sort).symm
        (Probability.Tree.fold
          (fun sort layer =>
            Fields.algebraAt base dualResult (Core.dualFields fields) dualResult dualAlgebra sort
              (Fields.closeLayer base dualResult (Core.dualFields fields) sort layer))
          dual)) := by
  have families : (fun sort => Core.dualTy (result sort)) = dualResult := funext same
  cases families
  exact foldOver fields result algebraRelated related

end Related

namespace Related

theorem list_decode {element : Ty} {curve : selection.Carrier → (Ty.list element).denote base}
    {dual : (Core.dualTy (Ty.list element)).denote base}
    (related : Related side (Ty.list element) curve dual) :
    RelatedList side (Related side element)
      (fun step => Surface.Derived.ListLaw.denoteDecode base element (curve step))
      (Surface.Derived.ListLaw.denoteDecode base (Core.dualTy element) dual) := by
  obtain ⟨curves, near, lifted⟩ := related
  have decoded : ∀ {sort : Nat}
      {curves : Probability.Tree Syntax.List.Schema.signature
        (fun sort ctor =>
          selection.Carrier →
            (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val)
        sort}
      {dual : Probability.Tree Syntax.List.Schema.signature
        (fun sort ctor =>
          (Syntax.List.Declaration.fields (Core.dualTy element)).fieldDenote base sort ctor.val)
        sort},
      Probability.Tree.Lift
          (fun sort (ctor : Syntax.List.Schema.signature.Ctor sort) =>
            RelatedFields side (Syntax.List.Declaration.fields element) sort ctor.val)
          curves dual →
        RelatedList side (Related side element)
          (fun step =>
            Probability.Tree.fold (Surface.Derived.ListLaw.denoteDecodeAlgebra base element)
              (Probability.Tree.mapFields (fun _ _ field => field step) curves))
          (Probability.Tree.fold
            (Surface.Derived.ListLaw.denoteDecodeAlgebra base (Core.dualTy element)) dual) := by
    intro sort curves dual lifted
    induction lifted with
    | @node sort ctor field image children images fieldRelated kidsRelated induction =>
        cases sort with
        | succ sort => exact ctor.elim0
        | zero =>
            rcases ctor with ⟨ctor, bound⟩
            cases ctor with
            | zero => exact NearZeroOn.of_forall (side := side) fun _ => rfl
            | succ ctor =>
                cases ctor with
                | zero =>
                    exact ⟨field, _, NearZeroOn.of_forall (fun _ => rfl), fieldRelated,
                      induction ⟨0, Nat.zero_lt_succ 0⟩⟩
                | succ ctor =>
                    change ctor + 2 < 2 at bound
                    omega
  have result := decoded lifted
  exact RelatedList.congr_near
    (near.mono fun _ equal =>
      (congrArg (Surface.Derived.ListLaw.denoteDecode base element) equal).symm)
    result

end Related

theorem dualCast_pure_inv {context : Ctx} {ty other : Ty} {same : ty = other} {value : context ⊢ ty}
    (pure : Pure (Core.dualCast same value)) : Pure value := by
  cases same
  exact pure

theorem dualCast_eval {context : Ctx} {ty other : Ty} (same : ty = other) (value : context ⊢ ty)
    (pure : Pure (Core.dualCast same value)) (environment : Env base context) :
    (Core.dualCast same value).eval base pure environment =
      denoteCast same (value.eval base (dualCast_pure_inv pure) environment) := by
  cases same
  rfl

namespace Case

variable {context : Ctx} {curve : selection.Carrier → Env base context}
  {dual : Env base (Core.dualCtx context)}

theorem roll {children : Children} {fields : Fields children} {sort : Nat}
    (child : context ⊢ Ty.layer children fields sort) (pure : Pure (Phrase.roll child))
    (childRelated : ValueRelated side child (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.roll child) pure curve dual := by
  have related := Related.roll fields sort childRelated
  simpa only [ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval,
    dualCast_eval] using related

theorem unroll {children : Children} {fields : Fields children} {sort : Nat} {layer : Ty}
    (child : context ⊢ Ty.data children fields sort)
    (same : PLift (Ty.layer children fields sort = layer)) (pure : Pure (Phrase.unroll child same))
    (childRelated : ValueRelated side child (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.unroll child same) pure curve dual := by
  rcases same with ⟨same⟩
  cases same
  have related := Related.unroll fields sort childRelated
  simpa only [ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval, denoteCast] using related

theorem fold {children : Children} {fields : Fields children} {results : List Ty} {sort : Nat}
    {result : Ty} (algebra : context ⊢ Ty.algebra fields results)
    (tree : context ⊢ Ty.data children fields sort)
    (same : PLift (results.getD sort .unit = result)) (pure : Pure (Phrase.fold algebra tree same))
    (algebraRelated : ValueRelated side algebra (Pure.left (Pure.right pure)) curve dual)
    (treeRelated : ValueRelated side tree (Pure.right (Pure.right pure)) curve dual) :
    ValueRelated side (Phrase.fold algebra tree same) pure curve dual := by
  rcases same with ⟨same⟩
  cases same
  have related := Related.foldOver_cast fields (fun s => results.getD s .unit)
    (fun s => (results.map Core.dualTy).getD s .unit) (Core.dualTy_getD results)
    (algebra := fun step => algebra.eval base (Pure.left (Pure.right pure)) (curve step))
    (dualAlgebra := denoteCast (Core.dualTy_algebra fields results)
      ((Core.dualValue algebra).eval base (Core.dualValue_pure (Pure.left (Pure.right pure))) dual))
    (by simpa only [denoteCast_cancel, ValueRelated, Ty.algebra] using algebraRelated) treeRelated
  simpa only [ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval, dualCast_eval,
    denoteCast] using related

end Case

end

end RePPL.Inference.ADEV.Dual.Relation
