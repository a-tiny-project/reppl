module

public import RePPL.Ch.Exact.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Check.Certificate

section

structure Spec where
  carrier : Type
  default : carrier
  trusted : carrier

namespace Spec

def trivial : Spec := ⟨Unit, (), ()⟩

def pair (left right : Spec) : Spec :=
  ⟨left.carrier × right.carrier, (left.default, right.default), (left.trusted, right.trusted)⟩

def arrow (argument : Syntax.Type.Ty) (source target : Spec) : Spec :=
  ⟨argument.denote Core.base → source.carrier → Option target.carrier, fun _ _ => none,
    fun _ _ => some target.trusted⟩

def tensor (shape : Syntax.Type.Shape) (element : Spec) : Spec :=
  ⟨Syntax.Type.Shape.Index shape → element.carrier, fun _ => element.default,
    fun _ => element.trusted⟩

def data (fields : Nat → Nat → Spec) : Spec :=
  ⟨(path : List Nat) → (sort ctor : Nat) → (fields sort ctor).carrier,
    fun _ sort ctor => (fields sort ctor).default, fun _ sort ctor => (fields sort ctor).trusted⟩

end Spec

def algebra :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => Spec) (fun _ => Nat → Nat → Spec)
      (fun _ => Nat → Spec) where
  unit := .trivial
  bool := .trivial
  atom := .trivial
  nat := .trivial
  real := fun _ => .trivial
  index := fun _ => .trivial
  product := fun _ _ => Spec.pair
  sum := fun _ _ => Spec.pair
  arrow := fun argument _ => Spec.arrow argument
  tensor := fun shape _ => Spec.tensor shape
  thunk := fun _ _ _ => .trivial
  data := fun _ _ _ => Spec.data
  fieldsNil := fun _ _ => .trivial
  fieldsCons := fun _ _ head tail sort ctor =>
    match sort with
    | 0 => head ctor
    | sort + 1 => tail sort ctor
  listNil := fun _ => .trivial
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field
    | ctor + 1 => tail ctor

def spec (ty : Syntax.Type.Ty) : Spec := Syntax.Type.Fold.TyFold.walk algebra ty

def fields {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) :
    Nat → Nat → Spec :=
  Syntax.Type.Fold.TyFold.walkFields algebra fields

def fieldList {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) : Nat → Spec :=
  Syntax.Type.Fold.TyFold.walkList algebra fields

run_meta Syntax.Type.FoldStep.addTyFoldUnfolding ``spec ``fields ``fieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

end

@[implicit_reducible] def Cert (ty : Syntax.Type.Ty) : Type := (Certificate.spec ty).carrier

@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Type.Fields.cert {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort ctor : Nat) : Type :=
  (Certificate.fields fields sort ctor).carrier

@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Type.FieldList.cert {ctors : List (List Nat)}
    (fields : Syntax.Type.FieldList ctors) (ctor : Nat) : Type :=
  (Certificate.fieldList fields ctor).carrier

namespace Cert

def default (ty : Syntax.Type.Ty) : Cert ty := (Certificate.spec ty).default

def trusted (ty : Syntax.Type.Ty) : Cert ty := (Certificate.spec ty).trusted

def child {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    (cert : Cert (.data children fields sort)) (index : Nat) (childSort : Nat) :
    Cert (.data children fields childSort) :=
  fun path => cert (index :: path)

def childrenAt (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      Cert (Syntax.Type.Ty.children child head rest) →
      (index : Fin (head :: rest).length) →
      Cert (child ((head :: rest).get index))
  | _, [], cert, ⟨0, _⟩ => cert
  | _, [], _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, cert, ⟨0, _⟩ => cert.1
  | _, next :: rest, cert, ⟨position + 1, bound⟩ =>
      childrenAt child next rest cert.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩

def childrenOf (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      ((index : Fin (head :: rest).length) → Cert (child ((head :: rest).get index))) →
      Cert (Syntax.Type.Ty.children child head rest)
  | _, [], certs => certs ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, certs =>
      (certs ⟨0, Nat.succ_pos _⟩,
        childrenOf child next rest fun index => certs ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)

def openPart (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      Cert (Syntax.Type.Ty.part child kids field) →
      Cert field × ((index : Fin kids.length) → Cert (child (kids.get index)))
  | [], _, cert => (cert, fun index => index.elim0)
  | head :: rest, _, cert => (cert.1, childrenAt child head rest cert.2)

def closePart (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      (Cert field × ((index : Fin kids.length) → Cert (child (kids.get index)))) →
      Cert (Syntax.Type.Ty.part child kids field)
  | [], _, opened => opened.1
  | head :: rest, _, opened => (opened.1, childrenOf child head rest opened.2)

theorem childrenAt_childrenOf (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (certs : (index : Fin (head :: rest).length) → Cert (child ((head :: rest).get index))) →
      (index : Fin (head :: rest).length) →
      childrenAt child head rest (childrenOf child head rest certs) index = certs index
  | _, [], _, ⟨0, _⟩ => rfl
  | _, [], _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, ⟨0, _⟩ => rfl
  | _, next :: rest, certs, ⟨position + 1, bound⟩ =>
      childrenAt_childrenOf child next rest
        (fun index => certs ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem openPart_closePart (child : Nat → Syntax.Type.Ty) (kids : List Nat) (field : Syntax.Type.Ty)
    (opened : Cert field × ((index : Fin kids.length) → Cert (child (kids.get index)))) :
    openPart child kids field (closePart child kids field opened) = opened := by
  cases kids with
  | nil =>
      apply Prod.ext
      · rfl
      funext index
      exact index.elim0
  | cons head rest =>
      apply Prod.ext
      · rfl
      funext index
      exact childrenAt_childrenOf child head rest opened.2 index

end Cert

end RePPL.Ch.Exact.Check.Certificate

namespace RePPL.Ch.Exact.Check.Certificate.LayerCertificate

structure Iso (closed opened : Type) where
  unpack : closed → opened
  pack : opened → closed
  unpack_pack : ∀ value, unpack (pack value) = value

def part (child : Nat → Syntax.Type.Ty) (kids : List Nat) (field : Syntax.Type.Ty) :
    Iso (Cert (Syntax.Type.Ty.part child kids field))
      (Cert field × ((index : Fin kids.length) → Cert (child (kids.get index)))) :=
  ⟨Cert.openPart child kids field, Cert.closePart child kids field,
    Cert.openPart_closePart child kids field⟩

def algebra :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun _ => Unit)
      (fun {children} fields =>
        (child : Nat → Syntax.Type.Ty) →
          (sort : Nat) →
          (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
          Iso (Cert (fields.layerOver child sort))
            (fields.cert sort ctor.val ×
              ((index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
                Cert
                  (child ((Syntax.Type.Children.signature children).childSort sort ctor index)))))
      (fun {ctors} fields =>
        (child : Nat → Syntax.Type.Ty) →
          (ctor : Fin ctors.length) →
          Iso (Cert (Syntax.Type.Ty.sumOf (fields.parts child)))
            (fields.cert ctor.val ×
              ((index : Fin (ctors.get ctor).length) →
                Cert (child ((ctors.get ctor).get index))))) where
  unit := ()
  bool := ()
  atom := ()
  nat := ()
  real := fun _ => ()
  index := fun _ => ()
  product := fun _ _ _ _ => ()
  sum := fun _ _ _ _ => ()
  arrow := fun _ _ _ _ => ()
  tensor := fun _ _ _ => ()
  thunk := fun _ _ _ => ()
  data := fun _ _ _ _ => ()
  fieldsNil := fun _ _ ctor => ctor.elim0
  fieldsCons := fun _ _ head tail child sort => by
    cases sort with
    | zero => exact head () child
    | succ sort => exact tail () child sort
  listNil := fun _ ctor => ctor.elim0
  listCons := fun {kids _} field tail _ rest child ctor => by
    cases tail with
    | nil =>
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact part child kids field
        | succ ctor => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
    | cons next tail =>
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero =>
            exact ⟨fun cert => (part child kids field).unpack cert.1,
              fun opened =>
                ((part child kids field).pack opened,
                  Cert.default
                    (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next tail).parts child))),
              (part child kids field).unpack_pack⟩
        | succ ctor =>
            exact ⟨fun cert => (rest () child ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩).unpack cert.2,
              fun opened =>
                (Cert.default (Syntax.Type.Ty.part child kids field),
                  (rest () child ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩).pack opened),
              (rest () child ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩).unpack_pack⟩

def fields {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) :=
  Syntax.Type.Fold.TyFold.Lazy.walkFields algebra fields

def list {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) :=
  Syntax.Type.Fold.TyFold.Lazy.walkList algebra fields

end RePPL.Ch.Exact.Check.Certificate.LayerCertificate

namespace RePPL.Ch.FieldList

open RePPL.Ch.Exact.Check.Certificate

def _root_.RePPL.Ch.Syntax.Type.FieldList.openCert (child : Nat → Syntax.Type.Ty)
    {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) (ctor : Fin ctors.length) :
    Cert (Syntax.Type.Ty.sumOf (fields.parts child)) →
      fields.cert ctor.val ×
        ((index : Fin (ctors.get ctor).length) → Cert (child ((ctors.get ctor).get index))) :=
  (LayerCertificate.list fields child ctor).unpack

def _root_.RePPL.Ch.Syntax.Type.FieldList.closeCert (child : Nat → Syntax.Type.Ty)
    {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) (ctor : Fin ctors.length) :
    (fields.cert ctor.val ×
        ((index : Fin (ctors.get ctor).length) → Cert (child ((ctors.get ctor).get index)))) →
      Cert (Syntax.Type.Ty.sumOf (fields.parts child)) :=
  (LayerCertificate.list fields child ctor).pack

theorem _root_.RePPL.Ch.Syntax.Type.FieldList.openCert_closeCert (child : Nat → Syntax.Type.Ty)
    {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) (ctor : Fin ctors.length)
    (opened : fields.cert ctor.val ×
      ((index : Fin (ctors.get ctor).length) → Cert (child ((ctors.get ctor).get index)))) :
    fields.openCert child ctor (fields.closeCert child ctor opened) = opened :=
  (LayerCertificate.list fields child ctor).unpack_pack opened

end RePPL.Ch.FieldList

namespace RePPL.Ch.Fields

open RePPL.Ch.Exact.Check.Certificate

def _root_.RePPL.Ch.Syntax.Type.Fields.openCert (child : Nat → Syntax.Type.Ty)
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort) :
    Cert (fields.layerOver child sort) →
      fields.cert sort ctor.val ×
        ((index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
          Cert (child ((Syntax.Type.Children.signature children).childSort sort ctor index))) :=
  (LayerCertificate.fields fields child sort ctor).unpack

def _root_.RePPL.Ch.Syntax.Type.Fields.closeCert (child : Nat → Syntax.Type.Ty)
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort) :
    (fields.cert sort ctor.val ×
        ((index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
          Cert (child ((Syntax.Type.Children.signature children).childSort sort ctor index)))) →
      Cert (fields.layerOver child sort) :=
  (LayerCertificate.fields fields child sort ctor).pack

theorem _root_.RePPL.Ch.Syntax.Type.Fields.openCert_closeCert (child : Nat → Syntax.Type.Ty)
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (opened : fields.cert sort ctor.val ×
      ((index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        Cert (child ((Syntax.Type.Children.signature children).childSort sort ctor index)))) :
    fields.openCert child sort ctor (fields.closeCert child sort ctor opened) = opened :=
  (LayerCertificate.fields fields child sort ctor).unpack_pack opened

end RePPL.Ch.Fields

namespace RePPL.Ch.Exact.Check.Certificate

namespace Cert

def roll {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (layerCert : Cert (Syntax.Type.Ty.layer children fields sort)) :
    Cert (.data children fields sort) :=
  let opened := fields.openCert (.data children fields) sort ctor layerCert
  fun path requestedSort requestedCtor =>
    match path with
    | [] =>
        if sameSort : requestedSort = sort then
          if sameCtor : requestedCtor = ctor.val then
            (by cases sameSort; cases sameCtor; exact opened.1)
          else (Certificate.fields fields requestedSort requestedCtor).default
        else (Certificate.fields fields requestedSort requestedCtor).default
    | index :: rest =>
        if bound : index < (Syntax.Type.Children.signature children).arity sort ctor then
          opened.2 ⟨index, bound⟩ rest requestedSort requestedCtor
        else (Certificate.fields fields requestedSort requestedCtor).default

def unroll {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (cert : Cert (.data children fields sort)) : Cert (Syntax.Type.Ty.layer children fields sort) :=
  fields.closeCert (.data children fields) sort ctor
    (cert [] sort ctor.val, fun index => Cert.child cert index.val _)

theorem roll_root {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (sort : Nat) (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (layerCert : Cert (Syntax.Type.Ty.layer children fields sort)) :
    Cert.roll fields sort ctor layerCert [] sort ctor.val =
      (fields.openCert (.data children fields) sort ctor layerCert).1 := by
  simp [Cert.roll]

theorem roll_child {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (sort : Nat) (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (layerCert : Cert (Syntax.Type.Ty.layer children fields sort))
    (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) :
    Cert.child (Cert.roll fields sort ctor layerCert) index.val
        ((Syntax.Type.Children.signature children).childSort sort ctor index) =
      (fields.openCert (.data children fields) sort ctor layerCert).2 index := by
  funext path requestedSort requestedCtor
  simp only [Cert.child, Cert.roll, dite_eq_left index.isLt]

end Cert

end RePPL.Ch.Exact.Check.Certificate
