module

public import RePPL.Ch.Exact.Check.Certificate
public import Probability.Tree.Map
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Syntax
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Syntax
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Finite.Cert

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.decorate {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) {sort : Nat}
    (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base) :
    Exact.Check.Certificate.Cert (.data children fields sort) →
      Probability.Tree (Syntax.Type.Children.signature children)
        (fun sort ctor =>
          fields.fieldDenote Exact.Core.base sort ctor.val × fields.cert sort ctor.val)
        sort :=
  Probability.Tree.fold
    (Result := fun sort =>
      Exact.Check.Certificate.Cert (.data children fields sort) →
        Probability.Tree (Syntax.Type.Children.signature children)
          (fun sort ctor =>
            fields.fieldDenote Exact.Core.base sort ctor.val × fields.cert sort ctor.val)
          sort)
    (fun sort layer cert =>
      .node layer.1 (layer.2.1, cert [] sort layer.1.val)
        (fun index => layer.2.2 index (Exact.Check.Certificate.Cert.child cert index.val _)))
    tree

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.decorate_roll {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (field : fields.fieldDenote Exact.Core.base sort ctor.val)
    (children : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
      (Syntax.Type.Ty.data _ fields
          ((Syntax.Type.Children.signature _).childSort sort ctor index)).denote
        Exact.Core.base)
    (layerCert : Exact.Check.Certificate.Cert (Syntax.Type.Ty.layer _ fields sort)) :
    Exact.Check.Certificate.Cert.decorate fields (.node ctor field children)
        (Exact.Check.Certificate.Cert.roll fields sort ctor layerCert) =
      .node ctor (field, (fields.openCert (.data _ fields) sort ctor layerCert).1) (fun index =>
        Exact.Check.Certificate.Cert.decorate fields (children index)
          ((fields.openCert (.data _ fields) sort ctor layerCert).2 index)) := by
  change Probability.Tree.node ctor
      (field, Exact.Check.Certificate.Cert.roll fields sort ctor layerCert [] sort ctor.val)
      (fun index => Exact.Check.Certificate.Cert.decorate fields (children index)
        (Exact.Check.Certificate.Cert.child (Exact.Check.Certificate.Cert.roll fields sort ctor layerCert) index.val _)) = _
  rw [Exact.Check.Certificate.Cert.roll_root]
  congr 1
  funext index
  rw [Exact.Check.Certificate.Cert.roll_child]

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeFull {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children)
    (full : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Bool)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base) :
    Exact.Check.Certificate.Cert (.data children fields sort) → Bool :=
  Probability.Tree.fold
    (Result := fun sort => Exact.Check.Certificate.Cert (.data children fields sort) → Bool)
    (fun sort layer cert =>
      full sort layer.1 layer.2.1 (cert [] sort layer.1.val) &&
        (List.ofFn fun index =>
            layer.2.2 index (Exact.Check.Certificate.Cert.child cert index.val _)).all
          id)
    tree

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeRepresents {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children)
    (Image : (sort : Nat) → (Syntax.Type.Children.signature children).Ctor sort → Type)
    (relation : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Image sort ctor →
      Prop)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (image : Probability.Tree (Syntax.Type.Children.signature children) Image sort) : Prop :=
  Probability.Tree.Lift (fun sort ctor field image => relation sort ctor field.1 field.2 image)
    (Exact.Check.Certificate.Cert.decorate fields tree cert) image

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeAll {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children)
    (holds : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Prop)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base) :
    Exact.Check.Certificate.Cert (.data children fields sort) → Prop :=
  Probability.Tree.fold
    (Result := fun sort => Exact.Check.Certificate.Cert (.data children fields sort) → Prop)
    (fun sort layer cert =>
      holds sort layer.1 layer.2.1 (cert [] sort layer.1.val) ∧
        ∀ index, layer.2.2 index (Exact.Check.Certificate.Cert.child cert index.val _))
    tree

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeFull_iff_all
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (full : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Bool)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort)) :
    Exact.Check.Certificate.Cert.treeFull fields full tree cert = true ↔
      Exact.Check.Certificate.Cert.treeAll fields
        (fun sort ctor value cert => full sort ctor value cert = true) tree cert := by
  induction tree with
  | node ctor field children induction =>
      simp only [Exact.Check.Certificate.Cert.treeFull, Exact.Check.Certificate.Cert.treeAll,
        Probability.Tree.fold, Bool.and_eq_true]
      constructor
      · intro ⟨root, rest⟩
        refine ⟨root, fun index => (induction index _).mp ?_⟩
        exact List.all_eq_true.mp rest _ (List.mem_ofFn.mpr ⟨index, rfl⟩)
      · intro ⟨root, rest⟩
        refine ⟨root, List.all_eq_true.mpr ?_⟩
        intro value member
        obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
        exact (induction index _).mpr (rest index)

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeRepresents_replace
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (Image : (sort : Nat) → (Syntax.Type.Children.signature children).Ctor sort → Type)
    (relation : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Image sort ctor →
      Prop)
    (holds : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Prop)
    (replacement : (sort ctor : Nat) → fields.cert sort ctor)
    (transfer : ∀ sort ctor value cert image,
      holds sort ctor value cert →
        relation sort ctor value cert image →
        relation sort ctor value (replacement sort ctor.val) image)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (image : Probability.Tree (Syntax.Type.Children.signature children) Image sort)
    (every : Exact.Check.Certificate.Cert.treeAll fields holds tree cert)
    (represented : Exact.Check.Certificate.Cert.treeRepresents fields Image relation tree cert
      image) :
    Exact.Check.Certificate.Cert.treeRepresents fields Image relation tree (fun _ => replacement)
      image := by
  induction tree with
  | node ctor field children induction =>
      change Probability.Tree.Lift _ (.node ctor (field, cert [] _ ctor.val)
        (fun index => Exact.Check.Certificate.Cert.decorate fields (children index) (Exact.Check.Certificate.Cert.child cert index.val _))) image at represented
      cases represented with
      | node _ root rest =>
          change Probability.Tree.Lift _ (.node ctor (field, replacement _ ctor.val)
            (fun index => Exact.Check.Certificate.Cert.decorate fields (children index) (fun _ => replacement))) _
          exact .node ctor (transfer _ ctor field _ _ every.1 root)
            (fun index => induction index _ _ (every.2 index) (rest index))

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeAll_of_fields
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (holds : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Prop)
    (every : ∀ sort ctor value cert, holds sort ctor value cert) {sort : Nat}
    (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort)) :
    Exact.Check.Certificate.Cert.treeAll fields holds tree cert := by
  induction tree with
  | node ctor field children induction =>
      exact ⟨every _ ctor field _, fun index => induction index _⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeAll_uniform
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (holds : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Prop)
    (replacement : (sort ctor : Nat) → fields.cert sort ctor)
    (every : ∀ sort ctor value, holds sort ctor value (replacement sort ctor.val)) {sort : Nat}
    (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base) :
    Exact.Check.Certificate.Cert.treeAll fields holds tree (fun _ => replacement) := by
  induction tree with
  | node ctor field children induction => exact ⟨every _ ctor field, fun index => induction index⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeRepresents_cert_irrelevant
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (Image : (sort : Nat) → (Syntax.Type.Children.signature children).Ctor sort → Type)
    (relation : (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Exact.Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Image sort ctor →
      Prop)
    (transfer : ∀ sort ctor value cert other image,
      relation sort ctor value cert image → relation sort ctor value other image)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert other : Exact.Check.Certificate.Cert (.data children fields sort))
    (image : Probability.Tree (Syntax.Type.Children.signature children) Image sort)
    (represented : Exact.Check.Certificate.Cert.treeRepresents fields Image relation tree cert
      image) :
    Exact.Check.Certificate.Cert.treeRepresents fields Image relation tree other image := by
  induction tree with
  | node ctor field children induction =>
      change Probability.Tree.Lift _ (.node ctor (field, cert [] _ ctor.val)
        (fun index => Exact.Check.Certificate.Cert.decorate fields (children index) (Exact.Check.Certificate.Cert.child cert index.val _))) image at represented
      cases represented with
      | node _ root rest =>
          exact .node ctor (transfer _ ctor field _ _ _ root)
            (fun index => induction index _ _ _ (rest index))

end RePPL.Ch.Finite.Cert

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
