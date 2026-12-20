module

public import RePPL.Ch.Exact.Representation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Data

abbrev RepresentsDecoratedFields {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (field : fields.fieldDenote Core.base sort ctor.val × fields.cert sort ctor.val)
    (image : fields.fieldDenote Carrier.Base.base sort ctor.val) : Prop :=
  RepresentsFields fields sort ctor.val field.1 field.2 image

namespace Cert

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.child_trusted {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort index childSort : Nat) :
    Check.Certificate.Cert.child (Check.Certificate.Cert.trusted (.data children fields sort)) index
        childSort = Check.Certificate.Cert.trusted (.data children fields childSort) :=
  rfl

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.childrenAt_trusted
    (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (index : Fin (head :: rest).length) →
      Check.Certificate.Cert.childrenAt child head rest
          (Check.Certificate.Cert.trusted (Syntax.Type.Ty.children child head rest)) index =
        Check.Certificate.Cert.trusted (child ((head :: rest).get index))
  | _, [], ⟨0, _⟩ => rfl
  | _, [], ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, ⟨0, _⟩ => rfl
  | _, next :: rest, ⟨position + 1, bound⟩ =>
      childrenAt_trusted child next rest ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.openPart_trusted (child : Nat → Syntax.Type.Ty)
    (kids : List Nat) (field : Syntax.Type.Ty) :
    Check.Certificate.Cert.openPart child kids field
        (Check.Certificate.Cert.trusted (Syntax.Type.Ty.part child kids field)) =
      (Check.Certificate.Cert.trusted field,
        fun index => Check.Certificate.Cert.trusted (child (kids.get index))) := by
  cases kids with
  | nil =>
      apply Prod.ext
      · rfl
      · funext index; exact index.elim0
  | cons head rest =>
      apply Prod.ext
      · rfl
      funext index
      exact Check.Certificate.Cert.childrenAt_trusted child head rest index

private def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.openTrustedAlgebra
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        ∀ (sort : Nat) (ctor : (Syntax.Type.Children.signature children).Ctor sort),
          fields.openCert child sort ctor
              (Check.Certificate.Cert.trusted (fields.layerOver child sort)) =
            ((Check.Certificate.fields fields sort ctor.val).trusted,
              fun index =>
                Check.Certificate.Cert.trusted
                  (child ((Syntax.Type.Children.signature children).childSort sort ctor index))))
      (fun {ctors} fields =>
        ∀ (ctor : Fin ctors.length),
          fields.openCert child ctor
              (Check.Certificate.Cert.trusted (Syntax.Type.Ty.sumOf (fields.parts child))) =
            ((Check.Certificate.fieldList fields ctor.val).trusted,
              fun index =>
                Check.Certificate.Cert.trusted (child ((ctors.get ctor).get index)))) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ ctor => ctor.elim0
  fieldsCons := fun _ _ head tail sort => by
    cases sort with
    | zero => exact head
    | succ sort => exact tail sort
  listNil := fun ctor => ctor.elim0
  listCons := fun {kids _} field tail _ rest ctor => by
    cases tail with
    | nil =>
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact Check.Certificate.Cert.openPart_trusted child kids field
        | succ ctor => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
    | cons next tail =>
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact Check.Certificate.Cert.openPart_trusted child kids field
        | succ ctor => exact rest ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.openLayer_trusted
    (child : Nat → Syntax.Type.Ty) {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (ctor : (Syntax.Type.Children.signature children).Ctor sort) :
    fields.openCert child sort ctor (Check.Certificate.Cert.trusted (fields.layerOver child sort)) =
      ((Check.Certificate.fields fields sort ctor.val).trusted,
        fun index =>
          Check.Certificate.Cert.trusted
            (child ((Syntax.Type.Children.signature children).childSort sort ctor index))) :=
  Syntax.Type.Fold.TyFold.walkFields (Check.Certificate.Cert.openTrustedAlgebra child) fields sort
    ctor

end Cert

theorem childrenAt_represents (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (value : (Syntax.Type.Ty.children child head rest).denote Core.base) →
      (cert : Check.Certificate.Cert (Syntax.Type.Ty.children child head rest)) →
      (image : (Syntax.Type.Ty.children child head rest).denote Carrier.Base.base) →
      Represents (Syntax.Type.Ty.children child head rest) value cert image →
      (index : Fin (head :: rest).length) →
      Represents _ (Syntax.Type.Ty.childrenAt Core.base child head rest value index)
        (Check.Certificate.Cert.childrenAt child head rest cert index)
        (Syntax.Type.Ty.childrenAt Carrier.Base.base child head rest image index)
  | _, [], _, _, _, represented, ⟨0, _⟩ => represented
  | _, [], _, _, _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, _, _, represented, ⟨0, _⟩ => represented.1
  | _, next :: rest, value, cert, image, represented, ⟨position + 1, bound⟩ =>
      childrenAt_represents child next rest value.2 cert.2 image.2 represented.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem childrenOf_represents (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (values : (index : Fin (head :: rest).length) →
        (child ((head :: rest).get index)).denote Core.base) →
      (cert : Check.Certificate.Cert (Syntax.Type.Ty.children child head rest)) →
      (images : (index : Fin (head :: rest).length) →
        (child ((head :: rest).get index)).denote Carrier.Base.base) →
      (∀ index,
        Represents _ (values index) (Check.Certificate.Cert.childrenAt child head rest cert index)
          (images index)) →
      Represents (Syntax.Type.Ty.children child head rest)
        (Syntax.Type.Ty.childrenOf Core.base child head rest values) cert
        (Syntax.Type.Ty.childrenOf Carrier.Base.base child head rest images)
  | _, [], _values, _cert, _images, represented => represented ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, _values, cert, _images, represented =>
      ⟨represented ⟨0, Nat.succ_pos _⟩,
        childrenOf_represents child next rest _ cert.2 _ fun index =>
          represented ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩⟩

theorem openPart_represents (child : Nat → Syntax.Type.Ty) (kids : List Nat)
    (field : Syntax.Type.Ty) (value : (Syntax.Type.Ty.part child kids field).denote Core.base)
    (cert : Check.Certificate.Cert (Syntax.Type.Ty.part child kids field))
    (image : (Syntax.Type.Ty.part child kids field).denote Carrier.Base.base)
    (represented : Represents (Syntax.Type.Ty.part child kids field) value cert image) :
    Represents field (Syntax.Type.Ty.openPart Core.base child kids field value).1
        (Check.Certificate.Cert.openPart child kids field cert).1
        (Syntax.Type.Ty.openPart Carrier.Base.base child kids field image).1 ∧
      ∀ index,
        Represents _ ((Syntax.Type.Ty.openPart Core.base child kids field value).2 index)
          ((Check.Certificate.Cert.openPart child kids field cert).2 index)
          ((Syntax.Type.Ty.openPart Carrier.Base.base child kids field image).2 index) := by
  cases kids with
  | nil => exact ⟨represented, fun index => index.elim0⟩
  | cons head rest =>
      exact ⟨represented.1, childrenAt_represents child head rest _ _ _ represented.2⟩

theorem closePart_represents (child : Nat → Syntax.Type.Ty) (kids : List Nat)
    (field : Syntax.Type.Ty) (value : field.denote Core.base)
    (cert : Check.Certificate.Cert (Syntax.Type.Ty.part child kids field))
    (image : field.denote Carrier.Base.base)
    (values : (index : Fin kids.length) → (child (kids.get index)).denote Core.base)
    (images : (index : Fin kids.length) → (child (kids.get index)).denote Carrier.Base.base)
    (represented : Represents field value (Check.Certificate.Cert.openPart child kids field cert).1
      image)
    (kidsRepresented : ∀ index,
      Represents _ (values index) ((Check.Certificate.Cert.openPart child kids field cert).2 index)
        (images index)) :
    Represents (Syntax.Type.Ty.part child kids field)
      (Syntax.Type.Ty.closePart Core.base child kids field (value, values)) cert
      (Syntax.Type.Ty.closePart Carrier.Base.base child kids field (image, images)) := by
  cases kids with
  | nil => exact represented
  | cons head rest =>
      exact ⟨represented,
        childrenOf_represents child head rest values cert.2 images kidsRepresented⟩

inductive FieldList.LayerRepresents (child : Nat → Syntax.Type.Ty) {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) :
    (Σ ctor : Fin ctors.length, fields.fieldDenote Core.base ctor.val ×
      ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Core.base)) →
    Check.Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child)) →
    (Σ ctor : Fin ctors.length, fields.fieldDenote Carrier.Base.base ctor.val ×
      ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Carrier.Base.base)) → Prop
  | mk (ctor : Fin ctors.length) {field : fields.fieldDenote Core.base ctor.val}
      {image : fields.fieldDenote Carrier.Base.base ctor.val}
      {kids : (index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Core.base}
      {images : (index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Carrier.Base.base}
      (cert : Check.Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child))) :
      RepresentsFieldList fields ctor.val field (fields.openCert child ctor cert).1 image →
      (∀ index, Represents _ (kids index) ((fields.openCert child ctor cert).2 index) (images index)) →
      LayerRepresents child fields ⟨ctor, field, kids⟩ cert ⟨ctor, image, images⟩

theorem FieldList.LayerRepresents.shift (child : Nat → Syntax.Type.Ty) {kids other : List Nat}
    {others : List (List Nat)} (field : Syntax.Type.Ty) (next : Syntax.Type.Ty)
    (rest : Syntax.Type.FieldList others)
    (cert : Check.Certificate.Cert (Syntax.Type.Ty.part child kids field) ×
      Check.Certificate.Cert (Syntax.Type.Ty.sumOf
        ((Syntax.Type.FieldList.cons (children := other) next rest).parts child)))
    {layer :
      Σ ctor : Fin (other :: others).length, (Syntax.Type.FieldList.cons next rest).fieldDenote Core.base ctor.val ×
        ((index : Fin ((other :: others).get ctor).length) → (child (((other :: others).get ctor).get index)).denote Core.base)}
    {image :
      Σ ctor : Fin (other :: others).length, (Syntax.Type.FieldList.cons next rest).fieldDenote Carrier.Base.base ctor.val ×
        ((index : Fin ((other :: others).get ctor).length) → (child (((other :: others).get ctor).get index)).denote Carrier.Base.base)}
    (represented : LayerRepresents child (.cons next rest) layer cert.2 image) :
    LayerRepresents child (.cons (children := kids) field (.cons next rest))
      ⟨⟨layer.1.val + 1, Nat.succ_lt_succ layer.1.isLt⟩, layer.2⟩ cert
      ⟨⟨image.1.val + 1, Nat.succ_lt_succ image.1.isLt⟩, image.2⟩ := by
  cases represented with
  | mk ctor _ root children =>
      exact .mk (fields := .cons (children := kids) field (.cons next rest))
        ⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩ cert root children

inductive Fields.LayerRepresents (child : Nat → Syntax.Type.Ty) {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat) :
    Probability.Tree.Layer (Syntax.Type.Children.signature children) (fun sort ctor => fields.fieldDenote Core.base sort ctor.val)
      (fun sort => (child sort).denote Core.base) sort → Check.Certificate.Cert (fields.layerOver child sort) →
    Probability.Tree.Layer (Syntax.Type.Children.signature children) (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
      (fun sort => (child sort).denote Carrier.Base.base) sort → Prop
  | mk (ctor : (Syntax.Type.Children.signature children).Ctor sort) {field : fields.fieldDenote Core.base sort ctor.val}
      {image : fields.fieldDenote Carrier.Base.base sort ctor.val}
      {kids : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        (child ((Syntax.Type.Children.signature children).childSort sort ctor index)).denote Core.base}
      {images : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        (child ((Syntax.Type.Children.signature children).childSort sort ctor index)).denote Carrier.Base.base}
      (cert : Check.Certificate.Cert (fields.layerOver child sort)) :
      RepresentsFields fields sort ctor.val field (fields.openCert child sort ctor cert).1 image →
      (∀ index, Represents _ (kids index) ((fields.openCert child sort ctor cert).2 index) (images index)) →
      LayerRepresents child fields sort ⟨ctor, field, kids⟩ cert ⟨ctor, image, images⟩

theorem Fields.LayerRepresents.head (child : Nat → Syntax.Type.Ty) {ctors : List (List Nat)}
    {rest : Syntax.Type.Children} (head : Syntax.Type.FieldList ctors)
    (tail : Syntax.Type.Fields rest)
    {layer : Σ ctor : Fin ctors.length, head.fieldDenote Core.base ctor.val ×
      ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Core.base)}
    {cert : Check.Certificate.Cert (Syntax.Type.Ty.sumOf (head.parts child))}
    {image : Σ ctor : Fin ctors.length, head.fieldDenote Carrier.Base.base ctor.val ×
      ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Carrier.Base.base)}
    (represented : FieldList.LayerRepresents child head layer cert image) :
    Fields.LayerRepresents child (.cons head tail) 0 layer cert image := by
  cases represented with
  | mk ctor _ root children =>
      exact .mk (fields := .cons head tail) (sort := 0) ctor cert root children

theorem Fields.LayerRepresents.tail (child : Nat → Syntax.Type.Ty) {ctors : List (List Nat)}
    {rest : Syntax.Type.Children} (head : Syntax.Type.FieldList ctors)
    (tail : Syntax.Type.Fields rest) (sort : Nat)
    {layer : Probability.Tree.Layer (Syntax.Type.Children.signature rest)
      (fun sort ctor => tail.fieldDenote Core.base sort ctor.val)
      (fun sort => (child sort).denote Core.base) sort}
    {cert : Check.Certificate.Cert (tail.layerOver child sort)}
    {image : Probability.Tree.Layer (Syntax.Type.Children.signature rest)
      (fun sort ctor => tail.fieldDenote Carrier.Base.base sort ctor.val)
      (fun sort => (child sort).denote Carrier.Base.base) sort}
    (represented : Fields.LayerRepresents child tail sort layer cert image) :
    Fields.LayerRepresents child (.cons head tail) (sort + 1) layer cert image := by
  cases represented with
  | mk ctor _ root children =>
      exact .mk (fields := .cons head tail) (sort := sort + 1) ctor cert root children

private def openRepresentsAlgebra (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {_children} fields =>
        (sort : Nat) →
          (value : (fields.layerOver child sort).denote Core.base) →
          (cert : Check.Certificate.Cert (fields.layerOver child sort)) →
          (image : (fields.layerOver child sort).denote Carrier.Base.base) →
          Represents (fields.layerOver child sort) value cert image →
          Fields.LayerRepresents child fields sort (fields.openLayer Core.base child sort value)
            cert (fields.openLayer Carrier.Base.base child sort image))
      (fun {_ctors} fields =>
        (value : (Syntax.Type.Ty.sumOf (fields.parts child)).denote Core.base) →
          (cert : Check.Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child))) →
          (image : (Syntax.Type.Ty.sumOf (fields.parts child)).denote Carrier.Base.base) →
          Represents (Syntax.Type.Ty.sumOf (fields.parts child)) value cert image →
          FieldList.LayerRepresents child fields (fields.openLayer Core.base child value) cert
            (fields.openLayer Carrier.Base.base child image)) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ value _ _ _ => value.1.elim0
  fieldsCons := fun head tail first rest sort value cert image represented => by
    cases sort with
    | zero => exact Fields.LayerRepresents.head child head tail (first value cert image represented)
    | succ sort =>
        exact Fields.LayerRepresents.tail child head tail sort
          (rest sort value cert image represented)
  listNil := fun value _ _ _ => value.1.elim0
  listCons := fun {kids _} field tail _ rest => by
    cases tail with
    | nil =>
        intro value cert image represented
        have opened := openPart_represents child kids field value cert image represented
        exact .mk (fields := .cons field .nil) ⟨0, Nat.succ_pos _⟩ cert opened.1 opened.2
    | cons next tail =>
        intro value cert image represented
        cases value with
        | inl value =>
            cases image with
            | inl image =>
                have opened := openPart_represents child kids field value cert.1 image represented
                exact .mk (fields := .cons field (.cons next tail)) ⟨0, Nat.succ_pos _⟩ cert
                  opened.1 opened.2
            | inr _ => exact represented.elim
        | inr value =>
            cases image with
            | inl _ => exact represented.elim
            | inr image =>
                exact FieldList.LayerRepresents.shift child field next tail cert
                  (rest value cert.2 image represented)

private def closeRepresentsAlgebra (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        (sort : Nat) →
          {layer : Probability.Tree.Layer (Syntax.Type.Children.signature children)
            (fun sort ctor => fields.fieldDenote Core.base sort ctor.val)
            (fun sort => (child sort).denote Core.base) sort} →
          {cert : Check.Certificate.Cert (fields.layerOver child sort)} →
          {image : Probability.Tree.Layer (Syntax.Type.Children.signature children)
            (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
            (fun sort => (child sort).denote Carrier.Base.base) sort} →
          Fields.LayerRepresents child fields sort layer cert image →
          Represents (fields.layerOver child sort) (fields.closeLayer Core.base child sort layer)
            cert (fields.closeLayer Carrier.Base.base child sort image))
      (fun {ctors} fields =>
        {layer : Σ ctor : Fin ctors.length, fields.fieldDenote Core.base ctor.val ×
          ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Core.base)} →
          {cert : Check.Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child))} →
          {image : Σ ctor : Fin ctors.length, fields.fieldDenote Carrier.Base.base ctor.val ×
            ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Carrier.Base.base)} →
          FieldList.LayerRepresents child fields layer cert image →
          Represents (Syntax.Type.Ty.sumOf (fields.parts child))
            (fields.closeLayer Core.base child layer) cert
            (fields.closeLayer Carrier.Base.base child image)) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := by
    intro sort layer cert image represented
    cases represented with
    | mk ctor => exact ctor.elim0
  fieldsCons := fun head tail first rest sort => by
    cases sort with
    | zero =>
        intro layer cert image represented
        cases represented with
        | mk ctor _ root kids => exact first (.mk ctor cert root kids)
    | succ sort =>
        intro layer cert image represented
        cases represented with
        | mk ctor _ root kids =>
            exact rest sort (.mk (fields := tail) (sort := sort) ctor cert root kids)
  listNil := by
    intro layer cert image represented
    cases represented with
    | mk ctor => exact ctor.elim0
  listCons := fun {kids _} field tail _ rest => by
    cases tail with
    | nil =>
        intro layer cert image represented
        cases represented with
        | mk ctor _ root children =>
            rcases ctor with ⟨ctor, bound⟩
            cases ctor with
            | zero => exact closePart_represents child kids field _ cert _ _ _ root children
            | succ ctor => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
    | cons next tail =>
        intro layer cert image represented
        cases represented with
        | mk ctor _ root children =>
            rcases ctor with ⟨ctor, bound⟩
            cases ctor with
            | zero => exact closePart_represents child kids field _ cert.1 _ _ _ root children
            | succ ctor =>
                exact rest (.mk ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩ cert.2 root children)

private def algebraRepresentsAlgebra (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {_children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          (algebra : (fields.algebraOver child result).denote Core.base) →
          (cert : Check.Certificate.Cert (fields.algebraOver child result)) →
          (image : (fields.algebraOver child result).denote Carrier.Base.base) →
          Represents (fields.algebraOver child result) algebra cert image →
          (sort : Nat) →
          (layer : (fields.layerOver child sort).denote Core.base) →
          (layerCert : Check.Certificate.Cert (fields.layerOver child sort)) →
          (imageLayer : (fields.layerOver child sort).denote Carrier.Base.base) →
          Represents (fields.layerOver child sort) layer layerCert imageLayer →
          (resultCert : Check.Certificate.Cert (result sort)) →
          fields.algebraCertAt child result cert sort layer layerCert = some resultCert →
          Represents (result sort) (fields.algebraAt Core.base child result algebra sort layer)
            resultCert (fields.algebraAt Carrier.Base.base child result image sort imageLayer))
      (fun _ => True) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ _ _ _ _ _ layer _ _ _ _ _ => layer.1.elim0
  fieldsCons := fun _ tail _ rest => by
    cases tail with
    | nil =>
        intro result algebra cert image represented sort layer layerCert imageLayer layerRep resultCert found
        cases sort with
        | zero => exact represented layer layerCert imageLayer layerRep resultCert found
        | succ sort => exact layer.1.elim0
    | cons next tail =>
        intro result algebra cert image represented sort layer layerCert imageLayer layerRep resultCert found
        cases sort with
        | zero => exact represented.1 layer layerCert imageLayer layerRep resultCert found
        | succ sort =>
            exact rest (fun sort => result (sort + 1)) algebra.2 cert.2 image.2 represented.2 sort
              layer layerCert imageLayer layerRep resultCert found
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem FieldList.openLayer_represents (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      (value : (Syntax.Type.Ty.sumOf (fields.parts child)).denote Core.base) →
      (cert : Check.Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child))) →
      (image : (Syntax.Type.Ty.sumOf (fields.parts child)).denote Carrier.Base.base) →
      Represents (Syntax.Type.Ty.sumOf (fields.parts child)) value cert image →
      FieldList.LayerRepresents child fields (fields.openLayer Core.base child value) cert
        (fields.openLayer Carrier.Base.base child image) :=
  fun fields => Syntax.Type.Fold.TyFold.walkList (openRepresentsAlgebra child) fields

theorem FieldList.closeLayer_represents (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      {layer : Σ ctor : Fin ctors.length, fields.fieldDenote Core.base ctor.val ×
        ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Core.base)} →
      {cert : Check.Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child))} →
      {image : Σ ctor : Fin ctors.length, fields.fieldDenote Carrier.Base.base ctor.val ×
        ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote Carrier.Base.base)} →
      FieldList.LayerRepresents child fields layer cert image →
      Represents (Syntax.Type.Ty.sumOf (fields.parts child))
        (fields.closeLayer Core.base child layer) cert
        (fields.closeLayer Carrier.Base.base child image) :=
  fun fields => Syntax.Type.Fold.TyFold.walkList (closeRepresentsAlgebra child) fields

theorem Fields.openLayer_represents (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (value : (fields.layerOver child sort).denote Core.base) →
      (cert : Check.Certificate.Cert (fields.layerOver child sort)) →
      (image : (fields.layerOver child sort).denote Carrier.Base.base) →
      Represents (fields.layerOver child sort) value cert image →
      Fields.LayerRepresents child fields sort (fields.openLayer Core.base child sort value) cert
        (fields.openLayer Carrier.Base.base child sort image) :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (openRepresentsAlgebra child) fields

theorem Fields.closeLayer_represents (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      {layer : Probability.Tree.Layer (Syntax.Type.Children.signature children)
        (fun sort ctor => fields.fieldDenote Core.base sort ctor.val)
        (fun sort => (child sort).denote Core.base) sort} →
      {cert : Check.Certificate.Cert (fields.layerOver child sort)} →
      {image : Probability.Tree.Layer (Syntax.Type.Children.signature children)
        (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
        (fun sort => (child sort).denote Carrier.Base.base) sort} →
      Fields.LayerRepresents child fields sort layer cert image →
      Represents (fields.layerOver child sort) (fields.closeLayer Core.base child sort layer) cert
        (fields.closeLayer Carrier.Base.base child sort image) :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (closeRepresentsAlgebra child) fields

theorem Fields.algebraAt_represents (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (algebra : (fields.algebraOver child result).denote Core.base) →
      (cert : Check.Certificate.Cert (fields.algebraOver child result)) →
      (image : (fields.algebraOver child result).denote Carrier.Base.base) →
      Represents (fields.algebraOver child result) algebra cert image →
      (sort : Nat) →
      (layer : (fields.layerOver child sort).denote Core.base) →
      (layerCert : Check.Certificate.Cert (fields.layerOver child sort)) →
      (imageLayer : (fields.layerOver child sort).denote Carrier.Base.base) →
      Represents (fields.layerOver child sort) layer layerCert imageLayer →
      (resultCert : Check.Certificate.Cert (result sort)) →
      fields.algebraCertAt child result cert sort layer layerCert = some resultCert →
      Represents (result sort) (fields.algebraAt Core.base child result algebra sort layer)
        resultCert (fields.algebraAt Carrier.Base.base child result image sort imageLayer) :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (algebraRepresentsAlgebra child) fields

namespace Cert

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.roll_represents
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (value : (Syntax.Type.Ty.layer children fields sort).denote Core.base)
    (cert : Check.Certificate.Cert (Syntax.Type.Ty.layer children fields sort))
    (image : (Syntax.Type.Ty.layer children fields sort).denote Carrier.Base.base)
    (represented : Represents (Syntax.Type.Ty.layer children fields sort) value cert image) :
    Represents (.data children fields sort)
      (Probability.Tree.roll (fields.openLayer Core.base _ sort value))
      (Check.Certificate.Cert.roll fields sort (fields.openLayer Core.base _ sort value).1 cert)
      (Probability.Tree.roll (fields.openLayer Carrier.Base.base _ sort image)) := by
  have opened :=
    Fields.openLayer_represents (.data children fields) fields sort value cert image represented
  generalize fields.openLayer Core.base (.data children fields) sort value = layer at opened ⊢
  generalize fields.openLayer Carrier.Base.base (.data children fields) sort image = imageLayer at opened ⊢
  cases opened with
  | mk ctor _ root kids =>
      change Probability.Tree.Lift (RepresentsDecoratedFields fields)
        (Check.Certificate.Cert.decorate fields (.node ctor _ _) (Check.Certificate.Cert.roll fields sort ctor cert)) (.node ctor _ _)
      rw [Check.Certificate.Cert.decorate_roll]
      exact .node ctor root kids

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.unroll_represents
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (cert : Check.Certificate.Cert (.data children fields sort))
    (image : (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base)
    (represented : Represents (.data children fields sort) tree cert image) :
    Represents (Syntax.Type.Ty.layer children fields sort)
      (fields.closeLayer Core.base _ sort tree.unroll)
      (Check.Certificate.Cert.unroll fields sort tree.unroll.1 cert)
      (fields.closeLayer Carrier.Base.base _ sort image.unroll) := by
  cases tree with
  | node ctor field children =>
      change Probability.Tree.Lift (RepresentsDecoratedFields fields) (.node ctor (field, cert [] _ ctor.val) _) image at represented
      cases represented with
      | node _ root kids =>
          apply Fields.closeLayer_represents (.data _ fields) fields _
          apply Fields.LayerRepresents.mk ctor
          · simpa only [Check.Certificate.Cert.unroll, Probability.Tree.unroll,
              Syntax.Type.Fields.openCert_closeCert, RepresentsDecoratedFields] using root
          · simpa only [Check.Certificate.Cert.unroll, Probability.Tree.unroll,
              Syntax.Type.Fields.openCert_closeCert, Represents,
              Check.Certificate.Cert.treeRepresents, Check.Certificate.Cert.decorate,
              RepresentsDecoratedFields] using kids

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold_represents
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (results : List Syntax.Type.Ty)
    (algebra : (Syntax.Type.Ty.algebra fields results).denote Core.base)
    (algebraCert : Check.Certificate.Cert (Syntax.Type.Ty.algebra fields results))
    (imageAlgebra : (Syntax.Type.Ty.algebra fields results).denote Carrier.Base.base)
    (algebraRep : Represents (Syntax.Type.Ty.algebra fields results) algebra algebraCert
      imageAlgebra)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (cert : Check.Certificate.Cert (.data children fields sort))
    (image : (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base)
    (represented : Represents (.data children fields sort) tree cert image)
    (folded : (results.getD sort .unit).denote Core.base ×
      Check.Certificate.Cert (results.getD sort .unit))
    (found : Check.Certificate.Cert.fold fields results algebra algebraCert tree cert =
      some folded) :
    Represents (results.getD sort .unit) folded.1 folded.2
      (Probability.Tree.fold
        (fun sort layer =>
          fields.algebraAt Carrier.Base.base (fun sort => results.getD sort .unit)
            (fun sort => results.getD sort .unit) imageAlgebra sort
            (fields.closeLayer Carrier.Base.base (fun sort => results.getD sort .unit) sort layer))
        image) := by
  induction tree with
  | node ctor field children induction =>
      change Probability.Tree.Lift (RepresentsDecoratedFields fields) (.node ctor (field, cert [] _ ctor.val) _) image at represented
      cases represented with
      | node _ root kids =>
          change (Probability.Fin.optionPi (fun index =>
            Check.Certificate.Cert.fold fields results algebra algebraCert (children index) (Check.Certificate.Cert.child cert index.val _))).bind _ = _ at found
          obtain ⟨childrenResults, childrenFound, found⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨resultCert, resultFound, found⟩ := Option.bind_eq_some_iff.mp found
          cases Option.some.inj found
          apply Fields.algebraAt_represents (fun sort => results.getD sort .unit) fields
            (fun sort => results.getD sort .unit) algebra algebraCert imageAlgebra algebraRep _ _ _
            _ _ resultCert resultFound
          apply Fields.closeLayer_represents (fun sort => results.getD sort .unit) fields _
          apply Fields.LayerRepresents.mk ctor
          · simpa only [Syntax.Type.Fields.openCert_closeCert, RepresentsDecoratedFields] using root
          · intro index
            simp only [Syntax.Type.Fields.openCert_closeCert]
            exact induction index _ _ (kids index) (childrenResults index)
              ((Probability.Fin.optionPi_eq_some _ _).mp childrenFound index)

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.roll_represents_trusted
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (value : (Syntax.Type.Ty.layer children fields sort).denote Core.base)
    (image : (Syntax.Type.Ty.layer children fields sort).denote Carrier.Base.base)
    (represented : Represents (Syntax.Type.Ty.layer children fields sort) value
      (Check.Certificate.Cert.trusted _) image) :
    Represents (.data children fields sort)
      (Probability.Tree.roll (fields.openLayer Core.base _ sort value))
      (Check.Certificate.Cert.trusted _)
      (Probability.Tree.roll (fields.openLayer Carrier.Base.base _ sort image)) := by
  have opened := Fields.openLayer_represents (.data children fields) fields sort value
    (Check.Certificate.Cert.trusted _) image represented
  generalize fields.openLayer Core.base (.data children fields) sort value = layer at opened ⊢
  generalize fields.openLayer Carrier.Base.base (.data children fields) sort image = imageLayer at opened ⊢
  cases opened with
  | mk ctor _ root kids =>
      change Probability.Tree.Lift (RepresentsDecoratedFields fields) (.node ctor (_, (Check.Certificate.fields fields _ ctor.val).trusted) _) _
      exact .node ctor
        (by
          simpa only [Check.Certificate.Cert.openLayer_trusted,
            RepresentsDecoratedFields] using root)
        (by
          simpa only [Check.Certificate.Cert.openLayer_trusted,
            Check.Certificate.Cert.child_trusted, Represents, Check.Certificate.Cert.treeRepresents,
            Check.Certificate.Cert.decorate, RepresentsDecoratedFields] using kids)

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.unroll_represents_trusted
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (image : (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base)
    (represented : Represents (.data children fields sort) tree (Check.Certificate.Cert.trusted _)
      image) :
    Represents (Syntax.Type.Ty.layer children fields sort)
      (fields.closeLayer Core.base _ sort tree.unroll) (Check.Certificate.Cert.trusted _)
      (fields.closeLayer Carrier.Base.base _ sort image.unroll) := by
  cases tree with
  | node ctor field children =>
      change Probability.Tree.Lift (RepresentsDecoratedFields fields) (.node ctor (field, (Check.Certificate.fields fields _ ctor.val).trusted) _) image at represented
      cases represented with
      | node _ root kids =>
          apply Fields.closeLayer_represents (.data _ fields) fields _
          apply Fields.LayerRepresents.mk ctor
          · change RepresentsFields fields _ _ _
              (fields.openCert (.data _ fields) sort ctor (Check.Certificate.Cert.trusted (fields.layerOver (.data _ fields) sort))).1 _
            rw [Check.Certificate.Cert.openLayer_trusted]
            exact root
          · change ∀ index, Represents _ _
              ((fields.openCert (.data _ fields) sort ctor (Check.Certificate.Cert.trusted (fields.layerOver (.data _ fields) sort))).2 index) _
            rw [Check.Certificate.Cert.openLayer_trusted]
            simpa only [Check.Certificate.Cert.child_trusted, Represents,
              Check.Certificate.Cert.treeRepresents, Check.Certificate.Cert.decorate] using kids

private def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.trustedAlgebraAlgebra
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {_children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          (sort : Nat) →
          (layer : (fields.layerOver child sort).denote Core.base) →
          (layerCert : Check.Certificate.Cert (fields.layerOver child sort)) →
          fields.algebraCertAt child result (Check.Certificate.Cert.trusted _) sort layer
              layerCert = some (Check.Certificate.Cert.trusted (result sort)))
      (fun _ => True) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ _ layer _ => layer.1.elim0
  fieldsCons := fun _ tail _ rest => by
    cases tail with
    | nil =>
        intro result sort layer layerCert
        cases sort with
        | zero => rfl
        | succ sort => exact layer.1.elim0
    | cons next tail =>
        intro result sort layer layerCert
        cases sort with
        | zero => rfl
        | succ sort => exact rest (fun sort => result (sort + 1)) sort layer layerCert
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.algebraAt_trusted
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (sort : Nat) →
      (layer : (fields.layerOver child sort).denote Core.base) →
      (layerCert : Check.Certificate.Cert (fields.layerOver child sort)) →
      fields.algebraCertAt child result (Check.Certificate.Cert.trusted _) sort layer layerCert =
        some (Check.Certificate.Cert.trusted (result sort)) :=
  fun fields =>
    Syntax.Type.Fold.TyFold.walkFields (Check.Certificate.Cert.trustedAlgebraAlgebra child) fields

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold_represents_trusted
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (results : List Syntax.Type.Ty)
    (algebra : (Syntax.Type.Ty.algebra fields results).denote Core.base)
    (imageAlgebra : (Syntax.Type.Ty.algebra fields results).denote Carrier.Base.base)
    (algebraRep : Represents (Syntax.Type.Ty.algebra fields results) algebra
      (Check.Certificate.Cert.trusted _) imageAlgebra)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (image : (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base)
    (represented : Represents (.data children fields sort) tree (Check.Certificate.Cert.trusted _)
      image) :
    Represents (results.getD sort .unit)
      (Probability.Tree.fold
        (fun sort layer =>
          fields.algebraAt Core.base (fun sort => results.getD sort .unit)
            (fun sort => results.getD sort .unit) algebra sort
            (fields.closeLayer Core.base (fun sort => results.getD sort .unit) sort layer))
        tree)
      (Check.Certificate.Cert.trusted _)
      (Probability.Tree.fold
        (fun sort layer =>
          fields.algebraAt Carrier.Base.base (fun sort => results.getD sort .unit)
            (fun sort => results.getD sort .unit) imageAlgebra sort
            (fields.closeLayer Carrier.Base.base (fun sort => results.getD sort .unit) sort layer))
        image) := by
  induction tree with
  | node ctor field children induction =>
      change Probability.Tree.Lift (RepresentsDecoratedFields fields) (.node ctor (field, (Check.Certificate.fields fields _ ctor.val).trusted) _) image at represented
      cases represented with
      | node _ root kids =>
          apply Fields.algebraAt_represents (fun sort => results.getD sort .unit) fields
            (fun sort => results.getD sort .unit) algebra (Check.Certificate.Cert.trusted _)
            imageAlgebra algebraRep _ _ (Check.Certificate.Cert.trusted _) _ _
            (Check.Certificate.Cert.trusted _)
            (Check.Certificate.Cert.algebraAt_trusted _ fields _ _ _ _)
          apply Fields.closeLayer_represents (fun sort => results.getD sort .unit) fields _
          apply Fields.LayerRepresents.mk ctor
          · simpa only [Check.Certificate.Cert.openLayer_trusted,
              RepresentsDecoratedFields] using root
          · intro index
            simp only [Check.Certificate.Cert.openLayer_trusted]
            exact induction index _ (kids index)

end Cert

end RePPL.Ch.Exact.Representation.Data
