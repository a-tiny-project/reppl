module
meta import Trust.Claim

public import RePPL.Ch.Carrier.Stock
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Measure.Equivalence

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Stock.List

open Probability Probability.Measure

noncomputable def fieldSpace {α : Type} (space : Space α) :
    (sort : Nat) →
      (ctor : Syntax.List.Schema.signature.Ctor sort) →
      Space (Syntax.List.Schema.Field α sort ctor)
  | 0, ⟨0, _⟩ => Space.discrete Unit
  | 0, ⟨1, _⟩ => space
  | 0, ⟨_ + 2, _⟩ => Space.discrete Unit
  | _ + 1, _ => Space.discrete Unit

noncomputable def fieldStock {α : Type} {space : Space α} (element : Discrete.MeasureData space) :
    (sort : Nat) →
      (ctor : Syntax.List.Schema.signature.Ctor sort) →
      Discrete.MeasureData (fieldSpace space sort ctor)
  | 0, ⟨0, _⟩ => unitStock
  | 0, ⟨1, _⟩ => element
  | 0, ⟨_ + 2, _⟩ => unitStock
  | _ + 1, _ => unitStock

theorem decode_measurable {α : Type} (space : Space α) :
    MeasurableMap (Space.tree (fieldSpace space) 0) (Space.list space)
      Syntax.List.Schema.decode := by
  have algebra : ∀ sort,
      MeasurableMap (Space.treeLayer (fieldSpace space) (fun _ => Space.list space) sort)
        (Space.list space) (Syntax.List.Schema.foldAlgebra List.cons [] sort) := by
    intro sort
    apply MeasurableMap.from_sigma_iff.mpr
    intro ctor
    cases sort with
    | succ sort => exact ctor.elim0
    | zero =>
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact MeasurableMap.constant _ _ []
        | succ ctor =>
            cases ctor with
            | zero =>
                exact MeasurableMap.comp (ListSpace.cons_measurable space)
                  (Space.pair_measurable (Space.first_measurable _ _)
                    (MeasurableMap.comp
                      (Space.coordinate_measurable (fun _ : Fin 1 => Space.list space) 0)
                      (Space.second_measurable _ _)))
            | succ ctor => change ctor + 2 < 2 at bound; omega
  have folded : MeasurableMap
      (Space.product (Space.tree (fieldSpace space) 0) (Space.discrete Unit)) (Space.list space)
      (fun input : Syntax.List.Schema.Carrier α × Unit =>
        Tree.fold (Syntax.List.Schema.foldAlgebra List.cons []) input.1) :=
    TreeSpace.fold_measurable (Syntax.Type.Children.fibreCode Syntax.List.Declaration.children)
      (fieldSpace space) (parameter := Space.discrete Unit)
      (algebra := fun sort input => Syntax.List.Schema.foldAlgebra List.cons [] sort input.1)
      (fun sort => MeasurableMap.comp (algebra sort) (Space.first_measurable _ _)) 0
  have measured : MeasurableMap (Space.tree (fieldSpace space) 0) (Space.list space)
      (fun tree : Syntax.List.Schema.Carrier α =>
        Tree.fold (Syntax.List.Schema.foldAlgebra List.cons []) tree) :=
    MeasurableMap.comp folded
      (Space.pair_measurable (MeasurableMap.identity (Space.tree (fieldSpace space) 0))
        (MeasurableMap.constant _ (Space.discrete Unit) ()))
  have equal : (fun tree : Syntax.List.Schema.Carrier α =>
        Tree.fold (Syntax.List.Schema.foldAlgebra List.cons []) tree) =
      Syntax.List.Schema.decode := by
    funext tree
    change Syntax.List.Schema.fold List.cons [] tree = _
    rw [Syntax.List.Schema.fold_decode]
    exact List.foldr_cons_nil
  rw [← equal]
  exact @measured

def consChildren {α : Type} (tail : Syntax.List.Schema.Carrier α) :
    (index : Fin (Syntax.List.Schema.signature.arity 0 ⟨1, by decide⟩)) →
      Tree Syntax.List.Schema.signature (Syntax.List.Schema.Field α)
        (Syntax.List.Schema.signature.childSort 0 ⟨1, by decide⟩ index) := fun index => by
  cases index with
  | mk index bound =>
      cases index with
      | zero => exact tail
      | succ index =>
          change index + 1 < 1 at bound
          omega

theorem cons_roll {α : Type} (head : α) (tail : Syntax.List.Schema.Carrier α) :
    Syntax.List.Schema.cons head tail =
      Tree.roll (signature := Syntax.List.Schema.signature) (Field := Syntax.List.Schema.Field α)
        (sort := 0) ⟨⟨1, by decide⟩, head, consChildren tail⟩ :=
  rfl

theorem foldr_encode {α : Type} :
    ∀ values : List α,
      values.foldr Syntax.List.Schema.cons Syntax.List.Schema.nil = Syntax.List.Schema.encode values
  | [] => rfl
  | head :: tail => congrArg (Syntax.List.Schema.cons head) (foldr_encode tail)

theorem encode_measurable {α : Type} (space : Space α) :
    MeasurableMap (Space.list space) (Space.tree (fieldSpace space) 0)
      Syntax.List.Schema.encode := by
  have layer : MeasurableMap
      (Space.product space (Space.product (Space.tree (fieldSpace space) 0) (Space.discrete Unit)))
      (Space.treeLayer (fieldSpace space) (Space.tree (fieldSpace space)) 0)
      (fun input => ⟨⟨1, by decide⟩, input.1, consChildren input.2.1⟩) := by
    apply MeasurableMap.comp
      (MeasurableMap.sigma_mk _ (⟨1, by decide⟩ : Syntax.List.Schema.signature.Ctor 0))
    apply Space.pair_measurable (Space.first_measurable _ _)
    apply Space.pi_measurable
    intro index
    rcases index with ⟨_ | index, bound⟩
    · exact MeasurableMap.comp
        (Space.first_measurable (Space.tree (fieldSpace space) 0) (Space.discrete Unit))
        (Space.second_measurable space _)
    · exact absurd bound (by change ¬index + 1 < 1; omega)
  have step : MeasurableMap
      (Space.product space (Space.product (Space.tree (fieldSpace space) 0) (Space.discrete Unit)))
      (Space.tree (fieldSpace space) 0)
      (fun input => Syntax.List.Schema.cons input.1 input.2.1) := by
    have rolled : (fun input : α × (Syntax.List.Schema.Carrier α × Unit) =>
          Syntax.List.Schema.cons input.1 input.2.1) =
        fun input =>
          Tree.roll (signature := Syntax.List.Schema.signature)
            (Field := Syntax.List.Schema.Field α) (sort := 0)
            ⟨⟨1, by decide⟩, input.1, consChildren input.2.1⟩ := funext fun input =>
      cons_roll input.1 input.2.1
    rw [rolled]
    exact @MeasurableMap.comp _ _ _ _ _ _ _ _ (TreeSpace.roll_measurable (fieldSpace space) 0) layer
  have equal : (fun values : List α =>
        values.foldr Syntax.List.Schema.cons Syntax.List.Schema.nil) = Syntax.List.Schema.encode :=
    funext foldr_encode
  rw [← equal]
  have folded : MeasurableMap (Space.product (Space.list space) (Space.discrete Unit))
      (Space.tree (fieldSpace space) 0)
      (fun input => input.1.foldr Syntax.List.Schema.cons Syntax.List.Schema.nil) :=
    ListSpace.fold_measurable (parameter := Space.discrete Unit)
      (MeasurableMap.constant (Space.discrete Unit) (Space.tree (fieldSpace space) 0)
        Syntax.List.Schema.nil)
      step
  have pairing : MeasurableMap (Space.list space)
      (Space.product (Space.list space) (Space.discrete Unit)) (fun values => (values, ())) :=
    Space.pair_measurable (MeasurableMap.identity (Space.list space))
      (MeasurableMap.constant _ (Space.discrete Unit) ())
  intro region measured
  exact pairing (folded measured)

theorem listMap_measurable {α β : Type} {element : Space α} {target : Space β} {function : α → β}
    (measured : MeasurableMap element target function) :
    MeasurableMap (Space.list element) (Space.list target) (List.map function) := by
  have step : MeasurableMap
      (Space.product element (Space.product (Space.list target) (Space.discrete Unit)))
      (Space.list target) (fun input => function input.1 :: input.2.1) := by
    have pairing : MeasurableMap
        (Space.product element (Space.product (Space.list target) (Space.discrete Unit)))
        (Space.product target (Space.list target)) (fun input => (function input.1, input.2.1)) :=
      Space.pair_measurable (MeasurableMap.comp measured (Space.first_measurable _ _))
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
    intro region measurable
    exact pairing (ListSpace.cons_measurable target measurable)
  have folded : MeasurableMap (Space.product (Space.list element) (Space.discrete Unit))
      (Space.list target)
      (fun input => input.1.foldr (fun head rest => function head :: rest) []) :=
    ListSpace.fold_measurable (parameter := Space.discrete Unit)
      (MeasurableMap.constant (Space.discrete Unit) (Space.list target) []) step
  have pairing : MeasurableMap (Space.list element)
      (Space.product (Space.list element) (Space.discrete Unit)) (fun values => (values, ())) :=
    Space.pair_measurable (MeasurableMap.identity (Space.list element))
      (MeasurableMap.constant _ (Space.discrete Unit) ())
  have same : List.map function =
      fun values => values.foldr (fun head rest => function head :: rest) [] := funext fun values =>
    List.map_eq_foldr
  rw [same]
  intro region measurable
  exact pairing (folded measurable)

def unitField :
    (sort : Nat) →
      (ctor : Syntax.List.Schema.signature.Ctor sort) →
      Unit →
      Syntax.List.Schema.Field Unit sort ctor
  | 0, ⟨0, _⟩, _ => ()
  | 0, ⟨1, _⟩, _ => ()
  | 0, ⟨_ + 2, _⟩, _ => ()
  | _ + 1, _, _ => ()

def form (length : Nat) : Tree.Shape Syntax.List.Schema.signature 0 :=
  Tree.shape (Syntax.List.Schema.encode (List.replicate length ()))

def formIndex (shape : Tree.Shape Syntax.List.Schema.signature 0) : Nat :=
  (Syntax.List.Schema.decode (Tree.mapFields unitField shape)).length

private theorem unitField_shape {sort : Nat}
    (tree : Tree Syntax.List.Schema.signature (Syntax.List.Schema.Field Unit) sort) :
    Tree.mapFields unitField (Tree.shape tree) = tree := by
  induction tree with
  | @node sort ctor field children induction =>
      change Tree.node ctor (unitField _ ctor ())
        (fun index => Tree.mapFields unitField (Tree.shape (children index))) = _
      rw [funext induction]
      have equal : unitField _ ctor () = field := by
        cases sort with
        | succ sort => exact ctor.elim0
        | zero =>
            rcases ctor with ⟨ctor, bound⟩
            cases ctor with
            | zero => cases field; rfl
            | succ ctor => cases ctor <;> cases field <;> rfl
      rw [equal]

theorem formIndex_form (length : Nat) : formIndex (form length) = length := by
  rw [formIndex, form, unitField_shape, Syntax.List.Schema.decode_encode, List.length_replicate]

theorem form_formIndex (shape : Tree.Shape Syntax.List.Schema.signature 0) :
    form (formIndex shape) = shape := by
  have replicated (values : List Unit) : List.replicate values.length () = values := by
    induction values with
    | nil => rfl
    | cons head tail induction =>
        cases head; simp only [List.length_cons, List.replicate_succ, induction]
  rw [form, formIndex, replicated, Syntax.List.Schema.encode_decode, Tree.shape_mapFields,
    Tree.shape_of_shape]

theorem oneProduct_read {Value : Fin 1 → Type} (targets : ∀ lane, Space (Value lane))
    (family : ∀ lane, Kernel (Space.discrete Unit) (targets lane))
    (finite : ∀ lane, Kernel.IsSFinite (family lane)) :
    (Kernel.finProduct 1 family finite ()).map (fun values => values 0)
        (Space.coordinate_measurable targets 0) = family 0 () := by
  rw [Kernel.finProduct_succ_apply, Measure.map_comp]
  erw [Measure.prod_map_first]
  have empty : Kernel.finProduct 0 (fun lane : Fin 0 => family lane.succ)
        (fun lane => finite lane.succ) () =
      Measure.dirac (Space.pi (fun lane : Fin 0 => targets lane.succ)) (fun lane => lane.elim0) :=
    rfl
  rw [empty, Measure.dirac_apply_univ, Measure.one_smul]

theorem shapeMeasure_decode {α : Type} {space : Space α} (element : Discrete.MeasureData space) :
    ∀ length,
      (TreeSpace.shapeMeasure (fun sort ctor => (fieldStock element sort ctor).measure)
            (fun sort ctor => (fieldStock element sort ctor).finite) (form length)).map
          Syntax.List.Schema.decode (decode_measurable space) =
        (element.listLength length).measure := by
  intro length
  induction length with
  | zero =>
      simp only [form, List.replicate_zero, Syntax.List.Schema.encode, Syntax.List.Schema.nil,
        Tree.shape, Tree.fold, Tree.roll]
      rw [TreeSpace.shapeMeasure_node]
      erw [Kernel.prod_eq_dirac rfl rfl, Measure.map_dirac]
      rfl
  | succ length induction =>
      simp only [form, List.replicate_succ, Syntax.List.Schema.encode, Syntax.List.Schema.cons,
        Tree.shape, Tree.fold, Tree.roll]
      rw [TreeSpace.shapeMeasure_node]
      erw [Measure.map_comp]
      let tails := (Tree.unroll (form (length + 1))).2.2
      let targets := fun index : Fin 1 =>
        Space.tree (fieldSpace space)
          (Syntax.List.Schema.signature.childSort 0 (Tree.unroll (form (length + 1))).1 index)
      let family : ∀ index : Fin 1, Kernel (Space.discrete Unit) (targets index) := fun index =>
        Kernel.const (Space.discrete Unit)
          (TreeSpace.shapeMeasure (fun sort ctor => (fieldStock element sort ctor).measure)
            (fun sort ctor => (fieldStock element sort ctor).finite) (tails index))
      let finite : ∀ index, Kernel.IsSFinite (family index) := fun index =>
        Kernel.IsSFinite.const (Space.discrete Unit)
          (Measure.SFinite.shapeMeasure (fun sort ctor => (fieldStock element sort ctor).measure)
            (fun sort ctor => (fieldStock element sort ctor).finite) (tails index))
      have read : (Kernel.finProduct 1 family finite ()).map
            (fun values => Syntax.List.Schema.decode (values 0))
            (MeasurableMap.comp (decode_measurable space) (Space.coordinate_measurable targets 0)) =
          (element.listLength length).measure := by
        exact (Measure.map_comp (Kernel.finProduct 1 family finite ()) (fun values => values 0)
            Syntax.List.Schema.decode (Space.coordinate_measurable targets 0)
            (decode_measurable space)).symm.trans
          ((congrArg
              (fun law : Measure (targets 0) =>
                law.map Syntax.List.Schema.decode (decode_measurable space))
              (oneProduct_read targets family finite)).trans
            induction)
      have split := Measure.prod_map element.measure (Kernel.finProduct 1 family finite ())
        ((Kernel.IsSFinite.finProduct 1 family finite).measure ()) (fun value => value)
        (fun values => Syntax.List.Schema.decode (values 0)) (MeasurableMap.identity space)
        (MeasurableMap.comp (decode_measurable space) (Space.coordinate_measurable targets 0))
      rw [Measure.map_id] at split
      have splitEqual :=
        split.trans (Measure.prod_congr_right _ _ (element.listLength length).finite read)
      have mapped := congrArg
        (fun law => law.map (fun pair => pair.1 :: pair.2) (ListSpace.cons_measurable space))
        splitEqual
      rw [Measure.map_comp] at mapped
      exact mapped

@[trust_claim] theorem reference_decode {α : Type} {space : Space α}
    (element : Discrete.MeasureData space) :
    (TreeSpace.reference (Syntax.Type.Children.fibreCode Syntax.List.Declaration.children)
          (fun sort ctor => (fieldStock element sort ctor).measure)
          (fun sort ctor => (fieldStock element sort ctor).finite) 0).map
        Syntax.List.Schema.decode (decode_measurable space) = element.list.measure := by
  rw [TreeSpace.reference_eq_sum _ _ _ 0 form formIndex formIndex_form form_formIndex,
    Measure.map_sum]
  exact congrArg Measure.sum (funext (shapeMeasure_decode element))

abbrev BundledField := Σ carrier : Type, Σ space : Space carrier, Discrete.MeasureData space

abbrev BundledFields := (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → BundledField

noncomputable def rawFields {α : Type} {space : Space α} (element : Discrete.MeasureData space) :
    BundledFields :=
  fun sort ctor =>
    ⟨Syntax.List.Schema.Field α sort ctor, fieldSpace space sort ctor, fieldStock element sort ctor⟩

abbrev bundleCarrier (bundle : BundledFields) :=
  Tree Syntax.List.Schema.signature (fun sort ctor => (bundle sort ctor).1) 0

def bundleSpace (bundle : BundledFields) : Space (bundleCarrier bundle) :=
  Space.tree (fun sort ctor => (bundle sort ctor).2.1) 0

theorem bundle_decode_measurable {α : Type} {space : Space α} (element : Discrete.MeasureData space)
    (bundle : BundledFields) (equal : bundle = rawFields element) :
    MeasurableMap (bundleSpace bundle) (Space.list space)
      (fun tree => Syntax.List.Schema.decode (cast (congrArg bundleCarrier equal) tree)) := by
  subst bundle
  exact decode_measurable space

theorem bundle_reference_decode {α : Type} {space : Space α} (element : Discrete.MeasureData space)
    (bundle : BundledFields) (equal : bundle = rawFields element) :
    (TreeSpace.reference (Syntax.Type.Children.fibreCode Syntax.List.Declaration.children)
          (fun sort ctor => (bundle sort ctor).2.2.measure)
          (fun sort ctor => (bundle sort ctor).2.2.finite) 0).map
        (fun tree => Syntax.List.Schema.decode (cast (congrArg bundleCarrier equal) tree))
        (bundle_decode_measurable element bundle equal) = element.list.measure := by
  subst bundle
  exact reference_decode element

noncomputable def selectedFields {element : Syntax.Type.Ty}
    (selected : FieldsReference (Syntax.List.Declaration.fields element)) : BundledFields :=
  fun sort ctor =>
    ⟨(Syntax.List.Declaration.fields element).fieldDenote Base.base sort ctor.val,
      Syntax.FirstOrder.fieldsSpace selected.result sort ctor.val, selected.stock sort ctor.val⟩

theorem inferFields_list_eq {element : Syntax.Type.Ty} (entry : Reference element)
    (selected : infer element = some entry) :
    inferFields (Syntax.List.Declaration.fields element) =
      some (show FieldsReference (Syntax.List.Declaration.fields element)
        from ⟨.cons (.cons .unit (.cons entry.result .nil)) .nil, fun sort ctor =>
          match sort with
          | 0 =>
              match ctor with
              | 0 => unitStock
              | 1 => entry.stock
              | _ + 2 => unitStock
          | _ + 1 => unitStock⟩) := by
  simp only [Syntax.List.Declaration.fields, inferFields, inferFieldList]
  rw [selected]
  change (some _).bind _ = _
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 2
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      cases ctor with
      | zero => rfl
      | succ ctor => cases ctor <;> rfl

theorem inferFields_list_supported {element : Syntax.Type.Ty} (entry : Reference element)
    (selected : infer element = some entry) :
    (inferFields (Syntax.List.Declaration.fields element)).isSome = true := by
  rw [inferFields_list_eq entry selected]
  rfl

theorem selectedFields_eq {element : Syntax.Type.Ty} (entry : Reference element)
    (selected : infer element = some entry) :
    selectedFields ((inferFields (Syntax.List.Declaration.fields element)).get
        (inferFields_list_supported entry selected)) = rawFields entry.stock := by
  rw [Option.get_of_eq_some _ (inferFields_list_eq entry selected)]
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      rcases ctor with ⟨ctor, bound⟩
      cases ctor with
      | zero => rfl
      | succ ctor => cases ctor <;> rfl

theorem infer_list_supported {element : Syntax.Type.Ty} (entry : Reference element)
    (selected : infer element = some entry) : (infer (.list element)).isSome = true := by
  have fieldsSome := inferFields_list_supported entry selected
  change ((inferFields (Syntax.List.Declaration.fields element)).bind _).isSome = true
  rw [← Option.some_get fieldsSome]
  rfl

@[trust_claim] theorem infer_list_decode_measurable {element : Syntax.Type.Ty}
    (entry : Reference element) (selected : infer element = some entry) :
    MeasurableMap (Syntax.FirstOrder.list entry.result).space (Space.list entry.result.space)
      (Surface.Derived.ListLaw.denoteDecode Base.base element) := by
  rw [Surface.Derived.ListLaw.denoteDecode_eq_cast]
  exact bundle_decode_measurable entry.stock
    (selectedFields ((inferFields (Syntax.List.Declaration.fields element)).get
      (inferFields_list_supported entry selected)))
    (selectedFields_eq entry selected)

abbrev SpaceField := Σ carrier : Type, Space carrier

abbrev SpaceFields := (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → SpaceField

noncomputable def rawSpaces {α : Type} (space : Space α) : SpaceFields :=
  fun sort ctor => ⟨Syntax.List.Schema.Field α sort ctor, fieldSpace space sort ctor⟩

abbrev spacesCarrier (bundle : SpaceFields) :=
  Tree Syntax.List.Schema.signature (fun sort ctor => (bundle sort ctor).1) 0

def spacesSpace (bundle : SpaceFields) : Space (spacesCarrier bundle) :=
  Space.tree (fun sort ctor => (bundle sort ctor).2) 0

theorem spaces_decode_measurable {α : Type} (space : Space α) (bundle : SpaceFields)
    (equal : bundle = rawSpaces space) :
    MeasurableMap (spacesSpace bundle) (Space.list space)
      (fun tree => Syntax.List.Schema.decode (cast (congrArg spacesCarrier equal) tree)) := by
  subst bundle
  exact decode_measurable space

theorem spaces_encode_measurable {α : Type} (space : Space α) (bundle : SpaceFields)
    (equal : bundle = rawSpaces space) :
    MeasurableMap (Space.list space) (spacesSpace bundle) (fun values =>
      cast (congrArg spacesCarrier equal).symm (Syntax.List.Schema.encode values)) := by
  subst bundle
  exact encode_measurable space

noncomputable def evidenceSpaces {element : Syntax.Type.Ty} (evidence : Syntax.FirstOrder element) :
    SpaceFields :=
  fun sort ctor =>
    ⟨(Syntax.List.Declaration.fields element).fieldDenote Base.base sort ctor.val,
      Syntax.FirstOrder.fieldsSpace (Syntax.FirstOrder.list evidence).data_fields sort ctor.val⟩

theorem evidenceSpaces_eq {element : Syntax.Type.Ty} (evidence : Syntax.FirstOrder element) :
    evidenceSpaces evidence = rawSpaces evidence.space := by
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      rcases ctor with ⟨ctor, bound⟩
      cases ctor with
      | zero => rfl
      | succ ctor => cases ctor <;> rfl

noncomputable def listEquivalence {element : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder element) :
    MeasurableEquivalence (Syntax.FirstOrder.list evidence).space (Space.list evidence.space) where
  forward := Surface.Derived.ListLaw.denoteDecode Base.base element
  inverse := Surface.Derived.ListLaw.denoteEncode Base.base element
  inverse_forward := Surface.Derived.ListLaw.denoteEncode_decode Base.base element
  forward_inverse := Surface.Derived.ListLaw.denoteDecode_encode Base.base element
  forward_measurable := by
    rw [Surface.Derived.ListLaw.denoteDecode_eq_cast]
    exact spaces_decode_measurable evidence.space (evidenceSpaces evidence)
      (evidenceSpaces_eq evidence)
  inverse_measurable := by
    rw [Surface.Derived.ListLaw.denoteEncode_eq_cast]
    exact spaces_encode_measurable evidence.space (evidenceSpaces evidence)
      (evidenceSpaces_eq evidence)

theorem _root_.RePPL.Ch.Syntax.FirstOrder.list_decode_measurable {element : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder element) :
    MeasurableMap (Syntax.FirstOrder.list evidence).space (Space.list evidence.space)
      (Surface.Derived.ListLaw.denoteDecode Base.base element) :=
  (listEquivalence evidence).forward_measurable

theorem _root_.RePPL.Ch.Syntax.FirstOrder.list_encode_measurable {element : Syntax.Type.Ty}
    (evidence : Syntax.FirstOrder element) :
    MeasurableMap (Space.list evidence.space) (Syntax.FirstOrder.list evidence).space
      (Surface.Derived.ListLaw.denoteEncode Base.base element) :=
  (listEquivalence evidence).inverse_measurable

theorem infer_list_encode_measurable {element : Syntax.Type.Ty} (entry : Reference element) :
    MeasurableMap (Space.list entry.result.space) (Syntax.FirstOrder.list entry.result).space
      (Surface.Derived.ListLaw.denoteEncode Base.base element) :=
  Syntax.FirstOrder.list_encode_measurable entry.result

@[trust_claim] theorem infer_list_decode {element : Syntax.Type.Ty} (entry : Reference element)
    (selected : infer element = some entry) :
    (((infer (.list element)).get (infer_list_supported entry selected)).stock.measure).map
        (Surface.Derived.ListLaw.denoteDecode Base.base element)
        (infer_list_decode_measurable entry selected) = entry.stock.list.measure := by
  let fieldsSelected := (inferFields (Syntax.List.Declaration.fields element)).get
    (inferFields_list_supported entry selected)
  have selectedFieldsSome : inferFields (Syntax.List.Declaration.fields element) =
      some fieldsSelected := (Option.some_get (inferFields_list_supported entry selected)).symm
  have same : infer (.list element) =
      some (show Reference (.list element)
        from ⟨.data 0 fieldsSelected.result,
          ⟨TreeSpace.reference (Syntax.Type.Children.fibreCode Syntax.List.Declaration.children)
              (fun sort ctor => (fieldsSelected.stock sort ctor.val).measure)
              (fun sort ctor => (fieldsSelected.stock sort ctor.val).finite) 0,
            Measure.SFinite.reference
              (Syntax.Type.Children.fibreCode Syntax.List.Declaration.children)
              (fun sort ctor => (fieldsSelected.stock sort ctor.val).measure)
              (fun sort ctor => (fieldsSelected.stock sort ctor.val).finite) 0⟩⟩) := by
    change (inferFields (Syntax.List.Declaration.fields element)).bind _ = _
    rw [selectedFieldsSome]
    rfl
  rw [Option.get_of_eq_some _ same]
  simp only [Surface.Derived.ListLaw.denoteDecode_eq_cast]
  exact bundle_reference_decode entry.stock (selectedFields fieldsSelected)
    (selectedFields_eq entry selected)

end RePPL.Ch.Carrier.Stock.List
