module

public import RePPL.Choir.Law.Symbolic
public import RePPL.Choir.Semantics.Symbolic.Convert
public import RePPL.Choir.Law.Table.Relation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Convert

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

structure ConversionSound (sample : Probability.Measure.Real.Carrier) (ty : Ty) : Prop where
  reify : ∀ value point, Agrees sample ty value point → ∀ concrete,
    Semantics.Symbolic.Convert.reify ty value = some concrete → Table.Relation.Agrees ty concrete point
  embed : ∀ concrete point, Table.Relation.Agrees ty concrete point → ∀ value,
    Semantics.Symbolic.Convert.embed ty concrete = some value → Agrees sample ty value point

structure FieldsConversionSound (sample : Probability.Measure.Real.Carrier) {children : Children}
    (fields : Fields children) : Prop where
  reify : ∀ sort ctor value point, AgreesFields sample fields sort ctor value point → ∀ concrete,
    (TyFold.Lazy.walkFields Semantics.Symbolic.Convert.codecAlgebra fields).reify sort ctor value = some concrete →
      Table.Relation.AgreesFields fields sort ctor concrete point
  embed : ∀ sort ctor concrete point, Table.Relation.AgreesFields fields sort ctor concrete point → ∀ value,
    (TyFold.Lazy.walkFields Semantics.Symbolic.Convert.codecAlgebra fields).embed sort ctor concrete = some value →
      AgreesFields sample fields sort ctor value point

structure FieldListConversionSound (sample : Probability.Measure.Real.Carrier) {ctors : List (List Nat)}
    (fields : FieldList ctors) : Prop where
  reify : ∀ ctor value point, AgreesFieldList sample fields ctor value point → ∀ concrete,
    (TyFold.Lazy.walkList Semantics.Symbolic.Convert.codecAlgebra fields).reify ctor value = some concrete →
      Table.Relation.AgreesFieldList fields ctor concrete point
  embed : ∀ ctor concrete point, Table.Relation.AgreesFieldList fields ctor concrete point → ∀ value,
    (TyFold.Lazy.walkList Semantics.Symbolic.Convert.codecAlgebra fields).embed ctor concrete = some value →
      AgreesFieldList sample fields ctor value point

theorem law_agrees_real_iff (domain : Domain) (concrete : Dialect.Value (.real domain))
    (point : (Meaning.Space.Types.space (.real domain)).Carrier) :
    Table.Relation.Agrees (.real domain) concrete point ↔ concrete.val.denote = point.val := by
  constructor
  · rintro ⟨raw, represented, semantic⟩
    change raw = ⟨concrete.val.denote, concrete.property⟩ at represented
    change point = raw at semantic
    exact (congrArg Subtype.val (semantic.trans represented)).symm
  · intro same
    exact ⟨point, Subtype.ext same.symm, rfl⟩

theorem leaf?_at {α : Type} {tree : Semantics.Draw.Decision α} {value : α}
    (found : Semantics.Symbolic.Convert.leaf? tree = some value)
    (sample : Probability.Measure.Real.Carrier) : tree.at sample = value := by
  cases tree with
  | leaf value => exact Option.some.inj found
  | branch cut yes no => cases found

noncomputable def conversionSoundAlgebra (sample : Probability.Measure.Real.Carrier) :
    TyFold.Algebra (ConversionSound sample) (FieldsConversionSound sample)
      (FieldListConversionSound sample) where
  unit := by
    constructor
    · intro value point related concrete found
      cases found
      exact ⟨point, related, rfl⟩
    · intro concrete point related value found
      cases found
      obtain ⟨raw, represented, semantic⟩ := related
      exact represented.trans semantic.symm
  bool := by
    constructor
    · intro value point related concrete found
      cases found
      exact ⟨point, related, rfl⟩
    · intro concrete point related value found
      cases found
      obtain ⟨raw, represented, semantic⟩ := related
      exact represented.trans semantic.symm
  atom := by
    constructor
    · intro value point related concrete found
      cases found
      exact ⟨point, related, rfl⟩
    · intro concrete point related value found
      cases found
      obtain ⟨raw, represented, semantic⟩ := related
      exact represented.trans semantic.symm
  nat := by
    constructor
    · intro value point related concrete found
      cases found
      exact ⟨point, related, rfl⟩
    · intro concrete point related value found
      cases found
      obtain ⟨raw, represented, semantic⟩ := related
      exact represented.trans semantic.symm
  real := by
    intro domain
    constructor
    · intro value point related concrete found
      cases value with
      | inl preserved =>
          change some preserved = some concrete at found
          cases found
          apply (law_agrees_real_iff domain concrete point).mpr
          exact (Semantics.Draw.Affine.denote_constant concrete.val sample).symm.trans related
      | inr value =>
          change (value.constant?.bind fun term =>
            match Exact.Core.classify domain term with
            | .inl _ => none
            | .inr refined => some refined) = some concrete at found
          obtain ⟨term, constant, classified⟩ := Option.bind_eq_some_iff.mp found
          split at classified
          · cases classified
          · rename_i refined same
            cases classified
            apply (law_agrees_real_iff domain concrete point).mpr
            rw [Exact.Core.classify_inr_val same]
            exact (Semantics.Draw.Affine.constant?_sound constant sample).symm.trans related
    · intro concrete point related value found
      change some (Sum.inl concrete) = some value at found
      cases found
      exact (Semantics.Draw.Affine.denote_constant concrete.val sample).trans
        ((law_agrees_real_iff domain concrete point).mp related)
  index := by
    intro shape
    constructor
    · intro value point related concrete found
      cases found
      exact ⟨point, related, rfl⟩
    · intro concrete point related value found
      cases found
      obtain ⟨raw, represented, semantic⟩ := related
      exact represented.trans semantic.symm
  product := by
    intro left right first second
    constructor
    · intro value point related concrete found
      change ((Semantics.Symbolic.Convert.reify left value.1).bind fun a => (Semantics.Symbolic.Convert.reify right value.2).bind fun b => some (a, b)) = some concrete at found
      obtain ⟨a, aFound, rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨b, bFound, same⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj same
      exact ⟨first.reify _ _ related.1 _ aFound, second.reify _ _ related.2 _ bFound⟩
    · intro concrete point related value found
      change ((Semantics.Symbolic.Convert.embed left concrete.1).bind fun a => (Semantics.Symbolic.Convert.embed right concrete.2).bind fun b => some (a, b)) = some value at found
      obtain ⟨a, aFound, rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨b, bFound, same⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj same
      exact ⟨first.embed _ _ related.1 _ aFound, second.embed _ _ related.2 _ bFound⟩
  sum := by
    intro left right first second
    constructor
    · intro value point related concrete found
      cases value with
      | inl value =>
          cases point with
          | inl point =>
              change (Semantics.Symbolic.Convert.reify left value).map Sum.inl = some concrete at found
              obtain ⟨a, aFound, same⟩ := Option.map_eq_some_iff.mp found
              cases same
              exact first.reify _ _ related _ aFound
          | inr point => exact related.elim
      | inr value =>
          cases point with
          | inl point => exact related.elim
          | inr point =>
              change (Semantics.Symbolic.Convert.reify right value).map Sum.inr = some concrete at found
              obtain ⟨b, bFound, same⟩ := Option.map_eq_some_iff.mp found
              cases same
              exact second.reify _ _ related _ bFound
    · intro concrete point related value found
      cases concrete with
      | inl concrete =>
          cases point with
          | inl point =>
              change (Semantics.Symbolic.Convert.embed left concrete).map Sum.inl = some value at found
              obtain ⟨a, aFound, same⟩ := Option.map_eq_some_iff.mp found
              cases same
              exact first.embed _ _ related _ aFound
          | inr point => exact related.elim
      | inr concrete =>
          cases point with
          | inl point => exact related.elim
          | inr point =>
              change (Semantics.Symbolic.Convert.embed right concrete).map Sum.inr = some value at found
              obtain ⟨b, bFound, same⟩ := Option.map_eq_some_iff.mp found
              cases same
              exact second.embed _ _ related _ bFound
  arrow := by
    intro argument result first second
    constructor
    · intro value point related concrete found
      change some (fun argumentValue => do
        let symbolic ← Semantics.Symbolic.Convert.embed argument argumentValue
        let tree ← value symbolic
        let answer ← Semantics.Symbolic.Convert.leaf? tree
        Semantics.Symbolic.Convert.reify result answer) = some concrete at found
      cases found
      intro storedArgument semanticArgument argumentRelated answer returned
      obtain ⟨symbolic, embedded, applied⟩ := Option.bind_eq_some_iff.mp returned
      obtain ⟨tree, treeFound, selected⟩ := Option.bind_eq_some_iff.mp applied
      obtain ⟨symbolicAnswer, leaf, reified⟩ := Option.bind_eq_some_iff.mp selected
      have argumentAgrees := first.embed _ _ argumentRelated _ embedded
      have resultAgrees : Agrees sample result (tree.at sample) _ :=
        related symbolic semanticArgument argumentAgrees tree treeFound
      rw [leaf?_at leaf sample] at resultAgrees
      exact second.reify _ _ resultAgrees _ reified
    · intro concrete point related value found
      change some (fun symbolic => do
        let argumentValue ← Semantics.Symbolic.Convert.reify argument symbolic
        let answer ← concrete argumentValue
        return .leaf (← Semantics.Symbolic.Convert.embed result answer)) = some value at found
      cases found
      intro storedArgument semanticArgument argumentRelated answer returned
      obtain ⟨argumentValue, reified, applied⟩ := Option.bind_eq_some_iff.mp returned
      obtain ⟨concreteAnswer, concreteFound, selected⟩ := Option.bind_eq_some_iff.mp applied
      obtain ⟨symbolicAnswer, embedded, same⟩ := Option.bind_eq_some_iff.mp selected
      cases Option.some.inj same
      exact second.embed _ _
        (related argumentValue semanticArgument (first.reify _ _ argumentRelated _ reified)
          concreteAnswer concreteFound)
        _ embedded
  tensor := by
    intro shape element child
    constructor
    · intro value point related concrete found index
      change Shape.product some Option.bind shape (fun index => Semantics.Symbolic.Convert.reify element (value index)) = some concrete at found
      exact child.reify _ _ (related index) _ (Shape.product_eq_some shape found index)
    · intro concrete point related value found index
      change Shape.product some Option.bind shape (fun index => Semantics.Symbolic.Convert.embed element (concrete index)) = some value at found
      exact child.embed _ _ (related index) _ (Shape.product_eq_some shape found index)
  thunk := by
    intro grade result child
    constructor
    · intro value
      exact value.elim
    · intro concrete
      exact concrete.elim
  data := by
    intro children fields sort child
    constructor
    · intro value point related concrete found
      change Probability.Tree.traverseOption
        (fun sort (ctor : (Children.signature children).Ctor sort) =>
          (TyFold.Lazy.walkFields Semantics.Symbolic.Convert.codecAlgebra fields).reify sort ctor.val) value = some concrete at found
      have converted := (Probability.Tree.traverseOption_eq_some _ value concrete).mp found
      clear found
      induction related with
      | node ctor fieldRelated childrenRelated induction =>
          cases converted with
          | node _ fieldConverted childrenConverted =>
              exact .node ctor (child.reify _ _ _ _ fieldRelated _ fieldConverted) fun index =>
                induction index _ (childrenConverted index)
    · intro concrete point related value found
      change Probability.Tree.traverseOption
        (fun sort (ctor : (Children.signature children).Ctor sort) =>
          (TyFold.Lazy.walkFields Semantics.Symbolic.Convert.codecAlgebra fields).embed sort ctor.val) concrete = some value at found
      have converted := (Probability.Tree.traverseOption_eq_some _ concrete value).mp found
      clear found
      induction related with
      | node ctor fieldRelated childrenRelated induction =>
          cases converted with
          | node _ fieldConverted childrenConverted =>
              exact .node ctor (child.embed _ _ _ _ fieldRelated _ fieldConverted) fun index =>
                induction index _ (childrenConverted index)
  fieldsNil := by
    constructor
    · intros
      trivial
    · intros
      trivial
  fieldsCons := by
    intro ctors children head tail first second
    constructor
    · intro sort
      cases sort with
      | zero => exact first.reify
      | succ sort => exact second.reify sort
    · intro sort
      cases sort with
      | zero => exact first.embed
      | succ sort => exact second.embed sort
  listNil := by
    constructor
    · intros
      trivial
    · intros
      trivial
  listCons := by
    intro children ctors field tail first second
    constructor
    · intro ctor
      cases ctor with
      | zero => exact first.reify
      | succ ctor => exact second.reify ctor
    · intro ctor
      cases ctor with
      | zero => exact first.embed
      | succ ctor => exact second.embed ctor

theorem reify_agrees {sample : Probability.Measure.Real.Carrier} {ty : Ty}
    {value : Semantics.Symbolic.Value ty} {point : (Meaning.Space.Types.space ty).Carrier}
    (related : Agrees sample ty value point) {concrete : Dialect.Value ty}
    (found : Semantics.Symbolic.Convert.reify ty value = some concrete) :
    Table.Relation.Agrees ty concrete point :=
  (TyFold.walk (conversionSoundAlgebra sample) ty).reify _ _ related _ found

theorem embed_agrees {sample : Probability.Measure.Real.Carrier} {ty : Ty}
    {concrete : Dialect.Value ty} {point : (Meaning.Space.Types.space ty).Carrier}
    (related : Table.Relation.Agrees ty concrete point) {value : Semantics.Symbolic.Value ty}
    (found : Semantics.Symbolic.Convert.embed ty concrete = some value) :
    Agrees sample ty value point :=
  (TyFold.walk (conversionSoundAlgebra sample) ty).embed _ _ related _ found

theorem reify_embed_agrees {sample : Probability.Measure.Real.Carrier} {ty : Ty}
    {value : Semantics.Symbolic.Value ty} {point : (Meaning.Space.Types.space ty).Carrier}
    (related : Agrees sample ty value point) {concrete : Dialect.Value ty}
    (reified : Semantics.Symbolic.Convert.reify ty value = some concrete)
    {frozen : Semantics.Symbolic.Value ty}
    (embedded : Semantics.Symbolic.Convert.embed ty concrete = some frozen)
    (futureSample : Probability.Measure.Real.Carrier) : Agrees futureSample ty frozen point :=
  embed_agrees (reify_agrees related reified) embedded

end RePPL.Choir.Law.Symbolic.Convert
