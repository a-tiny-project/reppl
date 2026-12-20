module

public import RePPL.Ch.Defun.Realize
public import RePPL.Ch.Meaning.Safe.Region
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Fold.Rule
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The meanings the defunctionalization square reads

- Laws at either grade: pushforward through units and along the identity.
- `realize` at each type former, and a record's closure at an injected site.
- On a region: the meaning of a cast value, of an injection, and of a case
  over a layout at an environment where its scrutinee holds a site's payload.
- Environments: realizing a translated environment reads each local through
  `realize` and the program context through `realizeGlobals`. A site body's
  renaming from its captures agrees with the realized payload, and a dispatch
  branch's substitution agrees with the payload's environment.
-/

namespace RePPL.Ch.Defun.Semantics

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Space.Data RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values

/-! ### Laws at either grade -/

section Laws

variable {domain codomain : QuasiBorel.Space SFinite.realSource}

/-- Pushforward sends a Dirac law to the Dirac law at the image. -/
theorem laws_map_unit (grade : Syntax.Type.Grade) (function : Hom domain codomain)
    (point : domain.Carrier) :
    Laws.map grade function (Laws.unit grade domain point) =
      Laws.unit grade codomain (function point) := by
  cases grade
  · exact Probability.map_pure function point
  · exact SFinite.map_pure function point

/-- Pushforward along the identity keeps a law. -/
theorem laws_map_id (grade : Syntax.Type.Grade) (space : QuasiBorel.Space SFinite.realSource)
    (law : (laws grade space).Carrier) : Laws.map grade (Hom.identity space) law = law := by
  cases grade
  · exact congrArg (fun morphism => morphism law) (Probability.map_id space)
  · exact congrArg (fun morphism => morphism law) (SFinite.map_id space)

noncomputable def foldRest {parameter state : QuasiBorel.Space SFinite.realSource}
    {element : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (step : Hom (Space.product (Types.space element) (Space.product state parameter)) (laws grade state))
    (point : parameter.Carrier) : List (Types.space element).Carrier → Hom state (SFinite.object state) :=
  FirstOrder.Fold.kernel fun row =>
    Hom.comp (Laws.embed grade state)
      (Hom.comp step (Space.pair (Hom.constant _ _ row)
        (Space.pair (Hom.identity state) (Hom.constant _ _ point))))

theorem foldRest_embed {parameter state : QuasiBorel.Space SFinite.realSource}
    {element : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (step : Hom (Space.product (Types.space element) (Space.product state parameter)) (laws grade state))
    (point : parameter.Carrier) (values : List (Types.space element).Carrier) :
    ∀ current,
      Laws.embed grade state
        ((values.foldr (fun row rest => Space.Fold.cons grade step (row, (rest, point)))
          (Space.Fold.done grade point)) current) = foldRest grade step point values current := by
  induction values with
  | nil => intro current; exact Space.Laws.embed_unit grade current
  | cons row values holds =>
      intro current
      rw [List.foldr_cons, Space.Fold.cons_apply, Space.Laws.embed_bind]
      change SFinite.bind _ _ = SFinite.bind _ _
      exact SFinite.bind_congr rfl holds

theorem foldM_embed_at {parameter state : QuasiBorel.Space SFinite.realSource}
    {element : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (initial : Hom parameter (laws grade state))
    (rows : Hom parameter (Types.space (.list element)))
    (step : Hom (Space.product (Types.space element) (Space.product state parameter)) (laws grade state))
    (point : parameter.Carrier) :
    Laws.embed grade state (Space.Fold.foldM grade initial rows step point) =
      SFinite.bind (Laws.embed grade state (initial point))
        (foldRest grade step point (FirstOrder.List.decode (rows point))) := by
  rw [Space.Fold.foldM_apply, Space.Laws.embed_bind]
  apply SFinite.bind_congr rfl
  intro current
  rw [Space.Fold.rest_apply]
  exact foldRest_embed grade step point _ current

end Laws

/-! ### Casts -/

@[simp] theorem castHom_apply_symm {ty other : Syntax.Type.Ty} (same : ty = other)
    (value : (Types.space other).Carrier) :
    Realize.castHom same (Realize.castHom same.symm value) = value := by
  subst same
  rfl

theorem castHom_product {left left' right right' : Syntax.Type.Ty} (first : left = left')
    (second : right = right') (same : Syntax.Type.Ty.product left right = .product left' right') :
    Realize.castHom same = Space.productMap (Realize.castHom first) (Realize.castHom second) := by
  subst first
  subst second
  rfl

theorem castHom_sum {left left' right right' : Syntax.Type.Ty} (first : left = left')
    (second : right = right') (same : Syntax.Type.Ty.sum left right = .sum left' right') :
    Realize.castHom same = Space.sumMap (Realize.castHom first) (Realize.castHom second) := by
  subst first
  subst second
  apply Hom.ext
  intro value
  cases value <;> rfl

theorem castHom_self {ty : Syntax.Type.Ty} (same : ty = ty) (value : (Types.space ty).Carrier) :
    Realize.castHom same value = value :=
  rfl

theorem castHom_cancel {ty other : Syntax.Type.Ty} (first : ty = other) (second : other = ty)
    (value : (Types.space ty).Carrier) :
    Realize.castHom second (Realize.castHom first value) = value := by
  subst first
  rfl

theorem castHom_fst {left left' right right' : Syntax.Type.Ty}
    (same : Syntax.Type.Ty.product left right = .product left' right')
    (value : (Types.space (.product left right)).Carrier) :
    Prod.fst (Realize.castHom same value) =
      Realize.castHom (Syntax.Type.Ty.product.inj same).1 (Prod.fst value) := by
  obtain ⟨rfl, rfl⟩ := Syntax.Type.Ty.product.inj same
  rfl

theorem castHom_snd {left left' right right' : Syntax.Type.Ty}
    (same : Syntax.Type.Ty.product left right = .product left' right')
    (value : (Types.space (.product left right)).Carrier) :
    Prod.snd (Realize.castHom same value) =
      Realize.castHom (Syntax.Type.Ty.product.inj same).2 (Prod.snd value) := by
  obtain ⟨rfl, rfl⟩ := Syntax.Type.Ty.product.inj same
  rfl

theorem castHom_inl {left left' right right' : Syntax.Type.Ty}
    (same : Syntax.Type.Ty.sum left right = .sum left' right')
    (value : (Types.space left).Carrier) :
    Realize.castHom same (Sum.inl value) =
      Sum.inl (Realize.castHom (Syntax.Type.Ty.sum.inj same).1 value) := by
  obtain ⟨rfl, rfl⟩ := Syntax.Type.Ty.sum.inj same
  rfl

theorem castHom_inr {left left' right right' : Syntax.Type.Ty}
    (same : Syntax.Type.Ty.sum left right = .sum left' right')
    (value : (Types.space right).Carrier) :
    Realize.castHom same (Sum.inr value) =
      Sum.inr (Realize.castHom (Syntax.Type.Ty.sum.inj same).2 value) := by
  obtain ⟨rfl, rfl⟩ := Syntax.Type.Ty.sum.inj same
  rfl

theorem castHom_tensor {shape : Syntax.Type.Shape} {element element' : Syntax.Type.Ty}
    (first : element = element')
    (same : Syntax.Type.Ty.tensor shape element = .tensor shape element') :
    Realize.castHom same = Space.exponentialMap (Hom.identity _) (Realize.castHom first) := by
  subst first
  rfl

theorem castHom_data {children : Syntax.Type.Children}
    {fields fields' : Syntax.Type.Fields children} {sort : Nat} (first : fields = fields')
    (same : Syntax.Type.Ty.data children fields sort = .data children fields' sort) :
    Realize.castHom same =
      Space.treeMap
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
          Realize.castFieldsHom first sort ctor.val)
        sort := by
  subst first
  apply Hom.ext
  intro value
  exact (Probability.Tree.mapFields_identity value).symm

theorem castFieldsHom_zero {ctors : List (List Nat)} {rest : Syntax.Type.Children}
    {head head' : Syntax.Type.FieldList ctors} {tail tail' : Syntax.Type.Fields rest}
    (first : head = head') (second : tail = tail')
    (same : Syntax.Type.Fields.cons head tail = .cons head' tail') (ctor : Nat) :
    Realize.castFieldsHom same 0 ctor = Realize.castFieldListHom first ctor := by
  subst first
  subst second
  rfl

theorem castFieldsHom_succ {ctors : List (List Nat)} {rest : Syntax.Type.Children}
    {head head' : Syntax.Type.FieldList ctors} {tail tail' : Syntax.Type.Fields rest}
    (first : head = head') (second : tail = tail')
    (same : Syntax.Type.Fields.cons head tail = .cons head' tail') (sort ctor : Nat) :
    Realize.castFieldsHom same (sort + 1) ctor = Realize.castFieldsHom second sort ctor := by
  subst first
  subst second
  rfl

theorem castFieldListHom_zero {children : List Nat} {rest : List (List Nat)}
    {field field' : Syntax.Type.Ty} {tail tail' : Syntax.Type.FieldList rest}
    (first : field = field') (second : tail = tail')
    (same : Syntax.Type.FieldList.cons (children := children) field tail = .cons field' tail') :
    Realize.castFieldListHom same 0 = Realize.castHom first := by
  subst first
  subst second
  rfl

theorem castFieldListHom_succ {children : List Nat} {rest : List (List Nat)}
    {field field' : Syntax.Type.Ty} {tail tail' : Syntax.Type.FieldList rest}
    (first : field = field') (second : tail = tail')
    (same : Syntax.Type.FieldList.cons (children := children) field tail = .cons field' tail')
    (ctor : Nat) :
    Realize.castFieldListHom same (ctor + 1) = Realize.castFieldListHom second ctor := by
  subst first
  subst second
  rfl

/-- A cast value is safe wherever the value is. -/
theorem safe_castVal {context : Syntax.Core.Ctx} {ty other : Syntax.Type.Ty} (same : ty = other)
    {value : Syntax.Core.Val context ty} {region : Region context} (safe : Safe value region) :
    Safe (Translate.castVal same value) region := by
  subst same
  exact safe

/-- A cast value means the value cast along the same equation. -/
theorem meaningOn_castVal {context : Syntax.Core.Ctx} {ty other : Syntax.Type.Ty}
    (same : ty = other) (value : Syntax.Core.Val context ty) {region : Region context}
    (safe : Safe value region) (cast : Safe (Translate.castVal same value) region)
    (point : region.space.Carrier) :
    meaningOn (Translate.castVal same value) region cast point =
      Realize.castHom same (meaningOn value region safe point) := by
  subst same
  rfl

/-- An unroll read at an equal layer type means the tree's unrolled layer, cast
along the equation. -/
theorem meaningOn_unroll {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {layer : Syntax.Type.Ty}
    (same : Syntax.Type.Ty.layer children fields sort = layer)
    (child : Syntax.Core.Val context (.data children fields sort)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.unroll child ⟨same⟩) region) (childSafe : Safe child region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.unroll child ⟨same⟩) region safe point =
      Realize.castHom same (Data.unroll fields sort (meaningOn child region childSafe point)) := by
  subst same
  exact unrollOn_apply child safe childSafe point

/-- A fold read at an equal result type means the tree folded by the algebra,
cast along the equation. -/
theorem meaningOn_fold {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty} {sort : Nat}
    {result : Syntax.Type.Ty} (same : results.getD sort .unit = result)
    (algebra : Syntax.Core.Val context (Syntax.Type.Ty.algebra fields results))
    (tree : Syntax.Core.Val context (.data children fields sort)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.fold algebra tree ⟨same⟩) region)
    (algebraSafe : Safe algebra region) (treeSafe : Safe tree region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.fold algebra tree ⟨same⟩) region safe point =
      Realize.castHom same
        (Data.fold fields results sort
          (meaningOn tree region treeSafe point, meaningOn algebra region algebraSafe point)) := by
  subst same
  exact foldOn_apply algebra tree safe algebraSafe treeSafe point

/-- A sort with a layer is a sort of the declaration. -/
private def layerBoundAlgebra (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        (sort : Nat) → (Types.space (fields.layerOver child sort)).Carrier → sort < children.length)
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
  fieldsNil := fun _ layer =>
    (show (Types.space (Syntax.Type.Ty.sumOf [])).Carrier from layer).1.elim0
  fieldsCons := fun _ _ _ rest sort layer => by
    cases sort with
    | zero => exact Nat.succ_pos _
    | succ sort => exact Nat.succ_lt_succ (rest sort layer)
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

private def lamSafeAlgebra {context : Syntax.Core.Ctx} {region : Region context}
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          (bodies : (sort : Fin children.length) →
            Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
              (result sort)) →
          (∀ sort, Safe (bodies sort) (region.extend _)) →
          Safe (Translate.lamAlgebra child fields result bodies) region)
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
  fieldsNil := fun _ _ _ => Safe.unit
  fieldsCons := fun _ tail _ rest => by
    cases tail with
    | nil => exact fun _ _ bodiesSafe => Safe.lamOn (bodiesSafe _)
    | cons next tail =>
        intro result bodies bodiesSafe
        exact Safe.pair (Safe.lamOn (bodiesSafe _))
          (rest (fun sort => result (sort + 1)) (fun sort => bodies sort.succ) fun sort =>
            bodiesSafe sort.succ)
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

private def lamBodySafeAlgebra {context : Syntax.Core.Ctx} {region : Region context}
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          (bodies : (sort : Fin children.length) →
            Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
              (result sort)) →
          Safe (Translate.lamAlgebra child fields result bodies) region →
          ∀ sort, Safe (bodies sort) (region.extend _))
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
  fieldsNil := fun _ _ _ sort => sort.elim0
  fieldsCons := fun _ tail _ rest => by
    cases tail with
    | nil =>
        intro result bodies safe sort
        rcases sort with ⟨sort, bound⟩
        cases sort with
        | zero => exact Safe.lam_body safe
        | succ sort => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ bound)).elim
    | cons next tail =>
        intro result bodies safe sort
        rcases sort with ⟨sort, bound⟩
        cases sort with
        | zero => exact Safe.lam_body (Safe.pair_first safe)
        | succ sort =>
            exact rest (fun sort => result (sort + 1)) (fun sort => bodies sort.succ)
              (Safe.pair_second safe) ⟨sort, Nat.lt_of_succ_lt_succ bound⟩
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

private def lamSelectionAlgebra {context : Syntax.Core.Ctx} {region : Region context}
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          (bodies : (sort : Fin children.length) →
            Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
              (result sort)) →
          (bodiesSafe : ∀ sort, Safe (bodies sort) (region.extend _)) →
          (safe : Safe (Translate.lamAlgebra child fields result bodies) region) →
          (point : region.space.Carrier) →
          (sort : Fin children.length) →
          (layer : (Types.space (fields.layerOver child sort)).Carrier) →
          Fields.algebraAtHom child fields result sort
              (meaningOn (Translate.lamAlgebra child fields result bodies) region safe point)
              layer =
            meaningOn (bodies sort) (region.extend _) (bodiesSafe sort)
              ⟨(layer, point.val), point.property⟩)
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
  fieldsNil := fun _ _ _ _ _ sort _ => sort.elim0
  fieldsCons := fun head tail _ rest => by
    cases tail with
    | nil =>
        intro result bodies bodiesSafe safe point sort layer
        rcases sort with ⟨sort, bound⟩
        cases sort with
        | zero => exact lamOn_apply (bodies ⟨0, Nat.succ_pos _⟩) safe (bodiesSafe _) point layer
        | succ sort => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ bound)).elim
    | cons next tail =>
        intro result bodies bodiesSafe safe point sort layer
        rcases sort with ⟨sort, bound⟩
        cases sort with
        | zero =>
            exact (congrArg
                (fun pair =>
                  Fields.algebraAtHom child (.cons head (.cons next tail)) result 0 pair layer)
                (pairOn_apply _ _ safe (Safe.pair_first safe) (Safe.pair_second safe) point)).trans
              (lamOn_apply (bodies ⟨0, Nat.succ_pos _⟩) (Safe.pair_first safe) (bodiesSafe _) point
                layer)
        | succ sort =>
            exact (congrArg
                (fun pair =>
                  Fields.algebraAtHom child (.cons head (.cons next tail)) result (sort + 1) pair
                    layer)
                (pairOn_apply _ _ safe (Safe.pair_first safe) (Safe.pair_second safe) point)).trans
              (rest (fun sort => result (sort + 1)) (fun sort => bodies sort.succ)
                (fun sort => bodiesSafe sort.succ) (Safe.pair_second safe) point
                ⟨sort, Nat.lt_of_succ_lt_succ bound⟩ layer)
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem lt_of_layer (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (Types.space (fields.layerOver child sort)).Carrier →
      sort < children.length :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (layerBoundAlgebra child) fields

theorem safe_lamAlgebra {context : Syntax.Core.Ctx} {region : Region context}
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (bodies : (sort : Fin children.length) →
        Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
          (result sort)) →
      (∀ sort, Safe (bodies sort) (region.extend _)) →
      Safe (Translate.lamAlgebra child fields result bodies) region :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (lamSafeAlgebra child) fields

theorem lamAlgebra_body_safe {context : Syntax.Core.Ctx} {region : Region context}
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (bodies : (sort : Fin children.length) →
        Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
          (result sort)) →
      Safe (Translate.lamAlgebra child fields result bodies) region →
      ∀ sort, Safe (bodies sort) (region.extend _) :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (lamBodySafeAlgebra child) fields

theorem algebraAt_lamAlgebra {context : Syntax.Core.Ctx} {region : Region context}
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (bodies : (sort : Fin children.length) →
        Syntax.Core.Val (Syntax.Type.Ty.sumOf ((fields.at sort).parts child) :: context)
          (result sort)) →
      (bodiesSafe : ∀ sort, Safe (bodies sort) (region.extend _)) →
      (safe : Safe (Translate.lamAlgebra child fields result bodies) region) →
      (point : region.space.Carrier) →
      (sort : Fin children.length) →
      (layer : (Types.space (fields.layerOver child sort)).Carrier) →
      Fields.algebraAtHom child fields result sort
          (meaningOn (Translate.lamAlgebra child fields result bodies) region safe point) layer =
        meaningOn (bodies sort) (region.extend _) (bodiesSafe sort)
          ⟨(layer, point.val), point.property⟩ :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (lamSelectionAlgebra child) fields

/-! ### Injections and cases over a layout -/

namespace Layout

variable (translate : Syntax.Type.Ty → Syntax.Type.Ty)

theorem _root_.RePPL.Ch.Defun.Records.Layout.safe_inject {context : Syntax.Core.Ctx}
    {region : Region context} :
    {layout : Records.Layout} →
      (path : layout.Path) →
      {payload : Syntax.Core.Val context (Records.tuple (path.captures.map translate))} →
      Safe payload region →
      Safe (layout.inject translate path payload) region
  | .leaf _, .here, _, safe => safe
  | .node _ _, .left path, _, safe => Safe.inl (safe_inject path safe)
  | .node _ _, .right path, _, safe => Safe.inr (safe_inject path safe)

theorem _root_.RePPL.Ch.Defun.Records.Layout.meaningOn_inject {context : Syntax.Core.Ctx}
    {region : Region context} :
    {layout : Records.Layout} →
      (path : layout.Path) →
      (payload : Syntax.Core.Val context (Records.tuple (path.captures.map translate))) →
      (safe : Safe payload region) →
      (injected : Safe (layout.inject translate path payload) region) →
      (point : region.space.Carrier) →
      meaningOn (layout.inject translate path payload) region injected point =
        Records.Layout.embed translate path (meaningOn payload region safe point)
  | .leaf _, .here, _, _, _, _ => rfl
  | .node _ _, .left path, payload, safe, injected, point =>
      (inlOn_apply _ injected (Records.Layout.safe_inject translate path safe) point).trans
        (congrArg Sum.inl (meaningOn_inject path payload safe _ point))
  | .node _ _, .right path, payload, safe, injected, point =>
      (inrOn_apply _ injected (Records.Layout.safe_inject translate path safe) point).trans
        (congrArg Sum.inr (meaningOn_inject path payload safe _ point))

/-- A branch renamed beneath one side of a case is safe on that side's region
at every payload, and means the branch at the payload beside the environment
under the case. -/
theorem _root_.RePPL.Ch.Defun.Records.Layout.renamed_safe {context : Syntax.Core.Ctx}
    {side payload : Syntax.Type.Ty} {judgment : Syntax.Core.Judgment}
    (branch : Syntax.Core.Phrase (payload :: context) judgment) {region : Region context}
    {sideRegion : Region (side :: context)} (projects : ∀ point, sideRegion point → region point.2)
    (safe : Safe branch (region.extend payload)) :
    ∃ renamed : Safe (branch.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken side)))
        (sideRegion.extend payload),
      ∀ point,
        meaningOn
            (branch.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken side)))
            (sideRegion.extend payload) renamed point =
          meaningOn branch (region.extend payload) safe
            ⟨(point.val.1, point.val.2.2), projects _ point.property⟩ :=
  rename_safe branch _
    (fun input : (environment (payload :: side :: context)).Carrier =>
      (Prod.fst input, Prod.snd (Prod.snd input)))
    (fun _ _ boundVar => by cases boundVar <;> rfl) (fun _ member => projects _ member) safe

/-- A value case over a layout is safe on a region where its scrutinee is and
each branch is safe at every payload. Where the scrutinee holds a site's
payload, the case means that site's branch at the payload. -/
theorem _root_.RePPL.Ch.Defun.Records.Layout.valueCases_safe {result : Syntax.Type.Ty} :
    (layout : Records.Layout) →
      {context : Syntax.Core.Ctx} →
      (scrutinee : Syntax.Core.Val context (layout.ty translate)) →
      (branch : (path : layout.Path) →
        Syntax.Core.Val (Records.tuple (path.captures.map translate) :: context) result) →
      {region : Region context} →
      (scrutineeSafe : Safe scrutinee region) →
      (branches : ∀ path, Safe (branch path) (region.extend _)) →
      ∃ cases : Safe (layout.valueCases translate scrutinee branch) region,
        ∀ (path : layout.Path) (point : region.space.Carrier)
          (payload : (Types.space (Records.tuple (path.captures.map translate))).Carrier),
          meaningOn scrutinee region scrutineeSafe point =
              Records.Layout.embed translate path payload →
            meaningOn (layout.valueCases translate scrutinee branch) region cases point =
              meaningOn (branch path) (region.extend _) (branches path)
                ⟨(payload, point.val), point.property⟩
  | .leaf _, _, scrutinee, branch, _, scrutineeSafe, branches => by
      obtain ⟨instantiated, equal⟩ :=
        instantiate_safe (branch .here) scrutinee scrutineeSafe (branches .here)
      refine ⟨instantiated, fun path point payload selected => ?_⟩
      cases path
      exact (equal point).trans (congrArg _ (Subtype.ext (Prod.ext selected rfl)))
  | .node left right, _, scrutinee, branch, region, scrutineeSafe, branches => by
      have lefts := fun path =>
        Records.Layout.renamed_safe (branch (.left path))
          (sideRegion := region.leftCases (meaningOn scrutinee region scrutineeSafe))
          (fun _ member => member.1) (branches (.left path))
      have rights := fun path =>
        Records.Layout.renamed_safe (branch (.right path))
          (sideRegion := region.rightCases (meaningOn scrutinee region scrutineeSafe))
          (fun _ member => member.1) (branches (.right path))
      obtain ⟨leftCases, leftAt⟩ := valueCases_safe left (.var .head) _
        (region := region.leftCases (meaningOn scrutinee region scrutineeSafe)) (Safe.var _)
        fun path => (lefts path).1
      obtain ⟨rightCases, rightAt⟩ := valueCases_safe right (.var .head) _
        (region := region.rightCases (meaningOn scrutinee region scrutineeSafe)) (Safe.var _)
        fun path => (rights path).1
      refine ⟨Safe.valueSumCasesOn scrutineeSafe leftCases rightCases,
        fun path point payload selected => ?_⟩
      cases path with
      | left path =>
          exact (valueSumCasesOn_left _ _ _ _ scrutineeSafe leftCases point selected).trans
            ((leftAt path _ payload (varOn_apply _ _ _)).trans ((lefts path).2 _))
      | right path =>
          exact (valueSumCasesOn_right _ _ _ _ scrutineeSafe rightCases point selected).trans
            ((rightAt path _ payload (varOn_apply _ _ _)).trans ((rights path).2 _))

/-- A code case over a layout, as `valueCases_safe`. -/
theorem _root_.RePPL.Ch.Defun.Records.Layout.codeCases_safe {grade : Syntax.Type.Grade}
    {result : Syntax.Type.Ty} :
    (layout : Records.Layout) →
      {context : Syntax.Core.Ctx} →
      (scrutinee : Syntax.Core.Val context (layout.ty translate)) →
      (branch : (path : layout.Path) →
        Syntax.Core.Code (Records.tuple (path.captures.map translate) :: context) grade result) →
      {region : Region context} →
      (scrutineeSafe : Safe scrutinee region) →
      (branches : ∀ path, Safe (branch path) (region.extend _)) →
      ∃ cases : Safe (layout.codeCases translate scrutinee branch) region,
        ∀ (path : layout.Path) (point : region.space.Carrier)
          (payload : (Types.space (Records.tuple (path.captures.map translate))).Carrier),
          meaningOn scrutinee region scrutineeSafe point =
              Records.Layout.embed translate path payload →
            meaningOn (layout.codeCases translate scrutinee branch) region cases point =
              meaningOn (branch path) (region.extend _) (branches path)
                ⟨(payload, point.val), point.property⟩
  | .leaf _, _, scrutinee, branch, _, scrutineeSafe, branches => by
      obtain ⟨instantiated, equal⟩ :=
        instantiate_safe (branch .here) scrutinee scrutineeSafe (branches .here)
      refine ⟨instantiated, fun path point payload selected => ?_⟩
      cases path
      exact (equal point).trans (congrArg _ (Subtype.ext (Prod.ext selected rfl)))
  | .node left right, _, scrutinee, branch, region, scrutineeSafe, branches => by
      have lefts := fun path =>
        Records.Layout.renamed_safe (branch (.left path))
          (sideRegion := region.leftCases (meaningOn scrutinee region scrutineeSafe))
          (fun _ member => member.1) (branches (.left path))
      have rights := fun path =>
        Records.Layout.renamed_safe (branch (.right path))
          (sideRegion := region.rightCases (meaningOn scrutinee region scrutineeSafe))
          (fun _ member => member.1) (branches (.right path))
      obtain ⟨leftCases, leftAt⟩ := codeCases_safe left (.var .head) _
        (region := region.leftCases (meaningOn scrutinee region scrutineeSafe)) (Safe.var _)
        fun path => (lefts path).1
      obtain ⟨rightCases, rightAt⟩ := codeCases_safe right (.var .head) _
        (region := region.rightCases (meaningOn scrutinee region scrutineeSafe)) (Safe.var _)
        fun path => (rights path).1
      refine ⟨Safe.sumCases scrutineeSafe leftCases rightCases,
        fun path point payload selected => ?_⟩
      cases path with
      | left path =>
          exact (sumCasesOn_left _ _ _ _ scrutineeSafe leftCases point selected).trans
            ((leftAt path _ payload (varOn_apply _ _ _)).trans ((lefts path).2 _))
      | right path =>
          exact (sumCasesOn_right _ _ _ _ scrutineeSafe rightCases point selected).trans
            ((rightAt path _ payload (varOn_apply _ _ _)).trans ((rights path).2 _))

end Layout

namespace Records

variable {Γ : Syntax.Core.Ctx} (records : Records) (sites : Translate.Sites Γ records)
  (globals : (environment Γ).Carrier)

/-! ### Realization at each type former -/

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_unit (value : (Types.space .unit).Carrier) :
    records.realize sites globals .unit value = value := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_bool (value : (Types.space .bool).Carrier) :
    records.realize sites globals .bool value = value := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_atom (value : (Types.space .atom).Carrier) :
    records.realize sites globals .atom value = value := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_nat (value : (Types.space .nat).Carrier) :
    records.realize sites globals .nat value = value := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_real {domain : Syntax.Type.Domain}
    (value : (Types.space (.real domain)).Carrier) :
    records.realize sites globals (.real domain) value = value := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_index {shape : Syntax.Type.Shape}
    (value : (Types.space (.index shape)).Carrier) :
    records.realize sites globals (.index shape) value = value := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

theorem _root_.RePPL.Ch.Defun.Records.realize_product {left right : Syntax.Type.Ty}
    (value : (Types.space (records.ty (.product left right))).Carrier) :
    records.realize sites globals (.product left right) value =
      (records.realize sites globals left (Prod.fst value),
        records.realize sites globals right (Prod.snd value)) := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.globalsOf_cons (ty : Syntax.Type.Ty)
    (Δ : Syntax.Core.Ctx) (input : (environment (records.ctx ((ty :: Δ) ++ Γ))).Carrier) :
    records.globalsOf sites (ty :: Δ) input = records.globalsOf sites Δ input.2 := rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realizeEnv_cons (ty : Syntax.Type.Ty)
    (Δ : Syntax.Core.Ctx) (input : (environment (records.ctx ((ty :: Δ) ++ Γ))).Carrier) :
    records.realizeEnv sites (ty :: Δ) input =
      (records.realize sites (records.globalsOf sites Δ input.2) ty input.1,
        records.realizeEnv sites Δ input.2) := rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_inl {left right : Syntax.Type.Ty}
    (value : (Types.space (records.ty left)).Carrier) :
    records.realize sites globals (.sum left right) (.inl value) =
      .inl (records.realize sites globals left value) := by
  show records.realizeAt sites (.sum left right) (globals, .inl value) = _
  rw [Records.realizeAt] <;> rfl

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_inr {left right : Syntax.Type.Ty}
    (value : (Types.space (records.ty right)).Carrier) :
    records.realize sites globals (.sum left right) (.inr value) =
      .inr (records.realize sites globals right value) := by
  show records.realizeAt sites (.sum left right) (globals, .inr value) = _
  rw [Records.realizeAt] <;> rfl

theorem _root_.RePPL.Ch.Defun.Records.realize_sum_hom
    (globals : (environment Γ).Carrier) (left right : Syntax.Type.Ty) :
    records.realize sites globals (.sum left right) =
      Space.sumMap (records.realize sites globals left) (records.realize sites globals right) := by
  apply Hom.ext
  intro outcome
  cases outcome with
  | inl value => exact records.realize_inl sites globals value
  | inr value => exact records.realize_inr sites globals value

@[simp] theorem _root_.RePPL.Ch.Defun.Records.realize_tensor_apply {shape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (tensor : (Types.space (records.ty (.tensor shape element))).Carrier)
    (index : (Types.space (.index shape)).Carrier) :
    records.realize sites globals (.tensor shape element) tensor index =
      records.realize sites globals element (tensor index) := by
  rw [Records.realize_apply, Records.realizeAt] <;> rfl

/-- A tree is realized field by field, keeping its shape. -/
theorem _root_.RePPL.Ch.Defun.Records.realize_data {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    (tree : (Types.space (records.ty (.data children fields sort))).Carrier) :
    records.realize sites globals (.data children fields sort) tree =
      Probability.Tree.mapFields
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) field =>
          records.realizeFieldsAt sites fields sort ctor.val (globals, field))
        tree := by
  rw [Records.realize_apply, Records.realizeAt]
  rfl

theorem _root_.RePPL.Ch.Defun.Records.realize_list_encode {element : Syntax.Type.Ty}
    (values : List (Types.space (records.ty element)).Carrier) :
    records.realize sites globals (.list element) (FirstOrder.List.encode values) =
      FirstOrder.List.encode (values.map (records.realize sites globals element)) := by
  induction values with
  | nil =>
      erw [Records.realize_data]
      rw [FirstOrder.List.encode_nil, List.map_nil, FirstOrder.List.encode_nil,
        Probability.Tree.mapFields]
      apply congrArg (Probability.Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor => (Fields.fieldSpace (Syntax.List.Declaration.fields element) sort ctor.val).Carrier)
        (sort := 0) ⟨0, by decide⟩ ())
      funext index
      exact index.elim0
  | cons head tail holds =>
      erw [Records.realize_data] at holds ⊢
      rw [FirstOrder.List.encode_cons, Probability.Tree.mapFields,
        List.map_cons, FirstOrder.List.encode_cons]
      simp only [Syntax.Type.Ty.list.fields, Records.realizeFieldsAt, Records.realizeFieldListAt]
      apply congrArg (Probability.Tree.node (signature := Syntax.List.Schema.signature)
        (Field := fun sort ctor => (Fields.fieldSpace (Syntax.List.Declaration.fields element) sort ctor.val).Carrier)
        (sort := 0) ⟨1, by decide⟩ (records.realize sites globals element head))
      funext index
      rcases index with ⟨index, bound⟩
      cases index with
      | zero => exact holds
      | succ index =>
          change index + 1 < 1 at bound
          omega

theorem _root_.RePPL.Ch.Defun.Records.decode_realize_list {element : Syntax.Type.Ty}
    (values : (Types.space (records.ty (.list element))).Carrier) :
    FirstOrder.List.decode (records.realize sites globals (.list element) values) =
      (FirstOrder.List.decode values).map (records.realize sites globals element) := by
  rw [← FirstOrder.List.encode_decode values, Records.realize_list_encode,
    FirstOrder.List.decode_encode, FirstOrder.List.decode_encode]

/-- A constructor's children read by position commute with realizing them,
each read back at its source type. -/
theorem _root_.RePPL.Ch.Defun.Records.childrenAt_realize {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) :
    (head : Nat) →
      (rest : List Nat) →
      (same : records.ty (Syntax.Type.Ty.children child head rest) =
        Syntax.Type.Ty.children child' head rest) →
      (value : (Types.space (records.ty (Syntax.Type.Ty.children child head rest))).Carrier) →
      (index : Fin (head :: rest).length) →
      Ty.childrenAtHom child head rest index
          (records.realize sites globals (Syntax.Type.Ty.children child head rest) value) =
        records.realize sites globals (child ((head :: rest).get index))
          (Realize.castHom (childSame ((head :: rest).get index)).symm
            (Ty.childrenAtHom child' head rest index (Realize.castHom same value)))
  | head, [], same, value, ⟨0, _⟩ =>
      congrArg (records.realize sites globals (child head)).toFun
        (castHom_cancel (ty := records.ty (child head)) (other := child' head) same
          (childSame head).symm value).symm
  | _, [], _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | head, next :: rest, same, value, ⟨0, _⟩ =>
      have sameProduct : Syntax.Type.Ty.product (records.ty (child head))
            (records.ty (Syntax.Type.Ty.children child next rest)) =
          Syntax.Type.Ty.product (child' head) (Syntax.Type.Ty.children child' next rest) := same
      (congrArg Prod.fst
          (records.realize_product sites globals (left := child head)
            (right := Syntax.Type.Ty.children child next rest) value)).trans
        (congrArg (records.realize sites globals (child head)).toFun
          ((castHom_cancel (Syntax.Type.Ty.product.inj sameProduct).1 (childSame head).symm
              (Prod.fst value)).symm.trans
            (congrArg (Realize.castHom (childSame head).symm).toFun
              (castHom_fst sameProduct value).symm)))
  | head, next :: rest, same, value, ⟨position + 1, bound⟩ =>
      have sameProduct : Syntax.Type.Ty.product (records.ty (child head))
            (records.ty (Syntax.Type.Ty.children child next rest)) =
          Syntax.Type.Ty.product (child' head) (Syntax.Type.Ty.children child' next rest) := same
      (congrArg (Ty.childrenAtHom child next rest ⟨position, Nat.lt_of_succ_lt_succ bound⟩).toFun
          (congrArg Prod.snd
            (records.realize_product sites globals (left := child head)
              (right := Syntax.Type.Ty.children child next rest) value))).trans
        ((childrenAt_realize childSame next rest (Syntax.Type.Ty.product.inj sameProduct).2
            (Prod.snd value) ⟨position, Nat.lt_of_succ_lt_succ bound⟩).trans
          (congrArg
            (fun inner =>
              records.realize sites globals
                (child ((next :: rest).get ⟨position, Nat.lt_of_succ_lt_succ bound⟩))
                (Realize.castHom
                  (childSame ((next :: rest).get ⟨position, Nat.lt_of_succ_lt_succ bound⟩)).symm
                  (Ty.childrenAtHom child' next rest ⟨position, Nat.lt_of_succ_lt_succ bound⟩
                    inner)))
            (castHom_snd sameProduct value).symm))

/-- A constructor's part of a layer opens to its realized field and children. -/
theorem _root_.RePPL.Ch.Defun.Records.openPart_realize {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      (same : records.ty (Syntax.Type.Ty.part child kids field) =
        Syntax.Type.Ty.part child' kids (records.ty field)) →
      (value : (Types.space (records.ty (Syntax.Type.Ty.part child kids field))).Carrier) →
      Ty.openPartHom child kids field
          (records.realize sites globals (Syntax.Type.Ty.part child kids field) value) =
        (records.realize sites globals field
            (Prod.fst (Ty.openPartHom child' kids (records.ty field) (Realize.castHom same value))),
          fun index =>
            records.realize sites globals (child (kids.get index))
              (Realize.castHom (childSame (kids.get index)).symm
                (Prod.snd
                  (Ty.openPartHom child' kids (records.ty field) (Realize.castHom same value))
                  index)))
  | [], _, _, _ => Prod.ext rfl (funext fun index => index.elim0)
  | head :: rest, field, same, value =>
      have sameProduct : Syntax.Type.Ty.product (records.ty field)
            (records.ty (Syntax.Type.Ty.children child head rest)) =
          Syntax.Type.Ty.product (records.ty field) (Syntax.Type.Ty.children child' head rest) :=
        same
      have realized := records.realize_product sites globals (left := field)
        (right := Syntax.Type.Ty.children child head rest) value
      Prod.ext
        ((congrArg Prod.fst realized).trans (congrArg (records.realize sites globals field).toFun
          ((castHom_fst sameProduct value).trans (castHom_self _ _)).symm))
        (funext fun index =>
          (congrArg (Ty.childrenAtHom child head rest index).toFun
              (congrArg Prod.snd realized)).trans
            ((records.childrenAt_realize sites globals childSame head rest
                (Syntax.Type.Ty.product.inj sameProduct).2 (Prod.snd value) index).trans
              (congrArg
                (fun inner =>
                  records.realize sites globals (child ((head :: rest).get index))
                    (Realize.castHom (childSame ((head :: rest).get index)).symm
                      (Ty.childrenAtHom child' head rest index inner)))
                (castHom_snd sameProduct value).symm)))

/-- One sort's layer opens to Probability's layer of its realized fields and
children: realizing commutes with opening the translated layer. -/
private def _root_.RePPL.Ch.Defun.Records.realizeListAlgebra {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True) (fun _ => True) (fun {ctors} list =>
      (same : records.ty (Syntax.Type.Ty.sumOf (list.parts child)) =
          Syntax.Type.Ty.sumOf ((Records.translateFieldList records.record list).parts child')) →
        (value : (Types.space (records.ty (Syntax.Type.Ty.sumOf (list.parts child)))).Carrier) →
        FieldList.openLayerHom child list
            (records.realize sites globals (Syntax.Type.Ty.sumOf (list.parts child)) value) =
          let opened := FieldList.openLayerHom child'
            (Records.translateFieldList records.record list) (Realize.castHom same value)
          ⟨opened.1,
            (records.realizeFieldListAt sites list opened.1.val (globals, Prod.fst opened.2),
              fun index =>
                records.realize sites globals (child ((ctors.get opened.1).get index))
                  (Realize.castHom (childSame ((ctors.get opened.1).get index)).symm
                    (Prod.snd opened.2 index)))⟩) where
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
  fieldsNil := trivial
  fieldsCons := fun _ _ _ _ => trivial
  listNil := fun _ value =>
    (show (Types.space (Syntax.Type.Ty.sumOf [])).Carrier from value).1.elim0
  listCons := fun {kids _} field tail _ tailIH => by
    cases tail with
    | nil =>
        intro same value
        show (⟨⟨0, Nat.succ_pos _⟩,
            Ty.openPartHom child kids field
              (records.realize sites globals (Syntax.Type.Ty.part child kids field) value)⟩ :
            (Space.sigma (FieldList.layerFamily child
              (Syntax.Type.FieldList.cons (children := kids) field .nil))).Carrier) = _
        rw [records.openPart_realize sites globals childSame kids field same value]
        refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
        show _ = records.realizeFieldListAt sites
            (Syntax.Type.FieldList.cons (children := kids) field .nil) 0 (globals, _)
        rw [Records.realizeFieldListAt]
        rfl
    | @cons other others next rest =>
        intro same value
        have sameSum : Syntax.Type.Ty.sum (records.ty (Syntax.Type.Ty.part child kids field))
              (records.ty (Syntax.Type.Ty.sumOf
                ((Syntax.Type.FieldList.cons (children := other) next rest).parts child))) =
            Syntax.Type.Ty.sum (Syntax.Type.Ty.part child' kids (records.ty field))
              (Syntax.Type.Ty.sumOf
                ((Records.translateFieldList records.record
                    (Syntax.Type.FieldList.cons (children := other) next rest)).parts
                  child')) := same
        have split := Syntax.Type.Ty.sum.inj sameSum
        cases value with
        | inl value =>
            show FieldList.openLayerHom child
                (Syntax.Type.FieldList.cons (children := kids) field
                  (Syntax.Type.FieldList.cons (children := other) next rest))
                (records.realize sites globals
                  (.sum (Syntax.Type.Ty.part child kids field)
                    (Syntax.Type.Ty.sumOf
                      ((Syntax.Type.FieldList.cons (children := other) next rest).parts child)))
                  (Sum.inl value)) =
              let opened := FieldList.openLayerHom child'
                (Records.translateFieldList records.record
                  (Syntax.Type.FieldList.cons (children := kids) field
                    (Syntax.Type.FieldList.cons (children := other) next rest)))
                (Realize.castHom
                  (ty := Syntax.Type.Ty.sum (records.ty (Syntax.Type.Ty.part child kids field))
                    (records.ty (Syntax.Type.Ty.sumOf
                      ((Syntax.Type.FieldList.cons (children := other) next rest).parts child))))
                  same (Sum.inl value))
              ⟨opened.1,
                (records.realizeFieldListAt sites
                    (Syntax.Type.FieldList.cons (children := kids) field
                      (Syntax.Type.FieldList.cons (children := other) next rest))
                    opened.1.val (globals, Prod.fst opened.2),
                  fun index =>
                    records.realize sites globals
                      (child (((kids :: other :: others).get opened.1).get index))
                      (Realize.castHom
                        (childSame (((kids :: other :: others).get opened.1).get index)).symm
                        (Prod.snd opened.2 index)))⟩
            rw [Records.realize_inl]
            erw [castHom_inl sameSum value]
            show (⟨⟨0, Nat.succ_pos _⟩,
                Ty.openPartHom child kids field
                  (records.realize sites globals (Syntax.Type.Ty.part child kids field) value)⟩ :
                (Space.sigma (FieldList.layerFamily child
                  (Syntax.Type.FieldList.cons (children := kids) field
                    (Syntax.Type.FieldList.cons (children := other) next rest)))).Carrier) = _
            rw [records.openPart_realize sites globals childSame kids field split.1 value]
            refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
            show _ = records.realizeFieldListAt sites
                (Syntax.Type.FieldList.cons (children := kids) field
                  (Syntax.Type.FieldList.cons (children := other) next rest))
                0 (globals, _)
            rw [Records.realizeFieldListAt]
            rfl
        | inr value =>
            show FieldList.openLayerHom child
                (Syntax.Type.FieldList.cons (children := kids) field
                  (Syntax.Type.FieldList.cons (children := other) next rest))
                (records.realize sites globals
                  (.sum (Syntax.Type.Ty.part child kids field)
                    (Syntax.Type.Ty.sumOf
                      ((Syntax.Type.FieldList.cons (children := other) next rest).parts child)))
                  (Sum.inr value)) =
              let opened := FieldList.openLayerHom child'
                (Records.translateFieldList records.record
                  (Syntax.Type.FieldList.cons (children := kids) field
                    (Syntax.Type.FieldList.cons (children := other) next rest)))
                (Realize.castHom
                  (ty := Syntax.Type.Ty.sum (records.ty (Syntax.Type.Ty.part child kids field))
                    (records.ty (Syntax.Type.Ty.sumOf
                      ((Syntax.Type.FieldList.cons (children := other) next rest).parts child))))
                  same (Sum.inr value))
              ⟨opened.1,
                (records.realizeFieldListAt sites
                    (Syntax.Type.FieldList.cons (children := kids) field
                      (Syntax.Type.FieldList.cons (children := other) next rest))
                    opened.1.val (globals, Prod.fst opened.2),
                  fun index =>
                    records.realize sites globals
                      (child (((kids :: other :: others).get opened.1).get index))
                      (Realize.castHom
                        (childSame (((kids :: other :: others).get opened.1).get index)).symm
                        (Prod.snd opened.2 index)))⟩
            rw [Records.realize_inr]
            erw [castHom_inr sameSum value]
            show FieldList.shiftHom child field
                (Syntax.Type.FieldList.cons (children := other) next rest)
                (FieldList.openLayerHom child
                  (Syntax.Type.FieldList.cons (children := other) next rest)
                  (records.realize sites globals
                    (Syntax.Type.Ty.sumOf
                      ((Syntax.Type.FieldList.cons (children := other) next rest).parts child))
                    value)) = _
            rw [tailIH split.2 value]
            erw [show ∀ shifted, FieldList.openLayerHom child'
                (Records.translateFieldList records.record
                  (Syntax.Type.FieldList.cons (children := kids) field (Syntax.Type.FieldList.cons (children := other) next rest)))
                (Sum.inr shifted) =
              FieldList.shiftHom child' (records.ty field)
                (Records.translateFieldList records.record (Syntax.Type.FieldList.cons (children := other) next rest))
                (FieldList.openLayerHom child'
                  (Records.translateFieldList records.record (Syntax.Type.FieldList.cons (children := other) next rest)) shifted)
              from fun _ => rfl]
            generalize FieldList.openLayerHom child'
              (Records.translateFieldList records.record (Syntax.Type.FieldList.cons (children := other) next rest)) (Realize.castHom split.2 value) = opened
            obtain ⟨⟨ctor, bound⟩, opened⟩ := opened
            refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
            show _ = records.realizeFieldListAt sites
                (Syntax.Type.FieldList.cons (children := kids) field
                  (Syntax.Type.FieldList.cons (children := other) next rest))
                (ctor + 1) (globals, _)
            rw [Records.realizeFieldListAt]
            rfl

theorem _root_.RePPL.Ch.Defun.Records.openLayer_realize {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (same : records.ty (Syntax.Type.Ty.sumOf (list.parts child)) =
        Syntax.Type.Ty.sumOf ((Records.translateFieldList records.record list).parts child')) →
      (value : (Types.space (records.ty (Syntax.Type.Ty.sumOf (list.parts child)))).Carrier) →
      FieldList.openLayerHom child list
          (records.realize sites globals (Syntax.Type.Ty.sumOf (list.parts child)) value) =
        let opened := FieldList.openLayerHom child' (Records.translateFieldList records.record list)
          (Realize.castHom same value)
        ⟨opened.1,
          (records.realizeFieldListAt sites list opened.1.val (globals, Prod.fst opened.2),
            fun index =>
              records.realize sites globals (child ((ctors.get opened.1).get index))
                (Realize.castHom (childSame ((ctors.get opened.1).get index)).symm
                  (Prod.snd opened.2 index)))⟩ :=
  fun list =>
    Syntax.Type.Fold.TyFold.walkList (Records.realizeListAlgebra records sites globals childSame)
      list

/-- A translated declaration's layer, opened to Probability's form, realized: each
field through `realizeFieldsAt` and each child at its source type. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeLayer {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) (sort : Nat)
    (layer : (Space.treeLayer
      (Fields.signatureFields (Records.translateFields records.record fields))
      (fun sort => Types.space (child' sort)) sort).Carrier) :
    (Space.treeLayer (Fields.signatureFields fields) (fun sort => Types.space (child sort))
      sort).Carrier :=
  ⟨layer.1,
    (records.realizeFieldsAt sites fields sort layer.1.val (globals, Prod.fst layer.2),
      fun index =>
        records.realize sites globals
          (child ((Syntax.Type.Children.signature children).childSort sort layer.1 index))
          (Realize.castHom
            (childSame
              ((Syntax.Type.Children.signature children).childSort sort layer.1 index)).symm
            (Prod.snd layer.2 index)))⟩

/-- A declaration's layer opens to Probability's layer of its realized fields and
children. -/
private def _root_.RePPL.Ch.Defun.Records.realizeFieldsAlgebra {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {_children} fields =>
        (sort : Nat) →
          (same : records.ty (fields.layerOver child sort) =
            (Records.translateFields records.record fields).layerOver child' sort) →
          (value : (Types.space (records.ty (fields.layerOver child sort))).Carrier) →
          Fields.openLayerHom child fields sort
              (records.realize sites globals (fields.layerOver child sort) value) =
            records.realizeLayer sites globals fields childSame sort
              (Fields.openLayerHom child' (Records.translateFields records.record fields) sort
                (Realize.castHom same value)))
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
  fieldsNil := fun _ _ value =>
    (show (Types.space (Syntax.Type.Ty.sumOf [])).Carrier from value).1.elim0
  fieldsCons := fun head tail _ rest sort same value => by
    cases sort with
    | zero =>
        refine (Records.openLayer_realize records sites globals childSame head same value).trans ?_
        refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
        dsimp only [Records.realizeLayer]
        rw [Records.realizeFieldsAt]
        rfl
    | succ sort =>
        refine (rest sort same value).trans ?_
        refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
        dsimp only [Records.realizeLayer]
        rw [Records.realizeFieldsAt]
        rfl
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem _root_.RePPL.Ch.Defun.Records.openLayerFields_realize {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (same : records.ty (fields.layerOver child sort) =
        (Records.translateFields records.record fields).layerOver child' sort) →
      (value : (Types.space (records.ty (fields.layerOver child sort))).Carrier) →
      Fields.openLayerHom child fields sort
          (records.realize sites globals (fields.layerOver child sort) value) =
        records.realizeLayer sites globals fields childSame sort
          (Fields.openLayerHom child' (Records.translateFields records.record fields) sort
            (Realize.castHom same value)) :=
  fun fields =>
    Syntax.Type.Fold.TyFold.walkFields
      (Records.realizeFieldsAlgebra records sites globals childSame) fields

/-- Closing a translated Probability layer and realizing it realizes the layer and
closes it. -/
theorem _root_.RePPL.Ch.Defun.Records.closeLayerFields_realize {child child' : Nat → Syntax.Type.Ty}
    (childSame : ∀ sort, records.ty (child sort) = child' sort) {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (same : records.ty (fields.layerOver child sort) =
      (Records.translateFields records.record fields).layerOver child' sort)
    (layer : (Space.treeLayer
      (Fields.signatureFields (Records.translateFields records.record fields))
      (fun sort => Types.space (child' sort)) sort).Carrier) :
    records.realize sites globals (fields.layerOver child sort)
        (Realize.castHom same.symm
          (Fields.closeLayerHom child' (Records.translateFields records.record fields) sort
            layer)) =
      Fields.closeLayerHom child fields sort
        (records.realizeLayer sites globals fields childSame sort layer) := by
  have opened := Records.openLayerFields_realize records sites globals childSame fields sort same
    (Realize.castHom same.symm
      (Fields.closeLayerHom child' (Records.translateFields records.record fields) sort layer))
  rw [castHom_apply_symm, Fields.openLayer_closeLayer] at opened
  rw [← opened, Fields.closeLayer_openLayer]

/-- Rolling a translated layer and realizing the tree realizes the layer and
rolls it. -/
@[trust_claim] theorem _root_.RePPL.Ch.Defun.Records.realize_roll {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (value : (Types.space (records.ty (Syntax.Type.Ty.layer children fields sort))).Carrier) :
    records.realize sites globals (.data children fields sort)
        (Data.roll (Records.translateFields records.record fields) sort
          (Realize.castHom (Records.translate_layer records.record children fields sort) value)) =
      Data.roll fields sort
        (records.realize sites globals (Syntax.Type.Ty.layer children fields sort) value) := by
  show _ = Space.treeRoll (Fields.signatureFields fields) sort
      (Fields.openLayerHom (.data children fields) fields sort
        (records.realize sites globals (fields.layerOver (.data children fields) sort) value))
  rw [Records.openLayerFields_realize records sites globals
      (child' := .data children (Records.translateFields records.record fields)) (fun _ => rfl)
      fields sort (Records.translate_layer records.record children fields sort) value]
  simp only [Records.realizeLayer, Records.realize_data]
  rfl

/-- Unrolling a translated tree and realizing its layer realizes the tree and
unrolls it. -/
@[trust_claim] theorem _root_.RePPL.Ch.Defun.Records.realize_unroll
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat)
    (tree : (Types.space (records.ty (.data children fields sort))).Carrier) :
    records.realize sites globals (Syntax.Type.Ty.layer children fields sort)
        (Realize.castHom (Records.translate_layer records.record children fields sort).symm
          (Data.unroll (Records.translateFields records.record fields) sort tree)) =
      Data.unroll fields sort
        (records.realize sites globals (.data children fields sort) tree) := by
  have rolled : Data.roll (Records.translateFields records.record fields) sort
        (Data.unroll (Records.translateFields records.record fields) sort tree) = tree :=
    congrArg (fun morphism : Hom _ _ => morphism tree) (Data.roll_unroll _ sort)
  have back : ∀ layer, Data.unroll fields sort (Data.roll fields sort layer) = layer := fun layer =>
    congrArg (fun morphism : Hom _ _ => morphism layer) (Data.unroll_roll fields sort)
  calc
    _ = Data.unroll fields sort
        (Data.roll fields sort
          (records.realize sites globals (Syntax.Type.Ty.layer children fields sort)
            (Realize.castHom (Records.translate_layer records.record children fields sort).symm
              (Data.unroll (Records.translateFields records.record fields) sort tree)))) :=
      (back _).symm
    _ = Data.unroll fields sort
        (records.realize sites globals (.data children fields sort)
          (Data.roll (Records.translateFields records.record fields) sort
            (Realize.castHom (Records.translate_layer records.record children fields sort)
              (Realize.castHom (Records.translate_layer records.record children fields sort).symm
                (Data.unroll (Records.translateFields records.record fields) sort tree))))) := by
      rw [Records.realize_roll]
    _ = _ := by rw [castHom_apply_symm, rolled]

theorem _root_.RePPL.Ch.Defun.Records.realize_arrow (argument result : Syntax.Type.Ty)
    (value : (Types.space (records.ty (.arrow argument result))).Carrier) :
    records.realize sites globals (.arrow argument result) value =
      records.closureAt sites (.arrow argument result) (fun ty _ => records.realizeAt sites ty)
        (globals, value) := by
  rw [Records.realize_apply, Records.realizeAt]

theorem _root_.RePPL.Ch.Defun.Records.realize_thunk (grade : Syntax.Type.Grade)
    (result : Syntax.Type.Ty) (value : (Types.space (records.ty (.thunk grade result))).Carrier) :
    records.realize sites globals (.thunk grade result) value =
      records.closureAt sites (.thunk grade result) (fun ty _ => records.realizeAt sites ty)
        (globals, value) := by
  rw [Records.realize_apply, Records.realizeAt]

/-- A record of a key with sites is realized site by site. -/
theorem _root_.RePPL.Ch.Defun.Records.closureAt_located (key : Records.Key)
    {layout : Records.Layout} (located : records.layout key = some layout)
    (below : ∀ ty,
      Records.level records.rank ty ≤ records.rank key →
        Hom (Space.product (environment Γ) (Types.space (records.ty ty))) (Types.space ty)) :
    records.closureAt sites key below =
      Hom.comp
        (layout.copairAt records.ty fun path =>
          records.siteAt sites key located path
            (Realize.realizeCapturesAt records.ty path.captures fun ty mem =>
              below ty (records.ranked located path ty mem)))
        (Space.productMap (Hom.identity _) (Realize.castHom (records.record_some located))) := by
  unfold Records.closureAt
  split
  · next missing => exact nomatch missing.symm.trans located
  · next other same =>
      obtain rfl : other = layout := Option.some.inj (same.symm.trans located)
      rfl

/-- A site's record value is safe wherever its payload is. -/
theorem _root_.RePPL.Ch.Defun.Records.safe_inject {context : Syntax.Core.Ctx} {key : Records.Key}
    {layout : Records.Layout} (located : records.layout key = some layout) (path : layout.Path)
    {payload : Syntax.Core.Val context (Records.tuple (path.captures.map records.ty))}
    {region : Region context} (safe : Safe payload region) :
    Safe (records.inject located path payload) region :=
  safe_castVal _ (Records.Layout.safe_inject records.ty path safe)

/-- A record value that holds a site's payload realizes as the site's closure
at that payload. -/
theorem _root_.RePPL.Ch.Defun.Records.closureAt_embed (key : Records.Key) {layout : Records.Layout}
    (located : records.layout key = some layout) (path : layout.Path)
    (below : ∀ ty,
      Records.level records.rank ty ≤ records.rank key →
        Hom (Space.product (environment Γ) (Types.space (records.ty ty))) (Types.space ty))
    (payload : (Types.space (Records.tuple (path.captures.map records.ty))).Carrier) :
    records.closureAt sites key below
        (globals,
          Realize.castHom (records.record_some located).symm
            (Records.Layout.embed records.ty path payload)) =
      records.siteAt sites key located path
        (Realize.realizeCapturesAt records.ty path.captures fun ty mem =>
          below ty (records.ranked located path ty mem))
        (globals, payload) := by
  rw [records.closureAt_located sites key located]
  show (layout.copairAt records.ty fun path =>
        records.siteAt sites key located path
          (Realize.realizeCapturesAt records.ty path.captures fun ty mem =>
            below ty (records.ranked located path ty mem)))
      (globals,
        Realize.castHom (records.record_some located)
          (Realize.castHom (records.record_some located).symm
            (Records.Layout.embed records.ty path payload))) = _
  rw [castHom_apply_symm]
  exact Records.Layout.copairAt_embed records.ty path _ globals payload

/-- A site's record realizes as the site's closure at its realized payload. -/
theorem _root_.RePPL.Ch.Defun.Records.closureAt_inject {context : Syntax.Core.Ctx}
    {key : Records.Key} {layout : Records.Layout} (located : records.layout key = some layout)
    (path : layout.Path)
    (below : ∀ ty,
      Records.level records.rank ty ≤ records.rank key →
        Hom (Space.product (environment Γ) (Types.space (records.ty ty))) (Types.space ty))
    (payload : Syntax.Core.Val context (Records.tuple (path.captures.map records.ty)))
    {region : Region context} (safe : Safe payload region)
    (injected : Safe (records.inject located path payload) region) (point : region.space.Carrier) :
    records.closureAt sites key below
        (globals, meaningOn (records.inject located path payload) region injected point) =
      records.siteAt sites key located path
        (Realize.realizeCapturesAt records.ty path.captures fun ty mem =>
          below ty (records.ranked located path ty mem))
        (globals, meaningOn payload region safe point) := by
  have unfolded : meaningOn (records.inject located path payload) region injected point =
      Realize.castHom (records.record_some located).symm
        (Records.Layout.embed records.ty path (meaningOn payload region safe point)) :=
    (meaningOn_castVal _ _ (Records.Layout.safe_inject records.ty path safe) injected point).trans
      (congrArg _ (Records.Layout.meaningOn_inject records.ty path payload safe _ point))
  rw [unfolded]
  exact records.closureAt_embed sites globals key located path below _

/-! ### Closure-free types -/

mutual
/-- At a closure-free type, realization reads no closure. -/
theorem _root_.RePPL.Ch.Defun.Records.realize_of_closureFree :
    (ty : Syntax.Type.Ty) →
      (free : Records.closureFree ty = true) →
      records.realize sites globals ty = records.realizeFree ty free
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real _, _ | .index _, _ =>
      Hom.ext
        fun value => by rw [Records.realize_apply, Records.realizeAt, Records.realizeFree] <;> rfl
  | .product left right, free =>
      Hom.ext fun value => by
        rw [Records.realize_product, realize_of_closureFree left (Bool.and_eq_true_iff.mp free).1,
          realize_of_closureFree right (Bool.and_eq_true_iff.mp free).2]
        rfl
  | .sum left right, free =>
      Hom.ext fun value => by
        cases value with
        | inl value =>
            rw [Records.realize_inl, realize_of_closureFree left (Bool.and_eq_true_iff.mp free).1]
            rfl
        | inr value =>
            rw [Records.realize_inr, realize_of_closureFree right (Bool.and_eq_true_iff.mp free).2]
            rfl
  | .arrow _ _, free => absurd free Bool.false_ne_true
  | .tensor _ element, free =>
      Hom.ext fun tensor => Hom.ext fun index => by
        rw [Records.realize_tensor_apply, realize_of_closureFree element free]
        rfl
  | .thunk _ _, free => absurd free Bool.false_ne_true
  | .data _ fields _, free =>
      Hom.ext fun value => by
        rw [Records.realize_apply, Records.realizeAt]
        show Probability.Tree.mapFields _ value = Probability.Tree.mapFields _ value
        congr 1
        funext sort ctor field
        exact realizeFields_of_closureFree fields free sort ctor.val field
/-- At a closure-free declaration, a field's realization reads no closure. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeFields_of_closureFree :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (free : Records.fieldsClosureFree fields = true) →
      (sort ctor : Nat) →
      ∀ field,
        records.realizeFieldsAt sites fields sort ctor (globals, field) =
          records.realizeFreeFields fields free sort ctor field
  | _, .nil, _, _, _, _ => by rw [Records.realizeFieldsAt]; rfl
  | _, .cons head _, free, 0, ctor, field => by
      rw [Records.realizeFieldsAt]
      exact realizeFieldList_of_closureFree head _ ctor field
  | _, .cons _ tail, free, sort + 1, ctor, field => by
      rw [Records.realizeFieldsAt]
      exact realizeFields_of_closureFree tail _ sort ctor field
/-- At a closure-free sort, a field's realization reads no closure. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeFieldList_of_closureFree :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      (free : Records.fieldListClosureFree fields = true) →
      (ctor : Nat) →
      ∀ field,
        records.realizeFieldListAt sites fields ctor (globals, field) =
          records.realizeFreeFieldList fields free ctor field
  | _, .nil, _, _, _ => by rw [Records.realizeFieldListAt]; rfl
  | _, .cons field _, free, 0, value => by
      rw [Records.realizeFieldListAt, ← Records.realize_apply]
      exact congrArg (fun morphism => Hom.toFun morphism value)
        (realize_of_closureFree field (Bool.and_eq_true_iff.mp free).1)
  | _, .cons _ tail, free, ctor + 1, value => by
      rw [Records.realizeFieldListAt]
      exact realizeFieldList_of_closureFree tail _ ctor value
end

mutual
/-- At a closure-free type, realization is the cast along the type's
translation to itself. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeFree_eq_castHom :
    (ty : Syntax.Type.Ty) →
      (free : Records.closureFree ty = true) →
      records.realizeFree ty free =
        Realize.castHom (Records.translate_of_closureFree records.record free)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real _, _ | .index _, _ => rfl
  | .product left right, free => by
      rw [Records.realizeFree, realizeFree_eq_castHom left (Bool.and_eq_true_iff.mp free).1,
        realizeFree_eq_castHom right (Bool.and_eq_true_iff.mp free).2]
      exact (castHom_product _ _ _).symm
  | .sum left right, free => by
      rw [Records.realizeFree, realizeFree_eq_castHom left (Bool.and_eq_true_iff.mp free).1,
        realizeFree_eq_castHom right (Bool.and_eq_true_iff.mp free).2]
      exact (castHom_sum _ _ _).symm
  | .arrow _ _, free => absurd free Bool.false_ne_true
  | .tensor _ element, free => by
      rw [Records.realizeFree, realizeFree_eq_castHom element free]
      exact (castHom_tensor _ _).symm
  | .thunk _ _, free => absurd free Bool.false_ne_true
  | .data _ fields _, free => by
      rw [castHom_data
          (Records.translateFields_of_closureFree records.record (fields := fields) free)]
      show Space.treeMap _ _ = Space.treeMap _ _
      congr 1
      funext sort ctor
      exact realizeFreeFields_eq_castHom fields free sort ctor.val
/-- At a closure-free declaration, a field's realization is the cast along the
fields' translation to themselves. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeFreeFields_eq_castHom :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (free : Records.fieldsClosureFree fields = true) →
      (sort ctor : Nat) →
      records.realizeFreeFields fields free sort ctor =
        Realize.castFieldsHom (Records.translateFields_of_closureFree records.record free) sort ctor
  | _, .nil, _, _, _ => rfl
  | _, .cons head _, free, 0, ctor =>
      (realizeFreeFieldList_eq_castHom head (Bool.and_eq_true_iff.mp free).1 ctor).trans
        (castFieldsHom_zero
          (Records.translateFieldList_of_closureFree records.record
            (Bool.and_eq_true_iff.mp free).1)
          (Records.translateFields_of_closureFree records.record (Bool.and_eq_true_iff.mp free).2)
          (Records.translateFields_of_closureFree records.record free) ctor).symm
  | _, .cons _ tail, free, sort + 1, ctor =>
      (realizeFreeFields_eq_castHom tail (Bool.and_eq_true_iff.mp free).2 sort ctor).trans
        (castFieldsHom_succ
          (Records.translateFieldList_of_closureFree records.record
            (Bool.and_eq_true_iff.mp free).1)
          (Records.translateFields_of_closureFree records.record (Bool.and_eq_true_iff.mp free).2)
          (Records.translateFields_of_closureFree records.record free) sort ctor).symm
/-- At a closure-free sort, a field's realization is the cast along the fields'
translation to themselves. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeFreeFieldList_eq_castHom :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      (free : Records.fieldListClosureFree fields = true) →
      (ctor : Nat) →
      records.realizeFreeFieldList fields free ctor =
        Realize.castFieldListHom (Records.translateFieldList_of_closureFree records.record free)
          ctor
  | _, .nil, _, _ => rfl
  | _, .cons field _, free, 0 =>
      (realizeFree_eq_castHom field (Bool.and_eq_true_iff.mp free).1).trans (castFieldListHom_zero
        (Records.translate_of_closureFree records.record (Bool.and_eq_true_iff.mp free).1)
        (Records.translateFieldList_of_closureFree records.record (Bool.and_eq_true_iff.mp free).2)
        (Records.translateFieldList_of_closureFree records.record free)).symm
  | _, .cons _ tail, free, ctor + 1 =>
      (realizeFreeFieldList_eq_castHom tail (Bool.and_eq_true_iff.mp free).2 ctor).trans
        (castFieldListHom_succ
          (Records.translate_of_closureFree records.record (Bool.and_eq_true_iff.mp free).1)
          (Records.translateFieldList_of_closureFree records.record
            (Bool.and_eq_true_iff.mp free).2)
          (Records.translateFieldList_of_closureFree records.record free) ctor).symm
end

/-! ### Environments -/

/-- A translated environment of a payload's captures over the program context. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.payloadEnv :
    (captures : Syntax.Core.Ctx) →
      (Types.space (Records.tuple (captures.map records.ty))).Carrier →
      (environment (records.ctx Γ)).Carrier →
      (environment (records.ctx (captures ++ Γ))).Carrier
  | [], _, globals => globals
  | _ :: captures, payload, globals =>
      (Prod.fst payload, payloadEnv captures (Prod.snd payload) globals)

theorem _root_.RePPL.Ch.Defun.Records.suffix_payloadEnv :
    (captures : Syntax.Core.Ctx) →
      (payload : (Types.space (Records.tuple (captures.map records.ty))).Carrier) →
      (globals : (environment (records.ctx Γ)).Carrier) →
      records.suffix (Γ := Γ) captures (records.payloadEnv captures payload globals) = globals
  | [], _, _ => rfl
  | _ :: captures, payload, globals => suffix_payloadEnv captures (Prod.snd payload) globals

/-- A local of the program context reads its realization. -/
theorem _root_.RePPL.Ch.Defun.Records.lookup_realizeGlobals :
    (context : Syntax.Core.Ctx) →
      (free : ∀ ty ∈ context, Records.closureFree ty = true) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var context ty) →
      (input : (environment (records.ctx context)).Carrier) →
      lookup boundVar (records.realizeGlobals context free input) =
        records.realize sites globals ty (lookup (records.var boundVar) input)
  | _ :: _, free, _, .head, input =>
      (congrArg (fun morphism => morphism (Prod.fst input))
        (records.realize_of_closureFree sites globals _ (free _ (.head _)))).symm
  | _ :: context, free, _, .tail boundVar, input =>
      lookup_realizeGlobals context (fun other mem => free other (.tail _ mem)) boundVar
        (Prod.snd input)

/-- A variable of a realized environment reads its translated variable,
realized. -/
theorem _root_.RePPL.Ch.Defun.Records.lookup_realizeLocals :
    (Δ : Syntax.Core.Ctx) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var (Δ ++ Γ) ty) →
      (input : (environment (records.ctx (Δ ++ Γ))).Carrier) →
      lookup boundVar (records.realizeLocals sites globals Δ input) =
        records.realize sites globals ty (lookup (records.var boundVar) input)
  | [], _, boundVar, input =>
      records.lookup_realizeGlobals sites globals Γ sites.globals boundVar input
  | _ :: _, _, .head, _ => rfl
  | _ :: Δ, _, .tail boundVar, input => lookup_realizeLocals Δ boundVar (Prod.snd input)

/-- A program-context variable read beneath realized locals. -/
theorem _root_.RePPL.Ch.Defun.Records.lookup_globalVar :
    (Δ : Syntax.Core.Ctx) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var Γ ty) →
      (input : (environment (records.ctx (Δ ++ Γ))).Carrier) →
      lookup (Translate.globalVar Δ boundVar) (records.realizeLocals sites globals Δ input) =
        lookup boundVar (records.realizeGlobals Γ sites.globals (records.suffix (Γ := Γ) Δ input))
  | [], _, _, _ => rfl
  | _ :: Δ, _, boundVar, input => lookup_globalVar Δ boundVar (Prod.snd input)

/-- A translated program-context variable read beneath translated locals. -/
theorem _root_.RePPL.Ch.Defun.Records.lookup_translatedGlobal :
    (Δ : Syntax.Core.Ctx) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var (records.ctx Γ) ty) →
      (input : (environment (records.ctx (Δ ++ Γ))).Carrier) →
      lookup (records.globalVar Δ boundVar) input =
        lookup boundVar (records.suffix (Γ := Γ) Δ input)
  | [], _, _, _ => rfl
  | _ :: Δ, _, boundVar, input => lookup_translatedGlobal Δ boundVar (Prod.snd input)

/-- A site's payload is safe on every region. -/
theorem _root_.RePPL.Ch.Defun.Records.safe_payload {Δ : Syntax.Core.Ctx}
    {region : Region (records.ctx (Δ ++ Γ))} :
    {captures : Syntax.Core.Ctx} →
      (cs : Translate.Captures Δ captures) →
      Safe (records.payload Γ cs) region
  | [], .nil => Safe.unit
  | _ :: _, .cons _ rest => Safe.pair (Safe.var _) (safe_payload rest)

/-- A site's payload with a capture means the capture's entry beside the rest's
payload. -/
theorem _root_.RePPL.Ch.Defun.Records.meaning_payload_cons {Δ captures : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (boundLocal : Syntax.Core.Var Δ ty) (rest : Translate.Captures Δ captures)
    (safe : Safe (records.payload Γ (.cons boundLocal rest)) Measure.Set.univ)
    (input : (environment (records.ctx (Δ ++ Γ))).Carrier) :
    meaning (records.payload Γ (.cons boundLocal rest)) safe input =
      (lookup (records.var (Translate.localVar Γ boundLocal)) input,
        meaning (records.payload Γ rest) (records.safe_payload rest) input) :=
  (pair_apply _ _ safe (Safe.var _) (records.safe_payload rest) input).trans
    (congrArg (·, _) (var_apply _ _ input))

/-- A site body's renaming from its captures reads, in a realized environment,
the realized payload and the program context. -/
theorem _root_.RePPL.Ch.Defun.Records.lookup_renaming {Δ : Syntax.Core.Ctx}
    (input : (environment (records.ctx (Δ ++ Γ))).Carrier) :
    {captures : Syntax.Core.Ctx} →
      (cs : Translate.Captures Δ captures) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var (captures ++ Γ) ty) →
      lookup (cs.toRenaming Γ boundVar) (records.realizeLocals sites globals Δ input) =
        lookup boundVar
          (Realize.appendEnv Γ captures
            (Realize.realizeCapturesAt records.ty captures (fun ty _ => records.realizeAt sites ty)
                (globals, meaning (records.payload Γ cs) (records.safe_payload cs) input),
              records.realizeGlobals Γ sites.globals (records.suffix (Γ := Γ) Δ input)))
  | [], .nil, _, boundVar => records.lookup_globalVar sites globals Δ boundVar input
  | _ :: _, .cons boundLocal rest, _, .head => by
      rw [records.meaning_payload_cons]
      exact records.lookup_realizeLocals sites globals Δ (Translate.localVar Γ boundLocal) input
  | _ :: _, .cons _ rest, _, .tail boundVar => by
      rw [records.meaning_payload_cons]
      exact lookup_renaming input rest boundVar

/-- A payload's environment realizes as the realized captures over the
realized program context. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeLocals_payloadEnv :
    (captures : Syntax.Core.Ctx) →
      (payload : (Types.space (Records.tuple (captures.map records.ty))).Carrier) →
      (context : (environment (records.ctx Γ)).Carrier) →
      records.realizeLocals sites globals captures (records.payloadEnv captures payload context) =
        Realize.appendEnv Γ captures
          (Realize.realizeCapturesAt records.ty captures (fun ty _ => records.realizeAt sites ty)
              (globals, payload),
            records.realizeGlobals Γ sites.globals context)
  | [], _, _ => rfl
  | _ :: captures, payload, context =>
      congrArg (Prod.mk _) (realizeLocals_payloadEnv captures (Prod.snd payload) context)

/-- A thunk call's environment realizes at its own program context. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeEnv_payload (captures : Syntax.Core.Ctx)
    (payload : (Types.space (Records.tuple (captures.map records.ty))).Carrier)
    (context : (environment (records.ctx Γ)).Carrier) :
    records.realizeEnv sites captures (records.payloadEnv captures payload context) =
      Realize.appendEnv Γ captures
        (Realize.realizeCapturesAt records.ty captures (fun ty _ => records.realizeAt sites ty)
            (records.realizeGlobals Γ sites.globals context, payload),
          records.realizeGlobals Γ sites.globals context) := by
  show records.realizeLocals sites
      (records.realizeGlobals Γ sites.globals
        (records.suffix (Γ := Γ) captures (records.payloadEnv captures payload context)))
      captures (records.payloadEnv captures payload context) = _
  rw [Records.suffix_payloadEnv]
  exact records.realizeLocals_payloadEnv sites _ captures payload context

/-- A function call's environment realizes at its own program context. -/
theorem _root_.RePPL.Ch.Defun.Records.realizeEnv_argument_payload {argument : Syntax.Type.Ty}
    (captures : Syntax.Core.Ctx) (value : (Types.space (records.ty argument)).Carrier)
    (payload : (Types.space (Records.tuple (captures.map records.ty))).Carrier)
    (context : (environment (records.ctx Γ)).Carrier) :
    records.realizeEnv sites (argument :: captures)
        (value, records.payloadEnv captures payload context) =
      (records.realize sites (records.realizeGlobals Γ sites.globals context) argument value,
        Realize.appendEnv Γ captures
          (Realize.realizeCapturesAt records.ty captures (fun ty _ => records.realizeAt sites ty)
              (records.realizeGlobals Γ sites.globals context, payload),
            records.realizeGlobals Γ sites.globals context)) := by
  show (records.realize sites
        (records.realizeGlobals Γ sites.globals
          (records.suffix (Γ := Γ) captures (records.payloadEnv captures payload context)))
        argument value,
      records.realizeLocals sites
        (records.realizeGlobals Γ sites.globals
          (records.suffix (Γ := Γ) captures (records.payloadEnv captures payload context)))
        captures (records.payloadEnv captures payload context)) = _
  rw [Records.suffix_payloadEnv, Records.realizeLocals_payloadEnv]

/-- The payload substitution's images are safe where the payload is. -/
theorem _root_.RePPL.Ch.Defun.Records.payloadSubst_safe {context : Syntax.Core.Ctx}
    (globalsMap : Syntax.Binding.Renaming (records.ctx Γ) context) {region : Region context} :
    (captures : Syntax.Core.Ctx) →
      {payload : Syntax.Core.Val context (Records.tuple (captures.map records.ty))} →
      Safe payload region →
      ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (records.ctx (captures ++ Γ)) ty),
        Safe (records.payloadSubst globalsMap captures payload boundVar) region
  | [], _, _, _, _ => Safe.var _
  | _ :: _, _, safe, _, .head => Safe.projectFirst safe
  | _ :: captures, payload, safe, _, .tail boundVar =>
      payloadSubst_safe globalsMap captures (payload := .projectSecond payload)
        (Safe.projectSecond safe) boundVar

/-- The payload substitution reads the payload's environment. -/
theorem _root_.RePPL.Ch.Defun.Records.meaningOn_payloadSubst {context : Syntax.Core.Ctx}
    (globalsMap : Syntax.Binding.Renaming (records.ctx Γ) context) {region : Region context}
    (context' : (environment (records.ctx Γ)).Carrier) (point : region.space.Carrier)
    (agreement : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (records.ctx Γ) ty),
      lookup (globalsMap boundVar) point.val = lookup boundVar context') :
    (captures : Syntax.Core.Ctx) →
      (payload : Syntax.Core.Val context (Records.tuple (captures.map records.ty))) →
      (safe : Safe payload region) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var (records.ctx (captures ++ Γ)) ty) →
      (images : Safe (records.payloadSubst globalsMap captures payload boundVar) region) →
      meaningOn (records.payloadSubst globalsMap captures payload boundVar) region images point =
        lookup boundVar (records.payloadEnv captures (meaningOn payload region safe point) context')
  | [], _, _, _, boundVar, images => (varOn_apply _ images point).trans (agreement boundVar)
  | _ :: _, _, safe, _, .head, images => projectFirstOn_apply _ images safe point
  | _ :: captures, payload, safe, _, .tail boundVar, images =>
      (meaningOn_payloadSubst globalsMap context' point agreement captures (.projectSecond payload)
          (Safe.projectSecond safe) boundVar images).trans
        (congrArg (fun second => lookup boundVar (records.payloadEnv captures second context'))
          (projectSecondOn_apply payload _ safe point))

end Records

end RePPL.Ch.Defun.Semantics
