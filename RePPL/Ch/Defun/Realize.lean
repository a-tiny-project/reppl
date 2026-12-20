module

public import RePPL.Ch.Defun.Translate
public import RePPL.Ch.Meaning.Safe.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Records realized as the closures they stand for

A record stands for the closure its site builds from its captures. This file
reads each translated type back as its source type, by a QBS morphism
`realizeAt` that reads the program context beside the value:

- A scalar is itself. Products, sums and tensors are realized
  componentwise, and a tree keeps its shape and realizes its fields, at the
  same program context.
- A key's record is realized site by site (`Records.closureAt`). The payload's
  captures are realized, and the site's source body is closed over them and
  the program context: a function site gives the function of its argument, and
  a thunk site gives its body's law. A
  key with no site has the empty record, which maps anywhere.

Realization is a morphism jointly in the program context and the value, so a
measurable set of source environments pulls back to a measurable set of
translated ones. A bind's continuation region needs that. `realize globals`
reads it at one program context.

A record's captures have levels below its key's rank (`Records.ranked`), so
`realizeAt` recurses on the level, and on the type within a level.

The program context holds no closure type, so it is realized without reading
a closure (`realizeFree`), and a translated environment is realized at the
program context's own values (`realizeEnv`), as a morphism.
-/

namespace RePPL.Ch.Defun.Realize

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Values RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Types

private theorem both {first second : Bool} (holds : (first && second) = true) :
    first = true ∧ second = true :=
  Bool.and_eq_true _ _ |>.mp holds

private theorem three {first second third : Bool} (holds : (first && second && third) = true) :
    first = true ∧ second = true ∧ third = true :=
  ⟨(both (both holds).1).1, (both (both holds).1).2, (both holds).2⟩

/-- A total phrase is safe on every region: each construct it holds is safe
wherever its children are. -/
@[trust_claim] theorem safe_of_total :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      Translate.Total phrase →
      (region : Region context) →
      Safe phrase region
  | _, _, .var boundVar, _, _ => Safe.var boundVar
  | _, _, .unit, _, _ => Safe.unit
  | _, _, .literal form value, _, _ => Safe.literal form value
  | _, _, .nullary op, _, _ => Safe.nullary op
  | _, _, .argsNil, _, _ => Safe.argsNil
  | _, _, .atomEq left right, total, region =>
      Safe.atomEq (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .indexEq left right, total, region =>
      Safe.indexEq (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .indexArith op left right, total, region =>
      Safe.indexArith op (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .pair left right, total, region =>
      Safe.pair (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .app left right, total, region =>
      Safe.app (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .tensorIndex left right, total, region =>
      Safe.tensorIndex (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .dotGeneral spec numeric valid lhs rhs, total, region =>
      Safe.dotGeneral spec numeric valid (safe_of_total lhs (both total).1 region)
        (safe_of_total rhs (both total).2 region)
  | _, _, .scatterAdd numeric baseTensor indices updates, total, region =>
      Safe.scatterAdd numeric (safe_of_total baseTensor (three total).1 region)
        (safe_of_total indices (three total).2.1 region)
        (safe_of_total updates (three total).2.2 region)
  | _, _, .argsCons left right, total, region =>
      Safe.argsCons (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .unary op child, total, region => Safe.unary op (safe_of_total child total region)
  | _, _, .binary op left right, total, region =>
      Safe.binary op (safe_of_total left (both total).1 region)
        (safe_of_total right (both total).2 region)
  | _, _, .projectFirst child, total, region => Safe.projectFirst (safe_of_total child total region)
  | _, _, .projectSecond child, total, region =>
      Safe.projectSecond (safe_of_total child total region)
  | _, _, .inl child, total, region => Safe.inl (safe_of_total child total region)
  | _, _, .inr child, total, region => Safe.inr (safe_of_total child total region)
  | _, _, .reduce op numeric child, total, region =>
      Safe.reduce op numeric (safe_of_total child total region)
  | _, _, .thunk child, total, region => Safe.thunk (safe_of_total child total region)
  | _, _, .ret child, total, region => Safe.ret (safe_of_total child total region)
  | _, _, .prim primitive child, total, region =>
      Safe.prim primitive (safe_of_total child total region)
  | _, _, .lift child, total, region => Safe.lift (safe_of_total child total region)
  | _, _, .score child, total, region => Safe.score (safe_of_total child total region)
  | _, _, .force child, total, region => Safe.force (safe_of_total child total region)
  | _, _, .lam body, total, _ => Safe.lamOn (safe_of_total body total _)
  | _, _, .tabulate body, total, _ => Safe.tabulateOn (safe_of_total body total _)
  | _, _, .superpose countable body, total, _ =>
      Safe.superpose countable (safe_of_total body total _)
  | _, _, .valueSumCases scrutinee first second, total, region =>
      Safe.valueSumCasesOn (safe_of_total scrutinee (three total).1 region)
        (safe_of_total first (three total).2.1 _) (safe_of_total second (three total).2.2 _)
  | _, _, .sumCases scrutinee first second, total, region =>
      Safe.sumCases (safe_of_total scrutinee (three total).1 region)
        (safe_of_total first (three total).2.1 _) (safe_of_total second (three total).2.2 _)
  | _, _, .ite scrutinee first second, total, region =>
      Safe.iteOn (safe_of_total scrutinee (three total).1 region)
        (safe_of_total first (three total).2.1 _) (safe_of_total second (three total).2.2 _)
  | _, _, .roll child, total, region => Safe.roll (safe_of_total child total region)
  | _, _, .unroll child ⟨_⟩, total, region => Safe.unroll (safe_of_total child total region)
  | _, _, .fold algebra tree ⟨_⟩, total, region =>
      Safe.fold (safe_of_total algebra (both total).1 region)
        (safe_of_total tree (both total).2 region)
  | _, _, .vmap values body, total, region =>
      Safe.vmap (safe_of_total values (both total).1 region) (safe_of_total body (both total).2 _)
  | _, _, .bind source body, total, region =>
      bind_safe source body (safe_of_total source (both total).1 region)
        (safe_of_total body (both total).2 _)
  | _, _, .foldM initial step rows, total, region =>
      Safe.foldM (safe_of_total initial (three total).1 region)
        (safe_of_total step (three total).2.1 _) (safe_of_total rows (three total).2.2 region)
  | _, _, .memRec _ _ _ _, total, _ | _, _, .rankFix _ _ _ _, total, _
  | _, _, .mem _ _, total, _ | _, _, .promote _, total, _ | _, _, .fail, total, _ | _, _, .fix _ _, total, _
  | _, _, .normalizeTotal _, total, _ => absurd total Bool.false_ne_true
termination_by structural _ _ phrase => phrase

/-- The morphism between the spaces of two equal types. -/
noncomputable def castHom : {ty other : Syntax.Type.Ty} → ty = other → Hom (space ty) (space other)
  | _, _, rfl => Hom.identity _

/-- The morphism between a field's spaces in two equal declarations. -/
noncomputable def castFieldsHom {children : Syntax.Type.Children} :
    {fields other : Syntax.Type.Fields children} →
      fields = other →
      (sort ctor : Nat) →
      Hom (Fields.fieldSpace fields sort ctor) (Fields.fieldSpace other sort ctor)
  | _, _, rfl, _, _ => Hom.identity _

/-- The morphism between a field's spaces in two equal sorts. -/
noncomputable def castFieldListHom {ctors : List (List Nat)} :
    {fields other : Syntax.Type.FieldList ctors} →
      fields = other →
      (ctor : Nat) →
      Hom (FieldList.fieldSpace fields ctor) (FieldList.fieldSpace other ctor)
  | _, _, rfl, _ => Hom.identity _

/-- The empty index type has no point, so it maps anywhere. -/
noncomputable def emptyHom (target : QuasiBorel.Space randomSource) :
    Hom (space (.index [0])) target where
  toFun := fun index => Fin.elim0 (Prod.fst index)
  map_random := by
    intro random _
    exact Fin.elim0 (Prod.fst (random Real.Construction.Dedekind.zero))

/-- A morphism out of a context beside a sum, given one out of the context
beside each side. -/
noncomputable def copairAt {context left right target : QuasiBorel.Space randomSource}
    (leftMap : Hom (Space.product context left) target)
    (rightMap : Hom (Space.product context right) target) :
    Hom (Space.product context (Space.sum left right)) target :=
  Hom.comp
    (Space.uncurry (Space.copair (Space.curry (Hom.comp leftMap (Space.swap _ _)))
      (Space.curry (Hom.comp rightMap (Space.swap _ _)))))
    (Space.swap _ _)

/-- Read an environment of locals and one of the program context as one
environment of both. -/
noncomputable def appendEnv (Γ : Syntax.Core.Ctx) :
    (locals : Syntax.Core.Ctx) →
      Hom (Space.product (environment locals) (environment Γ)) (environment (locals ++ Γ))
  | [] => Space.second _ _
  | _ :: locals =>
      Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
        (Hom.comp (appendEnv Γ locals) (Space.productMap (Space.second _ _) (Hom.identity _)))

namespace Layout

variable (translate : Syntax.Type.Ty → Syntax.Type.Ty)

/-- A site's payload as a record value of its layout. -/
def _root_.RePPL.Ch.Defun.Records.Layout.embed :
    {layout : Records.Layout} →
      (path : layout.Path) →
      (space (Records.tuple (path.captures.map translate))).Carrier →
      (space (layout.ty translate)).Carrier
  | .leaf _, .here, payload => payload
  | .node _ _, .left path, payload => .inl (embed path payload)
  | .node _ _, .right path, payload => .inr (embed path payload)

/-- Every record value of a layout is a site's payload. -/
theorem _root_.RePPL.Ch.Defun.Records.Layout.exists_embed :
    (layout : Records.Layout) →
      (value : (space (layout.ty translate)).Carrier) →
      ∃ (path : layout.Path) (payload : (space (Records.tuple (path.captures.map translate))).Carrier),
        value = Records.Layout.embed translate path payload
  | .leaf _, value => ⟨.here, value, rfl⟩
  | .node left _, .inl value =>
      match exists_embed left value with
      | ⟨path, payload, same⟩ => ⟨.left path, payload, congrArg Sum.inl same⟩
  | .node _ right, .inr value =>
      match exists_embed right value with
      | ⟨path, payload, same⟩ => ⟨.right path, payload, congrArg Sum.inr same⟩

/-- A morphism out of a context beside a layout's record, given one out of the
context beside each site's payload. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.Layout.copairAt
    {context target : QuasiBorel.Space randomSource} :
    (layout : Records.Layout) →
      ((path : layout.Path) →
        Hom (Space.product context (space (Records.tuple (path.captures.map translate)))) target) →
      Hom (Space.product context (space (layout.ty translate))) target
  | .leaf _, site => site .here
  | .node left right, site =>
      Realize.copairAt (left.copairAt fun path => site (.left path))
        (right.copairAt fun path => site (.right path))

/-- A copair reads the site whose payload it is given. -/
theorem _root_.RePPL.Ch.Defun.Records.Layout.copairAt_embed
    {context target : QuasiBorel.Space randomSource} :
    {layout : Records.Layout} →
      (path : layout.Path) →
      (site : (path : layout.Path) →
        Hom (Space.product context (space (Records.tuple (path.captures.map translate)))) target) →
      (point : context.Carrier) →
      (payload : (space (Records.tuple (path.captures.map translate))).Carrier) →
      layout.copairAt translate site (point, Records.Layout.embed translate path payload) =
        site path (point, payload)
  | .leaf _, .here, _, _, _ => rfl
  | .node _ _, .left path, site, point, payload =>
      copairAt_embed path (fun path => site (.left path)) point payload
  | .node _ _, .right path, site, point, payload =>
      copairAt_embed path (fun path => site (.right path)) point payload

end Layout

/-- Realize a payload's captures as an environment at the context read beside
the payload, given each capture type's realization. -/
noncomputable def realizeCapturesAt {context : QuasiBorel.Space randomSource}
    (translate : Syntax.Type.Ty → Syntax.Type.Ty) :
    (captures : Syntax.Core.Ctx) →
      (∀ ty ∈ captures, Hom (Space.product context (space (translate ty))) (space ty)) →
      Hom (Space.product context (space (Records.tuple (captures.map translate))))
        (environment captures)
  | [], _ => Space.terminate _
  | ty :: captures, each =>
      Space.pair
        (Hom.comp (each ty (.head _)) (Space.productMap (Hom.identity _) (Space.first _ _)))
        (Hom.comp (realizeCapturesAt translate captures fun other mem => each other (.tail _ mem))
          (Space.productMap (Hom.identity _) (Space.second _ _)))

namespace Records

variable {Γ : Syntax.Core.Ctx} (records : Records) (sites : Translate.Sites Γ records)

/-- A site's closure at a realized payload beside the program context: a
function site's function of its argument, or a thunk site's law, read from its
body's global meaning at its captures and the program context. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.siteAt :
    (key : Records.Key) →
      {layout : Records.Layout} →
      (located : records.layout key = some layout) →
      (path : layout.Path) →
      Hom (Space.product (environment Γ) (space (Records.tuple (path.captures.map records.ty))))
        (environment path.captures) →
      Hom (Space.product (environment Γ) (space (Records.tuple (path.captures.map records.ty))))
        (space key.ty)
  | .arrow _ _, _, located, path, captures =>
      Space.curry (Hom.comp
        (meaning (sites.source _ located path) (sites.safe _ located path))
        (Space.pair (Space.second _ _)
          (Hom.comp (appendEnv Γ path.captures)
            (Space.pair (Hom.comp captures (Space.first _ _))
              (Hom.comp (Space.first _ _) (Space.first _ _))))))
  | .thunk _ _, _, located, path, captures =>
      Hom.comp
        (meaning (sites.source _ located path) (sites.safe _ located path))
        (Hom.comp (appendEnv Γ path.captures) (Space.pair captures (Space.first _ _)))

/-- A key's record realized as the closure it stands for, given the
realization of every type below the key's rank. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.closureAt (key : Records.Key)
    (below : ∀ ty,
      Records.level records.rank ty ≤ records.rank key →
        Hom (Space.product (environment Γ) (space (records.ty ty))) (space ty)) :
    Hom (Space.product (environment Γ) (space (records.record key))) (space key.ty) :=
  match located : records.layout key with
  | none =>
      Hom.comp (emptyHom _) (Hom.comp (castHom (records.record_none located)) (Space.second _ _))
  | some layout =>
      Hom.comp
        (layout.copairAt records.ty fun path =>
          records.siteAt sites key located path
            (realizeCapturesAt records.ty path.captures fun ty mem =>
              below ty (records.ranked located path ty mem)))
        (Space.productMap (Hom.identity _) (castHom (records.record_some located)))

/-- Lexicographic descent on a level and a size. -/
theorem _root_.RePPL.Ch.Defun.Records.lex_of_le_of_lt {level level' size size' : Nat}
    (le : level ≤ level') (lt : size < size') :
    Prod.Lex (· < ·) (· < ·) (level, size) (level', size') := by
  rcases Nat.lt_or_ge level level' with less | more
  · exact Prod.Lex.left _ _ less
  · have same : level = level' := Nat.le_antisymm le more
    subst same
    exact Prod.Lex.right _ lt

mutual
/-- Realize a translated type as its source type, at the program context read
beside the value: each key's record as its closure, and every other type
componentwise. A tree keeps its shape and realizes its fields. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Defun.Records.realizeAt :
    (ty : Syntax.Type.Ty) → Hom (Space.product (environment Γ) (space (records.ty ty))) (space ty)
  | .unit => Space.second _ _
  | .bool => Space.second _ _
  | .atom => Space.second _ _
  | .nat => Space.second _ _
  | .real _ => Space.second _ _
  | .index _ => Space.second _ _
  | .product left right =>
      Space.pair (Hom.comp (realizeAt left) (Space.productMap (Hom.identity _) (Space.first _ _)))
        (Hom.comp (realizeAt right) (Space.productMap (Hom.identity _) (Space.second _ _)))
  | .sum left right =>
      copairAt (Hom.comp (Space.inl _ _) (realizeAt left))
        (Hom.comp (Space.inr _ _) (realizeAt right))
  | .arrow argument result =>
      records.closureAt sites (.arrow argument result) fun ty _ => realizeAt ty
  | .tensor _ element =>
      Space.curry (Hom.comp (realizeAt element)
        (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
          (Hom.comp (Space.evaluate _ _) (Space.productMap (Space.second _ _) (Hom.identity _)))))
  | .thunk grade result => records.closureAt sites (.thunk grade result) fun ty _ => realizeAt ty
  | .data children fields sort =>
      Hom.comp
        (Space.treeMapAt
          (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
            Hom.comp (realizeFieldsAt fields sort ctor.val) (Space.swap _ _))
          sort)
        (Space.swap _ _)
termination_by ty => (Records.level records.rank ty, sizeOf ty)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_of_le (by assumption))
    | exact Records.lex_of_le_of_lt (by simp only [Records.level]; try omega)
        (by simp only [Syntax.Type.Ty.product.sizeOf_spec, Syntax.Type.Ty.sum.sizeOf_spec, Syntax.Type.Ty.tensor.sizeOf_spec,
          Syntax.Type.Ty.data.sizeOf_spec]; omega)
/-- Realize a translated declaration's field as its source field, by sort and
constructor position. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Defun.Records.realizeFieldsAt :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort ctor : Nat) →
      Hom
        (Space.product (environment Γ)
          (Fields.fieldSpace (Records.translateFields records.record fields) sort ctor))
        (Fields.fieldSpace fields sort ctor)
  | _, .nil, _, _ => Space.second _ _
  | _, .cons head _, 0, ctor => realizeFieldListAt head ctor
  | _, .cons _ tail, sort + 1, ctor => realizeFieldsAt tail sort ctor
termination_by _ fields _ _ => (Records.fieldsLevel records.rank fields, sizeOf fields)
decreasing_by
  all_goals
    apply Records.lex_of_le_of_lt
    · simp only [Records.fieldsLevel]
      omega
    · simp only [Syntax.Type.Fields.cons.sizeOf_spec]
      omega
/-- Realize a translated constructor's field as its source field, by position. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Defun.Records.realizeFieldListAt :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      (ctor : Nat) →
      Hom
        (Space.product (environment Γ)
          (FieldList.fieldSpace (Records.translateFieldList records.record fields) ctor))
        (FieldList.fieldSpace fields ctor)
  | _, .nil, _ => Space.second _ _
  | _, .cons field _, 0 => realizeAt field
  | _, .cons _ tail, ctor + 1 => realizeFieldListAt tail ctor
termination_by _ fields _ => (Records.fieldListLevel records.rank fields, sizeOf fields)
decreasing_by
  all_goals
    apply Records.lex_of_le_of_lt
    · simp only [Records.fieldListLevel]
      omega
    · simp only [Syntax.Type.FieldList.cons.sizeOf_spec]
      omega
end

/-- Realize a translated type at one program context. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realize (globals : (environment Γ).Carrier)
    (ty : Syntax.Type.Ty) : Hom (space (records.ty ty)) (space ty) :=
  Hom.comp (records.realizeAt sites ty) (Space.pair (Hom.constant _ _ globals) (Hom.identity _))

theorem _root_.RePPL.Ch.Defun.Records.realize_apply (globals : (environment Γ).Carrier)
    (ty : Syntax.Type.Ty) (value : (space (records.ty ty)).Carrier) :
    records.realize sites globals ty value = records.realizeAt sites ty (globals, value) :=
  rfl

mutual
/-- Realize a type with no closure type in it: the identity at each scalar,
and componentwise elsewhere. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeFree :
    (ty : Syntax.Type.Ty) → Records.closureFree ty = true → Hom (space (records.ty ty)) (space ty)
  | .unit, _ => Hom.identity _
  | .bool, _ => Hom.identity _
  | .atom, _ => Hom.identity _
  | .nat, _ => Hom.identity _
  | .real _, _ => Hom.identity _
  | .index _, _ => Hom.identity _
  | .product left right, free =>
      Space.productMap (realizeFree left (Bool.and_eq_true_iff.mp free).1)
        (realizeFree right (Bool.and_eq_true_iff.mp free).2)
  | .sum left right, free =>
      Space.sumMap (realizeFree left (Bool.and_eq_true_iff.mp free).1)
        (realizeFree right (Bool.and_eq_true_iff.mp free).2)
  | .arrow _ _, free => absurd free Bool.false_ne_true
  | .tensor _ element, free => Space.exponentialMap (Hom.identity _) (realizeFree element free)
  | .thunk _ _, free => absurd free Bool.false_ne_true
  | .data children fields sort, free =>
      Space.treeMap
        (fun sort (ctor : (Syntax.Type.Children.signature children).Ctor sort) =>
          realizeFreeFields fields free sort ctor.val)
        sort
/-- Realize a declaration's field with no closure type in it, by sort and
constructor position. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeFreeFields :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      Records.fieldsClosureFree fields = true →
      (sort ctor : Nat) →
      Hom (Fields.fieldSpace (Records.translateFields records.record fields) sort ctor)
        (Fields.fieldSpace fields sort ctor)
  | _, .nil, _, _, _ => Hom.identity _
  | _, .cons head _, free, 0, ctor =>
      realizeFreeFieldList head (Bool.and_eq_true_iff.mp free).1 ctor
  | _, .cons _ tail, free, sort + 1, ctor =>
      realizeFreeFields tail (Bool.and_eq_true_iff.mp free).2 sort ctor
/-- Realize a constructor's field with no closure type in it, by position. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeFreeFieldList :
    {ctors : List (List Nat)} →
      (fields : Syntax.Type.FieldList ctors) →
      Records.fieldListClosureFree fields = true →
      (ctor : Nat) →
      Hom (FieldList.fieldSpace (Records.translateFieldList records.record fields) ctor)
        (FieldList.fieldSpace fields ctor)
  | _, .nil, _, _ => Hom.identity _
  | _, .cons field _, free, 0 => realizeFree field (Bool.and_eq_true_iff.mp free).1
  | _, .cons _ tail, free, ctor + 1 =>
      realizeFreeFieldList tail (Bool.and_eq_true_iff.mp free).2 ctor
end

/-- Realize the program context, which holds no closure type. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeGlobals :
    (Γ : Syntax.Core.Ctx) →
      (∀ ty ∈ Γ, Records.closureFree ty = true) →
      Hom (environment (records.ctx Γ)) (environment Γ)
  | [], _ => Hom.identity _
  | ty :: Γ, free =>
      Space.productMap (records.realizeFree ty (free ty (.head _)))
        (realizeGlobals Γ fun other mem => free other (.tail _ mem))

/-- The program context's part of a translated environment. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.suffix :
    (Δ : Syntax.Core.Ctx) → Hom (environment (records.ctx (Δ ++ Γ))) (environment (records.ctx Γ))
  | [] => Hom.identity _
  | _ :: Δ => Hom.comp (suffix Δ) (Space.second _ _)

/-- Realize a translated environment's locals at the program context read
beside it, and its program context by `realizeGlobals`. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeLocalsAt :
    (Δ : Syntax.Core.Ctx) →
      Hom (Space.product (environment Γ) (environment (records.ctx (Δ ++ Γ))))
        (environment (Δ ++ Γ))
  | [] => Hom.comp (records.realizeGlobals Γ sites.globals) (Space.second _ _)
  | ty :: Δ =>
      Space.pair
        (Hom.comp (records.realizeAt sites ty)
          (Space.productMap (Hom.identity _) (Space.first _ _)))
        (Hom.comp (realizeLocalsAt Δ) (Space.productMap (Hom.identity _) (Space.second _ _)))

/-- `realizeLocalsAt` at one program context. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeLocals (globals : (environment Γ).Carrier)
    (Δ : Syntax.Core.Ctx) : Hom (environment (records.ctx (Δ ++ Γ))) (environment (Δ ++ Γ)) :=
  Hom.comp (records.realizeLocalsAt sites Δ)
    (Space.pair (Hom.constant _ _ globals) (Hom.identity _))

/-- The program context's values in a translated environment. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.globalsOf (Δ : Syntax.Core.Ctx) :
    Hom (environment (records.ctx (Δ ++ Γ))) (environment Γ) :=
  Hom.comp (records.realizeGlobals Γ sites.globals) (records.suffix Δ)

/-- Realize a translated environment, at its own program context. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Defun.Records.realizeEnv (Δ : Syntax.Core.Ctx) :
    Hom (environment (records.ctx (Δ ++ Γ))) (environment (Δ ++ Γ)) :=
  Hom.comp (records.realizeLocalsAt sites Δ)
    (Space.pair (records.globalsOf sites Δ) (Hom.identity _))

/-- Realize an argument tuple, type by type. -/
noncomputable def _root_.RePPL.Ch.Defun.Records.realizeArgs (globals : (environment Γ).Carrier) :
    (types : List Syntax.Type.Ty) → Hom (environment (types.map records.ty)) (environment types)
  | [] => Hom.identity _
  | ty :: types => Space.productMap (records.realize sites globals ty) (realizeArgs globals types)

/-- Realize a translated judgment's meaning: a value, the law of a computation
pushed forward, or an argument tuple. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Defun.Records.realizeJudgment
    (globals : (environment Γ).Carrier) :
    (judgment : Syntax.Core.Judgment) →
      Hom (judgmentSpace (records.judgment judgment)) (judgmentSpace judgment)
  | .val ty => records.realize sites globals ty
  | .code grade ty => Laws.map grade (records.realize sites globals ty)
  | .args types => records.realizeArgs sites globals types

end Records

end RePPL.Ch.Defun.Realize
