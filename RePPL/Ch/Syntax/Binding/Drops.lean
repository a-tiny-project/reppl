module

public import RePPL.Ch.Syntax.Binding.PartialRenaming

@[expose] public section

/-! # A phrase without some of its variables, by syntax

`Drops source target t judgment phrase erased` states that `erased` is `phrase`
read in the context `target`, which `t` obtains from `source` by erasing
variables. It is a relation on syntax: each phrase former relates its children
beneath the same thinning, kept one binder deeper under each binder; a
substituted phrase relates through its map, image by image; and a thinning that
erases nothing relates a phrase to itself. Its one link to `renameOption` is
`Drops.sound`, so a proof of it certifies a strengthening without the kernel
evaluating the renaming.
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Drops

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A thinning: `target` is `source` with some variables erased. `refl` erases
none, `keep` passes a binder through and `drop` erases one. -/
inductive Thin : Ctx → Ctx → Type where
  | refl (context : Ctx) : Thin context context
  | keep (source target : Ctx) (bound : Ty) : Thin source target → Thin (bound :: source) (bound :: target)
  | drop (source target : Ctx) (bound : Ty) : Thin source target → Thin (bound :: source) target

/-- The partial renaming a thinning denotes. Its clauses:
- `(refl context).rename v = some v`;
- `(keep source target bound t).rename = PartialRenaming.lift t.rename`;
- `(drop source target bound t).rename .head = none`;
- `(drop source target bound t).rename (.tail v) = t.rename v`. -/
def Thin.rename : {source target : Ctx} → Thin source target → PartialRenaming source target
  | _, _, .refl _ => fun v => some v
  | _, _, .keep _ _ _ t => PartialRenaming.lift t.rename
  | _, _, .drop _ _ _ t => fun v =>
    match v with
    | .head => none
    | .tail v => t.rename v

/-- A thinning that erases nothing: `refl`, beneath any number of `keep`s. -/
inductive Ident : (context : Ctx) → Thin context context → Prop where
  | refl (context : Ctx) : Ident context (.refl context)
  | keep (context : Ctx) (bound : Ty) (t : Thin context context) :
      Ident context t → Ident (bound :: context) (.keep context context bound t)

/-- A variable and where a thinning sends it. -/
inductive VarDrops : (source target : Ctx) → Thin source target → (ty : Ty) → Var source ty →
    Var target ty → Prop where
  | refl (context : Ctx) (ty : Ty) (v : Var context ty) : VarDrops context context (.refl context) ty v v
  | head (source target : Ctx) (bound : Ty) (t : Thin source target) :
      VarDrops (bound :: source) (bound :: target) (.keep source target bound t) bound .head .head
  | keep (source target : Ctx) (bound ty : Ty) (t : Thin source target) (v : Var source ty)
      (v' : Var target ty) : VarDrops source target t ty v v' →
      VarDrops (bound :: source) (bound :: target) (.keep source target bound t) ty (.tail v) (.tail v')
  | drop (source target : Ctx) (bound ty : Ty) (t : Thin source target) (v : Var source ty)
      (v' : Var target ty) : VarDrops source target t ty v v' →
      VarDrops (bound :: source) target (.drop source target bound t) ty (.tail v) v'

/-- A variable a thinning erases. -/
inductive VarDropped : (source target : Ctx) → Thin source target → (ty : Ty) → Var source ty → Prop where
  | head (source target : Ctx) (bound : Ty) (t : Thin source target) :
      VarDropped (bound :: source) target (.drop source target bound t) bound .head
  | keep (source target : Ctx) (bound ty : Ty) (t : Thin source target) (v : Var source ty) :
      VarDropped source target t ty v →
      VarDropped (bound :: source) (bound :: target) (.keep source target bound t) ty (.tail v)
  | drop (source target : Ctx) (bound ty : Ty) (t : Thin source target) (v : Var source ty) :
      VarDropped source target t ty v →
      VarDropped (bound :: source) target (.drop source target bound t) ty (.tail v)

mutual

/-- `erased` is `phrase` beneath the thinning `t`. One rule per phrase former,
taking the former's own arguments with each child paired with its erased
counterpart, at `t` kept once per binder the child sits beneath; `same` at a
thinning that erases nothing; and `subst` through a related map. -/
inductive _root_.RePPL.Ch.Syntax.Binding.Drops : (source target : Ctx) → Thin source target →
    (judgment : Judgment) → Phrase source judgment → Phrase target judgment → Prop where
  | same (context : Ctx) (t : Thin context context) (judgment : Judgment) (p : Phrase context judgment) :
      Ident context t → Drops context context t judgment p p
  | subst (S S' T T' : Ctx) (s : Thin S S') (t : Thin T T') (judgment : Judgment)
      (p : Phrase S judgment) (p' : Phrase S' judgment) (σ : Substitution S T) (σ' : Substitution S' T') :
      SubstDrops S S' T T' s t σ σ' → Drops S S' s judgment p p' →
      Drops T T' t judgment (p.subst σ) (p'.subst σ')
  | var (source target : Ctx) (t : Thin source target) (ty : Ty) (v : Var source ty) (v' : Var target ty) :
      VarDrops source target t ty v v' → Drops source target t _ (.var v) (.var v')
  | unit (source target : Ctx) (t : Thin source target) : Drops source target t _ .unit .unit
  | atomEq (source target : Ctx) (t : Thin source target)
      (a : Phrase source (.val .atom)) (a' : Phrase target (.val .atom))
      (b : Phrase source (.val .atom)) (b' : Phrase target (.val .atom)) :
      Drops source target t _ a a' → Drops source target t _ b b' →
      Drops source target t _ (.atomEq a b) (.atomEq a' b')
  | indexEq (source target : Ctx) (t : Thin source target) (shape : Shape)
      (a : Phrase source (.val (.index shape))) (a' : Phrase target (.val (.index shape)))
      (b : Phrase source (.val (.index shape))) (b' : Phrase target (.val (.index shape))) :
      Drops source target t _ a a' → Drops source target t _ b b' →
      Drops source target t _ (.indexEq a b) (.indexEq a' b')
  | indexArith (source target : Ctx) (t : Thin source target) (n m : Nat) (op : IndexArith)
      (a : Phrase source (.val (.index [n]))) (a' : Phrase target (.val (.index [n])))
      (b : Phrase source (.val (.index [m]))) (b' : Phrase target (.val (.index [m]))) :
      Drops source target t _ a a' → Drops source target t _ b b' →
      Drops source target t _ (.indexArith op a b) (.indexArith op a' b')
  | literal (source target : Ctx) (t : Thin source target) (ty : Ty) (form : LiteralForm .top ty)
      (value : form.Carrier) : Drops source target t _ (.literal form value) (.literal form value)
  | pair (source target : Ctx) (t : Thin source target) (left right : Ty)
      (a : Phrase source (.val left)) (a' : Phrase target (.val left))
      (b : Phrase source (.val right)) (b' : Phrase target (.val right)) :
      Drops source target t _ a a' → Drops source target t _ b b' →
      Drops source target t _ (.pair a b) (.pair a' b')
  | projectFirst (source target : Ctx) (t : Thin source target) (left right : Ty)
      (a : Phrase source (.val (.product left right))) (a' : Phrase target (.val (.product left right))) :
      Drops source target t _ a a' → Drops source target t _ (.projectFirst a) (.projectFirst a')
  | projectSecond (source target : Ctx) (t : Thin source target) (left right : Ty)
      (a : Phrase source (.val (.product left right))) (a' : Phrase target (.val (.product left right))) :
      Drops source target t _ a a' → Drops source target t _ (.projectSecond a) (.projectSecond a')
  | inl (source target : Ctx) (t : Thin source target) (left right : Ty)
      (a : Phrase source (.val left)) (a' : Phrase target (.val left)) :
      Drops source target t _ a a' → Drops source target t _ (.inl (right := right) a) (.inl a')
  | inr (source target : Ctx) (t : Thin source target) (left right : Ty)
      (a : Phrase source (.val right)) (a' : Phrase target (.val right)) :
      Drops source target t _ a a' → Drops source target t _ (.inr (left := left) a) (.inr a')
  | valueSumCases (source target : Ctx) (t : Thin source target) (left right result : Ty)
      (s : Phrase source (.val (.sum left right))) (s' : Phrase target (.val (.sum left right)))
      (l : Phrase (left :: source) (.val result)) (l' : Phrase (left :: target) (.val result))
      (r : Phrase (right :: source) (.val result)) (r' : Phrase (right :: target) (.val result)) :
      Drops source target t _ s s' → Drops _ _ (.keep source target left t) _ l l' →
      Drops _ _ (.keep source target right t) _ r r' →
      Drops source target t _ (.valueSumCases s l r) (.valueSumCases s' l' r')
  | lam (source target : Ctx) (t : Thin source target) (argument result : Ty)
      (body : Phrase (argument :: source) (.val result)) (body' : Phrase (argument :: target) (.val result)) :
      Drops _ _ (.keep source target argument t) _ body body' →
      Drops source target t _ (.lam body) (.lam body')
  | app (source target : Ctx) (t : Thin source target) (argument result : Ty)
      (f : Phrase source (.val (.arrow argument result))) (f' : Phrase target (.val (.arrow argument result)))
      (a : Phrase source (.val argument)) (a' : Phrase target (.val argument)) :
      Drops source target t _ f f' → Drops source target t _ a a' →
      Drops source target t _ (.app f a) (.app f' a')
  | ite (source target : Ctx) (t : Thin source target) (result : Ty)
      (c : Phrase source (.val .bool)) (c' : Phrase target (.val .bool))
      (a : Phrase source (.val result)) (a' : Phrase target (.val result))
      (b : Phrase source (.val result)) (b' : Phrase target (.val result)) :
      Drops source target t _ c c' → Drops source target t _ a a' → Drops source target t _ b b' →
      Drops source target t _ (.ite c a b) (.ite c' a' b')
  | nullary (source target : Ctx) (t : Thin source target) (result : Ty) (op : NullaryOp result) :
      Drops source target t _ (.nullary op) (.nullary op)
  | unary (source target : Ctx) (t : Thin source target) (argument result : Ty) (op : UnaryOp argument result)
      (a : Phrase source (.val argument)) (a' : Phrase target (.val argument)) :
      Drops source target t _ a a' → Drops source target t _ (.unary op a) (.unary op a')
  | binary (source target : Ctx) (t : Thin source target) (left right result : Ty)
      (op : BinaryOp left right result)
      (a : Phrase source (.val left)) (a' : Phrase target (.val left))
      (b : Phrase source (.val right)) (b' : Phrase target (.val right)) :
      Drops source target t _ a a' → Drops source target t _ b b' →
      Drops source target t _ (.binary op a b) (.binary op a' b')
  | reduce (source target : Ctx) (t : Thin source target) (shape : Shape) (element : Ty) (op : Reduction)
      (numeric : Numeric element)
      (a : Phrase source (.val (.tensor shape element))) (a' : Phrase target (.val (.tensor shape element))) :
      Drops source target t _ a a' → Drops source target t _ (.reduce op numeric a) (.reduce op numeric a')
  | tabulate (source target : Ctx) (t : Thin source target) (shape : Shape) (element : Ty)
      (body : Phrase (.index shape :: source) (.val element))
      (body' : Phrase (.index shape :: target) (.val element)) :
      Drops _ _ (.keep source target (.index shape) t) _ body body' →
      Drops source target t _ (.tabulate body) (.tabulate body')
  | tensorIndex (source target : Ctx) (t : Thin source target) (shape : Shape) (element : Ty)
      (a : Phrase source (.val (.tensor shape element))) (a' : Phrase target (.val (.tensor shape element)))
      (i : Phrase source (.val (.index shape))) (i' : Phrase target (.val (.index shape))) :
      Drops source target t _ a a' → Drops source target t _ i i' →
      Drops source target t _ (.tensorIndex a i) (.tensorIndex a' i')
  | dotGeneral (source target : Ctx) (t : Thin source target)
      (lhsShape rhsShape outShape : Shape) (element : Ty) (spec : DotGeneralSpec)
      (numeric : Numeric element) (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
      (lhs : Phrase source (.val (.tensor lhsShape element)))
      (lhs' : Phrase target (.val (.tensor lhsShape element)))
      (rhs : Phrase source (.val (.tensor rhsShape element)))
      (rhs' : Phrase target (.val (.tensor rhsShape element))) :
      Drops source target t _ lhs lhs' → Drops source target t _ rhs rhs' →
      Drops source target t _ (.dotGeneral spec numeric valid lhs rhs)
        (.dotGeneral spec numeric valid lhs' rhs')
  | scatterAdd (source target : Ctx) (t : Thin source target)
      (targetShape updateShape : Shape) (element : Ty) (numeric : Numeric element)
      (baseTensor : Phrase source (.val (.tensor targetShape element)))
      (baseTensor' : Phrase target (.val (.tensor targetShape element)))
      (indices : Phrase source (.val (.tensor updateShape (.index targetShape))))
      (indices' : Phrase target (.val (.tensor updateShape (.index targetShape))))
      (updates : Phrase source (.val (.tensor updateShape element)))
      (updates' : Phrase target (.val (.tensor updateShape element))) :
      Drops source target t _ baseTensor baseTensor' →
      Drops source target t _ indices indices' →
      Drops source target t _ updates updates' →
      Drops source target t _ (.scatterAdd numeric baseTensor indices updates)
        (.scatterAdd numeric baseTensor' indices' updates')
  | argsNil (source target : Ctx) (t : Thin source target) : Drops source target t _ .argsNil .argsNil
  | argsCons (source target : Ctx) (t : Thin source target) (ty : Ty) (types : List Ty)
      (a : Phrase source (.val ty)) (a' : Phrase target (.val ty))
      (rest : Phrase source (.args types)) (rest' : Phrase target (.args types)) :
      Drops source target t _ a a' → Drops source target t _ rest rest' →
      Drops source target t _ (.argsCons a rest) (.argsCons a' rest')
  | ret (source target : Ctx) (t : Thin source target) (result : Ty)
      (a : Phrase source (.val result)) (a' : Phrase target (.val result)) :
      Drops source target t _ a a' → Drops source target t _ (.ret a) (.ret a')
  | prim (source target : Ctx) (t : Thin source target) (primitive : Prim)
      (a : Phrase source (.args primitive.parameters)) (a' : Phrase target (.args primitive.parameters)) :
      Drops source target t _ a a' → Drops source target t _ (.prim primitive a) (.prim primitive a')
  | lift (source target : Ctx) (t : Thin source target) (result : Ty)
      (a : Phrase source (.code .prob result)) (a' : Phrase target (.code .prob result)) :
      Drops source target t _ a a' → Drops source target t _ (.lift a) (.lift a')
  | bind (source target : Ctx) (t : Thin source target) (first result : Ty) (left right : Grade)
      (a : Phrase source (.code left first)) (a' : Phrase target (.code left first))
      (body : Phrase (first :: source) (.code right result))
      (body' : Phrase (first :: target) (.code right result)) :
      Drops source target t _ a a' → Drops _ _ (.keep source target first t) _ body body' →
      Drops source target t _ (.bind a body) (.bind a' body')
  | score (source target : Ctx) (t : Thin source target)
      (a : Phrase source (.val (.real .nonneg))) (a' : Phrase target (.val (.real .nonneg))) :
      Drops source target t _ a a' → Drops source target t _ (.score a) (.score a')
  | sumCases (source target : Ctx) (t : Thin source target) (left right result : Ty) (grade : Grade)
      (s : Phrase source (.val (.sum left right))) (s' : Phrase target (.val (.sum left right)))
      (l : Phrase (left :: source) (.code grade result)) (l' : Phrase (left :: target) (.code grade result))
      (r : Phrase (right :: source) (.code grade result)) (r' : Phrase (right :: target) (.code grade result)) :
      Drops source target t _ s s' → Drops _ _ (.keep source target left t) _ l l' →
      Drops _ _ (.keep source target right t) _ r r' →
      Drops source target t _ (.sumCases s l r) (.sumCases s' l' r')
  | superpose (source target : Ctx) (t : Thin source target) (index result : Ty) (key : Key index)
      (body : Phrase (index :: source) (.code .sfin result))
      (body' : Phrase (index :: target) (.code .sfin result)) :
      Drops _ _ (.keep source target index t) _ body body' →
      Drops source target t _ (.superpose key body) (.superpose key body')
  | mem (source target : Ctx) (t : Thin source target) (key result : Ty) (k : Key key)
      (body : Phrase (key :: source) (.code .prob result))
      (body' : Phrase (key :: target) (.code .prob result)) :
      Drops _ _ (.keep source target key t) _ body body' →
      Drops source target t _ (.mem k body) (.mem k body')
  | memRec (source target : Ctx) (t : Thin source target) (key result rankTy : Ty)
      (k : Key key) (order : RankType rankTy) (rank : Phrase [key] (.val rankTy))
      (body : Phrase (key :: .arrow key (.sum .unit result) :: source) (.code .prob result))
      (body' : Phrase (key :: .arrow key (.sum .unit result) :: target) (.code .prob result)) :
      Drops _ _ (.keep _ _ key (.keep source target (.arrow key (.sum .unit result)) t)) _ body body' →
      Drops source target t _ (.memRec k order rank body) (.memRec k order rank body')
  | vmap (source target : Ctx) (t : Thin source target) (shape : Shape) (argument result : Ty) (grade : Grade)
      (values : Phrase source (.val (.tensor shape argument)))
      (values' : Phrase target (.val (.tensor shape argument)))
      (body : Phrase (argument :: source) (.code grade result))
      (body' : Phrase (argument :: target) (.code grade result)) :
      Drops source target t _ values values' → Drops _ _ (.keep source target argument t) _ body body' →
      Drops source target t _ (.vmap values body) (.vmap values' body')
  | thunk (source target : Ctx) (t : Thin source target) (grade : Grade) (result : Ty)
      (a : Phrase source (.code grade result)) (a' : Phrase target (.code grade result)) :
      Drops source target t _ a a' → Drops source target t _ (.thunk a) (.thunk a')
  | force (source target : Ctx) (t : Thin source target) (grade : Grade) (result : Ty)
      (a : Phrase source (.val (.thunk grade result))) (a' : Phrase target (.val (.thunk grade result))) :
      Drops source target t _ a a' → Drops source target t _ (.force a) (.force a')
  | promote (source target : Ctx) (t : Thin source target) (result : Ty)
      (a : Phrase source (.code .sfin result)) (a' : Phrase target (.code .sfin result)) :
      Drops source target t _ a a' → Drops source target t _ (.promote a) (.promote a')
  | fail (source target : Ctx) (t : Thin source target) (result : Ty) :
      Drops source target t _ (.fail (result := result)) .fail
  | fix (source target : Ctx) (t : Thin source target) (state result : Ty)
      (init : Phrase source (.val state)) (init' : Phrase target (.val state))
      (body : Phrase (state :: .arrow state (.thunk .sfin result) :: source) (.code .sfin result))
      (body' : Phrase (state :: .arrow state (.thunk .sfin result) :: target) (.code .sfin result)) :
      Drops source target t _ init init' →
      Drops _ _ (.keep _ _ state (.keep source target (.arrow state (.thunk .sfin result)) t)) _ body body' →
      Drops source target t _ (.fix init body) (.fix init' body')
  | rankFix (source target : Ctx) (t : Thin source target) (state result rankTy : Ty) (grade : Grade)
      (order : RankType rankTy) (rank : Phrase [state] (.val rankTy))
      (init : Phrase source (.val state)) (init' : Phrase target (.val state))
      (body : Phrase (state :: .arrow state (.thunk grade (.sum .unit result)) :: source) (.code grade result))
      (body' : Phrase (state :: .arrow state (.thunk grade (.sum .unit result)) :: target) (.code grade result)) :
      Drops source target t _ init init' →
      Drops _ _ (.keep _ _ state (.keep source target (.arrow state (.thunk grade (.sum .unit result))) t)) _ body body' →
      Drops source target t _ (.rankFix order rank init body) (.rankFix order rank init' body')
  | foldM (source target : Ctx) (t : Thin source target) (element state : Ty) (grade : Grade)
      (init : Phrase source (.code grade state)) (init' : Phrase target (.code grade state))
      (step : Phrase (element :: state :: source) (.code grade state))
      (step' : Phrase (element :: state :: target) (.code grade state))
      (rows : Phrase source (.val (.list element))) (rows' : Phrase target (.val (.list element))) :
      Drops source target t _ init init' →
      Drops _ _ (.keep _ _ element (.keep source target state t)) _ step step' →
      Drops source target t _ rows rows' →
      Drops source target t _ (.foldM init step rows) (.foldM init' step' rows')
  | normalizeTotal (source target : Ctx) (t : Thin source target) (result : Ty)
      (a : Phrase source (.code .sfin result)) (a' : Phrase target (.code .sfin result)) :
      Drops source target t _ a a' → Drops source target t _ (.normalizeTotal a) (.normalizeTotal a')
  | roll (source target : Ctx) (t : Thin source target) (children : Children) (fields : Fields children)
      (sort : Nat) (a : Phrase source (.val (Ty.layer children fields sort)))
      (a' : Phrase target (.val (Ty.layer children fields sort))) :
      Drops source target t _ a a' → Drops source target t _ (.roll a) (.roll a')
  | unroll (source target : Ctx) (t : Thin source target) (children : Children) (fields : Fields children)
      (sort : Nat) (layer : Ty)
      (a : Phrase source (.val (.data children fields sort))) (a' : Phrase target (.val (.data children fields sort)))
      (same : PLift (Ty.layer children fields sort = layer)) :
      Drops source target t _ a a' → Drops source target t _ (.unroll a same) (.unroll a' same)
  | fold (source target : Ctx) (t : Thin source target) (children : Children) (fields : Fields children)
      (results : List Ty) (sort : Nat) (result : Ty)
      (algebra : Phrase source (.val (Ty.algebra fields results)))
      (algebra' : Phrase target (.val (Ty.algebra fields results)))
      (tree : Phrase source (.val (.data children fields sort)))
      (tree' : Phrase target (.val (.data children fields sort)))
      (same : PLift (results.getD sort .unit = result)) :
      Drops source target t _ algebra algebra' → Drops source target t _ tree tree' →
      Drops source target t _ (.fold algebra tree same) (.fold algebra' tree' same)

/-- `σ'` is `σ` beneath the thinnings `s` of its source and `t` of its target:
each image of a variable `s` keeps is related at `t`, and each variable `s`
erases is sent to one `t` erases. -/
inductive SubstDrops : (S S' T T' : Ctx) → Thin S S' → Thin T T' → Substitution S T →
    Substitution S' T' → Prop where
  | closed (T T' : Ctx) (t : Thin T T') (σ : Substitution [] T) (σ' : Substitution [] T') :
      SubstDrops [] [] T T' (.refl []) t σ σ'
  | id (T T' : Ctx) (t : Thin T T') : SubstDrops T T' T T' t t Substitution.id Substitution.id
  | push (S S' T T' : Ctx) (bound : Ty) (s : Thin S S') (t : Thin T T') (σ : Substitution S T)
      (σ' : Substitution S' T') (x : Phrase T (.val bound)) (x' : Phrase T' (.val bound)) :
      SubstDrops S S' T T' s t σ σ' → Drops T T' t _ x x' →
      SubstDrops (bound :: S) (bound :: S') T T' (.keep S S' bound s) t (σ.push x) (σ'.push x')
  | pushDropped (S S' T T' : Ctx) (bound : Ty) (s : Thin S S') (t : Thin T T') (σ : Substitution S T)
      (σ' : Substitution S' T') (v : Var T bound) :
      SubstDrops S S' T T' s t σ σ' → VarDropped T T' t bound v →
      SubstDrops (bound :: S) S' T T' (.drop S S' bound s) t (σ.push (.var v)) σ'
  | lift (S S' T T' : Ctx) (bound : Ty) (s : Thin S S') (t : Thin T T') (σ : Substitution S T)
      (σ' : Substitution S' T') : SubstDrops S S' T T' s t σ σ' →
      SubstDrops (bound :: S) (bound :: S') (bound :: T) (bound :: T') (.keep S S' bound s)
        (.keep T T' bound t) (Substitution.lift σ) (Substitution.lift σ')
  | single (T T' : Ctx) (bound : Ty) (t : Thin T T') (x : Phrase T (.val bound)) (x' : Phrase T' (.val bound)) :
      Drops T T' t _ x x' →
      SubstDrops (bound :: T) (bound :: T') T T' (.keep T T' bound t) t (Substitution.single x)
        (Substitution.single x')
  | comp (S S' M M' T T' : Ctx) (s : Thin S S') (m : Thin M M') (t : Thin T T')
      (σ : Substitution S M) (σ' : Substitution S' M') (τ : Substitution M T) (τ' : Substitution M' T') :
      SubstDrops S S' M M' s m σ σ' → SubstDrops M M' T T' m t τ τ' →
      SubstDrops S S' T T' s t (σ.comp τ) (σ'.comp τ')

end

theorem Thin.rename_keep {source target : Ctx} {bound : Ty} (t : Thin source target) :
    ((Thin.keep source target bound t).rename : PartialRenaming (bound :: source) (bound :: target)) =
      (PartialRenaming.lift t.rename : PartialRenaming (bound :: source) (bound :: target)) :=
  rfl

theorem Thin.rename_keep_tail {source target : Ctx} {bound ty : Ty} (t : Thin source target)
    (v : Var source ty) :
    (Thin.keep source target bound t).rename (.tail v) = Var.tail <$> t.rename v :=
  rfl

theorem Ident.rename {context : Ctx} {t : Thin context context} (ident : Ident context t) :
    ∀ {ty : Ty} (v : Var context ty), t.rename v = some v := by
  induction ident with
  | refl => intro _ _; rfl
  | keep _ _ _ _ inner =>
    intro _ v
    cases v with
    | head => rfl
    | tail v => rw [Thin.rename_keep_tail, inner v]; rfl

theorem VarDrops.rename {source target : Ctx} {t : Thin source target} {ty : Ty}
    {v : Var source ty} {v' : Var target ty} (drops : VarDrops source target t ty v v') :
    t.rename v = some v' := by
  induction drops with
  | refl => rfl
  | head => rfl
  | keep _ _ _ _ _ _ _ _ inner => rw [Thin.rename_keep_tail, inner]; rfl
  | drop _ _ _ _ _ _ _ _ inner => exact inner

theorem VarDropped.rename {source target : Ctx} {t : Thin source target} {ty : Ty}
    {v : Var source ty} (dropped : VarDropped source target t ty v) : t.rename v = none := by
  induction dropped with
  | head => rfl
  | keep _ _ _ _ _ _ _ inner => rw [Thin.rename_keep_tail, inner]; rfl
  | drop _ _ _ _ _ _ _ inner => exact inner

theorem renameOption_ident {context : Ctx} {t : Thin context context} (ident : Ident context t)
    {judgment : Judgment} (p : Phrase context judgment) : PartialRenaming.renameOption p t.rename = some p := by
  have same : (t.rename : PartialRenaming context context) = fun {_} v => some v := by
    funext _ v
    exact ident.rename v
  rw [same]
  exact PartialRenaming.renameOption_identity p

/-- What a related map gives `renameOption_subst`: each image read through `t`
is the related map's image of the variable read through `s`. -/
abbrev SubstAgrees {S S' T T' : Ctx} (s : Thin S S') (t : Thin T T') (σ : Substitution S T)
    (σ' : Substitution S' T') : Prop :=
  ∀ {ty : Ty} (v : Var S ty),
    PartialRenaming.renameOption (σ v) t.rename = (s.rename v).map (fun image => σ' image)

theorem sound {source target : Ctx} {t : Thin source target} {judgment : Judgment}
    {p : Phrase source judgment} {p' : Phrase target judgment}
    (drops : Drops source target t judgment p p') : PartialRenaming.renameOption p t.rename = some p' := by
  refine Drops.rec
    (motive_1 := fun _ _ t _ p p' _ => PartialRenaming.renameOption p t.rename = some p')
    (motive_2 := fun _ _ _ _ s t σ σ' _ => SubstAgrees s t σ σ') ?same ?subst ?var ?unit ?atomEq
    ?indexEq ?indexArith ?literal ?pair ?projectFirst ?projectSecond ?inl ?inr ?valueSumCases ?lam
    ?app ?ite ?nullary ?unary ?binary ?reduce ?tabulate ?tensorIndex ?dotGeneral ?scatterAdd ?argsNil ?argsCons ?ret ?prim
    ?lift ?bind ?score ?sumCases ?superpose ?mem ?memRec ?vmap ?thunk ?force ?promote ?fail ?fix
    ?rankFix ?foldM
    ?normalizeTotal ?roll ?unroll ?fold ?closed ?id ?push ?pushDropped ?substLift ?single ?comp drops
  case same => intro _ _ _ p ident; exact renameOption_ident ident p
  case subst =>
    intro _ _ _ _ s t _ p p' σ σ' _ _ agrees found
    rw [PartialRenaming.renameOption_subst p s.rename t.rename σ σ' agrees, found]
    rfl
  case var =>
    intro _ _ _ _ _ _ drops
    simp only [PartialRenaming.renameOption_step, drops.rename]
    rfl
  case closed => intro _ _ _ _ _ _ v; nomatch v
  case id =>
    intro _ _ t _ v
    show PartialRenaming.renameOption (.var v) t.rename = _
    simp only [PartialRenaming.renameOption_step]
    cases t.rename v <;> rfl
  case push =>
    intro _ _ _ _ _ s t σ σ' x x' _ _ agrees found _ v
    cases v with
    | head =>
      show PartialRenaming.renameOption x t.rename = _
      rw [found]
      rfl
    | tail v =>
      show PartialRenaming.renameOption (σ v) t.rename = _
      rw [agrees v, Thin.rename_keep_tail]
      cases s.rename v <;> rfl
  case pushDropped =>
    intro _ _ _ _ _ s t σ σ' v _ dropped agrees _ w
    cases w with
    | head =>
      show PartialRenaming.renameOption (.var v) t.rename = _
      simp only [PartialRenaming.renameOption_step, dropped.rename]
      rfl
    | tail w => exact agrees w
  case substLift =>
    intro _ _ _ _ _ s t σ σ' _ agrees
    exact PartialRenaming.lift_substitution_agree s.rename t.rename σ σ' agrees
  case single =>
    intro _ _ _ t x x' _ found _ v
    cases v with
    | head =>
      show PartialRenaming.renameOption x t.rename = _
      rw [found]
      rfl
    | tail v =>
      show PartialRenaming.renameOption (.var v) t.rename = _
      rw [Thin.rename_keep_tail]
      simp only [PartialRenaming.renameOption_step]
      cases t.rename v <;> rfl
  case comp =>
    intro _ _ _ _ _ _ s m t σ σ' τ τ' _ _ first second _ v
    show PartialRenaming.renameOption ((σ v).subst τ) t.rename = _
    rw [PartialRenaming.renameOption_subst (σ v) m.rename t.rename τ τ' second, first v]
    cases s.rename v <;> rfl
  all_goals
    intros
    try simp only [Thin.rename_keep] at *
    simp only [PartialRenaming.renameOption_step, *]
    try rfl

end RePPL.Ch.Syntax.Binding.Drops
