module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Syntax.Type.WalkSimp
meta import RePPL.Ch.Syntax.Type.WalkSimp

@[expose] public section

/-! # Walks over `Phrase`

A structural walk over `Phrase` is `Phrase.walk` of an algebra: one field per
constructor, applied to a node's arguments and its children's results.
`Phrase.walkLazy` passes each child's result as a thunk, so a walk that stops
early never walks the rest. The equations of both hold by `rfl` and form the
simp set `phrase_walk`. A module that folds states its own function's equation
per constructor by `rfl`, and proves the function's laws through those. A
one-step classifier stays a view over `casesOn`. Only a module that folds
imports this one. -/

set_option autoImplicit false

universe u

namespace RePPL.Ch

open Probability.Discrete

namespace Phrase

section Walk

-- Nothing takes an algebra apart by its constructor, so Lean generates no
-- injectivity theorems for it.
set_option genInjectivity false in
/-- An algebra for `Phrase.walk`: one field per constructor, named for it.
A field takes the constructor's arguments, raw children among them, then one
result per child, in the constructor's order. The motive may read the phrase
and lands in any `Sort u`, so a field can compute data or prove a statement. -/
structure _root_.RePPL.Ch.Syntax.Core.Phrase.Algebra
    (motive : (context : Syntax.Core.Ctx) → (judgment : Syntax.Core.Judgment) → Syntax.Core.Phrase context judgment → Sort u) where
  var : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → (boundVar : Syntax.Core.Var context ty) →
    motive context (.val ty) (.var boundVar)
  unit : {context : Syntax.Core.Ctx} → motive context (.val .unit) .unit
  atomEq : {context : Syntax.Core.Ctx} → (left : Syntax.Core.Phrase context (.val .atom)) →
    (right : Syntax.Core.Phrase context (.val .atom)) → motive context (.val .atom) left →
    motive context (.val .atom) right → motive context (.val .bool) (.atomEq left right)
  indexEq : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → (left : Syntax.Core.Phrase context (.val (.index shape))) →
    (right : Syntax.Core.Phrase context (.val (.index shape))) → motive context (.val (.index shape)) left →
    motive context (.val (.index shape)) right → motive context (.val .bool) (.indexEq left right)
  indexArith : {context : Syntax.Core.Ctx} → {n m : Nat} → (op : Syntax.Core.IndexArith) →
    (left : Syntax.Core.Phrase context (.val (.index [n]))) → (right : Syntax.Core.Phrase context (.val (.index [m]))) →
    motive context (.val (.index [n])) left → motive context (.val (.index [m])) right →
    motive context (.val (Syntax.Core.Checked n)) (.indexArith op left right)
  literal : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → (form : Syntax.Core.LiteralForm .top ty) → (value : form.Carrier) →
    motive context (.val ty) (.literal form value)
  pair : {context : Syntax.Core.Ctx} → {leftTy rightTy : Syntax.Type.Ty} → (left : Syntax.Core.Phrase context (.val leftTy)) →
    (right : Syntax.Core.Phrase context (.val rightTy)) → motive context (.val leftTy) left →
    motive context (.val rightTy) right →
    motive context (.val (.product leftTy rightTy)) (.pair left right)
  projectFirst : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} →
    (child : Syntax.Core.Phrase context (.val (.product left right))) →
    motive context (.val (.product left right)) child →
    motive context (.val left) (.projectFirst child)
  projectSecond : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} →
    (child : Syntax.Core.Phrase context (.val (.product left right))) →
    motive context (.val (.product left right)) child →
    motive context (.val right) (.projectSecond child)
  inl : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} → (child : Syntax.Core.Phrase context (.val left)) →
    motive context (.val left) child → motive context (.val (.sum left right)) (.inl child)
  inr : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} → (child : Syntax.Core.Phrase context (.val right)) →
    motive context (.val right) child → motive context (.val (.sum left right)) (.inr child)
  valueSumCases : {context : Syntax.Core.Ctx} → {leftTy rightTy result : Syntax.Type.Ty} →
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy))) →
    (left : Syntax.Core.Phrase (leftTy :: context) (.val result)) →
    (right : Syntax.Core.Phrase (rightTy :: context) (.val result)) →
    motive context (.val (.sum leftTy rightTy)) scrutinee →
    motive (leftTy :: context) (.val result) left →
    motive (rightTy :: context) (.val result) right →
    motive context (.val result) (.valueSumCases scrutinee left right)
  lam : {context : Syntax.Core.Ctx} → {argument result : Syntax.Type.Ty} →
    (body : Syntax.Core.Phrase (argument :: context) (.val result)) →
    motive (argument :: context) (.val result) body →
    motive context (.val (.arrow argument result)) (.lam body)
  app : {context : Syntax.Core.Ctx} → {argumentTy result : Syntax.Type.Ty} →
    (function : Syntax.Core.Phrase context (.val (.arrow argumentTy result))) →
    (argument : Syntax.Core.Phrase context (.val argumentTy)) →
    motive context (.val (.arrow argumentTy result)) function →
    motive context (.val argumentTy) argument →
    motive context (.val result) (.app function argument)
  ite : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (condition : Syntax.Core.Phrase context (.val .bool)) →
    (left : Syntax.Core.Phrase context (.val result)) → (right : Syntax.Core.Phrase context (.val result)) →
    motive context (.val .bool) condition → motive context (.val result) left →
    motive context (.val result) right → motive context (.val result) (.ite condition left right)
  nullary : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (op : Syntax.Core.NullaryOp result) →
    motive context (.val result) (.nullary op)
  unary : {context : Syntax.Core.Ctx} → {argument result : Syntax.Type.Ty} → (op : Syntax.Core.UnaryOp argument result) →
    (operand : Syntax.Core.Phrase context (.val argument)) → motive context (.val argument) operand →
    motive context (.val result) (.unary op operand)
  binary : {context : Syntax.Core.Ctx} → {left right result : Syntax.Type.Ty} → (op : Syntax.Core.BinaryOp left right result) →
    (leftOperand : Syntax.Core.Phrase context (.val left)) → (rightOperand : Syntax.Core.Phrase context (.val right)) →
    motive context (.val left) leftOperand → motive context (.val right) rightOperand →
    motive context (.val result) (.binary op leftOperand rightOperand)
  reduce : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {element : Syntax.Type.Ty} → (op : Syntax.Core.Reduction) →
    (numeric : Syntax.Core.Numeric element) → (child : Syntax.Core.Phrase context (.val (.tensor shape element))) →
    motive context (.val (.tensor shape element)) child →
    motive context (.val element) (.reduce op numeric child)
  tabulate : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {element : Syntax.Type.Ty} →
    (body : Syntax.Core.Phrase (.index shape :: context) (.val element)) →
    motive (.index shape :: context) (.val element) body →
    motive context (.val (.tensor shape element)) (.tabulate body)
  tensorIndex : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {element : Syntax.Type.Ty} →
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element))) →
    (index : Syntax.Core.Phrase context (.val (.index shape))) →
    motive context (.val (.tensor shape element)) tensor →
    motive context (.val (.index shape)) index →
    motive context (.val element) (.tensorIndex tensor index)
  dotGeneral : {context : Syntax.Core.Ctx} → {lhsShape rhsShape outShape : Syntax.Type.Shape} →
    {element : Syntax.Type.Ty} → (spec : Syntax.Core.DotGeneralSpec) →
    (numeric : Syntax.Core.Numeric element) →
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)) →
    (lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element))) →
    (rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))) →
    motive context (.val (.tensor lhsShape element)) lhs →
    motive context (.val (.tensor rhsShape element)) rhs →
    motive context (.val (.tensor outShape element)) (.dotGeneral spec numeric valid lhs rhs)
  scatterAdd : {context : Syntax.Core.Ctx} → {targetShape updateShape : Syntax.Type.Shape} →
    {element : Syntax.Type.Ty} → (numeric : Syntax.Core.Numeric element) →
    (baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element))) →
    (indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape)))) →
    (updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))) →
    motive context (.val (.tensor targetShape element)) baseTensor →
    motive context (.val (.tensor updateShape (.index targetShape))) indices →
    motive context (.val (.tensor updateShape element)) updates →
    motive context (.val (.tensor targetShape element)) (.scatterAdd numeric baseTensor indices updates)
  roll : {context : Syntax.Core.Ctx} → {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} → {sort : Nat} →
    (child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))) →
    motive context (.val (Syntax.Type.Ty.layer children fields sort)) child →
    motive context (.val (.data children fields sort)) (.roll child)
  unroll : {context : Syntax.Core.Ctx} → {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} → {sort : Nat} →
    {layer : Syntax.Type.Ty} → (child : Syntax.Core.Phrase context (.val (.data children fields sort))) →
    (same : PLift (Syntax.Type.Ty.layer children fields sort = layer)) →
    motive context (.val (.data children fields sort)) child →
    motive context (.val layer) (.unroll child same)
  fold : {context : Syntax.Core.Ctx} → {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} →
    {results : List Syntax.Type.Ty} → {sort : Nat} → {result : Syntax.Type.Ty} →
    (algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results))) →
    (tree : Syntax.Core.Phrase context (.val (.data children fields sort))) →
    (same : PLift (results.getD sort .unit = result)) →
    motive context (.val (Syntax.Type.Ty.algebra fields results)) algebra →
    motive context (.val (.data children fields sort)) tree →
    motive context (.val result) (.fold algebra tree same)
  argsNil : {context : Syntax.Core.Ctx} → motive context (.args []) .argsNil
  argsCons : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → {types : List Syntax.Type.Ty} → (first : Syntax.Core.Phrase context (.val ty)) →
    (rest : Syntax.Core.Phrase context (.args types)) → motive context (.val ty) first →
    motive context (.args types) rest → motive context (.args (ty :: types)) (.argsCons first rest)
  ret : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (value : Syntax.Core.Phrase context (.val result)) →
    motive context (.val result) value → motive context (.code .prob result) (.ret value)
  prim : {context : Syntax.Core.Ctx} → (primitive : Syntax.Core.Prim) →
    (arguments : Syntax.Core.Phrase context (.args primitive.parameters)) →
    motive context (.args primitive.parameters) arguments →
    motive context (.code primitive.grade primitive.result) (.prim primitive arguments)
  lift : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (body : Syntax.Core.Phrase context (.code .prob result)) →
    motive context (.code .prob result) body → motive context (.code .sfin result) (.lift body)
  bind : {context : Syntax.Core.Ctx} → {first result : Syntax.Type.Ty} → {left right : Syntax.Type.Grade} →
    (source : Syntax.Core.Phrase context (.code left first)) →
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) →
    motive context (.code left first) source → motive (first :: context) (.code right result) body →
    motive context (.code (Syntax.Type.Grade.join left right) result) (.bind source body)
  score : {context : Syntax.Core.Ctx} → (weight : Syntax.Core.Phrase context (.val (.real .nonneg))) →
    motive context (.val (.real .nonneg)) weight → motive context (.code .sfin .unit) (.score weight)
  sumCases : {context : Syntax.Core.Ctx} → {leftTy rightTy result : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} →
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy))) →
    (left : Syntax.Core.Phrase (leftTy :: context) (.code grade result)) →
    (right : Syntax.Core.Phrase (rightTy :: context) (.code grade result)) →
    motive context (.val (.sum leftTy rightTy)) scrutinee →
    motive (leftTy :: context) (.code grade result) left →
    motive (rightTy :: context) (.code grade result) right →
    motive context (.code grade result) (.sumCases scrutinee left right)
  superpose : {context : Syntax.Core.Ctx} → {index result : Syntax.Type.Ty} → (countable : Syntax.Core.Key index) →
    (body : Syntax.Core.Phrase (index :: context) (.code .sfin result)) →
    motive (index :: context) (.code .sfin result) body →
    motive context (.code .sfin result) (.superpose countable body)
  mem : {context : Syntax.Core.Ctx} → {keyTy result : Syntax.Type.Ty} → (key : Syntax.Core.Key keyTy) →
    (body : Syntax.Core.Phrase (keyTy :: context) (.code .prob result)) →
    motive (keyTy :: context) (.code .prob result) body →
    motive context (.code .prob (.arrow keyTy result)) (.mem key body)
  memRec : {context : Syntax.Core.Ctx} → {keyTy result rankTy : Syntax.Type.Ty} →
    (key : Syntax.Core.Key keyTy) → (order : Syntax.Core.RankType rankTy) →
    (rank : Syntax.Core.Phrase [keyTy] (.val rankTy)) →
    (body : Syntax.Core.Phrase (keyTy :: .arrow keyTy (.sum .unit result) :: context) (.code .prob result)) →
    motive [keyTy] (.val rankTy) rank →
    motive (keyTy :: .arrow keyTy (.sum .unit result) :: context) (.code .prob result) body →
    motive context (.code .prob (.arrow keyTy result)) (.memRec key order rank body)
  vmap : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {argument result : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} →
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument))) →
    (body : Syntax.Core.Phrase (argument :: context) (.code grade result)) →
    motive context (.val (.tensor shape argument)) values →
    motive (argument :: context) (.code grade result) body →
    motive context (.code grade (.tensor shape result)) (.vmap values body)
  thunk : {context : Syntax.Core.Ctx} → {grade : Syntax.Type.Grade} → {result : Syntax.Type.Ty} →
    (body : Syntax.Core.Phrase context (.code grade result)) → motive context (.code grade result) body →
    motive context (.val (.thunk grade result)) (.thunk body)
  force : {context : Syntax.Core.Ctx} → {grade : Syntax.Type.Grade} → {result : Syntax.Type.Ty} →
    (value : Syntax.Core.Phrase context (.val (.thunk grade result))) →
    motive context (.val (.thunk grade result)) value →
    motive context (.code grade result) (.force value)
  promote : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (body : Syntax.Core.Phrase context (.code .sfin result)) →
    motive context (.code .sfin result) body → motive context (.code .prob result) (.promote body)
  fail : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → motive context (.code .sfin result) .fail
  fix : {context : Syntax.Core.Ctx} → {state result : Syntax.Type.Ty} → (initial : Syntax.Core.Phrase context (.val state)) →
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)) →
    motive context (.val state) initial →
    motive (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result) body →
    motive context (.code .sfin result) (.fix initial body)
  rankFix : {context : Syntax.Core.Ctx} → {state result rankTy : Syntax.Type.Ty} →
    {grade : Syntax.Type.Grade} → (order : Syntax.Core.RankType rankTy) →
    (rank : Syntax.Core.Phrase [state] (.val rankTy)) →
    (initial : Syntax.Core.Phrase context (.val state)) →
    (body : Syntax.Core.Phrase
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
      (.code grade result)) →
    motive [state] (.val rankTy) rank →
    motive context (.val state) initial →
    motive (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
      (.code grade result) body →
    motive context (.code grade result) (.rankFix order rank initial body)
  foldM : {context : Syntax.Core.Ctx} → {element state : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} →
    (initial : Syntax.Core.Phrase context (.code grade state)) →
    (step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)) →
    (rows : Syntax.Core.Phrase context (.val (.list element))) →
    motive context (.code grade state) initial →
    motive (element :: state :: context) (.code grade state) step →
    motive context (.val (.list element)) rows →
    motive context (.code grade state) (.foldM initial step rows)
  normalizeTotal : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (body : Syntax.Core.Phrase context (.code .sfin result)) →
    motive context (.code .sfin result) body →
    motive context (.code .prob (Syntax.Core.Normalized result)) (.normalizeTotal body)

variable
  {motive : (context : Syntax.Core.Ctx) →
    (judgment : Syntax.Core.Judgment) →
    Syntax.Core.Phrase context judgment →
    Sort u}

/-- The walk of an algebra: each node goes to its constructor's field, applied
to its arguments and its children's results. It is `Phrase.rec`, so each
constructor's equation holds by `rfl`, in the kernel too. Compiled code runs
`walkImpl` in its place. -/
noncomputable def _root_.RePPL.Ch.Syntax.Core.Phrase.walk
    (alg : Syntax.Core.Phrase.Algebra motive) :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      motive context judgment phrase :=
  fun phrase =>
    @Syntax.Core.Phrase.rec motive (@Syntax.Core.Phrase.Algebra.var motive alg)
      (@Syntax.Core.Phrase.Algebra.unit motive alg) (@Syntax.Core.Phrase.Algebra.atomEq motive alg)
      (@Syntax.Core.Phrase.Algebra.indexEq motive alg)
      (@Syntax.Core.Phrase.Algebra.indexArith motive alg)
      (@Syntax.Core.Phrase.Algebra.literal motive alg) (@Syntax.Core.Phrase.Algebra.pair motive alg)
      (@Syntax.Core.Phrase.Algebra.projectFirst motive alg)
      (@Syntax.Core.Phrase.Algebra.projectSecond motive alg)
      (@Syntax.Core.Phrase.Algebra.inl motive alg) (@Syntax.Core.Phrase.Algebra.inr motive alg)
      (@Syntax.Core.Phrase.Algebra.valueSumCases motive alg)
      (@Syntax.Core.Phrase.Algebra.lam motive alg) (@Syntax.Core.Phrase.Algebra.app motive alg)
      (@Syntax.Core.Phrase.Algebra.ite motive alg) (@Syntax.Core.Phrase.Algebra.nullary motive alg)
      (@Syntax.Core.Phrase.Algebra.unary motive alg) (@Syntax.Core.Phrase.Algebra.binary motive alg)
      (@Syntax.Core.Phrase.Algebra.reduce motive alg)
      (@Syntax.Core.Phrase.Algebra.tabulate motive alg)
      (@Syntax.Core.Phrase.Algebra.tensorIndex motive alg)
      (@Syntax.Core.Phrase.Algebra.dotGeneral motive alg)
      (@Syntax.Core.Phrase.Algebra.scatterAdd motive alg)
      (@Syntax.Core.Phrase.Algebra.argsNil motive alg)
      (@Syntax.Core.Phrase.Algebra.argsCons motive alg) (@Syntax.Core.Phrase.Algebra.ret motive alg)
      (@Syntax.Core.Phrase.Algebra.prim motive alg) (@Syntax.Core.Phrase.Algebra.lift motive alg)
      (@Syntax.Core.Phrase.Algebra.bind motive alg) (@Syntax.Core.Phrase.Algebra.score motive alg)
      (@Syntax.Core.Phrase.Algebra.sumCases motive alg)
      (@Syntax.Core.Phrase.Algebra.superpose motive alg)
      (@Syntax.Core.Phrase.Algebra.mem motive alg) (@Syntax.Core.Phrase.Algebra.vmap motive alg)
      (@Syntax.Core.Phrase.Algebra.thunk motive alg) (@Syntax.Core.Phrase.Algebra.force motive alg)
      (@Syntax.Core.Phrase.Algebra.promote motive alg) (@Syntax.Core.Phrase.Algebra.fail motive alg)
      (@Syntax.Core.Phrase.Algebra.fix motive alg)
      (@Syntax.Core.Phrase.Algebra.foldM motive alg)
      (@Syntax.Core.Phrase.Algebra.normalizeTotal motive alg)
      (@Syntax.Core.Phrase.Algebra.roll motive alg) (@Syntax.Core.Phrase.Algebra.unroll motive alg)
      (@Syntax.Core.Phrase.Algebra.fold motive alg)
      (@Syntax.Core.Phrase.Algebra.memRec motive alg)
      (@Syntax.Core.Phrase.Algebra.rankFix motive alg) _ _ phrase

variable (alg : Syntax.Core.Phrase.Algebra motive)

/-! The equations of `walk`, one per constructor, in the set `phrase_walk`. -/

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_var {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty) :
    Syntax.Core.Phrase.walk alg (.var boundVar : Syntax.Core.Phrase context (.val ty)) =
      alg.var boundVar :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_unit {context : Syntax.Core.Ctx} :
    Syntax.Core.Phrase.walk alg (.unit : Syntax.Core.Phrase context (.val .unit)) = alg.unit :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_atomEq {context : Syntax.Core.Ctx}
    (left : Syntax.Core.Phrase context (.val .atom))
    (right : Syntax.Core.Phrase context (.val .atom)) :
    Syntax.Core.Phrase.walk alg (.atomEq left right : Syntax.Core.Phrase context (.val .bool)) =
      alg.atomEq left right (Syntax.Core.Phrase.walk alg left)
        (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_indexEq {context : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} (left : Syntax.Core.Phrase context (.val (.index shape)))
    (right : Syntax.Core.Phrase context (.val (.index shape))) :
    Syntax.Core.Phrase.walk alg (.indexEq left right : Syntax.Core.Phrase context (.val .bool)) =
      alg.indexEq left right (Syntax.Core.Phrase.walk alg left)
        (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_indexArith
    {context : Syntax.Core.Ctx} {n m : Nat} (op : Syntax.Core.IndexArith)
    (left : Syntax.Core.Phrase context (.val (.index [n])))
    (right : Syntax.Core.Phrase context (.val (.index [m]))) :
    Syntax.Core.Phrase.walk alg
        (.indexArith op left right : Syntax.Core.Phrase context (.val (Syntax.Core.Checked n))) =
      alg.indexArith op left right (Syntax.Core.Phrase.walk alg left)
        (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_literal {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
    Syntax.Core.Phrase.walk alg (.literal form value : Syntax.Core.Phrase context (.val ty)) =
      alg.literal form value :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_pair {context : Syntax.Core.Ctx}
    {leftTy rightTy : Syntax.Type.Ty} (left : Syntax.Core.Phrase context (.val leftTy))
    (right : Syntax.Core.Phrase context (.val rightTy)) :
    Syntax.Core.Phrase.walk alg
        (.pair left right : Syntax.Core.Phrase context (.val (.product leftTy rightTy))) =
      alg.pair left right (Syntax.Core.Phrase.walk alg left) (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_projectFirst
    {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right))) :
    Syntax.Core.Phrase.walk alg (.projectFirst child : Syntax.Core.Phrase context (.val left)) =
      alg.projectFirst child (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_projectSecond
    {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right))) :
    Syntax.Core.Phrase.walk alg (.projectSecond child : Syntax.Core.Phrase context (.val right)) =
      alg.projectSecond child (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_inl {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} (child : Syntax.Core.Phrase context (.val left)) :
    Syntax.Core.Phrase.walk alg (.inl child : Syntax.Core.Phrase context (.val (.sum left right))) =
      alg.inl child (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_inr {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} (child : Syntax.Core.Phrase context (.val right)) :
    Syntax.Core.Phrase.walk alg (.inr child : Syntax.Core.Phrase context (.val (.sum left right))) =
      alg.inr child (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_valueSumCases
    {context : Syntax.Core.Ctx} {leftTy rightTy result : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy)))
    (left : Syntax.Core.Phrase (leftTy :: context) (.val result))
    (right : Syntax.Core.Phrase (rightTy :: context) (.val result)) :
    Syntax.Core.Phrase.walk alg
        (.valueSumCases scrutinee left right : Syntax.Core.Phrase context (.val result)) =
      alg.valueSumCases scrutinee left right (Syntax.Core.Phrase.walk alg scrutinee)
        (Syntax.Core.Phrase.walk alg left) (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_lam {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result)) :
    Syntax.Core.Phrase.walk alg
        (.lam body : Syntax.Core.Phrase context (.val (.arrow argument result))) =
      alg.lam body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_app {context : Syntax.Core.Ctx}
    {argumentTy result : Syntax.Type.Ty}
    (function : Syntax.Core.Phrase context (.val (.arrow argumentTy result)))
    (argument : Syntax.Core.Phrase context (.val argumentTy)) :
    Syntax.Core.Phrase.walk alg
        (.app function argument : Syntax.Core.Phrase context (.val result)) =
      alg.app function argument (Syntax.Core.Phrase.walk alg function)
        (Syntax.Core.Phrase.walk alg argument) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_ite {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (condition : Syntax.Core.Phrase context (.val .bool))
    (left : Syntax.Core.Phrase context (.val result))
    (right : Syntax.Core.Phrase context (.val result)) :
    Syntax.Core.Phrase.walk alg
        (.ite condition left right : Syntax.Core.Phrase context (.val result)) =
      alg.ite condition left right (Syntax.Core.Phrase.walk alg condition)
        (Syntax.Core.Phrase.walk alg left) (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_nullary {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result) :
    Syntax.Core.Phrase.walk alg (.nullary op : Syntax.Core.Phrase context (.val result)) =
      alg.nullary op :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_unary {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp argument result)
    (operand : Syntax.Core.Phrase context (.val argument)) :
    Syntax.Core.Phrase.walk alg (.unary op operand : Syntax.Core.Phrase context (.val result)) =
      alg.unary op operand (Syntax.Core.Phrase.walk alg operand) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_binary {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} (op : Syntax.Core.BinaryOp left right result)
    (leftOperand : Syntax.Core.Phrase context (.val left))
    (rightOperand : Syntax.Core.Phrase context (.val right)) :
    Syntax.Core.Phrase.walk alg
        (.binary op leftOperand rightOperand : Syntax.Core.Phrase context (.val result)) =
      alg.binary op leftOperand rightOperand (Syntax.Core.Phrase.walk alg leftOperand)
        (Syntax.Core.Phrase.walk alg rightOperand) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_reduce {context : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty} (op : Syntax.Core.Reduction)
    (numeric : Syntax.Core.Numeric element)
    (child : Syntax.Core.Phrase context (.val (.tensor shape element))) :
    Syntax.Core.Phrase.walk alg
        (.reduce op numeric child : Syntax.Core.Phrase context (.val element)) =
      alg.reduce op numeric child (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_tabulate {context : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.index shape :: context) (.val element)) :
    Syntax.Core.Phrase.walk alg
        (.tabulate body : Syntax.Core.Phrase context (.val (.tensor shape element))) =
      alg.tabulate body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_tensorIndex
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element)))
    (index : Syntax.Core.Phrase context (.val (.index shape))) :
    Syntax.Core.Phrase.walk alg
        (.tensorIndex tensor index : Syntax.Core.Phrase context (.val element)) =
      alg.tensorIndex tensor index (Syntax.Core.Phrase.walk alg tensor)
        (Syntax.Core.Phrase.walk alg index) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_dotGeneral
    {context : Syntax.Core.Ctx} {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
    (numeric : Syntax.Core.Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element)))
    (rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))) :
    Syntax.Core.Phrase.walk alg
        (.dotGeneral spec numeric valid lhs rhs :
          Syntax.Core.Phrase context (.val (.tensor outShape element))) =
      alg.dotGeneral spec numeric valid lhs rhs (Syntax.Core.Phrase.walk alg lhs)
        (Syntax.Core.Phrase.walk alg rhs) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_scatterAdd
    {context : Syntax.Core.Ctx} {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    (baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element)))
    (indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape))))
    (updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))) :
    Syntax.Core.Phrase.walk alg
        (.scatterAdd numeric baseTensor indices updates :
          Syntax.Core.Phrase context (.val (.tensor targetShape element))) =
      alg.scatterAdd numeric baseTensor indices updates (Syntax.Core.Phrase.walk alg baseTensor)
        (Syntax.Core.Phrase.walk alg indices) (Syntax.Core.Phrase.walk alg updates) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_roll {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    (child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))) :
    Syntax.Core.Phrase.walk alg
        (.roll child : Syntax.Core.Phrase context (.val (.data children fields sort))) =
      alg.roll child (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_unroll {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    {layer : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (same : PLift (Syntax.Type.Ty.layer children fields sort = layer)) :
    Syntax.Core.Phrase.walk alg (.unroll child same : Syntax.Core.Phrase context (.val layer)) =
      alg.unroll child same (Syntax.Core.Phrase.walk alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_fold {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    {results : List Syntax.Type.Ty} {sort : Nat} {result : Syntax.Type.Ty}
    (algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results)))
    (tree : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (same : PLift (results.getD sort .unit = result)) :
    Syntax.Core.Phrase.walk alg
        (.fold algebra tree same : Syntax.Core.Phrase context (.val result)) =
      alg.fold algebra tree same (Syntax.Core.Phrase.walk alg algebra)
        (Syntax.Core.Phrase.walk alg tree) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_argsNil {context : Syntax.Core.Ctx} :
    Syntax.Core.Phrase.walk alg (.argsNil : Syntax.Core.Phrase context (.args [])) = alg.argsNil :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_argsCons {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    (first : Syntax.Core.Phrase context (.val ty))
    (rest : Syntax.Core.Phrase context (.args types)) :
    Syntax.Core.Phrase.walk alg
        (.argsCons first rest : Syntax.Core.Phrase context (.args (ty :: types))) =
      alg.argsCons first rest (Syntax.Core.Phrase.walk alg first)
        (Syntax.Core.Phrase.walk alg rest) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_ret {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (value : Syntax.Core.Phrase context (.val result)) :
    Syntax.Core.Phrase.walk alg (.ret value : Syntax.Core.Phrase context (.code .prob result)) =
      alg.ret value (Syntax.Core.Phrase.walk alg value) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_prim {context : Syntax.Core.Ctx}
    (primitive : Syntax.Core.Prim)
    (arguments : Syntax.Core.Phrase context (.args primitive.parameters)) :
    Syntax.Core.Phrase.walk alg
        (.prim primitive arguments : Syntax.Core.Phrase context
          (.code primitive.grade primitive.result)) =
      alg.prim primitive arguments (Syntax.Core.Phrase.walk alg arguments) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_lift {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (body : Syntax.Core.Phrase context (.code .prob result)) :
    Syntax.Core.Phrase.walk alg (.lift body : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.lift body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_bind {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) :
    Syntax.Core.Phrase.walk alg
        (.bind source body : Syntax.Core.Phrase context
          (.code (Syntax.Type.Grade.join left right) result)) =
      alg.bind source body (Syntax.Core.Phrase.walk alg source)
        (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_score {context : Syntax.Core.Ctx}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg))) :
    Syntax.Core.Phrase.walk alg (.score weight : Syntax.Core.Phrase context (.code .sfin .unit)) =
      alg.score weight (Syntax.Core.Phrase.walk alg weight) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_sumCases {context : Syntax.Core.Ctx}
    {leftTy rightTy result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy)))
    (left : Syntax.Core.Phrase (leftTy :: context) (.code grade result))
    (right : Syntax.Core.Phrase (rightTy :: context) (.code grade result)) :
    Syntax.Core.Phrase.walk alg
        (.sumCases scrutinee left right : Syntax.Core.Phrase context (.code grade result)) =
      alg.sumCases scrutinee left right (Syntax.Core.Phrase.walk alg scrutinee)
        (Syntax.Core.Phrase.walk alg left) (Syntax.Core.Phrase.walk alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_superpose {context : Syntax.Core.Ctx}
    {index result : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    (body : Syntax.Core.Phrase (index :: context) (.code .sfin result)) :
    Syntax.Core.Phrase.walk alg
        (.superpose countable body : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.superpose countable body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_mem {context : Syntax.Core.Ctx}
    {keyTy result : Syntax.Type.Ty} (key : Syntax.Core.Key keyTy)
    (body : Syntax.Core.Phrase (keyTy :: context) (.code .prob result)) :
    Syntax.Core.Phrase.walk alg
        (.mem key body : Syntax.Core.Phrase context (.code .prob (.arrow keyTy result))) =
      alg.mem key body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_memRec {context : Syntax.Core.Ctx}
    {keyTy result rankTy : Syntax.Type.Ty} (key : Syntax.Core.Key keyTy)
    (order : Syntax.Core.RankType rankTy) (rank : Syntax.Core.Phrase [keyTy] (.val rankTy))
    (body : Syntax.Core.Phrase (keyTy :: .arrow keyTy (.sum .unit result) :: context) (.code .prob result)) :
    Syntax.Core.Phrase.walk alg (.memRec key order rank body) =
      alg.memRec key order rank body (Syntax.Core.Phrase.walk alg rank)
        (Syntax.Core.Phrase.walk alg body) := rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_vmap {context : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument)))
    (body : Syntax.Core.Phrase (argument :: context) (.code grade result)) :
    Syntax.Core.Phrase.walk alg
        (.vmap values body : Syntax.Core.Phrase context (.code grade (.tensor shape result))) =
      alg.vmap values body (Syntax.Core.Phrase.walk alg values)
        (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_thunk {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code grade result)) :
    Syntax.Core.Phrase.walk alg
        (.thunk body : Syntax.Core.Phrase context (.val (.thunk grade result))) =
      alg.thunk body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_force {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val (.thunk grade result))) :
    Syntax.Core.Phrase.walk alg (.force value : Syntax.Core.Phrase context (.code grade result)) =
      alg.force value (Syntax.Core.Phrase.walk alg value) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_promote {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (body : Syntax.Core.Phrase context (.code .sfin result)) :
    Syntax.Core.Phrase.walk alg (.promote body : Syntax.Core.Phrase context (.code .prob result)) =
      alg.promote body (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_fail {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} :
    Syntax.Core.Phrase.walk alg (.fail : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.fail :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_fix {context : Syntax.Core.Ctx}
    {state result : Syntax.Type.Ty} (initial : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)) :
    Syntax.Core.Phrase.walk alg
        (.fix initial body : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.fix initial body (Syntax.Core.Phrase.walk alg initial)
        (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_rankFix {context : Syntax.Core.Ctx}
    {state result rankTy : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (order : Syntax.Core.RankType rankTy) (rank : Syntax.Core.Phrase [state] (.val rankTy))
    (initial : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
      (.code grade result)) :
    Syntax.Core.Phrase.walk alg (.rankFix order rank initial body) =
      alg.rankFix order rank initial body (Syntax.Core.Phrase.walk alg rank)
        (Syntax.Core.Phrase.walk alg initial) (Syntax.Core.Phrase.walk alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_foldM {context : Syntax.Core.Ctx}
    {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (initial : Syntax.Core.Phrase context (.code grade state))
    (step : Syntax.Core.Phrase (element :: state :: context) (.code grade state))
    (rows : Syntax.Core.Phrase context (.val (.list element))) :
    Syntax.Core.Phrase.walk alg
        (.foldM initial step rows : Syntax.Core.Phrase context (.code grade state)) =
      alg.foldM initial step rows (Syntax.Core.Phrase.walk alg initial)
        (Syntax.Core.Phrase.walk alg step) (Syntax.Core.Phrase.walk alg rows) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_normalizeTotal
    {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code .sfin result)) :
    Syntax.Core.Phrase.walk alg
        (.normalizeTotal body : Syntax.Core.Phrase context
          (.code .prob (Syntax.Core.Normalized result))) =
      alg.normalizeTotal body (Syntax.Core.Phrase.walk alg body) :=
  rfl

/-- `walk`'s compiled twin, by `match`. Its `@[csimp]` proof makes compiled code
run it in place of `walk`. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.walkImpl (alg : Syntax.Core.Phrase.Algebra motive) :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      motive context judgment phrase
  | _, _, .var boundVar => alg.var boundVar
  | _, _, .unit => alg.unit
  | _, _, .atomEq left right => alg.atomEq left right (walkImpl alg left) (walkImpl alg right)
  | _, _, .indexEq left right => alg.indexEq left right (walkImpl alg left) (walkImpl alg right)
  | _, _, .indexArith op left right =>
      alg.indexArith op left right (walkImpl alg left) (walkImpl alg right)
  | _, _, .literal form value => alg.literal form value
  | _, _, .pair left right => alg.pair left right (walkImpl alg left) (walkImpl alg right)
  | _, _, .projectFirst child => alg.projectFirst child (walkImpl alg child)
  | _, _, .projectSecond child => alg.projectSecond child (walkImpl alg child)
  | _, _, .inl child => alg.inl child (walkImpl alg child)
  | _, _, .inr child => alg.inr child (walkImpl alg child)
  | _, _, .valueSumCases scrutinee left right =>
      alg.valueSumCases scrutinee left right (walkImpl alg scrutinee) (walkImpl alg left)
        (walkImpl alg right)
  | _, _, .lam body => alg.lam body (walkImpl alg body)
  | _, _, .app function argument =>
      alg.app function argument (walkImpl alg function) (walkImpl alg argument)
  | _, _, .ite condition left right =>
      alg.ite condition left right (walkImpl alg condition) (walkImpl alg left) (walkImpl alg right)
  | _, _, .nullary op => alg.nullary op
  | _, _, .unary op operand => alg.unary op operand (walkImpl alg operand)
  | _, _, .binary op leftOperand rightOperand =>
      alg.binary op leftOperand rightOperand (walkImpl alg leftOperand) (walkImpl alg rightOperand)
  | _, _, .reduce op numeric child => alg.reduce op numeric child (walkImpl alg child)
  | _, _, .tabulate body => alg.tabulate body (walkImpl alg body)
  | _, _, .tensorIndex tensor index =>
      alg.tensorIndex tensor index (walkImpl alg tensor) (walkImpl alg index)
  | _, _, .dotGeneral spec numeric valid lhs rhs =>
      alg.dotGeneral spec numeric valid lhs rhs (walkImpl alg lhs) (walkImpl alg rhs)
  | _, _, .scatterAdd numeric baseTensor indices updates =>
      alg.scatterAdd numeric baseTensor indices updates (walkImpl alg baseTensor)
        (walkImpl alg indices) (walkImpl alg updates)
  | _, _, .roll child => alg.roll child (walkImpl alg child)
  | _, _, .unroll child same => alg.unroll child same (walkImpl alg child)
  | _, _, .fold algebra tree same =>
      alg.fold algebra tree same (walkImpl alg algebra) (walkImpl alg tree)
  | _, _, .argsNil => alg.argsNil
  | _, _, .argsCons first rest => alg.argsCons first rest (walkImpl alg first) (walkImpl alg rest)
  | _, _, .ret value => alg.ret value (walkImpl alg value)
  | _, _, .prim primitive arguments => alg.prim primitive arguments (walkImpl alg arguments)
  | _, _, .lift body => alg.lift body (walkImpl alg body)
  | _, _, .bind source body => alg.bind source body (walkImpl alg source) (walkImpl alg body)
  | _, _, .score weight => alg.score weight (walkImpl alg weight)
  | _, _, .sumCases scrutinee left right =>
      alg.sumCases scrutinee left right (walkImpl alg scrutinee) (walkImpl alg left)
        (walkImpl alg right)
  | _, _, .superpose countable body => alg.superpose countable body (walkImpl alg body)
  | _, _, .mem key body => alg.mem key body (walkImpl alg body)
  | _, _, .memRec key order rank body => alg.memRec key order rank body (walkImpl alg rank) (walkImpl alg body)
  | _, _, .vmap values body => alg.vmap values body (walkImpl alg values) (walkImpl alg body)
  | _, _, .thunk body => alg.thunk body (walkImpl alg body)
  | _, _, .force value => alg.force value (walkImpl alg value)
  | _, _, .promote body => alg.promote body (walkImpl alg body)
  | _, _, .fail => alg.fail
  | _, _, .fix initial body => alg.fix initial body (walkImpl alg initial) (walkImpl alg body)
  | _, _, .rankFix order rank initial body =>
      alg.rankFix order rank initial body (walkImpl alg rank) (walkImpl alg initial)
        (walkImpl alg body)
  | _, _, .foldM initial step rows =>
      alg.foldM initial step rows (walkImpl alg initial) (walkImpl alg step) (walkImpl alg rows)
  | _, _, .normalizeTotal body => alg.normalizeTotal body (walkImpl alg body)
termination_by structural _ _ phrase => phrase

@[csimp] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walk_eq_walkImpl :
    @Syntax.Core.Phrase.walk = @Syntax.Core.Phrase.walkImpl := by
  funext motive alg context judgment phrase
  induction phrase <;> simp only [phrase_walk, *] <;> rfl

end Walk

section WalkLazy

-- Nothing takes an algebra apart by its constructor, so Lean generates no
-- injectivity theorems for it.
set_option genInjectivity false in
/-- An algebra for `Phrase.walkLazy`: as `Phrase.Algebra`, with each child's
result delayed behind `Unit`. A field that never forces a child never
walks it, in compiled code as in the kernel. -/
structure _root_.RePPL.Ch.Syntax.Core.Phrase.LazyAlgebra
    (motive : (context : Syntax.Core.Ctx) → (judgment : Syntax.Core.Judgment) → Syntax.Core.Phrase context judgment → Sort u) where
  var : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → (boundVar : Syntax.Core.Var context ty) →
    motive context (.val ty) (.var boundVar)
  unit : {context : Syntax.Core.Ctx} → motive context (.val .unit) .unit
  atomEq : {context : Syntax.Core.Ctx} → (left : Syntax.Core.Phrase context (.val .atom)) →
    (right : Syntax.Core.Phrase context (.val .atom)) → (Unit → motive context (.val .atom) left) →
    (Unit → motive context (.val .atom) right) → motive context (.val .bool) (.atomEq left right)
  indexEq : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → (left : Syntax.Core.Phrase context (.val (.index shape))) →
    (right : Syntax.Core.Phrase context (.val (.index shape))) →
    (Unit → motive context (.val (.index shape)) left) →
    (Unit → motive context (.val (.index shape)) right) →
    motive context (.val .bool) (.indexEq left right)
  indexArith : {context : Syntax.Core.Ctx} → {n m : Nat} → (op : Syntax.Core.IndexArith) →
    (left : Syntax.Core.Phrase context (.val (.index [n]))) → (right : Syntax.Core.Phrase context (.val (.index [m]))) →
    (Unit → motive context (.val (.index [n])) left) →
    (Unit → motive context (.val (.index [m])) right) →
    motive context (.val (Syntax.Core.Checked n)) (.indexArith op left right)
  literal : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → (form : Syntax.Core.LiteralForm .top ty) → (value : form.Carrier) →
    motive context (.val ty) (.literal form value)
  pair : {context : Syntax.Core.Ctx} → {leftTy rightTy : Syntax.Type.Ty} → (left : Syntax.Core.Phrase context (.val leftTy)) →
    (right : Syntax.Core.Phrase context (.val rightTy)) → (Unit → motive context (.val leftTy) left) →
    (Unit → motive context (.val rightTy) right) →
    motive context (.val (.product leftTy rightTy)) (.pair left right)
  projectFirst : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} →
    (child : Syntax.Core.Phrase context (.val (.product left right))) →
    (Unit → motive context (.val (.product left right)) child) →
    motive context (.val left) (.projectFirst child)
  projectSecond : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} →
    (child : Syntax.Core.Phrase context (.val (.product left right))) →
    (Unit → motive context (.val (.product left right)) child) →
    motive context (.val right) (.projectSecond child)
  inl : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} → (child : Syntax.Core.Phrase context (.val left)) →
    (Unit → motive context (.val left) child) → motive context (.val (.sum left right)) (.inl child)
  inr : {context : Syntax.Core.Ctx} → {left right : Syntax.Type.Ty} → (child : Syntax.Core.Phrase context (.val right)) →
    (Unit → motive context (.val right) child) →
    motive context (.val (.sum left right)) (.inr child)
  valueSumCases : {context : Syntax.Core.Ctx} → {leftTy rightTy result : Syntax.Type.Ty} →
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy))) →
    (left : Syntax.Core.Phrase (leftTy :: context) (.val result)) →
    (right : Syntax.Core.Phrase (rightTy :: context) (.val result)) →
    (Unit → motive context (.val (.sum leftTy rightTy)) scrutinee) →
    (Unit → motive (leftTy :: context) (.val result) left) →
    (Unit → motive (rightTy :: context) (.val result) right) →
    motive context (.val result) (.valueSumCases scrutinee left right)
  lam : {context : Syntax.Core.Ctx} → {argument result : Syntax.Type.Ty} →
    (body : Syntax.Core.Phrase (argument :: context) (.val result)) →
    (Unit → motive (argument :: context) (.val result) body) →
    motive context (.val (.arrow argument result)) (.lam body)
  app : {context : Syntax.Core.Ctx} → {argumentTy result : Syntax.Type.Ty} →
    (function : Syntax.Core.Phrase context (.val (.arrow argumentTy result))) →
    (argument : Syntax.Core.Phrase context (.val argumentTy)) →
    (Unit → motive context (.val (.arrow argumentTy result)) function) →
    (Unit → motive context (.val argumentTy) argument) →
    motive context (.val result) (.app function argument)
  ite : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (condition : Syntax.Core.Phrase context (.val .bool)) →
    (left : Syntax.Core.Phrase context (.val result)) → (right : Syntax.Core.Phrase context (.val result)) →
    (Unit → motive context (.val .bool) condition) → (Unit → motive context (.val result) left) →
    (Unit → motive context (.val result) right) →
    motive context (.val result) (.ite condition left right)
  nullary : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (op : Syntax.Core.NullaryOp result) →
    motive context (.val result) (.nullary op)
  unary : {context : Syntax.Core.Ctx} → {argument result : Syntax.Type.Ty} → (op : Syntax.Core.UnaryOp argument result) →
    (operand : Syntax.Core.Phrase context (.val argument)) → (Unit → motive context (.val argument) operand) →
    motive context (.val result) (.unary op operand)
  binary : {context : Syntax.Core.Ctx} → {left right result : Syntax.Type.Ty} → (op : Syntax.Core.BinaryOp left right result) →
    (leftOperand : Syntax.Core.Phrase context (.val left)) → (rightOperand : Syntax.Core.Phrase context (.val right)) →
    (Unit → motive context (.val left) leftOperand) →
    (Unit → motive context (.val right) rightOperand) →
    motive context (.val result) (.binary op leftOperand rightOperand)
  reduce : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {element : Syntax.Type.Ty} → (op : Syntax.Core.Reduction) →
    (numeric : Syntax.Core.Numeric element) → (child : Syntax.Core.Phrase context (.val (.tensor shape element))) →
    (Unit → motive context (.val (.tensor shape element)) child) →
    motive context (.val element) (.reduce op numeric child)
  tabulate : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {element : Syntax.Type.Ty} →
    (body : Syntax.Core.Phrase (.index shape :: context) (.val element)) →
    (Unit → motive (.index shape :: context) (.val element) body) →
    motive context (.val (.tensor shape element)) (.tabulate body)
  tensorIndex : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {element : Syntax.Type.Ty} →
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element))) →
    (index : Syntax.Core.Phrase context (.val (.index shape))) →
    (Unit → motive context (.val (.tensor shape element)) tensor) →
    (Unit → motive context (.val (.index shape)) index) →
    motive context (.val element) (.tensorIndex tensor index)
  dotGeneral : {context : Syntax.Core.Ctx} → {lhsShape rhsShape outShape : Syntax.Type.Shape} →
    {element : Syntax.Type.Ty} → (spec : Syntax.Core.DotGeneralSpec) →
    (numeric : Syntax.Core.Numeric element) →
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)) →
    (lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element))) →
    (rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))) →
    (Unit → motive context (.val (.tensor lhsShape element)) lhs) →
    (Unit → motive context (.val (.tensor rhsShape element)) rhs) →
    motive context (.val (.tensor outShape element)) (.dotGeneral spec numeric valid lhs rhs)
  scatterAdd : {context : Syntax.Core.Ctx} → {targetShape updateShape : Syntax.Type.Shape} →
    {element : Syntax.Type.Ty} → (numeric : Syntax.Core.Numeric element) →
    (baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element))) →
    (indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape)))) →
    (updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))) →
    (Unit → motive context (.val (.tensor targetShape element)) baseTensor) →
    (Unit → motive context (.val (.tensor updateShape (.index targetShape))) indices) →
    (Unit → motive context (.val (.tensor updateShape element)) updates) →
    motive context (.val (.tensor targetShape element)) (.scatterAdd numeric baseTensor indices updates)
  roll : {context : Syntax.Core.Ctx} → {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} → {sort : Nat} →
    (child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))) →
    (Unit → motive context (.val (Syntax.Type.Ty.layer children fields sort)) child) →
    motive context (.val (.data children fields sort)) (.roll child)
  unroll : {context : Syntax.Core.Ctx} → {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} → {sort : Nat} →
    {layer : Syntax.Type.Ty} → (child : Syntax.Core.Phrase context (.val (.data children fields sort))) →
    (same : PLift (Syntax.Type.Ty.layer children fields sort = layer)) →
    (Unit → motive context (.val (.data children fields sort)) child) →
    motive context (.val layer) (.unroll child same)
  fold : {context : Syntax.Core.Ctx} → {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} →
    {results : List Syntax.Type.Ty} → {sort : Nat} → {result : Syntax.Type.Ty} →
    (algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results))) →
    (tree : Syntax.Core.Phrase context (.val (.data children fields sort))) →
    (same : PLift (results.getD sort .unit = result)) →
    (Unit → motive context (.val (Syntax.Type.Ty.algebra fields results)) algebra) →
    (Unit → motive context (.val (.data children fields sort)) tree) →
    motive context (.val result) (.fold algebra tree same)
  argsNil : {context : Syntax.Core.Ctx} → motive context (.args []) .argsNil
  argsCons : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → {types : List Syntax.Type.Ty} → (first : Syntax.Core.Phrase context (.val ty)) →
    (rest : Syntax.Core.Phrase context (.args types)) → (Unit → motive context (.val ty) first) →
    (Unit → motive context (.args types) rest) →
    motive context (.args (ty :: types)) (.argsCons first rest)
  ret : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (value : Syntax.Core.Phrase context (.val result)) →
    (Unit → motive context (.val result) value) → motive context (.code .prob result) (.ret value)
  prim : {context : Syntax.Core.Ctx} → (primitive : Syntax.Core.Prim) →
    (arguments : Syntax.Core.Phrase context (.args primitive.parameters)) →
    (Unit → motive context (.args primitive.parameters) arguments) →
    motive context (.code primitive.grade primitive.result) (.prim primitive arguments)
  lift : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (body : Syntax.Core.Phrase context (.code .prob result)) →
    (Unit → motive context (.code .prob result) body) →
    motive context (.code .sfin result) (.lift body)
  bind : {context : Syntax.Core.Ctx} → {first result : Syntax.Type.Ty} → {left right : Syntax.Type.Grade} →
    (source : Syntax.Core.Phrase context (.code left first)) →
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) →
    (Unit → motive context (.code left first) source) →
    (Unit → motive (first :: context) (.code right result) body) →
    motive context (.code (Syntax.Type.Grade.join left right) result) (.bind source body)
  score : {context : Syntax.Core.Ctx} → (weight : Syntax.Core.Phrase context (.val (.real .nonneg))) →
    (Unit → motive context (.val (.real .nonneg)) weight) →
    motive context (.code .sfin .unit) (.score weight)
  sumCases : {context : Syntax.Core.Ctx} → {leftTy rightTy result : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} →
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy))) →
    (left : Syntax.Core.Phrase (leftTy :: context) (.code grade result)) →
    (right : Syntax.Core.Phrase (rightTy :: context) (.code grade result)) →
    (Unit → motive context (.val (.sum leftTy rightTy)) scrutinee) →
    (Unit → motive (leftTy :: context) (.code grade result) left) →
    (Unit → motive (rightTy :: context) (.code grade result) right) →
    motive context (.code grade result) (.sumCases scrutinee left right)
  superpose : {context : Syntax.Core.Ctx} → {index result : Syntax.Type.Ty} → (countable : Syntax.Core.Key index) →
    (body : Syntax.Core.Phrase (index :: context) (.code .sfin result)) →
    (Unit → motive (index :: context) (.code .sfin result) body) →
    motive context (.code .sfin result) (.superpose countable body)
  mem : {context : Syntax.Core.Ctx} → {keyTy result : Syntax.Type.Ty} → (key : Syntax.Core.Key keyTy) →
    (body : Syntax.Core.Phrase (keyTy :: context) (.code .prob result)) →
    (Unit → motive (keyTy :: context) (.code .prob result) body) →
    motive context (.code .prob (.arrow keyTy result)) (.mem key body)
  memRec : {context : Syntax.Core.Ctx} → {keyTy result rankTy : Syntax.Type.Ty} →
    (key : Syntax.Core.Key keyTy) → (order : Syntax.Core.RankType rankTy) →
    (rank : Syntax.Core.Phrase [keyTy] (.val rankTy)) →
    (body : Syntax.Core.Phrase (keyTy :: .arrow keyTy (.sum .unit result) :: context) (.code .prob result)) →
    (Unit → motive [keyTy] (.val rankTy) rank) →
    (Unit → motive (keyTy :: .arrow keyTy (.sum .unit result) :: context) (.code .prob result) body) →
    motive context (.code .prob (.arrow keyTy result)) (.memRec key order rank body)
  vmap : {context : Syntax.Core.Ctx} → {shape : Syntax.Type.Shape} → {argument result : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} →
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument))) →
    (body : Syntax.Core.Phrase (argument :: context) (.code grade result)) →
    (Unit → motive context (.val (.tensor shape argument)) values) →
    (Unit → motive (argument :: context) (.code grade result) body) →
    motive context (.code grade (.tensor shape result)) (.vmap values body)
  thunk : {context : Syntax.Core.Ctx} → {grade : Syntax.Type.Grade} → {result : Syntax.Type.Ty} →
    (body : Syntax.Core.Phrase context (.code grade result)) →
    (Unit → motive context (.code grade result) body) →
    motive context (.val (.thunk grade result)) (.thunk body)
  force : {context : Syntax.Core.Ctx} → {grade : Syntax.Type.Grade} → {result : Syntax.Type.Ty} →
    (value : Syntax.Core.Phrase context (.val (.thunk grade result))) →
    (Unit → motive context (.val (.thunk grade result)) value) →
    motive context (.code grade result) (.force value)
  promote : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (body : Syntax.Core.Phrase context (.code .sfin result)) →
    (Unit → motive context (.code .sfin result) body) →
    motive context (.code .prob result) (.promote body)
  fail : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → motive context (.code .sfin result) .fail
  fix : {context : Syntax.Core.Ctx} → {state result : Syntax.Type.Ty} → (initial : Syntax.Core.Phrase context (.val state)) →
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)) →
    (Unit → motive context (.val state) initial) →
    (Unit →
      motive (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result) body) →
    motive context (.code .sfin result) (.fix initial body)
  rankFix : {context : Syntax.Core.Ctx} → {state result rankTy : Syntax.Type.Ty} →
    {grade : Syntax.Type.Grade} → (order : Syntax.Core.RankType rankTy) →
    (rank : Syntax.Core.Phrase [state] (.val rankTy)) →
    (initial : Syntax.Core.Phrase context (.val state)) →
    (body : Syntax.Core.Phrase
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
      (.code grade result)) →
    (Unit → motive [state] (.val rankTy) rank) →
    (Unit → motive context (.val state) initial) →
    (Unit →
      motive (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
        (.code grade result) body) →
    motive context (.code grade result) (.rankFix order rank initial body)
  foldM : {context : Syntax.Core.Ctx} → {element state : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} →
    (initial : Syntax.Core.Phrase context (.code grade state)) →
    (step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)) →
    (rows : Syntax.Core.Phrase context (.val (.list element))) →
    (Unit → motive context (.code grade state) initial) →
    (Unit → motive (element :: state :: context) (.code grade state) step) →
    (Unit → motive context (.val (.list element)) rows) →
    motive context (.code grade state) (.foldM initial step rows)
  normalizeTotal : {context : Syntax.Core.Ctx} → {result : Syntax.Type.Ty} → (body : Syntax.Core.Phrase context (.code .sfin result)) →
    (Unit → motive context (.code .sfin result) body) →
    motive context (.code .prob (Syntax.Core.Normalized result)) (.normalizeTotal body)

variable
  {motive : (context : Syntax.Core.Ctx) →
    (judgment : Syntax.Core.Judgment) →
    Syntax.Core.Phrase context judgment →
    Sort u}

/-- The walk of a lazy algebra: as `Phrase.walk`, with each child's result
passed as a thunk. -/
noncomputable def _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy
    (alg : Syntax.Core.Phrase.LazyAlgebra motive) :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      motive context judgment phrase :=
  fun phrase =>
    @Syntax.Core.Phrase.rec motive (@Syntax.Core.Phrase.LazyAlgebra.var motive alg)
      (@Syntax.Core.Phrase.LazyAlgebra.unit motive alg)
      (fun left right ih_left ih_right =>
        alg.atomEq left right (fun _ => ih_left) (fun _ => ih_right))
      (fun left right ih_left ih_right =>
        alg.indexEq left right (fun _ => ih_left) (fun _ => ih_right))
      (fun op left right ih_left ih_right =>
        alg.indexArith op left right (fun _ => ih_left) (fun _ => ih_right))
      (@Syntax.Core.Phrase.LazyAlgebra.literal motive alg)
      (fun left right ih_left ih_right =>
        alg.pair left right (fun _ => ih_left) (fun _ => ih_right))
      (fun child ih_child => alg.projectFirst child (fun _ => ih_child))
      (fun child ih_child => alg.projectSecond child (fun _ => ih_child))
      (fun child ih_child => alg.inl child (fun _ => ih_child))
      (fun child ih_child => alg.inr child (fun _ => ih_child))
      (fun scrutinee left right ih_scrutinee ih_left ih_right =>
        alg.valueSumCases scrutinee left right (fun _ => ih_scrutinee) (fun _ => ih_left)
          (fun _ => ih_right))
      (fun body ih_body => alg.lam body (fun _ => ih_body))
      (fun function argument ih_function ih_argument =>
        alg.app function argument (fun _ => ih_function) (fun _ => ih_argument))
      (fun condition left right ih_condition ih_left ih_right =>
        alg.ite condition left right (fun _ => ih_condition) (fun _ => ih_left) (fun _ => ih_right))
      (@Syntax.Core.Phrase.LazyAlgebra.nullary motive alg)
      (fun op operand ih_operand => alg.unary op operand (fun _ => ih_operand))
      (fun op leftOperand rightOperand ih_leftOperand ih_rightOperand =>
        alg.binary op leftOperand rightOperand (fun _ => ih_leftOperand) (fun _ => ih_rightOperand))
      (fun op numeric child ih_child => alg.reduce op numeric child (fun _ => ih_child))
      (fun body ih_body => alg.tabulate body (fun _ => ih_body))
      (fun tensor index ih_tensor ih_index =>
        alg.tensorIndex tensor index (fun _ => ih_tensor) (fun _ => ih_index))
      (fun spec numeric valid lhs rhs ih_lhs ih_rhs =>
        alg.dotGeneral spec numeric valid lhs rhs (fun _ => ih_lhs) (fun _ => ih_rhs))
      (fun numeric baseTensor indices updates ih_base ih_indices ih_updates =>
        alg.scatterAdd numeric baseTensor indices updates (fun _ => ih_base) (fun _ => ih_indices)
          (fun _ => ih_updates))
      (@Syntax.Core.Phrase.LazyAlgebra.argsNil motive alg)
      (fun first rest ih_first ih_rest =>
        alg.argsCons first rest (fun _ => ih_first) (fun _ => ih_rest))
      (fun value ih_value => alg.ret value (fun _ => ih_value))
      (fun primitive arguments ih_arguments => alg.prim primitive arguments (fun _ => ih_arguments))
      (fun body ih_body => alg.lift body (fun _ => ih_body))
      (fun source body ih_source ih_body =>
        alg.bind source body (fun _ => ih_source) (fun _ => ih_body))
      (fun weight ih_weight => alg.score weight (fun _ => ih_weight))
      (fun scrutinee left right ih_scrutinee ih_left ih_right =>
        alg.sumCases scrutinee left right (fun _ => ih_scrutinee) (fun _ => ih_left)
          (fun _ => ih_right))
      (fun countable body ih_body => alg.superpose countable body (fun _ => ih_body))
      (fun key body ih_body => alg.mem key body (fun _ => ih_body))
      (fun values body ih_values ih_body =>
        alg.vmap values body (fun _ => ih_values) (fun _ => ih_body))
      (fun body ih_body => alg.thunk body (fun _ => ih_body))
      (fun value ih_value => alg.force value (fun _ => ih_value))
      (fun body ih_body => alg.promote body (fun _ => ih_body))
      (@Syntax.Core.Phrase.LazyAlgebra.fail motive alg)
      (fun initial body ih_initial ih_body =>
        alg.fix initial body (fun _ => ih_initial) (fun _ => ih_body))
      (fun initial step rows ih_initial ih_step ih_rows =>
        alg.foldM initial step rows (fun _ => ih_initial) (fun _ => ih_step) (fun _ => ih_rows))
      (fun body ih_body => alg.normalizeTotal body (fun _ => ih_body))
      (fun child ih_child => alg.roll child (fun _ => ih_child))
      (fun child same ih_child => alg.unroll child same (fun _ => ih_child))
      (fun algebra tree same ih_algebra ih_tree =>
        alg.fold algebra tree same (fun _ => ih_algebra) (fun _ => ih_tree))
      (fun key order rank body ih_rank ih_body =>
        alg.memRec key order rank body (fun _ => ih_rank) (fun _ => ih_body))
      (fun order rank initial body ih_rank ih_initial ih_body =>
        alg.rankFix order rank initial body (fun _ => ih_rank) (fun _ => ih_initial)
          (fun _ => ih_body))
      _ _ phrase

variable (alg : Syntax.Core.Phrase.LazyAlgebra motive)

/-! The equations of `walkLazy`, one per constructor, in the set `phrase_walk`. -/

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_var {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty) :
    Syntax.Core.Phrase.walkLazy alg (.var boundVar : Syntax.Core.Phrase context (.val ty)) =
      alg.var boundVar :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_unit
    {context : Syntax.Core.Ctx} :
    Syntax.Core.Phrase.walkLazy alg (.unit : Syntax.Core.Phrase context (.val .unit)) = alg.unit :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_atomEq
    {context : Syntax.Core.Ctx} (left : Syntax.Core.Phrase context (.val .atom))
    (right : Syntax.Core.Phrase context (.val .atom)) :
    Syntax.Core.Phrase.walkLazy alg (.atomEq left right : Syntax.Core.Phrase context (.val .bool)) =
      alg.atomEq left right (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_indexEq
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape}
    (left : Syntax.Core.Phrase context (.val (.index shape)))
    (right : Syntax.Core.Phrase context (.val (.index shape))) :
    Syntax.Core.Phrase.walkLazy alg
        (.indexEq left right : Syntax.Core.Phrase context (.val .bool)) =
      alg.indexEq left right (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_indexArith
    {context : Syntax.Core.Ctx} {n m : Nat} (op : Syntax.Core.IndexArith)
    (left : Syntax.Core.Phrase context (.val (.index [n])))
    (right : Syntax.Core.Phrase context (.val (.index [m]))) :
    Syntax.Core.Phrase.walkLazy alg
        (.indexArith op left right : Syntax.Core.Phrase context (.val (Syntax.Core.Checked n))) =
      alg.indexArith op left right (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_literal
    {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty)
    (value : form.Carrier) :
    Syntax.Core.Phrase.walkLazy alg (.literal form value : Syntax.Core.Phrase context (.val ty)) =
      alg.literal form value :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_pair {context : Syntax.Core.Ctx}
    {leftTy rightTy : Syntax.Type.Ty} (left : Syntax.Core.Phrase context (.val leftTy))
    (right : Syntax.Core.Phrase context (.val rightTy)) :
    Syntax.Core.Phrase.walkLazy alg
        (.pair left right : Syntax.Core.Phrase context (.val (.product leftTy rightTy))) =
      alg.pair left right (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_projectFirst
    {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right))) :
    Syntax.Core.Phrase.walkLazy alg (.projectFirst child : Syntax.Core.Phrase context (.val left)) =
      alg.projectFirst child (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_projectSecond
    {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right))) :
    Syntax.Core.Phrase.walkLazy alg
        (.projectSecond child : Syntax.Core.Phrase context (.val right)) =
      alg.projectSecond child (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_inl {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} (child : Syntax.Core.Phrase context (.val left)) :
    Syntax.Core.Phrase.walkLazy alg
        (.inl child : Syntax.Core.Phrase context (.val (.sum left right))) =
      alg.inl child (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_inr {context : Syntax.Core.Ctx}
    {left right : Syntax.Type.Ty} (child : Syntax.Core.Phrase context (.val right)) :
    Syntax.Core.Phrase.walkLazy alg
        (.inr child : Syntax.Core.Phrase context (.val (.sum left right))) =
      alg.inr child (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_valueSumCases
    {context : Syntax.Core.Ctx} {leftTy rightTy result : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy)))
    (left : Syntax.Core.Phrase (leftTy :: context) (.val result))
    (right : Syntax.Core.Phrase (rightTy :: context) (.val result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.valueSumCases scrutinee left right : Syntax.Core.Phrase context (.val result)) =
      alg.valueSumCases scrutinee left right (fun _ => Syntax.Core.Phrase.walkLazy alg scrutinee)
        (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_lam {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.lam body : Syntax.Core.Phrase context (.val (.arrow argument result))) =
      alg.lam body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_app {context : Syntax.Core.Ctx}
    {argumentTy result : Syntax.Type.Ty}
    (function : Syntax.Core.Phrase context (.val (.arrow argumentTy result)))
    (argument : Syntax.Core.Phrase context (.val argumentTy)) :
    Syntax.Core.Phrase.walkLazy alg
        (.app function argument : Syntax.Core.Phrase context (.val result)) =
      alg.app function argument (fun _ => Syntax.Core.Phrase.walkLazy alg function)
        (fun _ => Syntax.Core.Phrase.walkLazy alg argument) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_ite {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (condition : Syntax.Core.Phrase context (.val .bool))
    (left : Syntax.Core.Phrase context (.val result))
    (right : Syntax.Core.Phrase context (.val result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.ite condition left right : Syntax.Core.Phrase context (.val result)) =
      alg.ite condition left right (fun _ => Syntax.Core.Phrase.walkLazy alg condition)
        (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_nullary
    {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result) :
    Syntax.Core.Phrase.walkLazy alg (.nullary op : Syntax.Core.Phrase context (.val result)) =
      alg.nullary op :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_unary {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp argument result)
    (operand : Syntax.Core.Phrase context (.val argument)) :
    Syntax.Core.Phrase.walkLazy alg (.unary op operand : Syntax.Core.Phrase context (.val result)) =
      alg.unary op operand (fun _ => Syntax.Core.Phrase.walkLazy alg operand) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_binary
    {context : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result)
    (leftOperand : Syntax.Core.Phrase context (.val left))
    (rightOperand : Syntax.Core.Phrase context (.val right)) :
    Syntax.Core.Phrase.walkLazy alg
        (.binary op leftOperand rightOperand : Syntax.Core.Phrase context (.val result)) =
      alg.binary op leftOperand rightOperand (fun _ => Syntax.Core.Phrase.walkLazy alg leftOperand)
        (fun _ => Syntax.Core.Phrase.walkLazy alg rightOperand) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_reduce
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (op : Syntax.Core.Reduction) (numeric : Syntax.Core.Numeric element)
    (child : Syntax.Core.Phrase context (.val (.tensor shape element))) :
    Syntax.Core.Phrase.walkLazy alg
        (.reduce op numeric child : Syntax.Core.Phrase context (.val element)) =
      alg.reduce op numeric child (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_tabulate
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.index shape :: context) (.val element)) :
    Syntax.Core.Phrase.walkLazy alg
        (.tabulate body : Syntax.Core.Phrase context (.val (.tensor shape element))) =
      alg.tabulate body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_tensorIndex
    {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element)))
    (index : Syntax.Core.Phrase context (.val (.index shape))) :
    Syntax.Core.Phrase.walkLazy alg
        (.tensorIndex tensor index : Syntax.Core.Phrase context (.val element)) =
      alg.tensorIndex tensor index (fun _ => Syntax.Core.Phrase.walkLazy alg tensor)
        (fun _ => Syntax.Core.Phrase.walkLazy alg index) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_dotGeneral
    {context : Syntax.Core.Ctx} {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
    (numeric : Syntax.Core.Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element)))
    (rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))) :
    Syntax.Core.Phrase.walkLazy alg
        (.dotGeneral spec numeric valid lhs rhs :
          Syntax.Core.Phrase context (.val (.tensor outShape element))) =
      alg.dotGeneral spec numeric valid lhs rhs (fun _ => Syntax.Core.Phrase.walkLazy alg lhs)
        (fun _ => Syntax.Core.Phrase.walkLazy alg rhs) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_scatterAdd
    {context : Syntax.Core.Ctx} {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    (baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element)))
    (indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape))))
    (updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))) :
    Syntax.Core.Phrase.walkLazy alg
        (.scatterAdd numeric baseTensor indices updates :
          Syntax.Core.Phrase context (.val (.tensor targetShape element))) =
      alg.scatterAdd numeric baseTensor indices updates
        (fun _ => Syntax.Core.Phrase.walkLazy alg baseTensor)
        (fun _ => Syntax.Core.Phrase.walkLazy alg indices)
        (fun _ => Syntax.Core.Phrase.walkLazy alg updates) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_roll {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    (child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))) :
    Syntax.Core.Phrase.walkLazy alg
        (.roll child : Syntax.Core.Phrase context (.val (.data children fields sort))) =
      alg.roll child (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_unroll
    {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {layer : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (same : PLift (Syntax.Type.Ty.layer children fields sort = layer)) :
    Syntax.Core.Phrase.walkLazy alg (.unroll child same : Syntax.Core.Phrase context (.val layer)) =
      alg.unroll child same (fun _ => Syntax.Core.Phrase.walkLazy alg child) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_fold {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    {results : List Syntax.Type.Ty} {sort : Nat} {result : Syntax.Type.Ty}
    (algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results)))
    (tree : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (same : PLift (results.getD sort .unit = result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.fold algebra tree same : Syntax.Core.Phrase context (.val result)) =
      alg.fold algebra tree same (fun _ => Syntax.Core.Phrase.walkLazy alg algebra)
        (fun _ => Syntax.Core.Phrase.walkLazy alg tree) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_argsNil
    {context : Syntax.Core.Ctx} :
    Syntax.Core.Phrase.walkLazy alg (.argsNil : Syntax.Core.Phrase context (.args [])) =
      alg.argsNil :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_argsCons
    {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    (first : Syntax.Core.Phrase context (.val ty))
    (rest : Syntax.Core.Phrase context (.args types)) :
    Syntax.Core.Phrase.walkLazy alg
        (.argsCons first rest : Syntax.Core.Phrase context (.args (ty :: types))) =
      alg.argsCons first rest (fun _ => Syntax.Core.Phrase.walkLazy alg first)
        (fun _ => Syntax.Core.Phrase.walkLazy alg rest) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_ret {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (value : Syntax.Core.Phrase context (.val result)) :
    Syntax.Core.Phrase.walkLazy alg (.ret value : Syntax.Core.Phrase context (.code .prob result)) =
      alg.ret value (fun _ => Syntax.Core.Phrase.walkLazy alg value) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_prim {context : Syntax.Core.Ctx}
    (primitive : Syntax.Core.Prim)
    (arguments : Syntax.Core.Phrase context (.args primitive.parameters)) :
    Syntax.Core.Phrase.walkLazy alg
        (.prim primitive arguments : Syntax.Core.Phrase context
          (.code primitive.grade primitive.result)) =
      alg.prim primitive arguments (fun _ => Syntax.Core.Phrase.walkLazy alg arguments) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_lift {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} (body : Syntax.Core.Phrase context (.code .prob result)) :
    Syntax.Core.Phrase.walkLazy alg (.lift body : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.lift body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_bind {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.bind source body : Syntax.Core.Phrase context
          (.code (Syntax.Type.Grade.join left right) result)) =
      alg.bind source body (fun _ => Syntax.Core.Phrase.walkLazy alg source)
        (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_score {context : Syntax.Core.Ctx}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg))) :
    Syntax.Core.Phrase.walkLazy alg
        (.score weight : Syntax.Core.Phrase context (.code .sfin .unit)) =
      alg.score weight (fun _ => Syntax.Core.Phrase.walkLazy alg weight) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_sumCases
    {context : Syntax.Core.Ctx} {leftTy rightTy result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum leftTy rightTy)))
    (left : Syntax.Core.Phrase (leftTy :: context) (.code grade result))
    (right : Syntax.Core.Phrase (rightTy :: context) (.code grade result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.sumCases scrutinee left right : Syntax.Core.Phrase context (.code grade result)) =
      alg.sumCases scrutinee left right (fun _ => Syntax.Core.Phrase.walkLazy alg scrutinee)
        (fun _ => Syntax.Core.Phrase.walkLazy alg left)
        (fun _ => Syntax.Core.Phrase.walkLazy alg right) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_superpose
    {context : Syntax.Core.Ctx} {index result : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    (body : Syntax.Core.Phrase (index :: context) (.code .sfin result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.superpose countable body : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.superpose countable body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_mem {context : Syntax.Core.Ctx}
    {keyTy result : Syntax.Type.Ty} (key : Syntax.Core.Key keyTy)
    (body : Syntax.Core.Phrase (keyTy :: context) (.code .prob result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.mem key body : Syntax.Core.Phrase context (.code .prob (.arrow keyTy result))) =
      alg.mem key body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_memRec {context : Syntax.Core.Ctx}
    {keyTy result rankTy : Syntax.Type.Ty} (key : Syntax.Core.Key keyTy)
    (order : Syntax.Core.RankType rankTy) (rank : Syntax.Core.Phrase [keyTy] (.val rankTy))
    (body : Syntax.Core.Phrase (keyTy :: .arrow keyTy (.sum .unit result) :: context) (.code .prob result)) :
    Syntax.Core.Phrase.walkLazy alg (.memRec key order rank body) =
      alg.memRec key order rank body (fun _ => Syntax.Core.Phrase.walkLazy alg rank)
        (fun _ => Syntax.Core.Phrase.walkLazy alg body) := rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_vmap {context : Syntax.Core.Ctx}
    {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument)))
    (body : Syntax.Core.Phrase (argument :: context) (.code grade result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.vmap values body : Syntax.Core.Phrase context (.code grade (.tensor shape result))) =
      alg.vmap values body (fun _ => Syntax.Core.Phrase.walkLazy alg values)
        (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_thunk {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code grade result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.thunk body : Syntax.Core.Phrase context (.val (.thunk grade result))) =
      alg.thunk body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_force {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val (.thunk grade result))) :
    Syntax.Core.Phrase.walkLazy alg
        (.force value : Syntax.Core.Phrase context (.code grade result)) =
      alg.force value (fun _ => Syntax.Core.Phrase.walkLazy alg value) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_promote
    {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code .sfin result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.promote body : Syntax.Core.Phrase context (.code .prob result)) =
      alg.promote body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_fail {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} :
    Syntax.Core.Phrase.walkLazy alg (.fail : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.fail :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_fix {context : Syntax.Core.Ctx}
    {state result : Syntax.Type.Ty} (initial : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.fix initial body : Syntax.Core.Phrase context (.code .sfin result)) =
      alg.fix initial body (fun _ => Syntax.Core.Phrase.walkLazy alg initial)
        (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_rankFix
    {context : Syntax.Core.Ctx} {state result rankTy : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (order : Syntax.Core.RankType rankTy) (rank : Syntax.Core.Phrase [state] (.val rankTy))
    (initial : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
      (.code grade result)) :
    Syntax.Core.Phrase.walkLazy alg (.rankFix order rank initial body) =
      alg.rankFix order rank initial body (fun _ => Syntax.Core.Phrase.walkLazy alg rank)
        (fun _ => Syntax.Core.Phrase.walkLazy alg initial)
        (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_foldM {context : Syntax.Core.Ctx}
    {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (initial : Syntax.Core.Phrase context (.code grade state))
    (step : Syntax.Core.Phrase (element :: state :: context) (.code grade state))
    (rows : Syntax.Core.Phrase context (.val (.list element))) :
    Syntax.Core.Phrase.walkLazy alg
        (.foldM initial step rows : Syntax.Core.Phrase context (.code grade state)) =
      alg.foldM initial step rows (fun _ => Syntax.Core.Phrase.walkLazy alg initial)
        (fun _ => Syntax.Core.Phrase.walkLazy alg step) (fun _ => Syntax.Core.Phrase.walkLazy alg rows) :=
  rfl

@[phrase_walk] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_normalizeTotal
    {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code .sfin result)) :
    Syntax.Core.Phrase.walkLazy alg
        (.normalizeTotal body : Syntax.Core.Phrase context
          (.code .prob (Syntax.Core.Normalized result))) =
      alg.normalizeTotal body (fun _ => Syntax.Core.Phrase.walkLazy alg body) :=
  rfl

/-- `walkLazy`'s compiled twin, by `match`. Its `@[csimp]` proof makes compiled
code run it in place of `walkLazy`. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazyImpl (alg : Syntax.Core.Phrase.LazyAlgebra motive) :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      motive context judgment phrase
  | _, _, .var boundVar => alg.var boundVar
  | _, _, .unit => alg.unit
  | _, _, .atomEq left right =>
      alg.atomEq left right (fun _ => walkLazyImpl alg left) (fun _ => walkLazyImpl alg right)
  | _, _, .indexEq left right =>
      alg.indexEq left right (fun _ => walkLazyImpl alg left) (fun _ => walkLazyImpl alg right)
  | _, _, .indexArith op left right =>
      alg.indexArith op left right (fun _ => walkLazyImpl alg left)
        (fun _ => walkLazyImpl alg right)
  | _, _, .literal form value => alg.literal form value
  | _, _, .pair left right =>
      alg.pair left right (fun _ => walkLazyImpl alg left) (fun _ => walkLazyImpl alg right)
  | _, _, .projectFirst child => alg.projectFirst child (fun _ => walkLazyImpl alg child)
  | _, _, .projectSecond child => alg.projectSecond child (fun _ => walkLazyImpl alg child)
  | _, _, .inl child => alg.inl child (fun _ => walkLazyImpl alg child)
  | _, _, .inr child => alg.inr child (fun _ => walkLazyImpl alg child)
  | _, _, .valueSumCases scrutinee left right =>
      alg.valueSumCases scrutinee left right (fun _ => walkLazyImpl alg scrutinee)
        (fun _ => walkLazyImpl alg left) (fun _ => walkLazyImpl alg right)
  | _, _, .lam body => alg.lam body (fun _ => walkLazyImpl alg body)
  | _, _, .app function argument =>
      alg.app function argument (fun _ => walkLazyImpl alg function)
        (fun _ => walkLazyImpl alg argument)
  | _, _, .ite condition left right =>
      alg.ite condition left right (fun _ => walkLazyImpl alg condition)
        (fun _ => walkLazyImpl alg left) (fun _ => walkLazyImpl alg right)
  | _, _, .nullary op => alg.nullary op
  | _, _, .unary op operand => alg.unary op operand (fun _ => walkLazyImpl alg operand)
  | _, _, .binary op leftOperand rightOperand =>
      alg.binary op leftOperand rightOperand (fun _ => walkLazyImpl alg leftOperand)
        (fun _ => walkLazyImpl alg rightOperand)
  | _, _, .reduce op numeric child => alg.reduce op numeric child (fun _ => walkLazyImpl alg child)
  | _, _, .tabulate body => alg.tabulate body (fun _ => walkLazyImpl alg body)
  | _, _, .tensorIndex tensor index =>
      alg.tensorIndex tensor index (fun _ => walkLazyImpl alg tensor)
        (fun _ => walkLazyImpl alg index)
  | _, _, .dotGeneral spec numeric valid lhs rhs =>
      alg.dotGeneral spec numeric valid lhs rhs (fun _ => walkLazyImpl alg lhs)
        (fun _ => walkLazyImpl alg rhs)
  | _, _, .scatterAdd numeric baseTensor indices updates =>
      alg.scatterAdd numeric baseTensor indices updates (fun _ => walkLazyImpl alg baseTensor)
        (fun _ => walkLazyImpl alg indices) (fun _ => walkLazyImpl alg updates)
  | _, _, .roll child => alg.roll child (fun _ => walkLazyImpl alg child)
  | _, _, .unroll child same => alg.unroll child same (fun _ => walkLazyImpl alg child)
  | _, _, .fold algebra tree same =>
      alg.fold algebra tree same (fun _ => walkLazyImpl alg algebra)
        (fun _ => walkLazyImpl alg tree)
  | _, _, .argsNil => alg.argsNil
  | _, _, .argsCons first rest =>
      alg.argsCons first rest (fun _ => walkLazyImpl alg first) (fun _ => walkLazyImpl alg rest)
  | _, _, .ret value => alg.ret value (fun _ => walkLazyImpl alg value)
  | _, _, .prim primitive arguments =>
      alg.prim primitive arguments (fun _ => walkLazyImpl alg arguments)
  | _, _, .lift body => alg.lift body (fun _ => walkLazyImpl alg body)
  | _, _, .bind source body =>
      alg.bind source body (fun _ => walkLazyImpl alg source) (fun _ => walkLazyImpl alg body)
  | _, _, .score weight => alg.score weight (fun _ => walkLazyImpl alg weight)
  | _, _, .sumCases scrutinee left right =>
      alg.sumCases scrutinee left right (fun _ => walkLazyImpl alg scrutinee)
        (fun _ => walkLazyImpl alg left) (fun _ => walkLazyImpl alg right)
  | _, _, .superpose countable body => alg.superpose countable body (fun _ => walkLazyImpl alg body)
  | _, _, .mem key body => alg.mem key body (fun _ => walkLazyImpl alg body)
  | _, _, .memRec key order rank body =>
      alg.memRec key order rank body (fun _ => walkLazyImpl alg rank) (fun _ => walkLazyImpl alg body)
  | _, _, .vmap values body =>
      alg.vmap values body (fun _ => walkLazyImpl alg values) (fun _ => walkLazyImpl alg body)
  | _, _, .thunk body => alg.thunk body (fun _ => walkLazyImpl alg body)
  | _, _, .force value => alg.force value (fun _ => walkLazyImpl alg value)
  | _, _, .promote body => alg.promote body (fun _ => walkLazyImpl alg body)
  | _, _, .fail => alg.fail
  | _, _, .fix initial body =>
      alg.fix initial body (fun _ => walkLazyImpl alg initial) (fun _ => walkLazyImpl alg body)
  | _, _, .rankFix order rank initial body =>
      alg.rankFix order rank initial body (fun _ => walkLazyImpl alg rank)
        (fun _ => walkLazyImpl alg initial) (fun _ => walkLazyImpl alg body)
  | _, _, .foldM initial step rows =>
      alg.foldM initial step rows (fun _ => walkLazyImpl alg initial) (fun _ => walkLazyImpl alg step)
        (fun _ => walkLazyImpl alg rows)
  | _, _, .normalizeTotal body => alg.normalizeTotal body (fun _ => walkLazyImpl alg body)
termination_by structural _ _ phrase => phrase

@[csimp] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.walkLazy_eq_walkLazyImpl :
    @Syntax.Core.Phrase.walkLazy = @Syntax.Core.Phrase.walkLazyImpl := by
  funext motive alg context judgment phrase
  induction phrase <;> simp only [phrase_walk, *] <;> rfl

end WalkLazy

end Phrase

end RePPL.Ch
