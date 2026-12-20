module

public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Syntax.Walk

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

namespace Syntax.Walk.PhraseEq

deriving instance DecidableEq for Syntax.Core.UnaryOp
deriving instance DecidableEq for Syntax.Core.NullaryOp
deriving instance DecidableEq for Syntax.Core.BinaryOp

mutual

theorem key_eq : {ty : Syntax.Type.Ty} → (a b : Syntax.Core.Key ty) → a = b
  | _, .unit, .unit => rfl
  | _, .bool, .bool => rfl
  | _, .nat, .nat => rfl
  | _, .index _, .index _ => rfl
  | _, .product a0 a1, .product b0 b1 => by rw [key_eq a0 b0, key_eq a1 b1]
  | _, .sum a0 a1, .sum b0 b1 => by rw [key_eq a0 b0, key_eq a1 b1]
  | _, .tensor _ a0, .tensor _ b0 => by rw [key_eq a0 b0]
  | _, .data _ a0, .data _ b0 => by rw [keyFields_eq a0 b0]

theorem keyFields_eq :
    {children : Syntax.Type.Children} → {fields : Syntax.Type.Fields children} →
    (a b : Syntax.Core.KeyFields fields) → a = b
  | _, _, .nil, .nil => rfl
  | _, _, .cons a0 a1, .cons b0 b1 => by rw [keyFieldList_eq a0 b0, keyFields_eq a1 b1]

theorem keyFieldList_eq :
    {ctors : List (List Nat)} → {list : Syntax.Type.FieldList ctors} →
    (a b : Syntax.Core.KeyFieldList list) → a = b
  | _, _, .nil, .nil => rfl
  | _, _, .cons a0 a1, .cons b0 b1 => by rw [key_eq a0 b0, keyFieldList_eq a1 b1]

end

instance instDecidableEqKey {ty : Syntax.Type.Ty} : DecidableEq (Syntax.Core.Key ty) :=
  fun a b => isTrue (key_eq a b)

instance instDecidableEqKeyFields {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} : DecidableEq (Syntax.Core.KeyFields fields) :=
  fun a b => isTrue (keyFields_eq a b)

instance instDecidableEqKeyFieldList {ctors : List (List Nat)}
    {list : Syntax.Type.FieldList ctors} : DecidableEq (Syntax.Core.KeyFieldList list) :=
  fun a b => isTrue (keyFieldList_eq a b)

end Syntax.Walk.PhraseEq

instance _root_.RePPL.Ch.Syntax.Walk.PhraseEq.instDecidableEqPLift_rePPL {p : Prop} :
    DecidableEq (PLift p) :=
  fun a b => isTrue (by cases a; cases b; rfl)

def Syntax.Type.Shape.Curried.decEq {α : Type} [DecidableEq α] :
    (shape : Shape) → DecidableEq (Shape.Curried shape α)
  | [] => inferInstanceAs (DecidableEq α)
  | _ :: rest =>
      fun f g =>
        have := Shape.Curried.decEq (α := α) rest
        match Probability.FiniteEnumeration.decideForallFin (fun index => f index = g index) with
        | isTrue same => isTrue (funext fun index => same index)
        | isFalse differ => isFalse fun e => differ fun _ => e ▸ rfl

def Syntax.Core.LiteralForm.decEqCarrier :
    {place : LiteralPlace} →
      {ty : Type.Ty} →
      (form : LiteralForm place ty) →
      DecidableEq form.Carrier
  | _, _, .bool => inferInstanceAs (DecidableEq Bool)
  | _, _, .nat => inferInstanceAs (DecidableEq Nat)
  | _, _, .real d => inferInstanceAs (DecidableEq (Type.Domain.RatIn d))
  | _, _, .index shape => inferInstanceAs (DecidableEq (Type.Shape.Index shape))
  | _, _, .tensor shape element =>
      have := LiteralForm.decEqCarrier element
      Type.Shape.Curried.decEq shape
  | _, _, .atom => inferInstanceAs (DecidableEq String)
  | _, _, .product left right =>
      have := LiteralForm.decEqCarrier left
      have := LiteralForm.decEqCarrier right
      inferInstanceAs (DecidableEq (left.Carrier × right.Carrier))

instance _root_.RePPL.Ch.Syntax.Walk.PhraseEq.instDecidableEqCarrier
    {place : Syntax.Core.LiteralPlace} {ty : Syntax.Type.Ty}
    (form : Syntax.Core.LiteralForm place ty) : DecidableEq form.Carrier :=
  Syntax.Core.LiteralForm.decEqCarrier form

namespace Syntax.Walk.PhraseEq

inductive Tag where
  | var | unit | atomEq | indexEq | indexArith | literal | pair
  | projectFirst | projectSecond | inl | inr | valueSumCases
  | lam | app | ite | nullary | unary | binary | reduce | tabulate
  | tensorIndex | dotGeneral | scatterAdd | roll | unroll | fold | argsNil | argsCons
  | ret | prim | lift | bind | score | sumCases | superpose | mem
  | memRec | vmap | thunk | force | promote | fail | fix | rankFix
  | foldM | normalizeTotal
  deriving DecidableEq

def Payload (context : Syntax.Core.Ctx) : Tag → Type
  | .var => Σ ty : Syntax.Type.Ty, Syntax.Core.Var context ty
  | .unit => Unit
  | .atomEq => Syntax.Core.Phrase context (.val .atom) × Syntax.Core.Phrase context (.val .atom)
  | .indexEq =>
      Σ shape : Syntax.Type.Shape,
        Syntax.Core.Phrase context (.val (.index shape)) ×
          Syntax.Core.Phrase context (.val (.index shape))
  | .indexArith =>
      Σ (n m : Nat),
        Syntax.Core.IndexArith ×
          Syntax.Core.Phrase context (.val (.index [n])) ×
          Syntax.Core.Phrase context (.val (.index [m]))
  | .literal =>
      Σ (ty : Syntax.Type.Ty) (form : Syntax.Core.LiteralForm .top ty), form.Carrier
  | .pair =>
      Σ (left right : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val left) × Syntax.Core.Phrase context (.val right)
  | .projectFirst =>
      Σ (left right : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.product left right))
  | .projectSecond =>
      Σ (left right : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.product left right))
  | .inl =>
      Σ (left : Syntax.Type.Ty) (_ : Syntax.Type.Ty), Syntax.Core.Phrase context (.val left)
  | .inr =>
      Σ (_ : Syntax.Type.Ty) (right : Syntax.Type.Ty), Syntax.Core.Phrase context (.val right)
  | .valueSumCases =>
      Σ (left right result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.sum left right)) ×
          Syntax.Core.Phrase (left :: context) (.val result) ×
          Syntax.Core.Phrase (right :: context) (.val result)
  | .lam =>
      Σ (argument result : Syntax.Type.Ty),
        Syntax.Core.Phrase (argument :: context) (.val result)
  | .app =>
      Σ (argument result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.arrow argument result)) ×
          Syntax.Core.Phrase context (.val argument)
  | .ite =>
      Σ (result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val .bool) ×
          Syntax.Core.Phrase context (.val result) ×
          Syntax.Core.Phrase context (.val result)
  | .nullary => Σ (result : Syntax.Type.Ty), Syntax.Core.NullaryOp result
  | .unary =>
      Σ (argument result : Syntax.Type.Ty),
        Syntax.Core.UnaryOp argument result × Syntax.Core.Phrase context (.val argument)
  | .binary =>
      Σ (left right result : Syntax.Type.Ty),
        Syntax.Core.BinaryOp left right result ×
          Syntax.Core.Phrase context (.val left) ×
          Syntax.Core.Phrase context (.val right)
  | .reduce =>
      Σ (shape : Syntax.Type.Shape) (element : Syntax.Type.Ty),
        Syntax.Core.Reduction ×
          Syntax.Core.Numeric element ×
          Syntax.Core.Phrase context (.val (.tensor shape element))
  | .tabulate =>
      Σ (shape : Syntax.Type.Shape) (element : Syntax.Type.Ty),
        Syntax.Core.Phrase (.index shape :: context) (.val element)
  | .tensorIndex =>
      Σ (shape : Syntax.Type.Shape) (element : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.tensor shape element)) ×
          Syntax.Core.Phrase context (.val (.index shape))
  | .dotGeneral =>
      Σ (lhsShape rhsShape outShape : Syntax.Type.Shape) (element : Syntax.Type.Ty)
        (spec : Syntax.Core.DotGeneralSpec),
        Syntax.Core.Numeric element ×
          PLift (spec.outputShape? lhsShape rhsShape = some outShape) ×
          Syntax.Core.Phrase context (.val (.tensor lhsShape element)) ×
          Syntax.Core.Phrase context (.val (.tensor rhsShape element))
  | .scatterAdd =>
      Σ (targetShape updateShape : Syntax.Type.Shape) (element : Syntax.Type.Ty),
        Syntax.Core.Numeric element ×
          Syntax.Core.Phrase context (.val (.tensor targetShape element)) ×
          Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape))) ×
          Syntax.Core.Phrase context (.val (.tensor updateShape element))
  | .roll =>
      Σ (children : Syntax.Type.Children) (fields : Syntax.Type.Fields children) (sort : Nat),
        Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))
  | .unroll =>
      Σ (children : Syntax.Type.Children) (fields : Syntax.Type.Fields children)
        (sort : Nat) (layer : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.data children fields sort)) ×
          PLift (Syntax.Type.Ty.layer children fields sort = layer)
  | .fold =>
      Σ (children : Syntax.Type.Children) (fields : Syntax.Type.Fields children)
        (results : List Syntax.Type.Ty) (sort : Nat) (result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results)) ×
          Syntax.Core.Phrase context (.val (.data children fields sort)) ×
          PLift (results.getD sort .unit = result)
  | .argsNil => Unit
  | .argsCons =>
      Σ (ty : Syntax.Type.Ty) (types : List Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val ty) × Syntax.Core.Phrase context (.args types)
  | .ret => Σ (result : Syntax.Type.Ty), Syntax.Core.Phrase context (.val result)
  | .prim =>
      Σ (primitive : Syntax.Core.Prim),
        Syntax.Core.Phrase context (.args primitive.parameters)
  | .lift => Σ (result : Syntax.Type.Ty), Syntax.Core.Phrase context (.code .prob result)
  | .bind =>
      Σ (first result : Syntax.Type.Ty) (left right : Syntax.Type.Grade),
        Syntax.Core.Phrase context (.code left first) ×
          Syntax.Core.Phrase (first :: context) (.code right result)
  | .score => Syntax.Core.Phrase context (.val (.real .nonneg))
  | .sumCases =>
      Σ (left right result : Syntax.Type.Ty) (grade : Syntax.Type.Grade),
        Syntax.Core.Phrase context (.val (.sum left right)) ×
          Syntax.Core.Phrase (left :: context) (.code grade result) ×
          Syntax.Core.Phrase (right :: context) (.code grade result)
  | .superpose =>
      Σ (index result : Syntax.Type.Ty),
        Syntax.Core.Key index × Syntax.Core.Phrase (index :: context) (.code .sfin result)
  | .mem =>
      Σ (key result : Syntax.Type.Ty),
        Syntax.Core.Key key × Syntax.Core.Phrase (key :: context) (.code .prob result)
  | .memRec =>
      Σ (key result rankTy : Syntax.Type.Ty),
        Syntax.Core.Key key ×
          Syntax.Core.RankType rankTy ×
          Syntax.Core.Phrase [key] (.val rankTy) ×
          Syntax.Core.Phrase (key :: .arrow key (.sum .unit result) :: context) (.code .prob result)
  | .vmap =>
      Σ (shape : Syntax.Type.Shape) (argument result : Syntax.Type.Ty) (grade : Syntax.Type.Grade),
        Syntax.Core.Phrase context (.val (.tensor shape argument)) ×
          Syntax.Core.Phrase (argument :: context) (.code grade result)
  | .thunk =>
      Σ (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.code grade result)
  | .force =>
      Σ (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val (.thunk grade result))
  | .promote => Σ (result : Syntax.Type.Ty), Syntax.Core.Phrase context (.code .sfin result)
  | .fail => Syntax.Type.Ty
  | .fix =>
      Σ (state result : Syntax.Type.Ty),
        Syntax.Core.Phrase context (.val state) ×
          Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
            (.code .sfin result)
  | .rankFix =>
      Σ (state result rankTy : Syntax.Type.Ty) (grade : Syntax.Type.Grade),
        Syntax.Core.RankType rankTy ×
          Syntax.Core.Phrase [state] (.val rankTy) ×
          Syntax.Core.Phrase context (.val state) ×
          Syntax.Core.Phrase (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
            (.code grade result)
  | .foldM =>
      Σ (element state : Syntax.Type.Ty) (grade : Syntax.Type.Grade),
        Syntax.Core.Phrase context (.code grade state) ×
          Syntax.Core.Phrase (element :: state :: context) (.code grade state) ×
          Syntax.Core.Phrase context (.val (.list element))
  | .normalizeTotal => Σ (result : Syntax.Type.Ty), Syntax.Core.Phrase context (.code .sfin result)

def view {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment} :
    Syntax.Core.Phrase context judgment → Σ t : Tag, Payload context t
  | @Syntax.Core.Phrase.var _ ty x => ⟨.var, ⟨ty, x⟩⟩
  | .unit => ⟨.unit, ()⟩
  | .atomEq k0 k1 => ⟨.atomEq, (k0, k1)⟩
  | @Syntax.Core.Phrase.indexEq _ shape k0 k1 => ⟨.indexEq, ⟨shape, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.indexArith _ n m op k0 k1 => ⟨.indexArith, ⟨n, m, (op, k0, k1)⟩⟩
  | @Syntax.Core.Phrase.literal _ ty form value => ⟨.literal, ⟨ty, form, value⟩⟩
  | @Syntax.Core.Phrase.pair _ left right k0 k1 => ⟨.pair, ⟨left, right, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.projectFirst _ left right k0 => ⟨.projectFirst, ⟨left, right, k0⟩⟩
  | @Syntax.Core.Phrase.projectSecond _ left right k0 => ⟨.projectSecond, ⟨left, right, k0⟩⟩
  | @Syntax.Core.Phrase.inl _ left right k0 => ⟨.inl, ⟨left, right, k0⟩⟩
  | @Syntax.Core.Phrase.inr _ left right k0 => ⟨.inr, ⟨left, right, k0⟩⟩
  | @Syntax.Core.Phrase.valueSumCases _ left right result k0 k1 k2 =>
      ⟨.valueSumCases, ⟨left, right, result, (k0, k1, k2)⟩⟩
  | @Syntax.Core.Phrase.lam _ argument result k0 => ⟨.lam, ⟨argument, result, k0⟩⟩
  | @Syntax.Core.Phrase.app _ argument result k0 k1 => ⟨.app, ⟨argument, result, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.ite _ result k0 k1 k2 => ⟨.ite, ⟨result, (k0, k1, k2)⟩⟩
  | @Syntax.Core.Phrase.nullary _ result op => ⟨.nullary, ⟨result, op⟩⟩
  | @Syntax.Core.Phrase.unary _ argument result op k0 => ⟨.unary, ⟨argument, result, (op, k0)⟩⟩
  | @Syntax.Core.Phrase.binary _ left right result op k0 k1 =>
      ⟨.binary, ⟨left, right, result, (op, k0, k1)⟩⟩
  | @Syntax.Core.Phrase.reduce _ shape element op numeric k0 =>
      ⟨.reduce, ⟨shape, element, (op, numeric, k0)⟩⟩
  | @Syntax.Core.Phrase.tabulate _ shape element k0 => ⟨.tabulate, ⟨shape, element, k0⟩⟩
  | @Syntax.Core.Phrase.tensorIndex _ shape element k0 k1 =>
      ⟨.tensorIndex, ⟨shape, element, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.dotGeneral _ lhsShape rhsShape outShape element spec numeric valid k0 k1 =>
      ⟨.dotGeneral, ⟨lhsShape, rhsShape, outShape, element, spec, (numeric, valid, k0, k1)⟩⟩
  | @Syntax.Core.Phrase.scatterAdd _ targetShape updateShape element numeric k0 k1 k2 =>
      ⟨.scatterAdd, ⟨targetShape, updateShape, element, (numeric, k0, k1, k2)⟩⟩
  | @Syntax.Core.Phrase.roll _ children fields sort k0 =>
      ⟨.roll, ⟨children, fields, sort, k0⟩⟩
  | @Syntax.Core.Phrase.unroll _ children fields sort layer k0 same =>
      ⟨.unroll, ⟨children, fields, sort, layer, (k0, same)⟩⟩
  | @Syntax.Core.Phrase.fold _ children fields results sort result k0 k1 same =>
      ⟨.fold, ⟨children, fields, results, sort, result, (k0, k1, same)⟩⟩
  | .argsNil => ⟨.argsNil, ()⟩
  | @Syntax.Core.Phrase.argsCons _ ty types k0 k1 => ⟨.argsCons, ⟨ty, types, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.ret _ result k0 => ⟨.ret, ⟨result, k0⟩⟩
  | @Syntax.Core.Phrase.prim _ primitive k0 => ⟨.prim, ⟨primitive, k0⟩⟩
  | @Syntax.Core.Phrase.lift _ result k0 => ⟨.lift, ⟨result, k0⟩⟩
  | @Syntax.Core.Phrase.bind _ first result left right k0 k1 =>
      ⟨.bind, ⟨first, result, left, right, (k0, k1)⟩⟩
  | .score k0 => ⟨.score, k0⟩
  | @Syntax.Core.Phrase.sumCases _ left right result grade k0 k1 k2 =>
      ⟨.sumCases, ⟨left, right, result, grade, (k0, k1, k2)⟩⟩
  | @Syntax.Core.Phrase.superpose _ index result key k0 =>
      ⟨.superpose, ⟨index, result, (key, k0)⟩⟩
  | @Syntax.Core.Phrase.mem _ keyTy result key k0 =>
      ⟨.mem, ⟨keyTy, result, (key, k0)⟩⟩
  | @Syntax.Core.Phrase.memRec _ keyTy result rankTy key order rank body =>
      ⟨.memRec, ⟨keyTy, result, rankTy, (key, order, rank, body)⟩⟩
  | @Syntax.Core.Phrase.vmap _ shape argument result grade k0 k1 =>
      ⟨.vmap, ⟨shape, argument, result, grade, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.thunk _ grade result k0 => ⟨.thunk, ⟨grade, result, k0⟩⟩
  | @Syntax.Core.Phrase.force _ grade result k0 => ⟨.force, ⟨grade, result, k0⟩⟩
  | @Syntax.Core.Phrase.promote _ result k0 => ⟨.promote, ⟨result, k0⟩⟩
  | @Syntax.Core.Phrase.fail _ result => ⟨.fail, result⟩
  | @Syntax.Core.Phrase.fix _ state result k0 k1 => ⟨.fix, ⟨state, result, (k0, k1)⟩⟩
  | @Syntax.Core.Phrase.rankFix _ state result rankTy grade order rank init body =>
      ⟨.rankFix, ⟨state, result, rankTy, grade, (order, rank, init, body)⟩⟩
  | @Syntax.Core.Phrase.foldM _ element state grade k0 k1 k2 =>
      ⟨.foldM, ⟨element, state, grade, (k0, k1, k2)⟩⟩
  | @Syntax.Core.Phrase.normalizeTotal _ result k0 => ⟨.normalizeTotal, ⟨result, k0⟩⟩

def unview {context : Syntax.Core.Ctx} :
    (t : Tag) → Payload context t → Σ judgment, Syntax.Core.Phrase context judgment
  | .var, ⟨_, x⟩ => ⟨_, .var x⟩
  | .unit, () => ⟨_, .unit⟩
  | .atomEq, (k0, k1) => ⟨_, .atomEq k0 k1⟩
  | .indexEq, ⟨_, (k0, k1)⟩ => ⟨_, .indexEq k0 k1⟩
  | .indexArith, ⟨_, _, (op, k0, k1)⟩ => ⟨_, .indexArith op k0 k1⟩
  | .literal, ⟨_, form, value⟩ => ⟨_, .literal form value⟩
  | .pair, ⟨_, _, (k0, k1)⟩ => ⟨_, .pair k0 k1⟩
  | .projectFirst, ⟨_, _, k0⟩ => ⟨_, .projectFirst k0⟩
  | .projectSecond, ⟨_, _, k0⟩ => ⟨_, .projectSecond k0⟩
  | .inl, ⟨_, right, k0⟩ => ⟨_, .inl (right := right) k0⟩
  | .inr, ⟨left, _, k0⟩ => ⟨_, .inr (left := left) k0⟩
  | .valueSumCases, ⟨_, _, _, (k0, k1, k2)⟩ => ⟨_, .valueSumCases k0 k1 k2⟩
  | .lam, ⟨_, _, k0⟩ => ⟨_, .lam k0⟩
  | .app, ⟨_, _, (k0, k1)⟩ => ⟨_, .app k0 k1⟩
  | .ite, ⟨_, (k0, k1, k2)⟩ => ⟨_, .ite k0 k1 k2⟩
  | .nullary, ⟨_, op⟩ => ⟨_, .nullary op⟩
  | .unary, ⟨_, _, (op, k0)⟩ => ⟨_, .unary op k0⟩
  | .binary, ⟨_, _, _, (op, k0, k1)⟩ => ⟨_, .binary op k0 k1⟩
  | .reduce, ⟨_, _, (op, numeric, k0)⟩ => ⟨_, .reduce op numeric k0⟩
  | .tabulate, ⟨_, _, k0⟩ => ⟨_, .tabulate k0⟩
  | .tensorIndex, ⟨_, _, (k0, k1)⟩ => ⟨_, .tensorIndex k0 k1⟩
  | .dotGeneral, ⟨_, _, _, _, spec, (numeric, valid, k0, k1)⟩ =>
      ⟨_, .dotGeneral spec numeric valid k0 k1⟩
  | .scatterAdd, ⟨_, _, _, (numeric, k0, k1, k2)⟩ => ⟨_, .scatterAdd numeric k0 k1 k2⟩
  | .roll, ⟨_, _, _, k0⟩ => ⟨_, .roll k0⟩
  | .unroll, ⟨_, _, _, _, (k0, same)⟩ => ⟨_, .unroll k0 same⟩
  | .fold, ⟨_, _, _, _, _, (k0, k1, same)⟩ => ⟨_, .fold k0 k1 same⟩
  | .argsNil, () => ⟨_, .argsNil⟩
  | .argsCons, ⟨_, _, (k0, k1)⟩ => ⟨_, .argsCons k0 k1⟩
  | .ret, ⟨_, k0⟩ => ⟨_, .ret k0⟩
  | .prim, ⟨primitive, k0⟩ => ⟨_, .prim primitive k0⟩
  | .lift, ⟨_, k0⟩ => ⟨_, .lift k0⟩
  | .bind, ⟨_, _, _, _, (k0, k1)⟩ => ⟨_, .bind k0 k1⟩
  | .score, k0 => ⟨_, .score k0⟩
  | .sumCases, ⟨_, _, _, _, (k0, k1, k2)⟩ => ⟨_, .sumCases k0 k1 k2⟩
  | .superpose, ⟨_, _, (key, k0)⟩ => ⟨_, .superpose key k0⟩
  | .mem, ⟨_, _, (key, k0)⟩ => ⟨_, .mem key k0⟩
  | .memRec, ⟨_, _, _, (key, order, rank, body)⟩ => ⟨_, .memRec key order rank body⟩
  | .vmap, ⟨_, _, _, _, (k0, k1)⟩ => ⟨_, .vmap k0 k1⟩
  | .thunk, ⟨_, _, k0⟩ => ⟨_, .thunk k0⟩
  | .force, ⟨_, _, k0⟩ => ⟨_, .force k0⟩
  | .promote, ⟨_, k0⟩ => ⟨_, .promote k0⟩
  | .fail, result => ⟨_, .fail (result := result)⟩
  | .fix, ⟨_, _, (k0, k1)⟩ => ⟨_, .fix k0 k1⟩
  | .rankFix, ⟨_, _, _, _, (order, rank, init, body)⟩ => ⟨_, .rankFix order rank init body⟩
  | .foldM, ⟨_, _, _, (k0, k1, k2)⟩ => ⟨_, .foldM k0 k1 k2⟩
  | .normalizeTotal, ⟨_, k0⟩ => ⟨_, .normalizeTotal k0⟩

theorem unview_view {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (p : Syntax.Core.Phrase context judgment) :
    unview (view p).1 (view p).2 = ⟨judgment, p⟩ := by
  cases p <;> rfl

theorem view_inj {context : Syntax.Core.Ctx} {j1 j2 : Syntax.Core.Judgment}
    {a : Syntax.Core.Phrase context j1} {b : Syntax.Core.Phrase context j2}
    (same : view a = view b) :
    (⟨j1, a⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨j2, b⟩ :=
  (unview_view a).symm.trans
    ((congrArg (fun v : Σ t : Tag, Payload context t => unview v.1 v.2) same).trans (unview_view b))

def beqView {context : Syntax.Core.Ctx} {j : Syntax.Core.Judgment}
    (t : Tag) (b : Syntax.Core.Phrase context j)
    (check : Payload context t → Bool) : Bool :=
  match view b with
  | ⟨tb, pb⟩ => if h : tb = t then check (h ▸ pb) else false

def beqSigma {α : Type} [DecidableEq α] {β : α → Type} (a1 : α)
    (checkB : β a1 → Bool) : (Σ a, β a) → Bool
  | ⟨a2, b2⟩ => if h : a2 = a1 then checkB (h ▸ b2) else false

def beqProd {α β : Type} (checkA : α → Bool) (checkB : β → Bool) : α × β → Bool
  | (a2, b2) => checkA a2 && checkB b2

theorem beqView_iff {context : Syntax.Core.Ctx} {j1 j2 : Syntax.Core.Judgment}
    {a : Syntax.Core.Phrase context j1} {b : Syntax.Core.Phrase context j2}
    (t : Tag) (pa : Payload context t) (ha : view a = ⟨t, pa⟩)
    {check : Payload context t → Bool}
    (hcheck : ∀ pb, check pb = true ↔ pa = pb) :
    beqView t b check = true ↔
      (⟨j1, a⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨j2, b⟩ := by
  unfold beqView
  cases hv : view b with
  | mk tb pb =>
    by_cases ht : tb = t
    · subst ht
      simp only [↓reduceDIte, hcheck]
      constructor
      · intro h
        exact view_inj (ha.trans ((congrArg (Sigma.mk tb) h).trans hv.symm))
      · intro e
        exact eq_of_heq (Sigma.mk.inj (ha.symm.trans
          ((congrArg (fun x : Σ j, Syntax.Core.Phrase context j => view x.2) e).trans hv))).2
    · simp only [ht, ↓reduceDIte, Bool.false_eq_true, false_iff]
      intro e
      exact ht (congrArg Sigma.fst (ha.symm.trans
        ((congrArg (fun x : Σ j, Syntax.Core.Phrase context j => view x.2) e).trans hv))).symm

theorem beqSigma_iff {α : Type} [DecidableEq α] {β : α → Type} {a1 : α} {b1 : β a1}
    {checkB : β a1 → Bool} (hB : ∀ b2, checkB b2 = true ↔ b1 = b2)
    (p2 : Σ a, β a) :
    beqSigma a1 checkB p2 = true ↔ (⟨a1, b1⟩ : Σ a, β a) = p2 := by
  cases p2 with
  | mk a2 b2 =>
    unfold beqSigma
    by_cases h : a2 = a1
    · subst h
      simp only [↓reduceDIte, hB]
      exact ⟨congrArg (Sigma.mk a2), fun e => eq_of_heq (Sigma.mk.inj e).2⟩
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
      intro e
      exact h (congrArg Sigma.fst e).symm

theorem beqProd_iff {α β : Type} {a1 : α} {b1 : β}
    {checkA : α → Bool} {checkB : β → Bool}
    (hA : ∀ a2, checkA a2 = true ↔ a1 = a2) (hB : ∀ b2, checkB b2 = true ↔ b1 = b2)
    (p2 : α × β) :
    beqProd checkA checkB p2 = true ↔ (a1, b1) = p2 := by
  cases p2 with
  | mk a2 b2 =>
    simp only [beqProd, Bool.and_eq_true, hA, hB, Prod.mk.injEq]

theorem beqSubsingleton_iff {α : Type} [Subsingleton α] (a1 a2 : α) :
    true = true ↔ a1 = a2 :=
  ⟨fun _ => Subsingleton.elim a1 a2, fun _ => rfl⟩

theorem beqChild_iff {context : Syntax.Core.Ctx} {j : Syntax.Core.Judgment}
    {a : Syntax.Core.Phrase context j}
    {on_a : {other : Syntax.Core.Judgment} → Syntax.Core.Phrase context other → Bool}
    (h : ∀ {other} (b : Syntax.Core.Phrase context other),
      on_a b = true ↔ (⟨j, a⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨other, b⟩)
    (b : Syntax.Core.Phrase context j) :
    on_a b = true ↔ a = b :=
  (h b).trans ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => e ▸ rfl⟩

def beqAlgebra :
    Syntax.Core.Phrase.Algebra (fun context _ _ =>
      {other : Syntax.Core.Judgment} → Syntax.Core.Phrase context other → Bool) where
  var := fun {_} {ty} x {_} b =>
    beqView .var b (beqSigma ty (fun x' => decide (x = x')))
  unit := fun {_} {_} b =>
    beqView .unit b (fun _ => true)
  atomEq := fun {_} _ _ on_k0 on_k1 {_} b =>
    beqView .atomEq b (beqProd on_k0 on_k1)
  indexEq := fun {_} {shape} _ _ on_k0 on_k1 {_} b =>
    beqView .indexEq b (beqSigma shape (beqProd on_k0 on_k1))
  indexArith := fun {_} {n m} op _ _ on_k0 on_k1 {_} b =>
    beqView .indexArith b
      (beqSigma n (beqSigma m (beqProd (fun op' => decide (op = op'))
        (beqProd on_k0 on_k1))))
  literal := fun {_} {ty} form value {_} b =>
    beqView .literal b (beqSigma ty (beqSigma form (fun value' => decide (value = value'))))
  pair := fun {_} {left right} _ _ on_k0 on_k1 {_} b =>
    beqView .pair b (beqSigma left (beqSigma right (beqProd on_k0 on_k1)))
  projectFirst := fun {_} {left right} _ on_k0 {_} b =>
    beqView .projectFirst b (beqSigma left (beqSigma right on_k0))
  projectSecond := fun {_} {left right} _ on_k0 {_} b =>
    beqView .projectSecond b (beqSigma left (beqSigma right on_k0))
  inl := fun {_} {left right} _ on_k0 {_} b =>
    beqView .inl b (beqSigma left (beqSigma right on_k0))
  inr := fun {_} {left right} _ on_k0 {_} b =>
    beqView .inr b (beqSigma left (beqSigma right on_k0))
  valueSumCases := fun {_} {left right result} _ _ _ on_k0 on_k1 on_k2 {_} b =>
    beqView .valueSumCases b
      (beqSigma left (beqSigma right (beqSigma result
        (beqProd on_k0 (beqProd on_k1 on_k2)))))
  lam := fun {_} {argument result} _ on_k0 {_} b =>
    beqView .lam b (beqSigma argument (beqSigma result on_k0))
  app := fun {_} {_ _} _ _ on_k0 on_k1 {_} b =>
    match b with
    | .app k0' k1' => on_k0 k0' && on_k1 k1'
    | _ => false
  ite := fun {_} {result} _ _ _ on_k0 on_k1 on_k2 {_} b =>
    beqView .ite b (beqSigma result (beqProd on_k0 (beqProd on_k1 on_k2)))
  nullary := fun {_} {result} op {_} b =>
    beqView .nullary b (beqSigma result (fun op' => decide (op = op')))
  unary := fun {_} {argument result} op _ on_k0 {_} b =>
    beqView .unary b
      (beqSigma argument (beqSigma result (beqProd (fun op' => decide (op = op')) on_k0)))
  binary := fun {_} {left right result} op _ _ on_k0 on_k1 {_} b =>
    beqView .binary b
      (beqSigma left (beqSigma right (beqSigma result
        (beqProd (fun op' => decide (op = op')) (beqProd on_k0 on_k1)))))
  reduce := fun {_} {shape element} op numeric _ on_k0 {_} b =>
    beqView .reduce b
      (beqSigma shape (beqSigma element
        (beqProd (fun op' => decide (op = op'))
          (beqProd (fun numeric' => decide (numeric = numeric')) on_k0))))
  tabulate := fun {_} {shape element} _ on_k0 {_} b =>
    beqView .tabulate b (beqSigma shape (beqSigma element on_k0))
  tensorIndex := fun {_} {shape element} _ _ on_k0 on_k1 {_} b =>
    beqView .tensorIndex b (beqSigma shape (beqSigma element (beqProd on_k0 on_k1)))
  dotGeneral := fun {_} {lhsShape rhsShape outShape element} spec numeric _ _ _ on_k0 on_k1 {_} b =>
    beqView .dotGeneral b
      (beqSigma lhsShape (beqSigma rhsShape (beqSigma outShape (beqSigma element (beqSigma spec
        (beqProd (fun numeric' => decide (numeric = numeric'))
          (beqProd (fun _ => true) (beqProd on_k0 on_k1))))))))
  scatterAdd := fun {_} {targetShape updateShape element} numeric _ _ _ on_k0 on_k1 on_k2 {_} b =>
    beqView .scatterAdd b
      (beqSigma targetShape (beqSigma updateShape (beqSigma element
        (beqProd (fun numeric' => decide (numeric = numeric'))
          (beqProd on_k0 (beqProd on_k1 on_k2))))))
  roll := fun {_} {children fields sort} _ on_k0 {_} b =>
    beqView .roll b (beqSigma children (beqSigma fields (beqSigma sort on_k0)))
  unroll := fun {_} {children fields sort layer} _ _ on_k0 {_} b =>
    beqView .unroll b
      (beqSigma children (beqSigma fields (beqSigma sort (beqSigma layer
        (beqProd on_k0 (fun _ => true))))))
  fold := fun {_} {children fields results sort result} _ _ _ on_k0 on_k1 {_} b =>
    beqView .fold b
      (beqSigma children (beqSigma fields (beqSigma results (beqSigma sort (beqSigma result
        (beqProd on_k0 (beqProd on_k1 (fun _ => true))))))))
  argsNil := fun {_} {_} b =>
    beqView .argsNil b (fun _ => true)
  argsCons := fun {_} {ty types} _ _ on_k0 on_k1 {_} b =>
    beqView .argsCons b (beqSigma ty (beqSigma types (beqProd on_k0 on_k1)))
  ret := fun {_} {result} _ on_k0 {_} b =>
    beqView .ret b (beqSigma result on_k0)
  prim := fun {_} primitive _ on_k0 {_} b =>
    beqView .prim b (beqSigma primitive on_k0)
  lift := fun {_} {result} _ on_k0 {_} b =>
    beqView .lift b (beqSigma result on_k0)
  bind := fun {_} {first result left right} _ _ on_k0 on_k1 {_} b =>
    beqView .bind b
      (beqSigma first (beqSigma result (beqSigma left (beqSigma right
        (beqProd on_k0 on_k1)))))
  score := fun {_} _ on_k0 {_} b =>
    beqView .score b on_k0
  sumCases := fun {_} {left right result grade} _ _ _ on_k0 on_k1 on_k2 {_} b =>
    beqView .sumCases b
      (beqSigma left (beqSigma right (beqSigma result (beqSigma grade
        (beqProd on_k0 (beqProd on_k1 on_k2))))))
  superpose := fun {_} {index result} key _ on_k0 {_} b =>
    beqView .superpose b
      (beqSigma index (beqSigma result (beqProd (fun key' => decide (key = key')) on_k0)))
  mem := fun {_} {keyTy result} key _ on_k0 {_} b =>
    beqView .mem b
      (beqSigma keyTy (beqSigma result (beqProd (fun key' => decide (key = key')) on_k0)))
  memRec := fun {_} {keyTy result rankTy} key order _ _ on_rank on_body {_} b =>
    beqView .memRec b
      (beqSigma keyTy (beqSigma result (beqSigma rankTy
        (beqProd (fun key' => decide (key = key'))
          (beqProd (fun order' => decide (order = order'))
            (beqProd on_rank on_body))))))
  vmap := fun {_} {shape argument result grade} _ _ on_k0 on_k1 {_} b =>
    beqView .vmap b
      (beqSigma shape (beqSigma argument (beqSigma result (beqSigma grade
        (beqProd on_k0 on_k1)))))
  thunk := fun {_} {grade result} _ on_k0 {_} b =>
    beqView .thunk b (beqSigma grade (beqSigma result on_k0))
  force := fun {_} {grade result} _ on_k0 {_} b =>
    beqView .force b (beqSigma grade (beqSigma result on_k0))
  promote := fun {_} {result} _ on_k0 {_} b =>
    beqView .promote b (beqSigma result on_k0)
  fail := fun {_} {result} {_} b =>
    beqView .fail b (fun (result' : Syntax.Type.Ty) => decide (result = result'))
  fix := fun {_} {state result} _ _ on_k0 on_k1 {_} b =>
    beqView .fix b (beqSigma state (beqSigma result (beqProd on_k0 on_k1)))
  rankFix := fun {_} {state result rankTy grade} order _ _ _ on_rank on_init on_body {_} b =>
    beqView .rankFix b
      (beqSigma state (beqSigma result (beqSigma rankTy (beqSigma grade
        (beqProd (fun order' => decide (order = order'))
          (beqProd on_rank (beqProd on_init on_body)))))))
  foldM := fun {_} {element state grade} _ _ _ on_k0 on_k1 on_k2 {_} b =>
    beqView .foldM b
      (beqSigma element (beqSigma state (beqSigma grade
        (beqProd on_k0 (beqProd on_k1 on_k2)))))
  normalizeTotal := fun {_} {result} _ on_k0 {_} b =>
    beqView .normalizeTotal b (beqSigma result on_k0)

def beqH {context : Syntax.Core.Ctx} {j1 : Syntax.Core.Judgment}
    (a : Syntax.Core.Phrase context j1)
    {j2 : Syntax.Core.Judgment} (b : Syntax.Core.Phrase context j2) : Bool :=
  Syntax.Core.Phrase.walk beqAlgebra a b

private theorem beqApp_iff {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    {k0 : Syntax.Core.Phrase context (.val (.arrow argument result))}
    {k1 : Syntax.Core.Phrase context (.val argument)}
    (ih0 : ∀ {other} (b : Syntax.Core.Phrase context other),
      beqH k0 b = true ↔
        (⟨.val (.arrow argument result), k0⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨other, b⟩)
    (ih1 : ∀ {other} (b : Syntax.Core.Phrase context other),
      beqH k1 b = true ↔
        (⟨.val argument, k1⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨other, b⟩)
    {other : Syntax.Core.Judgment} (b : Syntax.Core.Phrase context other) :
    (match b with | .app k0' k1' => beqH k0 k0' && beqH k1 k1' | _ => false) = true ↔
      (⟨.val result, Syntax.Core.Phrase.app k0 k1⟩ : Σ j, Syntax.Core.Phrase context j) =
        ⟨other, b⟩ := by
  cases b with
  | @app _ argument' result' k0' k1' =>
      change (beqH k0 k0' && beqH k1 k1') = true ↔ _
      rw [Bool.and_eq_true, ih0, ih1]
      constructor
      · rintro ⟨h0, h1⟩
        have types := Syntax.Core.Judgment.val.inj (congrArg Sigma.fst h0)
        obtain ⟨rfl, rfl⟩ := Syntax.Type.Ty.arrow.inj types
        cases h0; cases h1; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
  | _ =>
      change false = true ↔ _
      refine ⟨Bool.noConfusion, fun e => ?_⟩
      have h := congrArg (fun x : Σ j, Syntax.Core.Phrase context j => (view x.2).1) e
      cases h

theorem beqH_iff {context : Syntax.Core.Ctx} {j1 : Syntax.Core.Judgment}
    (a : Syntax.Core.Phrase context j1)
    {j2 : Syntax.Core.Judgment} (b : Syntax.Core.Phrase context j2) :
    beqH a b = true ↔ (⟨j1, a⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨j2, b⟩ :=
  Syntax.Core.Phrase.walk
    (motive := fun context j1 a =>
      ∀ {j2 : Syntax.Core.Judgment} (b : Syntax.Core.Phrase context j2),
        beqH a b = true ↔ (⟨j1, a⟩ : Σ j, Syntax.Core.Phrase context j) = ⟨j2, b⟩)
    { var := fun {_} {ty} x {_} _ =>
        beqView_iff .var ⟨ty, x⟩ rfl (beqSigma_iff fun _ => decide_eq_true_iff)
      unit := fun {_} {_} _ =>
        beqView_iff .unit () rfl (beqSubsingleton_iff ())
      atomEq := fun {_} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .atomEq (k0, k1) rfl
          (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))
      indexEq := fun {_} {shape} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .indexEq ⟨shape, (k0, k1)⟩ rfl
          (beqSigma_iff (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1)))
      indexArith := fun {_} {n m} op k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .indexArith ⟨n, m, (op, k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqProd_iff (fun _ => decide_eq_true_iff)
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1)))))
      literal := fun {_} {ty} form value {_} _ =>
        beqView_iff .literal ⟨ty, form, value⟩ rfl
          (beqSigma_iff (beqSigma_iff fun _ => decide_eq_true_iff))
      pair := fun {_} {left right} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .pair ⟨left, right, (k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))
      projectFirst := fun {_} {left right} k0 ih0 {_} _ =>
        beqView_iff .projectFirst ⟨left, right, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      projectSecond := fun {_} {left right} k0 ih0 {_} _ =>
        beqView_iff .projectSecond ⟨left, right, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      inl := fun {_} {left right} k0 ih0 {_} _ =>
        beqView_iff .inl ⟨left, right, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      inr := fun {_} {left right} k0 ih0 {_} _ =>
        beqView_iff .inr ⟨left, right, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      valueSumCases := fun {_} {left right result} k0 k1 k2 ih0 ih1 ih2 {_} _ =>
        beqView_iff .valueSumCases ⟨left, right, result, (k0, k1, k2)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0)
              (beqProd_iff (beqChild_iff ih1) (beqChild_iff ih2))))))
      lam := fun {_} {argument result} k0 ih0 {_} _ =>
        beqView_iff .lam ⟨argument, result, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      app := fun {_} {_ _} _ _ ih0 ih1 {_} b => beqApp_iff ih0 ih1 b
      ite := fun {_} {result} k0 k1 k2 ih0 ih1 ih2 {_} _ =>
        beqView_iff .ite ⟨result, (k0, k1, k2)⟩ rfl
          (beqSigma_iff (beqProd_iff (beqChild_iff ih0)
            (beqProd_iff (beqChild_iff ih1) (beqChild_iff ih2))))
      nullary := fun {_} {result} op {_} _ =>
        beqView_iff .nullary ⟨result, op⟩ rfl (beqSigma_iff fun _ => decide_eq_true_iff)
      unary := fun {_} {argument result} op k0 ih0 {_} _ =>
        beqView_iff .unary ⟨argument, result, (op, k0)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff) (beqChild_iff ih0))))
      binary := fun {_} {left right result} op k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .binary ⟨left, right, result, (op, k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff)
              (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))))
      reduce := fun {_} {shape element} op numeric k0 ih0 {_} _ =>
        beqView_iff .reduce ⟨shape, element, (op, numeric, k0)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff)
              (beqProd_iff (fun _ => decide_eq_true_iff) (beqChild_iff ih0)))))
      tabulate := fun {_} {shape element} k0 ih0 {_} _ =>
        beqView_iff .tabulate ⟨shape, element, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      tensorIndex := fun {_} {shape element} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .tensorIndex ⟨shape, element, (k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))
      dotGeneral := fun {_} {lhsShape rhsShape outShape element} spec numeric valid k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .dotGeneral
          ⟨lhsShape, rhsShape, outShape, element, spec, (numeric, valid, k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff)
              (beqProd_iff (beqSubsingleton_iff valid)
                (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1)))))))))
      scatterAdd := fun {_} {targetShape updateShape element} numeric k0 k1 k2 ih0 ih1 ih2 {_} _ =>
        beqView_iff .scatterAdd ⟨targetShape, updateShape, element, (numeric, k0, k1, k2)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff)
              (beqProd_iff (beqChild_iff ih0)
                (beqProd_iff (beqChild_iff ih1) (beqChild_iff ih2)))))))
      roll := fun {_} {children fields sort} k0 ih0 {_} _ =>
        beqView_iff .roll ⟨children, fields, sort, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqChild_iff ih0))))
      unroll := fun {_} {children fields sort layer} k0 proof ih0 {_} _ =>
        beqView_iff .unroll ⟨children, fields, sort, layer, (k0, proof)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqSubsingleton_iff proof))))))
      fold := fun {_} {children fields results sort result} k0 k1 proof ih0 ih1 {_} _ =>
        beqView_iff .fold ⟨children, fields, results, sort, result, (k0, k1, proof)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0)
              (beqProd_iff (beqChild_iff ih1) (beqSubsingleton_iff proof))))))))
      argsNil := fun {_} {_} _ =>
        beqView_iff .argsNil () rfl (beqSubsingleton_iff ())
      argsCons := fun {_} {ty types} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .argsCons ⟨ty, types, (k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))
      ret := fun {_} {result} k0 ih0 {_} _ =>
        beqView_iff .ret ⟨result, k0⟩ rfl (beqSigma_iff (beqChild_iff ih0))
      prim := fun {_} primitive k0 ih0 {_} _ =>
        beqView_iff .prim ⟨primitive, k0⟩ rfl (beqSigma_iff (beqChild_iff ih0))
      lift := fun {_} {result} k0 ih0 {_} _ =>
        beqView_iff .lift ⟨result, k0⟩ rfl (beqSigma_iff (beqChild_iff ih0))
      bind := fun {_} {first result left right} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .bind ⟨first, result, left, right, (k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))))
      score := fun {_} k0 ih0 {_} _ =>
        beqView_iff .score k0 rfl (beqChild_iff ih0)
      sumCases := fun {_} {left right result grade} k0 k1 k2 ih0 ih1 ih2 {_} _ =>
        beqView_iff .sumCases ⟨left, right, result, grade, (k0, k1, k2)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0)
              (beqProd_iff (beqChild_iff ih1) (beqChild_iff ih2)))))))
      superpose := fun {_} {index result} key k0 ih0 {_} _ =>
        beqView_iff .superpose ⟨index, result, (key, k0)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff) (beqChild_iff ih0))))
      mem := fun {_} {keyTy result} key k0 ih0 {_} _ =>
        beqView_iff .mem ⟨keyTy, result, (key, k0)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff) (beqChild_iff ih0))))
      memRec := fun {_} {keyTy result rankTy} key order rank body ihR ihB {_} _ =>
        beqView_iff .memRec ⟨keyTy, result, rankTy, (key, order, rank, body)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff)
              (beqProd_iff (fun _ => decide_eq_true_iff)
                (beqProd_iff (beqChild_iff ihR) (beqChild_iff ihB)))))))
      vmap := fun {_} {shape argument result grade} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .vmap ⟨shape, argument, result, grade, (k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))))
      thunk := fun {_} {grade result} k0 ih0 {_} _ =>
        beqView_iff .thunk ⟨grade, result, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      force := fun {_} {grade result} k0 ih0 {_} _ =>
        beqView_iff .force ⟨grade, result, k0⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqChild_iff ih0)))
      promote := fun {_} {result} k0 ih0 {_} _ =>
        beqView_iff .promote ⟨result, k0⟩ rfl (beqSigma_iff (beqChild_iff ih0))
      fail := fun {_} {result} {_} _ =>
        beqView_iff .fail result rfl
          fun (r' : Syntax.Type.Ty) => @decide_eq_true_iff (result = r') _
      fix := fun {_} {state result} k0 k1 ih0 ih1 {_} _ =>
        beqView_iff .fix ⟨state, result, (k0, k1)⟩ rfl
          (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0) (beqChild_iff ih1))))
      rankFix := fun {_} {state result rankTy grade} order rank init body ihR ihI ihB {_} _ =>
        beqView_iff .rankFix ⟨state, result, rankTy, grade, (order, rank, init, body)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (fun _ => decide_eq_true_iff)
              (beqProd_iff (beqChild_iff ihR)
                (beqProd_iff (beqChild_iff ihI) (beqChild_iff ihB))))))))
      foldM := fun {_} {element state grade} k0 k1 k2 ih0 ih1 ih2 {_} _ =>
        beqView_iff .foldM ⟨element, state, grade, (k0, k1, k2)⟩ rfl
          (beqSigma_iff (beqSigma_iff (beqSigma_iff
            (beqProd_iff (beqChild_iff ih0)
              (beqProd_iff (beqChild_iff ih1) (beqChild_iff ih2))))))
      normalizeTotal := fun {_} {result} k0 ih0 {_} _ =>
        beqView_iff .normalizeTotal ⟨result, k0⟩ rfl (beqSigma_iff (beqChild_iff ih0)) }
    a b

end Syntax.Walk.PhraseEq

namespace Phrase

open Syntax.Walk.PhraseEq

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.mismatch {context : Syntax.Core.Ctx}
    (left right : Σ judgment, Syntax.Core.Phrase context judgment)
    (differ : left.2.ctorIdx ≠ right.2.ctorIdx) : left ≠ right :=
  fun same =>
    differ (congrArg
      (fun found : Σ judgment, Syntax.Core.Phrase context judgment => found.2.ctorIdx) same)

def _root_.RePPL.Ch.Syntax.Core.Phrase.primOf? {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} :
    Syntax.Core.Phrase context judgment → Option Syntax.Core.Prim
  | .prim primitive _ => some primitive
  | _ => none

def _root_.RePPL.Ch.Syntax.Core.Phrase.bindOf? {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} :
    Syntax.Core.Phrase context judgment →
      Option (Syntax.Type.Ty × Syntax.Type.Ty × Syntax.Type.Grade × Syntax.Type.Grade)
  | @Syntax.Core.Phrase.bind _ first result left right _ _ => some (first, result, left, right)
  | _ => none

def _root_.RePPL.Ch.Syntax.Core.Phrase.decEqH {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (a : Syntax.Core.Phrase context judgment)
    {other : Syntax.Core.Judgment} (b : Syntax.Core.Phrase context other) :
    Decidable ((⟨judgment, a⟩ : Σ judgment, Syntax.Core.Phrase context judgment) = ⟨other, b⟩) :=
  if h : beqH a b = true then
    isTrue ((beqH_iff a b).mp h)
  else
    isFalse fun e => h ((beqH_iff a b).mpr e)

def _root_.RePPL.Ch.Syntax.Core.Phrase.decEqAlgebra :
    Syntax.Core.Phrase.Algebra (fun context judgment a =>
      {other : Syntax.Core.Judgment} →
        (b : Syntax.Core.Phrase context other) →
        Decidable
          ((⟨judgment, a⟩ : Σ judgment, Syntax.Core.Phrase context judgment) = ⟨other, b⟩)) where
  var := fun {_} {_} x {_} b => Syntax.Core.Phrase.decEqH (.var x) b
  unit := fun {_} {_} b => Syntax.Core.Phrase.decEqH .unit b
  atomEq := fun {_} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.atomEq k0 k1) b
  indexEq := fun {_} {_} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.indexEq k0 k1) b
  indexArith := fun {_} {_ _} op k0 k1 _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.indexArith op k0 k1) b
  literal := fun {_} {_} form value {_} b => Syntax.Core.Phrase.decEqH (.literal form value) b
  pair := fun {_} {_ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.pair k0 k1) b
  projectFirst := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.projectFirst k0) b
  projectSecond := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.projectSecond k0) b
  inl := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.inl k0) b
  inr := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.inr k0) b
  valueSumCases := fun {_} {_ _ _} k0 k1 k2 _ _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.valueSumCases k0 k1 k2) b
  lam := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.lam k0) b
  app := fun {_} {_ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.app k0 k1) b
  ite := fun {_} {_} k0 k1 k2 _ _ _ {_} b => Syntax.Core.Phrase.decEqH (.ite k0 k1 k2) b
  nullary := fun {_} {_} op {_} b => Syntax.Core.Phrase.decEqH (.nullary op) b
  unary := fun {_} {_ _} op k0 _ {_} b => Syntax.Core.Phrase.decEqH (.unary op k0) b
  binary := fun {_} {_ _ _} op k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.binary op k0 k1) b
  reduce := fun {_} {_ _} op numeric k0 _ {_} b =>
    Syntax.Core.Phrase.decEqH (.reduce op numeric k0) b
  tabulate := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.tabulate k0) b
  tensorIndex := fun {_} {_ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.tensorIndex k0 k1) b
  dotGeneral := fun {_} {_ _ _ _} spec numeric valid k0 k1 _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.dotGeneral spec numeric valid k0 k1) b
  scatterAdd := fun {_} {_ _ _} numeric k0 k1 k2 _ _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.scatterAdd numeric k0 k1 k2) b
  roll := fun {_} {_ _ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.roll k0) b
  unroll := fun {_} {_ _ _ _} k0 proof _ {_} b => Syntax.Core.Phrase.decEqH (.unroll k0 proof) b
  fold := fun {_} {_ _ _ _ _} k0 k1 proof _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.fold k0 k1 proof) b
  argsNil := fun {_} {_} b => Syntax.Core.Phrase.decEqH .argsNil b
  argsCons := fun {_} {_ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.argsCons k0 k1) b
  ret := fun {_} {_} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.ret k0) b
  prim := fun {_} primitive k0 _ {_} b => Syntax.Core.Phrase.decEqH (.prim primitive k0) b
  lift := fun {_} {_} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.lift k0) b
  bind := fun {_} {_ _ _ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.bind k0 k1) b
  score := fun {_} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.score k0) b
  sumCases := fun {_} {_ _ _ _} k0 k1 k2 _ _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.sumCases k0 k1 k2) b
  superpose := fun {_} {_ _} key k0 _ {_} b => Syntax.Core.Phrase.decEqH (.superpose key k0) b
  mem := fun {_} {_ _} key k0 _ {_} b => Syntax.Core.Phrase.decEqH (.mem key k0) b
  memRec := fun {_} {_ _ _} key order rank body _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.memRec key order rank body) b
  vmap := fun {_} {_ _ _ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.vmap k0 k1) b
  thunk := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.thunk k0) b
  force := fun {_} {_ _} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.force k0) b
  promote := fun {_} {_} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.promote k0) b
  fail := fun {_} {result} {_} b => Syntax.Core.Phrase.decEqH (.fail (result := result)) b
  fix := fun {_} {_ _} k0 k1 _ _ {_} b => Syntax.Core.Phrase.decEqH (.fix k0 k1) b
  rankFix := fun {_} {_ _ _ _} order rank init body _ _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.rankFix order rank init body) b
  foldM := fun {_} {_ _ _} k0 k1 k2 _ _ _ {_} b =>
    Syntax.Core.Phrase.decEqH (.foldM k0 k1 k2) b
  normalizeTotal := fun {_} {_} k0 _ {_} b => Syntax.Core.Phrase.decEqH (.normalizeTotal k0) b

instance _root_.RePPL.Ch.Syntax.Core.Phrase.instDecidableEq {context : RePPL.Ch.Syntax.Core.Ctx}
    {judgment : RePPL.Ch.Syntax.Core.Judgment} :
    DecidableEq (RePPL.Ch.Syntax.Core.Phrase context judgment) :=
  fun a b =>
    match RePPL.Ch.Syntax.Core.Phrase.decEqH a b with
    | isTrue same => isTrue (eq_of_heq (Sigma.mk.inj same).2)
    | isFalse differ => isFalse fun e => differ (e ▸ rfl)

end Phrase

end RePPL.Ch
