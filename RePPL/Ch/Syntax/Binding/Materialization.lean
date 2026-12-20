module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Syntax.Binding.Call

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Materialization

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

inductive Images : (source target : Ctx) → Substitution source target →
    Assignment target source → Prop where
  | nil (target : Ctx) (σ : Substitution [] target) : Images [] target σ .nil
  | cons (source target : Ctx) (bound : Ty) (σ : Substitution (bound :: source) target)
      (rest : Assignment target source) (value : Val target bound) :
      σ .head = value → Images source target (fun v => σ (.tail v)) rest →
      Images (bound :: source) target σ (.cons value rest)

theorem Images.sound {source target : Ctx} {σ : Substitution source target}
    {arguments : Assignment target source} (certificate : Images source target σ arguments) :
    @σ = @Assignment.substitution source target arguments := by
  refine Images.rec (motive := fun source target σ args _ =>
    @σ = @Assignment.substitution source target args) ?nil ?cons certificate
  case nil => intro _ _; funext ty v; nomatch v
  case cons =>
    intro _ _ _ _ _ _ head _ rest
    funext ty v
    cases v with
    | head => exact head
    | tail v => exact congrFun (congrFun rest ty) v

theorem Images.call {source target : Ctx} {σ : Substitution source target} {arguments : Assignment target source}
    {judgment : Judgment} (phrase : Phrase source judgment)
    (certificate : Images source target σ arguments) : phrase.subst σ = phrase.call arguments :=
  phrase.subst_eq_call_of certificate.sound

inductive SubstInto : (source target : Ctx) → Substitution source target →
    (judgment : Judgment) → Phrase source judgment → Phrase target judgment → Prop where
  | identity (context : Ctx) (σ : Substitution context context) (same : @σ = @Substitution.id context)
      (judgment : Judgment) (phrase : Phrase context judgment) :
      SubstInto context context σ judgment phrase phrase
  | equation (source target : Ctx) (σ : Substitution source target) (judgment : Judgment)
      (phrase : Phrase source judgment) (out : Phrase target judgment)
      (same : phrase.subst σ = out) : SubstInto source target σ judgment phrase out
  | substituted (source middle target : Ctx) (σ : Substitution source middle)
      (τ : Substitution middle target) (judgment : Judgment)
      (phrase : Phrase source judgment) (out : Phrase target judgment) :
      SubstInto source target (σ.comp τ) judgment phrase out →
      SubstInto middle target τ judgment (phrase.subst σ) out
  | renamed (source middle target : Ctx) (ρ : Renaming source middle)
      (σ : Substitution middle target) (judgment : Judgment)
      (phrase : Phrase source judgment) (out : Phrase target judgment) :
      SubstInto source target (Substitution.preRename ρ σ) judgment phrase out →
      SubstInto middle target σ judgment (phrase.rename ρ) out
  | var (source target : Ctx) (σ : Substitution source target) (ty : Ty)
      (v : Var source ty) (out : Phrase target (.val ty)) (same : σ v = out) :
      SubstInto source target σ (.val ty) (.var v) out
  | unit (source target : Ctx) (σ : Substitution source target) : SubstInto source target σ _ .unit .unit
  | atomEq (source target : Ctx) (σ : Substitution source target)
      (a : Phrase source (.val .atom)) (a' : Phrase target (.val .atom))
      (b : Phrase source (.val .atom)) (b' : Phrase target (.val .atom)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ b b' →
      SubstInto source target σ _ (.atomEq a b) (.atomEq a' b')
  | indexEq (source target : Ctx) (σ : Substitution source target) (shape : Shape)
      (a : Phrase source (.val (.index shape))) (a' : Phrase target (.val (.index shape)))
      (b : Phrase source (.val (.index shape))) (b' : Phrase target (.val (.index shape))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ b b' →
      SubstInto source target σ _ (.indexEq a b) (.indexEq a' b')
  | indexArith (source target : Ctx) (σ : Substitution source target) (n m : Nat) (op : IndexArith)
      (a : Phrase source (.val (.index [n]))) (a' : Phrase target (.val (.index [n])))
      (b : Phrase source (.val (.index [m]))) (b' : Phrase target (.val (.index [m]))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ b b' →
      SubstInto source target σ _ (.indexArith op a b) (.indexArith op a' b')
  | literal (source target : Ctx) (σ : Substitution source target) (ty : Ty) (form : LiteralForm .top ty)
      (value : form.Carrier) : SubstInto source target σ _ (.literal form value) (.literal form value)
  | pair (source target : Ctx) (σ : Substitution source target) (left right : Ty)
      (a : Phrase source (.val left)) (a' : Phrase target (.val left))
      (b : Phrase source (.val right)) (b' : Phrase target (.val right)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ b b' →
      SubstInto source target σ _ (.pair a b) (.pair a' b')
  | projectFirst (source target : Ctx) (σ : Substitution source target) (left right : Ty)
      (a : Phrase source (.val (.product left right))) (a' : Phrase target (.val (.product left right))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.projectFirst a) (.projectFirst a')
  | projectSecond (source target : Ctx) (σ : Substitution source target) (left right : Ty)
      (a : Phrase source (.val (.product left right))) (a' : Phrase target (.val (.product left right))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.projectSecond a) (.projectSecond a')
  | inl (source target : Ctx) (σ : Substitution source target) (left right : Ty)
      (a : Phrase source (.val left)) (a' : Phrase target (.val left)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.inl (right := right) a) (.inl a')
  | inr (source target : Ctx) (σ : Substitution source target) (left right : Ty)
      (a : Phrase source (.val right)) (a' : Phrase target (.val right)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.inr (left := left) a) (.inr a')
  | valueSumCases (source target : Ctx) (σ : Substitution source target) (left right result : Ty)
      (s : Phrase source (.val (.sum left right))) (s' : Phrase target (.val (.sum left right)))
      (l : Phrase (left :: source) (.val result)) (l' : Phrase (left :: target) (.val result))
      (r : Phrase (right :: source) (.val result)) (r' : Phrase (right :: target) (.val result)) :
      SubstInto source target σ _ s s' → SubstInto _ _ (Substitution.lift σ) _ l l' →
      SubstInto _ _ (Substitution.lift σ) _ r r' →
      SubstInto source target σ _ (.valueSumCases s l r) (.valueSumCases s' l' r')
  | lam (source target : Ctx) (σ : Substitution source target) (argument result : Ty)
      (body : Phrase (argument :: source) (.val result)) (body' : Phrase (argument :: target) (.val result)) :
      SubstInto _ _ (Substitution.lift σ) _ body body' →
      SubstInto source target σ _ (.lam body) (.lam body')
  | app (source target : Ctx) (σ : Substitution source target) (argument result : Ty)
      (f : Phrase source (.val (.arrow argument result))) (f' : Phrase target (.val (.arrow argument result)))
      (a : Phrase source (.val argument)) (a' : Phrase target (.val argument)) :
      SubstInto source target σ _ f f' → SubstInto source target σ _ a a' →
      SubstInto source target σ _ (.app f a) (.app f' a')
  | ite (source target : Ctx) (σ : Substitution source target) (result : Ty)
      (c : Phrase source (.val .bool)) (c' : Phrase target (.val .bool))
      (a : Phrase source (.val result)) (a' : Phrase target (.val result))
      (b : Phrase source (.val result)) (b' : Phrase target (.val result)) :
      SubstInto source target σ _ c c' → SubstInto source target σ _ a a' → SubstInto source target σ _ b b' →
      SubstInto source target σ _ (.ite c a b) (.ite c' a' b')
  | nullary (source target : Ctx) (σ : Substitution source target) (result : Ty) (op : NullaryOp result) :
      SubstInto source target σ _ (.nullary op) (.nullary op)
  | unary (source target : Ctx) (σ : Substitution source target) (argument result : Ty) (op : UnaryOp argument result)
      (a : Phrase source (.val argument)) (a' : Phrase target (.val argument)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.unary op a) (.unary op a')
  | binary (source target : Ctx) (σ : Substitution source target) (left right result : Ty)
      (op : BinaryOp left right result)
      (a : Phrase source (.val left)) (a' : Phrase target (.val left))
      (b : Phrase source (.val right)) (b' : Phrase target (.val right)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ b b' →
      SubstInto source target σ _ (.binary op a b) (.binary op a' b')
  | reduce (source target : Ctx) (σ : Substitution source target) (shape : Shape) (element : Ty) (op : Reduction)
      (numeric : Numeric element)
      (a : Phrase source (.val (.tensor shape element))) (a' : Phrase target (.val (.tensor shape element))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.reduce op numeric a) (.reduce op numeric a')
  | tabulate (source target : Ctx) (σ : Substitution source target) (shape : Shape) (element : Ty)
      (body : Phrase (.index shape :: source) (.val element))
      (body' : Phrase (.index shape :: target) (.val element)) :
      SubstInto _ _ (Substitution.lift σ) _ body body' →
      SubstInto source target σ _ (.tabulate body) (.tabulate body')
  | tensorIndex (source target : Ctx) (σ : Substitution source target) (shape : Shape) (element : Ty)
      (a : Phrase source (.val (.tensor shape element))) (a' : Phrase target (.val (.tensor shape element)))
      (i : Phrase source (.val (.index shape))) (i' : Phrase target (.val (.index shape))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ i i' →
      SubstInto source target σ _ (.tensorIndex a i) (.tensorIndex a' i')
  | dotGeneral (source target : Ctx) (σ : Substitution source target)
      (lhsShape rhsShape outShape : Shape) (element : Ty) (spec : DotGeneralSpec)
      (numeric : Numeric element) (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
      (lhs : Phrase source (.val (.tensor lhsShape element)))
      (lhs' : Phrase target (.val (.tensor lhsShape element)))
      (rhs : Phrase source (.val (.tensor rhsShape element)))
      (rhs' : Phrase target (.val (.tensor rhsShape element))) :
      SubstInto source target σ _ lhs lhs' → SubstInto source target σ _ rhs rhs' →
      SubstInto source target σ _ (.dotGeneral spec numeric valid lhs rhs)
        (.dotGeneral spec numeric valid lhs' rhs')
  | scatterAdd (source target : Ctx) (σ : Substitution source target)
      (targetShape updateShape : Shape) (element : Ty) (numeric : Numeric element)
      (baseTensor : Phrase source (.val (.tensor targetShape element)))
      (baseTensor' : Phrase target (.val (.tensor targetShape element)))
      (indices : Phrase source (.val (.tensor updateShape (.index targetShape))))
      (indices' : Phrase target (.val (.tensor updateShape (.index targetShape))))
      (updates : Phrase source (.val (.tensor updateShape element)))
      (updates' : Phrase target (.val (.tensor updateShape element))) :
      SubstInto source target σ _ baseTensor baseTensor' →
      SubstInto source target σ _ indices indices' →
      SubstInto source target σ _ updates updates' →
      SubstInto source target σ _ (.scatterAdd numeric baseTensor indices updates)
        (.scatterAdd numeric baseTensor' indices' updates')
  | argsNil (source target : Ctx) (σ : Substitution source target) : SubstInto source target σ _ .argsNil .argsNil
  | argsCons (source target : Ctx) (σ : Substitution source target) (ty : Ty) (types : List Ty)
      (a : Phrase source (.val ty)) (a' : Phrase target (.val ty))
      (rest : Phrase source (.args types)) (rest' : Phrase target (.args types)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ rest rest' →
      SubstInto source target σ _ (.argsCons a rest) (.argsCons a' rest')
  | ret (source target : Ctx) (σ : Substitution source target) (result : Ty)
      (a : Phrase source (.val result)) (a' : Phrase target (.val result)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.ret a) (.ret a')
  | prim (source target : Ctx) (σ : Substitution source target) (primitive : Prim)
      (a : Phrase source (.args primitive.parameters)) (a' : Phrase target (.args primitive.parameters)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.prim primitive a) (.prim primitive a')
  | lift (source target : Ctx) (σ : Substitution source target) (result : Ty)
      (a : Phrase source (.code .prob result)) (a' : Phrase target (.code .prob result)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.lift a) (.lift a')
  | bind (source target : Ctx) (σ : Substitution source target) (first result : Ty) (left right : Grade)
      (a : Phrase source (.code left first)) (a' : Phrase target (.code left first))
      (body : Phrase (first :: source) (.code right result))
      (body' : Phrase (first :: target) (.code right result)) :
      SubstInto source target σ _ a a' → SubstInto _ _ (Substitution.lift σ) _ body body' →
      SubstInto source target σ _ (.bind a body) (.bind a' body')
  | score (source target : Ctx) (σ : Substitution source target)
      (a : Phrase source (.val (.real .nonneg))) (a' : Phrase target (.val (.real .nonneg))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.score a) (.score a')
  | sumCases (source target : Ctx) (σ : Substitution source target) (left right result : Ty) (grade : Grade)
      (s : Phrase source (.val (.sum left right))) (s' : Phrase target (.val (.sum left right)))
      (l : Phrase (left :: source) (.code grade result)) (l' : Phrase (left :: target) (.code grade result))
      (r : Phrase (right :: source) (.code grade result)) (r' : Phrase (right :: target) (.code grade result)) :
      SubstInto source target σ _ s s' → SubstInto _ _ (Substitution.lift σ) _ l l' →
      SubstInto _ _ (Substitution.lift σ) _ r r' →
      SubstInto source target σ _ (.sumCases s l r) (.sumCases s' l' r')
  | superpose (source target : Ctx) (σ : Substitution source target) (index result : Ty) (key : Key index)
      (body : Phrase (index :: source) (.code .sfin result))
      (body' : Phrase (index :: target) (.code .sfin result)) :
      SubstInto _ _ (Substitution.lift σ) _ body body' →
      SubstInto source target σ _ (.superpose key body) (.superpose key body')
  | mem (source target : Ctx) (σ : Substitution source target) (key result : Ty) (k : Key key)
      (body : Phrase (key :: source) (.code .prob result))
      (body' : Phrase (key :: target) (.code .prob result)) :
      SubstInto _ _ (Substitution.lift σ) _ body body' →
      SubstInto source target σ _ (.mem k body) (.mem k body')
  | memRec (source target : Ctx) (σ : Substitution source target) (key result rankTy : Ty)
      (k : Key key) (order : RankType rankTy)
      (rank rank' : Phrase [key] (.val rankTy))
      (body : Phrase (key :: .arrow key (.sum .unit result) :: source) (.code .prob result))
      (body' : Phrase (key :: .arrow key (.sum .unit result) :: target) (.code .prob result)) :
      SubstInto [key] [key] Substitution.id _ rank rank' →
      SubstInto _ _ (Substitution.lift (Substitution.lift σ)) _ body body' →
      SubstInto source target σ _ (.memRec k order rank body) (.memRec k order rank' body')
  | vmap (source target : Ctx) (σ : Substitution source target) (shape : Shape) (argument result : Ty) (grade : Grade)
      (values : Phrase source (.val (.tensor shape argument)))
      (values' : Phrase target (.val (.tensor shape argument)))
      (body : Phrase (argument :: source) (.code grade result))
      (body' : Phrase (argument :: target) (.code grade result)) :
      SubstInto source target σ _ values values' → SubstInto _ _ (Substitution.lift σ) _ body body' →
      SubstInto source target σ _ (.vmap values body) (.vmap values' body')
  | thunk (source target : Ctx) (σ : Substitution source target) (grade : Grade) (result : Ty)
      (a : Phrase source (.code grade result)) (a' : Phrase target (.code grade result)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.thunk a) (.thunk a')
  | force (source target : Ctx) (σ : Substitution source target) (grade : Grade) (result : Ty)
      (a : Phrase source (.val (.thunk grade result))) (a' : Phrase target (.val (.thunk grade result))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.force a) (.force a')
  | promote (source target : Ctx) (σ : Substitution source target) (result : Ty)
      (a : Phrase source (.code .sfin result)) (a' : Phrase target (.code .sfin result)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.promote a) (.promote a')
  | fail (source target : Ctx) (σ : Substitution source target) (result : Ty) :
      SubstInto source target σ _ (.fail (result := result)) .fail
  | fix (source target : Ctx) (σ : Substitution source target) (state result : Ty)
      (init : Phrase source (.val state)) (init' : Phrase target (.val state))
      (body : Phrase (state :: .arrow state (.thunk .sfin result) :: source) (.code .sfin result))
      (body' : Phrase (state :: .arrow state (.thunk .sfin result) :: target) (.code .sfin result)) :
      SubstInto source target σ _ init init' →
      SubstInto _ _ (Substitution.lift (Substitution.lift σ)) _ body body' →
      SubstInto source target σ _ (.fix init body) (.fix init' body')
  | rankFix (source target : Ctx) (σ : Substitution source target) (state result rankTy : Ty)
      (grade : Grade) (order : RankType rankTy)
      (rank rank' : Phrase [state] (.val rankTy))
      (init : Phrase source (.val state)) (init' : Phrase target (.val state))
      (body : Phrase (state :: .arrow state (.thunk grade (.sum .unit result)) :: source) (.code grade result))
      (body' : Phrase (state :: .arrow state (.thunk grade (.sum .unit result)) :: target) (.code grade result)) :
      SubstInto [state] [state] Substitution.id _ rank rank' →
      SubstInto source target σ _ init init' →
      SubstInto _ _ (Substitution.lift (Substitution.lift σ)) _ body body' →
      SubstInto source target σ _ (.rankFix order rank init body) (.rankFix order rank' init' body')
  | foldM (source target : Ctx) (σ : Substitution source target) (element state : Ty) (grade : Grade)
      (init : Phrase source (.code grade state)) (init' : Phrase target (.code grade state))
      (step : Phrase (element :: state :: source) (.code grade state))
      (step' : Phrase (element :: state :: target) (.code grade state))
      (rows : Phrase source (.val (.list element))) (rows' : Phrase target (.val (.list element))) :
      SubstInto source target σ _ init init' →
      SubstInto _ _ (Substitution.lift (Substitution.lift σ)) _ step step' →
      SubstInto source target σ _ rows rows' →
      SubstInto source target σ _ (.foldM init step rows) (.foldM init' step' rows')
  | normalizeTotal (source target : Ctx) (σ : Substitution source target) (result : Ty)
      (a : Phrase source (.code .sfin result)) (a' : Phrase target (.code .sfin result)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.normalizeTotal a) (.normalizeTotal a')
  | roll (source target : Ctx) (σ : Substitution source target) (children : Children) (fields : Fields children)
      (sort : Nat) (a : Phrase source (.val (Ty.layer children fields sort)))
      (a' : Phrase target (.val (Ty.layer children fields sort))) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.roll a) (.roll a')
  | unroll (source target : Ctx) (σ : Substitution source target) (children : Children) (fields : Fields children)
      (sort : Nat) (layer : Ty)
      (a : Phrase source (.val (.data children fields sort))) (a' : Phrase target (.val (.data children fields sort)))
      (same : PLift (Ty.layer children fields sort = layer)) :
      SubstInto source target σ _ a a' → SubstInto source target σ _ (.unroll a same) (.unroll a' same)
  | fold (source target : Ctx) (σ : Substitution source target) (children : Children) (fields : Fields children)
      (results : List Ty) (sort : Nat) (result : Ty)
      (algebra : Phrase source (.val (Ty.algebra fields results)))
      (algebra' : Phrase target (.val (Ty.algebra fields results)))
      (tree : Phrase source (.val (.data children fields sort)))
      (tree' : Phrase target (.val (.data children fields sort)))
      (same : PLift (results.getD sort .unit = result)) :
      SubstInto source target σ _ algebra algebra' → SubstInto source target σ _ tree tree' →
      SubstInto source target σ _ (.fold algebra tree same) (.fold algebra' tree' same)

theorem SubstInto.sound {source target : Ctx} {σ : Substitution source target}
    {judgment : Judgment} {phrase : Phrase source judgment} {out : Phrase target judgment}
    (certificate : SubstInto source target σ judgment phrase out) : phrase.subst σ = out := by
  refine SubstInto.rec
    (motive := fun _ _ σ _ phrase out _ => phrase.subst σ = out)
    ?identity ?equation ?substituted ?renamed ?var ?unit ?atomEq ?indexEq ?indexArith ?literal ?pair ?projectFirst ?projectSecond ?inl ?inr ?valueSumCases ?lam ?app ?ite ?nullary ?unary ?binary ?reduce ?tabulate ?tensorIndex ?dotGeneral ?scatterAdd ?argsNil ?argsCons ?ret ?prim ?lift ?bind ?score ?sumCases ?superpose ?mem ?memRec ?vmap ?thunk ?force ?promote ?fail ?fix ?rankFix ?foldM ?normalizeTotal ?roll ?unroll ?fold certificate
  case identity => intro _ _ same _ phrase; cases same; exact phrase.subst_id
  case equation => intro _ _ _ _ _ _ same; exact same
  case substituted => intro _ _ _ σ τ _ phrase _ _ inner; exact (phrase.subst_comp σ τ).trans inner
  case renamed => intro _ _ _ ρ σ _ phrase _ _ inner; exact (phrase.subst_rename ρ σ).trans inner
  case var => intro _ _ _ _ _ _ same; exact same
  all_goals intros; simp_all only [phrase_walk, Phrase.subst_id]

theorem SubstInto.realized {context : Ctx} {judgment : Judgment}
    {phrase out : Phrase context judgment}
    (certificate : SubstInto context context Substitution.id judgment phrase out) : phrase = out :=
  phrase.subst_id.symm.trans certificate.sound

end RePPL.Ch.Syntax.Binding.Materialization
