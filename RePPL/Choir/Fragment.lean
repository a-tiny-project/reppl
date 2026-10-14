import RePPL.Ch.Retry
import RePPL.Choir.Limits
import RePPL.Ch.TypeNotation
import RePPL.Distributions.Categorical.Code
import Trust.Claim

/-! The fragment of lambda-Ch whose lowering this package proves sound.

`Finite.uniformBindTable?` answers a `bind` of the `Uniform` draw in two ways.
Its first clause reads `Code.flip`, a single comparison of the draw against a
literal threshold, and answers with `Finite.thresholdMeasure`. Its second reads
any other `ret` body through `uniformValueTable?`, a decoder that refines the
unit interval at every `ite` whose condition compares the draw against a literal
and reads a draw-free leaf at the bottom.

The soundness theorem covers both and checked categorical calls under
`DrawsByThreshold`: at a view miss, every `bind` whose source is `Uniform` has for
its body either the flip or a threshold tree whose leaves do not mention the
draw. It is a property of the program, checkable where the program is written.

The condition on the leaves is not a gap in the proof. The graph refines an
interval before it reads a leaf, and answers the empty measure on an empty
interval without reading anything, so a leaf the thresholds make unreachable is
never asked whether it mentions the draw. The dialect has no such interval: a
lowered `ite` runs both arms at every point of the draw's range, so an
unreachable leaf that reads the draw reads a level `church.uniform` never
writes, and the module has no meaning at all. A leaf that is a weakening reads
no such level, and those are exactly the leaves the graph can read.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open RePPL.Distributions

/-- The `Uniform` draw itself, as the source of a bind. -/
inductive IsUniform : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → Prop where
  | draw {context : Ctx} : IsUniform (context := context) (.prim .uniform .argsNil)

/-- A value that reads the draw the binder just bound only through a tree of
comparisons against literal thresholds. Each split is the `ite` shape
`uniformValueTable?` refines an interval at, and each leaf is a weakening: a
value of the outer context, which cannot mention the draw at all. -/
inductive Decodes : {context : Ctx} → {ty : Ty} → ((context, 𝕀) ⊢ ty) → Prop where
  | leaf {context : Ctx} {ty : Ty} (value : context ⊢ ty) :
      Decodes (value.weaken .unitInterval)
  | split {context : Ctx} {ty : Ty} (literal : IntervalLiteral)
      {below above : (context, 𝕀) ⊢ ty} :
      Decodes below → Decodes above →
      Decodes (.ite ((Phrase.var .head).intervalLt (.interval literal)) below above)

/-- A body `Finite.uniformBindTable?` reads by threshold: `Code.flip`, one
comparison of the draw against a literal, which its first clause answers with
`Finite.thresholdMeasure`; or a threshold tree, which its second clause answers
through the decoder. -/
inductive IsThreshold : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → Prop where
  | flip {context : Ctx} (literal : IntervalLiteral) :
      IsThreshold (context := .unitInterval :: context)
        (.ret ((Phrase.var .head).intervalLt (.interval literal)))
  | tree {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty} :
      Decodes value → IsThreshold (.ret value)

/-- A bind draws by threshold: if its source is the `Uniform` draw then its body
reads the draw only by threshold. A bind that samples nothing else is
unconstrained.

This is an implication rather than a match on the source, because a match would
have to decide its patterns against the result type a body carries, and that
type is a variable wherever the proof needs the condition. -/
def ThresholdDraw {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (body : Code (first :: context) right result) :
    Prop :=
  ∀ (_draws : IsUniform source), IsThreshold body

/-- Every `Uniform` bind outside a checked call draws by threshold.

The clauses name the constructors that carry a computation; every other
constructor falls through to `True`, either because it carries none or because
`Phrase.admitted` refuses it outright. -/
def DrawsByThreshold : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Prop
  | _, _, .bind source body =>
      if (Categorical.call? (.bind source body)).isSome then True
      else ThresholdDraw source body ∧ DrawsByThreshold source ∧ DrawsByThreshold body
  | _, _, .sumCases _ onLeft onRight => DrawsByThreshold onLeft ∧ DrawsByThreshold onRight
  | _, _, .vmap _ body => DrawsByThreshold body
  | _, _, _ => True
termination_by structural _ _ phrase => phrase

/-- Evidence for the child emitted directly: a bind's source or a return's value.
A forward fold's thunk, `app (listFold (λλλ thunk (bind step _)) _ values) start`,
also lowers its start, its list and its step directly, seven constructors down,
so the evidence descends through applications, folds, abstractions and thunks. -/
def WithSource (motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, _, .bind source _ => motive _ _ source
  | _, _, .ret value => motive _ _ value
  | _, _, .app function argument => motive _ _ argument ∧ WithSource motive function
  | _, _, .listFold step _ values => motive _ _ values ∧ WithSource motive step
  | _, _, .lam body => WithSource motive body
  | _, _, .thunk body => WithSource motive body
  | _, _, _ => True

/-- Evidence for the returned value, which categorical fusion emits directly. -/
def WithReturned (motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, _, .ret value => motive _ _ value
  | _, _, _ => True

theorem returned_of_source
    {motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop}
    {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (child : WithSource motive phrase) : WithReturned motive phrase := by
  cases phrase <;> first | exact child | trivial

/-- Induction over `Phrase` whose `recur` case also holds of the source of the
body's `bind`. That source is the attempt of a guarded loop: `emit` lowers it
directly, two constructors down, so a statement about the lowering needs it at
the loop. The bind case also carries its source's returned value, which a
recognized categorical call emits without the return or the decoder. -/
theorem Phrase.loop_induction
    {motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop}
    (var : {context : Ctx} → {ty : Ty} → (a : Var context ty) → motive context (Judgment.val ty) (Phrase.var a))
    (unit : {context : Ctx} → motive context (Judgment.val (ty% Unit)) Phrase.unit)
    (bool : {context : Ctx} → (value : Bool) → motive context (Judgment.val (ty% 𝔹)) (Phrase.bool value))
    (atom : {context : Ctx} → (value : String) → motive context (Judgment.val (ty% String)) (Phrase.atom value))
    (atomEq : {context : Ctx} → (a a_1 : Phrase context (Judgment.val (ty% String))) → motive context (Judgment.val (ty% String)) a → motive context (Judgment.val (ty% String)) a_1 → motive context (Judgment.val (ty% 𝔹)) (Phrase.atomEq a a_1))
    (indexEq : {context : Ctx} → {shape : Shape} → (a a_1 : Phrase context (Judgment.val (Ty.index shape))) → motive context (Judgment.val (Ty.index shape)) a → motive context (Judgment.val (Ty.index shape)) a_1 → motive context (Judgment.val (ty% 𝔹)) (Phrase.indexEq a a_1))
    (indexArith : {context : Ctx} → {n m : Nat} → (op : IndexArith) →
      (left : Val context (.index [n])) → (right : Val context (.index [m])) →
      motive context (.val (.index [n])) left → motive context (.val (.index [m])) right →
      motive context (.val (Checked n)) (Phrase.indexArith op left right))
    (nat : {context : Ctx} → (value : Nat) → motive context (Judgment.val (ty% ℕ)) (Phrase.nat value))
    (real : {context : Ctx} → (value : Rat) → motive context (Judgment.val (ty% ℝ)) (Phrase.real value))
    (nnrat : {context : Ctx} → (value : Problib.Probability.NNRat) → motive context (Judgment.val (ty% ℝ≥0)) (Phrase.nnrat value))
    (positive : {context : Ctx} → (value : PosRat) → motive context (Judgment.val (ty% ℝ>0)) (Phrase.positive value))
    (interval : {context : Ctx} → (value : IntervalLiteral) → motive context (Judgment.val (ty% 𝕀)) (Phrase.interval value))
    (literal : {context : Ctx} → {ty : Ty} → (form : LiteralForm ty) → (value : form.kind.Carrier) → motive context (Judgment.val ty) (Phrase.literal form value))
    (pair : {context : Ctx} → {left right : Ty} → (a : Phrase context (Judgment.val left)) → (a_1 : Phrase context (Judgment.val right)) → motive context (Judgment.val left) a → motive context (Judgment.val right) a_1 → motive context (Judgment.val (ty% left × right)) (Phrase.pair a a_1))
    (projectFirst : {context : Ctx} → {left right : Ty} → (a : Phrase context (Judgment.val (ty% left × right))) → motive context (Judgment.val (ty% left × right)) a → motive context (Judgment.val left) (Phrase.projectFirst a))
    (projectSecond : {context : Ctx} → {left right : Ty} → (a : Phrase context (Judgment.val (ty% left × right))) → motive context (Judgment.val (ty% left × right)) a → motive context (Judgment.val right) (Phrase.projectSecond a))
    (inl : {context : Ctx} → {left right : Ty} → (a : Phrase context (Judgment.val left)) → motive context (Judgment.val left) a → motive context (Judgment.val (ty% left ⊕ right)) (Phrase.inl a))
    (inr : {context : Ctx} → {left right : Ty} → (a : Phrase context (Judgment.val right)) → motive context (Judgment.val right) a → motive context (Judgment.val (ty% left ⊕ right)) (Phrase.inr a))
    (valueSumCases : {context : Ctx} → {left right result : Ty} → (a : Phrase context (Judgment.val (ty% left ⊕ right))) → (a_1 : Phrase (left :: context) (Judgment.val result)) → (a_2 : Phrase (right :: context) (Judgment.val result)) → motive context (Judgment.val (ty% left ⊕ right)) a → motive (left :: context) (Judgment.val result) a_1 → motive (right :: context) (Judgment.val result) a_2 → motive context (Judgment.val result) (Phrase.valueSumCases a a_1 a_2))
    (lam : {context : Ctx} → {argument result : Ty} → (a : Phrase (argument :: context) (Judgment.val result)) → motive (argument :: context) (Judgment.val result) a → motive context (Judgment.val (ty% argument → result)) (Phrase.lam a))
    (app : {context : Ctx} → {argument result : Ty} → (a : Phrase context (Judgment.val (ty% argument → result))) → (a_1 : Phrase context (Judgment.val argument)) → motive context (Judgment.val (ty% argument → result)) a → motive context (Judgment.val argument) a_1 → motive context (Judgment.val result) (Phrase.app a a_1))
    (ite : {context : Ctx} → {result : Ty} → (a : Phrase context (Judgment.val (ty% 𝔹))) → (a_1 a_2 : Phrase context (Judgment.val result)) → motive context (Judgment.val (ty% 𝔹)) a → motive context (Judgment.val result) a_1 → motive context (Judgment.val result) a_2 → motive context (Judgment.val result) (Phrase.ite a a_1 a_2))
    (nullary : {context : Ctx} → {result : Ty} → (op : NullaryOp result) → motive context (Judgment.val result) (Phrase.nullary op))
    (unary : {context : Ctx} → {argument result : Ty} → (op : UnaryOp argument result) → (a : Phrase context (Judgment.val argument)) → motive context (Judgment.val argument) a → motive context (Judgment.val result) (Phrase.unary op a))
    (binary : {context : Ctx} → {left right result : Ty} → (op : BinaryOp left right result) → (a : Phrase context (Judgment.val left)) → (a_1 : Phrase context (Judgment.val right)) → motive context (Judgment.val left) a → motive context (Judgment.val right) a_1 → motive context (Judgment.val result) (Phrase.binary op a a_1))
    (reduce : {context : Ctx} → {shape : Shape} → {element : Ty} → (op : Reduction) → (numeric : Numeric element) → (a : Phrase context (Judgment.val (ty% element^shape))) → motive context (Judgment.val (ty% element^shape)) a → motive context (Judgment.val element) (Phrase.reduce op numeric a))
    (tabulate : {context : Ctx} → {shape : Shape} → {element : Ty} → (a : Phrase (Ty.index shape :: context) (Judgment.val element)) → motive (Ty.index shape :: context) (Judgment.val element) a → motive context (Judgment.val (ty% element^shape)) (Phrase.tabulate a))
    (tensorIndex : {context : Ctx} → {shape : Shape} → {element : Ty} → (a : Phrase context (Judgment.val (ty% element^shape))) → (a_1 : Phrase context (Judgment.val (ty% Fin shape))) → motive context (Judgment.val (ty% element^shape)) a → motive context (Judgment.val (ty% Fin shape)) a_1 → motive context (Judgment.val element) (Phrase.tensorIndex a a_1))
    (listNil : {context : Ctx} → {element : Ty} → motive context (Judgment.val (ty% List element)) Phrase.listNil)
    (listCons : {context : Ctx} → {element : Ty} → (a : Phrase context (Judgment.val element)) → (a_1 : Phrase context (Judgment.val (ty% List element))) → motive context (Judgment.val element) a → motive context (Judgment.val (ty% List element)) a_1 → motive context (Judgment.val (ty% List element)) (Phrase.listCons a a_1))
    (listView : {context : Ctx} → {element : Ty} → (a : Phrase context (Judgment.val (ty% List element))) → motive context (Judgment.val (ty% List element)) a → motive context (Judgment.val (ty% Option (element × List element))) (Phrase.listView a))
    (listFold : {context : Ctx} → {element result : Ty} → (a : Phrase context (Judgment.val (ty% element → result → result))) → (a_1 : Phrase context (Judgment.val result)) → (a_2 : Phrase context (Judgment.val (ty% List element))) → motive context (Judgment.val (ty% element → result → result)) a → motive context (Judgment.val result) a_1 → motive context (Judgment.val (ty% List element)) a_2 → motive context (Judgment.val result) (Phrase.listFold a a_1 a_2))
    (argsNil : {context : Ctx} → motive context (Judgment.args []) Phrase.argsNil)
    (argsCons : {context : Ctx} → {ty : Ty} → {types : List Ty} → (a : Phrase context (Judgment.val ty)) → (a_1 : Phrase context (Judgment.args types)) → motive context (Judgment.val ty) a → motive context (Judgment.args types) a_1 → motive context (Judgment.args (ty :: types)) (Phrase.argsCons a a_1))
    (ret : {context : Ctx} → {result : Ty} → (a : Phrase context (Judgment.val result)) → motive context (Judgment.val result) a → motive context (Judgment.code Grade.prob result) (Phrase.ret a))
    (realFn : {context : Ctx} → (function : RealFunction) → (a : Phrase context (Judgment.val (ty% ℝ))) → motive context (Judgment.val (ty% ℝ)) a → motive context (Judgment.code Grade.prob (ty% ℝ)) (Phrase.realFn function a))
    (prim : {context : Ctx} → (primitive : Prim) → (a : Phrase context (Judgment.args (Prim.parameters primitive))) → motive context (Judgment.args (Prim.parameters primitive)) a → motive context (Judgment.code (Prim.grade primitive) (Prim.result primitive)) (Phrase.prim primitive a))
    (lift : {context : Ctx} → {result : Ty} → (a : Phrase context (Judgment.code Grade.prob result)) → motive context (Judgment.code Grade.prob result) a → motive context (Judgment.code Grade.sfin result) (Phrase.lift a))
    (bind : {context : Ctx} → {first result : Ty} → {left right : Grade} → (a : Phrase context (Judgment.code left first)) → (a_1 : Phrase (first :: context) (Judgment.code right result)) → motive context (Judgment.code left first) a → motive (first :: context) (Judgment.code right result) a_1 → WithReturned motive a → motive context (Judgment.code (Grade.join left right) result) (Phrase.bind a a_1))
    (score : {context : Ctx} → (a : Phrase context (Judgment.val (ty% ℝ≥0))) → motive context (Judgment.val (ty% ℝ≥0)) a → motive context (Judgment.code Grade.sfin (ty% Unit)) (Phrase.score a))
    (normalize : {context : Ctx} → {result : Ty} → (a : Phrase context (Judgment.code Grade.sfin result)) → motive context (Judgment.code Grade.sfin result) a → motive context (Judgment.code Grade.prob result) (Phrase.normalize a))
    (sumCases : {context : Ctx} → {left right result : Ty} → {grade : Grade} → (a : Phrase context (Judgment.val (ty% left ⊕ right))) → (a_1 : Phrase (left :: context) (Judgment.code grade result)) → (a_2 : Phrase (right :: context) (Judgment.code grade result)) → motive context (Judgment.val (ty% left ⊕ right)) a → motive (left :: context) (Judgment.code grade result) a_1 → motive (right :: context) (Judgment.code grade result) a_2 → motive context (Judgment.code grade result) (Phrase.sumCases a a_1 a_2))
    (superpose : {context : Ctx} → {index result : Ty} → (a : Countable index) → (a_1 : Phrase (index :: context) (Judgment.code Grade.sfin result)) → motive (index :: context) (Judgment.code Grade.sfin result) a_1 → motive context (Judgment.code Grade.sfin result) (Phrase.superpose a a_1))
    (mem : {context : Ctx} → {key result : Ty} → (a : Key key) → (a_1 : Phrase (key :: context) (Judgment.code Grade.prob result)) → motive (key :: context) (Judgment.code Grade.prob result) a_1 → motive context (Judgment.code Grade.prob (ty% key → result)) (Phrase.mem a a_1))
    (vmap : {context : Ctx} → {shape : Shape} → {argument result : Ty} → {grade : Grade} → (a : Phrase context (Judgment.val (ty% argument^shape))) → (a_1 : Phrase (argument :: context) (Judgment.code grade result)) → motive context (Judgment.val (ty% argument^shape)) a → motive (argument :: context) (Judgment.code grade result) a_1 → motive context (Judgment.code grade (ty% result^shape)) (Phrase.vmap a a_1))
    (thunk : {context : Ctx} → {grade : Grade} → {result : Ty} → (a : Phrase context (Judgment.code grade result)) → motive context (Judgment.code grade result) a → motive context (Judgment.val (Ty.thunk grade result)) (Phrase.thunk a))
    (force : {context : Ctx} → {grade : Grade} → {result : Ty} → (a : Phrase context (Judgment.val (Ty.thunk grade result))) → motive context (Judgment.val (Ty.thunk grade result)) a → WithSource motive a → motive context (Judgment.code grade result) (Phrase.force a))
    (recur : {context : Ctx} → {grade : Grade} → {result : Ty} → (a : Phrase (Ty.thunk grade result :: context) (Judgment.code grade result)) → motive (Ty.thunk grade result :: context) (Judgment.code grade result) a → WithSource motive a → motive context (Judgment.code grade result) (Phrase.recur a))
    {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    motive context judgment phrase := by
  have both : motive context judgment phrase ∧ WithSource motive phrase := by
    induction phrase with
      | var x0 => exact ⟨var x0, trivial⟩
      | unit => exact ⟨unit, trivial⟩
      | bool x0 => exact ⟨bool x0, trivial⟩
      | atom x0 => exact ⟨atom x0, trivial⟩
      | atomEq x0 x1 ih0 ih1 => exact ⟨atomEq x0 x1 ih0.1 ih1.1, trivial⟩
      | indexEq x0 x1 ih0 ih1 => exact ⟨indexEq x0 x1 ih0.1 ih1.1, trivial⟩
      | indexArith op x0 x1 ih0 ih1 => exact ⟨indexArith op x0 x1 ih0.1 ih1.1, trivial⟩
      | nat x0 => exact ⟨nat x0, trivial⟩
      | real x0 => exact ⟨real x0, trivial⟩
      | nnrat x0 => exact ⟨nnrat x0, trivial⟩
      | positive x0 => exact ⟨positive x0, trivial⟩
      | interval x0 => exact ⟨interval x0, trivial⟩
      | literal x0 x1 => exact ⟨literal x0 x1, trivial⟩
      | pair x0 x1 ih0 ih1 => exact ⟨pair x0 x1 ih0.1 ih1.1, trivial⟩
      | projectFirst x0 ih0 => exact ⟨projectFirst x0 ih0.1, trivial⟩
      | projectSecond x0 ih0 => exact ⟨projectSecond x0 ih0.1, trivial⟩
      | inl x0 ih0 => exact ⟨inl x0 ih0.1, trivial⟩
      | inr x0 ih0 => exact ⟨inr x0 ih0.1, trivial⟩
      | valueSumCases x0 x1 x2 ih0 ih1 ih2 => exact ⟨valueSumCases x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
      | lam x0 ih0 => exact ⟨lam x0 ih0.1, ih0.2⟩
      | app x0 x1 ih0 ih1 => exact ⟨app x0 x1 ih0.1 ih1.1, ih1.1, ih0.2⟩
      | ite x0 x1 x2 ih0 ih1 ih2 => exact ⟨ite x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
      | binary op x0 x1 ih0 ih1 => exact ⟨binary op x0 x1 ih0.1 ih1.1, trivial⟩
      | nullary op => exact ⟨nullary op, trivial⟩
      | unary op x0 ih0 => exact ⟨unary op x0 ih0.1, trivial⟩
      | reduce x0 x1 x2 ih0 => exact ⟨reduce x0 x1 x2 ih0.1, trivial⟩
      | tabulate x0 ih0 => exact ⟨tabulate x0 ih0.1, trivial⟩
      | tensorIndex x0 x1 ih0 ih1 => exact ⟨tensorIndex x0 x1 ih0.1 ih1.1, trivial⟩
      | listNil => exact ⟨listNil, trivial⟩
      | listCons x0 x1 ih0 ih1 => exact ⟨listCons x0 x1 ih0.1 ih1.1, trivial⟩
      | listView x0 ih0 => exact ⟨listView x0 ih0.1, trivial⟩
      | listFold x0 x1 x2 ih0 ih1 ih2 => exact ⟨listFold x0 x1 x2 ih0.1 ih1.1 ih2.1, ih2.1, ih0.2⟩
      | argsNil => exact ⟨argsNil, trivial⟩
      | argsCons x0 x1 ih0 ih1 => exact ⟨argsCons x0 x1 ih0.1 ih1.1, trivial⟩
      | ret x0 ih0 => exact ⟨ret x0 ih0.1, ih0.1⟩
      | realFn x0 x1 ih0 => exact ⟨realFn x0 x1 ih0.1, trivial⟩
      | prim x0 x1 ih0 => exact ⟨prim x0 x1 ih0.1, trivial⟩
      | lift x0 ih0 => exact ⟨lift x0 ih0.1, trivial⟩
      | bind x0 x1 ih0 ih1 => exact ⟨bind x0 x1 ih0.1 ih1.1 (returned_of_source ih0.2), ih0.1⟩
      | score x0 ih0 => exact ⟨score x0 ih0.1, trivial⟩
      | normalize x0 ih0 => exact ⟨normalize x0 ih0.1, trivial⟩
      | sumCases x0 x1 x2 ih0 ih1 ih2 => exact ⟨sumCases x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
      | superpose x0 x1 ih0 => exact ⟨superpose x0 x1 ih0.1, trivial⟩
      | mem x0 x1 ih0 => exact ⟨mem x0 x1 ih0.1, trivial⟩
      | vmap x0 x1 ih0 ih1 => exact ⟨vmap x0 x1 ih0.1 ih1.1, trivial⟩
      | thunk x0 ih0 => exact ⟨thunk x0 ih0.1, ih0.2⟩
      | force x0 ih0 => exact ⟨force x0 ih0.1 ih0.2, trivial⟩
      | recur x0 ih0 => exact ⟨recur x0 ih0.1 ih0.2, trivial⟩
  exact both.1

/-! ### The guarded loop

`Phrase.admitted` is the loop-free fragment: the continuous graph reads a
guarded loop's attempt through the loop-free reading, and it can do so because
`admitted` refuses `recur`. The lowering admits one more shape, and only here:
the loop `Code.loop` builds around a lowerable attempt. The loop may sit at any
code position, its attempt's among them, so loops nest.

The body `Code.loop` builds binds the attempt and cases on its outcome: a
rejection forces the loop's own thunk, an acceptance returns the payload.
`LoopTail` recognizes that continuation. The attempt needs no separate check
that it ignores the thunk: `.var` is admitted only at a total type, and a thunk
type is not total. -/

/-- A de Bruijn variable's position in its context, which is its position in
the lowering's `scope`. -/
def varIndex : {context : Ctx} → {ty : Ty} → Var context ty → Nat
  | _, _, .head => 0
  | _, _, .tail bound => varIndex bound + 1

/-- The phrase is the variable at `index`. -/
def IsVarAt (index : Nat) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var bound => varIndex bound == index
  | _, _, _ => false

/-- The phrase forces the variable at `index`. -/
def IsForceAt (index : Nat) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .force value => IsVarAt index value
  | _, _, _ => false

/-- The phrase returns the variable at `index`. -/
def IsRetAt (index : Nat) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret value => IsVarAt index value
  | _, _, _ => false

/-- The continuation of `Code.loopBody`: case on the attempt's outcome, force
the loop on the left, return the payload on the right. Positions suffice:
typing makes the scrutinee the attempt's outcome, the forced variable the
loop's own thunk, and the returned payload the loop's result. -/
def LoopTail : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .sumCases (left := left) scrutinee onLeft onRight =>
      left == .unit && (IsVarAt 0 scrutinee && (IsForceAt 2 onLeft && IsRetAt 0 onRight))
  | _, _, _ => false

/-! ### The forward fold

`foldM` folds a runtime list into a continuation, `listFold cons done ys`, and
forces it at the initial state. The lowering reads that one shape as a forward
loop, `church.list_iterate`: `cons` is `λx. λk. λs. thunk (bind f (force (k s')))`,
which runs the step `f` and resumes the rest of the fold at the state it leaves,
and `done` is `λs. thunk (unit s)`, which returns the last state. Positions
suffice, as for `LoopTail`: the step is lowered, so it reads no continuation,
whose type is not total. -/

/-- The phrase returns the variable at `index`, at either grade: `ret` at the
probability grade, `lift (ret _)` at the s-finite one. -/
def IsUnitAt (index : Nat) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret value => IsVarAt index value
  | _, _, .lift body => IsRetAt index body
  | _, _, _ => false

/-- The phrase applies the variable at `function` to the variable at `argument`. -/
def IsAppAt (function argument : Nat) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .app applied value => IsVarAt function applied && IsVarAt argument value
  | _, _, _ => false

/-- The phrase forces the continuation at `continuation` at the state at `state`. -/
def IsResumeAt (continuation state : Nat) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .force value => IsAppAt continuation state value
  | _, _, _ => false

/-- The phrase is an abstraction whose body passes `inside`. -/
def UnderLam (inside : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .lam body => inside body
  | _, _, _ => false

/-- The phrase is a thunk whose code passes `inside`. -/
def UnderThunk (inside : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .thunk body => inside body
  | _, _, _ => false

end RePPL.Choir

namespace RePPL.Ch

/-- The literals with operations and enough room in the exported admission
budget. Count a tensor's type and shape before enumerating any entry. -/
def LiteralForm.lowered {ty : Ty} : LiteralForm ty → Bool
  | .index _ => true
  | .tensor shape (element := element) _ =>
      RePPL.Choir.LiteralCost.fits RePPL.Choir.Limits.executing
        (Ty.tensor shape element).literalCost

/-- The admitted phrases the native lowering has operations for. It refuses
unsupported tensor literals. -/
@[trust_claim] def Phrase.lowered : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var (ty := ty) _ => ty.total
  | _, _, .unit => true
  | _, _, .bool _ => true
  | _, _, .atom _ => true
  | _, _, .atomEq left right => left.lowered && right.lowered
  | _, _, .indexEq left right => left.lowered && right.lowered
  | _, _, .indexArith _ left right => left.lowered && right.lowered
  | _, _, .nat _ => true
  | _, _, .real _ => true
  | _, _, .nnrat _ => true
  | _, _, .positive _ => true
  | _, _, .interval _ => true
  | _, _, .literal form _ => form.lowered
  | _, _, .pair left right => left.lowered && right.lowered
  | _, _, .projectFirst (left := left) (right := right) child =>
      left.total && (right.total && child.lowered)
  | _, _, .projectSecond (left := left) (right := right) child =>
      left.total && (right.total && child.lowered)
  | _, _, .inl (left := left) (right := right) child =>
      left.total && (right.total && child.lowered)
  | _, _, .inr (left := left) (right := right) child =>
      left.total && (right.total && child.lowered)
  | _, _, .valueSumCases scrutinee left right =>
      scrutinee.lowered && (left.lowered && right.lowered)
  | _, _, .lam (argument := argument) (result := result) body =>
      argument.total && (result.total && body.lowered)
  | _, _, .app function argument => function.lowered && argument.lowered
  | _, _, .ite condition left right =>
      condition.lowered && (left.lowered && right.lowered)
  | _, _, .binary _ left right => left.lowered && right.lowered
  | _, _, .nullary _ => true
  | _, _, .unary _ child => child.lowered
  | _, _, .reduce _ _ tensor => tensor.lowered
  | _, _, .tabulate body => body.lowered
  | _, _, .tensorIndex tensor index => tensor.lowered && index.lowered
  | _, _, .listNil (element := element) => element.total
  | _, _, .listCons head tail => head.lowered && tail.lowered
  | _, _, .listView child => child.lowered
  | _, _, .listFold step initial values =>
      step.lowered && (initial.lowered && values.lowered)
  | _, _, .argsNil => true
  | _, _, .argsCons first rest => first.lowered && rest.lowered
  | _, _, .ret value => value.lowered
  | _, _, .realFn _ argument => argument.lowered
  | _, _, .prim _ arguments => arguments.lowered
  | _, _, .lift _ => false
  | _, _, .bind source body => source.lowered && body.lowered
  | _, _, .score _ => false
  | _, _, .normalize _ => false
  | _, _, .sumCases scrutinee left right =>
      scrutinee.lowered && (left.lowered && right.lowered)
  | _, _, .superpose _ _ => false
  | _, _, .mem _ _ => false
  | _, _, .vmap values body => values.lowered && body.lowered
  | _, _, .thunk _ => false
  | _, _, .force _ => false
  | _, _, .recur _ => false
termination_by structural _ _ phrase => phrase

arm_equations Phrase.lowered

/-- Everything the lowering has an operation for is admitted. -/
@[trust_claim] theorem Phrase.admitted_of_lowered {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    phrase.admitted = true := by
  induction phrase <;> simp_all [Phrase.lowered, Phrase.admitted]

/-- Renaming keeps every node, so it preserves lowering. -/
@[trust_claim] theorem Phrase.lowered_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (contextMap : Renaming source target) :
    (phrase.rename contextMap).lowered = phrase.lowered := by
  induction phrase generalizing target <;> simp_all only [Phrase.rename, Phrase.lowered]

/-- A threshold flip lowers: it draws one uniform and compares it. -/
theorem Code.flip_lowered (context : Ctx) (threshold : IntervalLiteral) :
    (Code.flip (context := context) threshold).lowered = true :=
  rfl

/-- Bounded retry of a lowered attempt lowers, as `Code.retry_admitted` says
of admission. -/
theorem Code.retry_lowered {context : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) (lowered : attempt.lowered = true)
    (total : ty.total = true) (count : Nat) : (Code.retry attempt count).lowered = true := by
  induction count with
  | zero => simp [Code.retry, Phrase.lowered, Ty.total, total]
  | succ count induction =>
    simp [Code.retry, Phrase.lowered, Phrase.lowered_rename, Ty.total, total, lowered, induction]

end RePPL.Ch

namespace RePPL.Choir

open RePPL.Ch

open RePPL.Distributions

/-- Lowering evidence: the phrase is admitted, and Choir has an operation for
every node of it. -/
abbrev Native {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  phrase.lowered = true

/-- Lowering evidence is evaluation evidence. -/
@[trust_claim] theorem Native.pure {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (native : Native phrase) : Pure phrase :=
  phrase.admitted_of_lowered native

/-- The code of a fold's step: a lowered `f` leaving a `state`, then the rest
of the fold resumed at the state it leaves. -/
def IsFoldStep (state : Ty) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind (left := left) (first := after) step rest =>
      left == .prob && (after == state && (step.lowered && IsResumeAt 2 0 rest))
  | _, _, _ => false

/-- One element of a fold: `λx. λk. λs. thunk (bind f (force (k s')))`. -/
def IsFoldCons (state : Ty) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool :=
  UnderLam (UnderLam (UnderLam (UnderThunk (IsFoldStep state))))

/-- The end of a fold: `λs. thunk (unit s)`. -/
def IsFoldDone : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool :=
  UnderLam (UnderThunk (IsUnitAt 0))

/-- The rest of a fold over a lowered list of total elements: `listFold cons done ys`. -/
def IsFoldChain (state : Ty) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .listFold (element := element) cons done values =>
      element.total && (values.lowered && (IsFoldDone done && IsFoldCons state cons))
  | _, _, _ => false

/-- A forward fold's thunk: the rest of the fold applied to a lowered start of
the total type `result`. -/
def IsForwardFold (result : Ty) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .app (argument := state) chain start =>
      state == result && (state.total && (start.lowered && IsFoldChain state chain))
  | _, _, _ => false

/-- The phrases the lowering accepts: `lowered`, the guarded loop at every
code position, and the forward fold. A loop's body is the one `Code.loop`
builds, a lowerable attempt bound to `LoopTail`, so an attempt may hold loops
of its own. A forward fold is `foldM`'s force of its continuation at the
probability grade, with a lowered step, list and start.

The fold enters here and not through `lowered`, as the loop does: `lowered`
stays inside `admitted`, which refuses `force` because the finite graph has no
table for it. -/
def Lowerable : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => Lowerable source && Lowerable body
  | _, _, .sumCases scrutinee left right =>
      scrutinee.lowered && (Lowerable left && Lowerable right)
  | _, _, .vmap values body => values.lowered && Lowerable body
  | _, _, .recur (grade := grade) (result := result) body =>
      grade == .prob && (result.total &&
        match grade, body with
        | _, .bind source continuation => Lowerable source && LoopTail continuation
        | _, _ => false)
  | _, _, .force (grade := grade) (result := result) value =>
      grade == .prob && IsForwardFold result value
  | _, _, phrase => phrase.lowered
termination_by structural _ _ phrase => phrase

/-- A lifted renaming sends the head to the head. -/
theorem varIndex_lift_head {source target : Ctx} {bound : Ty} (rename : Renaming source target) :
    varIndex (Renaming.lift (bound := bound) rename .head) = 0 :=
  rfl

/-- A lifted renaming moves every other variable one past where `rename`
sends it. -/
theorem varIndex_lift_tail {source target : Ctx} {bound ty : Ty} (rename : Renaming source target)
    (inner : Var source ty) :
    varIndex (Renaming.lift (bound := bound) rename (.tail inner)) = varIndex (rename inner) + 1 :=
  rfl

theorem isVarAt_zero_rename {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase (bound :: source) judgment) :
    IsVarAt 0 (phrase.rename (Renaming.lift rename)) = IsVarAt 0 phrase := by
  cases phrase with
  | var bound =>
      cases bound with
      | head => rfl
      | tail inner => simp only [Phrase.rename, IsVarAt, varIndex_lift_tail, varIndex] <;> rfl
  | _ => rfl

theorem isRetAt_zero_rename {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase (bound :: source) judgment) :
    IsRetAt 0 (phrase.rename (Renaming.lift rename)) = IsRetAt 0 phrase := by
  cases phrase with
  | ret value => exact isVarAt_zero_rename rename value
  | _ => rfl

/-- Renaming below three binders keeps the variable two binders up, the loop's
own thunk where `LoopTail` forces it. -/
theorem isForceAt_two_rename {source target : Ctx} {first second third : Ty}
    {judgment : Judgment} (rename : Renaming source target)
    (phrase : Phrase (first :: second :: third :: source) judgment) :
    IsForceAt 2 (phrase.rename (Renaming.lift (Renaming.lift (Renaming.lift rename)))) =
      IsForceAt 2 phrase := by
  cases phrase with
  | force value =>
      cases value with
      | var bound =>
          cases bound with
          | head => rfl
          | tail bound =>
              cases bound with
              | head => rfl
              | tail bound =>
                  cases bound with
                  | head => rfl
                  | tail inner =>
                      simp only [Phrase.rename, IsForceAt, IsVarAt, varIndex_lift_tail,
                        varIndex] <;> rfl
      | _ => rfl
  | _ => rfl

theorem loopTail_rename {source target : Ctx} {first second : Ty} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase (first :: second :: source) judgment) :
    LoopTail (phrase.rename (Renaming.lift (Renaming.lift rename))) = LoopTail phrase := by
  cases phrase with
  | sumCases scrutinee onLeft onRight =>
      simp only [Phrase.rename, LoopTail, isVarAt_zero_rename, isForceAt_two_rename,
        isRetAt_zero_rename]
  | _ => rfl

/-- The renaming keeps every variable below `limit` where it is, and sends
nothing else below `limit`. -/
def FixesBelow {source target : Ctx} (limit : Nat) (rename : Renaming source target) : Prop :=
  ∀ {ty : Ty} (bound : Var source ty), (varIndex bound < limit ∨ varIndex (rename bound) < limit) →
    varIndex (rename bound) = varIndex bound

theorem fixesBelow_zero {source target : Ctx} (rename : Renaming source target) :
    FixesBelow 0 rename := by
  intro _ _ below
  omega

theorem fixesBelow_lift {source target : Ctx} {head : Ty} {limit : Nat}
    {rename : Renaming source target} (fixes : FixesBelow limit rename) :
    FixesBelow (limit + 1) (Renaming.lift (bound := head) rename) := by
  intro _ bound below
  cases bound with
  | head => rfl
  | tail inner =>
      rw [varIndex_lift_tail] at below ⊢
      simp only [varIndex] at below ⊢
      have kept : varIndex (rename inner) = varIndex inner := fixes inner (by dsimp only; omega)
      omega

theorem fixesBelow_mono {source target : Ctx} {lower limit : Nat} {rename : Renaming source target}
    (le : lower ≤ limit) (fixes : FixesBelow limit rename) : FixesBelow lower rename :=
  fun bound below => fixes bound (by omega)

theorem isVarAt_rename {source target : Ctx} {judgment : Judgment} {index : Nat}
    {rename : Renaming source target} (fixes : FixesBelow (index + 1) rename)
    (phrase : Phrase source judgment) :
    IsVarAt index (phrase.rename rename) = IsVarAt index phrase := by
  cases phrase with
  | var bound =>
      simp only [Phrase.rename, IsVarAt]
      by_cases here : varIndex bound = index
      · have kept : varIndex (rename bound) = varIndex bound := fixes bound (by dsimp only; omega)
        rw [kept]
      · by_cases there : varIndex (rename bound) = index
        · have kept : varIndex (rename bound) = varIndex bound :=
            fixes bound (by dsimp only; omega)
          exact absurd (kept.symm.trans there) here
        · have renamed : (varIndex (rename bound) == index) = false := by simpa using there
          have kept : (varIndex bound == index) = false := by simpa using here
          exact renamed.trans kept.symm
  | _ => rfl

theorem isRetAt_rename {source target : Ctx} {judgment : Judgment} {index : Nat}
    {rename : Renaming source target} (fixes : FixesBelow (index + 1) rename)
    (phrase : Phrase source judgment) :
    IsRetAt index (phrase.rename rename) = IsRetAt index phrase := by
  cases phrase with
  | ret value => simp only [Phrase.rename, IsRetAt, isVarAt_rename fixes]
  | _ => rfl

theorem isUnitAt_rename {source target : Ctx} {judgment : Judgment} {index : Nat}
    {rename : Renaming source target} (fixes : FixesBelow (index + 1) rename)
    (phrase : Phrase source judgment) :
    IsUnitAt index (phrase.rename rename) = IsUnitAt index phrase := by
  cases phrase with
  | ret value => simp only [Phrase.rename, IsUnitAt, isVarAt_rename fixes]
  | lift body => simp only [Phrase.rename, IsUnitAt, isRetAt_rename fixes]
  | _ => rfl

theorem isResumeAt_rename {source target : Ctx} {judgment : Judgment} {continuation state : Nat}
    {rename : Renaming source target} (fixesContinuation : FixesBelow (continuation + 1) rename)
    (fixesState : FixesBelow (state + 1) rename) (phrase : Phrase source judgment) :
    IsResumeAt continuation state (phrase.rename rename) = IsResumeAt continuation state phrase := by
  cases phrase with
  | force value =>
      cases value with
      | app applied argument =>
          simp only [Phrase.rename, IsResumeAt, IsAppAt, isVarAt_rename fixesContinuation,
            isVarAt_rename fixesState]
      | _ => rfl
  | _ => rfl

theorem isFoldStep_rename {source target : Ctx} {judgment : Judgment} {state : Ty}
    {rename : Renaming source target} (fixes : FixesBelow 2 rename) (phrase : Phrase source judgment) :
    IsFoldStep state (phrase.rename rename) = IsFoldStep state phrase := by
  cases phrase with
  | bind step rest =>
      simp only [Phrase.rename, IsFoldStep, Phrase.lowered_rename,
        isResumeAt_rename (fixesBelow_lift fixes)
          (fixesBelow_mono (lower := 1) (by omega) (fixesBelow_lift fixes))]
  | _ => rfl

theorem isFoldCons_rename {source target : Ctx} {judgment : Judgment} {state : Ty}
    (rename : Renaming source target) (phrase : Phrase source judgment) :
    IsFoldCons state (phrase.rename rename) = IsFoldCons state phrase := by
  cases phrase with
  | lam body =>
      cases body with
      | lam body =>
          cases body with
          | lam body =>
              cases body with
              | thunk body =>
                  simp only [Phrase.rename, IsFoldCons, UnderLam, UnderThunk]
                  exact isFoldStep_rename (fixesBelow_mono (by omega)
                    (fixesBelow_lift (fixesBelow_lift (fixesBelow_lift (fixesBelow_zero rename))))) body
              | _ => rfl
          | _ => rfl
      | _ => rfl
  | _ => rfl

theorem isFoldDone_rename {source target : Ctx} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase source judgment) :
    IsFoldDone (phrase.rename rename) = IsFoldDone phrase := by
  cases phrase with
  | lam body =>
      cases body with
      | thunk body =>
          simp only [Phrase.rename, IsFoldDone, UnderLam, UnderThunk]
          exact isUnitAt_rename (fixesBelow_lift (fixesBelow_zero rename)) body
      | _ => rfl
  | _ => rfl

theorem isFoldChain_rename {source target : Ctx} {judgment : Judgment} {state : Ty}
    (rename : Renaming source target) (phrase : Phrase source judgment) :
    IsFoldChain state (phrase.rename rename) = IsFoldChain state phrase := by
  cases phrase with
  | listFold cons done values =>
      simp only [Phrase.rename, IsFoldChain, Phrase.lowered_rename, isFoldDone_rename,
        isFoldCons_rename]
  | _ => rfl

theorem isForwardFold_rename {source target : Ctx} {judgment : Judgment} {result : Ty}
    (rename : Renaming source target) (phrase : Phrase source judgment) :
    IsForwardFold result (phrase.rename rename) = IsForwardFold result phrase := by
  cases phrase with
  | app chain start =>
      simp only [Phrase.rename, IsForwardFold, Phrase.lowered_rename, isFoldChain_rename]
  | _ => rfl

/-- Renaming keeps every node and every loop's shape, so it preserves
`Lowerable`. -/
@[trust_claim] theorem lowerable_rename {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target),
      Lowerable (phrase.rename rename) = Lowerable phrase := by
  induction phrase using Phrase.loop_induction with
  | bind _ _ sourceIH bodyIH _ =>
      intro target rename
      simp only [Phrase.rename, Lowerable, sourceIH, bodyIH]
  | sumCases _ _ _ _ leftIH rightIH =>
      intro target rename
      simp only [Phrase.rename, Lowerable, Phrase.lowered_rename, leftIH, rightIH]
  | vmap _ _ _ bodyIH =>
      intro target rename
      simp only [Phrase.rename, Lowerable, Phrase.lowered_rename, bodyIH]
  | recur body _ sourceIH =>
      intro target rename
      cases body with
      | bind source continuation =>
          simp only [WithSource] at sourceIH
          simp only [Phrase.rename, Lowerable, sourceIH, loopTail_rename]
      | _ => simp [Phrase.rename, Lowerable]
  | force _ _ =>
      intro target rename
      simp only [Phrase.rename, Lowerable, isForwardFold_rename]
  | _ =>
      intro target rename
      simp [Phrase.rename, Lowerable, Phrase.lowered, Phrase.lowered_rename]

/-- Everything lowered lowers. -/
@[trust_claim] theorem lowerable_of_lowered {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    Lowerable phrase = true := by
  induction phrase with
  | bind _ _ sourceIH bodyIH =>
      simp only [Phrase.lowered, Bool.and_eq_true] at lowered
      simp [Lowerable, sourceIH lowered.1, bodyIH lowered.2]
  | sumCases _ _ _ _ leftIH rightIH =>
      simp only [Phrase.lowered, Bool.and_eq_true] at lowered
      simp [Lowerable, lowered.1, leftIH lowered.2.1, rightIH lowered.2.2]
  | vmap _ _ _ bodyIH =>
      simp only [Phrase.lowered, Bool.and_eq_true] at lowered
      simp [Lowerable, lowered.1, bodyIH lowered.2]
  | recur _ _ => simp [Phrase.lowered] at lowered
  | force _ _ => simp [Phrase.lowered] at lowered
  | _ => simpa [Lowerable] using lowered

/-- Split `value`, the thunk a `force` runs, into the forward fold `emit` lowers,
`app (listFold (λλλ thunk (bind step rest)) done values) start`, which `shape`
proves, and every other value, which `other` proves. -/
syntax (name := casesIterate) "cases_iterate " term:max " as " ident ident ident ident ident
  " then " tacticSeq " else " tacticSeq : tactic

macro_rules
  | `(tactic| cases_iterate $value as $step $rest $done $values $start then $shape else $other) =>
    `(tactic|
      cases $value:term with
      | app chain $start:ident =>
          cases chain with
          | listFold cons $done:ident $values:ident =>
              cases cons with
              | lam cons =>
                  cases cons with
                  | lam cons =>
                      cases cons with
                      | lam cons =>
                          cases cons with
                          | thunk body =>
                              cases body with
                              | bind $step:ident $rest:ident => $shape
                              | _ => $other
                          | _ => $other
                      | _ => $other
                  | _ => $other
              | _ => $other
          | _ => $other
      | _ => $other)

/-- What a lowerable forward fold carries: a lowered step, list and start, at
total types, with the state the step leaves the one the fold returns. -/
theorem lowerable_iterate {context : Ctx} {element state result after : Ty} {left right : Grade}
    {step : Code (state :: .arrow state (.thunk (Grade.join left right) result) :: element :: context)
      left after}
    {rest : Code (after :: state :: .arrow state (.thunk (Grade.join left right) result) ::
      element :: context) right result}
    {done : Val context (.arrow state (.thunk (Grade.join left right) result))}
    {values : Val context (.list element)} {start : Val context state}
    (lowerable : Lowerable (Phrase.force
      (.app (.listFold (.lam (.lam (.lam (.thunk (.bind step rest))))) done values) start)) = true) :
    Grade.join left right = .prob ∧ state = result ∧ state.total = true ∧ start.lowered = true ∧
      element.total = true ∧ values.lowered = true ∧ IsFoldDone done = true ∧ left = .prob ∧
      after = state ∧ step.lowered = true ∧ IsResumeAt 2 0 rest = true := by
  simpa only [Lowerable, IsForwardFold, IsFoldChain, IsFoldCons, IsFoldStep, UnderLam, UnderThunk,
    Bool.and_eq_true, beq_iff_eq] using lowerable

/-- The guarded loop around a lowerable attempt lowers. -/
@[trust_claim] theorem loop_lowerable {context : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty)) (lowerable : Lowerable attempt = true)
    (total : ty.total = true) : Lowerable (Code.loop attempt) = true := by
  simp [Code.loop, Code.loopBody, Code.loopThunk, Lowerable, LoopTail, IsVarAt, IsForceAt,
    IsRetAt, varIndex, Phrase.weaken, lowerable_rename, lowerable, total]

theorem categorical_turns_lowered {count : Nat} {context : Ctx} (last : Shape.Index [count])
    (tested : List (Shape.Index [count])) :
    (RePPL.Distributions.Categorical.turns (context := context) last tested).lowered = true := by
  induction tested with
  | nil => rfl
  | cons lane earlier ih =>
      simp [RePPL.Distributions.Categorical.turns, RePPL.Distributions.Categorical.turn,
        RePPL.Distributions.Categorical.turnWith, RePPL.Distributions.Categorical.laneValue,
        RePPL.Distributions.Categorical.State, RePPL.Distributions.Categorical.Scan,
        Phrase.lowered, LiteralForm.lowered, Ty.total, ih]

theorem categorical_scan_lowered {count : Nat} {context : Ctx}
    (lanes : List (Shape.Index [count])) (fallback : Shape.Index [count]) :
    (RePPL.Distributions.Categorical.scan (context := context) lanes fallback).lowered = true := by
  cases lanes with
  | nil => rfl
  | cons lane rest =>
      simp [RePPL.Distributions.Categorical.scan, RePPL.Distributions.Categorical.State,
        Phrase.lowered, Ty.total, categorical_turns_lowered]

/-- Fusion accepts exactly the weights' existing native value fragment. -/
@[trust_claim] theorem categorical_lowered {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) :
    (RePPL.Distributions.Categorical.code count weights).lowered = weights.lowered := by
  simp [RePPL.Distributions.Categorical.code, RePPL.Distributions.Categorical.decoder,
    RePPL.Distributions.Categorical.effective, RePPL.Distributions.Categorical.start,
    RePPL.Distributions.Categorical.State, Uniform, Phrase.lowered, Ty.total,
    categorical_scan_lowered]

/-- The checked call supplies the categorical branch of the draw fragment. -/
@[trust_claim] theorem categorical_draws {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) :
    DrawsByThreshold (RePPL.Distributions.Categorical.code count weights) := by
  simp only [RePPL.Distributions.Categorical.code, DrawsByThreshold]
  change if (RePPL.Distributions.Categorical.call?
    (RePPL.Distributions.Categorical.code count weights)).isSome then True else _
  rw [RePPL.Distributions.Categorical.call?_code]
  trivial

end RePPL.Choir
