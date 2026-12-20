module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Surface.Derived.Retry
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Choir.Dialect.Limits
public import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Syntax.Type.Fold
public import RePPL.Choir.Lower.Fusion
public import RePPL.Ch.Syntax.Walk.PhraseEq
public meta import RePPL.Ch.Syntax.Walk.Step
public meta import RePPL.Ch.Syntax.Walk.Field
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The fragment of lambda-Ch whose lowering this package proves sound.

`Finite.uniformBindTable?` answers a `bind` of the `Uniform` draw in two ways.
Its first clause reads `Code.flip`, a single comparison of the draw against a
literal threshold, and answers with `Finite.thresholdMeasure`. Its second reads
any other `ret` body through `uniformValueTable?`, a decoder that refines the
unit interval at every `ite` whose condition compares the draw against a literal
and reads a draw-free leaf at the bottom.

The soundness theorem covers both, and binds a registered fusion reads, under
`DrawsByThreshold`: at every other bind, one whose source is `Uniform` has for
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

namespace RePPL.Choir.Lower.Fragment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Walk.Field RePPL.Ch.Syntax.Walk.Step RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type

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
      Decodes (value.weaken (.real .unitInterval))
  | split {context : Ctx} {ty : Ty} (literal : RatIn .unitInterval)
      {below above : (context, 𝕀) ⊢ ty} :
      Decodes below → Decodes above →
      Decodes (.ite (.binary (.lt .unitInterval) (Phrase.var .head) (.rat .unitInterval literal)) below above)

/-- A body `Finite.uniformBindTable?` reads by threshold: `Code.flip`, one
comparison of the draw against a literal, which its first clause answers with
`Finite.thresholdMeasure`; or a threshold tree, which its second clause answers
through the decoder. -/
inductive IsThreshold : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → Prop where
  | flip {context : Ctx} (literal : RatIn .unitInterval) :
      IsThreshold (context := (.real .unitInterval) :: context)
        (.ret (.binary (.lt .unitInterval) (Phrase.var .head) (.rat .unitInterval literal)))
  | tree {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty} :
      Decodes value → IsThreshold (.ret value)

/-- A bind draws by threshold: if its source is the `Uniform` draw then its body
reads the draw only by threshold. A bind that samples nothing else is
unconstrained.

This is an implication rather than a match on the source, because a match would
have to decide its patterns against the result type a body carries, and that
type is a variable wherever the proof needs the condition. -/
def ThresholdDraw {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (body : Code (first :: context) right result) : Prop :=
  ∀ (_draws : IsUniform source), IsThreshold body

def drawsAlgebra [Fusion.Fusions] : Phrase.Algebra (fun _ _ _ => Prop) where
  var := fun {_} {_} _ => True
  unit := fun {_} => True
  atomEq := fun {_} _ _ _ _ => True
  indexEq := fun {_} {_} _ _ _ _ => True
  indexArith := fun {_} {_} {_} _ _ _ _ _ => True
  literal := fun {_} {_} _ _ => True
  pair := fun {_} {_} {_} _ _ _ _ => True
  projectFirst := fun {_} {_} {_} _ _ => True
  projectSecond := fun {_} {_} {_} _ _ => True
  inl := fun {_} {_} {_} _ _ => True
  inr := fun {_} {_} {_} _ _ => True
  valueSumCases := fun {_} {_} {_} {_} _ _ _ _ _ _ => True
  lam := fun {_} {_} {_} _ _ => True
  app := fun {_} {_} {_} _ _ _ _ => True
  ite := fun {_} {_} _ _ _ _ _ _ => True
  nullary := fun {_} {_} _ => True
  unary := fun {_} {_} {_} _ _ _ => True
  binary := fun {_} {_} {_} {_} _ _ _ _ _ => True
  reduce := fun {_} {_} {_} _ _ _ _ => True
  tabulate := fun {_} {_} {_} _ _ => True
  tensorIndex := fun {_} {_} {_} _ _ _ _ => True
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ _ => True
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ _ _ _ => True
  argsNil := fun {_} => True
  argsCons := fun {_} {_} {_} _ _ _ _ => True
  ret := fun {_} {_} _ _ => True
  prim := fun {_} _ _ _ => True
  lift := fun {_} {_} _ _ => True
  bind := fun {_} {_} {_} {_} {_} source body sourceDraws bodyDraws =>
    if Fusion.Fusions.fuses (.bind source body) then True
    else ThresholdDraw source body ∧ sourceDraws ∧ bodyDraws
  score := fun {_} _ _ => True
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ _ onLeft onRight => onLeft ∧ onRight
  superpose := fun {_} {_} {_} _ _ _ => True
  mem := fun {_} {_} {_} _ _ _ => True
  memRec := fun _ _ _ _ _ _ => True
  vmap := fun {_} {_} {_} {_} {_} _ _ _ body => body
  thunk := fun {_} {_} {_} _ _ => True
  force := fun {_} {_} {_} _ _ => True
  promote := fun {_} {_} _ _ => True
  fail := fun {_} {_} => True
  fix := fun {_} {_} {_} _ _ _ _ => True
  rankFix := fun _ _ _ _ _ _ _ => True
  foldM := fun {_} {_} {_} {_} _ _ _ initialDraws stepDraws _ => initialDraws ∧ stepDraws
  normalizeTotal := fun {_} {_} _ _ => True
  roll := fun {_} {_} {_} {_} _ _ => True
  unroll := fun {_} {_} {_} {_} {_} _ _ _ => True
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ _ _ => True

/-- Every `Uniform` bind outside a fused bind draws by threshold.

The clauses name the constructors that carry a computation; every other
constructor falls through to `True`, either because it carries none or because
`Phrase.admitted` refuses it outright. -/
def DrawsByThreshold [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  Phrase.walk drawsAlgebra phrase

run_meta addFoldUnfolding ``DrawsByThreshold

open Lean Meta in
dsimproc [phrase_walk] drawsByThreshold_step (@DrawsByThreshold (_ : Fusion.Fusions) _ _ _) :=
    fun e => withDefault do
  let args := e.getAppArgs
  unless (← isConstructorApp? (← whnfR args[3]!)).isSome do return .continue
  let some stepped ← unfoldDefinition? e | return .continue
  return .visit stepped.headBeta

def withSourceAlgebra
    (motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop) :
    Phrase.Algebra (fun _ _ _ => Prop) where
  var := fun {_} {_} _ => True
  unit := fun {_} => True
  atomEq := fun {_} _ _ _ _ => True
  indexEq := fun {_} {_} _ _ _ _ => True
  indexArith := fun {_} {_} {_} _ _ _ _ _ => True
  literal := fun {_} {_} _ _ => True
  pair := fun {_} {_} {_} _ _ _ _ => True
  projectFirst := fun {_} {_} {_} _ _ => True
  projectSecond := fun {_} {_} {_} _ _ => True
  inl := fun {_} {_} {_} _ _ => True
  inr := fun {_} {_} {_} _ _ => True
  valueSumCases := fun {_} {_} {_} {_} _ _ _ _ _ _ => True
  lam := fun {_} {_} {_} _ _ => True
  app := fun {_} {_} {_} _ _ _ _ => True
  ite := fun {_} {_} _ _ _ _ _ _ => True
  nullary := fun {_} {_} _ => True
  unary := fun {_} {_} {_} _ _ _ => True
  binary := fun {_} {_} {_} {_} _ _ _ _ _ => True
  reduce := fun {_} {_} {_} _ _ _ _ => True
  tabulate := fun {_} {_} {_} _ _ => True
  tensorIndex := fun {_} {_} {_} _ _ _ _ => True
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ _ => True
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ _ _ _ => True
  argsNil := fun {_} => True
  argsCons := fun {_} {_} {_} _ _ _ _ => True
  ret := fun {_} {_} value _ => motive _ _ value
  prim := fun {_} _ _ _ => True
  lift := fun {_} {_} _ _ => True
  bind := fun {_} {_} {_} {_} {_} source _ _ _ => motive _ _ source
  score := fun {_} _ _ => True
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ => True
  superpose := fun {_} {_} {_} _ _ _ => True
  mem := fun {_} {_} {_} _ _ _ => True
  memRec := fun _ _ _ _ _ _ => True
  vmap := fun {_} {_} {_} {_} {_} _ _ _ _ => True
  thunk := fun {_} {_} {_} _ _ => True
  force := fun {_} {_} {_} _ _ => True
  promote := fun {_} {_} _ _ => True
  fail := fun {_} {_} => True
  fix := fun {_} {_} {_} init _ _ body => motive _ _ init ∧ body
  rankFix := fun _ _ _ _ _ _ _ => True
  foldM := fun {_} {_} {_} {_} _ _ _ _ _ _ => True
  normalizeTotal := fun {_} {_} _ _ => True
  roll := fun {_} {_} {_} {_} _ _ => True
  unroll := fun {_} {_} {_} {_} {_} _ _ _ => True
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ _ _ => True

/-- Evidence for the child emitted directly: a bind's source or a return's value.
A state loop, `promote (fix init (bind step _))`, lowers its initial state and
its step directly, so the evidence descends through `fix` to both. -/
def WithSource (motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop)
    {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  Phrase.walk (withSourceAlgebra motive) phrase

run_meta addFoldUnfolding ``WithSource

dsimproc [phrase_walk] withSource_step (WithSource _ _) := fun e => foldStep e

def probeAlgebra {α : Type} (value : α) : Phrase.LazyAlgebra (fun _ _ _ => α) where
  var := by intros; exact value
  unit := by intros; exact value
  atomEq := by intros; exact value
  indexEq := by intros; exact value
  indexArith := by intros; exact value
  literal := by intros; exact value
  pair := by intros; exact value
  projectFirst := by intros; exact value
  projectSecond := by intros; exact value
  inl := by intros; exact value
  inr := by intros; exact value
  valueSumCases := by intros; exact value
  lam := by intros; exact value
  app := by intros; exact value
  ite := by intros; exact value
  nullary := by intros; exact value
  unary := by intros; exact value
  binary := by intros; exact value
  reduce := by intros; exact value
  tabulate := by intros; exact value
  tensorIndex := by intros; exact value
  dotGeneral := by intros; exact value
  scatterAdd := by intros; exact value
  roll := by intros; exact value
  unroll := by intros; exact value
  fold := by intros; exact value
  argsNil := by intros; exact value
  argsCons := by intros; exact value
  ret := by intros; exact value
  prim := by intros; exact value
  lift := by intros; exact value
  bind := by intros; exact value
  score := by intros; exact value
  sumCases := by intros; exact value
  superpose := by intros; exact value
  mem := by intros; exact value
  memRec := by intros; exact value
  vmap := by intros; exact value
  thunk := by intros; exact value
  force := by intros; exact value
  promote := by intros; exact value
  fail := by intros; exact value
  fix := by intros; exact value
  rankFix := by intros; exact value
  foldM := by intros; exact value
  normalizeTotal := by intros; exact value

/-- Evidence for the returned value, which categorical fusion emits directly. -/
def withReturnedAlgebra
    (motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop) :
    Phrase.LazyAlgebra (fun _ _ _ => Prop) :=
  { probeAlgebra True with ret := fun value _ => motive _ _ value }

def WithReturned (motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop)
    {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  Phrase.walkLazy (withReturnedAlgebra motive) phrase

theorem returned_of_source
    {motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop}
    {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (child : WithSource motive phrase) : WithReturned motive phrase := by
  cases phrase <;> first | exact child | trivial

/-- Induction over phrases carrying directly lowered source evidence: the
`promote` case includes the state loop's initial state and step, and bind
includes its returned value for categorical fusion. -/
theorem Phrase.loop_induction
    {motive : (context : Ctx) → (judgment : Judgment) → Phrase context judgment → Prop}
    (var : {context : Ctx} →
      {ty : Ty} →
      (a : Var context ty) →
      motive context (Judgment.val ty) (Phrase.var a))
    (unit : {context : Ctx} → motive context (Judgment.val (ty% Unit)) Phrase.unit)
    (atomEq : {context : Ctx} →
      (a a_1 : Phrase context (Judgment.val (ty% String))) →
      motive context (Judgment.val (ty% String)) a →
      motive context (Judgment.val (ty% String)) a_1 →
      motive context (Judgment.val (ty% 𝔹)) (Phrase.atomEq a a_1))
    (indexEq : {context : Ctx} →
      {shape : Shape} →
      (a a_1 : Phrase context (Judgment.val (Ty.index shape))) →
      motive context (Judgment.val (Ty.index shape)) a →
      motive context (Judgment.val (Ty.index shape)) a_1 →
      motive context (Judgment.val (ty% 𝔹)) (Phrase.indexEq a a_1))
    (indexArith : {context : Ctx} →
      {n m : Nat} →
      (op : IndexArith) →
      (left : Val context (.index [n])) →
      (right : Val context (.index [m])) →
      motive context (.val (.index [n])) left →
      motive context (.val (.index [m])) right →
      motive context (.val (Checked n)) (Phrase.indexArith op left right))
    (literal : {context : Ctx} →
      {ty : Ty} →
      (form : LiteralForm .top ty) →
      (value : form.Carrier) →
      motive context (Judgment.val ty) (Phrase.literal form value))
    (pair : {context : Ctx} →
      {left right : Ty} →
      (a : Phrase context (Judgment.val left)) →
      (a_1 : Phrase context (Judgment.val right)) →
      motive context (Judgment.val left) a →
      motive context (Judgment.val right) a_1 →
      motive context (Judgment.val (ty% left × right)) (Phrase.pair a a_1))
    (projectFirst : {context : Ctx} →
      {left right : Ty} →
      (a : Phrase context (Judgment.val (ty% left × right))) →
      motive context (Judgment.val (ty% left × right)) a →
      motive context (Judgment.val left) (Phrase.projectFirst a))
    (projectSecond : {context : Ctx} →
      {left right : Ty} →
      (a : Phrase context (Judgment.val (ty% left × right))) →
      motive context (Judgment.val (ty% left × right)) a →
      motive context (Judgment.val right) (Phrase.projectSecond a))
    (inl : {context : Ctx} →
      {left right : Ty} →
      (a : Phrase context (Judgment.val left)) →
      motive context (Judgment.val left) a →
      motive context (Judgment.val (ty% left ⊕ right)) (Phrase.inl a))
    (inr : {context : Ctx} →
      {left right : Ty} →
      (a : Phrase context (Judgment.val right)) →
      motive context (Judgment.val right) a →
      motive context (Judgment.val (ty% left ⊕ right)) (Phrase.inr a))
    (valueSumCases : {context : Ctx} →
      {left right result : Ty} →
      (a : Phrase context (Judgment.val (ty% left ⊕ right))) →
      (a_1 : Phrase (left :: context) (Judgment.val result)) →
      (a_2 : Phrase (right :: context) (Judgment.val result)) →
      motive context (Judgment.val (ty% left ⊕ right)) a →
      motive (left :: context) (Judgment.val result) a_1 →
      motive (right :: context) (Judgment.val result) a_2 →
      motive context (Judgment.val result) (Phrase.valueSumCases a a_1 a_2))
    (lam : {context : Ctx} →
      {argument result : Ty} →
      (a : Phrase (argument :: context) (Judgment.val result)) →
      motive (argument :: context) (Judgment.val result) a →
      motive context (Judgment.val (ty% argument → result)) (Phrase.lam a))
    (app : {context : Ctx} →
      {argument result : Ty} →
      (a : Phrase context (Judgment.val (ty% argument → result))) →
      (a_1 : Phrase context (Judgment.val argument)) →
      motive context (Judgment.val (ty% argument → result)) a →
      motive context (Judgment.val argument) a_1 →
      motive context (Judgment.val result) (Phrase.app a a_1))
    (ite : {context : Ctx} →
      {result : Ty} →
      (a : Phrase context (Judgment.val (ty% 𝔹))) →
      (a_1 a_2 : Phrase context (Judgment.val result)) →
      motive context (Judgment.val (ty% 𝔹)) a →
      motive context (Judgment.val result) a_1 →
      motive context (Judgment.val result) a_2 →
      motive context (Judgment.val result) (Phrase.ite a a_1 a_2))
    (nullary : {context : Ctx} →
      {result : Ty} →
      (op : NullaryOp result) →
      motive context (Judgment.val result) (Phrase.nullary op))
    (unary : {context : Ctx} →
      {argument result : Ty} →
      (op : UnaryOp argument result) →
      (a : Phrase context (Judgment.val argument)) →
      motive context (Judgment.val argument) a →
      motive context (Judgment.val result) (Phrase.unary op a))
    (binary : {context : Ctx} →
      {left right result : Ty} →
      (op : BinaryOp left right result) →
      (a : Phrase context (Judgment.val left)) →
      (a_1 : Phrase context (Judgment.val right)) →
      motive context (Judgment.val left) a →
      motive context (Judgment.val right) a_1 →
      motive context (Judgment.val result) (Phrase.binary op a a_1))
    (reduce : {context : Ctx} →
      {shape : Shape} →
      {element : Ty} →
      (op : Reduction) →
      (numeric : Numeric element) →
      (a : Phrase context (Judgment.val (ty% element^shape))) →
      motive context (Judgment.val (ty% element^shape)) a →
      motive context (Judgment.val element) (Phrase.reduce op numeric a))
    (tabulate : {context : Ctx} →
      {shape : Shape} →
      {element : Ty} →
      (a : Phrase (Ty.index shape :: context) (Judgment.val element)) →
      motive (Ty.index shape :: context) (Judgment.val element) a →
      motive context (Judgment.val (ty% element^shape)) (Phrase.tabulate a))
    (tensorIndex : {context : Ctx} →
      {shape : Shape} →
      {element : Ty} →
      (a : Phrase context (Judgment.val (ty% element^shape))) →
      (a_1 : Phrase context (Judgment.val (ty% Fin shape))) →
      motive context (Judgment.val (ty% element^shape)) a →
      motive context (Judgment.val (ty% Fin shape)) a_1 →
      motive context (Judgment.val element) (Phrase.tensorIndex a a_1))
    (dotGeneral : {context : Ctx} →
      {lhsShape rhsShape outShape : Shape} →
      {element : Ty} →
      (spec : DotGeneralSpec) →
      (numeric : Numeric element) →
      (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)) →
      (lhs : Phrase context (Judgment.val (ty% element^lhsShape))) →
      (rhs : Phrase context (Judgment.val (ty% element^rhsShape))) →
      motive context (Judgment.val (ty% element^lhsShape)) lhs →
      motive context (Judgment.val (ty% element^rhsShape)) rhs →
      motive context (Judgment.val (ty% element^outShape)) (Phrase.dotGeneral spec numeric valid lhs rhs))
    (scatterAdd : {context : Ctx} →
      {targetShape updateShape : Shape} →
      {element : Ty} →
      (numeric : Numeric element) →
      (baseTensor : Phrase context (Judgment.val (ty% element^targetShape))) →
      (indices : Phrase context (Judgment.val (ty% (ty% Fin targetShape)^updateShape))) →
      (updates : Phrase context (Judgment.val (ty% element^updateShape))) →
      motive context (Judgment.val (ty% element^targetShape)) baseTensor →
      motive context (Judgment.val (ty% (ty% Fin targetShape)^updateShape)) indices →
      motive context (Judgment.val (ty% element^updateShape)) updates →
      motive context (Judgment.val (ty% element^targetShape))
        (Phrase.scatterAdd numeric baseTensor indices updates))
    (roll : {context : Ctx} →
      {children : Children} →
      {fields : Fields children} →
      {sort : Nat} →
      (child : Phrase context (.val (Ty.layer children fields sort))) →
      motive context (.val (Ty.layer children fields sort)) child →
      motive context (.val (.data children fields sort)) (.roll child))
    (unroll : {context : Ctx} →
      {children : Children} →
      {fields : Fields children} →
      {sort : Nat} →
      {layer : Ty} →
      (child : Phrase context (.val (.data children fields sort))) →
      (same : PLift (Ty.layer children fields sort = layer)) →
      motive context (.val (.data children fields sort)) child →
      motive context (.val layer) (.unroll child same))
    (fold : {context : Ctx} →
      {children : Children} →
      {fields : Fields children} →
      {results : List Ty} →
      {sort : Nat} →
      {result : Ty} →
      (algebra : Phrase context (.val (Ty.algebra fields results))) →
      (tree : Phrase context (.val (.data children fields sort))) →
      (same : PLift (results.getD sort .unit = result)) →
      motive context (.val (Ty.algebra fields results)) algebra →
      motive context (.val (.data children fields sort)) tree →
      motive context (.val result) (.fold algebra tree same))
    (argsNil : {context : Ctx} → motive context (Judgment.args []) Phrase.argsNil)
    (argsCons : {context : Ctx} →
      {ty : Ty} →
      {types : List Ty} →
      (a : Phrase context (Judgment.val ty)) →
      (a_1 : Phrase context (Judgment.args types)) →
      motive context (Judgment.val ty) a →
      motive context (Judgment.args types) a_1 →
      motive context (Judgment.args (ty :: types)) (Phrase.argsCons a a_1))
    (ret : {context : Ctx} →
      {result : Ty} →
      (a : Phrase context (Judgment.val result)) →
      motive context (Judgment.val result) a →
      motive context (Judgment.code Grade.prob result) (Phrase.ret a))
    (prim : {context : Ctx} →
      (primitive : Prim) →
      (a : Phrase context (Judgment.args (Prim.parameters primitive))) →
      motive context (Judgment.args (Prim.parameters primitive)) a →
      motive context (Judgment.code (Prim.grade primitive) (Prim.result primitive))
        (Phrase.prim primitive a))
    (lift : {context : Ctx} →
      {result : Ty} →
      (a : Phrase context (Judgment.code Grade.prob result)) →
      motive context (Judgment.code Grade.prob result) a →
      motive context (Judgment.code Grade.sfin result) (Phrase.lift a))
    (bind : {context : Ctx} →
      {first result : Ty} →
      {left right : Grade} →
      (a : Phrase context (Judgment.code left first)) →
      (a_1 : Phrase (first :: context) (Judgment.code right result)) →
      motive context (Judgment.code left first) a →
      motive (first :: context) (Judgment.code right result) a_1 →
      WithReturned motive a →
      motive context (Judgment.code (Grade.join left right) result) (Phrase.bind a a_1))
    (score : {context : Ctx} →
      (a : Phrase context (Judgment.val (ty% ℝ≥0))) →
      motive context (Judgment.val (ty% ℝ≥0)) a →
      motive context (Judgment.code Grade.sfin (ty% Unit)) (Phrase.score a))
    (sumCases : {context : Ctx} →
      {left right result : Ty} →
      {grade : Grade} →
      (a : Phrase context (Judgment.val (ty% left ⊕ right))) →
      (a_1 : Phrase (left :: context) (Judgment.code grade result)) →
      (a_2 : Phrase (right :: context) (Judgment.code grade result)) →
      motive context (Judgment.val (ty% left ⊕ right)) a →
      motive (left :: context) (Judgment.code grade result) a_1 →
      motive (right :: context) (Judgment.code grade result) a_2 →
      motive context (Judgment.code grade result) (Phrase.sumCases a a_1 a_2))
    (superpose : {context : Ctx} →
      {index result : Ty} →
      (a : Key index) →
      (a_1 : Phrase (index :: context) (Judgment.code Grade.sfin result)) →
      motive (index :: context) (Judgment.code Grade.sfin result) a_1 →
      motive context (Judgment.code Grade.sfin result) (Phrase.superpose a a_1))
    (mem : {context : Ctx} →
      {key result : Ty} →
      (a : Key key) →
      (a_1 : Phrase (key :: context) (Judgment.code Grade.prob result)) →
      motive (key :: context) (Judgment.code Grade.prob result) a_1 →
      motive context (Judgment.code Grade.prob (ty% key → result)) (Phrase.mem a a_1))
    (vmap : {context : Ctx} →
      {shape : Shape} →
      {argument result : Ty} →
      {grade : Grade} →
      (a : Phrase context (Judgment.val (ty% argument^shape))) →
      (a_1 : Phrase (argument :: context) (Judgment.code grade result)) →
      motive context (Judgment.val (ty% argument^shape)) a →
      motive (argument :: context) (Judgment.code grade result) a_1 →
      motive context (Judgment.code grade (ty% result^shape)) (Phrase.vmap a a_1))
    (thunk : {context : Ctx} →
      {grade : Grade} →
      {result : Ty} →
      (a : Phrase context (Judgment.code grade result)) →
      motive context (Judgment.code grade result) a →
      motive context (Judgment.val (Ty.thunk grade result)) (Phrase.thunk a))
    (force : {context : Ctx} →
      {grade : Grade} →
      {result : Ty} →
      (a : Phrase context (Judgment.val (Ty.thunk grade result))) →
      motive context (Judgment.val (Ty.thunk grade result)) a →
      motive context (Judgment.code grade result) (Phrase.force a))
    (promote : {context : Ctx} →
      {result : Ty} →
      (a : Phrase context (Judgment.code Grade.sfin result)) →
      motive context (Judgment.code Grade.sfin result) a →
      WithSource motive a →
      motive context (Judgment.code Grade.prob result) (Phrase.promote a))
    (fail : {context : Ctx} →
      {result : Ty} →
      motive context (Judgment.code Grade.sfin result) Phrase.fail)
    (fix : {context : Ctx} →
      {state result : Ty} →
      (a : Phrase context (Judgment.val state)) →
      (a_1 : Phrase (state :: Ty.arrow state (Ty.thunk Grade.sfin result) :: context)
        (Judgment.code Grade.sfin result)) →
      motive context (Judgment.val state) a →
      motive (state :: Ty.arrow state (Ty.thunk Grade.sfin result) :: context)
        (Judgment.code Grade.sfin result) a_1 →
      motive context (Judgment.code Grade.sfin result) (Phrase.fix a a_1))
    (foldM : {context : Ctx} →
      {element state : Ty} →
      {grade : Grade} →
      (a : Phrase context (Judgment.code grade state)) →
      (a_1 : Phrase (element :: state :: context) (Judgment.code grade state)) →
      (a_2 : Phrase context (Judgment.val (Ty.list element))) →
      motive context (Judgment.code grade state) a →
      motive (element :: state :: context) (Judgment.code grade state) a_1 →
      motive context (Judgment.val (Ty.list element)) a_2 →
      motive context (Judgment.code grade state) (Phrase.foldM a a_1 a_2))
    (normalizeTotal : {context : Ctx} →
      {result : Ty} →
      (a : Phrase context (Judgment.code Grade.sfin result)) →
      motive context (Judgment.code Grade.sfin result) a →
      motive context (Judgment.code Grade.prob (Normalized result)) (Phrase.normalizeTotal a))
    (memRec : {context : Ctx} → {key result rankTy : Ty} →
      (keyed : Key key) → (order : RankType rankTy) →
      (rank : Val [key] rankTy) →
      (body : Code (key :: .arrow key (.sum .unit result) :: context) .prob result) →
      motive [key] (.val rankTy) rank →
      motive (key :: .arrow key (.sum .unit result) :: context) (.code .prob result) body →
      motive context (.code .prob (.arrow key result)) (.memRec keyed order rank body))
    (rankFix : {context : Ctx} → {state result rankTy : Ty} → {grade : Grade} →
      (order : RankType rankTy) →
      (rank : Val [state] rankTy) →
      (init : Val context state) →
      (body : Code (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
        grade result) →
      motive [state] (.val rankTy) rank →
      motive context (.val state) init →
      motive (state :: .arrow state (.thunk grade (.sum .unit result)) :: context)
        (.code grade result) body →
      motive context (.code grade result) (.rankFix order rank init body))
    {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    motive context judgment phrase := by
  have both : motive context judgment phrase ∧ WithSource motive phrase := by
    induction phrase with
    | var x0 => exact ⟨var x0, trivial⟩
    | unit => exact ⟨unit, trivial⟩
    | atomEq x0 x1 ih0 ih1 => exact ⟨atomEq x0 x1 ih0.1 ih1.1, trivial⟩
    | indexEq x0 x1 ih0 ih1 => exact ⟨indexEq x0 x1 ih0.1 ih1.1, trivial⟩
    | indexArith op x0 x1 ih0 ih1 => exact ⟨indexArith op x0 x1 ih0.1 ih1.1, trivial⟩
    | literal x0 x1 => exact ⟨literal x0 x1, trivial⟩
    | pair x0 x1 ih0 ih1 => exact ⟨pair x0 x1 ih0.1 ih1.1, trivial⟩
    | projectFirst x0 ih0 => exact ⟨projectFirst x0 ih0.1, trivial⟩
    | projectSecond x0 ih0 => exact ⟨projectSecond x0 ih0.1, trivial⟩
    | inl x0 ih0 => exact ⟨inl x0 ih0.1, trivial⟩
    | inr x0 ih0 => exact ⟨inr x0 ih0.1, trivial⟩
    | valueSumCases x0 x1 x2 ih0 ih1 ih2 =>
        exact ⟨valueSumCases x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
    | lam x0 ih0 => exact ⟨lam x0 ih0.1, trivial⟩
    | app x0 x1 ih0 ih1 => exact ⟨app x0 x1 ih0.1 ih1.1, trivial⟩
    | ite x0 x1 x2 ih0 ih1 ih2 => exact ⟨ite x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
    | binary op x0 x1 ih0 ih1 => exact ⟨binary op x0 x1 ih0.1 ih1.1, trivial⟩
    | nullary op => exact ⟨nullary op, trivial⟩
    | unary op x0 ih0 => exact ⟨unary op x0 ih0.1, trivial⟩
    | reduce x0 x1 x2 ih0 => exact ⟨reduce x0 x1 x2 ih0.1, trivial⟩
    | tabulate x0 ih0 => exact ⟨tabulate x0 ih0.1, trivial⟩
    | tensorIndex x0 x1 ih0 ih1 => exact ⟨tensorIndex x0 x1 ih0.1 ih1.1, trivial⟩
    | dotGeneral spec numeric valid lhs rhs ihL ihR =>
        exact ⟨dotGeneral spec numeric valid lhs rhs ihL.1 ihR.1, trivial⟩
    | scatterAdd numeric baseTensor indices updates ihB ihI ihU =>
        exact ⟨scatterAdd numeric baseTensor indices updates ihB.1 ihI.1 ihU.1, trivial⟩
    | roll child ih => exact ⟨roll child ih.1, trivial⟩
    | unroll child same ih => exact ⟨unroll child same ih.1, trivial⟩
    | fold algebra tree same algebraIH treeIH =>
        exact ⟨fold algebra tree same algebraIH.1 treeIH.1, trivial⟩
    | argsNil => exact ⟨argsNil, trivial⟩
    | argsCons x0 x1 ih0 ih1 => exact ⟨argsCons x0 x1 ih0.1 ih1.1, trivial⟩
    | ret x0 ih0 => exact ⟨ret x0 ih0.1, ih0.1⟩
    | prim x0 x1 ih0 => exact ⟨prim x0 x1 ih0.1, trivial⟩
    | lift x0 ih0 => exact ⟨lift x0 ih0.1, trivial⟩
    | bind x0 x1 ih0 ih1 => exact ⟨bind x0 x1 ih0.1 ih1.1 (returned_of_source ih0.2), ih0.1⟩
    | score x0 ih0 => exact ⟨score x0 ih0.1, trivial⟩
    | sumCases x0 x1 x2 ih0 ih1 ih2 => exact ⟨sumCases x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
    | superpose x0 x1 ih0 => exact ⟨superpose x0 x1 ih0.1, trivial⟩
    | mem x0 x1 ih0 => exact ⟨mem x0 x1 ih0.1, trivial⟩
    | memRec key order rank body rankIH bodyIH =>
        exact ⟨memRec key order rank body rankIH.1 bodyIH.1, trivial⟩
    | rankFix order rank init body rankIH initIH bodyIH =>
        exact ⟨rankFix order rank init body rankIH.1 initIH.1 bodyIH.1, trivial⟩
    | vmap x0 x1 ih0 ih1 => exact ⟨vmap x0 x1 ih0.1 ih1.1, trivial⟩
    | thunk x0 ih0 => exact ⟨thunk x0 ih0.1, trivial⟩
    | force x0 ih0 => exact ⟨force x0 ih0.1, trivial⟩
    | promote x0 ih0 => exact ⟨promote x0 ih0.1 ih0.2, trivial⟩
    | fail => exact ⟨fail, trivial⟩
    | fix x0 x1 ih0 ih1 => exact ⟨fix x0 x1 ih0.1 ih1.1, ih0.1, ih1.2⟩
    | foldM x0 x1 x2 ih0 ih1 ih2 => exact ⟨foldM x0 x1 x2 ih0.1 ih1.1 ih2.1, trivial⟩
    | normalizeTotal x0 ih0 => exact ⟨normalizeTotal x0 ih0.1, trivial⟩
  exact both.1

/-- A de Bruijn variable's position in its context, which is its position in
the lowering's `scope`. -/
def varIndex : {context : Ctx} → {ty : Ty} → Var context ty → Nat
  | _, _, .head => 0
  | _, _, .tail bound => varIndex bound + 1

/-- A typed variable is determined by its position, including its type. -/
@[trust_claim] theorem varIndex_injective :
    {context : Ctx} →
      {first second : Ty} →
      (left : Var context first) →
      (right : Var context second) →
      varIndex left = varIndex right →
      first = second ∧ HEq left right
  | _, _, _, .head, .head, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .head, .tail _, same => by simp only [varIndex] at same; omega
  | _, _, _, .tail _, .head, same => by simp only [varIndex] at same; omega
  | _, _, _, .tail left, .tail right, same => by
      obtain ⟨rfl, equal⟩ := varIndex_injective left right (by simpa only [varIndex, Nat.add_right_cancel_iff] using same)
      have equal := eq_of_heq equal
      subst right
      exact ⟨rfl, HEq.rfl⟩
termination_by structural _ _ _ left _ _ => left

/-- The phrase is the variable at `index`. -/
def IsVarAt (index : Nat) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var bound => varIndex bound == index
  | _, _, _ => false

/-- A position check recovers the actual typed variable, not only a number. -/
@[trust_claim] theorem isVarAt_eq {context : Ctx} {actual expected : Ty}
    (phrase : Val context actual) (bound : Var context expected)
    (atIndex : IsVarAt (varIndex bound) phrase = true) :
    actual = expected ∧ HEq phrase (Phrase.var bound) := by
  cases phrase <;> simp only [IsVarAt, Bool.false_eq_true] at atIndex
  case var actualVar =>
    obtain ⟨rfl, equal⟩ := varIndex_injective actualVar bound (beq_iff_eq.mp atIndex)
    have equal := eq_of_heq equal
    subst actualVar
    exact ⟨rfl, HEq.rfl⟩

/-- The phrase returns the variable at `index`. -/
@[phrase_walk] def retAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with ret := fun value _ => IsVarAt index value }

def IsRetAt (index : Nat) {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Bool :=
  Phrase.walkLazy (retAtAlgebra index) phrase

@[phrase_walk] theorem isRetAt_ret (index : Nat) {context : Ctx} {result : Ty}
    (value : Val context result) : IsRetAt index (.ret value) = IsVarAt index value :=
  rfl

/-! ### Resuming a continuation

The state loop's tail reads three shapes by position: a returned variable, an
application of one variable to another, and a force of that application. -/

/-- The phrase returns the variable at `index`, at either grade: `ret` at the
probability grade, `lift (ret _)` at the s-finite one. -/
def IsUnitAt (index : Nat) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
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

/-! ### The state loop

`StateTail` is the one recursion shape the lowering reads as a state loop. The
body binds a step at the current state and cases on its outcome: a left state
calls `again` there, and a right result is the answer.

```
fix init (fun s again =>
  bind (step s) (fun r => sumCases r
    | inl s' => force (app again s')
    | inr a  => lift (ret a)))
```

Positions suffice: typing makes the scrutinee the step's
outcome, the applied variable `again` and its argument the next state, and the
returned variable the loop's result. The step needs no separate check that it
never names `again`: `.var` is admitted only at a total type, and `again`'s
type ends in a thunk, which is not total. -/

/-- The continuation of a `StateTail` body: case on the step's outcome, call
`again` at a left state, return a right result, lifted to the loop's grade.
Under the case's binder the
outcome is at 1, the state at 2 and `again` at 3. -/
def StateTail : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .sumCases scrutinee onLeft onRight =>
      IsVarAt 0 scrutinee && (IsResumeAt 3 0 onLeft && IsUnitAt 0 onRight)
  | _, _, _ => false

/-- Whether a phrase is `fail`. -/
def IsFail : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .fail => true
  | _, _, _ => false

@[simp] def StateLayoutAt (state result : Ty) (lowered : Bool) : Bool :=
  lowered &&
    (state.total && (result.total && (!state.bearing && (state == .unit || !result.bearing))))

structure LowerReading where
  lowered : Bool
  lowerable : Bool
  stateLoop : Bool
  stateBody : Bool

def LowerReading.node (lowered : Bool) (lowerable : Bool := lowered) (stateLoop : Bool := false)
    (stateBody : Bool := false) : LowerReading :=
  ⟨lowered, lowerable, stateLoop, stateBody⟩

end RePPL.Choir.Lower.Fragment

namespace RePPL.Choir.Lower.Fragment

/-- The literals with operations and enough room in the exported admission
budget. Count a tensor's type and shape before enumerating any entry. -/
def _root_.RePPL.Ch.Syntax.Core.LiteralForm.lowered {ty : Ch.Syntax.Type.Ty} :
    Ch.Syntax.Core.LiteralForm .top ty → Bool
  | .bool | .nat | .real _ | .atom | .index _ => true
  | .tensor shape (element := element) _ =>
      RePPL.Choir.Dialect.Limits.LiteralCost.fits RePPL.Choir.Dialect.Limits.executing
        (Ch.Syntax.Type.Ty.tensor shape element).literalCost

def _root_.RePPL.Ch.Syntax.Core.Phrase.lowerReadingAlgebra :
    Ch.Syntax.Core.Phrase.Algebra (fun _ _ _ => RePPL.Choir.Lower.Fragment.LowerReading) where
  var := fun {_} {ty} _ => .node ty.total
  unit := fun {_} => .node true
  atomEq := fun {_} _ _ left right => .node (left.lowered && right.lowered)
  indexEq := fun {_} {_} _ _ left right => .node (left.lowered && right.lowered)
  indexArith := fun {_} {_} {_} _ _ _ left right => .node (left.lowered && right.lowered)
  literal := fun {_} {_} form _ => .node form.lowered
  pair := fun {_} {_} {_} _ _ left right => .node (left.lowered && right.lowered)
  projectFirst := fun {_} {left} {right} _ child =>
    .node (left.total && (right.total && child.lowered))
  projectSecond := fun {_} {left} {right} _ child =>
    .node (left.total && (right.total && child.lowered))
  inl := fun {_} {left} {right} _ child => .node (left.total && (right.total && child.lowered))
  inr := fun {_} {left} {right} _ child => .node (left.total && (right.total && child.lowered))
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right =>
    .node (scrutinee.lowered && (left.lowered && right.lowered))
  lam := fun {_} {argument} {result} _ body =>
    .node (argument.total && (result.total && body.lowered))
  app := fun {_} {_} {_} _ _ function value => .node (function.lowered && value.lowered)
  ite := fun {_} {_} _ _ _ condition left right =>
    .node (condition.lowered && (left.lowered && right.lowered))
  nullary := fun {_} {_} _ => .node true
  unary := fun {_} {_} {_} _ _ child => .node child.lowered
  binary := fun {_} {_} {_} {_} _ _ _ left right => .node (left.lowered && right.lowered)
  reduce := fun {_} {_} {_} _ _ _ tensor => .node tensor.lowered
  tabulate := fun {_} {_} {_} _ body => .node body.lowered
  tensorIndex := fun {_} {_} {_} _ _ tensor index => .node (tensor.lowered && index.lowered)
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ lhs rhs => .node (lhs.lowered && rhs.lowered)
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ baseTensor indices updates =>
    .node (baseTensor.lowered && (indices.lowered && updates.lowered))
  roll := fun {_} {children} {fields} {sort} _ child =>
    .node ((Ch.Syntax.Type.Ty.data children fields sort).total && child.lowered)
  unroll := fun {_} {_} {_} {_} {layer} _ _ child => .node (layer.total && child.lowered)
  fold := fun {_} {children} {_} {results} {_} {result} _ _ _ algebra tree =>
    .node (results.length == children.length && (result.total && (algebra.lowered && tree.lowered)))
  argsNil := fun {_} => .node true
  argsCons := fun {_} {_} {_} _ _ first rest => .node (first.lowered && rest.lowered)
  ret := fun {_} {_} _ value => .node value.lowered
  prim := fun {_} _ _ arguments => .node arguments.lowered
  lift := fun {_} {_} _ body => .node false body.lowerable
  bind := fun {_} {_} {_} {_} {_} _ rest source body =>
    .node (source.lowered && body.lowered) (source.lowerable && body.lowerable)
      (stateBody := source.lowerable && RePPL.Choir.Lower.Fragment.StateTail rest)
  score := fun {_} _ _ => .node false
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right =>
    .node (scrutinee.lowered && (left.lowered && right.lowered))
      (scrutinee.lowered && (left.lowerable && right.lowerable))
  superpose := fun {_} {_} {_} _ _ _ => .node false
  mem := fun {_} {_} {_} _ _ _ => .node false
  memRec := fun _ _ _ _ _ _ => .node false
  rankFix := fun _ _ _ _ _ _ _ => .node false
  vmap := fun {_} {_} {_} {_} {_} _ _ values body =>
    .node (values.lowered && body.lowered) (values.lowered && body.lowerable)
  thunk := fun {_} {_} {_} _ _ => .node false
  force := fun {_} {_} {_} _ _ => .node false
  promote := fun {_} {_} _ body => .node false (body.stateLoop || body.lowerable)
  fail := fun {context} {result} =>
    .node false
      (RePPL.Choir.Lower.Fragment.IsFail
        (.fail : Ch.Syntax.Core.Phrase context (.code .sfin result)))
  fix := fun {_} {state} {result} _ _ initial body =>
    .node false
      (stateLoop := RePPL.Choir.Lower.Fragment.StateLayoutAt state result initial.lowered &&
        body.stateBody)
  foldM := fun {_} {element} {state} {_} _ _ _ initial step rows =>
    .node false
      (element.total && (state.total && (initial.lowerable && (step.lowerable && rows.lowered))))
  normalizeTotal := fun {_} {_} _ _ => .node false

def _root_.RePPL.Ch.Syntax.Core.Phrase.lowerReading {context : Ch.Syntax.Core.Ctx}
    {judgment : Ch.Syntax.Core.Judgment} (phrase : Ch.Syntax.Core.Phrase context judgment) :
    RePPL.Choir.Lower.Fragment.LowerReading :=
  Ch.Syntax.Core.Phrase.walk Ch.Syntax.Core.Phrase.lowerReadingAlgebra phrase

run_meta Ch.Syntax.Walk.Step.addFoldUnfolding ``Ch.Syntax.Core.Phrase.lowerReading

/-- The admitted phrases the native lowering has operations for. It refuses
unsupported tensor literals. -/
@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Phrase.lowered {context : Ch.Syntax.Core.Ctx}
    {judgment : Ch.Syntax.Core.Judgment} (phrase : Ch.Syntax.Core.Phrase context judgment) : Bool :=
  (Ch.Syntax.Core.Phrase.lowerReading phrase).lowered

open Lean Meta in
meta def lowerReadingStep (field : Name) (e : Expr) : MetaM Simp.DStep := withDefault do
  let args := e.getAppArgs
  if args.size < 3 then return .continue
  let phrase := args[args.size - 1]!
  unless (← isConstructorApp? (← whnfR phrase)).isSome do return .continue
  let some opened ←
      unfoldDefinition? (mkAppN (mkConst ``Ch.Syntax.Core.Phrase.lowerReading) (args.extract (args.size - 3) args.size))
    | return .continue
  let record ← whnfD opened
  let some index := (getStructureFields (← getEnv) ``RePPL.Choir.Lower.Fragment.LowerReading).idxOf? field
    | return .continue
  let result := (record.getAppArgs[index]!).beta (args.extract 0 (args.size - 3))
  return .visit <| result.replace fun sub => Id.run do
    let .const head _ := sub.getAppFn | return none
    let target := if head == ``RePPL.Choir.Lower.Fragment.LowerReading.lowered then some ``RePPL.Ch.Syntax.Core.Phrase.lowered
      else if head == ``RePPL.Choir.Lower.Fragment.LowerReading.lowerable then some `RePPL.Choir.Lower.Fragment.Lowerable
      else if head == ``RePPL.Choir.Lower.Fragment.LowerReading.stateLoop then some `RePPL.Choir.Lower.Fragment.StateLoop
      else if head == ``RePPL.Choir.Lower.Fragment.LowerReading.stateBody then some `RePPL.Choir.Lower.Fragment.StateBody
      else none
    let some wrapper := target | return none
    let spine := sub.getAppArgs
    if spine.isEmpty then return none
    let child := spine[0]!
    unless child.isAppOf ``Ch.Syntax.Core.Phrase.lowerReading do return none
    some (mkAppN (mkConst wrapper) (spine.extract 1 spine.size ++ child.getAppArgs))

dsimproc [phrase_walk] lowered_step (Ch.Syntax.Core.Phrase.lowered _) := fun e => lowerReadingStep `lowered e

/-- Everything the lowering has an operation for is admitted. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.admitted_of_lowered
    {context : Ch.Syntax.Core.Ctx} {judgment : Ch.Syntax.Core.Judgment}
    (phrase : Ch.Syntax.Core.Phrase context judgment) (lowered : phrase.lowered = true) :
    phrase.admitted = true := by
  induction phrase <;> simp_all [phrase_walk, Ch.Syntax.Core.Phrase.admitted]

/-- Renaming keeps every node, so it preserves lowering. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.lowered_rename
    {source : Ch.Syntax.Core.Ctx} {judgment : Ch.Syntax.Core.Judgment}
    (phrase : Ch.Syntax.Core.Phrase source judgment) {target : Ch.Syntax.Core.Ctx}
    (contextMap : Ch.Syntax.Binding.Renaming source target) :
    (phrase.rename contextMap).lowered = phrase.lowered := by
  induction phrase generalizing target <;> simp_all only [phrase_walk]

/-- A threshold flip lowers: it draws one uniform and compares it. -/
theorem _root_.RePPL.Ch.Syntax.Core.Code.flip_lowered (context : Ch.Syntax.Core.Ctx)
    (threshold : Ch.Syntax.Type.Domain.RatIn .unitInterval) :
    (Ch.Syntax.Core.Code.flip (context := context) threshold).lowered = true :=
  rfl

end RePPL.Choir.Lower.Fragment

namespace RePPL.Choir.Lower.Fragment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Walk.Field RePPL.Ch.Syntax.Walk.Step RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type

/-- Lowering evidence: the phrase is admitted, and Choir has an operation for
every node of it. -/
abbrev Native {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  phrase.lowered = true

/-- Lowering evidence is evaluation evidence. -/
@[trust_claim] theorem Native.pure {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (native : Native phrase) : Pure phrase :=
  phrase.admitted_of_lowered native

/-! ### The realizer certificate

A promoted code lowers with or without a realizer certificate, and a run that
reaches its `fail` refuses with domain. The certificate is what guarantees that
no run refuses: every `fail` its lowering reaches is the failing arm of a cast
that never fails when every draw lies on the grid
`G = {k · 2⁻⁵³ : 0 ≤ k < 2⁵³}` and the arithmetic is binary64. The certificate
is a recognizer. Each cast it admits names its `CastRule`, and each rule's float
lemma (`RePPL.Choir.Binary64`) is the proof that the rule's cast succeeds
on the grid. A cast it does not recognize is not certified. -/

/-- The casts the certificate admits. -/
inductive CastRule where
  /-- `asPositive (1 - toReal u)` at a grid draw `u`. -/
  | oneSubGrid
  /-- `asNonzero (toReal u - c)` at a grid draw `u` and a binary64 `c` off the
  grid. -/
  | offGrid (offset : Rat)
  deriving DecidableEq, Repr

/-- Whether `value` is `m · 2⁻ᵉ` with `|m| ≤ 2⁵³` and `e ≤ 1074`, and so a
binary64 number. -/
def Dyadic53 (value : Rat) : Bool :=
  value.den == 2 ^ value.den.log2 &&
    decide (value.den.log2 ≤ 1074) &&
    decide (value.num.natAbs ≤ 2 ^ 53)

/-- Whether `value` is a grid point `k · 2⁻⁵³` with `0 ≤ k < 2⁵³`. -/
def OnGrid (value : Rat) : Bool :=
  decide (0 ≤ value) && decide (value < 1) && (value * 2 ^ 53).den == 1

/-- A de Bruijn variable's index, or none for any other phrase. -/
def varAt? : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Option Nat
  | _, _, .var bound => some (varIndex bound)
  | _, _, _ => none

def IsSub {left right result : Ty} (op : BinaryOp left right result) : Bool :=
  if same : left = .real .all ∧ right = .real .all ∧ result = .real .all then by
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact decide (op = .sub)
  else false

def IsLog {argument result : Ty} (op : UnaryOp argument result) : Bool :=
  if same : argument = .real .positive ∧ result = .real .all then by
    obtain ⟨rfl, rfl⟩ := same
    exact decide (op = .log)
  else false

def ClassifiesAs (domain : Domain) {argument result : Ty} (op : UnaryOp argument result) : Bool :=
  if same : argument = .real .all ∧ result = .sum .unit (.real domain) then by
    obtain ⟨rfl, rfl⟩ := same
    exact decide (op = .classify domain)
  else false

/-- A real literal's value, or none for any other phrase. -/
def realLiteralAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Option Rat) :=
  { probeAlgebra none with
    literal := by
      intro context ty form value
      cases form with
      | real domain => exact if domain = .all then some value.val else none
      | _ => exact none }

def realLiteral? {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Option Rat :=
  Phrase.walkLazy realLiteralAlgebra phrase

theorem realLiteral?_real {context : Ctx} (domain : Domain) (value : RatIn domain) :
    realLiteral? (Phrase.literal (context := context) (.real domain) value) =
      (if domain = .all then some value.val else none) :=
  rfl

/-- Whether `phrase` is `toReal u` at a variable `draws` marks as a grid draw. -/
def gridRealAlgebra (draws : List Bool) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    unary := by
      intro context argument result op child reading
      cases op with
      | @widen source target le =>
          exact decide (source = .unitInterval) &&
            decide (target = .all) &&
            (varAt? child).any (draws.getD · false)
      | _ => exact false }

def IsGridReal (draws : List Bool) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (gridRealAlgebra draws) phrase

/-- Whether `phrase` is `1 - toReal u` at a grid draw `u`. -/
def OneSubGridAlgebra (draws : List Bool) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := fun op first second _ _ =>
      IsSub op && realLiteral? first == some 1 && IsGridReal draws second }

def OneSubGrid (draws : List Bool) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (OneSubGridAlgebra draws) phrase

/-- The offset `c` when `phrase` is `toReal u - c` at a grid draw `u` and `c` is
a binary64 number off the grid. -/
def offGridAlgebra (draws : List Bool) : Phrase.LazyAlgebra (fun _ _ _ => Option Rat) :=
  { probeAlgebra none with
    binary := fun op drawn offset _ _ =>
      match realLiteral? offset with
      | some value =>
          if IsSub op && IsGridReal draws drawn && Dyadic53 value && !OnGrid value then some value
          else none
      | none => none }

def offGrid? (draws : List Bool) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Option Rat :=
  Phrase.walkLazy (offGridAlgebra draws) phrase

theorem offGrid?_binary (draws : List Bool) {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (drawn : Val context left) (offset : Val context right) :
    offGrid? draws (.binary op drawn offset) =
      (match realLiteral? offset with
      | some value =>
          if IsSub op && IsGridReal draws drawn && Dyadic53 value && !OnGrid value then some value
          else none
      | none => none) :=
  rfl

/-- The rule that admits a cast of `classified`, if one does. -/
def castRuleAlgebra (draws : List Bool) : Phrase.LazyAlgebra (fun _ _ _ => Option CastRule) :=
  { probeAlgebra none with
    unary := fun op argument _ =>
      if ClassifiesAs .positive op then if OneSubGrid draws argument then some .oneSubGrid else none
      else if ClassifiesAs .nonzero op then (offGrid? draws argument).map .offGrid
      else none }

def castRule? (draws : List Bool) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Option CastRule :=
  Phrase.walkLazy (castRuleAlgebra draws) phrase

theorem castRule?_unary (draws : List Bool) {context : Ctx} {argument result : Ty}
    (op : UnaryOp argument result) (value : Val context argument) :
    castRule? draws (.unary op value) =
      (if ClassifiesAs .positive op then if OneSubGrid draws value then some .oneSubGrid else none
      else if ClassifiesAs .nonzero op then (offGrid? draws value).map .offGrid
      else none) :=
  rfl

/-- Whether a phrase is a `fix`: a promoted `fix` lowers as a state loop, and
any other promoted code lowers as itself. -/
def IsFix : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .fix _ _ => true
  | _, _, _ => false

/-- Whether a phrase is one uniform draw. -/
def IsUniformDraw : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .prim .uniform _ => true
  | _, _, _ => false

/-- Whether a phrase is one uniform draw, lifted to `sfin`. -/
def IsLiftedDraw : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .lift inner => IsUniformDraw inner
  | _, _, _ => false

/-- Whether a bind's source draws one uniform, which ranges over the grid. -/
def DrawsGrid {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  IsUniformDraw phrase || IsLiftedDraw phrase

namespace PolarCertificate

def AllReal (left right result : Domain) : Bool :=
  decide (left = .all) && decide (right = .all) && decide (result = .all)

/-- The radius certificate checks one constructor at a time, preserving typed
source binders while recognizing the complete enclosing arithmetic spine. -/
def intervalRealAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    unary := by
      intro context argument result op value reading
      cases op with
      | @widen source target le =>
          exact decide (source = .unitInterval) && decide (target = .all) && IsVarAt index value
      | _ => exact false }

def intervalRealAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (intervalRealAtAlgebra index) phrase

theorem intervalRealAt_widen (index : Nat) {context : Ctx} {source target : Domain}
    (le : source ≤ target) (value : Val context (.real source)) :
    intervalRealAt index (.unary (.widen le) value) =
      (decide (source = .unitInterval) && decide (target = .all) && IsVarAt index value) :=
  rfl

def returnedRealHeadAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with ret := fun value _ => intervalRealAt 0 value }

def returnedRealHead {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Bool :=
  Phrase.walkLazy (returnedRealHeadAlgebra) phrase

theorem returnedRealHead_ret {context : Ctx} {result : Ty} (value : Val context result) :
    returnedRealHead (.ret value) = (intervalRealAt 0 value) :=
  rfl

/-- Both uniforms are actual source draws; no caller supplies a grid fact. -/
def drawReal : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => IsUniformDraw source && returnedRealHead body
  | _, _, _ => false

def doubledAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := by
      intro context leftTy rightTy resultTy op first second readFirst readSecond
      cases op with
      | @mul left right result row =>
          exact AllReal left right result && realLiteral? first == some 2 && IsVarAt index second
      | _ => exact false }

def doubledAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (doubledAtAlgebra index) phrase

theorem doubledAt_mul (index : Nat) {context : Ctx} {left right result : Domain}
    (row : Domain.mulRow left right = some result) (first : Val context (.real left))
    (second : Val context (.real right)) :
    doubledAt index (.binary (.mul row) first second) =
      (AllReal left right result && realLiteral? first == some 2 && IsVarAt index second) :=
  rfl

def centeredAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := fun op first second _ _ =>
      IsSub op && doubledAt index first && realLiteral? second == some 1 }

def centeredAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (centeredAtAlgebra index) phrase

theorem centeredAt_binary (index : Nat) {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (first : Val context left) (second : Val context right) :
    centeredAt index (.binary op first second) =
      (IsSub op && doubledAt index first && realLiteral? second == some 1) :=
  rfl

def centeredReturnAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with ret := fun value _ => centeredAt 1 value }

def centeredReturn {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Bool :=
  Phrase.walkLazy (centeredReturnAlgebra) phrase

theorem centeredReturn_ret {context : Ctx} {result : Ty} (value : Val context result) :
    centeredReturn (.ret value) = (centeredAt 1 value) :=
  rfl

def squaredAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := by
      intro context leftTy rightTy resultTy op first second readFirst readSecond
      cases op with
      | @mul left right result row =>
          exact AllReal left right result && IsVarAt index first && IsVarAt index second
      | _ => exact false }

def squaredAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (squaredAtAlgebra index) phrase

theorem squaredAt_mul (index : Nat) {context : Ctx} {left right result : Domain}
    (row : Domain.mulRow left right = some result) (first : Val context (.real left))
    (second : Val context (.real right)) :
    squaredAt index (.binary (.mul row) first second) =
      (AllReal left right result && IsVarAt index first && IsVarAt index second) :=
  rfl

/-- The two squares read exactly the freshly centered x and y locals. -/
def squaredRadiusAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := by
      intro context leftTy rightTy resultTy op first second readFirst readSecond
      cases op with
      | @add left right result row =>
          exact AllReal left right result && squaredAt 1 first && squaredAt 0 second
      | _ => exact false }

def squaredRadius {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (squaredRadiusAlgebra) phrase

theorem squaredRadius_add {context : Ctx} {left right result : Domain}
    (row : Domain.addRow left right = some result) (first : Val context (.real left))
    (second : Val context (.real right)) :
    squaredRadius (.binary (.add row) first second) =
      (AllReal left right result && squaredAt 1 first && squaredAt 0 second) :=
  rfl

def radiusReturnAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with ret := fun value _ => squaredRadius value }

def radiusReturn {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (radiusReturnAlgebra) phrase

theorem radiusReturn_ret {context : Ctx} {result : Ty} (value : Val context result) :
    radiusReturn (.ret value) = (squaredRadius value) :=
  rfl

def logAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with unary := fun op value _ => IsLog op && IsVarAt index value }

def logAt (index : Nat) {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Bool :=
  Phrase.walkLazy (logAtAlgebra index) phrase

theorem logAt_unary (index : Nat) {context : Ctx} {argument result : Ty}
    (op : UnaryOp argument result) (value : Val context argument) :
    logAt index (.unary op value) = (IsLog op && IsVarAt index value) :=
  rfl

def negativeLogAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := by
      intro context leftTy rightTy resultTy op first second readFirst readSecond
      cases op with
      | @mul left right result row =>
          exact AllReal left right result && realLiteral? first == some (-2) && logAt index second
      | _ => exact false }

def negativeLogAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (negativeLogAtAlgebra index) phrase

theorem negativeLogAt_mul (index : Nat) {context : Ctx} {left right result : Domain}
    (row : Domain.mulRow left right = some result) (first : Val context (.real left))
    (second : Val context (.real right)) :
    negativeLogAt index (.binary (.mul row) first second) =
      (AllReal left right result && realLiteral? first == some (-2) && logAt index second) :=
  rfl

def nonzeroAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    unary := by
      intro context argument result op radius reading
      cases op with
      | @widen source target le =>
          exact decide (source = .positive) && decide (target = .nonzero) && IsVarAt index radius
      | _ => exact false }

def nonzeroAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (nonzeroAtAlgebra index) phrase

theorem nonzeroAt_widen (index : Nat) {context : Ctx} {source target : Domain}
    (le : source ≤ target) (radius : Val context (.real source)) :
    nonzeroAt index (.unary (.widen le) radius) =
      (decide (source = .positive) && decide (target = .nonzero) && IsVarAt index radius) :=
  rfl

/-- Numerator and denominator read the same positive radius payload. -/
def factorAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := by
      intro context leftTy rightTy resultTy op first second readFirst readSecond
      cases op with
      | @div left right result row =>
          exact decide (left = .all) &&
            decide (right = .nonzero) &&
            decide (result = .all) &&
            negativeLogAt index first &&
            nonzeroAt index second
      | _ => exact false }

def factorAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (factorAtAlgebra index) phrase

theorem factorAt_div (index : Nat) {context : Ctx} {left right result : Domain}
    (row : Domain.divRow left right = some result) (first : Val context (.real left))
    (second : Val context (.real right)) :
    factorAt index (.binary (.div row) first second) =
      (decide (left = .all) &&
        decide (right = .nonzero) &&
        decide (result = .all) &&
        negativeLogAt index first &&
        nonzeroAt index second) :=
  rfl

def lifted : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .lift _ => true
  | _, _, _ => false

def returnedHead : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret value => IsVarAt 0 value
  | _, _, _ => false

def returnedCast : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .lift body => returnedHead body
  | _, _, _ => false

def positiveFactorAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    unary := fun op value _ => ClassifiesAs .positive op && factorAt 1 value }

def positiveFactor {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Bool :=
  Phrase.walkLazy (positiveFactorAlgebra) phrase

theorem positiveFactor_unary {context : Ctx} {argument result : Ty} (op : UnaryOp argument result)
    (value : Val context argument) :
    positiveFactor (.unary op value) = (ClassifiesAs .positive op && factorAt 1 value) :=
  rfl

/-- The only exposed failure is this certified positive factor classifier. -/
def scaleCast : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .sumCases classified rejected accepted =>
      positiveFactor classified && IsFail rejected && returnedCast accepted
  | _, _, _ => false

def inside : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind cast continuation => scaleCast cast && lifted continuation
  | _, _, _ => false

def positiveRealAtAlgebra (index : Nat) : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    unary := by
      intro context argument result op radius reading
      cases op with
      | @widen source target le =>
          exact decide (source = .positive) && decide (target = .all) && IsVarAt index radius
      | _ => exact false }

def positiveRealAt (index : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (positiveRealAtAlgebra index) phrase

theorem positiveRealAt_widen (index : Nat) {context : Ctx} {source target : Domain}
    (le : source ≤ target) (radius : Val context (.real source)) :
    positiveRealAt index (.unary (.widen le) radius) =
      (decide (source = .positive) && decide (target = .all) && IsVarAt index radius) :=
  rfl

def radiusLtOneAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    binary := by
      intro context left right result op radius one readRadius readOne
      cases op with
      | lt domain =>
          exact decide (domain = .all) && positiveRealAt 0 radius && realLiteral? one == some 1
      | _ => exact false }

def radiusLtOne {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy radiusLtOneAlgebra phrase

theorem radiusLtOne_lt {context : Ctx} (domain : Domain) (radius one : Val context (.real domain)) :
    radiusLtOne (.binary (.lt domain) radius one) =
      (decide (domain = .all) && positiveRealAt 0 radius && realLiteral? one == some 1) :=
  rfl

def unitValue : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .unit => true
  | _, _, _ => false

def unitLeft : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .inl value => unitValue value
  | _, _, _ => false

def unitRight : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .inr value => unitValue value
  | _, _, _ => false

/-- Right is the TRUE branch of the strict same-radius upper guard. -/
def belowOne : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ite guard accepted rejected =>
      radiusLtOne guard && unitRight accepted && unitLeft rejected
  | _, _, _ => false

def radial : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .sumCases guard rejected accepted => belowOne guard && lifted rejected && inside accepted
  | _, _, _ => false

def positiveHeadAlgebra : Phrase.LazyAlgebra (fun _ _ _ => Bool) :=
  { probeAlgebra false with
    unary := fun op value _ => ClassifiesAs .positive op && IsVarAt 0 value }

def positiveHead {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  Phrase.walkLazy (positiveHeadAlgebra) phrase

theorem positiveHead_unary {context : Ctx} {argument result : Ty} (op : UnaryOp argument result)
    (value : Val context argument) :
    positiveHead (.unary op value) = (ClassifiesAs .positive op && IsVarAt 0 value) :=
  rfl

/-- The outer successful classifier binds the computed squared radius. -/
def classified : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .sumCases radius rejected accepted =>
      positiveHead radius && lifted rejected && radial accepted
  | _, _, _ => false

def afterY : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => radiusReturn source && classified body
  | _, _, _ => false

def afterX : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => centeredReturn source && afterY body
  | _, _, _ => false

def afterSecond : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => centeredReturn source && afterX body
  | _, _, _ => false

def afterFirst : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => drawReal source && afterSecond body
  | _, _, _ => false

/-- Complete local provenance, independent of the caller's context facts. -/
def check : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => drawReal source && afterFirst body
  | _, _, _ => false

end PolarCertificate

def realizedAlgebra : Phrase.Algebra (fun _ _ _ => List Bool → Bool) where
  var := fun {_} {_} _ => (fun _ => true)
  unit := fun {_} => (fun _ => true)
  atomEq := fun {_} _ _ _ _ => (fun _ => true)
  indexEq := fun {_} {_} _ _ _ _ => (fun _ => true)
  indexArith := fun {_} {_} {_} _ _ _ _ _ => (fun _ => true)
  literal := fun {_} {_} _ _ => (fun _ => true)
  pair := fun {_} {_} {_} _ _ _ _ => (fun _ => true)
  projectFirst := fun {_} {_} {_} _ _ => (fun _ => true)
  projectSecond := fun {_} {_} {_} _ _ => (fun _ => true)
  inl := fun {_} {_} {_} _ _ => (fun _ => true)
  inr := fun {_} {_} {_} _ _ => (fun _ => true)
  valueSumCases := fun {_} {_} {_} {_} _ _ _ _ _ _ => (fun _ => true)
  lam := fun {_} {_} {_} _ _ => (fun _ => true)
  app := fun {_} {_} {_} _ _ _ _ => (fun _ => true)
  ite := fun {_} {_} _ _ _ _ _ _ => (fun _ => true)
  nullary := fun {_} {_} _ => (fun _ => true)
  unary := fun {_} {_} {_} _ _ _ => (fun _ => true)
  binary := fun {_} {_} {_} {_} _ _ _ _ _ => (fun _ => true)
  reduce := fun {_} {_} {_} _ _ _ _ => (fun _ => true)
  tabulate := fun {_} {_} {_} _ _ => (fun _ => true)
  tensorIndex := fun {_} {_} {_} _ _ _ _ => (fun _ => true)
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ _ => (fun _ => true)
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ _ _ _ => (fun _ => true)
  argsNil := fun {_} => (fun _ => true)
  argsCons := fun {_} {_} {_} _ _ _ _ => (fun _ => true)
  ret := fun {_} {_} _ _ => (fun _ => true)
  prim := fun {_} _ _ _ => (fun _ => true)
  lift := fun {_} {_} _ _ => (fun _ => true)
  bind := fun {_} {_} {_} {_} {_} source body sourceReady bodyReady =>
    fun draws =>
      PolarCertificate.check (.bind source body) ||
        (sourceReady draws && bodyReady (DrawsGrid source :: draws))
  score := fun {_} _ _ => (fun _ => true)
  sumCases := fun {_} {_} {_} {_} {_} scrutinee onLeft _ _ leftReady rightReady =>
    fun draws =>
      (IsFail onLeft && (castRule? draws scrutinee).isSome || leftReady (false :: draws)) &&
        rightReady (false :: draws)
  superpose := fun {_} {_} {_} _ _ _ => (fun _ => true)
  mem := fun {_} {_} {_} _ _ _ => (fun _ => true)
  memRec := fun _ _ _ _ _ _ => (fun _ => true)
  rankFix := fun _ _ _ _ _ _ _ => (fun _ => true)
  vmap := fun {_} {_} {_} {_} {_} _ _ _ body => fun draws => body (false :: draws)
  thunk := fun {_} {_} {_} _ _ => (fun _ => true)
  force := fun {_} {_} {_} _ _ => (fun _ => true)
  promote := fun {_} {_} _ _ => (fun _ => true)
  fail := fun {_} {_} => fun _ => false
  fix := fun {_} {_} {_} _ _ _ body => fun draws => body (false :: false :: draws)
  foldM := fun {_} {_} {_} {_} _ _ _ initial step _ =>
    fun draws => initial draws && step (false :: false :: draws)
  normalizeTotal := fun {_} {_} _ _ => (fun _ => true)
  roll := fun {_} {_} {_} {_} _ _ => (fun _ => true)
  unroll := fun {_} {_} {_} {_} {_} _ _ _ => (fun _ => true)
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ _ _ => (fun _ => true)

def realizedStep {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (draws : List Bool) : Bool :=
  Phrase.walk realizedAlgebra phrase draws

run_meta addFoldUnfolding ``realizedStep

/-- Every `fail` on the `sfin` spine of a promoted code is the left arm of a
case whose scrutinee a `CastRule` admits. `draws` marks the variables bound to
grid draws, newest first. The spine is what `Lowerable` walks at `sfin`: a bind,
a case, a map and a state loop's `fix`. A lifted code is a probability code, and
the only `fail` under it is under a `promote` that `Lowerable` certifies at its
own position. The complete contextual polar spine is additionally certified by
`PolarCertificate.check`: its actual grid-draw, source arithmetic and same-radius
TRUE-branch identity are proved in `Law.Polar` under explicit primitive rounding
support. This does not assert universal native/CORE-MATH correspondence.
`Lowerable` independently checks the probability children of that spine. -/
def Realized (draws : List Bool) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  realizedStep phrase draws

open Lean Meta in
dsimproc [phrase_walk] realized_step (Realized _ _) := fun e => withDefault do
  let args := e.getAppArgs
  unless (← isConstructorApp? (← whnfR args[3]!)).isSome do return .continue
  let some stepped ← unfoldDefinition? (mkApp4 (mkConst ``realizedStep) args[1]! args[2]! args[3]! args[0]!)
    | return .continue
  return .visit <| stepped.headBeta.replace fun sub => Id.run do
    unless sub.isAppOf ``realizedStep && sub.getAppNumArgs == 4 do return none
    let spine := sub.getAppArgs
    some (mkApp4 (mkConst ``Realized) spine[3]! spine[0]! spine[1]! spine[2]!)

/-- The native state/result layout checks, shared by lowering and source
inlining. These checks do not require the step itself to lower. -/
@[simp] def StateLayout {context : Ctx} {state result : Ty} (init : Val context state) : Bool :=
  StateLayoutAt state result init.lowered

/-- The phrases the lowering accepts: `lowered`, the guarded loop at every
code position, `foldM`, a lifted lowerable code, `fail`, and a promoted code
that is a state loop whose body is `StateTail` or is itself lowerable. A `fail`
lowers by `IsFail`, the rule the region rewrite's leaf check shares. A run that
reaches a `fail` refuses with domain, and `Realized` certifies that none does. A
loop may occur inside another loop's step. A `foldM` lowers at either grade with
a lowerable initial code and step, a lowered list, and total element and state
types, so a step may hold loops and folds of its own.

The fold enters here and not through `lowered`, as the loop does: `lowered`
stays inside `admitted`, which refuses `foldM`. -/
def Lowerable {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  (Phrase.lowerReading phrase).lowerable

/-- A promoted state loop's `fix`: a lowered initial state of a total state
the native loop can carry, a total result, and a `StateBody`. A state whose
value holds a store, or a result that does over a state that is not unit, is
refused. It reads the `fix` at any judgment, and `StateBody` its `bind`: the
`fix` body's grade is the constant `sfin`, which a `bind`'s joined grade
cannot be matched against. -/
def StateLoop {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  (Phrase.lowerReading phrase).stateLoop

/-- A state loop's body: a lowerable step bound into `StateTail`. -/
def StateBody {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  (Phrase.lowerReading phrase).stateBody

run_meta (addFieldUnfolding ``Phrase.lowerReading
  #[``Phrase.lowered, ``Lowerable, ``StateLoop, ``StateBody])

dsimproc [phrase_walk] lowerable_step (Lowerable _) := fun e => lowerReadingStep `lowerable e
dsimproc [phrase_walk] stateLoop_step (StateLoop _) := fun e => lowerReadingStep `stateLoop e
dsimproc [phrase_walk] stateBody_step (StateBody _) := fun e => lowerReadingStep `stateBody e
/-- A lifted renaming moves every other variable one past where `rename`
sends it. -/
theorem varIndex_lift_tail {source target : Ctx} {bound ty : Ty} (rename : Renaming source target)
    (inner : Var source ty) :
    varIndex (Renaming.lift (bound := bound) rename (.tail inner)) = varIndex (rename inner) + 1 :=
  rfl

/-- The renaming keeps every variable below `limit` where it is, and sends
nothing else below `limit`. -/
def FixesBelow {source target : Ctx} (limit : Nat) (rename : Renaming source target) : Prop :=
  ∀ {ty : Ty} (bound : Var source ty),
    (varIndex bound < limit ∨ varIndex (rename bound) < limit) →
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
      simp only [phrase_walk, IsVarAt]
      by_cases here : varIndex bound = index
      · have kept : varIndex (rename bound) = varIndex bound := fixes bound (by dsimp only; omega)
        rw [kept]
      · by_cases there : varIndex (rename bound) = index
        · have kept : varIndex (rename bound) = varIndex bound := fixes bound (by dsimp only; omega)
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
  | ret value => simp only [phrase_walk, IsRetAt, isVarAt_rename fixes]
  | _ => rfl

theorem isUnitAt_rename {source target : Ctx} {judgment : Judgment} {index : Nat}
    {rename : Renaming source target} (fixes : FixesBelow (index + 1) rename)
    (phrase : Phrase source judgment) :
    IsUnitAt index (phrase.rename rename) = IsUnitAt index phrase := by
  cases phrase with
  | ret value => simp only [phrase_walk, IsUnitAt, isVarAt_rename fixes]
  | lift body => simp only [phrase_walk, IsUnitAt, isRetAt_rename fixes]
  | _ => rfl

theorem isResumeAt_rename {source target : Ctx} {judgment : Judgment} {continuation state : Nat}
    {rename : Renaming source target} (fixesContinuation : FixesBelow (continuation + 1) rename)
    (fixesState : FixesBelow (state + 1) rename) (phrase : Phrase source judgment) :
    IsResumeAt continuation state (phrase.rename rename) =
      IsResumeAt continuation state phrase := by
  cases phrase with
  | force value =>
      cases value with
      | app applied argument =>
          simp only [phrase_walk, IsResumeAt, IsAppAt, isVarAt_rename fixesContinuation,
            isVarAt_rename fixesState]
      | _ => rfl
  | _ => rfl

/-- Renaming below a state loop's binders and the case's keeps the outcome,
the next state and `again` where `StateTail` reads them. -/
theorem stateTail_rename {source target : Ctx} {first second third : Ty} {judgment : Judgment}
    (rename : Renaming source target)
    (phrase : Phrase (first :: second :: third :: source) judgment) :
    StateTail (phrase.rename (Renaming.lift (Renaming.lift (Renaming.lift rename)))) =
      StateTail phrase := by
  have fixes : FixesBelow 3
      (Renaming.lift (bound := first)
        (Renaming.lift (bound := second) (Renaming.lift (bound := third) rename))) :=
    fixesBelow_lift (fixesBelow_lift (fixesBelow_lift (fixesBelow_zero rename)))
  cases phrase with
  | @sumCases _ left right _ _ scrutinee onLeft onRight =>
      have underLeft : FixesBelow 4
          (Renaming.lift (bound := left)
            (Renaming.lift (bound := first)
              (Renaming.lift (bound := second) (Renaming.lift (bound := third) rename)))) :=
        fixesBelow_lift fixes
      have underRight : FixesBelow 4
          (Renaming.lift (bound := right)
            (Renaming.lift (bound := first)
              (Renaming.lift (bound := second) (Renaming.lift (bound := third) rename)))) :=
        fixesBelow_lift fixes
      simp only [phrase_walk, StateTail,
        isVarAt_rename (index := 0) (fixesBelow_mono (by omega) fixes),
        isResumeAt_rename (continuation := 3) (state := 0) underLeft
          (fixesBelow_mono (by omega) underLeft),
        isUnitAt_rename (index := 0) (fixesBelow_mono (by omega) underRight)]
  | _ => rfl

/-- Renaming keeps whether the phrase lowers. -/
abbrev LowerableRenames {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    Prop :=
  ∀ {target : Ctx} (rename : Renaming source target),
    Lowerable (phrase.rename rename) = Lowerable phrase

theorem bind_of_ctorIdx {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (head : phrase.ctorIdx = 28) :
    ∃ (first result : Ty) (left right : Grade) (source : Phrase context (.code left first))
      (continuation : Phrase (first :: context) (.code right result)),
      judgment = .code (left.join right) result ∧ phrase ≍ Phrase.bind source continuation := by
  cases phrase with
  | bind source continuation => exact ⟨_, _, _, _, source, continuation, rfl, .rfl⟩
  | _ => nomatch head

theorem fix_of_ctorIdx {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (head : phrase.ctorIdx = 38) :
    ∃ (state result : Ty) (init : Phrase context (.val state))
      (body : Phrase (state :: .arrow state (.thunk .sfin result) :: context)
        (.code .sfin result)),
      judgment = .code .sfin result ∧ phrase ≍ Phrase.fix init body := by
  cases phrase with
  | fix init body => exact ⟨_, _, init, body, rfl, .rfl⟩
  | _ => nomatch head

theorem stateBody_of_ctorIdx {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (head : phrase.ctorIdx ≠ 28) : StateBody phrase = false := by
  cases phrase with
  | bind => exact absurd rfl head
  | _ => rfl

theorem stateLoop_of_ctorIdx {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (head : phrase.ctorIdx ≠ 38) : StateLoop phrase = false := by
  cases phrase with
  | fix => exact absurd rfl head
  | _ => rfl

theorem stateBody_rename {source target : Ctx} {first second : Ty} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase (first :: second :: source) judgment)
    (step : WithSource (fun _ _ phrase => LowerableRenames phrase) phrase) :
    StateBody (phrase.rename (Renaming.lift (Renaming.lift rename))) = StateBody phrase := by
  by_cases head : phrase.ctorIdx = 28
  · obtain ⟨_, _, _, _, source, continuation, rfl, same⟩ := bind_of_ctorIdx head
    obtain rfl := eq_of_heq same
    have step : LowerableRenames source := step
    show (Lowerable (source.rename _) && StateTail (continuation.rename _)) =
      (Lowerable source && StateTail continuation)
    simp only [step, stateTail_rename]
  · rw [stateBody_of_ctorIdx head, stateBody_of_ctorIdx (by rwa [Phrase.ctorIdx_rename])]

theorem stateLoop_rename {source target : Ctx} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase source judgment)
    (step : WithSource (fun _ _ phrase => LowerableRenames phrase) phrase) :
    StateLoop (phrase.rename rename) = StateLoop phrase := by
  by_cases head : phrase.ctorIdx = 38
  · obtain ⟨_, _, init, body, rfl, same⟩ := fix_of_ctorIdx head
    obtain rfl := eq_of_heq same
    have step : LowerableRenames init ∧ WithSource _ body := step
    show (StateLayout (init.rename _) && StateBody (body.rename _)) =
      (StateLayout init && StateBody body)
    simp only [StateLayout, StateLayoutAt, Phrase.lowered_rename,
      stateBody_rename rename body step.2]
  · rw [stateLoop_of_ctorIdx head, stateLoop_of_ctorIdx (by rwa [Phrase.ctorIdx_rename])]

/-- Renaming keeps every node and every loop's shape, so it preserves
`Lowerable`. -/
@[trust_claim] theorem lowerable_rename {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target),
      Lowerable (phrase.rename rename) = Lowerable phrase := by
  induction phrase using Phrase.loop_induction with
  | bind _ _ sourceIH bodyIH _ =>
      intro target rename
      simp only [phrase_walk, sourceIH, bodyIH]
  | sumCases _ _ _ _ leftIH rightIH =>
      intro target rename
      simp only [phrase_walk, Phrase.lowered_rename, leftIH, rightIH]
  | vmap _ _ _ bodyIH =>
      intro target rename
      simp only [phrase_walk, Phrase.lowered_rename, bodyIH]
  | foldM _ _ _ initialIH stepIH _ =>
      intro target rename
      simp only [phrase_walk, Phrase.lowered_rename, initialIH, stepIH]
  | promote code codeIH step =>
      intro target rename
      simp only [phrase_walk, stateLoop_rename rename code step, codeIH]
  | lift code codeIH =>
      intro target rename
      simp only [phrase_walk, codeIH]
  | fail => intro target rename; rfl
  | _ =>
      intro target rename
      simp [phrase_walk, Phrase.lowered_rename]

/-- What a promoted code lowers as: a state loop's `fix`, or a lowerable code
that is not a `fix`, since `Lowerable` refuses a bare `fix`. It reads the code at
any judgment, because a `bind` cannot be matched against the constant `sfin`. -/
theorem promoted_cases {context : Ctx} {judgment : Judgment} (code : Phrase context judgment)
    (lowers : (StateLoop code || Lowerable code) = true) :
    IsFix code = true ∧ StateLoop code = true ∨ IsFix code = false ∧ Lowerable code = true := by
  cases code with
  | fix init body => exact Or.inl ⟨rfl, by simpa [phrase_walk] using lowers⟩
  | _ => exact Or.inr ⟨rfl, lowers⟩

/-- A lowerable promoted code is a state loop's `fix` or a lowerable code that
is not a `fix`. -/
theorem lowerable_promote {context : Ctx} {result : Ty} {code : Code context .sfin result}
    (lowerable : Lowerable (Phrase.promote code) = true) :
    IsFix code = true ∧ StateLoop code = true ∨ IsFix code = false ∧ Lowerable code = true :=
  promoted_cases code lowerable

/-- Everything lowered lowers. -/
@[trust_claim] theorem lowerable_of_lowered {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    Lowerable phrase = true := by
  induction phrase with
  | bind _ _ sourceIH bodyIH =>
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      simp [phrase_walk, sourceIH lowered.1, bodyIH lowered.2]
  | sumCases _ _ _ _ leftIH rightIH =>
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      simp [phrase_walk, lowered.1, leftIH lowered.2.1, rightIH lowered.2.2]
  | vmap _ _ _ bodyIH =>
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      simp [phrase_walk, lowered.1, bodyIH lowered.2]
  | force _ _ => simp [phrase_walk] at lowered
  | foldM _ _ _ _ _ _ => simp [phrase_walk] at lowered
  | promote _ _ => simp [phrase_walk] at lowered
  | lift _ _ => simp [phrase_walk] at lowered
  | fail => simp [phrase_walk] at lowered
  | _ => exact lowered

/-! ### Reading an accepted head

A recognizer that accepts a phrase names its head constructor, so an importer
refutes every other head by the tag literal's mismatch and reads the accepted
arm by reduction, without generating the recognizer's equations. -/

theorem stateBody_ctorIdx {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (body : StateBody phrase = true) : phrase.ctorIdx = 28 := by
  by_cases head : phrase.ctorIdx = 28
  · exact head
  · rw [stateBody_of_ctorIdx head] at body; cases body

theorem stateLoop_ctorIdx {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (loop : StateLoop phrase = true) : phrase.ctorIdx = 38 := by
  by_cases head : phrase.ctorIdx = 38
  · exact head
  · rw [stateLoop_of_ctorIdx head] at loop; cases loop

/-- What a lowerable `foldM` carries: a lowerable initial code and step, a
lowered list, and total element and state types. -/
theorem lowerable_foldM {context : Ctx} {element state : Ty} {grade : Grade}
    {initial : Code context grade state} {step : Code (element :: state :: context) grade state}
    {rows : Val context (.list element)}
    (lowerable : Lowerable (Phrase.foldM initial step rows) = true) :
    element.total = true ∧ state.total = true ∧ Lowerable initial = true ∧
      Lowerable step = true ∧ rows.lowered = true := by
  simpa only [phrase_walk, Bool.and_eq_true] using lowerable

/-- A lowerable state loop has a lowered initial state and a lowerable step. -/
theorem lowerable_stateLoop {context : Ctx} {state result : Ty} {grade : Grade}
    {init : Val context state} {step : Code (state :: context) grade (.sum state result)}
    (lowerable : Lowerable (Code.stateLoop init step) = true) :
    init.lowered = true ∧ Lowerable step = true := by
  obtain ⟨_, loop⟩ | ⟨unfixed, _⟩ := lowerable_promote lowerable
  · cases grade <;>
      simp [Code.stateBody, phrase_walk, StateLayoutAt, lowerable_rename, and_assoc] at loop <;>
      exact ⟨loop.1, loop.2.2.2.2.2.1⟩
  · simp [IsFix] at unfixed

/-- A state loop's native frame: the initial state, state and result
`StateLoop` asks for. It is everything `Lowerable` asks of a state loop except
the step's own lowerability, since the tail is fixed. -/
def StateFrame {context : Ctx} {state result : Ty} {grade : Grade} (init : Val context state)
    (_step : Code (state :: context) grade (.sum state result)) : Bool :=
  StateLayout (result := result) init

/-- A state loop lowers exactly when its frame holds and its step lowers. -/
theorem lowerable_stateLoop_iff {context : Ctx} {state result : Ty} {grade : Grade}
    (init : Val context state) (step : Code (state :: context) grade (.sum state result)) :
    Lowerable (Code.stateLoop init step) = (StateFrame init step && Lowerable step) := by
  have tail : StateTail (Code.stateTail context state result) = true := rfl
  cases grade <;>
    simp only [Code.stateLoop, Code.stateBody, StateFrame, StateLayout, StateLayoutAt, phrase_walk,
      tail, lowerable_rename, Bool.or_false, Bool.and_true, Bool.and_assoc]

end RePPL.Choir.Lower.Fragment

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
