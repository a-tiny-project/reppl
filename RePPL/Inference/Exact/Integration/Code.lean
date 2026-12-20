module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Exact.Integration.Block
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The integrator translation of Church phrases

`integratorCode` turns a phrase into Church code for its integral. A code
phrase at `τ` becomes a value of type `(Iτ → outcome) → outcome`, which takes a
continuation `k` and returns the integral of `k` against the phrase's law:

- `ret v` becomes `λk. k v`;
- `bind p q` becomes `λk. p (λx. q x k)`, and where a registered block reads
  `q`, `q` becomes that block's code, read whole (`Blocks`);
- a primitive draw becomes the block
  `λk. thunk (x ← draw; force (k x))`;
- `score w` becomes `λk. thunk (score w; force (k ()))`;
- `sumCases` cases on the translated scrutinee and passes `k` to the branch;
- `fail` becomes `λk. thunk fail`, the zero integral;
- `lift`, `promote`, `thunk` and `force` keep their translated child: a
  promoted law is the s-finite law it reads, so it has the same integrals.

Values translate constructor by constructor. A scalar operation keeps its
operation, because its operand and result types are ground, which the
translation leaves unchanged.

The translation is partial. `Integrable p` holds exactly when every node of
`p` is accepted or lies in a body read whole, and `integrate` reads the code
off that evidence. These nodes are refused:

- `fix`: stateful fixed points have no integrator translation here;
- `foldM`: a fold reads a list, and lists are out of scope (below);
- `normalizeTotal`, `superpose`, `mem` and `vmap`: out of scope, since none of them
  has an expectation operator here;
- tensors and declared data, lists among them (`reduce`, `tabulate`,
  `tensorIndex`, a tensor literal, `roll`, `unroll` and `fold`): out of scope.
  `IRel` relates their values, but no rule for them is proved.
-/

namespace RePPL.Inference.Exact.Integration.Code

open RePPL.Ch

/-- The continuation type at `τ`: translated values to integrals. -/
@[reducible, trust_claim] def continuationType (ty : Syntax.Type.Ty) : Syntax.Type.Ty :=
  .arrow (Relation.integrator ty) Relation.outcome

/-- `λk. k v`. -/
@[trust_claim] def retCode {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val (Relation.integrator ty))) :
    Syntax.Core.Phrase context (.val (Relation.integrator (.thunk .prob ty))) :=
  let shifted := value.rename (Syntax.Binding.Renaming.weaken (continuationType ty))
  ch% fun (continuation : continuationType ty) => continuation shifted

/-- `λk. p (λx. q x k)`. -/
@[trust_claim] def bindCode {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.val (Relation.integrator (.thunk left first))))
    (body : Syntax.Core.Phrase (Relation.integrator first :: context)
      (.val (Relation.integrator (.thunk right result)))) :
    Syntax.Core.Phrase context
      (.val (Relation.integrator (.thunk (Syntax.Type.Grade.join left right) result))) :=
  let shiftedSource := source.rename (Syntax.Binding.Renaming.weaken (continuationType result))
  let next := body.rename
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (continuationType result)))
  let continuation : Syntax.Core.Val
      (Relation.integrator first :: continuationType result :: context) (continuationType result) :=
    ch% continuation, value ⊢ continuation
  let continued : Syntax.Core.Val (Relation.integrator first :: continuationType result :: context)
      Relation.outcome := ch% next continuation
  ch% fun (continuation : continuationType result) =>
    (shiftedSource : Relation.integrator (.thunk left first)) (fun (value : Relation.integrator first) => continued)

/-- `λk. thunk (x ← law; force (k (read x)))`: the expectation block of a
probability law, with `read` giving each drawn value's translation. -/
@[trust_claim] def blockCode {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (law : Syntax.Core.Phrase context (.code .prob ty))
    (read : Syntax.Core.Phrase (ty :: continuationType ty :: context)
      (.val (Relation.integrator ty))) :
    Syntax.Core.Phrase context (.val (Relation.integrator (.thunk .prob ty))) :=
  let shifted := law.rename (Syntax.Binding.Renaming.weaken (continuationType ty))
  ch% fun (continuation : continuationType ty) => thunk (do
    let value ← lift shifted
    force (continuation read))

/-- `λk. thunk (score w; force (k ()))`. -/
@[trust_claim] def scoreCode {context : Syntax.Core.Ctx}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg))) :
    Syntax.Core.Phrase context (.val (Relation.integrator (.thunk .sfin .unit))) :=
  let shifted := weight.rename (Syntax.Binding.Renaming.weaken (continuationType .unit))
  ch% fun (continuation : continuationType .unit) => thunk (do
    let scored ← score shifted
    force (continuation scored))

/-- `λk. case s of x ↦ l x k | y ↦ r y k`. -/
@[trust_claim] def sumCasesCode {context : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context
      (.val (.sum (Relation.integrator left) (Relation.integrator right))))
    (leftBody : Syntax.Core.Phrase (Relation.integrator left :: context)
      (.val (Relation.integrator (.thunk grade result))))
    (rightBody : Syntax.Core.Phrase (Relation.integrator right :: context)
      (.val (Relation.integrator (.thunk grade result)))) :
    Syntax.Core.Phrase context (.val (Relation.integrator (.thunk grade result))) :=
  let shifted := scrutinee.rename (Syntax.Binding.Renaming.weaken (continuationType result))
  let onLeft := leftBody.rename
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (continuationType result)))
  let onRight := rightBody.rename
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (continuationType result)))
  let leftContinuation : Syntax.Core.Val
      (Relation.integrator left :: continuationType result :: context) (continuationType result) :=
    ch% continuation, value ⊢ continuation
  let rightContinuation : Syntax.Core.Val
      (Relation.integrator right :: continuationType result :: context) (continuationType result) :=
    ch% continuation, value ⊢ continuation
  let continuedLeft : Syntax.Core.Val
      (Relation.integrator left :: continuationType result :: context) Relation.outcome :=
    ch% onLeft leftContinuation
  let continuedRight : Syntax.Core.Val
      (Relation.integrator right :: continuationType result :: context) Relation.outcome :=
    ch% onRight rightContinuation
  ch% fun (continuation : continuationType result) =>
    match shifted with
    | inl value => continuedLeft
    | inr value => continuedRight

/-- `λk. thunk fail`: every continuation integrates to zero. -/
@[trust_claim] def failCode {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} :
    Syntax.Core.Phrase context (.val (Relation.integrator (.thunk .sfin ty))) :=
  ch% fun (continuation : continuationType ty) => thunk fail

/-- A constant keeps its operation: its type is ground. -/
@[trust_claim] def nullaryCode {context : Syntax.Core.Ctx} :
    {result : Syntax.Type.Ty} →
      Syntax.Core.NullaryOp result →
      Syntax.Core.Phrase context (.val (Relation.integrator result))
  | _, .pi => .nullary .pi
  | _, .positions shape => .nullary (.positions shape)

/-- A unary operation keeps its operation: its types are ground. -/
@[trust_claim] def unaryCode {context : Syntax.Core.Ctx} :
    {operand result : Syntax.Type.Ty} →
      Syntax.Core.UnaryOp operand result →
      Syntax.Core.Phrase context (.val (Relation.integrator operand)) →
      Syntax.Core.Phrase context (.val (Relation.integrator result))
  | _, _, .widen le, operand => .unary (.widen le) operand
  | _, _, .clamp, operand => .unary .clamp operand
  | _, _, .classify d, operand => .unary (.classify d) operand
  | _, _, .sqrt row, operand => .unary (.sqrt row) operand
  | _, _, .exp, operand => .unary .exp operand
  | _, _, .log, operand => .unary .log operand
  | _, _, .log1p, operand => .unary .log1p operand
  | _, _, .natToReal, operand => .unary .natToReal operand
  | _, _, .natFloor, operand => .unary .natFloor operand
  | _, _, .neg, operand => .unary .neg operand
  | _, _, .lgamma, operand => .unary .lgamma operand
  | _, _, .sin, operand => .unary .sin operand
  | _, _, .cos, operand => .unary .cos operand
  | _, _, .atan, operand => .unary .atan operand
  | _, _, .normalCdf, operand => .unary .normalCdf operand
  | _, _, .logNormalCdf, operand => .unary .logNormalCdf operand
  | _, _, .tanh, operand => .unary .tanh operand
  | _, _, .logistic, operand => .unary .logistic operand

/-- A binary operation keeps its operation: its types are ground. -/
@[trust_claim] def binaryCode {context : Syntax.Core.Ctx} :
    {left right result : Syntax.Type.Ty} →
      Syntax.Core.BinaryOp left right result →
      Syntax.Core.Phrase context (.val (Relation.integrator left)) →
      Syntax.Core.Phrase context (.val (Relation.integrator right)) →
      Syntax.Core.Phrase context (.val (Relation.integrator result))
  | _, _, _, .add row, left, right => .binary (.add row) left right
  | _, _, _, .mul row, left, right => .binary (.mul row) left right
  | _, _, _, .sub, left, right => .binary .sub left right
  | _, _, _, .div row, left, right => .binary (.div row) left right
  | _, _, _, .lt d, left, right => .binary (.lt d) left right
  | _, _, _, .natEq, left, right => .binary .natEq left right
  | _, _, _, .natAdd, left, right => .binary .natAdd left right
  | _, _, _, .natSub, left, right => .binary .natSub left right
  | _, _, _, .natMul, left, right => .binary .natMul left right
  | _, _, _, .natDiv, left, right => .binary .natDiv left right
  | _, _, _, .natMod, left, right => .binary .natMod left right
  | _, _, _, .natLt, left, right => .binary .natLt left right

/-- The code of a bind's body: the code of the registered block that reads the
body, and the body's own translation everywhere else. The translation is
delayed, so a body a block reads is never translated node by node. -/
def bodyCode [Block.Blocks] {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result))
    (translated : Unit →
      Meaning.Space.Values.Denotation (Syntax.Core.Phrase
        (Relation.integratorContext (bound :: context))
        (.val (Relation.integrator (.thunk grade result))))) :
    Meaning.Space.Values.Denotation (Syntax.Core.Phrase
      (Relation.integratorContext (bound :: context))
      (.val (Relation.integrator (.thunk grade result)))) :=
  match Block.Blocks.code? body with
  | some code => .total code
  | none => translated ()

theorem bodyCode_of_block [Block.Blocks] {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (bound :: context) (.code grade result)}
    {code : Syntax.Core.Phrase (Relation.integratorContext (bound :: context))
      (.val (Relation.integrator (.thunk grade result)))}
    (found : Block.Blocks.code? body = some code) (translated) :
    bodyCode body translated = .total code := by
  simp only [bodyCode, found]

theorem bodyCode_of_miss [Block.Blocks] {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (bound :: context) (.code grade result)}
    (missed : Block.Blocks.code? body = none) (translated) :
    bodyCode body translated = translated () := by
  simp only [bodyCode, missed]

/-- A fact about one translation's code holds of an equal translation's. -/
theorem get_of_eq {α : Type} {left right : Meaning.Space.Values.Denotation α} (same : left = right)
    {motive : α → Prop} (defined : left.Dom) (holds : ∀ defined', motive (right.get defined')) :
    motive (left.get defined) := by
  subst same
  exact holds defined

/-- The integrator translation, together with the condition under which it
accepts the phrase. -/
@[trust_claim] def integratorCode [Block.Blocks] :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Meaning.Space.Values.Denotation (Syntax.Core.Phrase (Relation.integratorContext context)
        (Relation.integratorJudgment judgment))
  | _, _, .var boundVar => .total (.var (Relation.integratorVar boundVar))
  | _, _, .unit => .total .unit
  | _, _, .atomEq left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right => .atomEq left right
  | _, _, .indexEq left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right => .indexEq left right
  | _, _, .indexArith op left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right => .indexArith op left right
  | _, _, .literal .bool value => .total (.literal .bool value)
  | _, _, .literal .nat value => .total (.literal .nat value)
  | _, _, .literal .atom value => .total (.literal .atom value)
  | _, _, .literal (.real d) value => .total (.literal (.real d) value)
  | _, _, .literal (.index shape) value => .total (.literal (.index shape) value)
  | _, _, .literal (.tensor _ _) _ => .none
  | _, _, .pair left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right => .pair left right
  | _, _, .projectFirst child => (integratorCode child).map fun child => .projectFirst child
  | _, _, .projectSecond child => (integratorCode child).map fun child => .projectSecond child
  | _, _, .inl child => (integratorCode child).map fun child => .inl child
  | _, _, .inr child => (integratorCode child).map fun child => .inr child
  | _, _, .valueSumCases scrutinee left right =>
      .map3 (integratorCode scrutinee) (integratorCode left) (integratorCode right)
        fun scrutinee left right => .valueSumCases scrutinee left right
  | _, _, .lam body => (integratorCode body).map fun body => .lam body
  | _, _, .app function argument =>
      .map2 (integratorCode function) (integratorCode argument) fun function argument =>
        .app function argument
  | _, _, .ite condition left right =>
      .map3 (integratorCode condition) (integratorCode left) (integratorCode right)
        fun condition left right => .ite condition left right
  | _, _, .nullary op => .total (nullaryCode op)
  | _, _, .unary op child => (integratorCode child).map (unaryCode op)
  | _, _, .binary op left right =>
      .map2 (integratorCode left) (integratorCode right) (binaryCode op)
  | _, _, .reduce _ _ _ => .none
  | _, _, .tabulate _ => .none
  | _, _, .tensorIndex _ _ => .none
  | _, _, .dotGeneral _ _ _ _ _ => .none
  | _, _, .scatterAdd _ _ _ _ => .none
  | _, _, .roll _ | _, _, .unroll _ _ | _, _, .fold _ _ _ => .none
  | _, _, .argsNil => .total .argsNil
  | _, _, .argsCons first rest =>
      .map2 (integratorCode first) (integratorCode rest) fun first rest => .argsCons first rest
  | _, _, .ret value => (integratorCode value).map retCode
  | _, _, .prim .uniform arguments =>
      (integratorCode arguments).map fun arguments =>
        blockCode (.prim .uniform arguments) (.var .head)
  | _, _, .prim (.require (.positiveTotal shape)) arguments =>
      (integratorCode arguments).map fun arguments =>
        blockCode (.prim (.require (.positiveTotal shape)) arguments) (.var .head)
  | _, _, .lift body => integratorCode (judgment := .code .prob _) body
  | _, _, .bind source body =>
      .map2 (integratorCode source) (bodyCode body fun _ => integratorCode body) fun source body =>
        bindCode source body
  | _, _, .score weight => (integratorCode weight).map scoreCode
  | _, _, .sumCases scrutinee left right =>
      .map3 (integratorCode scrutinee) (integratorCode left) (integratorCode right)
        fun scrutinee left right => sumCasesCode scrutinee left right
  | _, _, .superpose _ _ => .none
  | _, _, .mem _ _ => .none
  | _, _, .memRec _ _ _ _ => .none
  | _, _, .vmap _ _ => .none
  | _, _, .thunk body => integratorCode (judgment := .code _ _) body
  | _, _, .force child => integratorCode (judgment := .val (.thunk _ _)) child
  | _, _, .promote body => integratorCode (judgment := .code .sfin _) body
  | _, _, .fail => .total failCode
  | _, _, .fix _ _ => .none
  | _, _, .rankFix _ _ _ _ => .none
  | _, _, .foldM _ _ _ => .none
  | _, _, .normalizeTotal _ => .none
termination_by structural _ _ phrase => phrase

/-- Every node of the phrase is one the translation accepts, or lies in a body
it reads whole. -/
abbrev Integrable [Block.Blocks] {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  (integratorCode phrase).Dom

/-- The integrator code of an accepted phrase. -/
@[trust_claim] def integrate [Block.Blocks] {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (integrable : Integrable phrase) :
    Syntax.Core.Phrase (Relation.integratorContext context)
      (Relation.integratorJudgment judgment) :=
  (integratorCode phrase).get integrable

end RePPL.Inference.Exact.Integration.Code
