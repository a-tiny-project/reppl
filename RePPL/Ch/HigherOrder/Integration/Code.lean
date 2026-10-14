import RePPL.Ch.HigherOrder.Integration.Relation
import RePPL.Distributions.Categorical.Code
import RePPL.Ch.Renaming
import Trust.Claim

set_option autoImplicit false

/-!
# The integrator translation of Church phrases

`integratorCode` turns a phrase into Church code for its integral. A code
phrase at `τ` becomes a value of type `(Iτ → outcome) → outcome`, which takes a
continuation `k` and returns the integral of `k` against the phrase's law:

- `ret v` becomes `λk. k v`;
- `bind p q` becomes `λk. p (λx. q x k)`, and where `q` is the categorical
  code beneath its weights `x`, `q` becomes that code's block, read whole;
- a primitive draw or a real library call becomes the block
  `λk. thunk (x ← draw; force (k x))`;
- `score w` becomes `λk. thunk (score w; force (k ()))`;
- `sumCases` cases on the translated scrutinee and passes `k` to the branch;
- `lift`, `thunk` and `force` keep their translated child.

Values translate constructor by constructor. A scalar operation keeps its
operation, because its operand and result types are ground, which the
translation leaves unchanged.

The translation is partial. `Integrable p` holds exactly when every node of
`p` is accepted or lies in a body read whole, and `integrate` reads the code
off that evidence. These nodes are refused:

- `recur`: positive recursion belongs to the recursion extension (T5);
- `normalize`, `superpose`, `mem` and `vmap`: out of scope, since none of them
  has an expectation operator here;
- tensors and lists (`reduce`, `tabulate`, `tensorIndex`, a tensor literal,
  `listNil`, `listCons`, `listView` and `listFold`): out of scope. `IRel`
  relates their values, but no rule for them is proved.
-/

namespace RePPL.Ch.HigherOrder.Integration

/-- The continuation type at `τ`: translated values to integrals. -/
@[reducible, trust_claim] def continuationType (ty : Ty) : Ty := .arrow (integrator ty) outcome

/-- `λk. k v`. -/
@[trust_claim] def retCode {context : Ctx} {ty : Ty}
    (value : Phrase context (.val (integrator ty))) :
    Phrase context (.val (integrator (.thunk .prob ty))) :=
  .lam (.app (.var .head) (value.rename (Renaming.weaken (continuationType ty))))

/-- `λk. p (λx. q x k)`. -/
@[trust_claim] def bindCode {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Phrase context (.val (integrator (.thunk left first))))
    (body : Phrase (integrator first :: context) (.val (integrator (.thunk right result)))) :
    Phrase context (.val (integrator (.thunk (Grade.join left right) result))) :=
  .lam (.app (source.rename (Renaming.weaken (continuationType result)))
    (.lam (.app (body.rename (Renaming.lift (Renaming.weaken (continuationType result))))
      (.var (.tail .head)))))

/-- `λk. thunk (x ← law; force (k (read x)))`: the expectation block of a
probability law, with `read` giving each drawn value's translation. -/
@[trust_claim] def blockCode {context : Ctx} {ty : Ty} (law : Phrase context (.code .prob ty))
    (read : Phrase (ty :: continuationType ty :: context) (.val (integrator ty))) :
    Phrase context (.val (integrator (.thunk .prob ty))) :=
  .lam (.thunk (.bind (.lift (law.rename (Renaming.weaken (continuationType ty))))
    (.force (.app (.var (.tail .head)) read))))

/-- `λk. thunk (score w; force (k ()))`. -/
@[trust_claim] def scoreCode {context : Ctx} (weight : Phrase context (.val .nnreal)) :
    Phrase context (.val (integrator (.thunk .sfin .unit))) :=
  .lam (.thunk (.bind (.score (weight.rename (Renaming.weaken (continuationType .unit))))
    (.force (.app (.var (.tail .head)) (.var .head)))))

/-- `λk. case s of x ↦ l x k | y ↦ r y k`. -/
@[trust_claim] def sumCasesCode {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase context (.val (.sum (integrator left) (integrator right))))
    (leftBody : Phrase (integrator left :: context) (.val (integrator (.thunk grade result))))
    (rightBody : Phrase (integrator right :: context) (.val (integrator (.thunk grade result)))) :
    Phrase context (.val (integrator (.thunk grade result))) :=
  .lam (.valueSumCases (scrutinee.rename (Renaming.weaken (continuationType result)))
    (.app (leftBody.rename (Renaming.lift (Renaming.weaken (continuationType result))))
      (.var (.tail .head)))
    (.app (rightBody.rename (Renaming.lift (Renaming.weaken (continuationType result))))
      (.var (.tail .head))))

/-- A constant keeps its operation: its type is ground. -/
@[trust_claim] def nullaryCode {context : Ctx} : {result : Ty} → NullaryOp result →
    Phrase context (.val (integrator result))
  | _, .positivePi => .nullary .positivePi

/-- A unary operation keeps its operation: its types are ground. -/
@[trust_claim] def unaryCode {context : Ctx} : {operand result : Ty} → UnaryOp operand result →
    Phrase context (.val (integrator operand)) → Phrase context (.val (integrator result))
  | _, _, .natToReal, operand => .unary .natToReal operand
  | _, _, .natFloor, operand => .unary .natFloor operand
  | _, _, .intervalToReal, operand => .unary .intervalToReal operand
  | _, _, .toNNReal, operand => .unary .toNNReal operand
  | _, _, .nnrealToReal, operand => .unary .nnrealToReal operand
  | _, _, .positiveToReal, operand => .unary .positiveToReal operand
  | _, _, .positiveToNNReal, operand => .unary .positiveToNNReal operand
  | _, _, .intervalToNNReal, operand => .unary .intervalToNNReal operand
  | _, _, .realNeg, operand => .unary .realNeg operand
  | _, _, .positiveSqrt, operand => .unary .positiveSqrt operand
  | _, _, .expPositive, operand => .unary .expPositive operand
  | _, _, .logPositive, operand => .unary .logPositive operand
  | _, _, .lgamma, operand => .unary .lgamma operand
  | _, _, .log1p, operand => .unary .log1p operand
  | _, _, .sin, operand => .unary .sin operand
  | _, _, .cos, operand => .unary .cos operand
  | _, _, .atan, operand => .unary .atan operand
  | _, _, .normalCdf, operand => .unary .normalCdf operand
  | _, _, .logNormalCdf, operand => .unary .logNormalCdf operand
  | _, _, .toPositive, operand => .unary .toPositive operand

/-- A binary operation keeps its operation: its types are ground. -/
@[trust_claim] def binaryCode {context : Ctx} : {left right result : Ty} → BinaryOp left right result →
    Phrase context (.val (integrator left)) → Phrase context (.val (integrator right)) →
    Phrase context (.val (integrator result))
  | _, _, _, .intervalLt, left, right => .binary .intervalLt left right
  | _, _, _, .realAdd, left, right => .binary .realAdd left right
  | _, _, _, .realMul, left, right => .binary .realMul left right
  | _, _, _, .realSub, left, right => .binary .realSub left right
  | _, _, _, .realDiv, left, right => .binary .realDiv left right
  | _, _, _, .realLt, left, right => .binary .realLt left right
  | _, _, _, .nnrealAdd, left, right => .binary .nnrealAdd left right
  | _, _, _, .nnrealMul, left, right => .binary .nnrealMul left right
  | _, _, _, .positiveAdd, left, right => .binary .positiveAdd left right
  | _, _, _, .positiveAddNNReal, left, right => .binary .positiveAddNNReal left right
  | _, _, _, .positiveMul, left, right => .binary .positiveMul left right
  | _, _, _, .positiveDiv, left, right => .binary .positiveDiv left right
  | _, _, _, .realDivPositive, left, right => .binary .realDivPositive left right
  | _, _, _, .natEq, left, right => .binary .natEq left right
  | _, _, _, .natAdd, left, right => .binary .natAdd left right
  | _, _, _, .natSub, left, right => .binary .natSub left right
  | _, _, _, .natLt, left, right => .binary .natLt left right

/-- The block of the categorical code beneath its weights, which are the
newest variable: `λk. thunk (lane ← code; force (k lane))`. -/
def tailCode {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)}
    (tail : Distributions.Categorical.Tail body) :
    Phrase (integratorContext (bound :: context)) (.val (integrator (.thunk grade result))) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, _⟩ := tail
  exact blockCode (@Distributions.Categorical.beneath count nonzero _) (.var .head)

/-- The code of a bind's body: the categorical block where the body is the
code beneath its weights, and the body's own translation everywhere else. The
translation is delayed, so a recognized body is never translated node by node. -/
def bodyCode {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Phrase (bound :: context) (.code grade result))
    (translated : Unit → Denotation
      (Phrase (integratorContext (bound :: context)) (.val (integrator (.thunk grade result))))) :
    Denotation
      (Phrase (integratorContext (bound :: context)) (.val (integrator (.thunk grade result)))) :=
  match Distributions.Categorical.tail? body with
  | some tail => .total (tailCode tail)
  | none => translated ()

theorem bodyCode_of_tail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)}
    {tail : Distributions.Categorical.Tail body}
    (found : Distributions.Categorical.tail? body = some tail) (translated) :
    bodyCode body translated = .total (tailCode tail) := by
  simp only [bodyCode, found]

theorem bodyCode_of_miss {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)}
    (missed : Distributions.Categorical.tail? body = none) (translated) :
    bodyCode body translated = translated () := by
  simp only [bodyCode, missed]

/-- A fact about one translation's code holds of an equal translation's. -/
theorem get_of_eq {α : Type} {left right : Denotation α} (same : left = right)
    {motive : α → Prop} (defined : left.Dom)
    (holds : ∀ defined', motive (right.get defined')) :
    motive (left.get defined) := by
  subst same
  exact holds defined

/-- The integrator translation, together with the condition under which it
accepts the phrase. -/
@[trust_claim] def integratorCode : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment →
      Denotation (Phrase (integratorContext context) (integratorJudgment judgment))
  | _, _, .var boundVar => .total (.var (integratorVar boundVar))
  | _, _, .unit => .total .unit
  | _, _, .bool value => .total (.bool value)
  | _, _, .atom value => .total (.atom value)
  | _, _, .atomEq left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right => .atomEq left right
  | _, _, .indexEq left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right => .indexEq left right
  | _, _, .indexArith op left right =>
      .map2 (integratorCode left) (integratorCode right) fun left right =>
        .indexArith op left right
  | _, _, .nat value => .total (.nat value)
  | _, _, .real value => .total (.real value)
  | _, _, .nnrat value => .total (.nnrat value)
  | _, _, .positive value => .total (.positive value)
  | _, _, .interval value => .total (.interval value)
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
  | _, _, .binary op left right => .map2 (integratorCode left) (integratorCode right) (binaryCode op)
  | _, _, .reduce _ _ _ => .none
  | _, _, .tabulate _ => .none
  | _, _, .tensorIndex _ _ => .none
  | _, _, .listNil => .none
  | _, _, .listCons _ _ => .none
  | _, _, .listView _ => .none
  | _, _, .listFold _ _ _ => .none
  | _, _, .argsNil => .total .argsNil
  | _, _, .argsCons first rest =>
      .map2 (integratorCode first) (integratorCode rest) fun first rest => .argsCons first rest
  | _, _, .ret value => (integratorCode value).map retCode
  | _, _, .realFn function argument =>
      (integratorCode argument).map fun argument =>
        blockCode (.realFn function argument) (.var .head)
  | _, _, .prim .uniform arguments =>
      (integratorCode arguments).map fun arguments =>
        blockCode (.prim .uniform arguments) (.var .head)
  | _, _, .prim (.categorical count nonzero positive) arguments =>
      (integratorCode arguments).map fun arguments =>
        blockCode (.prim (.categorical count nonzero positive) arguments) (.var .head)
  | _, _, .lift body => integratorCode (judgment := .code .prob _) body
  | _, _, .bind source body =>
      .map2 (integratorCode source) (bodyCode body fun _ => integratorCode body)
        fun source body => bindCode source body
  | _, _, .score weight => (integratorCode weight).map scoreCode
  | _, _, .normalize _ => .none
  | _, _, .sumCases scrutinee left right =>
      .map3 (integratorCode scrutinee) (integratorCode left) (integratorCode right)
        fun scrutinee left right => sumCasesCode scrutinee left right
  | _, _, .superpose _ _ => .none
  | _, _, .mem _ _ => .none
  | _, _, .vmap _ _ => .none
  | _, _, .thunk body => integratorCode (judgment := .code _ _) body
  | _, _, .force child => integratorCode (judgment := .val (.thunk _ _)) child
  | _, _, .recur _ => .none
termination_by structural _ _ phrase => phrase

/-- Every node of the phrase is one the translation accepts, or lies in a body
it reads whole. -/
abbrev Integrable {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  (integratorCode phrase).Dom

/-- The integrator code of an accepted phrase. -/
@[trust_claim] def integrate {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (integrable : Integrable phrase) :
    Phrase (integratorContext context) (integratorJudgment judgment) :=
  (integratorCode phrase).get integrable

end RePPL.Ch.HigherOrder.Integration
