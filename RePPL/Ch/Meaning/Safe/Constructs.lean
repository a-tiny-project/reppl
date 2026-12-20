module

public import RePPL.Ch.Meaning.Safe.FixRead
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

/-! ## Safety rules of the value constructs

Each structural construct is safe on a region exactly when its children are
safe there. These rules state that per construct, so a proof builds a safety
derivation from them and never reads `Safe` through `denoteOn`: a variable,
a literal and the empty list are safe on every region, a node with children
is safe where they are (`Safe.pair`, `Safe.tensorIndex`, `Safe.listFold`),
and the eliminators read a child's safety back off its parent's. -/

section Rules

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- A variable is safe on every region. -/
@[trust_claim] theorem var {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty) :
    Safe (Syntax.Core.Phrase.var boundVar) region :=
  trivial

/-- The unit value is safe on every region. -/
@[trust_claim] theorem unit : Safe (Syntax.Core.Phrase.unit (context := context)) region := trivial

/-- A natural literal is safe on every region. -/
@[trust_claim] theorem nat (value : Nat) :
    Safe (Syntax.Core.Phrase.nat (context := context) value) region :=
  trivial

/-- The empty argument tuple is safe on every region. -/
@[trust_claim] theorem argsNil : Safe (Syntax.Core.Phrase.argsNil (context := context)) region :=
  trivial

/-- A pair is safe where both components are. -/
@[trust_claim] theorem pair {left right : Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val left)}
    {second : Syntax.Core.Phrase context (.val right)} (firstSafe : Safe first region)
    (secondSafe : Safe second region) : Safe (Syntax.Core.Phrase.pair first second) region :=
  ⟨firstSafe, secondSafe⟩

/-- A first projection is safe where its pair is. -/
@[trust_claim] theorem projectFirst {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    (childSafe : Safe child region) : Safe (Syntax.Core.Phrase.projectFirst child) region :=
  childSafe

/-- A second projection is safe where its pair is. -/
@[trust_claim] theorem projectSecond {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    (childSafe : Safe child region) : Safe (Syntax.Core.Phrase.projectSecond child) region :=
  childSafe

/-- An application is safe where its function and argument are. -/
@[trust_claim] theorem app {argument result : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase context (.val (.arrow argument result))}
    {input : Syntax.Core.Phrase context (.val argument)} (functionSafe : Safe function region)
    (inputSafe : Safe input region) : Safe (Syntax.Core.Phrase.app function input) region :=
  ⟨functionSafe, inputSafe⟩

/-- A tensor read is safe where its tensor and coordinate are. -/
@[trust_claim] theorem tensorIndex {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {tensor : Syntax.Core.Phrase context (.val (.tensor shape element))}
    {index : Syntax.Core.Phrase context (.val (.index shape))} (tensorSafe : Safe tensor region)
    (indexSafe : Safe index region) : Safe (Syntax.Core.Phrase.tensorIndex tensor index) region :=
  ⟨tensorSafe, indexSafe⟩

/-- A tensor contraction is safe where both operands are. -/
@[trust_claim] theorem dotGeneral {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
    (numeric : Syntax.Core.Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    {lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element))}
    {rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))}
    (lhsSafe : Safe lhs region) (rhsSafe : Safe rhs region) :
    Safe (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) region :=
  ⟨lhsSafe, rhsSafe⟩

/-- A sparse additive tensor update is safe where its base, indices, and updates are. -/
@[trust_claim] theorem scatterAdd {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    {baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element))}
    {indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape)))}
    {updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))}
    (baseSafe : Safe baseTensor region) (indicesSafe : Safe indices region)
    (updatesSafe : Safe updates region) :
    Safe (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region :=
  ⟨baseSafe, indicesSafe, updatesSafe⟩

/-- A unary operation is safe where its operand is. -/
@[trust_claim] theorem unary {argument result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp argument result)
    {operand : Syntax.Core.Phrase context (.val argument)} (operandSafe : Safe operand region) :
    Safe (Syntax.Core.Phrase.unary op operand) region :=
  operandSafe

/-- A binary operation is safe where both operands are. -/
@[trust_claim] theorem binary {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result)
    {leftOperand : Syntax.Core.Phrase context (.val left)}
    {rightOperand : Syntax.Core.Phrase context (.val right)} (leftSafe : Safe leftOperand region)
    (rightSafe : Safe rightOperand region) :
    Safe (Syntax.Core.Phrase.binary op leftOperand rightOperand) region :=
  ⟨leftSafe, rightSafe⟩

/-- An argument tuple is safe where its first argument and the rest are. -/
@[trust_claim] theorem argsCons {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val ty)} {rest : Syntax.Core.Phrase context (.args types)}
    (firstSafe : Safe first region) (restSafe : Safe rest region) :
    Safe (Syntax.Core.Phrase.argsCons first rest) region :=
  ⟨firstSafe, restSafe⟩

/-- A roll is safe where its layer is. -/
@[trust_claim] theorem roll {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    {sort : Nat}
    {child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))}
    (childSafe : Safe child region) : Safe (Syntax.Core.Phrase.roll child) region :=
  childSafe

/-- A safe roll's layer is safe. -/
@[trust_claim] theorem roll_child {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    {child : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.layer children fields sort))}
    (safe : Safe (Syntax.Core.Phrase.roll child) region) : Safe child region :=
  safe

/-- An unroll is safe where its tree is. -/
@[trust_claim] theorem unroll {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {layer : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {same : PLift (Syntax.Type.Ty.layer children fields sort = layer)}
    (childSafe : Safe child region) : Safe (Syntax.Core.Phrase.unroll child same) region := by
  obtain ⟨rfl⟩ := same
  exact childSafe

/-- A safe unroll's tree is safe. -/
@[trust_claim] theorem unroll_child {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {layer : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {same : PLift (Syntax.Type.Ty.layer children fields sort = layer)}
    (safe : Safe (Syntax.Core.Phrase.unroll child same) region) : Safe child region := by
  obtain ⟨rfl⟩ := same
  exact safe

/-- A fold is safe where its algebra and its tree are. -/
@[trust_claim] theorem fold {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    {results : List Syntax.Type.Ty} {sort : Nat} {result : Syntax.Type.Ty}
    {algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results))}
    {tree : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {same : PLift (results.getD sort .unit = result)} (algebraSafe : Safe algebra region)
    (treeSafe : Safe tree region) : Safe (Syntax.Core.Phrase.fold algebra tree same) region := by
  obtain ⟨rfl⟩ := same
  exact ⟨treeSafe, algebraSafe⟩

/-- A safe fold's algebra is safe. -/
@[trust_claim] theorem fold_algebra {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty} {sort : Nat}
    {result : Syntax.Type.Ty}
    {algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results))}
    {tree : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {same : PLift (results.getD sort .unit = result)}
    (safe : Safe (Syntax.Core.Phrase.fold algebra tree same) region) : Safe algebra region := by
  obtain ⟨rfl⟩ := same
  exact safe.2

/-- A safe fold's tree is safe. -/
@[trust_claim] theorem fold_tree {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty} {sort : Nat}
    {result : Syntax.Type.Ty}
    {algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results))}
    {tree : Syntax.Core.Phrase context (.val (.data children fields sort))}
    {same : PLift (results.getD sort .unit = result)}
    (safe : Safe (Syntax.Core.Phrase.fold algebra tree same) region) : Safe tree region := by
  obtain ⟨rfl⟩ := same
  exact safe.1

/-- A primitive call is safe where its arguments are. -/
@[trust_claim] theorem prim (primitive : Syntax.Core.Prim)
    {arguments : Syntax.Core.Phrase context (.args primitive.parameters)}
    (argumentsSafe : Safe arguments region) :
    Safe (Syntax.Core.Phrase.prim primitive arguments) region :=
  argumentsSafe

theorem require {ty : Syntax.Type.Ty} {value : Syntax.Core.Val context ty}
    (requirement : Syntax.Core.ExecutionRequirement ty) (safe : Safe value region) :
    Safe (Syntax.Core.Code.require requirement value) region :=
  Safe.prim _ (Safe.argsCons safe Safe.argsNil)

/-- A score is safe where its weight is. -/
@[trust_claim] theorem score {weight : Syntax.Core.Phrase context (.val (.real .nonneg))}
    (weightSafe : Safe weight region) : Safe (Syntax.Core.Phrase.score weight) region :=
  weightSafe

/-- A suspended computation is safe where its body is. -/
@[trust_claim] theorem thunk {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code grade result)} (bodySafe : Safe body region) :
    Safe (Syntax.Core.Phrase.thunk body) region :=
  bodySafe

@[trust_claim] theorem sumCases {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (meaningOn scrutinee region scrutineeSafe)))
    (secondSafe : Safe second (region.rightCases (meaningOn scrutinee region scrutineeSafe))) :
    Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region :=
  ⟨scrutineeSafe, firstSafe, secondSafe⟩

/-- A map over a tensor is safe where the tensor is and its body is safe on the
tensor's lanes beside their environments. -/
@[trust_claim] theorem vmap {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    {values : Syntax.Core.Phrase context (.val (.tensor shape argument))}
    {body : Syntax.Core.Phrase (argument :: context) (.code grade result)}
    (valuesSafe : Safe values region)
    (bodySafe : Safe body (region.lanes (meaningOn values region valuesSafe))) :
    Safe (Syntax.Core.Phrase.vmap values body) region :=
  ⟨valuesSafe, bodySafe⟩

@[trust_claim] theorem score_weight {weight : Syntax.Core.Phrase context (.val (.real .nonneg))}
    (safe : Safe (Syntax.Core.Phrase.score weight) region) : Safe weight region :=
  safe

/-- A safe primitive call's arguments are safe. -/
@[trust_claim] theorem prim_arguments {primitive : Syntax.Core.Prim}
    {arguments : Syntax.Core.Phrase context (.args primitive.parameters)}
    (safe : Safe (Syntax.Core.Phrase.prim primitive arguments) region) : Safe arguments region :=
  safe

/-- A safe argument tuple's first argument is safe. -/
@[trust_claim] theorem argsCons_first {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val ty)} {rest : Syntax.Core.Phrase context (.args types)}
    (safe : Safe (Syntax.Core.Phrase.argsCons first rest) region) : Safe first region :=
  safe.1

/-- A safe argument tuple's remaining arguments are safe. -/
@[trust_claim] theorem argsCons_rest {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val ty)} {rest : Syntax.Core.Phrase context (.args types)}
    (safe : Safe (Syntax.Core.Phrase.argsCons first rest) region) : Safe rest region :=
  safe.2

/-- A safe case split's scrutinee is safe. -/
@[trust_claim] theorem sumCases_scrutinee {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region) :
    Safe scrutinee region :=
  safe.1

/-- A safe case split's left branch is safe on the environments, beside their
payloads, at which the scrutinee selects it. -/
@[trust_claim] theorem sumCases_first {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region) :
    Safe first (region.leftCases (meaningOn scrutinee region safe.sumCases_scrutinee)) :=
  safe.2.1

/-- A safe case split's right branch is safe on the environments, beside their
payloads, at which the scrutinee selects it. -/
@[trust_claim] theorem sumCases_second {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region) :
    Safe second (region.rightCases (meaningOn scrutinee region safe.sumCases_scrutinee)) :=
  safe.2.2

/-- A safe value case split's scrutinee is safe. -/
@[trust_claim] theorem valueSumCases_scrutinee {left right result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.val result)}
    {second : Syntax.Core.Phrase (right :: context) (.val result)}
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region) :
    Safe scrutinee region :=
  safe.1

/-- A safe value case split's left branch is safe on the environments, beside
their payloads, at which the scrutinee selects it. -/
@[trust_claim] theorem valueSumCases_first {left right result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.val result)}
    {second : Syntax.Core.Phrase (right :: context) (.val result)}
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region) :
    Safe first (region.leftCases (meaningOn scrutinee region safe.valueSumCases_scrutinee)) :=
  safe.2.1

/-- A safe value case split's right branch is safe on the environments, beside
their payloads, at which the scrutinee selects it. -/
@[trust_claim] theorem valueSumCases_second {left right result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.val result)}
    {second : Syntax.Core.Phrase (right :: context) (.val result)}
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region) :
    Safe second (region.rightCases (meaningOn scrutinee region safe.valueSumCases_scrutinee)) :=
  safe.2.2

/-- A safe map's tensor is safe. -/
@[trust_claim] theorem vmap_values {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    {values : Syntax.Core.Phrase context (.val (.tensor shape argument))}
    {body : Syntax.Core.Phrase (argument :: context) (.code grade result)}
    (safe : Safe (Syntax.Core.Phrase.vmap values body) region) : Safe values region :=
  safe.1

/-- A safe map's body is safe on its tensor's lanes beside their environments. -/
@[trust_claim] theorem vmap_body {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    {values : Syntax.Core.Phrase context (.val (.tensor shape argument))}
    {body : Syntax.Core.Phrase (argument :: context) (.code grade result)}
    (safe : Safe (Syntax.Core.Phrase.vmap values body) region) :
    Safe body (region.lanes (meaningOn values region safe.vmap_values)) :=
  safe.2

/-- A safe atom comparison's left operand is safe. -/
@[trust_claim] theorem atomEq_left {left right : Syntax.Core.Phrase context (.val .atom)}
    (safe : Safe (Syntax.Core.Phrase.atomEq left right) region) : Safe left region :=
  safe.1

/-- A safe atom comparison's right operand is safe. -/
@[trust_claim] theorem atomEq_right {left right : Syntax.Core.Phrase context (.val .atom)}
    (safe : Safe (Syntax.Core.Phrase.atomEq left right) region) : Safe right region :=
  safe.2

/-- A safe index comparison's left index is safe. -/
@[trust_claim] theorem indexEq_left {shape : Syntax.Type.Shape}
    {left right : Syntax.Core.Phrase context (.val (.index shape))}
    (safe : Safe (Syntax.Core.Phrase.indexEq left right) region) : Safe left region :=
  safe.1

/-- A safe index comparison's right index is safe. -/
@[trust_claim] theorem indexEq_right {shape : Syntax.Type.Shape}
    {left right : Syntax.Core.Phrase context (.val (.index shape))}
    (safe : Safe (Syntax.Core.Phrase.indexEq left right) region) : Safe right region :=
  safe.2

/-- A safe index arithmetic's left index is safe. -/
@[trust_claim] theorem indexArith_left {n m : Nat} {op : Syntax.Core.IndexArith}
    {left : Syntax.Core.Phrase context (.val (.index [n]))}
    {right : Syntax.Core.Phrase context (.val (.index [m]))}
    (safe : Safe (Syntax.Core.Phrase.indexArith op left right) region) : Safe left region :=
  safe.1

/-- A safe index arithmetic's right index is safe. -/
@[trust_claim] theorem indexArith_right {n m : Nat} {op : Syntax.Core.IndexArith}
    {left : Syntax.Core.Phrase context (.val (.index [n]))}
    {right : Syntax.Core.Phrase context (.val (.index [m]))}
    (safe : Safe (Syntax.Core.Phrase.indexArith op left right) region) : Safe right region :=
  safe.2

/-- A safe unary operation's operand is safe. -/
@[trust_claim] theorem unary_operand {argument result : Syntax.Type.Ty}
    {op : Syntax.Core.UnaryOp argument result}
    {operand : Syntax.Core.Phrase context (.val argument)}
    (safe : Safe (Syntax.Core.Phrase.unary op operand) region) : Safe operand region :=
  safe

/-- A safe binary operation's left operand is safe. -/
@[trust_claim] theorem binary_left {left right result : Syntax.Type.Ty}
    {op : Syntax.Core.BinaryOp left right result}
    {leftOperand : Syntax.Core.Phrase context (.val left)}
    {rightOperand : Syntax.Core.Phrase context (.val right)}
    (safe : Safe (Syntax.Core.Phrase.binary op leftOperand rightOperand) region) :
    Safe leftOperand region :=
  safe.1

/-- A safe binary operation's right operand is safe. -/
@[trust_claim] theorem binary_right {left right result : Syntax.Type.Ty}
    {op : Syntax.Core.BinaryOp left right result}
    {leftOperand : Syntax.Core.Phrase context (.val left)}
    {rightOperand : Syntax.Core.Phrase context (.val right)}
    (safe : Safe (Syntax.Core.Phrase.binary op leftOperand rightOperand) region) :
    Safe rightOperand region :=
  safe.2

/-- A safe reduction's tensor is safe. -/
@[trust_claim] theorem reduce_child {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {op : Syntax.Core.Reduction} {numeric : Syntax.Core.Numeric element}
    {child : Syntax.Core.Phrase context (.val (.tensor shape element))}
    (safe : Safe (Syntax.Core.Phrase.reduce op numeric child) region) : Safe child region :=
  safe

/-- A safe pair's first component is safe. -/
@[trust_claim] theorem pair_first {left right : Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val left)}
    {second : Syntax.Core.Phrase context (.val right)}
    (safe : Safe (Syntax.Core.Phrase.pair first second) region) : Safe first region :=
  safe.1

/-- A safe pair's second component is safe. -/
@[trust_claim] theorem pair_second {left right : Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val left)}
    {second : Syntax.Core.Phrase context (.val right)}
    (safe : Safe (Syntax.Core.Phrase.pair first second) region) : Safe second region :=
  safe.2

/-- A safe first projection's pair is safe. -/
@[trust_claim] theorem projectFirst_child {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    (safe : Safe (Syntax.Core.Phrase.projectFirst child) region) : Safe child region :=
  safe

/-- A safe second projection's pair is safe. -/
@[trust_claim] theorem projectSecond_child {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    (safe : Safe (Syntax.Core.Phrase.projectSecond child) region) : Safe child region :=
  safe

/-- A safe left injection's payload is safe. -/
@[trust_claim] theorem inl_child {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val left)}
    (safe : Safe (Syntax.Core.Phrase.inl (right := right) child) region) : Safe child region :=
  safe

/-- A safe right injection's payload is safe. -/
@[trust_claim] theorem inr_child {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val right)}
    (safe : Safe (Syntax.Core.Phrase.inr (left := left) child) region) : Safe child region :=
  safe

/-- A safe function's body is safe at every value beside the region's environments. -/
@[trust_claim] theorem lam_body {argument result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (argument :: context) (.val result)}
    (safe : Safe (Syntax.Core.Phrase.lam body) region) : Safe body (region.extend argument) :=
  safe

/-- A safe application's function is safe. -/
@[trust_claim] theorem app_function {argument result : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase context (.val (.arrow argument result))}
    {input : Syntax.Core.Phrase context (.val argument)}
    (safe : Safe (Syntax.Core.Phrase.app function input) region) : Safe function region :=
  safe.1

/-- A safe application's argument is safe. -/
@[trust_claim] theorem app_argument {argument result : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase context (.val (.arrow argument result))}
    {input : Syntax.Core.Phrase context (.val argument)}
    (safe : Safe (Syntax.Core.Phrase.app function input) region) : Safe input region :=
  safe.2

/-- A safe tabulation's body is safe at every coordinate beside the region's environments. -/
@[trust_claim] theorem tabulate_body {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (.index shape :: context) (.val element)}
    (safe : Safe (Syntax.Core.Phrase.tabulate body) region) :
    Safe body (region.extend (.index shape)) :=
  safe

/-- A safe tensor read's tensor is safe. -/
@[trust_claim] theorem tensorIndex_tensor {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {tensor : Syntax.Core.Phrase context (.val (.tensor shape element))}
    {index : Syntax.Core.Phrase context (.val (.index shape))}
    (safe : Safe (Syntax.Core.Phrase.tensorIndex tensor index) region) : Safe tensor region :=
  safe.1

/-- A safe tensor read's coordinate is safe. -/
@[trust_claim] theorem tensorIndex_index {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {tensor : Syntax.Core.Phrase context (.val (.tensor shape element))}
    {index : Syntax.Core.Phrase context (.val (.index shape))}
    (safe : Safe (Syntax.Core.Phrase.tensorIndex tensor index) region) : Safe index region :=
  safe.2

/-- A safe tensor contraction's left operand is safe. -/
@[trust_claim] theorem dotGeneral_lhs {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} {spec : Syntax.Core.DotGeneralSpec}
    {numeric : Syntax.Core.Numeric element}
    {valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)}
    {lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element))}
    {rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))}
    (safe : Safe (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) region) :
    Safe lhs region :=
  safe.1

/-- A safe tensor contraction's right operand is safe. -/
@[trust_claim] theorem dotGeneral_rhs {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} {spec : Syntax.Core.DotGeneralSpec}
    {numeric : Syntax.Core.Numeric element}
    {valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)}
    {lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element))}
    {rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element))}
    (safe : Safe (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) region) :
    Safe rhs region :=
  safe.2

/-- A safe sparse additive update's base tensor is safe. -/
@[trust_claim] theorem scatterAdd_base {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} {numeric : Syntax.Core.Numeric element}
    {baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element))}
    {indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape)))}
    {updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))}
    (safe : Safe (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region) :
    Safe baseTensor region :=
  safe.1

/-- A safe sparse additive update's index tensor is safe. -/
@[trust_claim] theorem scatterAdd_indices {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} {numeric : Syntax.Core.Numeric element}
    {baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element))}
    {indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape)))}
    {updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))}
    (safe : Safe (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region) :
    Safe indices region :=
  safe.2.1

/-- A safe sparse additive update's updates tensor is safe. -/
@[trust_claim] theorem scatterAdd_updates {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} {numeric : Syntax.Core.Numeric element}
    {baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element))}
    {indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape)))}
    {updates : Syntax.Core.Phrase context (.val (.tensor updateShape element))}
    (safe : Safe (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) region) :
    Safe updates region :=
  safe.2.2

/-- A safe suspension's body is safe. -/
@[trust_claim] theorem thunk_body {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code grade result)}
    (safe : Safe (Syntax.Core.Phrase.thunk body) region) : Safe body region :=
  safe

/-- A safe force's suspension is safe. -/
@[trust_claim] theorem force_child {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.thunk grade result))}
    (safe : Safe (Syntax.Core.Phrase.force child) region) : Safe child region :=
  safe

/-- A safe conditional's condition is safe. -/
@[trust_claim] theorem ite_condition {result : Syntax.Type.Ty}
    {condition : Syntax.Core.Phrase context (.val .bool)}
    {first second : Syntax.Core.Phrase context (.val result)}
    (safe : Safe (Syntax.Core.Phrase.ite condition first second) region) : Safe condition region :=
  safe.1

/-- A safe conditional's first branch is safe on the environments where its
condition holds. -/
@[trust_claim] theorem ite_first {result : Syntax.Type.Ty}
    {condition : Syntax.Core.Phrase context (.val .bool)}
    {first second : Syntax.Core.Phrase context (.val result)}
    (safe : Safe (Syntax.Core.Phrase.ite condition first second) region) :
    Safe first (region.restrict (region.holds (meaningOn condition region safe.ite_condition))) :=
  safe.2.1

/-- A safe conditional's second branch is safe on the environments where its
condition fails. -/
@[trust_claim] theorem ite_second {result : Syntax.Type.Ty}
    {condition : Syntax.Core.Phrase context (.val .bool)}
    {first second : Syntax.Core.Phrase context (.val result)}
    (safe : Safe (Syntax.Core.Phrase.ite condition first second) region) :
    Safe second
      (region.restrict
        (Measure.Set.complement (region.holds (meaningOn condition region safe.ite_condition)))) :=
  safe.2.2

/-- A map over a tensor on a region is the product, over the shape, of its
body's law at each lane of the tensor beside the environment.

The safety premise supplies the input tensor's meaning and the body's law
at every reached tensor entry. A lane is one coordinate of the finite tensor
shape. `product` combines independent body draws at these coordinates, with
the same outer environment, and `ofEntries` assembles the resulting tensor.
The law retains the body's probability or s-finite grade. -/
@[trust_claim] theorem vmapOn_apply {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument)))
    (body : Syntax.Core.Phrase (argument :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.vmap values body) region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.vmap values body) region safe point =
      Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)
        (Space.Tensor.Laws.product grade shape
          (fun index =>
            Hom.comp (meaningOn body _ safe.vmap_body)
              (region.laneMap (meaningOn values region safe.vmap_values) index))
          point) :=
  (rfl)

/-- A fold is safe on a region where its initial code and rows are, and its
step is at every element and state over the region. -/
@[trust_claim] theorem foldM {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Phrase context (.code grade state)}
    {step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)}
    {rows : Syntax.Core.Phrase context (.val (.list element))}
    (initialSafe : Safe initial region) (stepSafe : Safe step ((region.extend state).extend element))
    (rowsSafe : Safe rows region) :
    Safe (Syntax.Core.Phrase.foldM initial step rows) region :=
  ⟨initialSafe, stepSafe, rowsSafe⟩

@[trust_claim] theorem foldM_initial {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Phrase context (.code grade state)}
    {step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)}
    {rows : Syntax.Core.Phrase context (.val (.list element))}
    (safe : Safe (Syntax.Core.Phrase.foldM initial step rows) region) : Safe initial region :=
  safe.1

@[trust_claim] theorem foldM_step {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Phrase context (.code grade state)}
    {step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)}
    {rows : Syntax.Core.Phrase context (.val (.list element))}
    (safe : Safe (Syntax.Core.Phrase.foldM initial step rows) region) :
    Safe step ((region.extend state).extend element) :=
  safe.2.1

@[trust_claim] theorem foldM_rows {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Phrase context (.code grade state)}
    {step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)}
    {rows : Syntax.Core.Phrase context (.val (.list element))}
    (safe : Safe (Syntax.Core.Phrase.foldM initial step rows) region) : Safe rows region :=
  safe.2.2

/-- A fold on a region, at a point: the initial law, then the rest of the fold
over the rows. -/
@[trust_claim] theorem foldMOn_apply {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (initial : Syntax.Core.Phrase context (.code grade state))
    (step : Syntax.Core.Phrase (element :: state :: context) (.code grade state))
    (rows : Syntax.Core.Phrase context (.val (.list element)))
    (safe : Safe (Syntax.Core.Phrase.foldM initial step rows) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.foldM initial step rows) region safe point =
      Space.Fold.foldM grade (meaningOn initial region safe.foldM_initial)
        (meaningOn rows region safe.foldM_rows)
        (Hom.comp (meaningOn step _ safe.foldM_step) (region.foldMap state element)) point :=
  (rfl)

/-- A boolean literal is safe on every region. -/
@[trust_claim] theorem bool (value : Bool) :
    Safe (Syntax.Core.Phrase.bool (context := context) value) region :=
  trivial

/-- An atom literal is safe on every region. -/
@[trust_claim] theorem atom (value : String) :
    Safe (Syntax.Core.Phrase.atom (context := context) value) region :=
  trivial

@[trust_claim] theorem literal {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty)
    (value : form.Carrier) :
    Safe (Syntax.Core.Phrase.literal (context := context) form value) region :=
  trivial

/-- A nullary operation is safe on every region. -/
@[trust_claim] theorem nullary {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result) :
    Safe (Syntax.Core.Phrase.nullary (context := context) op) region :=
  trivial

/-- Failure is safe on every region. -/
@[trust_claim] theorem failOn {result : Syntax.Type.Ty} :
    Safe (Syntax.Core.Phrase.fail (context := context) (result := result)) region :=
  trivial

/-- An atom comparison is safe where both atoms are. -/
@[trust_claim] theorem atomEq {left right : Syntax.Core.Phrase context (.val .atom)}
    (leftSafe : Safe left region) (rightSafe : Safe right region) :
    Safe (Syntax.Core.Phrase.atomEq left right) region :=
  ⟨leftSafe, rightSafe⟩

/-- An index comparison is safe where both indices are. -/
@[trust_claim] theorem indexEq {shape : Syntax.Type.Shape}
    {left right : Syntax.Core.Phrase context (.val (.index shape))} (leftSafe : Safe left region)
    (rightSafe : Safe right region) : Safe (Syntax.Core.Phrase.indexEq left right) region :=
  ⟨leftSafe, rightSafe⟩

/-- Index arithmetic is safe where both indices are. -/
@[trust_claim] theorem indexArith {n m : Nat} (op : Syntax.Core.IndexArith)
    {left : Syntax.Core.Phrase context (.val (.index [n]))}
    {right : Syntax.Core.Phrase context (.val (.index [m]))} (leftSafe : Safe left region)
    (rightSafe : Safe right region) : Safe (Syntax.Core.Phrase.indexArith op left right) region :=
  ⟨leftSafe, rightSafe⟩

/-- A left injection is safe where its payload is. -/
@[trust_claim] theorem inl {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val left)} (childSafe : Safe child region) :
    Safe (Syntax.Core.Phrase.inl (right := right) child) region :=
  childSafe

/-- A right injection is safe where its payload is. -/
@[trust_claim] theorem inr {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val right)} (childSafe : Safe child region) :
    Safe (Syntax.Core.Phrase.inr (left := left) child) region :=
  childSafe

/-- A reduction is safe where its tensor is. -/
@[trust_claim] theorem reduce {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (op : Syntax.Core.Reduction) (numeric : Syntax.Core.Numeric element)
    {child : Syntax.Core.Phrase context (.val (.tensor shape element))}
    (childSafe : Safe child region) : Safe (Syntax.Core.Phrase.reduce op numeric child) region :=
  childSafe

/-- Forcing a suspension is safe where the suspension is. -/
@[trust_claim] theorem force {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.thunk grade result))}
    (childSafe : Safe child region) : Safe (Syntax.Core.Phrase.force child) region :=
  childSafe

/-- A function is safe on a region where its body is safe at every value beside
the region's environments. -/
@[trust_claim] theorem lamOn {argument result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (argument :: context) (.val result)}
    (bodySafe : Safe body (region.extend argument)) : Safe (Syntax.Core.Phrase.lam body) region :=
  bodySafe

/-- A tabulation is safe on a region where its body is safe at every index
beside the region's environments. -/
@[trust_claim] theorem tabulateOn {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (.index shape :: context) (.val element)}
    (bodySafe : Safe body (region.extend (.index shape))) :
    Safe (Syntax.Core.Phrase.tabulate body) region :=
  bodySafe

/-- A superposition is safe on a region where its body is safe at every index
beside the region's environments. -/
@[trust_claim] theorem superpose {index result : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    {body : Syntax.Core.Phrase (index :: context) (.code .sfin result)}
    (bodySafe : Safe body (region.extend index)) :
    Safe (Syntax.Core.Phrase.superpose countable body) region :=
  bodySafe

/-- A memo table is safe on a region where its body is safe at every key beside
the region's environments and its result admits a memo law. -/
@[trust_claim] theorem memOn {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    {body : Syntax.Core.Phrase (key :: context) (.code .prob result)}
    (bodySafe : Safe body (region.extend key))
    (evidence : Space.Memo.MemoResult keyEvidence result) :
    Safe (Syntax.Core.Phrase.mem keyEvidence body) region :=
  ⟨bodySafe, evidence⟩

/-- A recursive table requires a pure closed rank and a probability body safe
at every key and masked handle, with a first-order result. -/
@[trust_claim] theorem memRecOn {key result rankTy : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (order : Syntax.Core.RankType rankTy)
    {rank : Syntax.Core.Val [key] rankTy}
    {body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result}
    (rankPure : Syntax.Core.Pure rank) (evidence : Syntax.FirstOrder result)
    (bodySafe : Safe body ((region.extend (.arrow key (.sum .unit result))).extend key)) :
    Safe (Syntax.Core.Phrase.memRec keyEvidence order rank body) region :=
  ⟨rankPure, evidence, bodySafe⟩

@[trust_claim] theorem memRec_rank {key result rankTy : Syntax.Type.Ty}
    {keyEvidence : Syntax.Core.Key key} {order : Syntax.Core.RankType rankTy}
    {rank : Syntax.Core.Val [key] rankTy}
    {body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result}
    (safe : Safe (Syntax.Core.Phrase.memRec keyEvidence order rank body) region) :
    Syntax.Core.Pure rank := safe.1

@[trust_claim] theorem memRec_evidence {key result rankTy : Syntax.Type.Ty}
    {keyEvidence : Syntax.Core.Key key} {order : Syntax.Core.RankType rankTy}
    {rank : Syntax.Core.Val [key] rankTy}
    {body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result}
    (safe : Safe (Syntax.Core.Phrase.memRec keyEvidence order rank body) region) :
    Syntax.FirstOrder result := safe.2.1

@[trust_claim] theorem memRec_body {key result rankTy : Syntax.Type.Ty}
    {keyEvidence : Syntax.Core.Key key} {order : Syntax.Core.RankType rankTy}
    {rank : Syntax.Core.Val [key] rankTy}
    {body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result}
    (safe : Safe (Syntax.Core.Phrase.memRec keyEvidence order rank body) region) :
    Safe body ((region.extend (.arrow key (.sum .unit result))).extend key) := safe.2.2

/-- A safe recursive memo binder denotes the unique layered table. -/
@[trust_claim] theorem memRecOn_apply {key result rankTy : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (order : Syntax.Core.RankType rankTy)
    (rank : Syntax.Core.Val [key] rankTy)
    (body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result)
    (safe : Safe (Syntax.Core.Phrase.memRec keyEvidence order rank body) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.memRec keyEvidence order rank body) region safe point =
      Space.RecursiveMemo.value keyEvidence safe.memRec_evidence (order.order Carrier.Base.base)
        (fun key => rank.evalV Carrier.Base.base (key, ()))
        (Hom.comp (meaningOn body _ safe.memRec_body)
          (region.foldMap (.arrow key (.sum .unit result)) key)) point := (rfl)

/-- A ranked recursion is safe on a region where its closed rank is safe
everywhere, its initial state is safe on the region, and its body is safe at
every state and masked handle over the region. -/
@[trust_claim] theorem rankFixOn {state result rankTy : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (order : Syntax.Core.RankType rankTy)
    {rank : Syntax.Core.Val [state] rankTy}
    {init : Syntax.Core.Val context state}
    {body : Syntax.Core.Code
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result}
    (rankSafe : Safe rank Measure.Set.univ) (initSafe : Safe init region)
    (bodySafe :
      Safe body
        ((region.extend (.arrow state (.thunk grade (.sum .unit result)))).extend state)) :
    Safe (Syntax.Core.Phrase.rankFix order rank init body) region :=
  ⟨rankSafe, initSafe, bodySafe⟩

@[trust_claim] theorem rankFix_rank {state result rankTy : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {order : Syntax.Core.RankType rankTy}
    {rank : Syntax.Core.Val [state] rankTy}
    {init : Syntax.Core.Val context state}
    {body : Syntax.Core.Code
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result}
    (safe : Safe (Syntax.Core.Phrase.rankFix order rank init body) region) :
    Safe rank Measure.Set.univ :=
  safe.1

@[trust_claim] theorem rankFix_init {state result rankTy : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {order : Syntax.Core.RankType rankTy}
    {rank : Syntax.Core.Val [state] rankTy}
    {init : Syntax.Core.Val context state}
    {body : Syntax.Core.Code
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result}
    (safe : Safe (Syntax.Core.Phrase.rankFix order rank init body) region) :
    Safe init region :=
  safe.2.1

@[trust_claim] theorem rankFix_body {state result rankTy : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {order : Syntax.Core.RankType rankTy}
    {rank : Syntax.Core.Val [state] rankTy}
    {init : Syntax.Core.Val context state}
    {body : Syntax.Core.Code
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result}
    (safe : Safe (Syntax.Core.Phrase.rankFix order rank init body) region) :
    Safe body ((region.extend (.arrow state (.thunk grade (.sum .unit result)))).extend state) :=
  safe.2.2

/-- A ranked recursion on a region, at a point: `rankFixValue` of its rank,
initial state, and body. -/
@[trust_claim] theorem rankFixOn_apply {state result rankTy : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (order : Syntax.Core.RankType rankTy)
    (rank : Syntax.Core.Val [state] rankTy)
    (init : Syntax.Core.Val context state)
    (body : Syntax.Core.Code
      (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result)
    (safe : Safe (Syntax.Core.Phrase.rankFix order rank init body) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.rankFix order rank init body) region safe point =
      Space.Ranking.rankFixValue order grade
        (Hom.comp (meaningOn rank Measure.Set.univ safe.rankFix_rank)
          (Region.closedState state))
        (meaningOn init region safe.rankFix_init)
        (Hom.comp (meaningOn body _ safe.rankFix_body)
          (region.foldMap (.arrow state (.thunk grade (.sum .unit result))) state)) point :=
  (rfl)

/-- A safe superposition's body is safe at every index beside the region's
environments. -/
@[trust_claim] theorem superpose_body {index result : Syntax.Type.Ty}
    {countable : Syntax.Core.Key index}
    {body : Syntax.Core.Phrase (index :: context) (.code .sfin result)}
    (safe : Safe (Syntax.Core.Phrase.superpose countable body) region) :
    Safe body (region.extend index) :=
  safe

/-- A superposition on a region superposes its body's law at every index
beside the environment.

`countable` represents the index type by countably many keys. The safety
premise supplies the body's s-finite law at every index beside each allowed
environment. `superposeValue` sums those laws, without dividing by the number
of indices or normalizing their total mass. -/
@[trust_claim] theorem superposeOn_apply {index result : Syntax.Type.Ty}
    (countable : Syntax.Core.Key index)
    (body : Syntax.Core.Phrase (index :: context) (.code .sfin result))
    (safe : Safe (Syntax.Core.Phrase.superpose countable body) region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.superpose countable body) region safe point =
      Space.Countable.superposeValue countable
        (Hom.comp (meaningOn body _ safe.superpose_body) (region.extendMap index)) point :=
  (rfl)

/-- A safe memo table's body is safe at every key beside the region's
environments. -/
@[trust_claim] theorem mem_body {key result : Syntax.Type.Ty} {keyEvidence : Syntax.Core.Key key}
    {body : Syntax.Core.Phrase (key :: context) (.code .prob result)}
    (safe : Safe (Syntax.Core.Phrase.mem keyEvidence body) region) :
    Safe body (region.extend key) :=
  safe.1

/-- A safe memo table's result admits a memo law. -/
@[trust_claim] theorem mem_evidence {key result : Syntax.Type.Ty}
    {keyEvidence : Syntax.Core.Key key}
    {body : Syntax.Core.Phrase (key :: context) (.code .prob result)}
    (safe : Safe (Syntax.Core.Phrase.mem keyEvidence body) region) :
    Space.Memo.MemoResult keyEvidence result :=
  safe.2

/-- A memo table on a region is the selected memo construction of its body's
law at every key beside the environment.

`keyEvidence` provides the countable key representation. The safety premise
supplies the memo construction's required evidence and a probability meaning
for `body` at every key beside each allowed outer environment. The selected
construction produces a random lookup function whose entries have those laws.
`extendMap` forms the key/environment pairs used to read the body. -/
@[trust_claim] theorem memOn_apply {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (body : Syntax.Core.Phrase (key :: context) (.code .prob result))
    (safe : Safe (Syntax.Core.Phrase.mem keyEvidence body) region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.mem keyEvidence body) region safe point =
      Space.Memo.selectedMemValue keyEvidence safe.mem_evidence
        (Hom.comp (meaningOn body _ safe.mem_body) (region.extendMap key)) point :=
  (rfl)

/-- A value case split is safe where its scrutinee is and each branch is safe on
the environments, beside their payloads, at which the scrutinee selects it. -/
@[trust_claim] theorem valueSumCasesOn {left right result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.val result)}
    {second : Syntax.Core.Phrase (right :: context) (.val result)}
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (meaningOn scrutinee region scrutineeSafe)))
    (secondSafe : Safe second (region.rightCases (meaningOn scrutinee region scrutineeSafe))) :
    Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region :=
  ⟨scrutineeSafe, firstSafe, secondSafe⟩

/-- A conditional is safe where its condition is and each branch is safe on the
environments at which the condition selects it. -/
@[trust_claim] theorem iteOn {result : Syntax.Type.Ty}
    {condition : Syntax.Core.Phrase context (.val .bool)}
    {first second : Syntax.Core.Phrase context (.val result)}
    (conditionSafe : Safe condition region)
    (firstSafe : Safe first
      (region.restrict (region.holds (meaningOn condition region conditionSafe))))
    (secondSafe : Safe second
      (region.restrict
        (Measure.Set.complement (region.holds (meaningOn condition region conditionSafe))))) :
    Safe (Syntax.Core.Phrase.ite condition first second) region :=
  ⟨conditionSafe, firstSafe, secondSafe⟩

/-- Promoted code is safe on a region when its body is and has mass one at
every point of the region. -/
@[trust_claim] theorem promoteOn {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} {region : Region context}
    (bodySafe : Safe body region)
    (probability : ∀ point : region.space.Carrier,
      Measure.Measure.IsProbability (meaningOn body region bodySafe point).val) :
    Safe (Syntax.Core.Code.promote body) region :=
  ⟨bodySafe, probability⟩

/-- Promoted code is safe on a region only where its body is. -/
@[trust_claim] theorem promote_body {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} {region : Region context}
    (safe : Safe (Syntax.Core.Code.promote body) region) : Safe body region :=
  safe.1

/-- Promoted code is safe on a region only where its body has mass one at every
point. -/
@[trust_claim] theorem promote_probability {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} {region : Region context}
    (safe : Safe (Syntax.Core.Code.promote body) region) (point : region.space.Carrier) :
    Measure.Measure.IsProbability (meaningOn body region (Safe.promote_body safe) point).val :=
  safe.2 point

/-- A safe `fix`'s initial state is safe. -/
@[trust_claim] theorem fix_init {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {region : Region context} (safe : Safe (.fix init body) region) : Safe init region :=
  safe.1

/-- The condition `fix` holds: an invariant, measurable over the region, that
holds the initial points and on which the body's positive reading exists. -/
abbrev FixHeld {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    (init : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    (region : Region context) (safe : Safe init region) : Prop :=
  ∃ invariant : Invariant state context,
    invariant.MeasurableOver region ∧
      (∀ point, invariant (((denoteOn init region).get safe).toFun point, point.val)) ∧
      (fixChild (FixScope.root state result context) body (denoteOn body invariant.body)
        (fixRead body (FixScope.root state result context) invariant invariant.body)).Dom

/-- A `fix` is safe where its initial state is and the condition `fix` holds. -/
@[trust_claim] theorem fixOn {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {region : Region context} (initSafe : Safe init region)
    (held : FixHeld init body region initSafe) : Safe (Syntax.Core.Phrase.fix init body) region :=
  ⟨initSafe, held⟩

/-- A safe `fix` holds the condition `fix` at its initial state's safety. -/
@[trust_claim] theorem fix_held {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {region : Region context} (safe : Safe (Syntax.Core.Phrase.fix init body) region) :
    FixHeld init body region (Safe.fix_init safe) :=
  safe.2

/-- The total normalizer is safe wherever its body is: no further mass
condition. -/
@[trust_claim] theorem normalizeTotal {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} {region : Region context}
    (bodySafe : Safe body region) : Safe (Syntax.Core.Code.normalizeTotal body) region :=
  bodySafe

/-- A safe total normalizer's body is safe. -/
@[trust_claim] theorem normalizeTotal_body {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result}
    (safe : Safe (Syntax.Core.Code.normalizeTotal body) region) : Safe body region :=
  safe


end Rules

end RePPL.Ch.Meaning.Safe
