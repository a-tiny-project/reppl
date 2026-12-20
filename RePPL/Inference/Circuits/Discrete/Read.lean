module

public import RePPL.Inference.Circuits.Discrete.Plain
public import RePPL.Ch.Syntax.Walk
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete

open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-! Recognition of the discrete fragment, and a program's circuit, by one walk
over its phrase. `Fragment.circuit?` is a `Phrase.walk` whose results are tags
and plain emitters, so a kernel reduces it as it reduces a fold.
`Fragment.recognize` is the same walk with the evidence beside each tag: the
fragment grammar's evidence that the program is a fragment, from which
`Fragment.compile` builds the circuit with the proof of what it means. A kernel
that reduces either of those does work that grows with the proofs and the
indices they carry. `Fragment.recognize_spec` states that where `circuit?`
answers, `recognize` finds a fragment and that fragment compiles to the circuit
answered, so a kernel that has the circuit by `circuit?` reduces neither.

The walk takes the number of the fragment's own binders above a phrase, as the
grammar does: a finite variable is read only when the fragment bound it.

The walk reads the whole fragment grammar. A draw is the categorical code bound
to what follows: the walk reads the table its weights are, and asks
`Categorical.Code.tail?` whether the code beneath the weights is the
categorical code's, which is a question about that phrase and not about what
the walk reads of it. -/

namespace Plain

/-- What the walk has read of a phrase: nothing, a part of a fragment that is
not one itself, or an emitter. -/
inductive Seen where
  | none
  | unit
  | inlUnit
  | inrUnit
  | real (place : Nat) (domain : Domain)
  | literalReal (domain : Domain)
  | threshold
  | uniform
  | noArguments
  | flipBody
  | boolean (emit : Reader)
  | finite (count : Nat) (emit : Gatherer)
  | output (emit : Gatherer)
  | choice (emit : Reader)
  | table {ty : Ty} {place : LiteralPlace} (form : LiteralForm place ty)
      (candidates : List form.Carrier) (count : Nat) (select : Selector)
  | weights (count : Nat) (rows : List (List Run.Stick)) (select : Selector)
  | call (count : Nat) (rows : List (List Run.Stick)) (select : Selector)
  | weight (emit : Weigher)
  | score (emit : Weigher)
  | code (emit : Emitter)

/-- A finite variable, read when the fragment bound it. -/
def laneAt (place depth count : Nat) : Seen :=
  cond (Nat.blt place depth) (.finite count (lane place)) .none

def seenVar (place depth : Nat) : Ty → Seen
  | .bool => .boolean (lookup place)
  | .real domain => .real place domain
  | .index [count] => laneAt place depth count
  | _ => .none

def seenLiteral : {ty : Ty} → (form : LiteralForm .top ty) → form.Carrier → Seen
  | _, .bool, value => .boolean (literal value)
  | _, .real domain, _ => .literalReal domain
  | _, .index [count], value =>
      .finite count (numeral (Fragment.digits (Fragment.bitWidth count) value.1.val))
  | _, .tensor shape element, value => .table (.tensor shape element) [value] 1 chosenLiteral
  | _, _, _ => .none

def lookupAt {place : LiteralPlace} {element : Ty} (extent : Nat)
    (form : LiteralForm .entry element)
    (candidates : List (LiteralForm.tensor (place := place) [extent] form).Carrier) (count : Nat)
    (select : Selector) : Seen → Seen
  | .finite _ index =>
      .table form
        (candidates.flatMap fun tensor =>
          (List.finRange extent).map fun coordinate => tensor coordinate)
        (count * extent) (chosenLookup count extent index select)
  | _ => .none

/-- A table read at a finite value. -/
def seenLookup : Seen → Seen → Seen
  | .table (.tensor [extent] form) candidates count select, index =>
      lookupAt extent form candidates count select index
  | _, _ => .none

/-- A table returned: the weights of a draw, when its form is a row's. -/
def weightsOf : {ty : Ty} → {place : LiteralPlace} → (form : LiteralForm place ty) →
    List form.Carrier → Selector → Seen
  | _, _, .tensor [count] (.real .nonneg), candidates, select =>
      .weights count (candidates.map fun row => Run.Stick.ofRow row) select
  | _, _, _, _, _ => .none

def indexEqRight (left : Gatherer) : Seen → Seen
  | .finite _ right => .boolean (equal left right)
  | _ => .none

def seenIndexEq : Seen → Seen → Seen
  | .finite _ left, right => indexEqRight left right
  | _, _ => .none

def finiteOutput (emit : Gatherer) : Nat → Seen
  | 0 => .none
  | _ + 1 => .output emit

/-- A phrase read as a return: the unit, a Boolean, a finite value of a type
that has one, or a pair of returns. -/
def outputOf : Seen → Seen
  | .unit => .output nothing
  | .boolean value => .output (one value)
  | .finite count emit => finiteOutput emit count
  | .output emit => .output emit
  | _ => .none

def pairRight (first : Gatherer) : Seen → Seen
  | .output second => .output (both first second)
  | _ => .none

def pairOf : Seen → Seen → Seen
  | .output first, second => pairRight first second
  | _, _ => .none

def seenPair (left right : Seen) : Seen :=
  pairOf (outputOf left) (outputOf right)

def seenInl : Seen → Seen
  | .unit => .inlUnit
  | _ => .none

def seenInr : Seen → Seen
  | .unit => .inrUnit
  | _ => .none

def iteChoice (condition : Reader) : Seen → Seen
  | .inrUnit => .choice condition
  | _ => .none

def iteBoolean (condition left : Reader) : Seen → Seen
  | .boolean right => .boolean (mux condition left right)
  | _ => .none

def weightReal : Domain → Seen
  | .nonneg => .weight leaf
  | _ => .none

/-- A phrase read as a weight: a nonnegative literal or variable is a leaf. -/
def weightOf : Seen → Seen
  | .real _ domain => weightReal domain
  | .literalReal domain => weightReal domain
  | .weight emit => .weight emit
  | _ => .none

def iteWeigh (condition : Reader) (high : Weigher) : Seen → Seen
  | .weight low => .weight (weigh condition high low)
  | _ => .none

def iteWeight (condition : Reader) : Seen → Seen → Seen
  | .weight high, low => iteWeigh condition high low
  | _, _ => .none

def iteLeft (condition : Reader) : Seen → Seen → Seen
  | .boolean left, right => iteBoolean condition left right
  | .inlUnit, right => iteChoice condition right
  | left, right => iteWeight condition (weightOf left) (weightOf right)

def seenIte : Seen → Seen → Seen → Seen
  | .boolean condition, left, right => iteLeft condition left right
  | _, _, _ => .none

def isLt : {left right result : Ty} → BinaryOp left right result → Seen
  | _, _, _, .lt .unitInterval => .threshold
  | _, _, _, _ => .none

def ltRight {left right result : Ty} (op : BinaryOp left right result) : Seen → Seen
  | .literalReal _ => isLt op
  | .real (_ + 1) _ => isLt op
  | _ => .none

def seenBinary {left right result : Ty} (op : BinaryOp left right result) : Seen → Seen → Seen
  | .real 0 _, right => ltRight op right
  | _, _ => .none

def retOf : Seen → Seen
  | .output emit => .code (returned emit)
  | _ => .none

def seenRet : Seen → Seen
  | .threshold => .flipBody
  | .table form candidates _ select => weightsOf form candidates select
  | value => retOf (outputOf value)

def primUniform : Seen → Seen
  | .noArguments => .uniform
  | _ => .none

def seenPrim : Prim → Seen → Seen
  | .uniform, arguments => primUniform arguments
  | _, _ => .none

def scoreOf : Seen → Seen
  | .weight emit => .score emit
  | _ => .none

def seenScore (weight : Seen) : Seen :=
  scoreOf (weightOf weight)

def seenLift : Seen → Seen
  | .code emit => .code emit
  | _ => .none

def flipOf : Seen → Seen
  | .flipBody => .code coin
  | _ => .none

def bindBody (first : Emitter) : Seen → Seen
  | .code body => .code (bound first body)
  | _ => .none

def bindBoolean (first : Emitter) (body : Seen) : Ty → Seen
  | .bool => bindBody first body
  | _ => .none

def scoreBody (weight : Weigher) : Seen → Seen
  | .code body => .code (scored weight body)
  | _ => .none

/-- Returned weights bound to the code beneath the categorical code's. -/
def callOf (count : Nat) (rows : List (List Run.Stick)) (select : Selector) (isTail : Bool) :
    Seen :=
  cond isTail (.call count rows select) .none

def drawBody (count : Nat) (rows : List (List Run.Stick)) (select : Selector) : Seen → Seen
  | .code body => .code (draw count rows select body)
  | _ => .none

def seenBind (first : Ty) (isTail : Bool) : Seen → Seen → Seen
  | .uniform, body => flipOf body
  | .score weight, body => scoreBody weight body
  | .weights count rows select, _ => callOf count rows select isTail
  | .call count rows select, body => drawBody count rows select body
  | .code emit, body => bindBoolean emit body first
  | _, _ => .none

def casesRight (condition : Reader) (left : Emitter) : Seen → Seen
  | .code right => .code (branch condition left right)
  | _ => .none

def casesLeft (condition : Reader) : Seen → Seen → Seen
  | .code left, right => casesRight condition left right
  | _, _ => .none

def casesProb (condition : Reader) (left right : Seen) : Grade → Seen
  | .prob => casesLeft condition left right
  | .sfin => .none

def seenCases (grade : Grade) : Seen → Seen → Seen → Seen
  | .choice condition, left, right => casesProb condition left right grade
  | _, _, _ => .none

/-- The walk: each constructor of a fragment's grammar to its emitter, and
every other to nothing, at the number of the fragment's binders above it. -/
def algebra : Phrase.Algebra (fun _ _ _ => Nat → Seen) where
  var := fun {_} {ty} bound depth => seenVar (Fragment.position bound) depth ty
  unit := fun _ => .unit
  atomEq := fun _ _ _ _ _ => .none
  indexEq := fun _ _ left right depth => seenIndexEq (left depth) (right depth)
  indexArith := fun _ _ _ _ _ _ => .none
  literal := fun form value _ => seenLiteral form value
  pair := fun _ _ left right depth => seenPair (left depth) (right depth)
  projectFirst := fun _ _ _ => .none
  projectSecond := fun _ _ _ => .none
  inl := fun _ child depth => seenInl (child depth)
  inr := fun _ child depth => seenInr (child depth)
  valueSumCases := fun _ _ _ _ _ _ _ => .none
  lam := fun _ _ _ => .none
  app := fun _ _ _ _ _ => .none
  ite := fun _ _ _ condition left right depth =>
    seenIte (condition depth) (left depth) (right depth)
  nullary := fun _ _ => .none
  unary := fun _ _ _ _ => .none
  binary := fun op _ _ left right depth => seenBinary op (left depth) (right depth)
  reduce := fun _ _ _ _ _ => .none
  tabulate := fun _ _ _ => .none
  tensorIndex := fun _ _ tensor index depth => seenLookup (tensor depth) (index depth)
  dotGeneral := fun _ _ _ _ _ _ _ _ => .none
  scatterAdd := fun _ _ _ _ _ _ _ _ => .none
  roll := fun _ _ _ => .none
  unroll := fun _ _ _ _ => .none
  fold := fun _ _ _ _ _ _ => .none
  argsNil := fun _ => .noArguments
  argsCons := fun _ _ _ _ _ => .none
  ret := fun _ value depth => seenRet (value depth)
  prim := fun primitive _ arguments depth => seenPrim primitive (arguments depth)
  lift := fun _ body depth => seenLift (body depth)
  bind := fun {_} {first} {_} {_} {_} _ code source body depth =>
    seenBind first (Distributions.Categorical.Code.tail? code).isSome (source depth)
      (body (depth + 1))
  score := fun _ weight depth => seenScore (weight depth)
  sumCases := fun {_} {_} {_} {_} {grade} _ _ _ scrutinee left right depth =>
    seenCases grade (scrutinee depth) (left (depth + 1)) (right (depth + 1))
  superpose := fun _ _ _ _ => .none
  mem := fun _ _ _ _ => .none
  memRec := fun _ _ _ _ _ _ _ => .none
  vmap := fun _ _ _ _ _ => .none
  thunk := fun _ _ _ => .none
  force := fun _ _ _ => .none
  promote := fun _ _ _ => .none
  fail := fun _ => .none
  fix := fun _ _ _ _ _ => .none
  rankFix := fun _ _ _ _ _ _ _ _ => .none
  foldM := fun _ _ _ _ _ _ _ => .none
  normalizeTotal := fun _ _ _ => .none

/-- The circuit a tag stands for, when it is a fragment's. -/
def Seen.circuit? (length : Nat) : Seen → Option Circuit
  | .code emit => some (circuit length emit)
  | _ => Option.none

/-- What a tag says of the phrase it was read from, within `depth` of the
fragment's own binders. An emitter is the plain emitter of evidence the
fragment grammar holds for the phrase. -/
inductive Evidence (depth : Nat) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Seen → Type where
  | none {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment} :
      Evidence depth phrase .none
  | unit {context : Ctx} : Evidence depth (Phrase.unit (context := context)) .unit
  | inlUnit {context : Ctx} {right : Ty} :
      Evidence depth (Phrase.inl (right := right) (Phrase.unit (context := context))) .inlUnit
  | inrUnit {context : Ctx} {left : Ty} :
      Evidence depth (Phrase.inr (left := left) (Phrase.unit (context := context))) .inrUnit
  | real {context : Ctx} (domain : Domain) (bound : Var context (.real domain)) :
      Evidence depth (Phrase.var bound) (.real (Fragment.position bound) domain)
  | literalReal {context : Ctx} (domain : Domain)
      (value : (LiteralForm.real (place := .top) domain).Carrier) :
      Evidence depth (Phrase.literal (context := context) (.real domain) value)
        (.literalReal domain)
  | threshold {context : Ctx}
      {threshold : Val (.real .unitInterval :: context) (.real .unitInterval)} :
      Fragment.Threshold threshold →
      Evidence depth (Val.lt .unitInterval (Val.var .head) threshold) .threshold
  | uniform {context : Ctx} : Evidence depth (Uniform (context := context)) .uniform
  | noArguments {context : Ctx} :
      Evidence depth (Phrase.argsNil (context := context)) .noArguments
  | flipBody {context : Ctx}
      {threshold : Val (.real .unitInterval :: context) (.real .unitInterval)} :
      Fragment.Threshold threshold →
      Evidence depth (Code.ret (Val.lt .unitInterval (Val.var .head) threshold)) .flipBody
  | boolean {context : Ctx} {value : Val context .bool}
      (expression : Fragment.Boolean depth value) :
      Evidence depth value (.boolean expression.plain)
  | finite {context : Ctx} (count : Nat) {value : Val context (.index [count])}
      (expression : Fragment.Finite depth value) :
      Evidence depth value (.finite count expression.plain)
  | output {context : Ctx} {ty : Ty} {value : Val context ty}
      (output : Fragment.Output depth value) : Evidence depth value (.output output.plain)
  | choice {context : Ctx} {condition : Val context .bool}
      (expression : Fragment.Boolean depth condition) :
      Evidence depth
        (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit) :
          Val context (.sum .unit .unit))
        (.choice expression.plain)
  | table {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
      {value : Val context ty} (table : Fragment.Table depth form value) :
      Evidence depth value (.table form table.candidates table.count table.plain)
  | weights {context : Ctx} {count : Nat} {place : LiteralPlace}
      {weights : Val context (.tensor [count] (.real .nonneg))}
      (table : Fragment.Table depth (Fragment.rowForm place count) weights) :
      Evidence depth (Code.ret weights) (.weights count table.rows table.plain)
  | call {context : Ctx} {count : Nat} (lanes : NeZero count) {place : LiteralPlace}
      {weights : Val context (.tensor [count] (.real .nonneg))}
      (table : Fragment.Table depth (Fragment.rowForm place count) weights) :
      Evidence depth (@Distributions.Categorical.Code.code context count lanes weights)
        (.call count table.rows table.plain)
  | weight {context : Ctx} {weight : Val context (.real .nonneg)}
      (expression : Fragment.Weight depth weight) :
      Evidence depth weight (.weight expression.plain)
  | score {context : Ctx} {weight : Val context (.real .nonneg)}
      (expression : Fragment.Weight depth weight) :
      Evidence depth (Code.score weight) (.score expression.plain)
  | code {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
      (fragment : Fragment.Within depth source) : Evidence depth source (.code fragment.plain)

namespace Evidence

variable {depth : Nat} {context : Ctx}

/-- Evidence made from what a search finds, and none where it finds nothing. -/
def guardedSome {found : Type} {judgment : Judgment} {phrase : Phrase context judgment}
    {seen : Seen} :
    (search : Option found) → (found → Evidence depth phrase seen) →
      Evidence depth phrase (cond search.isSome seen .none)
  | some value, make => make value
  | Option.none, _ => .none

/-- Evidence found where a test holds, and none where it does not. -/
def guarded {judgment : Judgment} {phrase : Phrase context judgment} {seen : Seen} :
    (test : Bool) → (test = true → Evidence depth phrase seen) →
      Evidence depth phrase (cond test seen .none)
  | true, found => found rfl
  | false, _ => .none

def ofLane {count : Nat} (bound : Var context (.index [count])) :
    Evidence depth (Phrase.var bound) (laneAt (Fragment.position bound) depth count) :=
  guarded (Nat.blt (Fragment.position bound) depth) fun inside =>
    .finite count (.var bound (Nat.le_of_ble_eq_true inside))

def ofVar {ty : Ty} (bound : Var context ty) :
    Evidence depth (Phrase.var bound) (seenVar (Fragment.position bound) depth ty) := by
  cases ty with
  | bool => exact .boolean (.var bound)
  | real domain => exact .real domain bound
  | index shape =>
      cases shape with
      | nil => exact .none
      | cons count rest =>
          cases rest with
          | nil => exact ofLane bound
          | cons _ _ => exact .none
  | _ => exact .none

def ofLiteral {ty : Ty} (form : LiteralForm .top ty) (value : form.Carrier) :
    Evidence depth (Phrase.literal (context := context) form value) (seenLiteral form value) := by
  cases form with
  | bool => exact .boolean (.literal value)
  | real domain => exact .literalReal domain value
  | index shape =>
      cases shape with
      | nil => exact .none
      | cons count rest =>
          cases rest with
          | nil => exact .finite count (.literal value)
          | cons _ _ => exact .none
  | tensor shape element => exact .table (.literal _ value)
  | _ => exact .none

def ofLookup {shape : RePPL.Ch.Syntax.Type.Shape} {element : Ty}
    {tensor : Phrase context (.val (.tensor shape element))}
    {index : Phrase context (.val (.index shape))} {seenTensor seenIndex : Seen}
    (found : Evidence depth tensor seenTensor) (position : Evidence depth index seenIndex) :
    Evidence depth (Phrase.tensorIndex tensor index) (seenLookup seenTensor seenIndex) := by
  cases found with
  | @table _ _ _ form _ table =>
      cases form with
      | tensor shape entry =>
          cases shape with
          | nil => exact .none
          | cons extent rest =>
              cases rest with
              | nil =>
                  cases position with
                  | finite _ expression => exact .table (.lookup table expression)
                  | _ => exact .none
              | cons _ _ => exact .none
  | _ => exact .none

def ofWeights {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : Val context ty} (table : Fragment.Table depth form value) :
    Evidence depth (Phrase.ret value) (weightsOf form table.candidates table.plain) := by
  cases form with
  | tensor shape entry =>
      cases shape with
      | nil => exact .none
      | cons count rest =>
          cases rest with
          | nil =>
              cases entry with
              | real domain =>
                  cases domain with
                  | nonneg => exact .weights table
                  | _ => exact .none
              | _ => exact .none
          | cons _ _ => exact .none
  | _ => exact .none

def ofTail {count : Nat} {place : LiteralPlace}
    {weights : Val context (.tensor [count] (.real .nonneg))} {grade : Grade} {result : Ty}
    {body : Code (.tensor [count] (.real .nonneg) :: context) grade result}
    (table : Fragment.Table depth (Fragment.rowForm place count) weights)
    (tail : Distributions.Categorical.Code.Tail body) :
    Evidence depth (Phrase.bind (Phrase.ret weights) body)
      (.call count table.rows table.plain) := by
  obtain ⟨found, nonzero, sameBound, rfl, rfl, same⟩ := tail
  cases sameBound
  cases eq_of_heq same
  exact .call nonzero table

def ofIndexEq {shape : RePPL.Ch.Syntax.Type.Shape}
    {left right : Phrase context (.val (.index shape))} {seenLeft seenRight : Seen}
    (first : Evidence depth left seenLeft) (second : Evidence depth right seenRight) :
    Evidence depth (Phrase.indexEq left right) (seenIndexEq seenLeft seenRight) := by
  cases first with
  | finite _ expression =>
      cases second with
      | finite _ other => exact .boolean (.equal expression other)
      | _ => exact .none
  | _ => exact .none

def ofOutput {ty : Ty} {value : Phrase context (.val ty)} {seen : Seen}
    (evidence : Evidence depth value seen) : Evidence depth value (outputOf seen) := by
  cases evidence with
  | unit => exact .output .unit
  | boolean expression => exact .output (.bool expression)
  | finite count expression =>
      cases count with
      | zero => exact .none
      | succ count => exact .output (.finite ⟨Nat.succ_ne_zero count⟩ expression)
  | output output => exact .output output
  | _ => exact .none

def ofPairOf {leftTy rightTy : Ty} {left : Phrase context (.val leftTy)}
    {right : Phrase context (.val rightTy)} {seenLeft seenRight : Seen}
    (first : Evidence depth left seenLeft) (second : Evidence depth right seenRight) :
    Evidence depth (Phrase.pair left right) (pairOf seenLeft seenRight) := by
  cases first with
  | output head =>
      cases second with
      | output tail => exact .output (.pair head tail)
      | _ => exact .none
  | _ => exact .none

def ofPair {leftTy rightTy : Ty} {left : Phrase context (.val leftTy)}
    {right : Phrase context (.val rightTy)} {seenLeft seenRight : Seen}
    (first : Evidence depth left seenLeft) (second : Evidence depth right seenRight) :
    Evidence depth (Phrase.pair left right) (seenPair seenLeft seenRight) :=
  ofPairOf first.ofOutput second.ofOutput

def ofInl {left right : Ty} {child : Phrase context (.val left)} {seen : Seen}
    (evidence : Evidence depth child seen) :
    Evidence depth (Phrase.inl (right := right) child) (seenInl seen) := by
  cases evidence with
  | unit => exact .inlUnit
  | _ => exact .none

def ofInr {left right : Ty} {child : Phrase context (.val right)} {seen : Seen}
    (evidence : Evidence depth child seen) :
    Evidence depth (Phrase.inr (left := left) child) (seenInr seen) := by
  cases evidence with
  | unit => exact .inrUnit
  | _ => exact .none

def ofWeight {ty : Ty} {value : Phrase context (.val ty)} {seen : Seen}
    (evidence : Evidence depth value seen) : Evidence depth value (weightOf seen) := by
  cases evidence with
  | real domain bound =>
      cases domain with
      | nonneg => exact .weight (.parameter bound)
      | _ => exact .none
  | literalReal domain value =>
      cases domain with
      | nonneg => exact .weight (.literal value)
      | _ => exact .none
  | weight expression => exact .weight expression
  | _ => exact .none

def ofIteWeight {result : Ty} {condition : Phrase context (.val .bool)}
    {left right : Phrase context (.val result)} {seenLeft seenRight : Seen}
    (expression : Fragment.Boolean depth condition)
    (high : Evidence depth left seenLeft) (low : Evidence depth right seenRight) :
    Evidence depth (Phrase.ite condition left right)
      (iteWeight expression.plain seenLeft seenRight) := by
  cases high with
  | weight first =>
      cases low with
      | weight second => exact .weight (.ite expression first second)
      | _ => exact .none
  | _ => exact .none

def ofIte {result : Ty} {condition : Phrase context (.val .bool)}
    {left right : Phrase context (.val result)} {seenCondition seenLeft seenRight : Seen}
    (tested : Evidence depth condition seenCondition) (high : Evidence depth left seenLeft)
    (low : Evidence depth right seenRight) :
    Evidence depth (Phrase.ite condition left right)
      (seenIte seenCondition seenLeft seenRight) := by
  cases tested with
  | boolean expression =>
      have highWeight := high.ofWeight
      have lowWeight := low.ofWeight
      cases high with
      | boolean first =>
          cases low with
          | boolean second => exact .boolean (.ite expression first second)
          | _ => exact .none
      | inlUnit =>
          cases low with
          | inrUnit => exact .choice expression
          | _ => exact .none
      | _ => exact ofIteWeight expression highWeight lowWeight
  | _ => exact .none

def ofBinary {left right result : Ty} (op : BinaryOp left right result)
    {first : Phrase context (.val left)} {second : Phrase context (.val right)}
    {seenFirst seenSecond : Seen} (drawn : Evidence depth first seenFirst)
    (compared : Evidence depth second seenSecond) :
    Evidence depth (Phrase.binary op first second) (seenBinary op seenFirst seenSecond) := by
  cases drawn with
  | real _ bound =>
      cases bound with
      | head =>
          cases compared with
          | literalReal _ value =>
              cases op with
              | lt =>
                  cases ‹Domain› with
                  | unitInterval => exact .threshold (.literal value)
                  | _ => exact .none
              | _ => exact .none
          | real _ parameter =>
              cases parameter with
              | head => exact .none
              | tail parameter =>
                  cases op with
                  | lt =>
                      cases ‹Domain› with
                      | unitInterval => exact .threshold (.parameter parameter)
                      | _ => exact .none
                  | _ => exact .none
          | _ => exact .none
      | tail _ => exact .none
  | _ => exact .none

def ofRetOf {result : Ty} {value : Phrase context (.val result)} {seen : Seen}
    (evidence : Evidence depth value seen) :
    Evidence depth (Phrase.ret value) (retOf seen) := by
  cases evidence with
  | output output => exact .code (.ret output)
  | _ => exact .none

def ofRet {result : Ty} {value : Phrase context (.val result)} {seen : Seen}
    (evidence : Evidence depth value seen) :
    Evidence depth (Phrase.ret value) (seenRet seen) := by
  have returned := ofRetOf evidence.ofOutput
  cases evidence with
  | threshold threshold => exact .flipBody threshold
  | table table => exact ofWeights table
  | _ => exact returned

def ofUniform {arguments : Phrase context (.args [])} {seen : Seen}
    (evidence : Evidence depth arguments seen) :
    Evidence depth (Phrase.prim .uniform arguments) (primUniform seen) := by
  cases evidence with
  | noArguments => exact .uniform
  | _ => exact .none

def ofPrim (primitive : Prim) {arguments : Phrase context (.args primitive.parameters)}
    {seen : Seen} (evidence : Evidence depth arguments seen) :
    Evidence depth (Phrase.prim primitive arguments) (seenPrim primitive seen) := by
  cases primitive with
  | uniform => exact ofUniform evidence
  | require _ => exact .none

def ofScoreOf {weight : Phrase context (.val (.real .nonneg))} {seen : Seen}
    (leaves : Evidence depth weight seen) :
    Evidence depth (Phrase.score weight) (scoreOf seen) := by
  cases leaves with
  | weight expression => exact .score expression
  | _ => exact .none

def ofScore {weight : Phrase context (.val (.real .nonneg))} {seen : Seen}
    (evidence : Evidence depth weight seen) :
    Evidence depth (Phrase.score weight) (seenScore seen) :=
  ofScoreOf evidence.ofWeight

def ofLift {result : Ty} {body : Phrase context (.code .prob result)} {seen : Seen}
    (evidence : Evidence depth body seen) :
    Evidence depth (Phrase.lift body) (seenLift seen) := by
  cases evidence with
  | code fragment => exact .code (.lift fragment)
  | _ => exact .none

def ofBind {first result : Ty} {left right : Grade} {source : Phrase context (.code left first)}
    {body : Phrase (first :: context) (.code right result)} {seenSource seenBody : Seen}
    (head : Evidence depth source seenSource) (tail : Evidence (depth + 1) body seenBody) :
    Evidence depth (Phrase.bind source body)
      (seenBind first (Distributions.Categorical.Code.tail? body).isSome seenSource seenBody) := by
  cases head with
  | uniform =>
      cases tail with
      | flipBody threshold => exact .code (.flip threshold)
      | _ => exact .none
  | score expression =>
      cases tail with
      | code rest => exact .code (.score expression rest)
      | _ => exact .none
  | weights table =>
      exact guardedSome (Distributions.Categorical.Code.tail? body) fun found =>
        ofTail table found
  | call lanes table =>
      cases tail with
      | code rest => exact .code (.draw lanes table rest)
      | _ => exact .none
  | code fragment =>
      cases first with
      | bool =>
          cases tail with
          | code rest => exact .code (.bind fragment rest)
          | _ => exact .none
      | _ => exact .none
  | _ => exact .none

def ofCases {leftTy rightTy result : Ty} {grade : Grade}
    {scrutinee : Phrase context (.val (.sum leftTy rightTy))}
    {left : Phrase (leftTy :: context) (.code grade result)}
    {right : Phrase (rightTy :: context) (.code grade result)}
    {seenScrutinee seenLeft seenRight : Seen} (tested : Evidence depth scrutinee seenScrutinee)
    (high : Evidence (depth + 1) left seenLeft) (low : Evidence (depth + 1) right seenRight) :
    Evidence depth (Phrase.sumCases scrutinee left right)
      (seenCases grade seenScrutinee seenLeft seenRight) := by
  cases tested with
  | choice expression =>
      cases grade with
      | prob =>
          cases high with
          | code first =>
              cases low with
              | code second => exact .code (.branch expression first second)
              | _ => exact .none
          | _ => exact .none
      | sfin => exact .none
  | _ => exact .none

/-- The fragment a tag's evidence holds. -/
def fragment? {grade : Grade} {ty : Ty} {source : Code context grade ty} {seen : Seen} :
    Evidence depth source seen → Option (Fragment.Within depth source)
  | .code fragment => some fragment
  | _ => Option.none

/-- An emitter's evidence holds a fragment, and the emitter is that
fragment's. -/
theorem fragment_spec {grade : Grade} {ty : Ty} {source : Code context grade ty} {seen : Seen}
    (evidence : Evidence depth source seen) (emit : Emitter) (same : seen = .code emit) :
    ∃ fragment : Fragment.Within depth source,
      evidence.fragment? = some fragment ∧ fragment.plain = emit := by
  cases evidence with
  | code fragment => exact ⟨fragment, rfl, Seen.code.inj same⟩
  | _ => cases same

end Evidence

/-- The walk with the evidence for each tag it reads. -/
def evidence :
    Phrase.Algebra (fun _ _ phrase =>
      (depth : Nat) → Evidence depth phrase (Phrase.walk algebra phrase depth)) where
  var := fun bound _ => .ofVar bound
  unit := fun _ => .unit
  atomEq := fun _ _ _ _ _ => .none
  indexEq := fun _ _ left right depth => .ofIndexEq (left depth) (right depth)
  indexArith := fun _ _ _ _ _ _ => .none
  literal := fun form value _ => .ofLiteral form value
  pair := fun _ _ left right depth => .ofPair (left depth) (right depth)
  projectFirst := fun _ _ _ => .none
  projectSecond := fun _ _ _ => .none
  inl := fun _ child depth => (child depth).ofInl
  inr := fun _ child depth => (child depth).ofInr
  valueSumCases := fun _ _ _ _ _ _ _ => .none
  lam := fun _ _ _ => .none
  app := fun _ _ _ _ _ => .none
  ite := fun _ _ _ condition left right depth =>
    .ofIte (condition depth) (left depth) (right depth)
  nullary := fun _ _ => .none
  unary := fun _ _ _ _ => .none
  binary := fun op _ _ left right depth => .ofBinary op (left depth) (right depth)
  reduce := fun _ _ _ _ _ => .none
  tabulate := fun _ _ _ => .none
  tensorIndex := fun _ _ tensor index depth => .ofLookup (tensor depth) (index depth)
  dotGeneral := fun _ _ _ _ _ _ _ _ => .none
  scatterAdd := fun _ _ _ _ _ _ _ _ => .none
  roll := fun _ _ _ => .none
  unroll := fun _ _ _ _ => .none
  fold := fun _ _ _ _ _ _ => .none
  argsNil := fun _ => .noArguments
  argsCons := fun _ _ _ _ _ => .none
  ret := fun _ value depth => (value depth).ofRet
  prim := fun primitive _ arguments depth => .ofPrim primitive (arguments depth)
  lift := fun _ body depth => (body depth).ofLift
  bind := fun _ _ source body depth => .ofBind (source depth) (body (depth + 1))
  score := fun _ weight depth => (weight depth).ofScore
  sumCases := fun _ _ _ scrutinee left right depth =>
    .ofCases (scrutinee depth) (left (depth + 1)) (right (depth + 1))
  superpose := fun _ _ _ _ => .none
  mem := fun _ _ _ _ => .none
  memRec := fun _ _ _ _ _ _ _ => .none
  vmap := fun _ _ _ _ _ => .none
  thunk := fun _ _ _ => .none
  force := fun _ _ _ => .none
  promote := fun _ _ _ => .none
  fail := fun _ => .none
  fix := fun _ _ _ _ _ => .none
  rankFix := fun _ _ _ _ _ _ _ _ => .none
  foldM := fun _ _ _ _ _ _ _ => .none
  normalizeTotal := fun _ _ _ => .none

end Plain

/-- The circuit of a program the plain walk reads as a fragment, and nothing
for any other. -/
def Fragment.circuit? {outer : Ctx} {grade : Grade} {ty : Ty} (source : Code outer grade ty) :
    Option Circuit :=
  (Phrase.walk Plain.algebra source 0).circuit? outer.length

/-- Recognize a discrete fragment: the fragment the walk reads a program as. The
walk is structural over the source, so a closed program's recognition reduces. -/
@[trust_claim] def Fragment.recognize {outer : Ctx} {grade : Grade} {ty : Ty}
    (source : Code outer grade ty) : Option (Fragment source) :=
  (Phrase.walk Plain.evidence source 0).fragment?

/-- Where the plain walk answers a circuit, it reads a fragment, and the
fragment compiles to that circuit. -/
theorem Fragment.recognize_spec {outer : Ctx} {grade : Grade} {ty : Ty}
    (source : Code outer grade ty) (circuit : Circuit)
    (found : Fragment.circuit? source = some circuit) :
    ∃ fragment,
      Fragment.recognize source = some fragment ∧ fragment.compile.circuit = circuit := by
  unfold Fragment.circuit? at found
  unfold Fragment.recognize
  generalize Phrase.walk Plain.evidence source 0 = evidence
  generalize Phrase.walk Plain.algebra source 0 = seen at found evidence
  cases seen with
  | code emit =>
      obtain ⟨fragment, isFragment, same⟩ := evidence.fragment_spec emit rfl
      refine ⟨fragment, isFragment, ?_⟩
      rw [Fragment.compile_plain fragment, same]
      exact Option.some.inj found
  | _ => simp [Plain.Seen.circuit?] at found

/-- The plain walk reads a fragment wherever it answers a circuit. -/
theorem Fragment.recognize_isSome {outer : Ctx} {grade : Grade} {ty : Ty}
    {source : Code outer grade ty} (present : (Fragment.circuit? source).isSome = true) :
    (Fragment.recognize source).isSome = true := by
  obtain ⟨circuit, found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨fragment, isFragment, _⟩ := Fragment.recognize_spec source circuit found
  rw [isFragment]
  rfl

/-- The fragment of a program whose circuit the plain walk answers. -/
def Fragment.ofPlain {outer : Ctx} {grade : Grade} {ty : Ty} (source : Code outer grade ty)
    (present : (Fragment.circuit? source).isSome = true) : Fragment source :=
  (Fragment.recognize source).get (Fragment.recognize_isSome present)

/-- That fragment compiles to the circuit the plain walk answers. -/
theorem Fragment.ofPlain_circuit {outer : Ctx} {grade : Grade} {ty : Ty}
    (source : Code outer grade ty) (present : (Fragment.circuit? source).isSome = true) :
    (Fragment.ofPlain source present).compile.circuit = (Fragment.circuit? source).get present := by
  obtain ⟨circuit, found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨fragment, isFragment, same⟩ := Fragment.recognize_spec source circuit found
  have left : Fragment.ofPlain source present = fragment :=
    Option.some.inj ((Option.some_get _).trans isFragment)
  have right : (Fragment.circuit? source).get present = circuit :=
    Option.some.inj ((Option.some_get _).trans found)
  rw [left, right]
  exact same

end RePPL.Inference.Circuits.Discrete
