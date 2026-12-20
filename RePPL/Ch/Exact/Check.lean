module
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Exact.Table.Bind
public import RePPL.Ch.Exact.Check.CertificateLocal
public import RePPL.Ch.Exact.Check.CertificateTree
public meta import RePPL.Ch.Syntax.Walk.Step
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Checking that a value's comparisons decide

`base` evaluates every pure value, but its comparisons answer `false` where
`Term.lt?` decides nothing, and that answer is not a fact about the reals. The
checker reads a value phrase a second time, following the evaluation, and
accepts it only when every comparison the evaluation makes is decided: a strict
order of reals or of unit-interval values, and each comparison a maximum or a
minimum reduction makes. It refuses at the first comparison that is not.

The comparisons a value makes depend on the arguments its functions are
applied to, so the checker gives each value a certificate (`Cert`). At an arrow
the certificate is a function that checks an application at its argument; at
a product, a sum, a tensor or a list it holds its parts' certificates; and
elsewhere it is trivial. A comparison under a `let`, in a fold step, at a
tabulated index or in any applied lambda is checked at the arguments it runs
at, and only on the branches the evaluation takes.

A code environment binds values the evaluator's tables produced. Their
certificates are `Cert.trusted`, which accepts every application. `Cert.full`
earns that trust when a value enters a table: it checks a function at every
key of a finite key type, and refuses a function whose argument has no finite
enumeration.
-/

set_option autoImplicit false

namespace RePPL.Ch.Exact.Check

/-! ### Certificates -/

def functionalAlgebra :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) where
  unit := false
  bool := false
  atom := false
  nat := false
  real := fun _ => false
  index := fun _ => false
  product := fun _ _ left right => left || right
  sum := fun _ _ left right => left || right
  arrow := fun _ _ _ _ => true
  tensor := fun _ _ element => element
  thunk := fun _ _ _ => false
  data := fun _ _ _ fields => fields
  fieldsNil := false
  fieldsCons := fun _ _ head tail => head || tail
  listNil := false
  listCons := fun _ _ field tail => field || tail

def functional (ty : Syntax.Type.Ty) : Bool := Syntax.Type.Fold.TyFold.walk functionalAlgebra ty

def functionalFields {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) :
    Bool :=
  Syntax.Type.Fold.TyFold.walkFields functionalAlgebra fields

def functionalFieldList {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) : Bool :=
  Syntax.Type.Fold.TyFold.walkList functionalAlgebra fields

run_meta Syntax.Type.FoldStep.addTyFoldUnfolding ``functional ``functionalFields ``functionalFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

/-- One certificate per binder of a context. -/
@[implicit_reducible] def EnvCert : Syntax.Core.Ctx → Type
  | [] => Unit
  | ty :: context => Certificate.Cert ty × EnvCert context

/-- The certificates of a code environment: every binder trusted. -/
def EnvCert.trusted : (context : Syntax.Core.Ctx) → EnvCert context
  | [] => ()
  | ty :: context => (Certificate.Cert.trusted ty, EnvCert.trusted context)

/-- One certificate per component of an argument tuple. -/
@[implicit_reducible] def ArgsCert : List Syntax.Type.Ty → Type
  | [] => Unit
  | ty :: types => Certificate.Cert ty × ArgsCert types

/-- The certificate a variable reads. -/
def Var.cert :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var context ty →
      EnvCert context →
      Certificate.Cert ty
  | _, _, .head, certs => certs.1
  | _, _, .tail boundVar, certs => Var.cert boundVar certs.2

theorem Var.cert_trusted :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var context ty) →
      Var.cert boundVar (EnvCert.trusted context) = Certificate.Cert.trusted ty
  | _, _, .head => rfl
  | _, _, .tail boundVar => Var.cert_trusted boundVar

/-! ### Enumerations -/

/-- Every inhabitant of a finite countable type, or `none` where the type is
infinite. `.nat` has no enumeration, and a product, sum, or tensor containing
it inherits that. A declaration is not enumerated, finite or not. -/
def enumerate : {ty : Syntax.Type.Ty} → Syntax.Core.Key ty → Option (List (ty.denote Core.base))
  | _, .unit => some [()]
  | _, .bool => some [false, true]
  | _, .nat => none
  | _, .index shape => some (Syntax.Type.Shape.enumerate shape)
  | _, .product left right =>
      (enumerate left).bind fun lefts =>
        (enumerate right).map fun rights =>
          lefts.flatMap fun leftValue => rights.map fun rightValue => (leftValue, rightValue)
  | _, .sum left right =>
      (enumerate left).bind fun lefts =>
        (enumerate right).map fun rights => lefts.map Sum.inl ++ rights.map Sum.inr
  | _, .data _ _ => none
  | _, .tensor shape element =>
      (enumerate element).map fun elements =>
        Syntax.Type.Shape.product (fun value => [value])
          (fun source continuation => source.flatMap continuation) shape fun _ => elements

/-! ### Decisions -/

/-- Whether `base` decides a binary operation at its operands. The two
comparisons can fail to decide. -/
def BinaryOp.decided :
    {left right result : Syntax.Type.Ty} →
      Syntax.Core.BinaryOp left right result →
      left.denote Core.base →
      right.denote Core.base →
      Bool
  | _, _, _, .lt _, left, right => (Term.lt? left.val right.val).isSome
  | _, _, _, _, _, _ => true

def classifyDecided : Syntax.Type.Domain → Term → Bool
  | .all, _ => true
  | .nonneg, value => (Term.lt? value (.rat 0)).isSome
  | .positive, value => (Term.lt? (.rat 0) value).isSome
  | .nonzero, value => (Term.lt? (.rat 0) value).isSome && (Term.lt? value (.rat 0)).isSome
  | .aboveMinusOne, value => (Term.lt? (.rat (-1)) value).isSome
  | .unitInterval, value => (Term.le? (.rat 0) value).isSome && (Term.le? value (.rat 1)).isSome

def UnaryOp.decided :
    {operand result : Syntax.Type.Ty} →
      Syntax.Core.UnaryOp operand result →
      operand.denote Core.base →
      Bool
  | _, _, .classify d, value => classifyDecided d value.val
  | _, _, .natFloor, value => value.val.natFloor?.isSome
  | _, _, _, _ => true

/-- Fold a tensor from its first entry with a step that may refuse. -/
def foldFirst? {α : Type} {shape : Syntax.Type.Shape} (step : α → α → Option α) (empty : α)
    (tensor : Syntax.Type.Shape.Index shape → α) : Option α :=
  match Syntax.Type.Shape.enumerate shape with
  | [] => some empty
  | first :: rest =>
      rest.foldr (fun index total => total.bind (step (tensor index))) (some (tensor first))

/-- A reduction whose comparison may refuse. A sum or a product compares
nothing. A maximum or a minimum answers only when every comparison it makes
decides, and then it is the reduction under the comparison's answers. -/
def Reduction.apply? {α : Type} {shape : Syntax.Type.Shape} (add mul : α → α → α)
    (lt? : α → α → Option Bool) (zero one : α) :
    Syntax.Core.Reduction → (Syntax.Type.Shape.Index shape → α) → Option α
  | .sum, tensor => some (Syntax.Type.Shape.fold add zero tensor)
  | .prod, tensor => some (Syntax.Type.Shape.fold mul one tensor)
  | .max, tensor =>
      foldFirst? (fun left right => (lt? left right).map fun less => bif less then right else left)
        zero tensor
  | .min, tensor =>
      foldFirst? (fun left right => (lt? left right).map fun less => bif less then left else right)
        zero tensor

/-- Whether `base` decides every comparison of a reduction. -/
def reduceDecided {shape : Syntax.Type.Shape} (op : Syntax.Core.Reduction) :
    {element : Syntax.Type.Ty} →
      Syntax.Core.Numeric element →
      (Syntax.Type.Shape.Index shape → element.denote Core.base) →
      Bool
  | _, .real _ _, tensor =>
      (Reduction.apply? Term.sum Term.product Term.lt? (.rat 0) (.rat 1) op
        (fun index => (tensor index).val)).isSome

/-! ### The checker -/

/-- What checking a judgment gives: at a value, a certificate or a refusal at
each environment and its certificates. Code is checked where `table?` reads its
values, so it has nothing here. -/
@[implicit_reducible] def JCheck (context : Syntax.Core.Ctx) : Syntax.Core.Judgment → Type
  | .val ty => Syntax.Core.Env Core.base context → EnvCert context → Option (Certificate.Cert ty)
  | .args types => Syntax.Core.Env Core.base context → EnvCert context → Option (ArgsCert types)
  | .code _ _ => PUnit

/-- The algebra of `check`. -/
def checkAlgebra :
    Syntax.Core.Phrase.Algebra
      (fun context judgment phrase => Syntax.Core.Pure phrase → JCheck context judgment) where
  var := fun {_} {_} boundVar _ => fun _ certs => some (Var.cert boundVar certs)
  unit := fun {_} _ => fun _ _ => some ()
  atomEq := fun {_} _ _ leftCheck rightCheck pure => fun environment certs => do
    let _ ← leftCheck (Syntax.Core.Pure.left pure) environment certs
    let _ ← rightCheck (Syntax.Core.Pure.right pure) environment certs
    return ()
  indexEq := fun {_} {_} _ _ leftCheck rightCheck pure => fun environment certs => do
    let _ ← leftCheck (Syntax.Core.Pure.left pure) environment certs
    let _ ← rightCheck (Syntax.Core.Pure.right pure) environment certs
    return ()
  indexArith := fun {_} {n} {_} _ _ _ leftCheck rightCheck pure => fun environment certs => do
    let _ ← leftCheck (Syntax.Core.Pure.left pure) environment certs
    let _ ← rightCheck (Syntax.Core.Pure.right pure) environment certs
    return (Certificate.Cert.default (Syntax.Core.Checked n))
  literal := fun {_} {ty} _ _ _ => fun _ _ => some (Certificate.Cert.default ty)
  pair := fun {_} {_} {_} _ _ leftCheck rightCheck pure => fun environment certs => do
    let leftCert ← leftCheck (Syntax.Core.Pure.left pure) environment certs
    let rightCert ← rightCheck (Syntax.Core.Pure.right pure) environment certs
    return (leftCert, rightCert)
  projectFirst := fun {_} {_} {_} _ childCheck pure =>
    fun environment certs =>
      (childCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs).map
        (·.1)
  projectSecond := fun {_} {_} {_} _ childCheck pure =>
    fun environment certs =>
      (childCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs).map
        (·.2)
  inl := fun {_} {_} {right} _ childCheck pure =>
    fun environment certs =>
      (childCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs).map
        fun cert => (cert, Certificate.Cert.default right)
  inr := fun {_} {left} {_} _ childCheck pure =>
    fun environment certs =>
      (childCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs).map
        fun cert => (Certificate.Cert.default left, cert)
  valueSumCases := fun {_} {_} {_} {_} scrutinee _ _ scrutineeCheck leftCheck rightCheck pure =>
    fun environment certs => do
      let scrutineeCert ← scrutineeCheck (Syntax.Core.Pure.left pure) environment certs
      match scrutinee.eval Core.base (Syntax.Core.Pure.left pure) environment with
      | .inl value =>
          leftCheck (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) (value, environment)
            (scrutineeCert.1, certs)
      | .inr value =>
          rightCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) (value, environment)
            (scrutineeCert.2, certs)
  lam := fun {_} {argumentType} {_} _ bodyCheck pure =>
    fun environment certs =>
      some fun argument argumentCert =>
        bodyCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure))
          (argumentType.share Core.base argument, environment) (argumentCert, certs)
  app := fun {_} {_} {_} _ argument functionCheck argumentCheck pure => fun environment certs => do
    let functionCert ← functionCheck (Syntax.Core.Pure.left pure) environment certs
    let argumentCert ← argumentCheck (Syntax.Core.Pure.right pure) environment certs
    functionCert (argument.eval Core.base (Syntax.Core.Pure.right pure) environment) argumentCert
  ite := fun {_} {_} condition _ _ conditionCheck leftCheck rightCheck pure =>
    fun environment certs => do
      let _ ← conditionCheck (Syntax.Core.Pure.left pure) environment certs
      match condition.eval Core.base (Syntax.Core.Pure.left pure) environment with
      | true => leftCheck (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment certs
      | false => rightCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs
  nullary := fun {_} {result} _ _ => fun _ _ => some (Certificate.Cert.default result)
  unary := fun {_} {_} {result} op child childCheck pure => fun environment certs => do
    let _ ← childCheck pure environment certs
    if UnaryOp.decided op (child.eval Core.base pure environment) then
      some (Certificate.Cert.default result)
    else none
  binary := fun {_} {_} {_} {result} op left right leftCheck rightCheck pure =>
    fun environment certs => do
      let _ ← leftCheck (Syntax.Core.Pure.left pure) environment certs
      let _ ← rightCheck (Syntax.Core.Pure.right pure) environment certs
      if BinaryOp.decided op (left.eval Core.base (Syntax.Core.Pure.left pure) environment)
          (right.eval Core.base (Syntax.Core.Pure.right pure) environment) then
        some (Certificate.Cert.default result)
      else none
  reduce := fun {_} {_} {element} op numeric tensor tensorCheck pure => fun environment certs => do
    let _ ← tensorCheck pure environment certs
    if reduceDecided op numeric (tensor.eval Core.base pure environment) then
      some (Certificate.Cert.default element)
    else none
  tabulate := fun {_} {shape} {element} _ bodyCheck pure =>
    fun environment certs =>
      if (Syntax.Type.Shape.enumerate shape).all fun index =>
        (bodyCheck pure (index, environment) ((), certs)).isSome then
        some fun index =>
          if functional element then
            (bodyCheck pure (index, environment) ((), certs)).getD
              (Certificate.Cert.default element)
          else Certificate.Cert.default element
      else none
  tensorIndex := fun {_} {_} {_} _ index tensorCheck indexCheck pure => fun environment certs => do
    let tensorCert ← tensorCheck (Syntax.Core.Pure.left pure) environment certs
    let _ ← indexCheck (Syntax.Core.Pure.right pure) environment certs
    return (tensorCert (index.eval Core.base (Syntax.Core.Pure.right pure) environment))
  dotGeneral := fun {_} {_} {_} {outShape} {element} _ _ _ _ _ lhsCheck rhsCheck pure =>
    fun environment certs => do
      let _ ← lhsCheck (Syntax.Core.Pure.left pure) environment certs
      let _ ← rhsCheck (Syntax.Core.Pure.right pure) environment certs
      return (Certificate.Cert.default (.tensor outShape element))
  scatterAdd := fun {_} {targetShape} {_} {element} _ _ _ _ baseCheck indicesCheck updatesCheck pure =>
    fun environment certs => do
      let _ ← baseCheck (Syntax.Core.Pure.left pure) environment certs
      let _ ← indicesCheck (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment certs
      let _ ← updatesCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs
      return (Certificate.Cert.default (.tensor targetShape element))
  roll := fun {_} {_} {fields} {sort} child childCheck pure => fun environment certs => do
    let layerCert ← childCheck (Syntax.Core.Pure.right pure) environment certs
    let layer := fields.openLayer Core.base (.data _ fields) sort
      (child.eval Core.base (Syntax.Core.Pure.right pure) environment)
    return Certificate.Cert.roll fields sort layer.1 layerCert
  unroll := fun {_} {_} {fields} {sort} {_} child same childCheck pure => by
    cases same.down
    exact fun environment certs => do
      let cert ← childCheck (Syntax.Core.Pure.right pure) environment certs
      let tree := child.eval Core.base (Syntax.Core.Pure.right pure) environment
      return Certificate.Cert.unroll fields sort tree.unroll.1 cert
  fold := fun {_} {_} {fields} {results} {_} {_} algebra tree same algebraCheck treeCheck pure => by
    cases same.down
    exact fun environment certs => do
      let algebraCert ← algebraCheck (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure))
        environment certs
      let treeCert ← treeCheck (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment
        certs
      let folded ← Certificate.Cert.fold fields results
        (algebra.eval Core.base (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment)
        algebraCert
        (tree.eval Core.base (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment)
        treeCert
      return folded.2
  argsNil := fun {_} _ => fun _ _ => some ()
  argsCons := fun {_} {_} {_} _ _ firstCheck restCheck pure => fun environment certs => do
    let firstCert ← firstCheck (Syntax.Core.Pure.left pure) environment certs
    let restCert ← restCheck (Syntax.Core.Pure.right pure) environment certs
    return (firstCert, restCert)
  ret := fun {_} {_} _ _ _ => ⟨⟩
  prim := fun {_} _ _ _ _ => ⟨⟩
  lift := fun {_} {_} _ _ _ => ⟨⟩
  bind := fun {_} {_} {_} {_} {_} _ _ _ _ _ => ⟨⟩
  score := fun {_} _ _ _ => ⟨⟩
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ _ => ⟨⟩
  superpose := fun {_} {_} {_} _ _ _ _ => ⟨⟩
  mem := fun {_} {_} {_} _ _ _ _ => ⟨⟩
  memRec := fun _ _ _ _ _ _ _ => ⟨⟩
  vmap := fun {_} {_} {_} {_} {_} _ _ _ _ _ => ⟨⟩
  thunk := fun {_} {_} {_} _ _ pure => absurd pure Bool.false_ne_true
  force := fun {_} {_} {_} _ _ _ => ⟨⟩
  promote := fun {_} {_} _ _ _ => ⟨⟩
  fail := fun {_} {_} _ => ⟨⟩
  fix := fun {_} {_} {_} _ _ _ _ _ => ⟨⟩
  rankFix := fun _ _ _ _ _ _ _ _ => ⟨⟩
  foldM := fun {_} {_} {_} {_} _ _ _ _ _ _ _ => ⟨⟩
  normalizeTotal := fun {_} {_} _ _ _ => ⟨⟩

/-- Check a pure phrase: follow its evaluation over `base`, refuse at the first
undecided comparison, and otherwise give the value's certificate. -/
def check {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (pure : Syntax.Core.Pure phrase) :
    JCheck context judgment :=
  Syntax.Core.Phrase.walk checkAlgebra phrase pure

run_meta Syntax.Walk.Step.addFoldUnfolding ``check

dsimproc [phrase_walk] check_step (check _ _) := fun e => Syntax.Walk.Step.foldStep e

/-! ### Earning trust -/

def Certificate.Cert.fullAlgebra :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun ty => ty.denote Core.base → Cert ty → Bool)
      (fun fields =>
        (sort ctor : Nat) → fields.fieldDenote Core.base sort ctor → fields.cert sort ctor → Bool)
      (fun fields =>
        (ctor : Nat) → fields.fieldDenote Core.base ctor → fields.cert ctor → Bool) where
  unit := fun _ _ => true
  bool := fun _ _ => true
  atom := fun _ _ => true
  nat := fun _ _ => true
  real := fun _ _ _ => true
  index := fun _ _ _ => true
  arrow := fun argument _ _ result function cert =>
    match Syntax.Core.Key.infer argument with
    | none => false
    | some key =>
        match enumerate key with
        | none => false
        | some keys =>
            keys.all fun point =>
              match cert point (Certificate.Cert.default argument) with
              | some resultCert => result () (function point) resultCert
              | none => false
  product := fun _ _ left right value cert => left () value.1 cert.1 && right () value.2 cert.2
  sum := fun _ _ left right value cert =>
    match value with
    | .inl value => left () value cert.1
    | .inr value => right () value cert.2
  tensor := fun shape element entry value cert =>
    !functional element || (Syntax.Type.Shape.enumerate shape).all fun index =>
      entry () (value index) (cert index)
  thunk := fun _ _ _ _ _ => true
  data := fun _ fields _ represented tree cert =>
    Certificate.Cert.treeFull fields (fun sort ctor => represented () sort ctor.val) tree cert
  fieldsNil := fun _ _ _ _ => true
  fieldsCons := fun _ _ head tail sort =>
    match sort with
    | 0 => head ()
    | sort + 1 => tail () sort
  listNil := fun _ _ _ => true
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field ()
    | ctor + 1 => tail () ctor

def Certificate.Cert.full (ty : Syntax.Type.Ty) : ty.denote Core.base → Cert ty → Bool :=
  Syntax.Type.Fold.TyFold.Lazy.walk Certificate.Cert.fullAlgebra ty

def Certificate.Cert.fullFields {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) :
    (sort ctor : Nat) → fields.fieldDenote Core.base sort ctor → fields.cert sort ctor → Bool :=
  Syntax.Type.Fold.TyFold.Lazy.walkFields Certificate.Cert.fullAlgebra fields

def Certificate.Cert.fullFieldList {ctors : List (List Nat)}
    (fields : Syntax.Type.FieldList ctors) :
    (ctor : Nat) → fields.fieldDenote Core.base ctor → fields.cert ctor → Bool :=
  Syntax.Type.Fold.TyFold.Lazy.walkList Certificate.Cert.fullAlgebra fields

run_meta Syntax.Type.FoldStep.addTyFoldUnfolding ``Certificate.Cert.full ``Certificate.Cert.fullFields ``Certificate.Cert.fullFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

def tabularAlgebra :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun _ => Bool) (fun _ => Unit) (fun _ => Unit) where
  unit := true
  bool := true
  atom := true
  nat := true
  real := fun _ => true
  index := fun _ => true
  arrow := fun argument _ _ result =>
    (match Syntax.Core.Key.infer argument with
      | none => false
      | some key => (enumerate key).isSome) && result ()
  product := fun _ _ left right => left () && right ()
  sum := fun _ _ left right => left () && right ()
  tensor := fun _ _ element => element ()
  data := fun _ fields _ _ => !functionalFields fields
  thunk := fun _ _ _ => true
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def tabular (ty : Syntax.Type.Ty) : Bool := Syntax.Type.Fold.TyFold.Lazy.walk tabularAlgebra ty

def tabularFields {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) : Unit :=
  Syntax.Type.Fold.TyFold.Lazy.walkFields tabularAlgebra fields

def tabularFieldList {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) : Unit :=
  Syntax.Type.Fold.TyFold.Lazy.walkList tabularAlgebra fields

run_meta Syntax.Type.FoldStep.addTyFoldUnfolding ``tabular ``tabularFields ``tabularFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

/-- The algebra of `tabularCode`. -/
def tabularCodeAlgebra : Syntax.Core.Phrase.Algebra (fun _ _ _ => Bool) where
  var := fun {_} {_} _ => true
  unit := fun {_} => true
  atomEq := fun {_} _ _ _ _ => true
  indexEq := fun {_} {_} _ _ _ _ => true
  indexArith := fun {_} {_} {_} _ _ _ _ _ => true
  literal := fun {_} {_} _ _ => true
  pair := fun {_} {_} {_} _ _ _ _ => true
  projectFirst := fun {_} {_} {_} _ _ => true
  projectSecond := fun {_} {_} {_} _ _ => true
  inl := fun {_} {_} {_} _ _ => true
  inr := fun {_} {_} {_} _ _ => true
  valueSumCases := fun {_} {_} {_} {_} _ _ _ _ _ _ => true
  lam := fun {_} {_} {_} _ _ => true
  app := fun {_} {_} {_} _ _ _ _ => true
  ite := fun {_} {_} _ _ _ _ _ _ => true
  nullary := fun {_} {_} _ => true
  unary := fun {_} {_} {_} _ _ _ => true
  binary := fun {_} {_} {_} {_} _ _ _ _ _ => true
  reduce := fun {_} {_} {_} _ _ _ _ => true
  tabulate := fun {_} {_} {_} _ _ => true
  tensorIndex := fun {_} {_} {_} _ _ _ _ => true
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ _ => true
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ _ _ _ => true
  roll := fun {_} {_} {_} {_} _ _ => true
  unroll := fun {_} {_} {_} {_} {_} _ _ _ => true
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ _ _ => true
  argsNil := fun {_} => true
  argsCons := fun {_} {_} {_} _ _ _ _ => true
  ret := fun {_} {result} _ _ => tabular result
  prim := fun {_} _ _ _ => true
  lift := fun {_} {_} _ bodyTabular => bodyTabular
  bind := fun {_} {_} {_} {_} {_} _ _ sourceTabular continuationTabular =>
    sourceTabular && continuationTabular
  score := fun {_} _ _ => true
  sumCases := fun {_} {left} {right} {_} {_} _ _ _ _ onLeftTabular onRightTabular =>
    tabular (.sum left right) && onLeftTabular && onRightTabular
  superpose := fun {_} {_} {_} _ _ bodyTabular => bodyTabular
  mem := fun {_} {_} {_} _ _ _ => true
  memRec := fun _ _ _ _ _ _ => true
  vmap := fun {_} {shape} {argument} {_} {_} _ _ _ bodyTabular =>
    tabular (.tensor shape argument) && bodyTabular
  thunk := fun {_} {_} {_} _ _ => true
  force := fun {_} {_} {_} _ _ => true
  promote := fun {_} {_} _ _ => true
  fail := fun {_} {_} => true
  fix := fun {_} {_} {_} _ _ _ _ => true
  rankFix := fun _ _ _ _ _ _ _ => true
  foldM := fun {_} {_} {_} {_} _ _ _ _ _ _ => true
  normalizeTotal := fun {_} {_} _ _ => true

/-- Every value a program's table reads has a tabular type: the values it
returns, the sums it cases on, and the tensors it maps over. -/
def tabularCode {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Bool :=
  Syntax.Core.Phrase.walk tabularCodeAlgebra phrase

run_meta Syntax.Walk.Step.addFoldUnfolding ``tabularCode

dsimproc [phrase_walk] tabularCode_step (tabularCode _) := fun e => Syntax.Walk.Step.foldStep e

/-! ### Earning trust without comparisons -/

/-- Whether a binary operation compares: the two comparisons. Every other
operation is a term's smart constructor, whose denotation is the operation's
at every operand. -/
def _root_.RePPL.Ch.Syntax.Core.BinaryOp.compares :
    {left right result : Syntax.Type.Ty} → Syntax.Core.BinaryOp left right result → Bool
  | _, _, _, .lt _ => true
  | _, _, _, _ => false

/-- Whether a unary operation can fail to decide: the guard and the
classifiers, which compare, and the floor, which reads only a literal. -/
def _root_.RePPL.Ch.Syntax.Core.UnaryOp.compares :
    {operand result : Syntax.Type.Ty} → Syntax.Core.UnaryOp operand result → Bool
  | _, _, .natFloor | _, _, .classify _ => true
  | _, _, _ => false

/-- A binary operation that makes no comparison decides at every pair of
operands. -/
theorem BinaryOp.decided_of_compares {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result) (plain : op.compares = false)
    {leftValue : left.denote Core.base} {rightValue : right.denote Core.base} :
    BinaryOp.decided op leftValue rightValue = true := by
  cases op <;> first | rfl | cases plain

/-- A unary operation that makes no comparison decides at every operand. -/
theorem UnaryOp.decided_of_compares {operand result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp operand result) (plain : op.compares = false)
    {value : operand.denote Core.base} : UnaryOp.decided op value = true := by
  cases op <;> first | rfl | cases plain

/-- Whether a reduction compares: a maximum or a minimum does. -/
def _root_.RePPL.Ch.Syntax.Core.Reduction.compares : Syntax.Core.Reduction → Bool
  | .max | .min => true
  | .sum | .prod => false

/-- The algebra of `comparisonFree`. -/
def comparisonFreeAlgebra : Syntax.Core.Phrase.Algebra (fun _ _ _ => Bool) where
  var := fun {_} {_} _ => true
  unit := fun {_} => true
  atomEq := fun {_} _ _ leftFree rightFree => leftFree && rightFree
  indexEq := fun {_} {_} _ _ leftFree rightFree => leftFree && rightFree
  indexArith := fun {_} {_} {_} _ _ _ leftFree rightFree => leftFree && rightFree
  literal := fun {_} {_} _ _ => true
  pair := fun {_} {_} {_} _ _ leftFree rightFree => leftFree && rightFree
  projectFirst := fun {_} {_} {_} _ childFree => childFree
  projectSecond := fun {_} {_} {_} _ childFree => childFree
  inl := fun {_} {_} {_} _ childFree => childFree
  inr := fun {_} {_} {_} _ childFree => childFree
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutineeFree leftFree rightFree =>
    scrutineeFree && leftFree && rightFree
  lam := fun {_} {argument} {_} _ bodyFree => !functional argument && bodyFree
  app := fun {_} {_} {_} _ _ leftFree rightFree => leftFree && rightFree
  ite := fun {_} {_} _ _ _ scrutineeFree leftFree rightFree =>
    scrutineeFree && leftFree && rightFree
  nullary := fun {_} {_} _ => true
  unary := fun {_} {_} {_} op _ childFree => !op.compares && childFree
  binary := fun {_} {_} {_} {_} op _ _ leftFree rightFree => !op.compares && leftFree && rightFree
  reduce := fun {_} {_} {_} op _ _ tensorFree => !op.compares && tensorFree
  tabulate := fun {_} {_} {_} _ childFree => childFree
  tensorIndex := fun {_} {_} {_} _ _ leftFree rightFree => leftFree && rightFree
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ leftFree rightFree => leftFree && rightFree
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ baseFree indicesFree updatesFree =>
    baseFree && indicesFree && updatesFree
  roll := fun {_} {_} {_} {_} _ childFree => childFree
  unroll := fun {_} {_} {_} {_} {_} _ _ childFree => childFree
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ algebraFree treeFree => algebraFree && treeFree
  argsNil := fun {_} => true
  argsCons := fun {_} {_} {_} _ _ leftFree rightFree => leftFree && rightFree
  ret := fun {_} {_} _ _ => false
  prim := fun {_} _ _ _ => false
  lift := fun {_} {_} _ _ => false
  bind := fun {_} {_} {_} {_} {_} _ _ _ _ => false
  score := fun {_} _ _ => false
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ => false
  superpose := fun {_} {_} {_} _ _ _ => false
  mem := fun {_} {_} {_} _ _ _ => false
  memRec := fun _ _ _ _ _ _ => false
  vmap := fun {_} {_} {_} {_} {_} _ _ _ _ => false
  thunk := fun {_} {_} {_} _ _ => false
  force := fun {_} {_} {_} _ _ => false
  promote := fun {_} {_} _ _ => false
  fail := fun {_} {_} => false
  fix := fun {_} {_} {_} _ _ _ _ => false
  rankFix := fun _ _ _ _ _ _ _ => false
  foldM := fun {_} {_} {_} {_} _ _ _ _ _ _ => false
  normalizeTotal := fun {_} {_} _ _ => false

/-- Whether a value phrase makes no comparison and binds no function: it has
no strict order, no maximum or minimum reduction, and every lambda in it takes
an argument whose type holds no function. Its evaluation over `base` never
consults `Term.lt?`. A function it builds applies only its own lambdas, at data
arguments, and the trusted functions of its environment, so every application
of it is the real one, at every argument. Code has no value here and is not
comparison free. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.comparisonFree {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Bool :=
  Syntax.Core.Phrase.walk comparisonFreeAlgebra phrase

run_meta Syntax.Walk.Step.addFoldUnfolding ``Syntax.Core.Phrase.comparisonFree

dsimproc [phrase_walk] comparisonFree_step (Syntax.Core.Phrase.comparisonFree _) := fun e => Syntax.Walk.Step.foldStep e

/-! ### Certificates that answer every application -/

def Certificate.Cert.totalAlgebra :
    Syntax.Type.Fold.TyFold.Algebra (fun ty => ty.denote Core.base → Cert ty → Prop)
      (fun fields =>
        (sort ctor : Nat) → fields.fieldDenote Core.base sort ctor → fields.cert sort ctor → Prop)
      (fun fields =>
        (ctor : Nat) → fields.fieldDenote Core.base ctor → fields.cert ctor → Prop) where
  unit := fun _ _ => True
  bool := fun _ _ => True
  atom := fun _ _ => True
  nat := fun _ _ => True
  real := fun _ _ _ => True
  index := fun _ _ _ => True
  arrow := fun _ _ argument result function cert =>
    ∀ point pointCert,
      argument point pointCert →
        ∃ resultCert, cert point pointCert = some resultCert ∧ result (function point) resultCert
  product := fun _ _ left right value cert => left value.1 cert.1 ∧ right value.2 cert.2
  sum := fun _ _ left right value cert =>
    match value with
    | .inl value => left value cert.1
    | .inr value => right value cert.2
  tensor := fun _ _ element value cert => ∀ index, element (value index) (cert index)
  thunk := fun _ _ _ _ _ => True
  data := fun _ fields _ represented tree cert =>
    Certificate.Cert.treeAll fields (fun sort ctor => represented sort ctor.val) tree cert
  fieldsNil := fun _ _ _ _ => True
  fieldsCons := fun _ _ head tail sort =>
    match sort with
    | 0 => head
    | sort + 1 => tail sort
  listNil := fun _ _ _ => True
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field
    | ctor + 1 => tail ctor

def Certificate.Cert.Total (ty : Syntax.Type.Ty) : ty.denote Core.base → Cert ty → Prop :=
  Syntax.Type.Fold.TyFold.walk Certificate.Cert.totalAlgebra ty

def Certificate.Cert.TotalFields {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) :
    (sort ctor : Nat) → fields.fieldDenote Core.base sort ctor → fields.cert sort ctor → Prop :=
  Syntax.Type.Fold.TyFold.walkFields Certificate.Cert.totalAlgebra fields

def Certificate.Cert.TotalFieldList {ctors : List (List Nat)}
    (fields : Syntax.Type.FieldList ctors) :
    (ctor : Nat) → fields.fieldDenote Core.base ctor → fields.cert ctor → Prop :=
  Syntax.Type.Fold.TyFold.walkList Certificate.Cert.totalAlgebra fields

run_meta Syntax.Type.FoldStep.addTyFoldUnfolding ``Certificate.Cert.Total ``Certificate.Cert.TotalFields ``Certificate.Cert.TotalFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

/-- Whether every binder's certificate is total at its value. -/
def EnvCert.Total :
    (context : Syntax.Core.Ctx) → Syntax.Core.Env Core.base context → EnvCert context → Prop
  | [], _, _ => True
  | ty :: context, environment, certs =>
      Certificate.Cert.Total ty environment.1 certs.1 ∧ EnvCert.Total context environment.2 certs.2

private def totalFunctionalAlgebra :
    Syntax.Type.Fold.TyFold.Algebra
      (fun ty => functional ty = false → ∀ value cert, Certificate.Cert.Total ty value cert)
      (fun fields =>
        functionalFields fields = false →
          ∀ sort ctor value cert, Certificate.Cert.TotalFields fields sort ctor value cert)
      (fun fields =>
        functionalFieldList fields = false →
          ∀ ctor value cert, Certificate.Cert.TotalFieldList fields ctor value cert) where
  unit := fun _ _ _ => trivial
  bool := fun _ _ _ => trivial
  atom := fun _ _ _ => trivial
  nat := fun _ _ _ => trivial
  real := fun _ _ _ _ => trivial
  index := fun _ _ _ _ => trivial
  thunk := fun _ _ _ _ _ _ => trivial
  arrow := by intro argument result _ _ plain; cases plain
  product := fun left right first second plain value cert => by
    have plain : (functional left || functional right) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    exact ⟨first plain.1 value.1 cert.1, second plain.2 value.2 cert.2⟩
  sum := fun left right first second plain value cert => by
    have plain : (functional left || functional right) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    cases value with
    | inl value => exact first plain.1 value cert.1
    | inr value => exact second plain.2 value cert.2
  tensor := fun _ _ entry plain value cert index => entry plain (value index) (cert index)
  data := fun _ fields _ rest plain value cert =>
    Certificate.Cert.treeAll_of_fields fields _ (fun sort ctor => rest plain sort ctor.val) value
      cert
  fieldsNil := fun _ _ _ _ _ => trivial
  fieldsCons := fun head tail first rest plain sort => by
    have plain : (functionalFieldList head || functionalFields tail) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    cases sort with
    | zero => exact first plain.1
    | succ sort => exact rest plain.2 sort
  listNil := fun _ _ _ _ => trivial
  listCons := fun field tail first rest plain ctor => by
    have plain : (functional field || functionalFieldList tail) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    cases ctor with
    | zero => exact first plain.1
    | succ ctor => exact rest plain.2 ctor

theorem Certificate.Cert.total_of_functional (ty : Syntax.Type.Ty) (plain : functional ty = false)
    (value : ty.denote Core.base) (cert : Cert ty) : Certificate.Cert.Total ty value cert :=
  Syntax.Type.Fold.TyFold.walk totalFunctionalAlgebra ty plain value cert

private def trustedTotalAlgebra :
    Syntax.Type.Fold.TyFold.Algebra
      (fun ty => ∀ value, Certificate.Cert.Total ty value (Certificate.Cert.trusted ty))
      (fun fields =>
        ∀ sort ctor value,
          Certificate.Cert.TotalFields fields sort ctor value
            (Certificate.fields fields sort ctor).trusted)
      (fun fields =>
        ∀ ctor value,
          Certificate.Cert.TotalFieldList fields ctor value
            (Certificate.fieldList fields ctor).trusted) where
  unit := fun _ => trivial
  bool := fun _ => trivial
  atom := fun _ => trivial
  nat := fun _ => trivial
  real := fun _ _ => trivial
  index := fun _ _ => trivial
  thunk := fun _ _ _ _ => trivial
  arrow := fun _ result _ rest function point _ _ =>
    ⟨Certificate.Cert.trusted result, rfl, rest (function point)⟩
  product := fun _ _ first second value => ⟨first value.1, second value.2⟩
  sum := fun _ _ first second value => by
    cases value with
    | inl value => exact first value
    | inr value => exact second value
  tensor := fun _ _ entry value index => entry (value index)
  data := fun _ fields _ rest value =>
    Certificate.Cert.treeAll_uniform fields _
      (fun sort ctor => (Certificate.fields fields sort ctor).trusted)
      (fun sort ctor => rest sort ctor.val) value
  fieldsNil := fun _ _ _ => trivial
  fieldsCons := fun _ _ first rest sort => by
    cases sort with
    | zero => exact first
    | succ sort => exact rest sort
  listNil := fun _ _ => trivial
  listCons := fun _ _ first rest ctor => by
    cases ctor with
    | zero => exact first
    | succ ctor => exact rest ctor

theorem Certificate.Cert.trusted_total (ty : Syntax.Type.Ty) (value : ty.denote Core.base) :
    Certificate.Cert.Total ty value (Certificate.Cert.trusted ty) :=
  Syntax.Type.Fold.TyFold.walk trustedTotalAlgebra ty value

/-- A trusted environment is total at every value. -/
theorem EnvCert.trusted_total :
    (context : Syntax.Core.Ctx) →
      (environment : Syntax.Core.Env Core.base context) →
      EnvCert.Total context environment (EnvCert.trusted context)
  | [], _ => trivial
  | ty :: context, environment =>
      ⟨Certificate.Cert.trusted_total ty environment.1, EnvCert.trusted_total context environment.2⟩

/-- A variable of a total environment reads a total certificate. -/
theorem Var.cert_total {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var context ty) (environment : Syntax.Core.Env Core.base context)
    (certs : EnvCert context) (total : EnvCert.Total context environment certs) :
    Certificate.Cert.Total ty (boundVar.get Core.base environment) (Var.cert boundVar certs) := by
  induction boundVar with
  | head => exact total.1
  | tail boundVar induction => exact induction environment.2 certs.2 total.2

/-- A literal's type holds no function. -/
theorem literal_functional {ty : Syntax.Type.Ty} {place : Syntax.Core.LiteralPlace}
    (kind : Syntax.Core.LiteralForm place ty) : functional ty = false := by
  induction kind with
  | product _ _ leftIH rightIH =>
      show (functional _ || functional _) = false
      rw [leftIH, rightIH]
      rfl
  | tensor _ _ elementIH => exact elementIH
  | _ => rfl

/-- A binary operation's result holds no function. -/
theorem BinaryOp.result_functional {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result) : functional result = false := by
  cases op <;> rfl

/-- A unary operation's result holds no function. -/
theorem UnaryOp.result_functional {operand result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp operand result) : functional result = false := by
  cases op <;> rfl

/-- A numeric type holds no function. -/
theorem Numeric.functional {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element) :
    Check.functional element = false := by
  cases numeric <;> rfl

namespace Cert

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.childrenAt_total
    (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (value : (Syntax.Type.Ty.children child head rest).denote Core.base) →
      (cert : Certificate.Cert (Syntax.Type.Ty.children child head rest)) →
      Certificate.Cert.Total (Syntax.Type.Ty.children child head rest) value cert →
      (index : Fin (head :: rest).length) →
      Certificate.Cert.Total _ (Syntax.Type.Ty.childrenAt Core.base child head rest value index)
        (Certificate.Cert.childrenAt child head rest cert index)
  | _, [], _, _, total, ⟨0, _⟩ => total
  | _, [], _, _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, _, total, ⟨0, _⟩ => total.1
  | _, next :: rest, value, cert, total, ⟨position + 1, bound⟩ =>
      childrenAt_total child next rest value.2 cert.2 total.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.childrenOf_total
    (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (values : (index : Fin (head :: rest).length) →
        (child ((head :: rest).get index)).denote Core.base) →
      (certs : (index : Fin (head :: rest).length) →
        Certificate.Cert (child ((head :: rest).get index))) →
      (∀ index, Certificate.Cert.Total _ (values index) (certs index)) →
      Certificate.Cert.Total (Syntax.Type.Ty.children child head rest)
        (Syntax.Type.Ty.childrenOf Core.base child head rest values)
        (Certificate.Cert.childrenOf child head rest certs)
  | _, [], _values, _certs, total => total ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, _values, _certs, total =>
      ⟨total ⟨0, Nat.succ_pos _⟩,
        childrenOf_total child next rest _ _ fun index =>
          total ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.openPart_total (child : Nat → Syntax.Type.Ty)
    (kids : List Nat) (field : Syntax.Type.Ty)
    (value : (Syntax.Type.Ty.part child kids field).denote Core.base)
    (cert : Certificate.Cert (Syntax.Type.Ty.part child kids field))
    (total : Certificate.Cert.Total (Syntax.Type.Ty.part child kids field) value cert) :
    Certificate.Cert.Total field (Syntax.Type.Ty.openPart Core.base child kids field value).1
        (Certificate.Cert.openPart child kids field cert).1 ∧
      ∀ index,
        Certificate.Cert.Total (child (kids.get index))
          ((Syntax.Type.Ty.openPart Core.base child kids field value).2 index)
          ((Certificate.Cert.openPart child kids field cert).2 index) := by
  cases kids with
  | nil => exact ⟨total, fun index => index.elim0⟩
  | cons head rest => exact ⟨total.1, Certificate.Cert.childrenAt_total child head rest _ _ total.2⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.closePart_total (child : Nat → Syntax.Type.Ty)
    (kids : List Nat) (field : Syntax.Type.Ty) (value : field.denote Core.base)
    (cert : Certificate.Cert field)
    (values : (index : Fin kids.length) → (child (kids.get index)).denote Core.base)
    (certs : (index : Fin kids.length) → Certificate.Cert (child (kids.get index)))
    (total : Certificate.Cert.Total field value cert)
    (childrenTotal : ∀ index, Certificate.Cert.Total _ (values index) (certs index)) :
    Certificate.Cert.Total (Syntax.Type.Ty.part child kids field)
      (Syntax.Type.Ty.closePart Core.base child kids field (value, values))
      (Certificate.Cert.closePart child kids field (cert, certs)) := by
  cases kids with
  | nil => exact total
  | cons head rest =>
      exact ⟨total, Certificate.Cert.childrenOf_total child head rest values certs childrenTotal⟩

private def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.openTotalAlgebra
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True) (fun {_children} fields =>
        (sort : Nat) →
          (value : (fields.layerOver child sort).denote Core.base) →
          (cert : Certificate.Cert (fields.layerOver child sort)) →
          Certificate.Cert.Total (fields.layerOver child sort) value cert →
          let layer := fields.openLayer Core.base child sort value
          let evidence := fields.openCert child sort layer.1 cert
          Certificate.Cert.TotalFields fields sort layer.1.val layer.2.1 evidence.1 ∧
            ∀ index, Certificate.Cert.Total _ (layer.2.2 index) (evidence.2 index))
      (fun {_ctors} fields =>
        (value : (Syntax.Type.Ty.sumOf (fields.parts child)).denote Core.base) →
          (cert : Certificate.Cert (Syntax.Type.Ty.sumOf (fields.parts child))) →
          Certificate.Cert.Total (Syntax.Type.Ty.sumOf (fields.parts child)) value cert →
          let layer := fields.openLayer Core.base child value
          let evidence := fields.openCert child layer.1 cert
          Certificate.Cert.TotalFieldList fields layer.1.val layer.2.1 evidence.1 ∧
            ∀ index, Certificate.Cert.Total _ (layer.2.2 index) (evidence.2 index)) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ value _ _ => value.1.elim0
  fieldsCons := fun _ _ head tail sort => by
    cases sort with
    | zero => exact head
    | succ sort => exact tail sort
  listNil := fun value _ _ => value.1.elim0
  listCons := fun {kids _} field tail _ rest => by
    cases tail with
    | nil => exact Certificate.Cert.openPart_total child kids field
    | cons next tail =>
        intro value cert total
        cases value with
        | inl value => exact Certificate.Cert.openPart_total child kids field value cert.1 total
        | inr value => exact rest value cert.2 total

private def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.closeTotalAlgebra
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {children} fields =>
        (sort : Nat) →
          (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
          (field : fields.fieldDenote Core.base sort ctor.val) →
          (cert : fields.cert sort ctor.val) →
          (values : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
            (child ((Syntax.Type.Children.signature children).childSort sort ctor index)).denote
              Core.base) →
          (certs : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
            Certificate.Cert
              (child ((Syntax.Type.Children.signature children).childSort sort ctor index))) →
          Certificate.Cert.TotalFields fields sort ctor.val field cert →
          (∀ index, Certificate.Cert.Total _ (values index) (certs index)) →
          Certificate.Cert.Total (fields.layerOver child sort)
            (fields.closeLayer Core.base child sort ⟨ctor, field, values⟩)
            (fields.closeCert child sort ctor (cert, certs)))
      (fun {ctors} fields =>
        (ctor : Fin ctors.length) →
          (field : fields.fieldDenote Core.base ctor.val) →
          (cert : fields.cert ctor.val) →
          (values : (index : Fin (ctors.get ctor).length) →
            (child ((ctors.get ctor).get index)).denote Core.base) →
          (certs : (index : Fin (ctors.get ctor).length) →
            Certificate.Cert (child ((ctors.get ctor).get index))) →
          Certificate.Cert.TotalFieldList fields ctor.val field cert →
          (∀ index, Certificate.Cert.Total _ (values index) (certs index)) →
          Certificate.Cert.Total (Syntax.Type.Ty.sumOf (fields.parts child))
            (fields.closeLayer Core.base child ⟨ctor, field, values⟩)
            (fields.closeCert child ctor (cert, certs))) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ ctor => ctor.elim0
  fieldsCons := fun _ _ head tail sort => by
    cases sort with
    | zero => exact head
    | succ sort => exact tail sort
  listNil := fun ctor => ctor.elim0
  listCons := fun {kids _} field tail _ rest => by
    cases tail with
    | nil =>
        intro ctor
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact Certificate.Cert.closePart_total child kids field
        | succ ctor => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
    | cons next tail =>
        intro ctor
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact Certificate.Cert.closePart_total child kids field
        | succ ctor => exact rest ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩

private def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.algebraTotalAlgebra
    (child : Nat → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun {_children} fields =>
        (result : Nat → Syntax.Type.Ty) →
          (algebra : (fields.algebraOver child result).denote Core.base) →
          (cert : Certificate.Cert (fields.algebraOver child result)) →
          Certificate.Cert.Total (fields.algebraOver child result) algebra cert →
          (sort : Nat) →
          (layer : (fields.layerOver child sort).denote Core.base) →
          (layerCert : Certificate.Cert (fields.layerOver child sort)) →
          Certificate.Cert.Total (fields.layerOver child sort) layer layerCert →
          ∃ resultCert,
            fields.algebraCertAt child result cert sort layer layerCert = some resultCert ∧
              Certificate.Cert.Total (result sort)
                (fields.algebraAt Core.base child result algebra sort layer) resultCert)
      (fun _ => True) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ _ _ _ _ layer _ _ => layer.1.elim0
  fieldsCons := fun _ tail _ rest => by
    cases tail with
    | nil =>
        intro result algebra cert total sort layer layerCert layerTotal
        cases sort with
        | zero => exact total layer layerCert layerTotal
        | succ sort => exact layer.1.elim0
    | cons next tail =>
        intro result algebra cert total sort layer layerCert layerTotal
        cases sort with
        | zero => exact total.1 layer layerCert layerTotal
        | succ sort =>
            exact rest (fun sort => result (sort + 1)) algebra.2 cert.2 total.2 sort layer layerCert
              layerTotal
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.openLayer_total
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (value : (fields.layerOver child sort).denote Core.base) →
      (cert : Certificate.Cert (fields.layerOver child sort)) →
      Certificate.Cert.Total (fields.layerOver child sort) value cert →
      let layer := fields.openLayer Core.base child sort value
      let evidence := fields.openCert child sort layer.1 cert
      Certificate.Cert.TotalFields fields sort layer.1.val layer.2.1 evidence.1 ∧
        ∀ index, Certificate.Cert.Total _ (layer.2.2 index) (evidence.2 index) :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (Certificate.Cert.openTotalAlgebra child) fields

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.closeLayer_total
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (ctor : (Syntax.Type.Children.signature children).Ctor sort) →
      (field : fields.fieldDenote Core.base sort ctor.val) →
      (cert : fields.cert sort ctor.val) →
      (values : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        (child ((Syntax.Type.Children.signature children).childSort sort ctor index)).denote
          Core.base) →
      (certs : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        Certificate.Cert
          (child ((Syntax.Type.Children.signature children).childSort sort ctor index))) →
      Certificate.Cert.TotalFields fields sort ctor.val field cert →
      (∀ index, Certificate.Cert.Total _ (values index) (certs index)) →
      Certificate.Cert.Total (fields.layerOver child sort)
        (fields.closeLayer Core.base child sort ⟨ctor, field, values⟩)
        (fields.closeCert child sort ctor (cert, certs)) :=
  fun fields => Syntax.Type.Fold.TyFold.walkFields (Certificate.Cert.closeTotalAlgebra child) fields

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.algebraAt_total
    (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (algebra : (fields.algebraOver child result).denote Core.base) →
      (cert : Certificate.Cert (fields.algebraOver child result)) →
      Certificate.Cert.Total (fields.algebraOver child result) algebra cert →
      (sort : Nat) →
      (layer : (fields.layerOver child sort).denote Core.base) →
      (layerCert : Certificate.Cert (fields.layerOver child sort)) →
      Certificate.Cert.Total (fields.layerOver child sort) layer layerCert →
      ∃ resultCert,
        fields.algebraCertAt child result cert sort layer layerCert = some resultCert ∧
          Certificate.Cert.Total (result sort)
            (fields.algebraAt Core.base child result algebra sort layer) resultCert :=
  fun fields =>
    Syntax.Type.Fold.TyFold.walkFields (Certificate.Cert.algebraTotalAlgebra child) fields

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.roll_total {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (value : (Syntax.Type.Ty.layer children fields sort).denote Core.base)
    (cert : Certificate.Cert (Syntax.Type.Ty.layer children fields sort))
    (total : Certificate.Cert.Total (Syntax.Type.Ty.layer children fields sort) value cert) :
    Certificate.Cert.Total (.data children fields sort)
      (Probability.Tree.roll (fields.openLayer Core.base _ sort value))
      (Certificate.Cert.roll fields sort (fields.openLayer Core.base _ sort value).1 cert) := by
  have opened :=
    Certificate.Cert.openLayer_total (.data children fields) fields sort value cert total
  generalize fields.openLayer Core.base (.data children fields) sort value = layer at opened ⊢
  obtain ⟨ctor, field, kids⟩ := layer
  change Certificate.Cert.TotalFields fields sort ctor.val field _ ∧ ∀ index, Certificate.Cert.Total _ (kids index) _
  rw [Certificate.Cert.roll_root]
  exact ⟨opened.1, fun index => by rw [Certificate.Cert.roll_child]; exact opened.2 index⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.unroll_total {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (cert : Certificate.Cert (.data children fields sort))
    (total : Certificate.Cert.Total (.data children fields sort) tree cert) :
    Certificate.Cert.Total (Syntax.Type.Ty.layer children fields sort)
      (fields.closeLayer Core.base _ sort tree.unroll)
      (Certificate.Cert.unroll fields sort tree.unroll.1 cert) := by
  cases tree with
  | node ctor field kids =>
      exact Certificate.Cert.closeLayer_total (.data children fields) fields sort ctor field _ kids
        _ total.1 total.2

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.actualNodes_of_total
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (results : List Syntax.Type.Ty)
    (algebra : (Syntax.Type.Ty.algebra fields results).denote Core.base)
    (algebraCert : Certificate.Cert (Syntax.Type.Ty.algebra fields results))
    (algebraTotal : Certificate.Cert.Total (Syntax.Type.Ty.algebra fields results) algebra
      algebraCert)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (cert : Certificate.Cert (.data children fields sort))
    (total : Certificate.Cert.Total (.data children fields sort) tree cert) :
    Certificate.Cert.ActualNodes fields results algebra algebraCert
      (fun sort value cert => Certificate.Cert.Total (results.getD sort .unit) value cert) tree
      cert := by
  induction tree with
  | node ctor field kids induction =>
      exact ⟨fun index => induction index (Certificate.Cert.child cert index.val _) (total.2 index),
        fun found kidsFound =>
          Certificate.Cert.algebraAt_total (fun sort => results.getD sort .unit) fields
            (fun sort => results.getD sort .unit) algebra algebraCert algebraTotal _ _ _
            (Certificate.Cert.closeLayer_total (fun sort => results.getD sort .unit) fields _ ctor
              field _ (fun index => (found index).1) (fun index => (found index).2) total.1
              fun index => (kidsFound index).2)⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold_total {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (results : List Syntax.Type.Ty)
    (algebra : (Syntax.Type.Ty.algebra fields results).denote Core.base)
    (algebraCert : Certificate.Cert (Syntax.Type.Ty.algebra fields results))
    (algebraTotal : Certificate.Cert.Total (Syntax.Type.Ty.algebra fields results) algebra
      algebraCert)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Core.base)
    (cert : Certificate.Cert (.data children fields sort))
    (total : Certificate.Cert.Total (.data children fields sort) tree cert) :
    ∃ folded,
      Certificate.Cert.fold fields results algebra algebraCert tree cert = some folded ∧
        Certificate.Cert.Total (results.getD sort .unit) folded.1 folded.2 := by
  obtain ⟨folded, found, _, folds⟩ := Certificate.Cert.fold_of_actualNodes fields results algebra algebraCert _ tree cert
    (Certificate.Cert.actualNodes_of_total fields results algebra algebraCert algebraTotal tree cert total)
  exact ⟨folded, found, folds⟩

end Cert

/-- What totality gives at a judgment: a comparison-free value, at an
environment total at its certificates, checks, and its certificate is total.
Argument tuples and code claim nothing. -/
def CheckTotal {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .val ty, phrase =>
      ∀ (pure : Syntax.Core.Pure phrase) (environment : Syntax.Core.Env Core.base context)
        (certs : EnvCert context),
        EnvCert.Total context environment certs →
          phrase.comparisonFree = true →
          ∃ cert,
            check phrase pure environment certs = some cert ∧
              Certificate.Cert.Total ty (phrase.eval Core.base pure environment) cert
  | .args _, _ => True
  | .code _ _, _ => True

/-- A comparison-free value checks at a total environment, to a total
certificate: it makes no comparison that can fail to decide, and every function
it applies answers at its total argument. -/
theorem checkTotal {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : CheckTotal phrase := by
  induction phrase with
  | var boundVar =>
      intro _ environment certs total _
      refine ⟨Var.cert boundVar certs, rfl, ?_⟩
      simp only [phrase_eval]
      exact Var.cert_total boundVar environment certs total
  | unit => intro _ _ _ _ _; exact ⟨(), rfl, trivial⟩
  | literal form value =>
      intro _ _ _ _ _
      exact ⟨_, rfl, Certificate.Cert.total_of_functional _ (literal_functional form) _ _⟩
  | nullary op =>
      cases op with
      | pi => intro _ _ _ _ _; exact ⟨(), rfl, trivial⟩
      | positions shape =>
          intro _ _ _ _ _
          exact ⟨_, rfl, Certificate.Cert.total_of_functional _ rfl _ _⟩
  | argsNil | argsCons => trivial
  | ret
  | prim
  | lift
  | bind
  | score
  | sumCases
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fail
  | fix
  | rankFix
  | foldM
  | normalizeTotal =>
      trivial
  | thunk => intro pure; nomatch pure
  | atomEq left right leftIH rightIH =>
      intro pure environment certs total free
      have free : (left.comparisonFree && right.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨_, leftFound, _⟩ := leftIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨_, rightFound, _⟩ := rightIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨(), ?_, trivial⟩
      simp only [phrase_walk, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some] <;> rfl
  | indexEq left right leftIH rightIH =>
      intro pure environment certs total free
      have free : (left.comparisonFree && right.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨_, leftFound, _⟩ := leftIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨_, rightFound, _⟩ := rightIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨(), ?_, trivial⟩
      simp only [phrase_walk, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some] <;> rfl
  | indexArith op left right leftIH rightIH =>
      intro pure environment certs total free
      have free : (left.comparisonFree && right.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨_, leftFound, _⟩ := leftIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨_, rightFound, _⟩ := rightIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨Certificate.Cert.default _, ?_, Certificate.Cert.total_of_functional _ rfl _ _⟩
      simp only [phrase_walk, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some] <;> rfl
  | pair left right leftIH rightIH =>
      intro pure environment certs total free
      have free : (left.comparisonFree && right.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨leftCert, leftFound, leftTotal⟩ :=
        leftIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨rightCert, rightFound, rightTotal⟩ :=
        rightIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨(leftCert, rightCert), ?_, ?_⟩
      · simp only [phrase_walk, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some] <;>
          rfl
      · simp only [phrase_eval]
        exact ⟨leftTotal, rightTotal⟩
  | projectFirst child induction =>
      intro pure environment certs total free
      have free : child.comparisonFree = true := free
      obtain ⟨childCert, childFound, childTotal⟩ :=
        induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total free
      refine ⟨childCert.1, ?_, ?_⟩
      · simp only [phrase_walk, childFound]; rfl
      · simp only [phrase_eval]
        exact childTotal.1
  | projectSecond child induction =>
      intro pure environment certs total free
      have free : child.comparisonFree = true := free
      obtain ⟨childCert, childFound, childTotal⟩ :=
        induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total free
      refine ⟨childCert.2, ?_, ?_⟩
      · simp only [phrase_walk, childFound]; rfl
      · simp only [phrase_eval]
        exact childTotal.2
  | inl child induction =>
      intro pure environment certs total free
      have free : child.comparisonFree = true := free
      obtain ⟨childCert, childFound, childTotal⟩ :=
        induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total free
      refine ⟨(childCert, Certificate.Cert.default _), ?_, ?_⟩
      · simp only [phrase_walk, childFound]; rfl
      · simp only [phrase_eval]
        exact childTotal
  | inr child induction =>
      intro pure environment certs total free
      have free : child.comparisonFree = true := free
      obtain ⟨childCert, childFound, childTotal⟩ :=
        induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total free
      refine ⟨(Certificate.Cert.default _, childCert), ?_, ?_⟩
      · simp only [phrase_walk, childFound]; rfl
      · simp only [phrase_eval]
        exact childTotal
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro pure environment certs total free
      have free : (scrutinee.comparisonFree && left.comparisonFree && right.comparisonFree) =
          true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨scrutineeCert, scrutineeFound, scrutineeTotal⟩ :=
        scrutineeIH (Syntax.Core.Pure.left pure) environment certs total free.1.1
      simp only [phrase_walk, scrutineeFound, Option.bind_eq_bind, Option.bind_some, phrase_eval]
      revert scrutineeTotal
      generalize scrutinee.eval Core.base (Syntax.Core.Pure.left pure) environment = value
      intro scrutineeTotal
      cases value with
      | inl value =>
          exact leftIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) (value, environment)
            (scrutineeCert.1, certs) ⟨scrutineeTotal, total⟩ free.1.2
      | inr value =>
          exact rightIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) (value, environment)
            (scrutineeCert.2, certs) ⟨scrutineeTotal, total⟩ free.2
  | lam body induction =>
      intro pure environment certs total free
      have free : (!functional _ && body.comparisonFree) = true := free
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
      refine ⟨_, rfl, ?_⟩
      intro point pointCert _
      simp only [phrase_eval]
      exact induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) (point, environment)
        (pointCert, certs) ⟨Certificate.Cert.total_of_functional _ free.1 _ _, total⟩ free.2
  | app function argument functionIH argumentIH =>
      intro pure environment certs total free
      have free : (function.comparisonFree && argument.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨functionCert, functionFound, functionTotal⟩ :=
        functionIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨argumentCert, argumentFound, argumentTotal⟩ :=
        argumentIH (Syntax.Core.Pure.right pure) environment certs total free.2
      obtain ⟨cert, found, resultTotal⟩ := functionTotal _ argumentCert argumentTotal
      refine ⟨cert, ?_, ?_⟩
      · simp only [phrase_walk, functionFound, argumentFound, Option.bind_eq_bind, Option.bind_some]
        exact found
      · simp only [phrase_eval]
        exact resultTotal
  | ite condition left right conditionIH leftIH rightIH =>
      intro pure environment certs total free
      have free : (condition.comparisonFree && left.comparisonFree && right.comparisonFree) =
          true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨_, conditionFound, _⟩ :=
        conditionIH (Syntax.Core.Pure.left pure) environment certs total free.1.1
      simp only [phrase_walk, conditionFound, Option.bind_eq_bind, Option.bind_some, phrase_eval]
      cases condition.eval Core.base (Syntax.Core.Pure.left pure) environment
      · exact rightIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total
          free.2
      · exact leftIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment certs total
          free.1.2
  | binary op left right leftIH rightIH =>
      intro pure environment certs total free
      have free : (!op.compares && left.comparisonFree && right.comparisonFree) = true := free
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
      obtain ⟨_, leftFound, _⟩ := leftIH (Syntax.Core.Pure.left pure) environment certs total free.1.2
      obtain ⟨_, rightFound, _⟩ := rightIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨Certificate.Cert.default _, ?_,
        Certificate.Cert.total_of_functional _ (BinaryOp.result_functional op) _ _⟩
      simp only [phrase_walk, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some,
          BinaryOp.decided_of_compares op free.1.1] <;> rfl
  | unary op child childIH =>
      intro pure environment certs total free
      have free : (!op.compares && child.comparisonFree) = true := free
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
      obtain ⟨_, childFound, _⟩ := childIH pure environment certs total free.2
      refine ⟨Certificate.Cert.default _, ?_,
        Certificate.Cert.total_of_functional _ (UnaryOp.result_functional op) _ _⟩
      simp only [phrase_walk, childFound, Option.bind_eq_bind, Option.bind_some,
          UnaryOp.decided_of_compares op free.1] <;> rfl
  | reduce op numeric tensor tensorIH =>
      intro pure environment certs total free
      have free : (!op.compares && tensor.comparisonFree) = true := free
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
      obtain ⟨_, tensorFound, _⟩ := tensorIH pure environment certs total free.2
      have plain := free.1
      have decided : reduceDecided op numeric (tensor.eval Core.base pure environment) = true := by
        cases op with
        | max | min => cases plain
        | sum | prod => cases numeric <;> rfl
      refine ⟨Certificate.Cert.default _, ?_,
        Certificate.Cert.total_of_functional _ (Numeric.functional numeric) _ _⟩
      simp only [phrase_walk, tensorFound, Option.bind_eq_bind, Option.bind_some, decided] <;> rfl
  | tabulate body induction =>
      intro pure environment certs total free
      have free : body.comparisonFree = true := free
      have checked := fun index =>
        induction pure (index, environment) ((), certs) ⟨trivial, total⟩ free
      simp only [phrase_walk]
      split
      · refine ⟨_, rfl, ?_⟩
        intro index
        simp only [phrase_eval]
        split
        · obtain ⟨_, found, indexTotal⟩ := checked index
          rw [found]
          exact indexTotal
        · rename_i plain
          exact Certificate.Cert.total_of_functional _ (Bool.eq_false_iff.mpr plain) _ _
      · rename_i refused
        refine absurd (List.all_eq_true.mpr fun index _ => ?_) refused
        obtain ⟨_, found, _⟩ := checked index
        rw [found]
        rfl
  | tensorIndex tensor index tensorIH indexIH =>
      intro pure environment certs total free
      have free : (tensor.comparisonFree && index.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨tensorCert, tensorFound, tensorTotal⟩ :=
        tensorIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨_, indexFound, _⟩ := indexIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨tensorCert (index.eval Core.base (Syntax.Core.Pure.right pure) environment), ?_, ?_⟩
      · simp only [phrase_walk, tensorFound, indexFound, Option.bind_eq_bind, Option.bind_some] <;>
          rfl
      · simp only [phrase_eval]
        exact tensorTotal _
  | dotGeneral spec numeric valid lhs rhs lhsIH rhsIH =>
      intro pure environment certs total free
      have free : (lhs.comparisonFree && rhs.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨_, lhsFound, _⟩ := lhsIH (Syntax.Core.Pure.left pure) environment certs total free.1
      obtain ⟨_, rhsFound, _⟩ := rhsIH (Syntax.Core.Pure.right pure) environment certs total free.2
      refine ⟨Certificate.Cert.default _, ?_, ?_⟩
      · simp only [phrase_walk, lhsFound, rhsFound, Option.bind_eq_bind, Option.bind_some]; rfl
      · cases numeric
        exact Certificate.Cert.total_of_functional _ rfl _ _
  | scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH =>
      intro pure environment certs total free
      have free : (baseTensor.comparisonFree && indices.comparisonFree && updates.comparisonFree) = true := free
      simp only [Bool.and_eq_true] at free
      obtain ⟨_, baseFound, _⟩ := baseIH (Syntax.Core.Pure.left pure) environment certs total free.1.1
      obtain ⟨_, indicesFound, _⟩ :=
        indicesIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment certs total free.1.2
      obtain ⟨_, updatesFound, _⟩ :=
        updatesIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total free.2
      refine ⟨Certificate.Cert.default _, ?_, ?_⟩
      · simp only [phrase_walk, baseFound, indicesFound, updatesFound, Option.bind_eq_bind, Option.bind_some]; rfl
      · cases numeric
        exact Certificate.Cert.total_of_functional _ rfl _ _
  | roll child induction =>
      intro pure environment certs total free
      have free : child.comparisonFree = true := free
      obtain ⟨childCert, childFound, childTotal⟩ := induction (Syntax.Core.Pure.right pure) environment certs total free
      refine ⟨Certificate.Cert.roll _ _
          (Syntax.Type.Fields.openLayer Core.base _ _ _
            (child.eval Core.base (Syntax.Core.Pure.right pure) environment)).1
          childCert,
        ?_, ?_⟩
      · simp only [phrase_walk, childFound, Option.bind_eq_bind, Option.bind_some]; rfl
      · simp only [phrase_eval]
        exact Certificate.Cert.roll_total _ _ _ childCert childTotal
  | unroll child same induction =>
      rcases same with ⟨rfl⟩
      intro pure environment certs total free
      have free : child.comparisonFree = true := free
      obtain ⟨childCert, childFound, childTotal⟩ := induction (Syntax.Core.Pure.right pure) environment certs total free
      refine ⟨Certificate.Cert.unroll _ _
          (child.eval Core.base (Syntax.Core.Pure.right pure) environment).unroll.1 childCert,
        ?_, ?_⟩
      · simp only [phrase_walk, childFound, Option.bind_eq_bind, Option.bind_some]; rfl
      · simp only [phrase_eval]
        exact Certificate.Cert.unroll_total _ _ _ childCert childTotal
  | fold algebra tree same algebraIH treeIH =>
      rcases same with ⟨rfl⟩
      intro pure environment certs total free
      have free : (algebra.comparisonFree && tree.comparisonFree) = true := free
      have free := Bool.and_eq_true_iff.mp free
      obtain ⟨algebraCert, algebraFound, algebraTotal⟩ :=
        algebraIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment certs total free.1
      obtain ⟨treeCert, treeFound, treeTotal⟩ :=
        treeIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment certs total free.2
      obtain ⟨folded, foldFound, foldTotal⟩ := Certificate.Cert.fold_total _ _ _ algebraCert algebraTotal _ treeCert treeTotal
      refine ⟨folded.2, ?_, ?_⟩
      · simp only [phrase_walk, algebraFound, treeFound, Option.bind_eq_bind, Option.bind_some,
          foldFound]; rfl
      · simp only [phrase_eval]
        rw [← Certificate.Cert.fold_value _ _ _ _ _ _ folded foldFound]
        exact foldTotal

/-- A comparison-free value checks at a code environment: no comparison its
evaluation makes can fail to decide, and every function it applies is its own
lambda or a trusted one. -/
theorem check_of_comparisonFree {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty)) (pure : Syntax.Core.Pure value)
    (environment : Syntax.Core.Env Core.base context) (free : value.comparisonFree = true) :
    ∃ cert, check value pure environment (EnvCert.trusted context) = some cert :=
  let ⟨cert, found, _⟩ := checkTotal value pure environment (EnvCert.trusted context)
    (EnvCert.trusted_total context environment) free
  ⟨cert, found⟩

/-- Whether a value read at a code environment is accepted: every comparison
its evaluation makes decides, and every function in it is trusted. A function
is trusted when it decides at every key of a finite argument type
(`Cert.full`), or when the value makes no comparison at all
(`Phrase.comparisonFree`), which covers a function of a real. This is the gate
at which `table?` reads a value. A comparison-free value is accepted before it
is checked: its check passes (`check_of_comparisonFree`), so the checker's walk
would only repeat what `comparisonFree` read. -/
def accepts {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty)) (pure : Syntax.Core.Pure value)
    (environment : Syntax.Core.Env Core.base context) : Bool :=
  value.comparisonFree ||
    match check value pure environment (EnvCert.trusted context) with
    | some cert => Certificate.Cert.full ty (value.eval Core.base pure environment) cert
    | none => false

/-- A value whose check passes and whose functions are full is accepted. -/
@[trust_claim] theorem accepts_of_full {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val ty)} {pure : Syntax.Core.Pure value}
    {environment : Syntax.Core.Env Core.base context} {cert : Certificate.Cert ty}
    (found : check value pure environment (EnvCert.trusted context) = some cert)
    (full : Certificate.Cert.full ty (value.eval Core.base pure environment) cert = true) :
    accepts value pure environment = true := by
  unfold accepts
  rw [found]
  exact (Bool.or_eq_true _ _).mpr (Or.inr full)

/-- A comparison-free value whose check passes is accepted. -/
@[trust_claim] theorem accepts_of_comparisonFree {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val ty)} {pure : Syntax.Core.Pure value}
    {environment : Syntax.Core.Env Core.base context} {cert : Certificate.Cert ty}
    (_found : check value pure environment (EnvCert.trusted context) = some cert)
    (free : value.comparisonFree = true) : accepts value pure environment = true := by
  unfold accepts
  rw [free]
  rfl

/-- An accepted value's check passes, and its functions are full or it makes
no comparison. -/
@[trust_claim] theorem accepts_cases {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val ty)} {pure : Syntax.Core.Pure value}
    {environment : Syntax.Core.Env Core.base context}
    (accepted : accepts value pure environment = true) :
    ∃ cert,
      check value pure environment (EnvCert.trusted context) = some cert ∧
        (Certificate.Cert.full ty (value.eval Core.base pure environment) cert = true ∨
          value.comparisonFree = true) := by
  cases free : value.comparisonFree with
  | true =>
      obtain ⟨cert, found⟩ := check_of_comparisonFree value pure environment free
      exact ⟨cert, found, Or.inr rfl⟩
  | false =>
      unfold accepts at accepted
      rw [free, Bool.false_or] at accepted
      split at accepted
      · rename_i cert found
        exact ⟨cert, found, Or.inl accepted⟩
      · cases accepted

end RePPL.Ch.Exact.Check

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
