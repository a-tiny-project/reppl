import RePPL.Ch.Countable
import RePPL.Ch.Shape
import RePPL.Ch.Finite
import Trust.Claim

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

namespace RePPL.Ch.Finite

/-! ### Certificates -/

/-- Whether a type holds a function anywhere. A value of a type without one
makes no comparison after it is computed, so any certificate serves it. -/
def functional : Ty → Bool
  | .arrow _ _ => true
  | .product left right => functional left || functional right
  | .sum left right => functional left || functional right
  | .tensor _ element => functional element
  | .list element => functional element
  | _ => false

/-- What the checker knows of a value beyond the value. At an arrow it is a
function from an argument and its certificate to the result's certificate, or
`none` where the application makes an undecided comparison. A sum holds a
certificate for each side. A list holds one per listed element and one for
every element past them. -/
@[implicit_reducible] def Cert : Ty → Type
  | .unit => Unit
  | .bool => Unit
  | .atom => Unit
  | .nat => Unit
  | .real => Unit
  | .nnreal => Unit
  | .positive => Unit
  | .unitInterval => Unit
  | .index _ => Unit
  | .product left right => Cert left × Cert right
  | .sum left right => Cert left × Cert right
  | .arrow argument result => argument.denote base → Cert argument → Option (Cert result)
  | .tensor shape element => Shape.Index shape → Cert element
  | .list element => Cert element × List (Cert element)
  | .thunk _ _ => Unit

namespace Cert

/-- The certificate that claims nothing: every application refuses. -/
def default : (ty : Ty) → Cert ty
  | .unit | .bool | .atom | .nat | .real | .nnreal | .positive | .unitInterval
  | .index _ | .thunk _ _ => ()
  | .product left right => (default left, default right)
  | .sum left right => (default left, default right)
  | .arrow _ _ => fun _ _ => none
  | .tensor _ element => fun _ => default element
  | .list element => (default element, [])

/-- The certificate of a value whose every application decides: the
certificate a code environment gives the values bound in it. -/
def trusted : (ty : Ty) → Cert ty
  | .unit | .bool | .atom | .nat | .real | .nnreal | .positive | .unitInterval
  | .index _ | .thunk _ _ => ()
  | .product left right => (trusted left, trusted right)
  | .sum left right => (trusted left, trusted right)
  | .arrow _ result => fun _ _ => some (trusted result)
  | .tensor _ element => fun _ => trusted element
  | .list element => (trusted element, [])

end Cert

/-- One certificate per binder of a context. -/
@[implicit_reducible] def EnvCert : Ctx → Type
  | [] => Unit
  | ty :: context => Cert ty × EnvCert context

/-- The certificates of a code environment: every binder trusted. -/
def EnvCert.trusted : (context : Ctx) → EnvCert context
  | [] => ()
  | ty :: context => (Cert.trusted ty, EnvCert.trusted context)

/-- One certificate per component of an argument tuple. -/
@[implicit_reducible] def ArgsCert : List Ty → Type
  | [] => Unit
  | ty :: types => Cert ty × ArgsCert types

/-- The certificate a variable reads. -/
def Var.cert : {context : Ctx} → {ty : Ty} → Var context ty → EnvCert context → Cert ty
  | _, _, .head, certs => certs.1
  | _, _, .tail boundVar, certs => Var.cert boundVar certs.2

/-! ### Enumerations -/

/-- Every inhabitant of a finite countable type, or `none` where the type is
infinite. `.nat` has no enumeration, and a product, sum, or tensor containing
it inherits that. -/
def enumerate : {ty : Ty} → Countable ty → Option (List (ty.denote base))
  | _, .unit => some [()]
  | _, .bool => some [false, true]
  | _, .nat => none
  | _, .index shape => some (Shape.enumerate shape)
  | _, .product left right =>
      (enumerate left).bind fun lefts =>
        (enumerate right).map fun rights =>
          lefts.flatMap fun leftValue => rights.map fun rightValue => (leftValue, rightValue)
  | _, .sum left right =>
      (enumerate left).bind fun lefts =>
        (enumerate right).map fun rights =>
          lefts.map Sum.inl ++ rights.map Sum.inr
  | _, .tensor shape element =>
      (enumerate element).map fun elements =>
        Shape.product (fun value => [value]) (fun source continuation => source.flatMap continuation)
          shape fun _ => elements

/-! ### Decisions -/

/-- Whether `base` decides a binary operation at its operands. Only the two
comparisons can fail to decide. -/
def BinaryOp.decided : {left right result : Ty} → BinaryOp left right result →
    left.denote base → right.denote base → Bool
  | _, _, _, .realLt, left, right => (Term.lt? left right).isSome
  | _, _, _, .intervalLt, left, right => (Term.lt? left.val right.val).isSome
  | _, _, _, _, _, _ => true

/-- Whether `base` decides a unary operation at its operand. The guard
compares against zero, and the floor reads only a rational literal. -/
def UnaryOp.decided : {operand result : Ty} → UnaryOp operand result → operand.denote base → Bool
  | _, _, .toPositive, value => (Term.lt? (.rat 0) value).isSome
  | _, _, .natFloor, value => value.natFloor?.isSome
  | _, _, _, _ => true

/-- Fold a tensor from its first entry with a step that may refuse. -/
def foldFirst? {α : Type} {shape : Shape} (step : α → α → Option α) (empty : α)
    (tensor : Shape.Index shape → α) : Option α :=
  match Shape.enumerate shape with
  | [] => some empty
  | first :: rest =>
      rest.foldr (fun index total => total.bind (step (tensor index))) (some (tensor first))

/-- A reduction whose comparison may refuse. A sum or a product compares
nothing. A maximum or a minimum answers only when every comparison it makes
decides, and then it is the reduction under the comparison's answers. -/
def Reduction.apply? {α : Type} {shape : Shape} (add mul : α → α → α)
    (lt? : α → α → Option Bool) (zero one : α) :
    Reduction → (Shape.Index shape → α) → Option α
  | .sum, tensor => some (Shape.fold add zero tensor)
  | .prod, tensor => some (Shape.fold mul one tensor)
  | .max, tensor => foldFirst?
      (fun left right => (lt? left right).map fun less => bif less then right else left)
      zero tensor
  | .min, tensor => foldFirst?
      (fun left right => (lt? left right).map fun less => bif less then left else right)
      zero tensor

/-- Whether `base` decides every comparison of a reduction. -/
def reduceDecided {shape : Shape} (op : Reduction) :
    {element : Ty} → Numeric element → (Shape.Index shape → element.denote base) → Bool
  | _, .real, tensor =>
      (Reduction.apply? base.realAdd base.realMul Term.lt? (base.realLiteral 0)
        (base.realLiteral 1) op tensor).isSome
  | _, .nnreal, tensor =>
      (Reduction.apply? base.nnrealAdd base.nnrealMul (fun left right => Term.lt? left.val right.val)
        (base.nnrealLiteral 0) (base.nnrealLiteral 1) op tensor).isSome

/-- The certificate of a right fold: the step's certificate applied at every
element, from the last to the first, with the running value beside it. An
element past the listed certificates reads `fallback`. -/
def foldCert {element result : Ty}
    (step : element.denote base → result.denote base → result.denote base)
    (stepCert : Cert (.arrow element (.arrow result result)))
    (initial : result.denote base) (initialCert : Cert result) (fallback : Cert element) :
    List (element.denote base) → List (Cert element) →
      Option (result.denote base × Cert result)
  | [], _ => some (initial, initialCert)
  | value :: values, certs => do
      let rest ← foldCert step stepCert initial initialCert fallback values certs.tail
      let partialCert ← stepCert value (certs.headD fallback)
      let cert ← partialCert rest.1 rest.2
      pure (step value rest.1, cert)

/-- A fold certifies when its step does at every element: the step's
certificate gives a partial certificate at each listed value, whichever element
certificate it reads, and that one certifies at every accumulator. The
certificate stands beside the fold's value. -/
theorem foldCert_of_steps {element result : Ty}
    (step : element.denote base → result.denote base → result.denote base)
    (stepCert : Cert (.arrow element (.arrow result result)))
    (initial : result.denote base) (initialCert : Cert result) (fallback : Cert element)
    (values : List (element.denote base)) (certs : List (Cert element))
    (steps : ∀ value ∈ values, ∀ elementCert accumulator accumulatorCert,
      ∃ partialCert, stepCert value elementCert = some partialCert ∧
        (partialCert accumulator accumulatorCert).isSome = true) :
    ∃ cert, foldCert step stepCert initial initialCert fallback values certs =
      some (values.foldr step initial, cert) := by
  induction values generalizing certs with
  | nil => exact ⟨initialCert, rfl⟩
  | cons value rest previous =>
      obtain ⟨restCert, restFound⟩ := previous certs.tail
        fun value member => steps value (List.mem_cons_of_mem _ member)
      obtain ⟨partialCert, partialFound, applied⟩ := steps value List.mem_cons_self
        (certs.headD fallback) (rest.foldr step initial) restCert
      obtain ⟨cert, certFound⟩ := Option.isSome_iff_exists.mp applied
      refine ⟨cert, ?_⟩
      rw [foldCert, restFound, partialFound]
      show (partialCert (rest.foldr step initial) restCert).bind
        (fun cert => some (step value (rest.foldr step initial), cert)) = _
      rw [certFound]
      rfl

/-! ### The checker -/

/-- What checking a judgment gives: at a value, a certificate or a refusal at
each environment and its certificates. Code is checked where `table?` reads its
values, so it has nothing here. -/
@[implicit_reducible] def JCheck (context : Ctx) : Judgment → Type
  | .val ty => Env base context → EnvCert context → Option (Cert ty)
  | .args types => Env base context → EnvCert context → Option (ArgsCert types)
  | .code _ _ => PUnit

/-- Check a pure phrase: follow its evaluation over `base`, refuse at the first
undecided comparison, and otherwise give the value's certificate. -/
def check : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Pure phrase → JCheck context judgment
  | _, _, .var boundVar, _ => fun _ certs => some (Var.cert boundVar certs)
  | _, _, .unit, _ => fun _ _ => some ()
  | _, _, .bool _, _ => fun _ _ => some ()
  | _, _, .atom _, _ => fun _ _ => some ()
  | _, _, .nat _, _ => fun _ _ => some ()
  | _, _, .real _, _ => fun _ _ => some ()
  | _, _, .nnrat _, _ => fun _ _ => some ()
  | _, _, .positive _, _ => fun _ _ => some ()
  | _, _, .interval _, _ => fun _ _ => some ()
  | _, _, .literal (ty := ty) _ _, _ => fun _ _ => some (Cert.default ty)
  | _, _, .atomEq left right, pure => fun environment certs => do
      let _ ← check left (Pure.left pure) environment certs
      let _ ← check right (Pure.right pure) environment certs
      return ()
  | _, _, .indexEq left right, pure => fun environment certs => do
      let _ ← check left (Pure.left pure) environment certs
      let _ ← check right (Pure.right pure) environment certs
      return ()
  | _, _, .indexArith (n := n) _ left right, pure => fun environment certs => do
      let _ ← check left (Pure.left pure) environment certs
      let _ ← check right (Pure.right pure) environment certs
      return (Cert.default (Checked n))
  | _, _, .pair left right, pure => fun environment certs => do
      let leftCert ← check left (Pure.left pure) environment certs
      let rightCert ← check right (Pure.right pure) environment certs
      return (leftCert, rightCert)
  | _, _, .projectFirst child, pure => fun environment certs =>
      (check child (Pure.right (Pure.right pure)) environment certs).map (·.1)
  | _, _, .projectSecond child, pure => fun environment certs =>
      (check child (Pure.right (Pure.right pure)) environment certs).map (·.2)
  | _, _, .inl (right := right) child, pure => fun environment certs =>
      (check child (Pure.right (Pure.right pure)) environment certs).map
        fun cert => (cert, Cert.default right)
  | _, _, .inr (left := left) child, pure => fun environment certs =>
      (check child (Pure.right (Pure.right pure)) environment certs).map
        fun cert => (Cert.default left, cert)
  | _, _, .valueSumCases scrutinee left right, pure => fun environment certs => do
      let scrutineeCert ← check scrutinee (Pure.left pure) environment certs
      match scrutinee.eval base (Pure.left pure) environment with
      | .inl value =>
          check left (Pure.left (Pure.right pure)) (value, environment) (scrutineeCert.1, certs)
      | .inr value =>
          check right (Pure.right (Pure.right pure)) (value, environment) (scrutineeCert.2, certs)
  | _, _, .lam (argument := argumentType) body, pure => fun environment certs =>
      some fun argument argumentCert =>
        check body (Pure.right (Pure.right pure)) (argumentType.share base argument, environment)
          (argumentCert, certs)
  | _, _, .app function argument, pure => fun environment certs => do
      let functionCert ← check function (Pure.left pure) environment certs
      let argumentCert ← check argument (Pure.right pure) environment certs
      functionCert (argument.eval base (Pure.right pure) environment) argumentCert
  | _, _, .ite condition left right, pure => fun environment certs => do
      let _ ← check condition (Pure.left pure) environment certs
      match condition.eval base (Pure.left pure) environment with
      | true => check left (Pure.left (Pure.right pure)) environment certs
      | false => check right (Pure.right (Pure.right pure)) environment certs
  | _, _, .binary (result := result) op left right, pure => fun environment certs => do
      let _ ← check left (Pure.left pure) environment certs
      let _ ← check right (Pure.right pure) environment certs
      if BinaryOp.decided op (left.eval base (Pure.left pure) environment)
          (right.eval base (Pure.right pure) environment) then
        some (Cert.default result)
      else
        none
  | _, _, .nullary (result := result) _, _ => fun _ _ => some (Cert.default result)
  | _, _, .unary (result := result) op child, pure => fun environment certs => do
      let _ ← check child pure environment certs
      if UnaryOp.decided op (child.eval base pure environment) then
        some (Cert.default result)
      else
        none
  | _, _, .reduce (element := element) op numeric tensor, pure => fun environment certs => do
      let _ ← check tensor pure environment certs
      if reduceDecided op numeric (tensor.eval base pure environment) then
        some (Cert.default element)
      else
        none
  | _, _, .tabulate (shape := shape) (element := element) body, pure =>
      fun environment certs =>
        if (Shape.enumerate shape).all fun index =>
            (check body pure (index, environment) ((), certs)).isSome then
          some fun index =>
            if functional element then
              (check body pure (index, environment) ((), certs)).getD (Cert.default element)
            else
              Cert.default element
        else
          none
  | _, _, .tensorIndex tensor index, pure => fun environment certs => do
      let tensorCert ← check tensor (Pure.left pure) environment certs
      let _ ← check index (Pure.right pure) environment certs
      return (tensorCert (index.eval base (Pure.right pure) environment))
  | _, _, .listNil (element := element), _ => fun _ _ => some (Cert.default element, [])
  | _, _, .listCons head tail, pure => fun environment certs => do
      let headCert ← check head (Pure.left pure) environment certs
      let tailCert ← check tail (Pure.right pure) environment certs
      return (tailCert.1, headCert :: tailCert.2)
  | _, _, .listView child, pure => fun environment certs => do
      let listCert ← check child pure environment certs
      return ((), (listCert.2.headD listCert.1, (listCert.1, listCert.2.tail)))
  | _, _, .listFold step initial values, pure => fun environment certs => do
      let stepCert ← check step (Pure.left pure) environment certs
      let initialCert ← check initial (Pure.left (Pure.right pure)) environment certs
      let valuesCert ← check values (Pure.right (Pure.right pure)) environment certs
      let folded ← foldCert (step.eval base (Pure.left pure) environment) stepCert
        (initial.eval base (Pure.left (Pure.right pure)) environment) initialCert valuesCert.1
        (values.eval base (Pure.right (Pure.right pure)) environment) valuesCert.2
      return folded.2
  | _, _, .argsNil, _ => fun _ _ => some ()
  | _, _, .argsCons first rest, pure => fun environment certs => do
      let firstCert ← check first (Pure.left pure) environment certs
      let restCert ← check rest (Pure.right pure) environment certs
      return (firstCert, restCert)
  | _, _, .ret _, _ => ⟨⟩
  | _, _, .realFn _ _, _ => ⟨⟩
  | _, _, .prim _ _, _ => ⟨⟩
  | _, _, .lift _, _ => ⟨⟩
  | _, _, .bind _ _, _ => ⟨⟩
  | _, _, .score _, _ => ⟨⟩
  | _, _, .normalize _, _ => ⟨⟩
  | _, _, .sumCases _ _ _, _ => ⟨⟩
  | _, _, .superpose _ _, _ => ⟨⟩
  | _, _, .mem _ _, _ => ⟨⟩
  | _, _, .vmap _ _, _ => ⟨⟩
  | _, _, .thunk _, pure => absurd pure Bool.false_ne_true
  | _, _, .force _, _ => ⟨⟩
  | _, _, .recur _, _ => ⟨⟩
termination_by structural _ _ phrase => phrase

arm_equations check

/-! ### Earning trust -/

/-- Whether `full` accepts every listed value at its certificate, one past the
listed certificates read at `fallback`. It is apart from `Cert.full` so that
`Cert.full` recurses structurally and reduces in the kernel. -/
def Cert.fullList {α β : Type} (full : α → β → Bool) (fallback : β) :
    List α → List β → Bool
  | [], _ => true
  | value :: values, certs =>
      full value (certs.headD fallback) && Cert.fullList full fallback values certs.tail

/-- Whether a value's certificate accepts every application a table's reader
can make: a function at every key of its finite argument type, recursively
into its results and into the parts of a product, a sum, a tensor or a list.
A function whose argument has no finite enumeration is refused. A type without
a function is accepted at once. -/
def Cert.full : (ty : Ty) → ty.denote base → Cert ty → Bool
  | .arrow argument result, function, cert =>
      match Key.infer argument with
      | none => false
      | some key =>
          match enumerate key.countable with
          | none => false
          | some keys => keys.all fun point =>
              match cert point (Cert.default argument) with
              | some resultCert => Cert.full result (function point) resultCert
              | none => false
  | .product left right, value, cert =>
      Cert.full left value.1 cert.1 && Cert.full right value.2 cert.2
  | .sum left right, value, cert =>
      match value with
      | .inl value => Cert.full left value cert.1
      | .inr value => Cert.full right value cert.2
  | .tensor shape element, value, cert =>
      !functional element ||
        (Shape.enumerate shape).all fun index => Cert.full element (value index) (cert index)
  | .list element, values, certs =>
      !functional element ||
        Cert.fullList (fun value cert => Cert.full element value cert) certs.1 values certs.2
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .real, _, _ | .nnreal, _, _
  | .positive, _, _ | .unitInterval, _, _ | .index _, _, _ | .thunk _ _, _, _ => true
termination_by structural ty => ty

/-! ### Tabular types and programs -/

/-- Every function in the type has a finite argument type, so the checker can
visit every application a table's reader makes. -/
def tabular : Ty → Bool
  | .arrow argument result =>
      (match Key.infer argument with
        | none => false
        | some key => (enumerate key.countable).isSome) && tabular result
  | .product left right => tabular left && tabular right
  | .sum left right => tabular left && tabular right
  | .tensor _ element => tabular element
  | .list element => tabular element
  | _ => true

/-- Every value a program's table reads has a tabular type: the values it
returns, the sums it cases on, and the tensors it maps over. -/
def tabularCode : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret (result := result) _ => tabular result
  | _, _, .lift body => tabularCode body
  | _, _, .bind source continuation => tabularCode source && tabularCode continuation
  | _, _, .normalize body => tabularCode body
  | _, _, .sumCases (left := left) (right := right) _ onLeft onRight =>
      tabular (.sum left right) && tabularCode onLeft && tabularCode onRight
  | _, _, .superpose _ body => tabularCode body
  | _, _, .vmap (shape := shape) (argument := argument) _ body =>
      tabular (.tensor shape argument) && tabularCode body
  | _, _, _ => true

/-! ### Earning trust without comparisons -/

/-- Whether a binary operation compares. Every other operation is a term's
smart constructor, whose denotation is the operation's at every operand. -/
def _root_.RePPL.Ch.BinaryOp.compares : {left right result : Ty} → BinaryOp left right result → Bool
  | _, _, _, .realLt | _, _, _, .intervalLt => true
  | _, _, _, _ => false

/-- Whether a unary operation can fail to decide: the guard, which compares,
and the floor, which reads only a literal. -/
def _root_.RePPL.Ch.UnaryOp.compares : {operand result : Ty} → UnaryOp operand result → Bool
  | _, _, .toPositive | _, _, .natFloor => true
  | _, _, _ => false

/-- A unary operation that makes no comparison decides at every operand. -/
theorem UnaryOp.decided_of_compares {operand result : Ty} (op : UnaryOp operand result)
    (plain : op.compares = false) {value : operand.denote base} :
    UnaryOp.decided op value = true := by
  cases op <;> first | rfl | cases plain

/-- Whether a reduction compares: a maximum or a minimum does. -/
def _root_.RePPL.Ch.Reduction.compares : Reduction → Bool
  | .max | .min => true
  | .sum | .prod => false

/-- Whether a value phrase makes no comparison and binds no function: it has
no strict order, no maximum or minimum reduction, and every lambda in it takes
an argument whose type holds no function. Its evaluation over `base` never
consults `Term.lt?`. A function it builds applies only its own lambdas, at data
arguments, and the trusted functions of its environment, so every application
of it is the real one, at every argument. Code has no value here and is not
comparison free. -/
def _root_.RePPL.Ch.Phrase.comparisonFree : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .atom _ | _, _, .nat _
  | _, _, .real _ | _, _, .nnrat _ | _, _, .positive _ | _, _, .interval _
  | _, _, .literal _ _ | _, _, .nullary _ | _, _, .listNil | _, _, .argsNil => true
  | _, _, .atomEq left right | _, _, .indexEq left right | _, _, .indexArith _ left right
  | _, _, .pair left right | _, _, .app left right | _, _, .tensorIndex left right
  | _, _, .listCons left right | _, _, .argsCons left right =>
      left.comparisonFree && right.comparisonFree
  | _, _, .projectFirst child | _, _, .projectSecond child | _, _, .inl child
  | _, _, .inr child | _, _, .tabulate child
  | _, _, .listView child => child.comparisonFree
  | _, _, .unary op child => !op.compares && child.comparisonFree
  | _, _, .valueSumCases scrutinee left right | _, _, .ite scrutinee left right
  | _, _, .listFold scrutinee left right =>
      scrutinee.comparisonFree && left.comparisonFree && right.comparisonFree
  | _, _, .lam (argument := argument) body => !functional argument && body.comparisonFree
  | _, _, .binary op left right =>
      !op.compares && left.comparisonFree && right.comparisonFree
  | _, _, .reduce op _ tensor => !op.compares && tensor.comparisonFree
  | _, _, .ret _ | _, _, .realFn _ _ | _, _, .prim _ _ | _, _, .lift _ | _, _, .bind _ _
  | _, _, .score _ | _, _, .normalize _ | _, _, .sumCases _ _ _ | _, _, .superpose _ _
  | _, _, .mem _ _ | _, _, .vmap _ _ | _, _, .thunk _ | _, _, .force _ | _, _, .recur _ => false
termination_by structural _ _ phrase => phrase

/-- Whether a value read at a code environment is accepted: every comparison
its evaluation makes decides, and every function in it is trusted. A function
is trusted when it decides at every key of a finite argument type
(`Cert.full`), or when the value makes no comparison at all
(`Phrase.comparisonFree`), which covers a function of a real. This is the gate
at which `table?` reads a value. -/
def accepts {context : Ctx} {ty : Ty} (value : Phrase context (.val ty)) (pure : Pure value)
    (environment : Env base context) : Bool :=
  match check value pure environment (EnvCert.trusted context) with
  | some cert => Cert.full ty (value.eval base pure environment) cert || value.comparisonFree
  | none => false

/-- A value whose check passes and whose functions are full is accepted. -/
@[trust_claim] theorem accepts_of_full {context : Ctx} {ty : Ty} {value : Phrase context (.val ty)}
    {pure : Pure value} {environment : Env base context} {cert : Cert ty}
    (found : check value pure environment (EnvCert.trusted context) = some cert)
    (full : Cert.full ty (value.eval base pure environment) cert = true) :
    accepts value pure environment = true := by
  unfold accepts
  rw [found]
  exact (Bool.or_eq_true _ _).mpr (Or.inl full)

/-- A comparison-free value whose check passes is accepted. -/
@[trust_claim] theorem accepts_of_comparisonFree {context : Ctx} {ty : Ty} {value : Phrase context (.val ty)}
    {pure : Pure value} {environment : Env base context} {cert : Cert ty}
    (found : check value pure environment (EnvCert.trusted context) = some cert)
    (free : value.comparisonFree = true) :
    accepts value pure environment = true := by
  unfold accepts
  rw [found]
  exact (Bool.or_eq_true _ _).mpr (Or.inr free)

/-- An accepted value's check passes, and its functions are full or it makes
no comparison. -/
@[trust_claim] theorem accepts_cases {context : Ctx} {ty : Ty} {value : Phrase context (.val ty)}
    {pure : Pure value} {environment : Env base context}
    (accepted : accepts value pure environment = true) :
    ∃ cert, check value pure environment (EnvCert.trusted context) = some cert ∧
      (Cert.full ty (value.eval base pure environment) cert = true ∨
        value.comparisonFree = true) := by
  unfold accepts at accepted
  split at accepted
  · rename_i cert found
    exact ⟨cert, found, (Bool.or_eq_true _ _).mp accepted⟩
  · cases accepted

/-- Whether an argument tuple read at a code environment is accepted. -/
def acceptsArgs {context : Ctx} {types : List Ty} (arguments : Phrase context (.args types))
    (pure : Pure arguments) (environment : Env base context) : Bool :=
  match check arguments pure environment (EnvCert.trusted context) with
  | some cert => fullArgs types (arguments.eval base pure environment) cert
  | none => false
where
  /-- Every component's certificate. -/
  fullArgs : (types : List Ty) → Args.Denote base types → ArgsCert types → Bool
    | [], _, _ => true
    | ty :: types, values, certs => Cert.full ty values.1 certs.1 && fullArgs types values.2 certs.2

end RePPL.Ch.Finite
