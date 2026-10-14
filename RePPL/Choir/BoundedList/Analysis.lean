import RePPL.Choir.BoundedList

/-! Syntax-derived list summaries for module admission.

Closure summaries retain the actual region and its lexical environment. A
fold is checked one visit at a time, up to the source list's bound.
`constructorStep` recognizes the step that appends one cons per visit. No
transfer uses it.

`Bound.lean` proves that an accepted module produces no list past the
capacity under the occurrence rules of `Reach.lean`. Native list admission
remains disabled until those rules are shown to include the evaluator's steps.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Analysis

open RePPL.Ch

/-- Element storage can use existing lanes. Nested lists, functions and thunks
require different ownership and are outside this finite-record layout. -/
def elementCarried : Ty → Bool
  | .unit | .bool | .atom | .nat | .real | .nnreal | .positive | .unitInterval | .index _ => true
  | .product left right | .sum left right => elementCarried left && elementCarried right
  | .tensor _ element => elementCarried element
  | .list _ | .arrow _ _ | .thunk _ _ => false

/-- A summary retains structural paths through products, sums and tensors.
A closure captures summaries by value at its definition, rather than reading
an environment later modified by another region or child. -/
inductive Summary where
  | absent
  | plain
  | list (bound : Nat)
  | pair (left right : Summary)
  | choice (left right : Summary)
  | tensor (element : Summary)
  | closure (level : Nat) (operation : Op) (captured : Nat → Option Summary)

/-- Unknown joins refuse. Closure identity cannot be inferred from an arrow
type, so a join between closures requires separate region checking. -/
def join : Summary → Summary → Option Summary
  | .absent, other | other, .absent => some other
  | .plain, .plain => some .plain
  | .list left, .list right => some (.list (max left right))
  | .pair left right, .pair otherLeft otherRight => do
      pure (.pair (← join left otherLeft) (← join right otherRight))
  | .choice left right, .choice otherLeft otherRight => do
      pure (.choice (← join left otherLeft) (← join right otherRight))
  | .tensor element, .tensor other => (join element other).map .tensor
  | _, _ => none

/-- Head computations in a constructor fold must be pure, contain no region
or list producer, and leave the accumulator unread. Calls/folds are refused
here because a scalar result can still hide a list-producing temporary. -/
def headOperation (accumulator : Nat) (op : Op) : Bool :=
  elementCarried op.result && op.regions.isEmpty &&
    !(op.operands.contains accumulator) &&
    match op.mnemonic with
    | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval
    | .atomEq | .indexEq | .index | .tensor | .pair | .first | .second | .inl | .inr | .select
    | .intervalLt | .realAdd | .realMul | .realSub | .realDiv | .realExp | .realLog | .realLgamma | .realLog1p
    | .realSin | .realCos | .realAtan | .realNormalCdf | .realLogNormalCdf
    | .realSqrt
    | .realPi | .natToReal | .natFloor | .intervalToReal | .intervalToNNReal | .toNNReal | .nnrealToReal | .positiveToReal
    | .positiveToNNReal | .toPositive | .natAdd | .natSub | .natLt | .realNeg | .realLt | .nnrealAdd | .nnrealMul | .reduceSum
    | .reduceMax | .reduceMin | .reduceProd | .tensorIndex | .ret => true
    | _ => false

/-- Check the actual innermost lambda body: scalar prefix, then one cons using
the accumulator exactly as its tail, and yielding that cons's level. -/
def constructorBody (element : Ty) (accumulator next : Nat) : List Op → Nat → Bool
  | [.mk .listCons [head, tail] (.list result) _ []], yielded =>
      result == element && tail == accumulator && head != accumulator && yielded == next
  | op :: rest, yielded =>
      headOperation accumulator op && constructorBody element accumulator (next + 1) rest yielded
  | _, _ => false

/-- Recognize the nested lambdas that Lower.emit writes for append/map. The
outer argument level and both region yields are verified, not asserted by an
attribute. Captured head values can retain their lexical operand levels. -/
def constructorStep (level : Nat) : Op → Bool
  | .mk .lam [] (.arrow input (.arrow (.list element) (.list result))) _
      [.mk (some outerArgument)
        [.mk .lam [] (.arrow innerArgument (.list innerResult)) _
          [.mk (some innerBlock) body innerYield]] outerYield] =>
      input == outerArgument && innerArgument == .list element && innerBlock == .list element &&
        element == result && element == innerResult && elementCarried element &&
        outerYield == level + 2 && constructorBody element (level + 3) (level + 4) body innerYield
  | _ => false

/-- Abstract SSA bindings. Closure snapshots use this same immutable map. -/
def Environment : Type := Nat → Option Summary

namespace Environment

def empty : Environment := fun _ => none

def set (environment : Environment) (level : Nat) (value : Summary) : Environment :=
  fun probe => if probe = level then some value else environment probe

end Environment

/-- Check every structural list site in a produced value. A closure produces
no record until called; its call body must be checked at the argument summary. -/
def fits (capacity : Nat) : Summary → Bool
  | .absent | .plain | .closure _ _ _ => true
  | .list bound => bound ≤ capacity
  | .pair left right | .choice left right => fits capacity left && fits capacity right
  | .tensor element => fits capacity element

/-- Profile a declared argument type. Lists need an explicit bound; unknown
functions/thunks and nested list elements are refused. -/
def profile (bound : Nat) : Ty → Option Summary
  | .list element => if elementCarried element then some (.list bound) else none
  | .product left right => do pure (.pair (← profile bound left) (← profile bound right))
  | .sum left right => do pure (.choice (← profile bound left) (← profile bound right))
  | .tensor _ element => (profile bound element).map .tensor
  | .arrow _ _ | .thunk _ _ => none
  | _ => some .plain

/-- Direct transfers on actual operations, retaining paths through aggregates.
Calls, folds and regions have their own checks rather than a scalar fallback. -/
def direct (environment : Environment) (next : Nat) : Op → Option Summary
  | .mk .listNil [] (.list element) _ [] =>
      if elementCarried element then some (.list 0) else none
  | .mk .listCons [_, tail] (.list element) _ [] => do
      if !elementCarried element then none else do
        let .list bound ← environment tail | none
        pure (.list (bound + 1))
  | .mk .listView [child] (.sum .unit (.product element (.list other))) _ [] => do
      if element != other then none else do
        let .list bound ← environment child | none
        let tail ← if bound = 0 then pure Summary.absent else do
          pure (.pair (← profile 0 element) (.list (bound - 1)))
        pure (.choice .plain tail)
  | .mk .inl [child] (.sum _ _) _ [] => (environment child).map (fun value => .choice value .absent)
  | .mk .inr [child] (.sum _ _) _ [] => (environment child).map (fun value => .choice .absent value)
  | .mk .inl [_] _ _ [] | .mk .inr [_] _ _ [] => none
  | .mk .tensorIndex [child, _] _ _ [] => do
      let .tensor element ← environment child | none
      pure element
  | .mk .pair [left, right] (.product _ _) _ [] => do
      pure (.pair (← environment left) (← environment right))
  | .mk .pair [_, _] _ _ [] => none
  | .mk .first [child] result _ [] => do
      match ← environment child with
      | .pair left _ => pure left
      | .plain => if elementCarried result then some .plain else none
      | _ => none
  | .mk .second [child] result _ [] => do
      match ← environment child with
      | .pair _ right => pure right
      | .plain => if elementCarried result then some .plain else none
      | _ => none
  | .mk .select [_, left, right] _ _ [] => do
      join (← environment left) (← environment right)
  | .mk .ret [child] _ _ [] => environment child
  | op@(.mk .lam [] (.arrow _ _) _ [_]) => some (.closure next op environment)
  | op => if headOperation next op then profile 0 op.result else none

mutual

/-- Every produced summary fits before its SSA binding is written. Fuel
exhaustion refuses: it cannot hide an unchecked producer or region. -/
def operation (fuel capacity : Nat) (environment : Environment) (next : Nat)
    (op : Op) : Option Summary := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let answer ← match op with
    | .mk .app [function, argument] _ _ [] =>
        apply fuel capacity (← environment function) (← environment argument)
    | .mk .valueCase [scrutinee] _ _ [left, right]
    | .mk .codeCase [scrutinee] _ _ [left, right] => do
        let .choice first second ← environment scrutinee | none
        let a ← match first with
          | .absent => pure Summary.absent
          | argument => region fuel capacity environment (next + 1) left argument
        let b ← match second with
          | .absent => pure Summary.absent
          | argument => region fuel capacity environment (next + 1 + left.levels) right argument
        join a b
    | .mk .tabulate [] (.tensor shape element) _ [body] => do
        if shape.foldr (· * ·) 1 = 0 then pure (.tensor .absent) else
          pure (.tensor (← region fuel capacity environment (next + 1) body .plain))
    | .mk .vmap [values] (.tensor shape _) _ [body] => do
        let .tensor item ← environment values | none
        if shape.foldr (· * ·) 1 = 0 then pure (.tensor .absent) else
          pure (.tensor (← region fuel capacity environment (next + 1) body item))
    | .mk .listFold [step, initial, values] _ _ [] => do
        let .list length ← environment values | none
        let start ← environment initial
        let function ← environment step
        fold fuel capacity length function start
    | .mk .listIterate [initial, values] result _ [body] => do
        let .list length ← environment values | none
        let some (.product element state) := body.argument | none
        if state != result then none else
          iterate fuel capacity environment (next + 1) body element length (← environment initial)
    | .mk .loop [] _ _ [.mk none body yielded] => do
        let final ← operations fuel capacity environment (next + 1) body
        let .choice _ accepted ← final yielded | none
        pure accepted
    | .mk .uniform [] .unitInterval _ [] | .mk .categorical [_] (.index [_]) _ [] =>
        pure .plain
    | _ => direct environment next op
    if fits capacity answer then pure answer else none

/-- Analyze all temporaries, even if a later operation discards them. -/
def operations (fuel capacity : Nat) (environment : Environment) (next : Nat)
    (ops : List Op) : Option Environment :=
  match fuel, ops with
  | _, [] => some environment
  | 0, _ :: _ => none
  | fuel + 1, op :: rest => do
      let answer ← operation fuel capacity environment next op
      operations fuel capacity (environment.set next answer) (next + op.levels) rest

/-- Region arguments and bodies follow the actual global level numbering. -/
def region (fuel capacity : Nat) (environment : Environment) (next : Nat)
    (body : Region) (argument : Summary) : Option Summary := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if !fits capacity argument then none else do
        let initial := if body.argument.isSome then environment.set next argument else environment
        let first := next + if body.argument.isSome then 1 else 0
        let final ← operations fuel capacity initial first body.body
        final body.result

/-- Calls restore the immutable lexical environment of the actual lambda. -/
def apply (fuel capacity : Nat) : Summary → Summary → Option Summary
  | .closure level (.mk .lam [] _ _ [body]) captured, argument =>
      match fuel with
      | 0 => none
      | fuel + 1 => region fuel capacity captured (level + 1) body argument
  | _, _ => none

/-- Join the initial and visited accumulator bounds, covering every possible
input length up to the source bound. Every step's temporaries are checked. -/
def fold (fuel capacity length : Nat) (function initial : Summary) : Option Summary := do
  match fuel, length with
  | _, 0 => pure initial
  | 0, _ + 1 => none
  | fuel + 1, length + 1 =>
      let .closure _ (.mk .lam [] (.arrow input _) _ _) _ := function | none
      let inner ← apply fuel capacity function (← profile 0 input)
      let answer ← apply fuel capacity inner initial
      fold fuel capacity length function (← join initial answer)

/-- Join the initial and visited states forward, covering every input length
up to the source bound. Each element runs the body from the same environment,
at the element's profile beside the state joined so far. Each element spends
one unit of fuel, so a list of the capacity's length spends the capacity term
of `listFuel`. -/
def iterate (fuel capacity : Nat) (environment : Environment) (next : Nat) (body : Region)
    (element : Ty) (length : Nat) (current : Summary) : Option Summary := do
  match fuel, length with
  | _, 0 => pure current
  | 0, _ + 1 => none
  | fuel + 1, length + 1 =>
      let answer ← region fuel capacity environment next body (.pair (← profile 0 element) current)
      iterate fuel capacity environment next body element length (← join current answer)

end

/-- Closed modules start from no bindings. An open module requires an
independently declared argument bound, checked against the capacity. -/
def module (fuel capacity : Nat) (inputBound : Option Nat) (source : Module) : Option Summary := do
  let (environment, next) ← match source.entry.argument with
    | none => pure (Environment.empty, 1)
    | some argument => do
        let bound ← inputBound
        if bound > capacity then none else do
          pure (Environment.empty.set 1 (← profile bound argument), 2)
  let final ← operations fuel capacity environment next source.entry.body
  let answer ← final source.entry.result
  match source.entry.argument, source.result with
  | none, .arrow argument _ => do
      let bound ← inputBound
      if bound > capacity then none else
        apply fuel capacity answer (← profile bound argument)
  | _, _ => pure answer

/-- A view's evaluator equality needs only the successful source read. -/
@[trust_claim] theorem view_eq (store : Store) (next child : Nat) (element : Ty)
    (attributes : List (String × Attr)) (head : Value element) (tail : List (Value element))
    (read : store.read child (.list element) = some (head :: tail)) :
    evalOp store next (.mk .listView [child] (.sum .unit (.product element (.list element)))
      attributes []) = some ⟨.sum .unit (.product element (.list element)), .inr (head, tail)⟩ := by
  simp [evalOp, read]

/-- The nonempty tail bound follows the related operand environment. -/
@[trust_claim] theorem view_tail_bound (store : Store) (bounds : Bounds) (related : Related store bounds)
    (child bound : Nat) (element : Ty) (head : Value element) (tail : List (Value element))
    (inferred : bounds child element = some bound)
    (read : store.read child (.list element) = some (head :: tail)) : tail.length ≤ bound - 1 := by
  have fits := related child element (head :: tail) bound inferred read
  simp only [List.length_cons] at fits
  omega

end RePPL.Choir.BoundedList.Analysis
