module

public import RePPL.Choir.Semantics.Value
public import RePPL.Choir.Semantics.Symbolic.Convert
public import RePPL.Choir.Semantics.Symbolic.Data

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Eval

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

abbrev Outcome (α : Type) := Option (Draw.Decision α)

def pureOutcome {α : Type} (value : α) : Option (Draw.Decision α) := some (.leaf value)

def bindOutcome {α β : Type} (source : Option (Draw.Decision α))
    (continuation : α → Option (Draw.Decision β)) : Option (Draw.Decision β) :=
  source.bind fun tree => tree.bindM continuation

@[runtime_only] def ground (store : Value.Store) (operation : Dialect.Op) :
    Option (Draw.Decision Value.Entry) :=
  ((Value.evalPayload store.reify operation).bind Value.Entry.embed).map Draw.Decision.leaf

@[runtime_only] def unary :
    {operand result : Ty} →
      UnaryOp operand result →
      Value operand →
      Option (Draw.Decision (Value result))
  | _, _, .widen le, .inl value =>
      (Value.storedUnary (.widen le) value).map fun answer => .leaf (.inl answer)
  | _, _, .widen _, .inr value => pureOutcome (.inr value)
  | _, _, .neg, .inl value => (Value.storedUnary .neg value).map fun answer => .leaf (.inl answer)
  | _, _, .neg, .inr value => pureOutcome (.inr value.neg)
  | operand, result, op, value =>
      do
        let concrete ← Convert.reify operand value
        let answer ← Value.storedUnary op concrete
        pureOutcome (← Convert.embed result answer)

@[runtime_only] def affineBinary :
    {left right result : Ty} →
      BinaryOp left right result →
      Value left →
      Value right →
      Option (Draw.Decision (Value result))
  | _, _, _, .add _, first, second => pureOutcome (.inr (first.affine.add second.affine))
  | _, _, _, .mul _, first, second =>
      (first.affine.mul? second.affine).map fun value => .leaf (.inr value)
  | _, _, _, .sub, first, second => pureOutcome (.inr (first.affine.sub second.affine))
  | _, _, _, .div _, first, second =>
      (first.affine.div? second.affine).map fun value => .leaf (.inr value)
  | _, _, _, .lt _, first, second =>
      (first.affine.compare? second.affine).map fun cut =>
        match cut with
        | .constant value => .leaf value
        | cut => .branch cut (.leaf true) (.leaf false)
  | _, _, _, _, _, _ => none

@[runtime_only] def binary {left right result : Ty} (op : BinaryOp left right result)
    (first : Value left) (second : Value right) : Option (Draw.Decision (Value result)) :=
  match Convert.reify left first, Convert.reify right second with
  | some a, some b =>
      do
        let answer ← Value.storedBinary op a b
        pureOutcome (← Convert.embed result answer)
  | _, _ => affineBinary op first second

@[runtime_only] def unaryEntry (store : Value.Store) (mnemonic : Dialect.Mnemonic) (child : Nat)
    (result : Ty) : Option (Draw.Decision Value.Entry) := do
  let first ← store child
  let op ← Dialect.Law.unaryOf mnemonic first.ty result
  let tree ← unary op first.value
  return tree.map fun answer => ⟨result, answer⟩

@[runtime_only] def binaryEntry (store : Value.Store) (mnemonic : Dialect.Mnemonic)
    (left right : Nat) (result : Ty) : Option (Draw.Decision Value.Entry) := do
  let first ← store left
  let second ← store right
  let op ← Dialect.Law.binaryOf mnemonic first.ty second.ty result
  let tree ← binary op first.value second.value
  return tree.map fun answer => ⟨result, answer⟩

def observedStructureAlgebra (store : Value.Store) (mnemonic : Dialect.Mnemonic) (other : Nat)
    (result : Ty) :
    TyFold.Lazy.Algebra (fun ty => Value ty → Option (Draw.Decision Value.Entry)) (fun _ => Unit)
      (fun _ => Unit) where
  unit := fun _ => none
  bool := fun _ => none
  atom := fun _ => none
  nat := fun first =>
    if mnemonic == .indexEq then
      (store.read other .nat).map fun second => .leaf ⟨.bool, Nat.beq first second⟩
    else none
  real := fun _ _ => none
  index := fun shape first =>
    if mnemonic == .indexEq then
      (store.read other (.index shape)).map fun second =>
        .leaf ⟨.bool, Shape.indexEqual shape first second⟩
    else none
  product := fun left right _ _ value =>
    match mnemonic with
    | .first => if same : left = result then pureOutcome ⟨result, same ▸ value.1⟩ else none
    | .second => if same : right = result then pureOutcome ⟨result, same ▸ value.2⟩ else none
    | _ => none
  sum := fun _ _ _ _ _ => none
  arrow := fun domain codomain _ _ apply =>
    if mnemonic == .app then
      if same : codomain = result then
        (store.read other domain).bind fun value =>
          (apply value).map fun answers => answers.map fun answer => ⟨result, same ▸ answer⟩
      else none
    else none
  tensor := fun shape element _ table =>
    if mnemonic == .tensorIndex then
      if same : element = result then
        (store.read other (.index shape)).map fun coordinate =>
          .leaf ⟨result, same ▸ table coordinate⟩
      else none
    else none
  thunk := fun _ _ _ _ => none
  data := fun _ _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def observeStructure (store : Value.Store) (mnemonic : Dialect.Mnemonic) (child other : Nat)
    (result : Ty) : Option (Draw.Decision Value.Entry) :=
  (store child).bind fun entry =>
    TyFold.Lazy.walk (observedStructureAlgebra store mnemonic other result) entry.ty entry.value

def resultStructureAlgebra (store : Value.Store) (mnemonic : Dialect.Mnemonic)
    (operands : List Nat) :
    TyFold.Lazy.Algebra (fun _ => Option (Draw.Decision Value.Entry)) (fun _ => Unit)
      (fun _ => Unit) where
  unit := none
  bool :=
    match mnemonic, operands with
    | .indexEq, [left, right] => observeStructure store .indexEq left right .bool
    | _, _ => none
  atom := none
  nat := none
  real := fun _ => none
  index := fun _ => none
  product := fun left right _ _ =>
    match mnemonic, operands with
    | .pair, [first, second] =>
        do
          let head ← store.read first left
          let tail ← store.read second right
          pureOutcome ⟨.product left right, (head, tail)⟩
    | _, _ => none
  sum := fun left right _ _ =>
    match mnemonic, operands with
    | .inl, [child] =>
        (store.read child left).map fun value => .leaf ⟨.sum left right, Sum.inl value⟩
    | .inr, [child] =>
        (store.read child right).map fun value => .leaf ⟨.sum left right, Sum.inr value⟩
    | _, _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def evalStructure (store : Value.Store) : Dialect.Op → Option (Draw.Decision Value.Entry)
  | .mk .first [child] result _ [] => observeStructure store .first child 0 result
  | .mk .second [child] result _ [] => observeStructure store .second child 0 result
  | .mk .app [function, argument] result _ [] =>
      observeStructure store .app function argument result
  | .mk .tensorIndex [tensor, index] result _ [] =>
      observeStructure store .tensorIndex tensor index result
  | .mk .select [condition, onTrue, onFalse] result _ [] =>
      do
        let selected : Bool ← store.read condition .bool
        let value ← store.read (if selected = true then onTrue else onFalse) result
        pureOutcome ⟨result, value⟩
  | .mk .ret [value] result _ [] =>
      (store.read value result).map fun answer => .leaf ⟨result, answer⟩
  | .mk mnemonic operands result _ [] =>
      TyFold.Lazy.walk (resultStructureAlgebra store mnemonic operands) result
  | _ => none

@[runtime_only] def evalPayload (store : Value.Store) (operation : Dialect.Op) :
    Option (Draw.Decision Value.Entry) :=
  match operation.mnemonic with
  | .pair | .first | .second | .inl | .inr | .select | .ret | .app | .tensorIndex =>
      evalStructure store operation
  | .dataRoll | .dataUnroll | .dataFold => Data.evalData store operation
  | _ =>
      match operation with
      | .mk mnemonic [left, right] result _ [] =>
          match binaryEntry store mnemonic left right result with
          | some answer => some answer
          | none => ground store operation
      | .mk mnemonic [child] result _ [] =>
          match unaryEntry store mnemonic child result with
          | some answer => some answer
          | none => ground store operation
      | _ => ground store operation

def regionOpAlgebra (region : Dialect.Region)
    (interpret : Value.Entry → Option (Draw.Decision Value.Entry)) (mnemonic : Dialect.Mnemonic)
    (fallback : Option (Draw.Decision Value.Entry)) :
    TyFold.Lazy.Algebra (fun _ => Option (Draw.Decision Value.Entry)) (fun _ => Unit)
      (fun _ => Unit) where
  unit := fallback
  bool := fallback
  atom := fallback
  nat := fallback
  real := fun _ => fallback
  index := fun _ => fallback
  product := fun _ _ _ _ => fallback
  sum := fun _ _ _ _ => fallback
  arrow := fun argument result _ _ =>
    if mnemonic == .lam then
      if region.argument = some argument then
        pureOutcome ⟨.arrow argument result,
          fun value =>
            bindOutcome (interpret ⟨argument, value⟩) fun entry =>
              (entry.read result).map Draw.Decision.leaf⟩
      else none
    else fallback
  tensor := fun shape element _ =>
    if mnemonic == .tabulate then
      if region.argument = some (.index shape) then
        (Shape.product pureOutcome bindOutcome shape fun index =>
            bindOutcome (interpret ⟨.index shape, index⟩) fun entry =>
              (entry.read element).map Draw.Decision.leaf).map
          fun tree => tree.map fun table => ⟨.tensor shape element, table⟩
      else none
    else fallback
  thunk := fun _ _ _ => fallback
  data := fun _ _ _ _ => fallback
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

mutual

@[runtime_only] def evalOp (store : Value.Store) (next : Nat) :
    Dialect.Op → Option (Draw.Decision Value.Entry)
  | raw@(.mk .lam [] result _ [region]) =>
      TyFold.Lazy.walk
        (regionOpAlgebra region (fun argument => evalRegion store (next + 1) region argument) .lam
          (evalPayload store raw))
        result
  | raw@(.mk .tabulate [] result _ [region]) =>
      TyFold.Lazy.walk
        (regionOpAlgebra region (fun argument => evalRegion store (next + 1) region argument)
          .tabulate (evalPayload store raw))
        result
  | .mk .valueCase [scrutinee] result _ [onLeft, onRight] =>
      match onLeft.argument, onRight.argument with
      | some left, some right =>
          (store.read scrutinee (.sum left right)).bind fun value =>
            match value with
            | .inl value =>
                bindOutcome (evalRegion store (next + 1) onLeft ⟨left, value⟩) fun entry =>
                  (entry.read result).map fun read => .leaf ⟨result, read⟩
            | .inr value =>
                bindOutcome (evalRegion store (next + 1 + onLeft.levels) onRight ⟨right, value⟩)
                  fun entry => (entry.read result).map fun read => .leaf ⟨result, read⟩
      | _, _ => none
  | operation => evalPayload store operation
termination_by op => 2 * op.size
decreasing_by
  all_goals
    simp only [Dialect.Op.size_eq, Dialect.Region.sizes] at *
    omega

@[runtime_only] def evalOps (store : Value.Store) (next : Nat) :
    List Dialect.Op → Option (Draw.Decision Value.Store)
  | [] => pureOutcome store
  | op :: rest =>
      bindOutcome (evalOp store next op) fun entry =>
        evalOps (store.set next entry) (next + op.levels) rest
termination_by ops => 2 * Dialect.Op.sizes ops + 1
decreasing_by
  all_goals
    simp only [Dialect.Op.sizes_cons] at *
    have positive := Dialect.Op.size_positive op
    omega

@[runtime_only] def evalRegion (store : Value.Store) (next : Nat) (region : Dialect.Region)
    (argument : Value.Entry) : Option (Draw.Decision Value.Entry) :=
  bindOutcome (evalOps (store.set next argument) (next + 1) region.body) fun final =>
    (final region.result).map Draw.Decision.leaf
termination_by 2 * region.size
decreasing_by
  all_goals
    simp only [Dialect.Region.size_eq] at *
    omega

end

end RePPL.Choir.Semantics.Symbolic.Eval
