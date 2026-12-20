module

public import RePPL.Ch.Surface.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Measurable

structure Canonical (ty : Syntax.Type.Ty) where
  value : Syntax.Core.Val [] ty
  pure : Syntax.Core.Pure value

namespace Canonical

def zeroIndex? : (shape : Syntax.Type.Shape) → Option (Syntax.Type.Shape.Index shape)
  | [] => some ()
  | 0 :: _ => none
  | (extent + 1) :: rest => (zeroIndex? rest).map fun tail => (⟨0, Nat.zero_lt_succ extent⟩, tail)

def literalAlgebra :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun ty => Option (Syntax.Core.LiteralForm .entry ty))
      (fun _ => Unit) (fun _ => Unit) where
  unit := none
  bool := some .bool
  atom := none
  nat := some .nat
  real := fun domain => if domain.literal then some (.real domain) else none
  index := fun shape => some (.index shape)
  product := fun _ _ left right => do return .product (← left ()) (← right ())
  sum := fun _ _ _ _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun shape _ element => (element ()).map (.tensor shape)
  thunk := fun _ _ _ => none
  data := fun _ _ _ _ => none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def literalType? (ty : Syntax.Type.Ty) : Option (Syntax.Core.LiteralForm .entry ty) :=
  Syntax.Type.Fold.TyFold.Lazy.walk literalAlgebra ty

def emptyEntries? {element : Type} :
    (shape : Syntax.Type.Shape) → Option (Syntax.Type.Shape.Curried shape element)
  | [] => none
  | 0 :: _ => some fun index => index.elim0
  | (_ + 1) :: rest => (emptyEntries? rest).map fun entries _ => entries

def fieldCanonical? {ty : Syntax.Type.Ty} (candidate : Option (Syntax.Core.Val [] ty)) :
    Option (Canonical ty) := do
  let value ← candidate
  if pure : Syntax.Core.Pure value then some ⟨value, pure⟩ else none

def nullaryPart? (children : List Nat) (field : Syntax.Type.Ty)
    (candidate : Option (Syntax.Core.Val [] field)) (child : Nat → Syntax.Type.Ty) :
    Option (Syntax.Core.Val [] (Syntax.Type.Ty.part child children field)) :=
  match children with
  | [] => (fieldCanonical? candidate).map Canonical.value
  | _ :: _ => none

def candidateAlgebra :
    Syntax.Type.Fold.TyFold.Lazy.Algebra (fun ty => Option (Syntax.Core.Val [] ty))
      (fun fields =>
        (child : Nat → Syntax.Type.Ty) →
          (sort : Nat) →
          Option (Syntax.Core.Val [] (fields.layerOver child sort)))
      (fun fields =>
        (child : Nat → Syntax.Type.Ty) →
          Option (Syntax.Core.Val [] (Syntax.Type.Ty.sumOf (fields.parts child)))) where
  unit := some (ch% ())
  bool := some (ch% false)
  atom := some (ch% "")
  nat := some (ch% 0)
  real := fun domain => if domain.literal then some (.rat domain domain.witness) else none
  index := fun shape => (zeroIndex? shape).map (.literal (.index shape))
  product := fun _ _ left right => do
    let leftValue ← left ()
    let rightValue ← right ()
    return ch% (leftValue, rightValue)
  sum := fun _ rightType left right =>
    match left () with
    | some value => some (ch% inl value)
    | none => (right ()).map fun (value : Syntax.Core.Val [] rightType) => ch% inr value
  tensor := fun shape element picked =>
    match picked () with
    | some value => some (ch% tabulate fun (index : Fin shape) => value)
    | none =>
        do
          let kind ← literalType? element
          let entries ← emptyEntries? (element := kind.Carrier) shape
          return .literal (.tensor shape kind) entries
  arrow := fun argument resultType _ result =>
    (result ()).map fun (value : Syntax.Core.Val [] resultType) =>
      ch% fun (input : argument) => value
  thunk := fun _ _ _ => none
  data := fun children fields sort picked => (picked () (.data children fields) sort).map .roll
  fieldsNil := fun _ _ => none
  fieldsCons := fun _ _ head tail child sort =>
    match sort with
    | 0 => head () child
    | sort + 1 => tail () child sort
  listNil := fun _ => none
  listCons := fun {children} {_} field tail picked rest child =>
    let first := nullaryPart? children field (picked ()) child
    match tail with
    | .nil => first
    | .cons (children := nextChildren) next following =>
        let remainingType := Syntax.Type.Ty.sumOf
          ((Syntax.Type.FieldList.cons (children := nextChildren) next following).parts child)
        match first with
        | some value => some (ch% inl value)
        | none =>
            (rest () child).map fun (value : Syntax.Core.Val [] remainingType) => ch% inr value

def candidate? (ty : Syntax.Type.Ty) : Option (Syntax.Core.Val [] ty) :=
  Syntax.Type.Fold.TyFold.Lazy.walk candidateAlgebra ty

@[trust_claim] def synthesize? (ty : Syntax.Type.Ty) : Option (Canonical ty) := do
  let value ← candidate? ty
  if pure : Syntax.Core.Pure value then some ⟨value, pure⟩ else none

def inContext {ty : Syntax.Type.Ty} (canonical : Canonical ty) (context : Syntax.Core.Ctx) :
    Syntax.Core.Val context ty :=
  canonical.value.rename (fun boundVar => nomatch boundVar)

theorem inContext_pure {ty : Syntax.Type.Ty} (canonical : Canonical ty)
    (context : Syntax.Core.Ctx) : Syntax.Core.Pure (canonical.inContext context) :=
  (canonical.value.admitted_rename _).trans canonical.pure

end Canonical
end RePPL.Ch.Meaning.Measurable
