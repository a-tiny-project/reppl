module

public import Church.Native
public import RePPL.Ch.Syntax.Binding.Hold
public import RePPL.Choir.Lower
public import RePPL.Choir.Lower.Fusion.Default

public section

/-! Programs that hold literals outside their code.

A module's literals are bounded (`Limits.executing`), since each is written
into the module and into the code compiled from it. A program whose literals
are past the bounds is compiled as its body in one argument, a pair
(`Held.packed`): the literals taken out are its first component and the
program's own argument its second. The literals cross as words, in the lanes
of their types, and are bound to the program's handle once
(`Native.compileHolding`), so a call passes the program's own argument alone.

`compile` decides what to take out from the literals' costs: every tensor
literal whose own cost is past a bound, and then the largest left while the
module's literals together are past one. A program that fits as written is
lowered and compiled as written.
-/

set_option autoImplicit false

namespace Church.Hold

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding.Hold
open RePPL.Choir RePPL.Choir.Dialect RePPL.Choir.Dialect.Limits RePPL.Choir.Lower

/-- Append the words of a curried tensor's entries, in index order. -/
def curriedWords {entry : Type} (write : entry → ByteArray → Option ByteArray) :
    (shape : Shape) → Shape.Curried shape entry → ByteArray → Option ByteArray
  | [], value, out => write value out
  | extent :: rest, tensor, out =>
      (List.finRange extent).foldlM
        (fun out coordinate => curriedWords write rest (tensor coordinate) out) out

/-- Append the words a literal crosses as: the lanes of its type, a real as the
double the writer rounds it to (`Writer.doubleBits`). Nothing for an atom,
which crosses under a table of names, and for a natural or a real past what a
written literal carries. -/
def literalWords : {place : LiteralPlace} → {ty : Ty} → (form : LiteralForm place ty) →
    form.Carrier → ByteArray → Option ByteArray
  | _, _, .bool, value, out => some (Ty.pushWord out (if value then 1 else 0))
  | _, _, .nat, value, out =>
      if Writer.fitsLiteral value then some (Ty.pushWord out (UInt64.ofNat value)) else none
  | _, _, .real _, value, out =>
      (Writer.doubleBits value.val.num value.val.den).map (Ty.pushWord out)
  | _, _, .index shape, value, out =>
      some ((indexCoordinates shape value).foldl
        (fun out coordinate => Ty.pushWord out (UInt64.ofNat coordinate)) out)
  | _, _, .tensor shape element, value, out => curriedWords (literalWords element) shape value out
  | _, _, .atom, _, _ => none
  | _, _, .product left right, value, out =>
      (literalWords left value.1 out).bind (literalWords right value.2)

/-- The words of held literals, in the order of their variables. -/
def heldWords (literals : List Literal) : Option ByteArray :=
  literals.foldlM (fun out literal => literalWords literal.form literal.value out) .empty

/-- The literal of the most lanes, the first of them where several tie. -/
def largest (literals : List Literal) : Option Literal :=
  literals.foldl
    (fun best literal =>
      match best with
      | some kept => if kept.ty.lanes < literal.ty.lanes then some literal else some kept
      | none => some literal)
    none

/-- The bound a literal's own cost is past, where it is past one. The lowering
admits no such literal (`LiteralForm.lowered`), so no module writes it. -/
def unfit (literal : Literal) : Option Limits.Refusal :=
  match Limits.executing.admitLiteral literal.ty.literalCost with
  | .error (.bound refusal) => some refusal
  | _ => none

variable {context : Ctx} {ty : Ty} {code : Code context .prob ty}

/-- Take out every tensor literal the body can give up whose own cost is past
a bound. -/
def takeUnfit : Nat → Held code → Held code
  | 0, held => held
  | rounds + 1, held =>
      match (held.body.tensorLiterals.find? fun literal => (unfit literal).isSome).bind
          held.push with
      | some next => takeUnfit rounds next
      | none => held

/-- The bound of a literal that is past one and stays written after every
literal the body can give up for its own cost is taken out. -/
def refusal (code : Code context .prob ty) : Option Limits.Refusal :=
  (takeUnfit code.tensorLiterals.length (.whole code)).body.writtenLiterals.findSome? unfit

/-- Take out the largest tensor literal the body can give up. -/
def takeLargest (held : Held code) : Option (Held code) :=
  (largest held.body.tensorLiterals).bind held.push

/-- Compile a module of the packed body of `held` as a program of signature
`s`, whose handle is bound to the literals' words. -/
def compileHeld (held : Held code) (module : Module) (s : Signature) (budget : UInt64)
    (data : Option DataPolicy) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : IO (Native.Program s) := do
  let some words := heldWords held.literals
    | throw (IO.userError "church: a literal past a bound holds an entry no word carries, an \
        atom or a number past a written literal's range, and is not held outside the code")
  Native.compileHolding (tuple (types held.literals)) (tuple context) s module words budget data closureFrameBytes closureHeapBytes

/-- A lowered and written module ready for runtime compilation, either as
written or holding extracted literals outside its code. -/
inductive Prepared (s : Signature) where
  | plain (written : RePPL.Choir.Writer.Written s)
  | held (first second : Ty) (written : RePPL.Choir.Writer.Written ⟨.product first second, s.answer⟩)
      (words : ByteArray)

/-- Compile a prepared module into an executable `Native.Program s`. -/
def Prepared.compile {s : Signature} (prepared : Prepared s) (budget : UInt64)
    (route : ChurchRuntime.CompileRoute := .automatic) : IO (Native.Program s) :=
  match prepared with
  | .plain written => do
      match ← written.compile budget route with
      | .ok program => return program
      | .error refusal => throw refusal.toIOError
  | .held first second written words =>
      Native.compileHoldingWritten first second s written words budget

/-- Lower and write `code` as a `Prepared s` without allocating a native
program handle yet. -/
def prepare (code : Code context .prob ty) (attempts : Loops) (s : Signature)
    (data : Option DataPolicy) (plain : Unit → Except LowerRefusal Module)
    (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) :
    IO (Prepared s) := do
  if let some refusal := refusal code then
    throw (.otherError refusal.bound.outcome
      s!"church: a literal past a bound is not held outside the code: {refusal.describe}")
  fit (← ChurchRuntime.capacity).limits code.tensorLiterals.length
    (takeUnfit code.tensorLiterals.length (.whole code))
where
  fit (limits : Limits) : Nat → Held code → IO (Prepared s)
    | rounds, held => do
        let lowered :=
          if held.literals.isEmpty then plain () else lowerWithinAtResult attempts held.packed
        let module ← match lowered with
          | .ok module => pure module
          | .error reason => throw (IO.userError s!"church: lowering refused ({reason.label})")
        let more := if module.entry.literalCost.fits limits then none else takeLargest held
        match rounds, more with
        | rounds + 1, some next => fit limits rounds next
        | _, _ =>
            if held.literals.isEmpty then
              match ← RePPL.Choir.Writer.Written.of s module data closureFrameBytes closureHeapBytes with
              | .ok written => return .plain written
              | .error refusal => throw refusal.toIOError
            else
              let some words := heldWords held.literals
                | throw (IO.userError "church: a literal past a bound holds an entry no word carries, an \
                    atom or a number past a written literal's range, and is not held outside the code")
              let first := tuple (types held.literals)
              let second := tuple context
              unless second.lanes = s.argument.lanes do
                throw (IO.userError
                  s!"the lanes of {typeKey second} are not the lanes of {typeKey s.argument}")
              match ← RePPL.Choir.Writer.Written.of ⟨.product first second, s.answer⟩ module data
                  closureFrameBytes closureHeapBytes with
              | .ok written => return .held first second written words
              | .error refusal => throw refusal.toIOError

/-- Lower `code` and compile it as a program of signature `s`, holding outside
the code the literals that do not fit in a module. `plain` is the lowering of
the code as written.

What is held is decided from the literals' costs. First every tensor literal
whose own cost is past a bound is taken out. Then, while the literals of the
lowered module together are past a bound of the runtime, the largest literal
left is taken out. So a program that fits as written is lowered and compiled
as written. A literal past a bound that cannot be taken out, which is one in a
memo's rank, is refused with that bound. A program the lowering refuses is
refused with the lowering's reason. A program that holds literals runs on
words, whatever `route` asks. -/
def compile (code : Code context .prob ty) (attempts : Loops) (s : Signature) (budget : UInt64)
    (data : Option DataPolicy) (plain : Unit → Except LowerRefusal Module)
    (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Native.Program s) := do
  let prepared ← prepare code attempts s data plain closureFrameBytes closureHeapBytes
  prepared.compile budget route

end Church.Hold
