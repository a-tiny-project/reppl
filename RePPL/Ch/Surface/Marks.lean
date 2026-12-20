module

public import RePPL.Ch.Surface.Core

@[expose] public section

set_option autoImplicit false

/-! # The marks `ch%` leaves on a program

The elaborator records the names an author wrote as metadata on the program it
builds: a binder's name on its binding body (`Core.binderKey`), whether it was
declared `let mut` or reassigns another (`Core.mutableKey`, `Core.reassignsKey`),
and a loop's element and state on its `foldM` (`Core.foldKey`). A binding that
only unpacks or returns a loop's state carries `Core.stateAliasKey`. The kernel
and definitional equality ignore metadata, so these marks are read back from a
`ch def`'s stored value. This module is their one decoder: the printer reads them
to write a program back as its author wrote it, and `Surface.Sites` reads them to
find the binder a written name refers to. -/

namespace RePPL.Ch.Surface.Marks

open Lean

/-- `Family.constructor args`, for the `Code`, `Val`, and `Phrase` spellings alike. -/
def phraseApp? (e : Expr) : Option (String × Array Expr) :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const (.str (.str (.str (.str (.str (.str .anonymous "RePPL") "Ch") "Syntax") "Core") family) constructor) _ =>
      if family == "Code" || family == "Val" || family == "Phrase" then
        some (constructor, e.getAppArgs)
      else none
  | _ => none

/-- The marks that travel together when a rewrite moves a binding. -/
def binderKeys : Array Name :=
  #[Core.binderKey, Core.parameterNameKey, Core.mutableKey, Core.reassignsKey, Core.stateAliasKey]

def nameMark? (key : Name) (body : Expr) : Option Name := do
  let .mdata data _ := body | none
  let name := data.getName key
  guard (!name.isAnonymous)
  return name

/-- The name a binding body's mark gives its binder, including a loop's state aliases. -/
def binderMark? (body : Expr) : Option Name :=
  nameMark? Core.binderKey body

def displayName? (body : Expr) : Option Name :=
  binderMark? body <|> nameMark? Core.parameterNameKey body

/-- Whether a binding body's binder was declared `let mut` or reassigned. -/
def mutableBinder (body : Expr) : Bool :=
  match body with
  | .mdata data _ => data.getBool Core.mutableKey
  | _ => false

/-- A declaration or assignment in the source, excluding bindings that unpack a loop's state. -/
def writtenBinder? (body : Expr) : Option Name :=
  match body with
  | .mdata data _ => if data.getBool Core.stateAliasKey then none else binderMark? body
  | _ => none

/-- Whether a binding body is a reassignment of an earlier binder. -/
def reassignment (body : Expr) : Bool :=
  match body with
  | .mdata data _ => (data.find Core.reassignsKey).isSome
  | _ => false

/-- A fold the surface wrote: its mark, then the initial code, the step and the
list. -/
partial def foldParts? (e : Expr) : Option (Name × Expr × Expr × Expr) :=
  match e with
  | .mdata data inner =>
      match data.find Core.foldKey with
      | some (DataValue.ofName mark) =>
          match phraseApp? inner with
          | some ("foldM", #[_, _, _, _, initial, step, ys]) => some (mark, initial, step, ys)
          | _ => none
      | _ => foldParts? inner
  | _ => none

/-- A fold's mark read back: whether the declarations before the loop are its
initial code, whether the elaborator lifted that code, the element's name, and
the state's variables. -/
def readFoldMark (mark : Name) : Option (Bool × Bool × Name × List Name) :=
  match mark.components.map (·.toString (escape := false)) with
  | mode :: lifted :: element :: state =>
      some (mode == "declared", lifted == "lifted", element.toName, state.map String.toName)
  | _ => none

end RePPL.Ch.Surface.Marks
