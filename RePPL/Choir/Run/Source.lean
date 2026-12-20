module

public import Lean.Expr
public import Lean.Syntax
public import RePPL.Choir.Run.Manifest

@[expose] public section

/-! # Recording the source of a run

Before evaluating a `#run` command, we save its elaborated term and the
declarations it refers to. For example, a sampler extracted from an answer
still refers to the proof in that answer at this point.

`RePPLRun.Candidate` pairs this record with the program it produces.
`RePPLRun.Verdict` uses the original term to check the program. Keeping the
record in `RePPL` lets clients inspect it without importing the evaluator or
the native runtime. -/

set_option autoImplicit false

open Lean

namespace RePPL.Choir.Run

/-- A run declaration's source record. -/
structure Source where
  /-- The run's name. It labels its output and binds no constant. -/
  label : Name
  /-- The declaration's position in its file, when it has one. -/
  range : Option Syntax.Range
  /-- The program as elaborated, a `Delivered`, before exposure. -/
  term : Expr
  claim : Manifest.Claim
  /-- For a weighted-sampler claim, the instantiated request. -/
  request : Option Expr
  /-- For a weighted-sampler claim, the answer that certifies it. -/
  answer : Option Name
  /-- Every constant the term names before exposure, imported ones included. -/
  roots : Array Name
  /-- The roots from the current file, whose checks a verdict waits for. -/
  current : Array Name
  /-- In clause order, each labelling context slot `n - 1 - i`. -/
  parameters : Array Schema.Parameter

end RePPL.Choir.Run
