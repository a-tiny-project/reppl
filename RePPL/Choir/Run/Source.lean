module

public import Lean.Expr
public import Lean.Syntax
public import RePPL.Choir.Run.Manifest

@[expose] public section

/-! A run declaration's source record.

The record states what a run declaration said and what its elaborated term
names, before anything evaluates it. A candidate pairs it with the artifact it
produced (`RePPLRun.Candidate`), and a verdict is computed from it
(`RePPLRun.Verdict`). It lives with the manifest, so a consumer that reads
sources reaches neither the library that evaluates them nor Church. -/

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
