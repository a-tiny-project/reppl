import RePPL.Choir.Written
import RePPL.Choir.Run.Packed
import RePPL.Choir.Run.Schema
import RePPL.Choir.Run.Syntax
import RePPL.Choir.Run.Manifest
import RePPL.Choir.Run.Source

/-! What a run declaration states and what its artifact is, without evaluating
anything.

A run declaration, `#run name := term with x ∈ [lower, upper] := default`,
names a program and labels the slots of its context that controls move
(`RePPL.Choir.Run.Syntax`, `RePPL.Choir.Run.Schema`). Its program is packed and
lowered (`RePPL.Choir.Run.Packed`) and written once against limits its caller
names (`RePPL.Choir.Written`), and the artifact is described field for field
by its manifest (`RePPL.Choir.Run.Manifest`). What the declaration said is its
source record (`RePPL.Choir.Run.Source`).

Preparing a candidate evaluates the program, and judging it reads the checked
environment, so both live in the `RePPLRun` library, which imports this one.
This package holds no code that evaluates. -/
