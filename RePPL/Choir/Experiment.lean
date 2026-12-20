module

public import RePPL.Choir.Lower
public import RePPL.Choir.Writer.Written
public import RePPL.Choir.Experiment.ResultFields
public import RePPL.Choir.Experiment.Selection

@[expose] public section

namespace RePPL.Choir

structure Experiment where
  name : String
  argument : Ch.Syntax.Type.Ty
  result : Ch.Syntax.Type.Ty
  program : Ch.Syntax.Core.Code [argument] .prob result
  attempts : Nat := 0
  data : Option Dialect.Limits.DataPolicy := none
  fields : List (List Nat × String) := []

def Experiment.ofProgram (name : String) {argument result : Ch.Syntax.Type.Ty}
    (program : Ch.Syntax.Core.Code [argument] .prob result) (attempts : Nat := 0)
    (data : Option Dialect.Limits.DataPolicy := none)
    (fields : ResultFields result := by experiment_fields) : Experiment :=
  ⟨name, argument, result, program, attempts, data, fields.entries⟩

def Experiment.write [Lower.Fusion.Fusions] (experiment : Experiment) (path : System.FilePath) :
    IO Unit := do
  let module ← match Lower.lowerWithinAtResult experiment.attempts experiment.program with
    | .ok module => pure module
    | .error reason => throw (IO.userError s!"{experiment.name}: lowering refused: {reason.label}")
  let written ← match Writer.Written.admit Dialect.Limits.executing module.signature module
      experiment.data experiment.fields with
    | .ok written => pure written
    | .error reason =>
        throw (IO.userError s!"{experiment.name}: writing refused: {reason.describe}")
  IO.FS.writeBinFile path written.bytes

def Experiment.exportAll [Lower.Fusion.Fusions] (experiments : List Experiment)
    (selection : Selection.ExportSelection) : IO UInt32 := do
  match selection.validate (experiments.map (·.name)) with
  | .ok () => pure ()
  | .error reason => throw (IO.userError reason)
  IO.FS.createDirAll selection.directory
  for experiment in selection.select (·.name) experiments do
    experiment.write (selection.directory / s!"{experiment.name}.church")
  return 0

end RePPL.Choir
