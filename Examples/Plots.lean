import RePPL.Examples.Plots

/-- An explicit output directory prevents surprising working-directory artifacts. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [directory] =>
    RePPL.Examples.Plots.write directory
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run Examples/Plots.lean OUTPUT_DIRECTORY"
    return 1
