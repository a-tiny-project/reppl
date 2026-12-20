module

public import Init.System.IO

@[expose] public section

namespace RePPL.Choir.Experiment.Selection

structure ExportSelection where
  directory : System.FilePath
  ids : List String := []

def ExportSelection.read : List String → Except String ExportSelection
  | [] => .error "usage: EXPERIMENTS OUTPUT_DIRECTORY [EXPERIMENT_ID ...]"
  | directory :: ids => .ok ⟨directory, ids⟩

def ExportSelection.validate (selection : ExportSelection) (known : List String) :
    Except String Unit :=
  match selection.ids.find? (fun id => !known.contains id) with
  | none => .ok ()
  | some id => .error s!"unknown experiment `{id}`; available experiments: {", ".intercalate known}"

def ExportSelection.select {α : Type} (selection : ExportSelection) (name : α → String)
    (items : List α) : List α :=
  if selection.ids.isEmpty then items
  else items.filter (fun item => selection.ids.contains (name item))

end RePPL.Choir.Experiment.Selection
