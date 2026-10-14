import RePPL.Examples.Traces.Copy
import RePPL.Examples.Traces.Facts

/-! The mini-shell world of the traces model: the environment that runs the
programs the walk writes. The world is deterministic, so a program and a
filesystem determine one output and one exit status, and its law is the point
mass there. The traces model conditions on outputs and never generates them,
and program synthesis reads this world as its likelihood: a program solves a
task when the world prints what the task expects (`Synthesis`).

A filesystem is a list of files, each a name and its lines. A name is a piece,
`Word`'s rule less twelve as `Copy` numbers them, so `lib/walk.lean` names a
file. A line is a list of pieces. Lines and pieces are newest first, the order
of Walk's actions and of Copy's history, so the last line printed comes first
and an output flattened by a right fold is a history. The first file with a
name wins.

A program is Walk's actions for a `run` step, newest first. `run` reads them
oldest first, collecting each command's flags and words, and runs the command
when its arguments end. A pipe feeds a command's output to the next, and the
first command's input is empty. Each command reads the files its words name,
in order, or its input when it names none:

- `cat` prints what it reads.
- `rg` takes its first word as the pattern and keeps the lines that hold it.
  It exits 1 when no line does, and 2 with no pattern or a missing file.
- `head` keeps the first line of what it reads.
- `-n` asks `cat` and `rg` to number their lines and `head` for a count of
  lines. The toy's pieces hold no numbers, so `cat` and `rg` ignore it, and
  `head -n`, missing the count it requires, exits 1.
- `cat` and `head` exit 1 when a file is missing, after printing what they
  read.

An output is the command's standard output and its exit status, and a
pipeline exits with its last command's status, as a shell without `pipefail`
does. Standard error, where a real command reports a missing file, is not
modeled, and neither are the headers and line numbers the pieces cannot spell.
A `say` step runs no command and prints nothing, with status 0. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- `front` followed by `back`, for lists of lines. -/
private ch def appendLines (front : List (List ℕ)) (back : List (List ℕ)) : List (List ℕ) :=
  foldr (fun (line : List ℕ) => fun (rest : List (List ℕ)) => line :: rest) back front

/-- Whether a file named `name` exists, and its lines. -/
private ch def lookup (files : List (ℕ × List (List ℕ))) (name : ℕ) : 𝔹 × List (List ℕ) :=
  foldr (fun (file : ℕ × List (List ℕ)) => fun (found : 𝔹 × List (List ℕ)) =>
      if file.1 == name then (true, file.2) else found)
    (false, ([] : List (List ℕ))) files

/-- The files `names` name, newest first, read in order: whether one is
missing, and their lines. -/
private ch def readFiles (files : List (ℕ × List (List ℕ))) (names : List ℕ) : 𝔹 × List (List ℕ) :=
  foldr (fun (name : ℕ) => fun (read : 𝔹 × List (List ℕ)) =>
      let file := lookup files name
      (if file.1 then read.1 else true, appendLines file.2 read.2))
    (false, ([] : List (List ℕ))) names

/-- What a command reads: the files its words name, or its input when they
name none. The first component says whether a file is missing. -/
private ch def source (files : List (ℕ × List (List ℕ))) (names : List ℕ) (input : List (List ℕ)) :
    𝔹 × List (List ℕ) :=
  match names with
  | [] => (false, input)
  | name :: rest => readFiles files names

/-- The lines that hold `pattern`, by `mentions` from `Facts`. -/
private ch def matching (lines : List (List ℕ)) (pattern : ℕ) : List (List ℕ) :=
  foldr (fun (line : List ℕ) => fun (rest : List (List ℕ)) =>
      if mentions line pattern then line :: rest else rest)
    ([] : List (List ℕ)) lines

/-- The first line, which is the oldest and so the last of the list. -/
private ch def firstLine (lines : List (List ℕ)) : List (List ℕ) :=
  foldr (fun (line : List ℕ) => fun (rest : List (List ℕ)) =>
      match rest with
      | [] => [line]
      | later :: others => rest)
    ([] : List (List ℕ)) lines

/-- The oldest item, which is the last of the list, if there is one. -/
ch def oldestItem (words : List ℕ) : 𝔹 × ℕ :=
  foldr (fun (word : ℕ) => fun (found : 𝔹 × ℕ) => if found.1 then found else (true, word))
    (false, 0) words

/-- Every item but the oldest. -/
ch def newerItems (words : List ℕ) : List ℕ :=
  (foldr (fun (word : ℕ) => fun (kept : 𝔹 × List ℕ) =>
      if kept.1 then (true, word :: kept.2) else (true, kept.2))
    (false, ([] : List ℕ)) words).2

/-- Run one command, `cat` (2), `rg` (3) or `head` (4) by its rule, given
whether it has `-n` and its words newest first, on its input. -/
private ch def command (files : List (ℕ × List (List ℕ))) (name : ℕ) (numbered : 𝔹) (words : List ℕ)
    (input : List (List ℕ)) : List (List ℕ) × ℕ :=
  if name == 3 then
    let pattern := oldestItem words
    let read := source files (newerItems words) input
    let kept := matching read.2 pattern.2
    if pattern.1 then
      (kept, if read.1 then 2 else match kept with
        | [] => 1
        | line :: rest => 0)
    else (([] : List (List ℕ)), 2)
  else if name == 4 then
    if numbered then (([] : List (List ℕ)), 1)
    else
      let read := source files words input
      (firstLine read.2, if read.1 then 1 else 0)
  else
    let read := source files words input
    (read.2, if read.1 then 1 else 0)

/-- The output and exit status of a program on a filesystem. A right fold reads
the actions oldest first. Its state is the last output, then the command being
read: its rule, whether it has `-n`, and its words newest first. A command
starts at its rule, collects `-n` and its words, and runs when its arguments
end. -/
ch def run (files : List (ℕ × List (List ℕ))) (program : List ℕ) : List (List ℕ) × ℕ :=
  (foldr (fun (rule : ℕ) => fun (state : (List (List ℕ) × ℕ) × (ℕ × 𝔹 × List ℕ)) =>
      if lhs rule == 1 then (state.1, (rule, false, ([] : List ℕ)))
      else if rule == 7 then (state.1, (state.2.1, true, state.2.2.2))
      else if lhs rule == 4 then (state.1, (state.2.1, state.2.2.1, piece rule :: state.2.2.2))
      else if rule == 9 then
        (command files state.2.1 state.2.2.1 state.2.2.2 state.1.1, state.2)
      else state)
    ((([] : List (List ℕ)), 0), (0, false, ([] : List ℕ))) program).1

/-- `items` reversed. -/
private ch def reversePieces (items : List ℕ) : List ℕ :=
  foldr (fun (item : ℕ) => fun (rest : List ℕ) => append rest [item]) ([] : List ℕ) items

/-- `lines` reversed. -/
private ch def reverseLines (lines : List (List ℕ)) : List (List ℕ) :=
  foldr (fun (line : List ℕ) => fun (rest : List (List ℕ)) => appendLines rest [line])
    ([] : List (List ℕ)) lines

/-- Whether two lines hold the same pieces in the same order. The right fold
meets `left`'s pieces last first, so it consumes `right` reversed. -/
private ch def sameLine (left : List ℕ) (right : List ℕ) : 𝔹 :=
  let compared := foldr (fun (piece : ℕ) => fun (state : 𝔹 × List ℕ) =>
      match state.2 with
      | [] => (false, ([] : List ℕ))
      | other :: rest => (if piece == other then state.1 else false, rest))
    (true, reversePieces right) left
  match compared.2 with
  | [] => compared.1
  | other :: rest => false

/-- Whether two outputs print the same lines and exit with the same status. -/
ch def sameOutput (left : List (List ℕ) × ℕ) (right : List (List ℕ) × ℕ) : 𝔹 :=
  let compared := foldr (fun (line : List ℕ) => fun (state : 𝔹 × List (List ℕ)) =>
      match state.2 with
      | [] => (false, ([] : List (List ℕ)))
      | other :: rest => (if sameLine line other then state.1 else false, rest))
    (true, reverseLines right.1) left.1
  match compared.2 with
  | [] => if compared.1 then left.2 == right.2 else false
  | other :: rest => false

end RePPL.Examples.Traces
