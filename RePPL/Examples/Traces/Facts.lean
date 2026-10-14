import RePPL.Examples.Traces.Walk

/-! The facts module of the traces model (given items so far → what is known),
and the goal-met test, met(goal, facts). Facts reads the outputs of the calls a
session ran. It is deterministic, because what is known is a function of the
given items, so it has a step function and no sampler.

An output is its lines and its exit status, as the mini-shell's interpreter returns
them: lines newest first, each line's pieces newest first. A piece is a `Word`
rule's code less twelve (`Copy`): `1` test, `3` fails, `4` passes, `8` at.

The toy world knows one test, and these facts about it:

    0 fails       a call failed
    1 passes      the test passes
    2 failsAt     a call failed, and its output names the line

A call failed when its output says `fails` or its status is a failure. Agents
report statuses unevenly, so the status is optional. An output whose call
reported none carries `unreported` and is read from its text alone. The test
passes when an output says `passes` and the call did not fail. The line a call
failed at is the piece printed after `at` on the newest line that says `fails`.
A later outcome replaces an earlier one, and an output that says neither leaves
what is known as it was.

At real scale the corpus's readers emit the terms exit(status), fails, passes,
failsAt(path, line), testFails(name) and defined(name, path, line), and this
toy's facts are a projection of them.

What is known is the outcome (`0` none yet, `1` failed, `2` passed), the
failing line as a list of at most one piece, and whether the latest output
established the outcome, which `Content` reads as recency.

A meaning is a mode applied to a fact, the pair `(mode, fact)`: `0` say,
which asserts the fact, `1` know, the goal of learning whether it holds, and
`2` make, the goal of making it hold. So learning whether the test passes is
know(passes), `(1, 1)`, and fixing it is make(passes), `(2, 1)`. Reports,
goals and, later, the causes module's explanations share these codes, and new
facts and modes extend them.

A goal is met when what is known meets it (`met`): know(φ) when the facts
settle φ, and make(φ) when they contain it. An outcome settles fails and
passes, and failsAt is settled by its line or by a pass. `met` is the flag
`Pace` conditions its transitions on. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- The status of an output whose call reported none. Exit statuses run from 0
to 255. -/
ch def unreported : ℕ := 256

/-- Whether a line holds a piece. -/
ch def mentions (line : List ℕ) (target : ℕ) : 𝔹 :=
  foldr (fun (seen : ℕ) => fun (found : 𝔹) => found || seen == target) false line

/-- Whether any line of an output holds a piece. -/
ch def printed (lines : List (List ℕ)) (target : ℕ) : 𝔹 :=
  foldr (fun (line : List ℕ) => fun (found : 𝔹) => found || mentions line target) false lines

/-- The piece after `at` on a line, as a list of at most one. The fold reads
the line oldest first. -/
ch def lineAt (line : List ℕ) : List ℕ :=
  (foldr (fun (seen : ℕ) => fun (state : 𝔹 × List ℕ) =>
      (seen == 8, if state.1 then [seen] else state.2))
    (false, ([] : List ℕ)) line).2

/-- The line a failure names: the piece after `at` on the newest line that says
`fails` and names one. The fold reads the lines oldest first, so a newer line
replaces an older one. -/
ch def failingLine (lines : List (List ℕ)) : List ℕ :=
  foldr (fun (line : List ℕ) => fun (found : List ℕ) =>
      match lineAt line with
      | [] => found
      | head :: rest => if mentions line 3 then [head] else found)
    ([] : List ℕ) lines

/-- Nothing known: no outcome, no line, nothing new. -/
ch def unknown : (ℕ × List ℕ) × 𝔹 := ((0, ([] : List ℕ)), false)

/-- The step function: what is known after one more output. -/
ch def observe (known : (ℕ × List ℕ) × 𝔹) (output : List (List ℕ) × ℕ) :
    (ℕ × List ℕ) × 𝔹 :=
  let failed := printed output.1 3 || (0 < output.2 && output.2 < unreported)
  if failed then ((1, failingLine output.1), true)
  else if printed output.1 4 then ((2, ([] : List ℕ)), true)
  else (known.1, false)

/-- What the outputs so far establish. They are listed newest first, and the
right fold reads them oldest first. -/
ch def facts (outputs : List (List (List ℕ) × ℕ)) : (ℕ × List ℕ) × 𝔹 :=
  foldr (fun (output : List (List ℕ) × ℕ) => fun (known : (ℕ × List ℕ) × 𝔹) =>
      observe known output)
    unknown outputs

/-- Whether a fact holds in what is known. -/
ch def holds (known : (ℕ × List ℕ) × 𝔹) (fact : ℕ) : 𝔹 :=
  if fact == 0 then known.1.1 == 1
  else if fact == 1 then known.1.1 == 2
  else if fact == 2 then
    match known.1.2 with
    | [] => false
    | head :: rest => known.1.1 == 1
  else false

/-- Whether what is known settles a fact, one way or the other. -/
ch def settles (known : (ℕ × List ℕ) × 𝔹) (fact : ℕ) : 𝔹 :=
  if fact < 2 then 0 < known.1.1 else holds known fact || known.1.1 == 2

/-- Whether what is known meets a goal: know(φ) when it settles φ, make(φ) when
φ holds. A meaning in any other mode is no goal. -/
ch def met (goal : ℕ × ℕ) (known : (ℕ × List ℕ) × 𝔹) : 𝔹 :=
  if goal.1 == 1 then settles known goal.2
  else if goal.1 == 2 then holds known goal.2
  else false

end RePPL.Examples.Traces
