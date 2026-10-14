import RePPL.Ch.Finite.Rename
import RePPL.Ch.Shape
import RePPL.Ch.Substitution

/-! # The categorical draw as a uniform call

The code binds the weights, draws one uniform `u`, and binds the weights it
reads: its own at positive total, one per lane at total zero. It scans the lanes
in enumeration order against the threshold `u * W'`, `W'` the total read, and
returns the first lane whose cumulative weight exceeds it, or the last lane.
Each lane is a closed turn on a state of fixed type, so the code grows by 45
nodes per lane (`size_code`). `view?` reads the weights back from exactly this code, the
renamed and substituted code among it (`view?_rename`, `view?_subst`). `call?`
reads the same code at any judgment, for a reader whose result type is a
variable, and it reads a renamed phrase exactly where it reads the phrase
(`call?_rename_isSome`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical

open RePPL.Ch
open Problib.Probability (NNRat)

variable {count : Nat}

/-- The scan's state: the weights read and the threshold, then the cumulative
weight of the lanes tested so far. -/
abbrev State (count : Nat) : Ty :=
  .product (.product (.tensor [count] .nnreal) .real) .nnreal

/-- A lane as a value. -/
abbrev laneValue {context : Ctx} (lane : Shape.Index [count]) : Val context (.index [count]) :=
  .literal (.index [count]) lane

/-- A scan in progress: its state, whether a lane is selected, and the lane it
answers. -/
abbrev Scan (count : Nat) : Ty :=
  .product (State count) (.product .bool (.index [count]))

/-- One lane's turn, closed but for the scan in progress, its newest variable.
It adds the weight read at `first` to the cumulative weight. A scan that has
selected a lane keeps it. Otherwise it selects `tested` when the threshold lies
below the cumulative weight with the weight read at `second` added, and keeps
the lane it answers when not. -/
def turnWith {context : Ctx} (tested first second : Shape.Index [count]) :
    Val (Scan count :: context) (Scan count) :=
  .pair
    (.pair (.fst (.fst (.var .head)))
      (.nnrealAdd (.snd (.fst (.var .head)))
        (.tensorIndex (.fst (.fst (.fst (.var .head)))) (laneValue first))))
    (.ite (.fst (.snd (.var .head))) (.snd (.var .head))
      (.ite (.realLt (.snd (.fst (.fst (.var .head))))
          (.nnrealToReal (.nnrealAdd (.snd (.fst (.var .head)))
            (.tensorIndex (.fst (.fst (.fst (.var .head)))) (laneValue second)))))
        (.pair (.bool true) (laneValue tested)) (.snd (.var .head))))

/-- The turn of one lane. -/
abbrev turn {context : Ctx} (lane : Shape.Index [count]) :
    Val (Scan count :: context) (Scan count) :=
  turnWith lane lane lane

/-- The scan after the turns of `tested`, the latest first, from one that has
selected no lane and answers `last`. Each turn is applied to the scan before
it, so every turn sits in one context whatever the number of lanes. -/
def turns {context : Ctx} (last : Shape.Index [count]) :
    List (Shape.Index [count]) → Val (State count :: context) (Scan count)
  | [] => .pair (.var .head) (.pair (.bool false) (laneValue last))
  | lane :: earlier => .app (.lam (turn lane)) (turns last earlier)

/-- The scan over `lanes`: a turn for each lane but the last, in order, and the
lane it then answers, which is the first selected and the last lane when none
was. Every turn runs, and a turn after a selection changes no answer. An empty
list returns `fallback`. -/
def scan {context : Ctx} : List (Shape.Index [count]) → Shape.Index [count] →
    Val (State count :: context) (.index [count])
  | [], fallback => laneValue fallback
  | lane :: rest, _ =>
      .snd (.snd (turns ((lane :: rest).getLast (List.cons_ne_nil _ _))
        (lane :: rest).dropLast.reverse))

/-- The first lane. -/
def firstLane [NeZero count] : Shape.Index [count] :=
  (⟨0, Nat.pos_of_neZero count⟩, ())

/-- The weights the draw reads: its own at positive total, and one per lane at
total zero. -/
def effective {context : Ctx} (weights : Val context (.tensor [count] .nnreal)) :
    Val context (.tensor [count] .nnreal) :=
  .ite (.realLt (.real 0) (.nnrealToReal (.reduce .sum .nnreal weights))) weights
    (.tabulate (.nnrat 1))

/-- The scan's first state: the weights read, the threshold `u * W'`, and no
cumulative weight. The weights read are the newest variable and `u` the next. -/
def start {context : Ctx} :
    Val (.tensor [count] .nnreal :: .unitInterval :: context) (State count) :=
  .pair (.pair (.var .head) (.realMul (.intervalToReal (.var (.tail .head)))
      (.nnrealToReal (.reduce .sum .nnreal (.var .head)))))
    (.nnrat 0)

/-- The lane read from the uniform draw `u`, the newest variable, and the
weights beneath it. -/
def decoder [NeZero count] {context : Ctx} :
    Val (.unitInterval :: .tensor [count] .nnreal :: context) (.index [count]) :=
  .app (.lam (.app (.lam (scan (Shape.enumerate [count]) firstLane)) start))
    (effective (.var (.tail .head)))

/-- A lane of `[count]` drawn from the weights, by one uniform draw. -/
def code {context : Ctx} (count : Nat) [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) : Code context .prob (.index [count]) :=
  .bind (.ret weights) (.bind Uniform (.ret decoder))

/-! ### Size -/

theorem turns_size {context : Ctx} (last : Shape.Index [count]) :
    ∀ tested : List (Shape.Index [count]),
      (turns (context := context) last tested).size = 45 * tested.length + 5
  | [] => rfl
  | lane :: earlier => by
      have tail := turns_size (context := context) last earlier
      simp only [turns, turn, turnWith, Phrase.size]
      rw [tail, List.length_cons]
      omega

theorem scan_size {context : Ctx} (fallback : Shape.Index [count])
    (lane : Shape.Index [count]) (rest : List (Shape.Index [count])) :
    (scan (context := context) (lane :: rest) fallback).size = 45 * rest.length + 7 := by
  simp only [scan, Phrase.size, turns_size, List.length_reverse, List.length_dropLast,
    List.length_cons]
  omega

theorem enumerate_length (count : Nat) : (Shape.enumerate [count]).length = count := by
  simp [Shape.enumerate, List.map_const']

/-- The code has 45 nodes for each lane after the first, 36 more, and the
weights. -/
theorem size_code {context : Ctx} [NeZero count] (weights : Val context (.tensor [count] .nnreal)) :
    (code count weights).size = weights.size + 45 * (count - 1) + 36 := by
  have length := enumerate_length count
  simp only [code, decoder, effective, start, Uniform, Phrase.size]
  cases lanes : Shape.enumerate [count] with
  | nil => rw [lanes] at length; exact absurd length.symm (NeZero.ne count)
  | cons lane rest =>
      rw [scan_size]
      rw [lanes, List.length_cons] at length
      omega

/-! ### Renaming and substitution -/

/-- The turns name only the scan they are applied to. -/
theorem turns_subst {source target : Ctx} (substitution : Substitution source target)
    (last : Shape.Index [count]) :
    ∀ tested : List (Shape.Index [count]),
      (turns (context := source) last tested).subst (Substitution.lift substitution) =
        turns last tested
  | [] => rfl
  | lane :: earlier => by
      show Phrase.app (.lam (turn lane)) ((turns last earlier).subst _) = _
      rw [turns_subst substitution last earlier]
      rfl

/-- The scan names only its own state. -/
theorem scan_subst {source target : Ctx} (substitution : Substitution source target) :
    ∀ (lanes : List (Shape.Index [count])) (fallback : Shape.Index [count]),
      (scan (context := source) lanes fallback).subst (Substitution.lift substitution) =
        scan lanes fallback
  | [], _ => rfl
  | lane :: rest, _ => by
      show Phrase.projectSecond (Phrase.projectSecond ((turns _ _).subst _)) = _
      rw [turns_subst]
      rfl

theorem decoder_subst [NeZero count] {source target : Ctx}
    (substitution : Substitution source target) :
    (decoder (count := count)).subst (Substitution.lift (Substitution.lift substitution)) =
      decoder := by
  show Phrase.app (Phrase.lam (Phrase.app (Phrase.lam ((scan (Shape.enumerate [count]) firstLane).subst
      (Substitution.lift (Substitution.lift (Substitution.lift (Substitution.lift substitution))))))
      start)) (effective (.var (.tail .head))) = decoder
  rw [scan_subst]
  rfl

/-- Substitution acts on the weights alone. -/
theorem code_subst [NeZero count] {source target : Ctx} (substitution : Substitution source target)
    (weights : Val source (.tensor [count] .nnreal)) :
    (code count weights).subst substitution = code count (weights.subst substitution) := by
  show Phrase.bind (.ret (weights.subst substitution))
    (Phrase.bind Uniform (.ret (decoder.subst
      (Substitution.lift (Substitution.lift substitution))))) = _
  rw [decoder_subst]
  rfl

/-- Renaming acts on the weights alone. -/
theorem code_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (weights : Val source (.tensor [count] .nnreal)) :
    (code count weights).rename rename = code count (weights.rename rename) := by
  rw [← Phrase.subst_ofRenaming, code_subst, Phrase.subst_ofRenaming]

/-! ### The view

Each check below reads one piece of the code and returns the equation that
rebuilds it. A check that compares data read from the syntax with the expected
data does so in a small function of its own, so a recognition proof unfolds it
and decides the comparison by `dite_eq_left`.
-/

/-- Whether a lane read from a literal is the expected lane. -/
def laneCheck {context : Ctx} (read lane : Shape.Index [count]) :
    Option (PLift (laneValue (context := context) read = laneValue lane)) :=
  if same : read = lane then some ⟨by rw [same]⟩ else none

/-- Whether a value is exactly the lane. -/
def laneIs? {context : Ctx} (value : Val context (.index [count])) (lane : Shape.Index [count]) :
    Option (PLift (value = laneValue lane)) :=
  match value with
  | .literal (.index _) read => laneCheck read lane
  | _ => none

/-- Whether a turn read with these lanes is the turn of `lane`, given whether
the scan it is applied to is the expected one. -/
def turnCheck {context : Ctx} (lane tested first second : Shape.Index [count])
    {later rest : Val (State count :: context) (Scan count)}
    (tail : Option (PLift (later = rest))) :
    Option (PLift (Phrase.app (.lam (turnWith tested first second)) later =
      .app (.lam (turn lane)) rest)) :=
  if same : tested = lane ∧ first = lane ∧ second = lane then
    tail.map fun ⟨tail⟩ => ⟨by rw [same.1, same.2.1, same.2.2, tail]⟩
  else none

/-- Whether a value is exactly the turns of `tested` from a scan that answers
`last`. It reads one turn per lane, the latest first. -/
def turnsIs? {context : Ctx} (last : Shape.Index [count]) :
    (tested : List (Shape.Index [count])) → (value : Val (State count :: context) (Scan count)) →
    Option (PLift (value = turns last tested))
  | [], value =>
      match value with
      | .pair (.var .head) (.pair (.bool false) (.literal (.index _) read)) =>
          (laneCheck read last).map fun ⟨same⟩ =>
            ⟨congrArg (fun lane => Phrase.pair (.var .head) (Phrase.pair (.bool false) lane)) same⟩
      | _ => none
  | lane :: earlier, value =>
      match value with
      | .app (.lam (.pair
            (.pair (.projectFirst (.projectFirst (.var .head)))
              (.nnrealAdd (.projectSecond (.projectFirst (.var .head)))
                (.tensorIndex (.projectFirst (.projectFirst (.projectFirst (.var .head)))) (.literal (.index _) first))))
            (.ite (.projectFirst (.projectSecond (.var .head))) (.projectSecond (.var .head))
              (.ite (.realLt (.projectSecond (.projectFirst (.projectFirst (.var .head))))
                  (.nnrealToReal (.nnrealAdd (.projectSecond (.projectFirst (.var .head)))
                    (.tensorIndex (.projectFirst (.projectFirst (.projectFirst (.var .head)))) (.literal (.index _) second)))))
                (.pair (.bool true) (.literal (.index _) tested)) (.projectSecond (.var .head)))))) later =>
          turnCheck lane tested first second (turnsIs? last earlier later)
      | _ => none

/-- Whether what an answer's two projections read is the turns, given a reader
of turns. The projections hide the type they read, so it is compared with the
scan's first. -/
def answerCheck {context : Ctx} {state flag : Ty} {last : Shape.Index [count]}
    {tested : List (Shape.Index [count])}
    (body : Val (State count :: context) (.product state (.product flag (.index [count]))))
    (read : (value : Val (State count :: context) (Scan count)) →
      Option (PLift (value = turns last tested))) :
    Option (PLift (Phrase.projectSecond (Phrase.projectSecond body) =
      Phrase.projectSecond (Phrase.projectSecond (turns last tested)))) :=
  if same : state = State count ∧ flag = .bool then by
    obtain ⟨rfl, rfl⟩ := same
    exact (read body).map fun ⟨same⟩ =>
      ⟨congrArg (fun body => Phrase.projectSecond (Phrase.projectSecond body)) same⟩
  else none

/-- Whether a value is exactly the scan over `lanes`: the lane answered by the
turns of all but the last. -/
def scanIs? {context : Ctx} : (lanes : List (Shape.Index [count])) →
    (fallback : Shape.Index [count]) → (value : Val (State count :: context) (.index [count])) →
    Option (PLift (value = scan lanes fallback))
  | [], fallback, value => laneIs? value fallback
  | _ :: _, _, value =>
      match value with
      | .projectSecond (.projectSecond body) => answerCheck body (turnsIs? _ _)
      | _ => none

/-- The decoder with its three constants and its scan as read from syntax. -/
def decoderWith {context : Ctx} (empty : NNRat) (origin : Rat) (one : NNRat)
    (body : Val (State count :: .tensor [count] .nnreal :: .unitInterval ::
      .tensor [count] .nnreal :: context) (.index [count])) :
    Val (.unitInterval :: .tensor [count] .nnreal :: context) (.index [count]) :=
  .app (.lam (.app (.lam body)
      (.pair (.pair (.var .head) (.realMul (.intervalToReal (.var (.tail .head)))
        (.nnrealToReal (.reduce .sum .nnreal (.var .head))))) (.nnrat empty))))
    (.ite (.realLt (.real origin) (.nnrealToReal (.reduce .sum .nnreal (.var (.tail .head)))))
      (.var (.tail .head)) (.tabulate (.nnrat one)))

/-- Whether the constants read are the decoder's, given whether its scan is. -/
def decoderCheck [NeZero count] {context : Ctx} (empty : NNRat) (origin : Rat) (one : NNRat)
    {body : Val (State count :: .tensor [count] .nnreal :: .unitInterval ::
      .tensor [count] .nnreal :: context) (.index [count])}
    (scanned : Option (PLift (body = scan (Shape.enumerate [count]) firstLane))) :
    Option (PLift (decoderWith empty origin one body = decoder)) :=
  if same : empty = 0 ∧ origin = 0 ∧ one = 1 then
    scanned.map fun ⟨scanned⟩ => ⟨by rw [same.1, same.2.1, same.2.2, scanned]; rfl⟩
  else none

/-- Whether a value is exactly the decoder. -/
def decoderIs? [NeZero count] {context : Ctx}
    (value : Val (.unitInterval :: .tensor [count] .nnreal :: context) (.index [count])) :
    Option (PLift (value = decoder)) :=
  match value with
  | .app (.lam (.app (.lam body)
        (.pair (.pair (.var .head) (.realMul (.intervalToReal (.var (.tail .head)))
          (.nnrealToReal (.reduce .sum .nnreal (.var .head))))) (.nnrat empty))))
      (.ite (.realLt (.real origin) (.nnrealToReal (.reduce .sum .nnreal (.var (.tail .head)))))
        (.var (.tail .head)) (.tabulate (.nnrat one))) =>
      decoderCheck empty origin one (scanIs? (Shape.enumerate [count]) firstLane body)
  | _ => none

/-- Whether a phrase is exactly the uniform draw. -/
def uniformAt {context : Ctx} : {judgment : Judgment} → (phrase : Phrase context judgment) →
    Option (PLift (HEq phrase (Uniform : Code context .prob .unitInterval)))
  | _, .prim .uniform .argsNil => some ⟨HEq.rfl⟩
  | _, _ => none

/-- The value a return returns. -/
def retOf? {context : Ctx} {ty : Ty} (code : Code context .prob ty) :
    Option {value : Val context ty // code = .ret value} :=
  match code with
  | .ret value => some ⟨value, rfl⟩
  | _ => none

/-- Whether a phrase is exactly the code beneath its weights' binder, at a
judgment stated separately so that `bind`'s joined grade can be matched. -/
def tailAt [NeZero count] {context : Ctx} : {judgment : Judgment} →
    (phrase : Phrase (.tensor [count] .nnreal :: context) judgment) →
    judgment = .code .prob (.index [count]) →
    Option (PLift (HEq phrase (Phrase.bind Uniform (Phrase.ret decoder) :
      Code (.tensor [count] .nnreal :: context) .prob (.index [count]))))
  | _, .bind (first := first) (left := left) (right := right) source body, same =>
      if sameLeft : left = .prob then if sameRight : right = .prob then
      if sameFirst : first = .unitInterval then by
        subst sameLeft sameRight sameFirst
        cases (Judgment.code.inj same).2
        exact match uniformAt source, retOf? body with
          | some ⟨sourceSame⟩, some ⟨value, bodySame⟩ =>
              (decoderIs? value).map fun ⟨decoded⟩ => ⟨by
                obtain rfl := eq_of_heq sourceSame
                subst bodySame decoded
                exact HEq.rfl⟩
          | _, _ => none
      else none else none else none
  | _, _, _ => none

/-- Whether the weights' type is the code's, given the code beneath their
binder. -/
def viewBody [NeZero count] {context : Ctx} {bound : Ty} (weights : Val context bound)
    (body : Code (bound :: context) .prob (.index [count])) :
    Option {found : Val context (.tensor [count] .nnreal) //
      HEq (Phrase.bind (Phrase.ret weights) body : Code context .prob (.index [count]))
        (code count found)} :=
  if sameBound : bound = .tensor [count] .nnreal then by
    subst sameBound
    exact (tailAt body rfl).map fun ⟨tail⟩ => ⟨weights, by
      obtain rfl := eq_of_heq tail
      exact HEq.rfl⟩
  else none

/-- The weights of a phrase that is exactly the code, at a judgment stated
separately so that `bind`'s joined grade can be matched. -/
def viewAt [NeZero count] {context : Ctx} : {judgment : Judgment} →
    (phrase : Phrase context judgment) → judgment = .code .prob (.index [count]) →
    Option {weights : Val context (.tensor [count] .nnreal) // HEq phrase (code count weights)}
  | _, .bind (left := left) (right := right) source body, same =>
      if sameLeft : left = .prob then if sameRight : right = .prob then by
        subst sameLeft sameRight
        cases (Judgment.code.inj same).2
        exact match retOf? source with
          | some ⟨weights, sourceSame⟩ =>
              (viewBody weights body).map fun found => ⟨found.1, by
                subst sourceSame
                exact found.2⟩
          | none => none
      else none else none
  | _, _, _ => none

/-- The weights of code that is exactly the categorical code. -/
def view? [NeZero count] {context : Ctx} (program : Code context .prob (.index [count])) :
    Option {weights : Val context (.tensor [count] .nnreal) // program = code count weights} :=
  (viewAt program rfl).map fun found => ⟨found.1, eq_of_heq found.2⟩

/-! ### Recognition -/

theorem isSome_map_of {α β : Type} {function : α → β} {option : Option α}
    (some : option.isSome = true) : (option.map function).isSome = true := by
  cases option with
  | none => cases some
  | some _ => rfl

theorem laneCheck_self {context : Ctx} (lane : Shape.Index [count]) :
    (laneCheck (context := context) lane lane).isSome = true := by
  rw [laneCheck, dite_eq_left rfl]
  rfl

set_option maxRecDepth 4096 in
theorem turnsIs?_turns {context : Ctx} (last : Shape.Index [count]) :
    ∀ tested : List (Shape.Index [count]),
      (turnsIs? (context := context) last tested (turns last tested)).isSome = true
  | [] => isSome_map_of (laneCheck_self last)
  | lane :: earlier => by
      show (turnCheck lane lane lane lane
        (turnsIs? last earlier (turns last earlier))).isSome = true
      rw [turnCheck, dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact isSome_map_of (turnsIs?_turns last earlier)

theorem scanIs?_scan {context : Ctx} : ∀ (lanes : List (Shape.Index [count]))
    (fallback : Shape.Index [count]),
    (scanIs? (context := context) lanes fallback (scan lanes fallback)).isSome = true
  | [], fallback => laneCheck_self fallback
  | lane :: rest, _ => by
      show (answerCheck (turns _ _) (turnsIs? _ _)).isSome = true
      rw [answerCheck, dite_eq_left ⟨rfl, rfl⟩]
      exact isSome_map_of (turnsIs?_turns _ _)

theorem decoderIs?_decoder [NeZero count] {context : Ctx} :
    (decoderIs? (decoder (count := count) (context := context))).isSome = true := by
  show (decoderCheck 0 0 1 (scanIs? (Shape.enumerate [count]) firstLane
    (scan (Shape.enumerate [count]) firstLane))).isSome = true
  rw [decoderCheck, dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact isSome_map_of (scanIs?_scan _ _)

theorem tailAt_code [NeZero count] {context : Ctx} :
    (tailAt (Phrase.bind Uniform (Phrase.ret decoder) :
      Code (.tensor [count] .nnreal :: context) .prob (.index [count])) rfl).isSome = true := by
  show ((decoderIs? (decoder (count := count) (context := context))).map _).isSome = true
  exact isSome_map_of decoderIs?_decoder

/-- The code determines its weights. -/
theorem code_injective [NeZero count] {context : Ctx}
    {first second : Val context (.tensor [count] .nnreal)}
    (same : code count first = code count second) : first = second := by
  cases same
  rfl

/-- The view recognizes the code. -/
theorem view?_isSome [NeZero count] {context : Ctx} (weights : Val context (.tensor [count] .nnreal)) :
    (view? (code count weights)).isSome = true := by
  show (((viewBody weights (Phrase.bind Uniform (Phrase.ret decoder))).map _).map _).isSome = true
  refine isSome_map_of (isSome_map_of ?_)
  rw [viewBody, dite_eq_left rfl]
  exact isSome_map_of tailAt_code

/-- The view reads the weights of the code. -/
theorem view?_code [NeZero count] {context : Ctx} (weights : Val context (.tensor [count] .nnreal)) :
    view? (code count weights) = some ⟨weights, rfl⟩ := by
  obtain ⟨found, recognized⟩ := Option.isSome_iff_exists.mp (view?_isSome weights)
  rw [recognized]
  exact congrArg some (Subtype.ext (code_injective found.2).symm)

/-- The view reads the weights of any phrase equal to the code. -/
theorem view?_of_eq [NeZero count] {context : Ctx} {program : Code context .prob (.index [count])}
    {weights : Val context (.tensor [count] .nnreal)} (equal : program = code count weights) :
    view? program = some ⟨weights, equal⟩ := by
  subst equal
  exact view?_code weights

/-- The view reads the renamed weights of renamed code. -/
theorem view?_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (weights : Val source (.tensor [count] .nnreal)) :
    view? ((code count weights).rename rename) =
      some ⟨weights.rename rename, code_rename rename weights⟩ :=
  view?_of_eq _

/-- The view reads the substituted weights of substituted code, a call's
argument among them. -/
theorem view?_subst [NeZero count] {source target : Ctx} (substitution : Substitution source target)
    (weights : Val source (.tensor [count] .nnreal)) :
    view? ((code count weights).subst substitution) =
      some ⟨weights.subst substitution, code_subst substitution weights⟩ :=
  view?_of_eq _

/-! ### The call at any judgment

A reader that meets a bind does not know its result type, so `call?` finds the
lane count in that type before it asks the view's own check of the code beneath
the weights (`tailAt`). A renaming lifted past the weights' binder cannot reach
the decoder's binders, whatever it does to the variables outside. So a body
whose renaming is the code beneath its weights was that code already
(`beneath_of_rename`), and `call?` reads a renamed phrase exactly where it
reads the phrase.
-/

/-- The code beneath its weights' binder: one uniform draw and the decoder. -/
abbrev beneath [NeZero count] {context : Ctx} :
    Code (.tensor [count] .nnreal :: context) .prob (.index [count]) :=
  .bind Uniform (.ret decoder)

/-- A body read as the code beneath its weights, with the lane count found. -/
structure Tail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Code (bound :: context) grade result) where
  count : Nat
  nonzero : NeZero count
  sameBound : bound = .tensor [count] .nnreal
  sameGrade : grade = .prob
  sameResult : result = .index [count]
  same : HEq body (@beneath count nonzero context)

/-- The check at a known lane count, after the comparisons that give the body
the code's type. -/
def tailWith {context : Ctx} {bound : Ty} {grade : Grade} (count : Nat)
    (body : Code (bound :: context) grade (.index [count])) : Option (Tail body) :=
  if nonzero : count ≠ 0 then if sameBound : bound = .tensor [count] .nnreal then
  if sameGrade : grade = .prob then by
    subst sameBound sameGrade
    haveI : NeZero count := ⟨nonzero⟩
    exact (tailAt body rfl).map fun ⟨same⟩ => ⟨count, ⟨nonzero⟩, rfl, rfl, rfl, same⟩
  else none else none else none

/-- Whether a body is the code beneath its weights. -/
def tail? {context : Ctx} {bound : Ty} {grade : Grade} :
    {result : Ty} → (body : Code (bound :: context) grade result) → Option (Tail body)
  | .index [count], body => tailWith count body
  | _, _ => none

theorem tail?_beneath [NeZero count] {context : Ctx} :
    (tail? (beneath (count := count) (context := context))).isSome = true := by
  show (tailWith count (beneath (count := count) (context := context))).isSome = true
  rw [tailWith, dite_eq_left (NeZero.ne count), dite_eq_left rfl, dite_eq_left rfl]
  exact isSome_map_of tailAt_code

theorem beneath_subst [NeZero count] {source target : Ctx}
    (substitution : Substitution source target) :
    (beneath (count := count)).subst (Substitution.lift substitution) = beneath :=
  congrArg (fun value => Phrase.bind Uniform (Phrase.ret value)) (decoder_subst substitution)

theorem beneath_rename [NeZero count] {source target : Ctx} (rename : Renaming source target) :
    (beneath (count := count)).rename rename.lift = beneath := by
  rw [← Phrase.subst_ofRenaming, ← Substitution.lift_ofRenaming]
  exact beneath_subst _

/-- The renaming of no variables. -/
private abbrev outside {context : Ctx} : Renaming [] context :=
  fun {_} boundVar => nomatch boundVar

/-- The renaming that puts the weights' binder back over any context. -/
private abbrev back {context : Ctx} {bound : Ty} : Renaming [bound] (bound :: context) :=
  Renaming.lift outside

/-- The partial renaming that keeps the weights' binder alone. -/
private abbrev keep {context : Ctx} {bound : Ty} :
    Finite.PartialRenaming (bound :: context) [bound] :=
  Finite.PartialRenaming.lift fun {_} _ => none

private theorem keep_back {context : Ctx} {bound : Ty} :
    ∀ {ty : Ty} (boundVar : Var [bound] ty),
      keep (context := context) (back boundVar) = some boundVar
  | _, .head => rfl
  | _, .tail boundVar => nomatch boundVar

private theorem back_keep {context : Ctx} {bound : Ty} :
    ∀ {ty : Ty} (boundVar : Var (bound :: context) ty) (image : Var [bound] ty),
      keep boundVar = some image → back image = boundVar
  | _, .head, _, defined => by cases defined; rfl
  | _, .tail _, _, defined => by cases defined

/-- The code beneath its weights reads no variable outside them. -/
private theorem keep_beneath [NeZero count] {context : Ctx} :
    Finite.renameOption (beneath (count := count) (context := context)) keep = some beneath :=
  (congrArg (fun code => Finite.renameOption code keep) (beneath_rename outside).symm).trans
    ((Finite.renameOption_rename beneath back keep (fun {_} boundVar => some boundVar)
      keep_back).trans (Finite.renameOption_identity beneath))

/-- A body whose renaming is the code beneath its weights is that code. The
renaming is arbitrary outside the weights' binder. -/
theorem beneath_of_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (body : Code (.tensor [count] .nnreal :: source) .prob (.index [count]))
    (same : body.rename rename.lift = beneath) : body = beneath := by
  have dropped : Finite.renameOption body keep = some beneath :=
    (Finite.renameOption_rename body rename.lift keep keep
      (Finite.lift_agree (rename := rename) (reading := fun {_} _ => none)
        (composite := fun {_} _ => none) fun _ => rfl)).symm.trans
      ((congrArg (fun code => Finite.renameOption code keep) same).trans keep_beneath)
  exact (Finite.rename_of_renameOption body keep back back_keep dropped).symm.trans
    (beneath_rename outside)

/-- The check reads a renamed body exactly where it reads the body. -/
theorem tail?_rename {source target : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (rename : Renaming source target) (body : Code (bound :: source) grade result) :
    (tail? (body.rename rename.lift)).isSome = (tail? body).isSome := by
  have forward : ∀ _ : Tail body, (tail? (body.rename rename.lift)).isSome = true := by
    intro tail
    obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
    obtain rfl := eq_of_heq same
    haveI := nonzero
    rw [beneath_rename]
    exact tail?_beneath
  have backward : ∀ _ : Tail (body.rename rename.lift), (tail? body).isSome = true := by
    intro tail
    obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
    haveI := nonzero
    obtain rfl := beneath_of_rename rename body (eq_of_heq same)
    exact tail?_beneath
  cases renamed : tail? (body.rename rename.lift) with
  | some tail => exact (backward tail).symm
  | none =>
      cases original : tail? body with
      | none => rfl
      | some tail =>
          have read := forward tail
          rw [renamed] at read
          cases read

/-- A phrase read as the categorical code, at any judgment. -/
structure Call {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) where
  count : Nat
  nonzero : NeZero count
  weights : Val context (.tensor [count] .nnreal)
  sameJudgment : judgment = .code .prob (.index [count])
  same : HEq phrase (@code context count nonzero weights)

/-- The call of a returned value bound into the code beneath it. -/
def Call.ofTail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (weights : Val context bound) {body : Code (bound :: context) grade result}
    (tail : Tail body) : Call (Phrase.bind (Phrase.ret weights) body) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  obtain rfl := eq_of_heq same
  exact ⟨count, nonzero, weights, rfl, HEq.rfl⟩

/-- The call a phrase is, when it is the categorical code. It reads the bind
and its returned weights, and the view's check reads the rest. -/
def call? {context : Ctx} : {judgment : Judgment} → (phrase : Phrase context judgment) →
    Option (Call phrase)
  | _, .bind (.ret weights) body => (tail? body).map (Call.ofTail weights)
  | _, _ => none

/-- The call reads the code. -/
theorem call?_code [NeZero count] {context : Ctx} (weights : Val context (.tensor [count] .nnreal)) :
    (call? (code count weights)).isSome = true := by
  show ((tail? (beneath (count := count) (context := context))).map _).isSome = true
  exact isSome_map_of tail?_beneath

/-- At the view's judgment a call is the view's answer, with the same weights. -/
theorem view?_of_call [NeZero count] {context : Ctx}
    {program : Code context .prob (.index [count])} (call : Call program) :
    ∃ (weights : Val context (.tensor [count] .nnreal)) (same : program = code count weights),
      view? program = some ⟨weights, same⟩ ∧ HEq call.weights weights := by
  obtain ⟨found, nonzero, weights, sameJudgment, same⟩ := call
  cases sameJudgment
  exact ⟨weights, eq_of_heq same, view?_of_eq _, HEq.rfl⟩

/-- At the view's judgment the call reads exactly the code the view reads. -/
theorem call?_view? [NeZero count] {context : Ctx}
    (program : Code context .prob (.index [count])) :
    (call? program).isSome = (view? program).isSome := by
  cases viewed : view? program with
  | some found =>
      obtain ⟨weights, rfl⟩ := found
      exact call?_code weights
  | none =>
      cases called : call? program with
      | none => rfl
      | some call =>
          obtain ⟨_, _, read, _⟩ := view?_of_call call
          rw [viewed] at read
          cases read

/-- The call reads the renamed code. -/
theorem call?_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (weights : Val source (.tensor [count] .nnreal)) :
    (call? ((code count weights).rename rename)).isSome = true := by
  rw [code_rename]
  exact call?_code _

/-- The call reads the substituted code, a call's argument among it. -/
theorem call?_subst [NeZero count] {source target : Ctx} (substitution : Substitution source target)
    (weights : Val source (.tensor [count] .nnreal)) :
    (call? ((code count weights).subst substitution)).isSome = true := by
  rw [code_subst]
  exact call?_code _

/-- The call reads a renamed phrase exactly where it reads the phrase, under
every renaming: one that identifies outer variables among them. -/
theorem call?_rename_isSome {source target : Ctx} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase source judgment) :
    (call? (phrase.rename rename)).isSome = (call? phrase).isSome := by
  cases phrase with
  | bind source body =>
      cases source with
      | ret weights =>
          show ((tail? (body.rename rename.lift)).map _).isSome = ((tail? body).map _).isSome
          exact Option.isSome_map.trans ((tail?_rename rename body).trans Option.isSome_map.symm)
      | _ => (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›)
  | _ => rfl

/-- The decoder reads the draw: its scan's first state holds the draw under the
decoder's first `lam`, so no phrase without the draw's binder weakens to it. -/
theorem dropHead?_decoder [NeZero count] {context : Ctx} :
    Finite.dropHead? (decoder (count := count) (context := context)) = none := by
  rw [Finite.dropHead?_eq]
  show (Phrase.app <$> (Phrase.lam <$> (Phrase.app <$>
    Finite.renameOption (Phrase.lam (scan (Shape.enumerate [count]) firstLane)) _ <*> none)) <*>
      _) = none
  generalize Finite.renameOption (Phrase.lam (scan (Shape.enumerate [count]) firstLane)) _ =
    function
  cases function <;> rfl

end RePPL.Distributions.Categorical
