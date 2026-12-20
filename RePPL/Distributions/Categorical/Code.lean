module
public meta import RePPL.Ch.Syntax.Binding.SubstRule

public import RePPL.Api
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Binding.PartialRenaming
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Surface.Derived.IndexFold
public import RePPL.Ch.Syntax.Walk.PhraseEq
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The categorical draw as a uniform call

The code binds the weights, draws one uniform `u`, and binds the weights it
reads: its own at positive total, one per lane at total zero. It scans the lanes
in enumeration order against the threshold `u * W'`, `W'` the total read, and
returns the first lane whose cumulative weight exceeds it, or the last lane.
One fold traverses the lanes before the last, with a fixed number of nodes
for every width (`size_code`). `view?` reads the weights back from exactly this code, the
renamed and substituted code among it (`view?_rename`, `view?_subst`). `call?`
reads the same code at any judgment, for a reader whose result type is a
variable, and it reads a renamed phrase exactly where it reads the phrase
(`call?_rename_isSome`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Code

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type

variable {count : Nat}

/-- The scan's state: the weights read and the threshold, then the cumulative
weight of the lanes tested so far. -/
abbrev State (count : Nat) : Ty :=
  .product (.product (.tensor [count] (.real .nonneg)) (.real .nonneg)) (.real .nonneg)

/-- A lane as a value. -/
abbrev laneValue {context : Ctx} (lane : Shape.Index [count]) : Val context (.index [count]) :=
  ch% lane

/-- A scan in progress: its state, whether a lane is selected, and the lane it
answers. -/
abbrev Scan (count : Nat) : Ty := .product (State count) (.product .bool (.index [count]))

/-- One lane's turn, closed but for the scan in progress, its newest variable.
It adds the weight read at `first` to the cumulative weight. A scan that has
selected a lane keeps it. Otherwise it selects `tested` when the threshold lies
below the cumulative weight with the weight read at `second` added, and keeps
the lane it answers when not. -/
def turnWith {context : Ctx} (tested first second : Shape.Index [count]) :
    Val (Scan count :: context) (Scan count) :=
  ch% scan ⊢
    ((scan.1.1, scan.1.2 + scan.1.1.1[first]),
      if scan.2.1 then scan.2
      else if scan.1.1.2 < scan.1.2 + scan.1.1.1[second] then
        (true, tested) else scan.2)

/-- The turn of one lane. -/
abbrev turn {context : Ctx} (lane : Shape.Index [count]) :
    Val (Scan count :: context) (Scan count) :=
  ch% progress ⊢ turnWith lane lane lane

/-- The scan after the turns of `tested`, the latest first, from one that has
selected no lane and answers `last`. Each turn is applied to the scan before
it, so every turn sits in one context whatever the number of lanes. -/
def turns {context : Ctx} (last : Shape.Index [count]) :
    List (Shape.Index [count]) → Val (State count :: context) (Scan count)
  | [] => ch% state ⊢ (state, (false, last))
  | lane :: earlier =>
      ch% state ⊢
          let progress := turns last earlier
          turn lane

/-- The scan over `lanes`: a turn for each lane but the last, in order, and the
lane it then answers, which is the first selected and the last lane when none
was. Every turn runs, and a turn after a selection changes no answer. An empty
list returns `fallback`. -/
def scan {context : Ctx} :
    List (Shape.Index [count]) → Shape.Index [count] → Val (State count :: context) (.index [count])
  | [], fallback => laneValue fallback
  | lane :: rest, _ =>
      ch% state ⊢
        (turns ((lane :: rest).getLast (List.cons_ne_nil _ _))
          (lane :: rest).dropLast.reverse).2.2

/-- The first lane. -/
def firstLane [NeZero count] : Shape.Index [count] := (⟨0, Nat.pos_of_neZero count⟩, ())

def positiveTotal {context : Ctx} (weights : Val context (.tensor [count] (.real .nonneg))) :
    Val context .bool :=
  ch% (0 : ℝ≥0) < sum weights

/-- The weights the draw reads: its own at positive total, and one per lane at
total zero. -/
def effective {context : Ctx} (weights : Val context (.tensor [count] (.real .nonneg))) :
    Val context (.tensor [count] (.real .nonneg)) :=
  ch% if positiveTotal weights then weights else tabulate fun lane => 1

/-- The scan's first state: the weights read, the threshold `u * W'`, and no
cumulative weight. The weights read are the newest variable and `u` the next. -/
def start {context : Ctx} :
    Val (.tensor [count] (.real .nonneg) :: (.real .unitInterval) :: context) (State count) :=
  ch% draw, weights ⊢ ((weights, (draw : ℝ≥0) * sum weights), 0)

abbrev Progress (count : Nat) : Ty := .product (.real .nonneg) (.product .bool (.index [count]))

def advance {context : Ctx} :
    Val (.index [count] :: Progress count :: .real .nonneg ::
      .tensor [count] (.real .nonneg) :: context) (Progress count) :=
  ch% weights, threshold, progress, lane ⊢
    let cumulative := progress.1 + weights[lane]
    (cumulative, if progress.2.1 then progress.2
      else if threshold < cumulative then (true, lane) else progress.2)

def lastLane [NeZero count] : Shape.Index [count] :=
  Surface.Derived.IndexFold.top count (Nat.le_refl _)

def initial [NeZero count] {context : Ctx} :
    Val (.real .nonneg :: .tensor [count] (.real .nonneg) :: State count :: context)
      (Progress count) :=
  ch% state, weights, threshold ⊢ (state.2, (false, lastLane (count := count)))

def counted [NeZero count] {context : Ctx} :
    Val (State count :: context) (.index [count]) :=
  let scanned := Val.foldlPrefix (count - 1) (Nat.sub_le count 1) advance
    (initial (context := context))
  ch% state ⊢
    let weights := state.1.1
    let threshold := state.1.2
    scanned.2.2

/-- The lane read from the uniform draw `u`, the newest variable, and the
weights beneath it. -/
def decoder [NeZero count] {context : Ctx} :
    Val ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context) (.index [count]) :=
  let readWeights : Val (.real .unitInterval :: .tensor [count] (.real .nonneg) :: context)
      (.tensor [count] (.real .nonneg)) := effective (ch% weights, draw ⊢ weights)
  ch% weights, draw ⊢
    let adjusted := readWeights
    let state := start
    counted (count := count)

/-- Picks one discrete category out of `count` alternatives, choosing each
alternative with probability proportional to its nonnegative weight in
`weights`.

Canonical categorical sampler on a static-length tensor
`Val context (.tensor [count] (.real .nonneg))`, returning a probability
computation over `Fin [count]` (`.index [count]`) using a single uniform draw.
When the weights sum to zero, falls back uniformly over all `count` lanes.

**Obligations.** Requires `[NeZero count]` so the category set is nonempty.
`Categorical.Law.code_law` establishes the probability law under semantic
safety premises.

**Surface spelling.** Written in surface code as `let k ← categorical weights`
(reading `count` from the weights tensor type) or `categorical count weights`. -/
@[api programs, surface_draw categorical] def code {context : Ctx} (count : Nat) [NeZero count]
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    Code context .prob (.index [count]) :=
  ch% do
    let boundWeights ← pure weights
    let draw ← uniform
    return decoder (count := count)

/-! ### Size -/

theorem turns_size {context : Ctx} (last : Shape.Index [count]) :
    ∀ tested : List (Shape.Index [count]),
      (turns (context := context) last tested).size = 44 * tested.length + 5
  | [] => rfl
  | lane :: earlier => by
      have tail := turns_size (context := context) last earlier
      simp only [turns, turn, turnWith, Phrase.size]
      rw [tail, List.length_cons]
      omega

theorem scan_size {context : Ctx} (fallback : Shape.Index [count]) (lane : Shape.Index [count])
    (rest : List (Shape.Index [count])) :
    (scan (context := context) (lane :: rest) fallback).size = 44 * rest.length + 7 := by
  simp only [scan, Phrase.size, turns_size, List.length_reverse, List.length_dropLast,
    List.length_cons]
  omega

theorem enumerate_length (count : Nat) : (Shape.enumerate [count]).length = count := by
  simp [Shape.enumerate, List.map_const']

theorem size_code {context : Ctx} [NeZero count]
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    (code count weights).size = weights.size + 91 := by
  simp only [code, decoder, effective, positiveTotal, start, counted, Val.foldlPrefix_size,
    advance, initial, Uniform, Phrase.size]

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
  rfl

/-- Substitution acts on the weights alone. -/
@[phrase_subst] theorem code_subst [NeZero count] {source target : Ctx} (substitution : Substitution source target)
    (weights : Val source (.tensor [count] (.real .nonneg))) :
    (code count weights).subst substitution = code count (weights.subst substitution) := by
  show Phrase.bind (.ret (weights.subst substitution))
      (Phrase.bind Uniform
        (.ret (decoder.subst (Substitution.lift (Substitution.lift substitution))))) = _
  rw [decoder_subst]
  rfl

/-- Renaming acts on the weights alone. -/
theorem code_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (weights : Val source (.tensor [count] (.real .nonneg))) :
    (code count weights).rename rename = code count (weights.rename rename) := by
  rw [← Phrase.subst_ofRenaming, code_subst, Phrase.subst_ofRenaming]

/-! ### The view

Each check below decides whether a piece of the code is exactly the expected
piece, by `DecidableEq` on phrases, and returns the equation. A recognition
proof decides the comparison by `dite_eq_left`.
-/

/-- Whether a lane read from a literal is the expected lane. -/
def laneCheck {context : Ctx} (read lane : Shape.Index [count]) :
    Option (PLift (laneValue (context := context) read = laneValue lane)) :=
  if same : read = lane then some ⟨by rw [same]⟩ else none

/-- Whether a value is exactly the turns of `tested` from a scan that answers
`last`. -/
def turnsIs? {context : Ctx} (last : Shape.Index [count]) (tested : List (Shape.Index [count]))
    (value : Val (State count :: context) (Scan count)) :
    Option (PLift (value = turns last tested)) :=
  if same : value = turns last tested then some ⟨same⟩ else none

/-- Whether a value is exactly the scan over `lanes`. -/
def scanIs? {context : Ctx} (lanes : List (Shape.Index [count])) (fallback : Shape.Index [count])
    (value : Val (State count :: context) (.index [count])) :
    Option (PLift (value = scan lanes fallback)) :=
  if same : value = scan lanes fallback then some ⟨same⟩ else none

/-- The decoder with its three constants and its scan as read from syntax. -/
def decoderWith {context : Ctx} (empty : RatIn .nonneg) (origin : RatIn .nonneg) (one : RatIn .nonneg)
    (body : Val
      (State count ::
        .tensor [count] (.real .nonneg) ::
        (.real .unitInterval) ::
        .tensor [count] (.real .nonneg) ::
        context)
      (.index [count])) :
    Val ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context) (.index [count]) :=
  let readWeights : Val (.real .unitInterval :: .tensor [count] (.real .nonneg) :: context)
      (.tensor [count] (.real .nonneg)) :=
    ch% weights, draw ⊢
      if origin < sum weights then weights else tabulate fun lane => one
  ch% weights, draw ⊢
    let adjusted := readWeights
    let state : State count := ((adjusted, (draw : ℝ≥0) * sum adjusted), empty)
    body

/-- Whether a value is exactly the decoder. -/
def decoderIs? [NeZero count] {context : Ctx}
    (value : Val ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context)
      (.index [count])) : Option (PLift (value = decoder)) :=
  if same : value = decoder then some ⟨same⟩ else none

/-- Whether a phrase is exactly the uniform draw. -/
def uniformAt {context : Ctx} :
    {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      Option (PLift (HEq phrase (Uniform : Code context .prob (.real .unitInterval))))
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
def tailAt [NeZero count] {context : Ctx} :
    {judgment : Judgment} →
      (phrase : Phrase (.tensor [count] (.real .nonneg) :: context) judgment) →
      judgment = .code .prob (.index [count]) →
      Option (PLift (HEq phrase
        (Phrase.bind Uniform (Phrase.ret decoder) : Code
          (.tensor [count] (.real .nonneg) :: context) .prob (.index [count]))))
  | _, .bind (first := first) (left := left) (right := right) source body, same =>
      if sameLeft : left = .prob then
        if sameRight : right = .prob then
          if sameFirst : first = (.real .unitInterval) then by
            subst sameLeft sameRight sameFirst
            cases (Judgment.code.inj same).2
            exact match uniformAt source, retOf? body with
            | some ⟨sourceSame⟩, some ⟨value, bodySame⟩ =>
                (decoderIs? value).map fun ⟨decoded⟩ =>
                  ⟨by
                    obtain rfl := eq_of_heq sourceSame
                    subst bodySame decoded
                    exact HEq.rfl⟩
            | _, _ => none
          else none
        else none
      else none
  | _, _, _ => none

/-- Whether the weights' type is the code's, given the code beneath their
binder. -/
def viewBody [NeZero count] {context : Ctx} {bound : Ty} (weights : Val context bound)
    (body : Code (bound :: context) .prob (.index [count])) :
    Option {found : Val context (.tensor [count] (.real .nonneg)) //
      HEq (Phrase.bind (Phrase.ret weights) body : Code context .prob (.index [count]))
        (code count found)} :=
  if sameBound : bound = .tensor [count] (.real .nonneg) then by
    subst sameBound
    exact (tailAt body rfl).map fun ⟨tail⟩ =>
      ⟨weights, by
        obtain rfl := eq_of_heq tail
        exact HEq.rfl⟩
  else none

/-- The weights of a phrase that is exactly the code, at a judgment stated
separately so that `bind`'s joined grade can be matched. -/
def viewAt [NeZero count] {context : Ctx} :
    {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      judgment = .code .prob (.index [count]) →
      Option
        {weights : Val context (.tensor [count] (.real .nonneg)) // HEq phrase (code count weights)}
  | _, .bind (left := left) (right := right) source body, same =>
      if sameLeft : left = .prob then
        if sameRight : right = .prob then by
          subst sameLeft sameRight
          cases (Judgment.code.inj same).2
          exact match retOf? source with
          | some ⟨weights, sourceSame⟩ =>
              (viewBody weights body).map fun found =>
                ⟨found.1, by
                  subst sourceSame
                  exact found.2⟩
          | none => none
        else none
      else none
  | _, _, _ => none

/-- The weights of code that is exactly the categorical code. -/
def view? [NeZero count] {context : Ctx} (program : Code context .prob (.index [count])) :
    Option
      {weights : Val context (.tensor [count] (.real .nonneg)) // program = code count weights} :=
  (viewAt program rfl).map fun found => ⟨found.1, eq_of_heq found.2⟩

/-! ### Recognition -/

theorem isSome_map_of {α β : Type} {function : α → β} {option : Option α}
    (some : option.isSome = true) : (option.map function).isSome = true := by
  cases option with
  | none => cases some
  | some _ => rfl

theorem decoderIs?_decoder [NeZero count] {context : Ctx} :
    (decoderIs? (decoder (count := count) (context := context))).isSome = true := by
  rw [decoderIs?, dite_eq_left rfl]
  rfl

theorem tailAt_code [NeZero count] {context : Ctx} :
    (tailAt
        (Phrase.bind Uniform (Phrase.ret decoder) : Code
          (.tensor [count] (.real .nonneg) :: context) .prob (.index [count]))
        rfl).isSome = true := by
  show ((decoderIs? (decoder (count := count) (context := context))).map _).isSome = true
  exact isSome_map_of decoderIs?_decoder

/-- The code determines its weights. -/
theorem code_injective [NeZero count] {context : Ctx}
    {first second : Val context (.tensor [count] (.real .nonneg))}
    (same : code count first = code count second) : first = second := by
  cases same
  rfl

/-- The view recognizes the code. -/
theorem view?_isSome [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    (view? (code count weights)).isSome = true := by
  show (((viewBody weights (Phrase.bind Uniform (Phrase.ret decoder))).map _).map _).isSome = true
  refine isSome_map_of (isSome_map_of ?_)
  rw [viewBody, dite_eq_left rfl]
  exact isSome_map_of tailAt_code

/-- The view reads the weights of the code. -/
theorem view?_code [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    view? (code count weights) = some ⟨weights, rfl⟩ := by
  obtain ⟨found, recognized⟩ := Option.isSome_iff_exists.mp (view?_isSome weights)
  rw [recognized]
  exact congrArg some (Subtype.ext (code_injective found.2).symm)

/-- The view reads the weights of any phrase equal to the code. -/
theorem view?_of_eq [NeZero count] {context : Ctx} {program : Code context .prob (.index [count])}
    {weights : Val context (.tensor [count] (.real .nonneg))}
    (equal : program = code count weights) : view? program = some ⟨weights, equal⟩ := by
  subst equal
  exact view?_code weights

/-- The view reads the renamed weights of renamed code. -/
theorem view?_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (weights : Val source (.tensor [count] (.real .nonneg))) :
    view? ((code count weights).rename rename) =
      some ⟨weights.rename rename, code_rename rename weights⟩ :=
  view?_of_eq _

/-- The view reads the substituted weights of substituted code, a call's
argument among them. -/
theorem view?_subst [NeZero count] {source target : Ctx} (substitution : Substitution source target)
    (weights : Val source (.tensor [count] (.real .nonneg))) :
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
    Code (.tensor [count] (.real .nonneg) :: context) .prob (.index [count]) :=
  ch% weights ⊢ do
    let draw ← uniform
    return decoder (count := count)

/-- A body read as the code beneath its weights, with the lane count found. -/
structure Tail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Code (bound :: context) grade result) where
  count : Nat
  nonzero : NeZero count
  sameBound : bound = .tensor [count] (.real .nonneg)
  sameGrade : grade = .prob
  sameResult : result = .index [count]
  same : HEq body (@beneath count nonzero context)

/-- The check at a known lane count, after the comparisons that give the body
the code's type. -/
def tailWith {context : Ctx} {bound : Ty} {grade : Grade} (count : Nat)
    (body : Code (bound :: context) grade (.index [count])) : Option (Tail body) :=
  if nonzero : count ≠ 0 then
    if sameBound : bound = .tensor [count] (.real .nonneg) then
      if sameGrade : grade = .prob then by
        subst sameBound sameGrade
        haveI : NeZero count := ⟨nonzero⟩
        exact (tailAt body rfl).map fun ⟨same⟩ => ⟨count, ⟨nonzero⟩, rfl, rfl, rfl, same⟩
      else none
    else none
  else none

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
private abbrev outside {context : Ctx} : Renaming [] context := fun {_} boundVar => nomatch boundVar

/-- The renaming that puts the weights' binder back over any context. -/
private abbrev back {context : Ctx} {bound : Ty} : Renaming [bound] (bound :: context) :=
  Renaming.lift outside

/-- The partial renaming that keeps the weights' binder alone. -/
private abbrev keep {context : Ctx} {bound : Ty} : PartialRenaming (bound :: context) [bound] :=
  PartialRenaming.lift fun {_} _ => none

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
    PartialRenaming.renameOption (beneath (count := count) (context := context)) keep =
      some beneath :=
  (congrArg (fun code => PartialRenaming.renameOption code keep)
      (beneath_rename outside).symm).trans
    ((PartialRenaming.renameOption_rename beneath back keep (fun {_} boundVar => some boundVar)
        keep_back).trans
      (PartialRenaming.renameOption_identity beneath))

/-- A body whose renaming is the code beneath its weights is that code. The
renaming is arbitrary outside the weights' binder. -/
theorem beneath_of_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (body : Code (.tensor [count] (.real .nonneg) :: source) .prob (.index [count]))
    (same : body.rename rename.lift = beneath) : body = beneath := by
  have dropped : PartialRenaming.renameOption body keep = some beneath :=
    (PartialRenaming.renameOption_rename body rename.lift keep keep
        (PartialRenaming.lift_agree (rename := rename) (reading := fun {_} _ => none)
          (composite := fun {_} _ => none) fun _ => rfl)).symm.trans
      ((congrArg (fun code => PartialRenaming.renameOption code keep) same).trans keep_beneath)
  exact (PartialRenaming.rename_of_renameOption body keep back back_keep dropped).symm.trans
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
  weights : Val context (.tensor [count] (.real .nonneg))
  sameJudgment : judgment = .code .prob (.index [count])
  same : HEq phrase (@code context count nonzero weights)

/-- The call of a returned value bound into the code beneath it. -/
def Call.ofTail {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (weights : Val context bound) {body : Code (bound :: context) grade result} (tail : Tail body) :
    Call (Phrase.bind (Phrase.ret weights) body) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  obtain rfl := eq_of_heq same
  exact ⟨count, nonzero, weights, rfl, HEq.rfl⟩

/-- The call a phrase is, when it is the categorical code. It reads the bind
and its returned weights, and the view's check reads the rest. -/
def call? {context : Ctx} :
    {judgment : Judgment} → (phrase : Phrase context judgment) → Option (Call phrase)
  | _, .bind (.ret weights) body => (tail? body).map (Call.ofTail weights)
  | _, _ => none

/-- The call reads the code. -/
theorem call?_code [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    (call? (code count weights)).isSome = true := by
  show ((tail? (beneath (count := count) (context := context))).map _).isSome = true
  exact isSome_map_of tail?_beneath

/-- At the view's judgment a call is the view's answer, with the same weights. -/
theorem view?_of_call [NeZero count] {context : Ctx} {program : Code context .prob (.index [count])}
    (call : Call program) :
    ∃ (weights : Val context (.tensor [count] (.real .nonneg))) (same : program = code count weights),
      view? program = some ⟨weights, same⟩ ∧ HEq call.weights weights := by
  obtain ⟨found, nonzero, weights, sameJudgment, same⟩ := call
  cases sameJudgment
  exact ⟨weights, eq_of_heq same, view?_of_eq _, HEq.rfl⟩

/-- The call reads the renamed code. -/
theorem call?_rename [NeZero count] {source target : Ctx} (rename : Renaming source target)
    (weights : Val source (.tensor [count] (.real .nonneg))) :
    (call? ((code count weights).rename rename)).isSome = true := by
  rw [code_rename]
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

end RePPL.Distributions.Categorical.Code

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
