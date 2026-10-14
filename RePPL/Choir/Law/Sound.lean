import RePPL.Ch.HigherOrder.Laws
import RePPL.Choir.Law
import RePPL.Choir.Lower
import RePPL.Choir.Sound.Value
import RePPL.Choir.Wellformed
import RePPL.Distributions.Categorical.Law
import Trust.Claim

/-! The lowering preserves the law.

A lowered phrase's operations, read by `RePPL.Choir.Law`, have the law
`HigherOrder.interpret` gives the phrase. The proof is an induction on the
phrase, shaped as `emit` is. The source context is placed in the slots by the
levels `scope` names, and each arm of `emit` is an identity between the
combinators `HigherOrder.denote` uses and the ones the law layer reads its
operations through.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open RePPL.Distributions
open Problib Problib.Probability

/-! ### Sequencing

A continuation runs where the operations before it end, so the operations of
an appended list run as the first list followed by the second. -/

theorem opsValue_append {codomain : QuasiBorel.Space randomSource} :
    (slots : Slots) → (next : Nat) → (ops rest : List Op) →
    (continuation : (final : Slots) → Nat →
      Option (QuasiBorel.Hom (environment (context final)) codomain)) →
    opsValue slots next (ops ++ rest) continuation =
      opsValue slots next ops fun final level => opsValue final level rest continuation
  | slots, next, [], rest, continuation => by
      simp only [List.nil_append, opsValue.eq_1]
  | slots, next, op :: ops, rest, continuation => by
      simp only [List.cons_append, opsValue.eq_2, opsValue_append]

theorem opsLaw_append {codomain : QuasiBorel.Space randomSource} (grade : Grade) :
    (slots : Slots) → (next : Nat) → (ops rest : List Op) →
    (continuation : (final : Slots) → Nat →
      Option (QuasiBorel.Hom (environment (context final)) (laws grade codomain))) →
    opsLaw grade slots next (ops ++ rest) continuation =
      opsLaw grade slots next ops fun final level => opsLaw grade final level rest continuation
  | slots, next, [], rest, continuation => by
      simp only [List.nil_append, opsLaw.eq_1]
  | slots, next, op :: ops, rest, continuation => by
      simp only [List.cons_append, opsLaw.eq_2, opsLaw_append]

/-! ### Value operations under the law layer

A `Quiet` operation, which neither draws nor branches into code, has a value,
and its law is that value's Dirac law. A list of them binds Dirac laws, which is
extending the environment by their values. -/

theorem opLaw_quiet (grade : Grade) (slots : Slots) (next : Nat) (op : Op)
    (quiet : Quiet op) :
    opLaw grade slots next op =
      (opValue slots next op).map fun value => QuasiBorel.Hom.comp (Laws.unit grade _) value := by
  cases op with
  | mk mnemonic operands result attributes regions =>
      rw [opLaw.eq_def]
      dsimp only
      split <;> first | rfl | simp_all [Quiet, Op.mnemonic]

/-- Binding a Dirac law in context is reading its point. -/
theorem bindContext_unit (grade : Grade) {parameter domain codomain : QuasiBorel.Space randomSource}
    (value : QuasiBorel.Hom parameter domain)
    (kernel : QuasiBorel.Hom (QuasiBorel.Space.product domain parameter) (laws grade codomain)) :
    Laws.bindContext grade (QuasiBorel.Hom.comp (Laws.unit grade domain) value)
        (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.swap _ _)) =
      QuasiBorel.Hom.comp kernel (QuasiBorel.Space.pair value (QuasiBorel.Hom.identity _)) := by
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  show Laws.bind grade (Laws.unit grade domain (value point)) _ = _
  rw [Laws.pure_bind]
  rfl

theorem opsLaw_quiet {codomain : QuasiBorel.Space randomSource} (grade : Grade) :
    (slots : Slots) → (next : Nat) → (ops : List Op) →
    (∀ op ∈ ops, Quiet op) →
    (continuation : (final : Slots) → Nat →
      Option (QuasiBorel.Hom (environment (context final)) (laws grade codomain))) →
    opsLaw grade slots next ops continuation = opsValue slots next ops continuation
  | slots, next, [], _, continuation => by
      simp only [opsLaw.eq_1, opsValue.eq_1]
  | slots, next, op :: rest, quiet, continuation => by
      rw [opsLaw.eq_2, opsValue.eq_2, opLaw_quiet grade slots next op (quiet op (by simp)),
        opsLaw_quiet grade _ _ rest (fun other member => quiet other (by simp [member]))]
      rcases opValue slots next op with _ | value
      · rfl
      · exact congrArg (fun function => Option.map function _)
          (funext fun run => bindContext_unit grade value run)

/-! ### Slots below the counter

The operations a list holds take levels from `next` on, so a level below `next`
reads in the slots after the list as it read before, through the projection
that forgets the new slots. -/

/-- A level other than the newest slot's reads through the slots below it. -/
theorem read_cons_ne (slot : Slot) (slots : Slots) (level : Nat) (ty : Ty)
    (other : level ≠ slot.level) :
    read (slot :: slots) level ty =
      (read slots level ty).map fun value =>
        QuasiBorel.Hom.comp value (QuasiBorel.Space.second _ _) := by
  unfold read find
  rw [entry.eq_2, if_neg other]
  rcases entry slots level with _ | ⟨stored, bound⟩
  · rfl
  · by_cases same : stored = ty
    · subst same
      simp
      rfl
    · simp [same] <;> rfl

/-! ### The source context, placed in the slots -/

/-- The source environment, read from the levels `scope` names. -/
noncomputable def place (slots : Slots) : (source : Ctx) → List Nat →
    Option (QuasiBorel.Hom (environment (context slots)) (environment source))
  | [], _ => some (QuasiBorel.Space.terminate _)
  | ty :: rest, level :: scope =>
      (read slots level ty).bind fun head =>
        (place slots rest scope).map fun tail => QuasiBorel.Space.pair head tail
  | _ :: _, [] => none

theorem place_cons (slots : Slots) (ty : Ty) (rest : Ctx) (level : Nat) (scope : List Nat) :
    place slots (ty :: rest) (level :: scope) =
      (read slots level ty).bind fun head =>
        (place slots rest scope).map fun tail => QuasiBorel.Space.pair head tail :=
  rfl

theorem place_cons_nil (slots : Slots) (ty : Ty) (rest : Ctx) :
    place slots (ty :: rest) [] = none :=
  rfl

/-- A variable lowers to the level `scope` names for it, and that level reads
the variable's value. -/
theorem place_var (slots : Slots) {source : Ctx} {ty : Ty} (bound : Var source ty) :
    ∀ (scope : List Nat)
      (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
      place slots source scope = some placed →
      read slots (scope.getD (varIndex bound) 0) ty =
        some (QuasiBorel.Hom.comp (lookup bound) placed) := by
  induction bound with
  | head =>
      intro scope placed found
      rcases scope with _ | ⟨level, scope⟩
      · rw [place_cons_nil] at found
        cases found
      · rw [place_cons] at found
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
        obtain ⟨head, reading, tail, _, rfl⟩ := found
        simp only [varIndex, List.getD_cons_zero, reading]
        rfl
  | tail bound induction =>
      intro scope placed found
      rcases scope with _ | ⟨level, scope⟩
      · rw [place_cons_nil] at found
        cases found
      · rw [place_cons] at found
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
        obtain ⟨head, _, tail, rest, rfl⟩ := found
        simp only [varIndex, List.getD_cons_succ, induction scope tail rest]
        rfl

/-! ### A run of value operations

A list of value operations moves the environment to the one its final slots
hold, by a morphism `extended`, and `drop` reads the environment before it
back. A level below `next` reads through `drop` as it read before. The final
slots are a witness rather than `extend slots next ops`, so that appending two
runs composes their witnesses with no rewriting of the types they index. -/

/-- A list of value operations from `slots` at `next` ends at `final`, moving
the environment by `extended`, which `drop` undoes. -/
def Extends (slots : Slots) (next : Nat) (ops : List Op) (final : Slots)
    (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
    (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))) : Prop :=
  (∀ {codomain : QuasiBorel.Space randomSource}
      (continuation : (after : Slots) → Nat →
        Option (QuasiBorel.Hom (environment (context after)) codomain)),
      opsValue slots next ops continuation =
        (continuation final (next + Op.levelsOf ops)).map fun run =>
          QuasiBorel.Hom.comp run extended) ∧
    QuasiBorel.Hom.comp drop extended = QuasiBorel.Hom.identity _ ∧
    ∀ level < next, ∀ ty : Ty,
      read final level ty = (read slots level ty).map fun value => QuasiBorel.Hom.comp value drop

theorem Extends.nil (slots : Slots) (next : Nat) :
    Extends slots next [] slots (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.identity _) := by
  refine ⟨fun continuation => ?_, rfl, fun level _ ty => ?_⟩
  · rw [opsValue.eq_1, Op.levelsOf, Nat.add_zero]
    rcases continuation slots next with _ | run
    · rfl
    · rfl
  · rcases read slots level ty with _ | value
    · rfl
    · rfl

/-- One value operation that has a value extends the slots by its own. -/
theorem Extends.single (slots : Slots) (next : Nat) (op : Op)
    (value : QuasiBorel.Hom (environment (context slots)) (space op.result))
    (found : opValue slots next op = some value) :
    Extends slots next [op] (Slot.of next op :: slots)
      (QuasiBorel.Space.pair value (QuasiBorel.Hom.identity _)) (QuasiBorel.Space.second _ _) := by
  refine ⟨fun continuation => ?_, rfl, fun level below ty => ?_⟩
  · rw [opsValue.eq_2, found, Option.bind_some, opsValue.eq_1]
    simp only [Op.levelsOf, Nat.add_zero]
    rfl
  · exact read_cons_ne _ _ _ _ (by simp [Slot.of]; omega)

theorem Extends.append {slots middle final : Slots} {next middleNext : Nat} {ops rest : List Op}
    {first : QuasiBorel.Hom (environment (context slots)) (environment (context middle))}
    {firstDrop : QuasiBorel.Hom (environment (context middle)) (environment (context slots))}
    {second : QuasiBorel.Hom (environment (context middle)) (environment (context final))}
    {secondDrop : QuasiBorel.Hom (environment (context final)) (environment (context middle))}
    (head : Extends slots next ops middle first firstDrop)
    (tail : Extends middle middleNext rest final second secondDrop)
    (counter : middleNext = next + Op.levelsOf ops) :
    Extends slots next (ops ++ rest) final (QuasiBorel.Hom.comp second first)
      (QuasiBorel.Hom.comp firstDrop secondDrop) := by
  subst counter
  refine ⟨fun continuation => ?_, ?_, fun level below ty => ?_⟩
  · rw [opsValue_append, head.1, tail.1, Op.levelsOf_append, Nat.add_assoc]
    rcases continuation final (next + (Op.levelsOf ops + Op.levelsOf rest)) with _ | run
    · rfl
    · rfl
  · show QuasiBorel.Hom.comp firstDrop (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp secondDrop second)
      first) = _
    rw [tail.2.1]
    exact head.2.1
  · rw [tail.2.2 level (by omega) ty, head.2.2 level below ty]
    rcases read slots level ty with _ | value
    · rfl
    · rfl

/-! ### Reading through a frame -/

theorem hom_apply {domain codomain : QuasiBorel.Space randomSource}
    {left right : QuasiBorel.Hom domain codomain} (equal : left = right)
    (point : domain.Carrier) : left point = right point :=
  equal ▸ rfl

/-- The newest slot reads as the head of the environment. -/
theorem read_cons_self (slot : Slot) (slots : Slots) :
    read (slot :: slots) slot.level slot.ty = some (QuasiBorel.Space.first _ _) := by
  unfold read find
  rw [entry.eq_2, if_pos rfl]
  simp only [Option.bind_some, Option.map_some]
  rfl

/-- Placing the source context reads through any frame that keeps the levels
it names. -/
theorem place_frame {slots final : Slots} {next : Nat}
    (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
    (frame : ∀ level < next, ∀ ty : Ty,
      read final level ty = (read slots level ty).map fun value => QuasiBorel.Hom.comp value drop) :
    (source : Ctx) → (scope : List Nat) → (∀ level ∈ scope, level < next) →
    place final source scope =
      (place slots source scope).map fun placed => QuasiBorel.Hom.comp placed drop
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ty :: rest, level :: scope, below => by
      rw [place_cons, place_cons, frame level (below level (by simp)) ty,
        place_frame drop frame rest scope (fun other member => below other (by simp [member]))]
      rcases read slots level ty with _ | head
      · rfl
      · rcases place slots rest scope with _ | tail
        · rfl
        · rfl

/-- A placement names a level for every variable. -/
theorem place_long (slots : Slots) :
    (source : Ctx) → (scope : List Nat) →
    (placed : QuasiBorel.Hom (environment (context slots)) (environment source)) →
    place slots source scope = some placed → source.length ≤ scope.length
  | [], _, _, _ => by simp
  | _ :: _, [], _, found => by
      rw [place_cons_nil] at found
      cases found
  | ty :: rest, level :: scope, _, found => by
      rw [place_cons] at found
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨_, _, tail, rest', _⟩ := found
      simp only [List.length_cons, Nat.add_le_add_iff_right]
      exact place_long slots rest scope tail rest'

/-! ### What a lowering delivers

A value's operations extend the slots, and the level the lowering hands back
reads the value `interpret` gives, at the placed source environment. -/

section Deliver

variable {budget : Nat}

/-- What a lowerable code's operations deliver, at a law over its source
environment. Run from slots that place the source, they leave a result at the
level the lowering hands back, keep every level below the counter, and bind
the law at the placed environment into any continuation that reads the result
there. -/
def CodeLawful (budget : Nat) {source : Ctx} {grade : Grade} {ty : Ty}
    (code : Phrase source (.code grade ty))
    (law : QuasiBorel.Hom (environment source) (laws .sfin (space ty))) : Prop :=
  ∀ (scope : List Nat) (next : Nat) (slots : Slots)
    (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
    Lowerable code = true → place slots source scope = some placed →
    (∀ level ∈ scope, level < next) →
    ∃ (final : Slots)
      (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
      (result : QuasiBorel.Hom (environment (context final)) (space ty)),
      read final (emit budget code scope next).1 ty = some result ∧
      (∀ other < next, ∀ ty' : Ty,
        read final other ty' = (read slots other ty').map fun value =>
          QuasiBorel.Hom.comp value drop) ∧
      ∀ {codomain : QuasiBorel.Space randomSource}
        (continuation : (after : Slots) → Nat →
          Option (QuasiBorel.Hom (environment (context after)) (laws .sfin codomain)))
        (kernel : QuasiBorel.Hom (environment (ty :: context slots)) (laws .sfin codomain)),
        continuation final (emit budget code scope next).2.2 =
          some (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.pair result drop)) →
        opsLaw .sfin slots next (emit budget code scope next).2.1 continuation =
          some (Laws.bindContext .sfin (QuasiBorel.Hom.comp law placed)
            (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.swap _ _)))

/-- What one phrase's lowering delivers, indexed by its judgment. A lowered
code, which holds no loop, delivers its meaning read as an s-finite law. -/
def Lawful (budget : Nat) : {source : Ctx} → {judgment : Judgment} →
    Phrase source judgment → Prop
  | source, .val ty, value =>
      ∀ (interpretable : Interpretable value) (scope : List Nat) (next : Nat) (slots : Slots)
        (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
        value.lowered = true → place slots source scope = some placed →
        (∀ level ∈ scope, level < next) →
        ∃ (final : Slots)
          (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
          (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
          (result : QuasiBorel.Hom (environment (context final)) (space ty)),
          Extends slots next (emit budget value scope next).2.1 final extended drop ∧
          read final (emit budget value scope next).1 ty = some result ∧
          QuasiBorel.Hom.comp result extended =
            QuasiBorel.Hom.comp (interpret value interpretable) placed
  | source, .args types, args =>
      ∀ (interpretable : Interpretable args) (scope : List Nat) (next : Nat) (slots : Slots)
        (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
        args.lowered = true → place slots source scope = some placed →
        (∀ level ∈ scope, level < next) →
        ∃ (final : Slots)
          (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
          (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
          (result : QuasiBorel.Hom (environment (context final)) (environment types)),
          Extends slots next (emit budget args scope next).2.1 final extended drop ∧
          place final types (emit budget args scope next).1 = some result ∧
          QuasiBorel.Hom.comp result extended =
            QuasiBorel.Hom.comp (interpret args interpretable) placed ∧
          (emit budget args scope next).1.length = types.length
  | _, .code grade ty, code =>
      ∀ interpretable : Interpretable code, code.lowered = true →
        CodeLawful budget code
          (QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (interpret code interpretable))

theorem lawful_var {source : Ctx} {ty : Ty} (bound : Var source ty) :
    Lawful budget (Phrase.var bound) := by
  intro interpretable scope next slots placed _ found _
  exact ⟨slots, QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _,
    QuasiBorel.Hom.comp (lookup bound) placed, Extends.nil slots next,
    place_var slots bound scope placed found, rfl⟩

theorem lawful_unit {source : Ctx} : Lawful budget (Phrase.unit (context := source)) := by
  intro _ scope next slots placed _ _ _
  refine ⟨_, _, _, _,
    Extends.single slots next (.mk .unit [] .unit [] []) (QuasiBorel.Hom.constant _ _ ())
      (by rw [opValue.eq_def]; rfl),
    read_cons_self _ _, ?_⟩
  apply QuasiBorel.Hom.ext
  intro point
  rfl

/-! ### Steps of a lowering

A lowering emits its children one after another and then one operation that
reads their levels. `ReadsAt` says a level reads a meaning, `child` runs one
child after operations already run, `ReadsAt.lift` carries an earlier child's
level past a later one's operations, and `finish` adds the closing operation. -/

/-- A level reads `meaning` once the environment has moved by `extended`. -/
def ReadsAt {domain : QuasiBorel.Space randomSource} (final : Slots)
    (extended : QuasiBorel.Hom domain (environment (context final))) (level : Nat) (ty : Ty)
    (meaning : QuasiBorel.Hom domain (space ty)) : Prop :=
  ∃ result, read final level ty = some result ∧ QuasiBorel.Hom.comp result extended = meaning

theorem ReadsAt.lift {domain : QuasiBorel.Space randomSource} {middle final : Slots}
    {extended : QuasiBorel.Hom domain (environment (context middle))} {level next : Nat}
    {ty : Ty} {meaning : QuasiBorel.Hom domain (space ty)} {ops : List Op}
    {second : QuasiBorel.Hom (environment (context middle)) (environment (context final))}
    {secondDrop : QuasiBorel.Hom (environment (context final)) (environment (context middle))}
    (reads : ReadsAt middle extended level ty meaning)
    (run : Extends middle next ops final second secondDrop) (below : level < next) :
    ReadsAt final (QuasiBorel.Hom.comp second extended) level ty meaning := by
  obtain ⟨result, found, equal⟩ := reads
  refine ⟨QuasiBorel.Hom.comp result secondDrop, ?_, ?_⟩
  · rw [run.2.2 level below ty, found]
    rfl
  · rw [← equal]
    show QuasiBorel.Hom.comp result
      (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp secondDrop second) extended) = _
    rw [run.2.1]
    rfl

/-- Lower one value child after operations that moved `slots` to `middle`. The
child is placed at the levels `scope` names, which the earlier operations kept. -/
theorem child {source : Ctx} {ty : Ty} {value : Phrase source (.val ty)}
    (lawfulChild : Lawful budget value) (interpretable : Interpretable value)
    (lowered : value.lowered = true) {slots middle : Slots} {next middleNext : Nat}
    {scope : List Nat} {ops : List Op}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    {extended : QuasiBorel.Hom (environment (context slots)) (environment (context middle))}
    {drop : QuasiBorel.Hom (environment (context middle)) (environment (context slots))}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next)
    (run : Extends slots next ops middle extended drop)
    (counter : middleNext = next + Op.levelsOf ops) :
    ∃ (final : Slots)
      (second : QuasiBorel.Hom (environment (context middle)) (environment (context final)))
      (secondDrop : QuasiBorel.Hom (environment (context final)) (environment (context middle))),
      Extends middle middleNext (emit budget value scope middleNext).2.1 final second secondDrop ∧
      ReadsAt final (QuasiBorel.Hom.comp second extended) (emit budget value scope middleNext).1 ty
        (QuasiBorel.Hom.comp (interpret value interpretable) placed) ∧
      (emit budget value scope middleNext).2.2 =
        middleNext + Op.levelsOf (emit budget value scope middleNext).2.1 ∧
      Nat.lt (emit budget value scope middleNext).1 (emit budget value scope middleNext).2.2 := by
  have grown : ∀ level ∈ scope, level < middleNext := fun level member => by
    have := below level member
    omega
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  obtain ⟨final, second, secondDrop, result, runChild, reading, equal⟩ :=
    lawfulChild interpretable scope middleNext middle _ lowered placedMiddle grown
  have emitted := emit_lowerable_scoped (budget := budget) value scope middleNext
    (lowerable_of_lowered value lowered) (place_long middle source scope _ placedMiddle) grown
  refine ⟨final, second, secondDrop, runChild, ⟨result, reading, ?_⟩, emitted.2.1,
    emitted.2.2⟩
  show QuasiBorel.Hom.comp (QuasiBorel.Hom.comp result second) extended = _
  rw [equal]
  show QuasiBorel.Hom.comp (interpret value interpretable)
    (QuasiBorel.Hom.comp placed (QuasiBorel.Hom.comp drop extended)) = _
  rw [run.2.1]
  rfl

/-- The first child of a lowering, run from the start. -/
theorem first_child {source : Ctx} {ty : Ty} {value : Phrase source (.val ty)}
    (lawfulChild : Lawful budget value) (interpretable : Interpretable value)
    (lowered : value.lowered = true) {slots : Slots} {next : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next) :
    ∃ (final : Slots)
      (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
      (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))),
      Extends slots next (emit budget value scope next).2.1 final extended drop ∧
      ReadsAt final extended (emit budget value scope next).1 ty
        (QuasiBorel.Hom.comp (interpret value interpretable) placed) ∧
      (emit budget value scope next).2.2 = next + Op.levelsOf (emit budget value scope next).2.1 ∧
      Nat.lt (emit budget value scope next).1 (emit budget value scope next).2.2 :=
  child lawfulChild interpretable lowered found below (Extends.nil slots next)
    (by simp [Op.levelsOf]) (middleNext := next)

/-- The operation that closes a lowering: its value, read off the levels its
children left, is the meaning sought. -/
theorem finish {slots final : Slots} {next : Nat} {ops : List Op}
    {extended : QuasiBorel.Hom (environment (context slots)) (environment (context final))}
    {drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))}
    (run : Extends slots next ops final extended drop) (level : Nat)
    (counter : level = next + Op.levelsOf ops) (op : Op)
    (value : QuasiBorel.Hom (environment (context final)) (space op.result))
    (found : opValue final level op = some value)
    {meaning : QuasiBorel.Hom (environment (context slots)) (space op.result)}
    (equal : QuasiBorel.Hom.comp value extended = meaning) :
    ∃ (final' : Slots)
      (extended' : QuasiBorel.Hom (environment (context slots)) (environment (context final')))
      (drop' : QuasiBorel.Hom (environment (context final')) (environment (context slots)))
      (result : QuasiBorel.Hom (environment (context final')) (space op.result)),
      Extends slots next (ops ++ [op]) final' extended' drop' ∧
      read final' level op.result = some result ∧
      QuasiBorel.Hom.comp result extended' = meaning := by
  subst counter
  exact ⟨_, _, _, _, Extends.append run (Extends.single _ _ op value found) rfl,
    read_cons_self _ _, equal⟩

/-- Post-composition carries a reading's meaning. -/
theorem comp_meaning {domain middle codomain target : QuasiBorel.Space randomSource}
    (after : QuasiBorel.Hom codomain target) {value : QuasiBorel.Hom middle codomain}
    {extended : QuasiBorel.Hom domain middle} {meaning : QuasiBorel.Hom domain codomain}
    (equal : QuasiBorel.Hom.comp value extended = meaning) :
    QuasiBorel.Hom.comp (QuasiBorel.Hom.comp after value) extended =
      QuasiBorel.Hom.comp after meaning := by
  rw [← equal]
  rfl

/-- Pairing carries two readings' meanings. -/
theorem pair_meaning {domain middle left right : QuasiBorel.Space randomSource}
    {first : QuasiBorel.Hom middle left} {second : QuasiBorel.Hom middle right}
    {extended : QuasiBorel.Hom domain middle} {firstMeaning : QuasiBorel.Hom domain left}
    {secondMeaning : QuasiBorel.Hom domain right}
    (firstEqual : QuasiBorel.Hom.comp first extended = firstMeaning)
    (secondEqual : QuasiBorel.Hom.comp second extended = secondMeaning) :
    QuasiBorel.Hom.comp (QuasiBorel.Space.pair first second) extended =
      QuasiBorel.Space.pair firstMeaning secondMeaning := by
  rw [← firstEqual, ← secondEqual]
  rfl

/-- A level the slots read at a type is that type's newest slot. -/
theorem entry_of_read {slots : Slots} {level : Nat} {ty : Ty}
    {result : QuasiBorel.Hom (environment (context slots)) (space ty)}
    (found : read slots level ty = some result) :
    ∃ bound, entry slots level = some ⟨ty, bound⟩ := by
  rcases reading : entry slots level with _ | ⟨stored, bound⟩
  · unfold read find at found
    rw [reading] at found
    simp at found
  · unfold read find at found
    rw [reading] at found
    by_cases same : stored = ty
    · subst same
      exact ⟨bound, rfl⟩
    · simp [same] at found

theorem binaryOf_binary {left right result : Ty} (op : BinaryOp left right result) :
    binaryOf (Mnemonic.binary op) left right result = some op := by
  cases op <;> rfl

theorem unaryOf_unary {operand result : Ty} (op : UnaryOp operand result) :
    unaryOf (Mnemonic.unary op) operand result = some op := by
  cases op <;> rfl

theorem binaryLaw_read {slots : Slots} {left right result : Ty} (op : BinaryOp left right result)
    {leftLevel rightLevel : Nat}
    {first : QuasiBorel.Hom (environment (context slots)) (space left)}
    {second : QuasiBorel.Hom (environment (context slots)) (space right)}
    (leftRead : read slots leftLevel left = some first)
    (rightRead : read slots rightLevel right = some second) :
    binaryLaw slots (Mnemonic.binary op) leftLevel rightLevel result =
      some (QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair first second)) := by
  obtain ⟨_, leftEntry⟩ := entry_of_read leftRead
  obtain ⟨_, rightEntry⟩ := entry_of_read rightRead
  unfold binaryLaw
  simp only [leftEntry, rightEntry, Option.bind_some, binaryOf_binary, leftRead, rightRead,
    Option.map_some]

theorem unaryLaw_read {slots : Slots} {operand result : Ty} (op : UnaryOp operand result)
    {level : Nat} {value : QuasiBorel.Hom (environment (context slots)) (space operand)}
    (found : read slots level operand = some value) :
    unaryLaw slots (Mnemonic.unary op) level result =
      some (QuasiBorel.Hom.comp (unaryValue op) value) := by
  obtain ⟨_, reading⟩ := entry_of_read found
  unfold unaryLaw
  simp only [reading, Option.bind_some, unaryOf_unary, found, Option.map_some]

/-- A scalar operation has no region, so its value is its pure value. -/
theorem opValue_unary {operand result : Ty} (op : UnaryOp operand result) (slots : Slots)
    (next : Nat) (operands : List Nat) (attributes : List (String × Attr)) :
    opValue slots next (.mk (Mnemonic.unary op) operands result attributes []) =
      pureValue slots (Mnemonic.unary op) operands result attributes [] := by
  cases op <;> (rw [opValue.eq_def]; try rfl)

theorem opValue_binary {left right result : Ty} (op : BinaryOp left right result) (slots : Slots)
    (next : Nat) (operands : List Nat) (attributes : List (String × Attr)) :
    opValue slots next (.mk (Mnemonic.binary op) operands result attributes []) =
      pureValue slots (Mnemonic.binary op) operands result attributes [] := by
  cases op <;> (rw [opValue.eq_def]; try rfl)

theorem pureValue_unary {slots : Slots} {operand result : Ty} (op : UnaryOp operand result)
    {level : Nat} {value : QuasiBorel.Hom (environment (context slots)) (space operand)}
    (found : read slots level operand = some value) :
    pureValue slots (Mnemonic.unary op) [level] result [] [] =
      some (QuasiBorel.Hom.comp (unaryValue op) value) := by
  have law := unaryLaw_read (result := result) op found
  cases op <;> exact law

theorem pureValue_binary {slots : Slots} {left right result : Ty} (op : BinaryOp left right result)
    {leftLevel rightLevel : Nat}
    {first : QuasiBorel.Hom (environment (context slots)) (space left)}
    {second : QuasiBorel.Hom (environment (context slots)) (space right)}
    (leftRead : read slots leftLevel left = some first)
    (rightRead : read slots rightLevel right = some second) :
    pureValue slots (Mnemonic.binary op) [leftLevel, rightLevel] result [] [] =
      some (QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair first second)) := by
  have law := binaryLaw_read op leftRead rightRead
  obtain ⟨_, leftEntry⟩ := entry_of_read leftRead
  cases op <;> first
    | exact law
    | (show ((entry slots leftLevel).bind fun found => _) = _
       rw [leftEntry, Option.bind_some]
       exact law)

/-! ### Constructors -/

theorem lawful_pair {source : Ctx} {left right : Ty} (first : Phrase source (.val left))
    (second : Phrase source (.val right)) (firstIH : Lawful budget first)
    (secondIH : Lawful budget second) : Lawful budget (Phrase.pair first second) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (emit budget second scope (emit budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk .pair [(emit budget first scope next).1,
      (emit budget second scope (emit budget first scope next).2.2).1] (.product left right) [] [])
    (QuasiBorel.Space.pair firstValue secondValue)
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, firstRead, secondRead, Option.bind_some, Option.map_some] <;> rfl)
    (pair_meaning firstEqual secondEqual)

/-- A constant lowers to one operation whose value is that constant. -/
theorem lawful_constant {source : Ctx} (op : Op) {value : Phrase source (.val op.result)}
    (point : (space op.result).Carrier)
    (emitted : ∀ scope next, emit budget value scope next = (next, [op], next + 1))
    (constant : ∀ (slots : Slots) (next : Nat),
      opValue slots next op = some (QuasiBorel.Hom.constant _ _ point))
    (meaning : ∀ interpretable : Interpretable value,
      interpret value interpretable = QuasiBorel.Hom.constant _ _ point) :
    Lawful budget value := by
  intro interpretable scope next slots placed _ _ _
  rw [emitted, meaning interpretable]
  exact finish (Extends.nil slots next) next (by simp [Op.levelsOf]) op _ (constant slots next)
    rfl

theorem lawful_bool {source : Ctx} (value : Bool) :
    Lawful budget (Phrase.bool (context := source) value) :=
  lawful_constant (.mk .boolean [] .bool [("value", .bool value)] []) value
    (fun _ _ => rfl) (fun _ _ => by rw [opValue.eq_def]; rfl) (fun _ => rfl)

theorem lawful_atom {source : Ctx} (value : String) :
    Lawful budget (Phrase.atom (context := source) value) :=
  lawful_constant (.mk .atom [] .atom [("value", .string value)] []) value
    (fun _ _ => rfl) (fun _ _ => by rw [opValue.eq_def]; rfl) (fun _ => rfl)

theorem lawful_nat {source : Ctx} (value : Nat) :
    Lawful budget (Phrase.nat (context := source) value) :=
  lawful_constant (.mk .natural [] .nat [("value", .int (value : Int))] []) value
    (fun _ _ => rfl)
    (fun _ _ => by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue]
      simp [naturalOf, attribute?, Attr.int?] <;> rfl)
    (fun _ => rfl)

theorem lawful_real {source : Ctx} (value : Rat) :
    Lawful budget (Phrase.real (context := source) value) :=
  lawful_constant (.mk .real [] .real (rational value) []) (Semantics.base.realLiteral value)
    (fun _ _ => rfl)
    (fun _ _ => by
      rw [opValue.eq_def]
      show (rational? (rational value)).map _ = _
      rw [rational?_rational]
      rfl)
    (fun _ => rfl)

theorem lawful_inl {source : Ctx} {left right : Ty} (value : Phrase source (.val left))
    (valueIH : Lawful budget value) :
    Lawful budget (Phrase.inl (right := right) value) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered.2.2 found below
  exact finish run _ counter (.mk .inl [(emit budget value scope next).1] (.sum left right) [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.inl _ _) result)
    (by
      rw [opValue.eq_def]
      show (read final _ left).map _ = _
      rw [reading, Option.map_some] <;> rfl)
    (comp_meaning _ equal)

theorem lawful_inr {source : Ctx} {left right : Ty} (value : Phrase source (.val right))
    (valueIH : Lawful budget value) :
    Lawful budget (Phrase.inr (left := left) value) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered.2.2 found below
  exact finish run _ counter (.mk .inr [(emit budget value scope next).1] (.sum left right) [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.inr _ _) result)
    (by
      rw [opValue.eq_def]
      show (read final _ right).map _ = _
      rw [reading, Option.map_some] <;> rfl)
    (comp_meaning _ equal)

theorem lawful_unary {source : Ctx} {operand result : Ty} (op : UnaryOp operand result)
    (value : Phrase source (.val operand)) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.unary op value) := by
  intro interpretable scope next slots placed lowered found below
  obtain ⟨final, extended, drop, run, ⟨operandValue, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered found below
  exact finish run _ counter
    (.mk (Mnemonic.unary op) [(emit budget value scope next).1] result [] [])
    (QuasiBorel.Hom.comp (unaryValue op) operandValue)
    (by
      rw [opValue_unary]
      exact pureValue_unary op reading)
    (comp_meaning _ equal)

theorem lawful_binary {source : Ctx} {left right result : Ty} (op : BinaryOp left right result)
    (first : Phrase source (.val left)) (second : Phrase source (.val right))
    (firstIH : Lawful budget first) (secondIH : Lawful budget second) :
    Lawful budget (Phrase.binary op first second) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (emit budget second scope (emit budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk (Mnemonic.binary op) [(emit budget first scope next).1,
      (emit budget second scope (emit budget first scope next).2.2).1] result [] [])
    (QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue_binary]
      exact pureValue_binary op firstRead secondRead)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

/-- A choice carries its three readings' meanings. -/
theorem choose_meaning {domain middle : Ctx} {result : Ty}
    {flag : QuasiBorel.Hom (environment middle) (space .bool)}
    {first second : QuasiBorel.Hom (environment middle) (space result)}
    {extended : QuasiBorel.Hom (environment domain) (environment middle)}
    {flagMeaning : QuasiBorel.Hom (environment domain) (space .bool)}
    {firstMeaning secondMeaning : QuasiBorel.Hom (environment domain) (space result)}
    (flagEqual : QuasiBorel.Hom.comp flag extended = flagMeaning)
    (firstEqual : QuasiBorel.Hom.comp first extended = firstMeaning)
    (secondEqual : QuasiBorel.Hom.comp second extended = secondMeaning) :
    QuasiBorel.Hom.comp (choose flag first second) extended =
      choose flagMeaning firstMeaning secondMeaning := by
  rw [← flagEqual, ← firstEqual, ← secondEqual]
  rfl

theorem lawful_atomEq {source : Ctx} (first second : Phrase source (.val .atom))
    (firstIH : Lawful budget first) (secondIH : Lawful budget second) :
    Lawful budget (Phrase.atomEq first second) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (emit budget second scope (emit budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk .atomEq [(emit budget first scope next).1,
      (emit budget second scope (emit budget first scope next).2.2).1] .bool [] [])
    (QuasiBorel.Hom.comp atomEq (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, firstRead, secondRead, Option.bind_some, Option.map_some] <;> rfl)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

theorem lawful_projectFirst {source : Ctx} {left right : Ty}
    (value : Phrase source (.val (.product left right))) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.projectFirst value) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered.2.2 found below
  obtain ⟨_, entryFound⟩ := entry_of_read reading
  exact finish run _ counter (.mk .first [(emit budget value scope next).1] left [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) result)
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, Option.bind_some, reading, Option.map_some] <;> rfl)
    (comp_meaning _ equal)

theorem lawful_projectSecond {source : Ctx} {left right : Ty}
    (value : Phrase source (.val (.product left right))) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.projectSecond value) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered.2.2 found below
  obtain ⟨_, entryFound⟩ := entry_of_read reading
  exact finish run _ counter (.mk .second [(emit budget value scope next).1] right [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) result)
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, Option.bind_some, reading, Option.map_some] <;> rfl)
    (comp_meaning _ equal)

theorem lawful_app {source : Ctx} {argument result : Ty}
    (function : Phrase source (.val (.arrow argument result)))
    (input : Phrase source (.val argument))
    (functionIH : Lawful budget function) (inputIH : Lawful budget input) :
    Lawful budget (Phrase.app function input) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child functionIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child inputIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, entryFound⟩ := entry_of_read firstRead
  exact finish (Extends.append run runSecond counter)
    (emit budget input scope (emit budget function scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk .app [(emit budget function scope next).1,
      (emit budget input scope (emit budget function scope next).2.2).1] result [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
      (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, firstRead, secondRead, Option.bind_some,
        Option.map_some] <;> rfl)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

theorem lawful_ite {source : Ctx} {result : Ty} (condition : Phrase source (.val .bool))
    (onTrue onFalse : Phrase source (.val result)) (conditionIH : Lawful budget condition)
    (trueIH : Lawful budget onTrue) (falseIH : Lawful budget onFalse) :
    Lawful budget (Phrase.ite condition onTrue onFalse) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨first, firstExtended, firstDrop, firstRun, conditionReads, firstCounter,
      conditionBelow⟩ :=
    first_child conditionIH interpretable.1 lowered.1 found below
  obtain ⟨second, secondExtended, secondDrop, secondRun, trueReads, secondCounter, trueBelow⟩ :=
    child trueIH interpretable.2.1 lowered.2.1 found below firstRun firstCounter
  have bothRun := Extends.append firstRun secondRun firstCounter
  have bothCounter : (emit budget onTrue scope (emit budget condition scope next).2.2).2.2 =
      next + Op.levelsOf ((emit budget condition scope next).2.1 ++
        (emit budget onTrue scope (emit budget condition scope next).2.2).2.1) := by
    rw [secondCounter, firstCounter, Op.levelsOf_append]
    omega
  obtain ⟨final, thirdExtended, thirdDrop, thirdRun, ⟨falseValue, falseRead, falseEqual⟩,
      thirdCounter, _⟩ :=
    child falseIH interpretable.2.2 lowered.2.2 found below bothRun bothCounter
  obtain ⟨trueValue, trueRead, trueEqual⟩ := trueReads.lift thirdRun trueBelow
  obtain ⟨flagValue, flagRead, flagEqual⟩ :=
    (conditionReads.lift secondRun conditionBelow).lift thirdRun
      (Nat.lt_of_lt_of_le conditionBelow (by rw [secondCounter]; omega))
  exact finish (Extends.append bothRun thirdRun bothCounter)
    (emit budget onFalse scope
      (emit budget onTrue scope (emit budget condition scope next).2.2).2.2).2.2
    (by rw [thirdCounter, bothCounter]; simp only [Op.levelsOf_append]; omega)
    (.mk .select [(emit budget condition scope next).1,
      (emit budget onTrue scope (emit budget condition scope next).2.2).1,
      (emit budget onFalse scope
        (emit budget onTrue scope (emit budget condition scope next).2.2).2.2).1] result [] [])
    (choose flagValue trueValue falseValue)
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, flagRead, trueRead, falseRead, Option.bind_some,
        Option.map_some] <;> rfl)
    (choose_meaning flagEqual trueEqual falseEqual)

/-! ### Regions

A region binds its block argument at its first level, and the body's variables
are the argument and then the enclosing phrase's. -/

/-- The block argument reads as the head of the environment. -/
theorem read_head (next : Nat) (argument : Ty) (slots : Slots) :
    read (⟨next, argument, none⟩ :: slots) next argument = some (QuasiBorel.Space.first _ _) :=
  read_cons_self _ _

/-- The block argument's slot places the body's context: the argument first,
then the enclosing placement below it. -/
theorem place_bind (slots : Slots) (next : Nat) (argument : Ty) (source : Ctx)
    (scope : List Nat) (placed : QuasiBorel.Hom (environment (context slots)) (environment source))
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next) :
    place (⟨next, argument, none⟩ :: slots) (argument :: source) (next :: scope) =
      some (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _))) := by
  rw [place_cons, place_frame (slots := slots) (final := ⟨next, argument, none⟩ :: slots)
      (QuasiBorel.Space.second (space argument) (environment (context slots)))
      (fun level below ty => read_cons_ne _ _ _ _ (by show level ≠ next; omega))
      source scope below,
    found]
  simp only [read_head, Option.map_some] <;> rfl

/-- A lowered body's region reads, at its block argument, the body's meaning. -/
theorem regionValue_lawful {source : Ctx} {argument result : Ty}
    {body : Phrase (argument :: source) (.val result)} (bodyIH : Lawful budget body)
    (interpretable : Interpretable body) (lowered : body.lowered = true)
    {slots : Slots} {next start : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next)
    (counter : start = next + 1) :
    regionValue slots next
      (.mk (some argument) (emit budget body (next :: scope) start).2.1
        (emit budget body (next :: scope) start).1) argument result =
      some (QuasiBorel.Hom.comp (interpret body interpretable)
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))) := by
  subst counter
  have bodyBelow : ∀ level ∈ next :: scope, level < next + 1 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with same | member
    · omega
    · have := below level member
      omega
  obtain ⟨final, extended, drop, value, run, reading, equal⟩ :=
    bodyIH interpretable (next :: scope) (next + 1) _ _ lowered
      (place_bind slots next argument source scope placed found below) bodyBelow
  rw [regionValue.eq_1]
  show opsValue _ (next + 1) (emit budget body (next :: scope) (next + 1)).2.1 _ = _
  rw [run.1]
  show (read final (emit budget body (next :: scope) (next + 1)).1 result).map _ = _
  rw [reading, Option.map_some, equal] <;> rfl

theorem opValue_lam (slots : Slots) (next : Nat) (argument result : Ty)
    (attributes : List (String × Attr)) (ops : List Op) (level : Nat) :
    opValue slots next
        (.mk .lam [] (.arrow argument result) attributes [.mk (some argument) ops level]) =
      (regionValue slots (next + 1) (.mk (some argument) ops level) argument result).map
        abstractValue := by
  rw [opValue.eq_def]
  exact if_pos rfl

theorem opValue_tabulate (slots : Slots) (next : Nat) (shape : Shape) (element : Ty)
    (attributes : List (String × Attr)) (ops : List Op) (level : Nat) :
    opValue slots next
        (.mk .tabulate [] (.tensor shape element) attributes
          [.mk (some (.index shape)) ops level]) =
      (regionValue slots (next + 1) (.mk (some (.index shape)) ops level) (.index shape)
        element).map abstractValue := by
  rw [opValue.eq_def]
  exact if_pos rfl

/-- Abstraction commutes with a placement of the enclosing context. -/
theorem abstract_meaning {source target : Ctx} {argument result : Ty}
    (body : QuasiBorel.Hom (environment (argument :: source)) (space result))
    (placed : QuasiBorel.Hom (environment target) (environment source)) :
    abstractValue (QuasiBorel.Hom.comp body
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))) =
      QuasiBorel.Hom.comp (abstractValue body) placed :=
  rfl

theorem lawful_lam {source : Ctx} {argument result : Ty}
    (body : Phrase (argument :: source) (.val result)) (bodyIH : Lawful budget body) :
    Lawful budget (Phrase.lam body) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  have region := regionValue_lawful (start := next + 2) bodyIH interpretable lowered.2.2 found
    (next := next + 1) (fun level member => by have := below level member; omega) rfl
  exact finish (Extends.nil slots next) next (by simp [Op.levelsOf])
    (.mk .lam [] (.arrow argument result) []
      [.mk (some argument) (emit budget body ((next + 1) :: scope) (next + 2)).2.1
        (emit budget body ((next + 1) :: scope) (next + 2)).1])
    (abstractValue (QuasiBorel.Hom.comp (interpret body interpretable)
      (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))))
    (by rw [opValue_lam, region] <;> rfl)
    (abstract_meaning (interpret body interpretable) placed)

theorem lawful_tabulate {source : Ctx} {shape : Shape} {element : Ty}
    (body : Phrase (.index shape :: source) (.val element)) (bodyIH : Lawful budget body) :
    Lawful budget (Phrase.tabulate body) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered] at lowered
  have region := regionValue_lawful (start := next + 2) bodyIH interpretable lowered found
    (next := next + 1) (fun level member => by have := below level member; omega) rfl
  exact finish (Extends.nil slots next) next (by simp [Op.levelsOf])
    (.mk .tabulate [] (.tensor shape element) []
      [.mk (some (.index shape)) (emit budget body ((next + 1) :: scope) (next + 2)).2.1
        (emit budget body ((next + 1) :: scope) (next + 2)).1])
    (abstractValue (QuasiBorel.Hom.comp (interpret body interpretable)
      (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))))
    (by rw [opValue_tabulate, region] <;> rfl)
    (abstract_meaning (interpret body interpretable) placed)

theorem opValue_valueCase (slots : Slots) (next scrutinee : Nat) (result left right : Ty)
    (attributes : List (String × Attr)) (leftOps rightOps : List Op) (leftLevel rightLevel : Nat) :
    opValue slots next (.mk .valueCase [scrutinee] result attributes
        [.mk (some left) leftOps leftLevel, .mk (some right) rightOps rightLevel]) =
      (read slots scrutinee (.sum left right)).bind fun value =>
        (regionValue slots (next + 1) (.mk (some left) leftOps leftLevel) left result).bind
          fun first =>
            (regionValue slots (next + 1 + Region.levels (.mk (some left) leftOps leftLevel))
              (.mk (some right) rightOps rightLevel) right result).map fun second =>
                sumCases value first second := by
  rw [opValue.eq_def]
  try rfl

/-- Sum elimination after a placement: the alternatives read the enclosing
context through the placement, and the scrutinee's reading moves with it. -/
theorem sumCases_meaning {domain middle source : Ctx} {left right : Ty}
    {codomain : QuasiBorel.Space randomSource}
    {scrutinee : QuasiBorel.Hom (environment middle) (space (.sum left right))}
    (onLeft : QuasiBorel.Hom (environment (left :: source)) codomain)
    (onRight : QuasiBorel.Hom (environment (right :: source)) codomain)
    {extended : QuasiBorel.Hom (environment domain) (environment middle)}
    {drop : QuasiBorel.Hom (environment middle) (environment domain)}
    (placed : QuasiBorel.Hom (environment domain) (environment source))
    {meaning : QuasiBorel.Hom (environment source) (space (.sum left right))}
    (back : QuasiBorel.Hom.comp drop extended = QuasiBorel.Hom.identity _)
    (equal : QuasiBorel.Hom.comp scrutinee extended = QuasiBorel.Hom.comp meaning placed) :
    QuasiBorel.Hom.comp
        (sumCases scrutinee
          (QuasiBorel.Hom.comp onLeft (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _))))
          (QuasiBorel.Hom.comp onRight (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _)))))
        extended =
      QuasiBorel.Hom.comp (sumCases meaning onLeft onRight) placed := by
  apply QuasiBorel.Hom.ext
  intro point
  have scrutineeAt : scrutinee (extended point) = meaning (placed point) := hom_apply equal point
  have backAt : drop (extended point) = point := hom_apply back point
  show sumCases scrutinee _ _ (extended point) = sumCases meaning onLeft onRight (placed point)
  rw [sumCases_apply, sumCases_apply, scrutineeAt]
  cases meaning (placed point) with
  | inl value =>
      show onLeft (value, placed (drop (extended point))) = onLeft (value, placed point)
      rw [backAt]
  | inr value =>
      show onRight (value, placed (drop (extended point))) = onRight (value, placed point)
      rw [backAt]

theorem lawful_valueSumCases {source : Ctx} {left right result : Ty}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.val result))
    (onRight : Phrase (right :: source) (.val result))
    (scrutineeIH : Lawful budget scrutinee) (leftIH : Lawful budget onLeft)
    (rightIH : Lawful budget onRight) :
    Lawful budget (Phrase.valueSumCases scrutinee onLeft onRight) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, ⟨scrutineeValue, scrutineeRead, scrutineeEqual⟩,
      counter, _⟩ :=
    first_child scrutineeIH interpretable.1 lowered.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have long := place_long middle source scope _ placedMiddle
  have leftRegion := regionValue_lawful leftIH interpretable.2.1 lowered.2.1 placedMiddle
    (next := (emit budget scrutinee scope next).2.2 + 1)
    (start := (emit budget scrutinee scope next).2.2 + 2)
    (fun level member => by have := below level member; omega) rfl
  have leftEmitted := emit_lowerable_scoped (budget := budget) onLeft
    (((emit budget scrutinee scope next).2.2 + 1) :: scope)
    ((emit budget scrutinee scope next).2.2 + 2)
    (lowerable_of_lowered onLeft lowered.2.1) (by simp only [List.length_cons]; omega)
    (by
      intro level member
      simp only [List.mem_cons] at member
      rcases member with same | member
      · omega
      · have := below level member
        omega)
  have levelEq : (emit budget scrutinee scope next).2.2 + 1 +
      Region.levels (.mk (some left)
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.1
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).1) =
      (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2)).2.2 := by
    rw [leftEmitted.2.1]
    simp [Region.levels] <;> omega
  have rightRegion := regionValue_lawful rightIH interpretable.2.2 lowered.2.2 placedMiddle
    (next := (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
      ((emit budget scrutinee scope next).2.2 + 2)).2.2)
    (fun level member => by have := below level member; have := leftEmitted.growth; omega) rfl
  exact finish run _ counter
    (.mk .valueCase [(emit budget scrutinee scope next).1] result []
      [.mk (some left)
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.1
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).1,
       .mk (some right)
        (emit budget onRight
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)).2.1
        (emit budget onRight
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)).1])
    _
    (by
      simp only [opValue_valueCase, scrutineeRead, Option.bind_some, leftRegion, levelEq,
        rightRegion, Option.map_some] <;> rfl)
    (sumCases_meaning (interpret onLeft interpretable.2.1) (interpret onRight interpretable.2.2)
      placed run.2.1 scrutineeEqual)

theorem lawful_indexEq {source : Ctx} {shape : Shape}
    (first second : Phrase source (.val (.index shape)))
    (firstIH : Lawful budget first) (secondIH : Lawful budget second) :
    Lawful budget (Phrase.indexEq first second) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, entryFound⟩ := entry_of_read firstRead
  exact finish (Extends.append run runSecond counter)
    (emit budget second scope (emit budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk .indexEq [(emit budget first scope next).1,
      (emit budget second scope (emit budget first scope next).2.2).1] .bool [] [])
    (QuasiBorel.Hom.comp (indexEq shape) (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, firstRead, secondRead, Option.bind_some,
        Option.map_some] <;> rfl)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

theorem lawful_tensorIndex {source : Ctx} {shape : Shape} {element : Ty}
    (tensor : Phrase source (.val (.tensor shape element)))
    (index : Phrase source (.val (.index shape)))
    (tensorIH : Lawful budget tensor) (indexIH : Lawful budget index) :
    Lawful budget (Phrase.tensorIndex tensor index) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child tensorIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child indexIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, entryFound⟩ := entry_of_read firstRead
  exact finish (Extends.append run runSecond counter)
    (emit budget index scope (emit budget tensor scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk .tensorIndex [(emit budget tensor scope next).1,
      (emit budget index scope (emit budget tensor scope next).2.2).1] element [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
      (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, firstRead, secondRead, Option.bind_some,
        Option.map_some] <;> rfl)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

theorem lawful_listNil {source : Ctx} {element : Ty} :
    Lawful budget (Phrase.listNil (context := source) (element := element)) :=
  lawful_constant (.mk .listNil [] (.list element) [] []) ([] : List _)
    (fun _ _ => rfl) (fun _ _ => by rw [opValue.eq_def]; rfl) (fun _ => rfl)

theorem lawful_listCons {source : Ctx} {element : Ty} (head : Phrase source (.val element))
    (tail : Phrase source (.val (.list element))) (headIH : Lawful budget head)
    (tailIH : Lawful budget tail) :
    Lawful budget (Phrase.listCons head tail) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child headIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child tailIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (emit budget tail scope (emit budget head scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk .listCons [(emit budget head scope next).1,
      (emit budget tail scope (emit budget head scope next).2.2).1] (.list element) [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.listCons _)
      (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, firstRead, secondRead, Option.bind_some, Option.map_some] <;> rfl)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

theorem declared_same {domain : QuasiBorel.Space randomSource} {ty : Ty}
    (value : QuasiBorel.Hom domain (space ty)) : declared (target := ty) value = some value := by
  unfold declared
  rw [dif_pos rfl]

theorem lawful_listView {source : Ctx} {element : Ty} (value : Phrase source (.val (.list element)))
    (valueIH : Lawful budget value) :
    Lawful budget (Phrase.listView value) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered found below
  obtain ⟨_, entryFound⟩ := entry_of_read reading
  exact finish run _ counter
    (.mk .listView [(emit budget value scope next).1]
      (.sum .unit (.product element (.list element))) [] [])
    (QuasiBorel.Hom.comp
      (QuasiBorel.Space.sumMap (QuasiBorel.Hom.constant _ (space .unit) ())
        (QuasiBorel.Hom.identity _))
      (QuasiBorel.Hom.comp (QuasiBorel.Space.listView _) result))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, reading, Option.bind_some, declared_same] <;> rfl)
    (comp_meaning _ (comp_meaning _ equal))

theorem reduceLaw_read {slots : Slots} {shape : Shape} {element : Ty} (op : Reduction)
    (numeric : Numeric element) {level : Nat}
    {value : QuasiBorel.Hom (environment (context slots)) (space (.tensor shape element))}
    (found : read slots level (.tensor shape element) = some value) :
    reduceLaw slots op level element =
      some (QuasiBorel.Hom.comp (reduce shape op numeric) value) := by
  obtain ⟨_, reading⟩ := entry_of_read found
  cases numeric <;>
    (unfold reduceLaw
     simp only [reading, Option.bind_some, found, Option.map_some])

theorem opValue_reduction (op : Reduction) (slots : Slots) (next : Nat) (operands : List Nat)
    (result : Ty) (attributes : List (String × Attr)) :
    opValue slots next (.mk (Mnemonic.reduction op) operands result attributes []) =
      pureValue slots (Mnemonic.reduction op) operands result attributes [] := by
  cases op <;> (rw [opValue.eq_def]; try rfl)

theorem pureValue_reduction (op : Reduction) (slots : Slots) (level : Nat) (result : Ty) :
    pureValue slots (Mnemonic.reduction op) [level] result [] [] =
      reduceLaw slots op level result := by
  cases op <;> rfl

theorem lawful_reduce {source : Ctx} {shape : Shape} {element : Ty} (op : Reduction)
    (numeric : Numeric element) (tensor : Phrase source (.val (.tensor shape element)))
    (tensorIH : Lawful budget tensor) :
    Lawful budget (Phrase.reduce op numeric tensor) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child tensorIH interpretable lowered found below
  exact finish run _ counter
    (.mk (Mnemonic.reduction op) [(emit budget tensor scope next).1] element [] [])
    (QuasiBorel.Hom.comp (reduce shape op numeric) result)
    (by rw [opValue_reduction, pureValue_reduction, reduceLaw_read op numeric reading] <;> rfl)
    (comp_meaning _ equal)

theorem lawful_nnrat {source : Ctx} (value : NNRat) :
    Lawful budget (Phrase.nnrat (context := source) value) :=
  lawful_constant (.mk .nonnegative [] .nnreal (rational value.val) [])
    (Semantics.base.nnrealLiteral value) (fun _ _ => rfl)
    (fun _ _ => by
      rw [opValue.eq_def]
      show (rational? (rational value.val)).bind (fun number =>
        if nonnegative : 0 ≤ number then
          some (QuasiBorel.Hom.constant _ (space .nnreal)
            (Semantics.base.nnrealLiteral (NNRat.ofRat number nonnegative)))
        else none) = _
      simp only [rational?_rational, Option.bind_some, dif_pos value.nonnegative] <;> rfl)
    (fun _ => rfl)

theorem lawful_positive {source : Ctx} (value : PosRat) :
    Lawful budget (Phrase.positive (context := source) value) :=
  lawful_constant (.mk .positive [] .positive (rational value.val) [])
    (Semantics.base.positiveLiteral value) (fun _ _ => rfl)
    (fun _ _ => by
      rw [opValue.eq_def]
      show (rational? (rational value.val)).bind (fun number =>
        if positive : 0 < number then
          some (QuasiBorel.Hom.constant _ (space .positive)
            (Semantics.base.positiveLiteral ⟨number, positive⟩))
        else none) = _
      simp only [rational?_rational, Option.bind_some, dif_pos value.property] <;> rfl)
    (fun _ => rfl)

theorem lawful_interval {source : Ctx} (value : IntervalLiteral) :
    Lawful budget (Phrase.interval (context := source) value) :=
  lawful_constant (.mk .interval [] .unitInterval (rational value.value.val) [])
    (Semantics.base.intervalLiteral value) (fun _ _ => rfl)
    (fun _ _ => by
      rw [opValue.eq_def]
      show (rational? (rational value.value.val)).bind (fun number =>
        if nonnegative : 0 ≤ number then
          if atMostOne : number ≤ 1 then
            some (QuasiBorel.Hom.constant _ (space .unitInterval)
              (Semantics.base.intervalLiteral ⟨NNRat.ofRat number nonnegative, atMostOne⟩))
          else none
        else none) = _
      simp only [rational?_rational, Option.bind_some, dif_pos value.value.nonnegative,
        dif_pos value.at_most_one] <;> rfl)
    (fun _ => rfl)

theorem lawful_nullary {source : Ctx} {result : Ty} (op : NullaryOp result) :
    Lawful budget (Phrase.nullary (context := source) op) := by
  cases op
  intro _ scope next slots placed _ _ _
  have zero := Extends.single slots next (.mk .real [] .real (rational 0) [])
    (QuasiBorel.Hom.constant _ _ (Semantics.base.realLiteral 0))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, rational?_rational, Option.map_some] <;> rfl)
  exact finish zero (next + 1) (by simp [Op.levelsOf, Op.levels, Region.levelsOf])
    (.mk .realPi [next] .positive [] [])
    (QuasiBorel.Hom.constant _ _ (nullaryValue .positivePi))
    (by rw [opValue.eq_def]; rfl) rfl

/-- A fold reads its step, start and list through the environment, so it moves
with the environment. -/
theorem listFold_natural {domain middle : Ctx} {element result : Ty}
    (initial : QuasiBorel.Hom (environment middle) (space result))
    (step : QuasiBorel.Hom (environment middle) (space (.arrow element (.arrow result result))))
    (values : QuasiBorel.Hom (environment middle) (space (.list element)))
    (extended : QuasiBorel.Hom (environment domain) (environment middle)) :
    QuasiBorel.Hom.comp
        (QuasiBorel.Hom.comp
          (QuasiBorel.Space.listFold initial
            (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
          (QuasiBorel.Space.pair
            (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
              (QuasiBorel.Space.pair
                (QuasiBorel.Hom.comp step
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))
                (QuasiBorel.Space.first _ _)))
            (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)))))
          (QuasiBorel.Space.pair values (QuasiBorel.Hom.identity _)))
        extended =
      QuasiBorel.Hom.comp
        (QuasiBorel.Space.listFold (QuasiBorel.Hom.comp initial extended)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
          (QuasiBorel.Space.pair
            (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
              (QuasiBorel.Space.pair
                (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp step extended)
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))
                (QuasiBorel.Space.first _ _)))
            (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)))))
        (QuasiBorel.Space.pair (QuasiBorel.Hom.comp values extended)
          (QuasiBorel.Hom.identity _)) := by
  apply QuasiBorel.Hom.ext
  intro point
  show QuasiBorel.Space.listFold _ _ (values (extended point), extended point) =
    QuasiBorel.Space.listFold _ _ (values (extended point), point)
  refine (QuasiBorel.Space.listFold_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ (QuasiBorel.Space.listFold_apply _ _ _ _).symm
  rfl

theorem lawful_listFold {source : Ctx} {element result : Ty}
    (step : Phrase source (.val (.arrow element (.arrow result result))))
    (initial : Phrase source (.val result)) (values : Phrase source (.val (.list element)))
    (stepIH : Lawful budget step) (initialIH : Lawful budget initial)
    (valuesIH : Lawful budget values) :
    Lawful budget (Phrase.listFold step initial values) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨first, firstExtended, firstDrop, firstRun, stepReads, firstCounter, stepBelow⟩ :=
    first_child stepIH interpretable.1 lowered.1 found below
  obtain ⟨second, secondExtended, secondDrop, secondRun, initialReads, secondCounter,
      initialBelow⟩ :=
    child initialIH interpretable.2.1 lowered.2.1 found below firstRun firstCounter
  have bothRun := Extends.append firstRun secondRun firstCounter
  have bothCounter : (emit budget initial scope (emit budget step scope next).2.2).2.2 =
      next + Op.levelsOf ((emit budget step scope next).2.1 ++
        (emit budget initial scope (emit budget step scope next).2.2).2.1) := by
    rw [secondCounter, firstCounter, Op.levelsOf_append]
    omega
  obtain ⟨final, thirdExtended, thirdDrop, thirdRun, ⟨valuesValue, valuesRead, valuesEqual⟩,
      thirdCounter, _⟩ :=
    child valuesIH interpretable.2.2 lowered.2.2 found below bothRun bothCounter
  obtain ⟨initialValue, initialRead, initialEqual⟩ := initialReads.lift thirdRun initialBelow
  obtain ⟨stepValue, stepRead, stepEqual⟩ :=
    (stepReads.lift secondRun stepBelow).lift thirdRun
      (Nat.lt_of_lt_of_le stepBelow (by rw [secondCounter]; omega))
  obtain ⟨_, entryFound⟩ := entry_of_read valuesRead
  exact finish (Extends.append bothRun thirdRun bothCounter)
    (emit budget values scope
      (emit budget initial scope (emit budget step scope next).2.2).2.2).2.2
    (by rw [thirdCounter, bothCounter]; simp only [Op.levelsOf_append]; omega)
    (.mk .listFold [(emit budget step scope next).1,
      (emit budget initial scope (emit budget step scope next).2.2).1,
      (emit budget values scope
        (emit budget initial scope (emit budget step scope next).2.2).2.2).1] result [] [])
    (QuasiBorel.Hom.comp
      (QuasiBorel.Space.listFold initialValue
        (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
          (QuasiBorel.Space.pair
            (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
              (QuasiBorel.Space.pair
                (QuasiBorel.Hom.comp stepValue
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))
                (QuasiBorel.Space.first _ _)))
            (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)))))
      (QuasiBorel.Space.pair valuesValue (QuasiBorel.Hom.identity _)))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue, entryFound, stepRead, initialRead, valuesRead, Option.bind_some,
        Option.map_some] <;> rfl)
    (by
      refine (listFold_natural initialValue stepValue valuesValue _).trans ?_
      rw [stepEqual, initialEqual, valuesEqual]
      exact (listFold_natural (interpret initial interpretable.2.1) (interpret step interpretable.1)
        (interpret values interpretable.2.2) placed).symm)

/-! ### Index literals

An index literal writes its coordinates as naturals, one level each, and the
`index` after them reads those levels back as constants. -/

theorem natural_cons (slot : Slot) (slots : Slots) (level : Nat) :
    natural (slot :: slots) level =
      bif slot.level == level then slot.natural else natural slots level := by
  unfold natural
  rw [List.find?_cons]
  cases slot.level == level <;> rfl

theorem naturalOf_value (value : Nat) : naturalOf [("value", .int (value : Int))] = some value := by
  simp [naturalOf, attribute?, Attr.int?]

theorem opValue_naturalOp (slots : Slots) (next value : Nat) :
    opValue slots next (naturalOp value) = some (QuasiBorel.Hom.constant _ _ value) := by
  unfold naturalOp
  rw [opValue.eq_def]
  show pureValue _ _ _ _ _ _ = _
  simp only [pureValue, naturalOf_value, Option.map_some] <;> rfl

theorem levelsOf_naturals (coordinates : List Nat) :
    Op.levelsOf (coordinates.map naturalOp) = coordinates.length := by
  induction coordinates with
  | nil => rfl
  | cons coordinate rest induction =>
      show (naturalOp coordinate).levels + Op.levelsOf (rest.map naturalOp) = rest.length + 1
      rw [induction]
      show 1 + 0 + rest.length = rest.length + 1
      omega

/-- The naturals of an index literal, each at its own level. -/
theorem naturals_run (coordinates : List Nat) :
    ∀ (slots : Slots) (next : Nat),
      ∃ (final : Slots)
        (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
        (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))),
        Extends slots next (coordinates.map naturalOp) final extended drop ∧
        (∀ k, k < coordinates.length → natural final (next + k) = coordinates[k]?) ∧
        (∀ level, level < next → natural final level = natural slots level) := by
  induction coordinates with
  | nil =>
      intro slots next
      exact ⟨slots, _, _, Extends.nil slots next, fun k below => absurd below (Nat.not_lt_zero k),
        fun _ _ => rfl⟩
  | cons coordinate rest induction =>
      intro slots next
      obtain ⟨final, extended, drop, run, written, kept⟩ :=
        induction (Slot.of next (naturalOp coordinate) :: slots) (next + 1)
      refine ⟨final, _, _,
        Extends.append (Extends.single slots next (naturalOp coordinate) _
          (opValue_naturalOp slots next coordinate)) run rfl, ?_, ?_⟩
      · intro k below
        cases k with
        | zero =>
            rw [Nat.add_zero, kept next (Nat.lt_succ_self next), natural_cons]
            show (bif next == next then naturalOf [("value", .int (coordinate : Int))]
              else natural slots next) = some coordinate
            rw [beq_self_eq_true]
            exact naturalOf_value coordinate
        | succ k =>
            rw [show next + (k + 1) = next + 1 + k by omega]
            exact written k (by simp only [List.length_cons] at below; omega)
      · intro level below
        rw [kept level (by omega), natural_cons]
        show (bif next == level then _ else natural slots level) = _
        rw [show (next == level) = false from
          Bool.eq_false_iff.mpr fun same => by have := beq_iff_eq.mp same; omega]
        rfl

/-- An `index` over levels that hold an index's coordinates reads that index. -/
theorem indexPoint_range (slots : Slots) :
    (shape : Shape) → (value : Shape.Index shape) → (next : Nat) →
      (∀ k, k < shape.length →
        natural slots (next + k) = (indexCoordinates shape value)[k]?) →
      indexPoint slots (List.range' next shape.length) shape = some value
  | [], _, _, _ => rfl
  | extent :: rest, (coordinate, tail), next, written => by
      have head : natural slots next = some coordinate.val := written 0 (Nat.succ_pos _)
      have later := indexPoint_range slots rest tail (next + 1) fun k below => by
        have := written (k + 1) (by simp only [List.length_cons]; omega)
        rwa [show next + (k + 1) = next + 1 + k by omega] at this
      show ((natural slots next).bind fun found =>
        if below : found < extent then
          (indexPoint slots (List.range' (next + 1) rest.length) rest).map fun tail =>
            ((⟨found, below⟩ : Fin extent), tail)
        else none) = _
      simp only [head, Option.bind_some, dif_pos coordinate.isLt, later, Option.map_some] <;> rfl

theorem lawful_literalIndex {source : Ctx} (shape : Shape) (value : Shape.Index shape) :
    Lawful budget (Phrase.literal (context := source) (.index shape) value) := by
  intro _ scope next slots placed _ _ _
  obtain ⟨final, extended, drop, run, written, _⟩ :=
    naturals_run (indexCoordinates shape value) slots next
  have length := indexCoordinates_length shape value
  exact finish run (next + shape.length) (by rw [levelsOf_naturals, length])
    (.mk .index (List.range' next shape.length) (.index shape) [] [])
    (QuasiBorel.Hom.constant _ _ value)
    (by
      rw [opValue.eq_def]
      show (indexPoint final (List.range' next shape.length) shape).map _ = _
      rw [indexPoint_range final shape value next (fun k below => written k (by omega))] <;> rfl)
    rfl

/-! ### Tensor literals

Recursive entries read back through the same finite axes in the QBS reading. -/

theorem scalarPoint_scalarAttr {ty : Ty} : (kind : LiteralType ty) →
    (value : kind.Carrier) →
      scalarPoint ty (scalarAttr kind value) = some (literalPoint kind value)
  | .bool, _ => rfl
  | .nat, value => by simp [scalarPoint, scalarAttr, Attr.int?, literalPoint]
  | .real, value => by
      simp only [scalarPoint, scalarAttr, rational?_rationalAttr, Option.map_some] <;> rfl
  | .nnreal, value => by
      simp only [scalarPoint, scalarAttr, rational?_rationalAttr, Option.bind_some,
        dite_eq_left value.nonnegative] <;> rfl
  | .positive, value => by
      simp only [scalarPoint, scalarAttr, rational?_rationalAttr, Option.bind_some,
        dite_eq_left value.property] <;> rfl
  | .unitInterval, value => by
      simp only [scalarPoint, scalarAttr, rational?_rationalAttr, Option.bind_some,
        dite_eq_left value.value.nonnegative, dite_eq_left value.at_most_one] <;> rfl
  | .index shape, value => readCoordinates_indexCoordinates shape value
  | .product left right, value => by
      simp only [scalarPoint, scalarAttr, scalarPoint_scalarAttr left value.1,
        scalarPoint_scalarAttr right value.2, Option.bind_some, Option.map_some] <;> rfl
  | .tensor shape element, value => by
      obtain ⟨table, read, related⟩ := readTensorWith_attributes (scalarAttr element)
        (scalarPoint _) (fun stored value => stored = literalPoint element value)
        (fun value => ⟨literalPoint element value, scalarPoint_scalarAttr element value, rfl⟩)
        shape value
      have same : table = fun index => literalPoint element (value.apply index) := funext related
      simp only [scalarPoint, scalarAttr, read, Option.map_some, same] <;> rfl

/-- An axis whose QBS rows read reads as the tensor of those rows. -/
theorem tensorPoint_array {element : Ty} {extent : Nat} {rest : Shape} (items : List Attr)
    (rows : Fin extent → Shape.Index rest → (space element).Carrier)
    (length : items.length = extent)
    (read : ∀ coordinate : Fin extent,
      tensorPoint element rest (items[coordinate.val]'(length ▸ coordinate.isLt)) =
        some (rows coordinate)) :
    tensorPoint element (extent :: rest) (.array items) =
      some fun index => rows index.1 index.2 :=
  readTensorWith_array (scalarPoint element) items rows length read

/-- Tensor readback returns every literal entry's QBS point. -/
theorem tensorPoint_entries {ty : Ty} (kind : LiteralType ty) (shape : Shape)
    (value : Shape.Curried shape kind.Carrier) :
    tensorPoint ty shape (tensorEntries kind shape value) =
      some fun index => literalPoint kind (value.apply index) := by
  obtain ⟨table, read, related⟩ := readTensorWith_attributes (scalarAttr kind)
    (scalarPoint ty) (fun stored value => stored = literalPoint kind value)
    (fun value => ⟨literalPoint kind value, scalarPoint_scalarAttr kind value, rfl⟩) shape value
  exact read.trans (congrArg some (funext related))

theorem attribute?_single (name : String) (value : Attr) :
    attribute? [(name, value)] name = some value := by
  simp [attribute?]

theorem lawful_literalTensor {source : Ctx} (shape : Shape) {element : Ty}
    (kind : LiteralType element) (value : (LiteralType.tensor shape kind).Carrier) :
    Lawful budget (Phrase.literal (context := source) (.tensor shape kind) value) := by
  intro _ scope next slots placed lowered _ _
  simp only [Phrase.lowered, LiteralForm.lowered, Bool.and_eq_true] at lowered
  exact finish (Extends.nil slots next) next (by simp [Op.levelsOf])
    (.mk .tensor [] (.tensor shape element) [("entries", tensorEntries kind shape value)] [])
    (QuasiBorel.Hom.constant _ _ (ofIndex fun index => literalPoint kind (value.apply index)))
    (by
      rw [opValue.eq_def]
      show ((attribute? [("entries", tensorEntries kind shape value)] "entries").bind
        (tensorPoint element shape)).map _ = _
      rw [attribute?_single, Option.bind_some, tensorPoint_entries kind shape value] <;>
        rfl)
    rfl

/-- Checked arithmetic composes the finite-index morphism with its two children. -/
theorem lawful_indexArith {source : Ctx} {n m : Nat} (op : IndexArith)
    (left : Phrase source (.val (.index [n]))) (right : Phrase source (.val (.index [m])))
    (leftIH : Lawful budget left) (rightIH : Lawful budget right) :
    Lawful budget (Phrase.indexArith op left right) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child leftIH interpretable.1 lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child rightIH interpretable.2 lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, firstEntry⟩ := entry_of_read firstRead
  obtain ⟨_, secondEntry⟩ := entry_of_read secondRead
  exact finish (Extends.append run runSecond counter)
    (emit budget right scope (emit budget left scope next).2.2).2.2
    (by rw [secondCounter, counter, Op.levelsOf_append]; omega)
    (.mk (Mnemonic.indexArith op) [(emit budget left scope next).1,
      (emit budget right scope (emit budget left scope next).2.2).1] (Checked n) [] [])
    (QuasiBorel.Hom.comp (indexArith op) (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      cases op <;>
        simp only [Mnemonic.indexArith, pureValue, indexLaw, firstEntry, secondEntry,
          firstRead, secondRead, Option.bind_some, declared_same, if_pos rfl] <;> rfl)
    (comp_meaning _ (pair_meaning firstEqual secondEqual))

/-! ### Arguments

Arguments lower one after another, and their levels place their values as an
environment does. -/

theorem lawful_argsNil {source : Ctx} :
    Lawful budget (Phrase.argsNil (context := source)) := by
  intro _ scope next slots placed _ _ _
  exact ⟨slots, _, _, QuasiBorel.Space.terminate _, Extends.nil slots next, rfl, rfl, rfl⟩

theorem lawful_argsCons {source : Ctx} {ty : Ty} {types : List Ty}
    (first : Phrase source (.val ty)) (rest : Phrase source (.args types))
    (firstIH : Lawful budget first) (restIH : Lawful budget rest) :
    Lawful budget (Phrase.argsCons first rest) := by
  intro interpretable scope next slots placed lowered found below
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH interpretable.1 lowered.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have grown : ∀ level ∈ scope, level < (emit budget first scope next).2.2 :=
    fun level member => by
    have := below level member
    omega
  obtain ⟨final, second, secondDrop, restValue, runRest, restPlace, restEqual, restLength⟩ :=
    restIH interpretable.2 scope _ middle _ lowered.2 placedMiddle grown
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runRest firstBelow
  have restMeaning : QuasiBorel.Hom.comp restValue (QuasiBorel.Hom.comp second extended) =
      QuasiBorel.Hom.comp (interpret rest interpretable.2) placed := by
    show QuasiBorel.Hom.comp (QuasiBorel.Hom.comp restValue second) extended = _
    rw [restEqual]
    show QuasiBorel.Hom.comp (interpret rest interpretable.2)
      (QuasiBorel.Hom.comp placed (QuasiBorel.Hom.comp drop extended)) = _
    rw [run.2.1]
    rfl
  refine ⟨final, _, _, QuasiBorel.Space.pair firstValue restValue,
    Extends.append run runRest counter, ?_, pair_meaning firstEqual restMeaning, ?_⟩
  · show place final (ty :: types) ((emit budget first scope next).1 ::
      (emit budget rest scope (emit budget first scope next).2.2).1) = _
    rw [place_cons, firstRead, Option.bind_some, restPlace] <;> rfl
  · show ((emit budget first scope next).1 ::
      (emit budget rest scope (emit budget first scope next).2.2).1).length = types.length + 1
    rw [List.length_cons, restLength]

/-! ### Code

Code lowers to operations whose laws bind one after another. A lowering of
code is lawful when the slots it leaves read its result, keep the levels below
it, and any continuation that reads only that result and the levels below binds
against the code's law read as an s-finite law. -/

/-- Code that closes on one operation with a law: the operations before it are
quiet and extend the slots, and the operation's law is the code's law. -/
theorem finishCode {slots final : Slots} {next : Nat} {ops : List Op}
    {extended : QuasiBorel.Hom (environment (context slots)) (environment (context final))}
    {drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))}
    (run : Extends slots next ops final extended drop) (quiet : ∀ op ∈ ops, Quiet op)
    (level : Nat) (counter : level = next + Op.levelsOf ops) (op : Op) (after : Nat)
    (afterEq : after = level + op.levels)
    (law : QuasiBorel.Hom (environment (context final)) (laws .sfin (space op.result)))
    (found : opLaw .sfin final level op = some law)
    {meaning : QuasiBorel.Hom (environment (context slots)) (laws .sfin (space op.result))}
    (equal : QuasiBorel.Hom.comp law extended = meaning) :
    ∃ (final' : Slots)
      (drop' : QuasiBorel.Hom (environment (context final')) (environment (context slots)))
      (result : QuasiBorel.Hom (environment (context final')) (space op.result)),
      read final' level op.result = some result ∧
      (∀ other < next, ∀ ty : Ty,
        read final' other ty = (read slots other ty).map fun value =>
          QuasiBorel.Hom.comp value drop') ∧
      ∀ {codomain : QuasiBorel.Space randomSource}
        (continuation : (after : Slots) → Nat →
          Option (QuasiBorel.Hom (environment (context after)) (laws .sfin codomain)))
        (kernel : QuasiBorel.Hom (environment (op.result :: context slots)) (laws .sfin codomain)),
        continuation final' after =
          some (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.pair result drop')) →
        opsLaw .sfin slots next (ops ++ [op]) continuation =
          some (Laws.bindContext .sfin meaning
            (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.swap _ _))) := by
  subst counter
  subst afterEq
  refine ⟨Slot.of (next + Op.levelsOf ops) op :: final,
    QuasiBorel.Hom.comp drop
      (QuasiBorel.Space.second (space op.result) (environment (context final))),
    QuasiBorel.Space.first _ _,
    read_cons_self _ _, fun other below ty => ?_, fun continuation kernel reads => ?_⟩
  · rw [read_cons_ne _ _ _ _ (by show other ≠ next + Op.levelsOf ops; omega),
      run.2.2 other below ty]
    rcases read slots other ty with _ | value
    · rfl
    · rfl
  · rw [opsLaw_append, opsLaw_quiet _ _ _ ops quiet, run.1]
    show (opsLaw .sfin final (next + Op.levelsOf ops) [op] continuation).map _ = _
    rw [opsLaw.eq_2, found, Option.bind_some, opsLaw.eq_1, reads]
    refine congrArg some ?_
    apply QuasiBorel.Hom.ext
    intro point
    have back : drop (extended point) = point := hom_apply run.2.1 point
    show Laws.bindContext .sfin law _ (extended point) = Laws.bindContext .sfin meaning _ point
    rw [Laws.bindContext_apply, Laws.bindContext_apply, ← equal]
    show Laws.bind .sfin (law (extended point)) _ = Laws.bind .sfin (law (extended point)) _
    congr 1
    apply QuasiBorel.Hom.ext
    intro value
    show kernel (value, drop (extended point)) = kernel (value, point)
    rw [back]

/-- A value read as a Dirac law at the s-finite grade is its probability-grade
Dirac law read as an s-finite law. -/
theorem unit_meaning {domain middle : QuasiBorel.Space randomSource} {ty : Ty}
    {value : QuasiBorel.Hom middle (space ty)} {extended : QuasiBorel.Hom domain middle}
    {meaning : QuasiBorel.Hom domain (space ty)}
    (equal : QuasiBorel.Hom.comp value extended = meaning) :
    QuasiBorel.Hom.comp (QuasiBorel.Hom.comp (Laws.unit .sfin (space ty)) value) extended =
      QuasiBorel.Hom.comp (Laws.embed .prob (space ty))
        (QuasiBorel.Hom.comp (Laws.unit .prob (space ty)) meaning) := by
  apply QuasiBorel.Hom.ext
  intro point
  have at_ : value (extended point) = meaning point := hom_apply equal point
  show Laws.unit .sfin (space ty) (value (extended point)) =
    Laws.embed .prob (space ty) (Laws.unit .prob (space ty) (meaning point))
  rw [Laws.embed_unit, at_]
  rfl

theorem lawful_ret {source : Ctx} {ty : Ty} (value : Phrase source (.val ty))
    (valueIH : Lawful budget value) :
    Lawful budget (Phrase.ret value) := by
  intro interpretable lowered scope next slots placed _ found below
  simp only [Phrase.lowered] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered found below
  exact finishCode run (emit_quiet (budget := budget) value scope next) _ counter
    (.mk .ret [(emit budget value scope next).1] ty [] []) _ rfl
    (QuasiBorel.Hom.comp (Laws.unit .sfin _) result)
    (by
      rw [opLaw_quiet .sfin _ _ _ (by simp [Quiet, Op.mnemonic]), opValue.eq_def]
      show (pureValue _ _ _ _ _ _).map _ = _
      simp only [pureValue]
      show Option.map _ (read final (emit budget value scope next).1 ty) = _
      rw [reading]
      try rfl)
    (unit_meaning equal)

theorem opValue_realFn (function : RealFunction) {slots : Slots} {next level : Nat}
    {value : QuasiBorel.Hom (environment (context slots)) (space .real)}
    (found : read slots level .real = some value) :
    opValue slots next (.mk (realMnemonic function) [level] .real [] []) =
      some (QuasiBorel.Hom.comp (realFunctionValue function) value) := by
  obtain ⟨_, entryFound⟩ := entry_of_read found
  cases function <;>
    (rw [opValue.eq_def]
     show pureValue _ _ _ _ _ _ = _
     simp only [pureValue, realMnemonic, unaryLaw, entryFound, Option.bind_some, unaryOf,
       realFunctionOf, found, declared_same] <;> rfl)

theorem lawful_realFn {source : Ctx} (function : RealFunction)
    (value : Phrase source (.val .real)) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.realFn function value) := by
  intro interpretable lowered scope next slots placed _ found below
  simp only [Phrase.lowered] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH interpretable lowered found below
  exact finishCode run (emit_quiet (budget := budget) value scope next) _ counter
    (.mk (realMnemonic function) [(emit budget value scope next).1] .real [] []) _ rfl
    (QuasiBorel.Hom.comp (Laws.unit .sfin _)
      (QuasiBorel.Hom.comp (realFunctionValue function) result))
    (by
      rw [opLaw_quiet .sfin _ _ _ (by cases function <;> simp [Quiet, Op.mnemonic, realMnemonic]),
        opValue_realFn function reading]
      rfl)
    (unit_meaning (comp_meaning _ equal))

/-- A primitive draws after its arguments: its law is the primitive's law at
the arguments' values, read as an s-finite law. -/
theorem lawful_prim {source : Ctx} (primitive : Prim)
    (arguments : Phrase source (.args primitive.parameters))
    (argumentsIH : Lawful budget arguments) :
    Lawful budget (Phrase.prim primitive arguments) := by
  intro interpretable lowered scope next slots placed _ found below
  simp only [Phrase.lowered] at lowered
  obtain ⟨final, extended, drop, argumentsValue, run, placeArguments, equal, length⟩ :=
    argumentsIH interpretable scope next slots placed lowered found below
  have emitted := emit_lowerable_scoped (budget := budget) arguments scope next
    (lowerable_of_lowered arguments lowered) (place_long slots source scope placed found) below
  have quiet := emit_quiet (budget := budget) arguments scope next
  cases primitive with
  | uniform =>
      have levelsEq : (emit budget arguments scope next).1 = [] :=
        List.eq_nil_of_length_eq_zero length
      exact finishCode run quiet _ emitted.2.1
        (.mk .uniform (emit budget arguments scope next).1 .unitInterval [] []) _ rfl
        (QuasiBorel.Hom.comp (Laws.widenLeft .prob .sfin _)
          (QuasiBorel.Hom.comp (primitiveValue .uniform) (QuasiBorel.Space.terminate _)))
        (by rw [levelsEq, opLaw.eq_def])
        rfl
  | categorical count nonzero positive =>
      obtain ⟨weights, levelsEq⟩ :
          ∃ weights, (emit budget arguments scope next).1 = [weights] := by
        rcases levels : (emit budget arguments scope next).1 with
          _ | ⟨weights, _ | ⟨other, rest⟩⟩
        · rw [levels] at length
          simp at length
        · exact ⟨weights, rfl⟩
        · rw [levels] at length
          simp at length
      rw [levelsEq, place_cons] at placeArguments
      obtain ⟨table, tableRead, argumentsEq⟩ :
          ∃ table, read final weights (.tensor [count] .nnreal) = some table ∧
            argumentsValue = QuasiBorel.Space.pair table (QuasiBorel.Space.terminate _) := by
        rcases tableRead : read final weights (.tensor [count] .nnreal) with _ | table
        · rw [tableRead] at placeArguments
          cases placeArguments
        · rw [tableRead] at placeArguments
          exact ⟨table, rfl, (Option.some.inj placeArguments).symm⟩
      subst argumentsEq
      exact finishCode run quiet _ emitted.2.1
        (.mk .categorical (emit budget arguments scope next).1 (.index [count])
          (categoricalAttributes positive) []) _ rfl
        (QuasiBorel.Hom.comp (Laws.widenLeft .prob .sfin _)
          (QuasiBorel.Hom.comp (primitiveValue (.categorical count nonzero positive))
            (QuasiBorel.Space.pair table (QuasiBorel.Space.terminate _))))
        (by
          rw [levelsEq, opLaw.eq_def]
          exact (dif_pos nonzero.out).trans (by rw [tableRead]; rfl))
        (by
          show QuasiBorel.Hom.comp (Laws.embed .prob _)
            (QuasiBorel.Hom.comp (primitiveValue (.categorical count nonzero positive))
              (QuasiBorel.Hom.comp
                (QuasiBorel.Space.pair table (QuasiBorel.Space.terminate _)) extended)) = _
          rw [equal]
          rfl)

/-- The fused library call's law factors through its canonical uniform code. -/
@[trust_claim] theorem lawful_categorical_call {source : Ctx} {count : Nat} [NeZero count]
    (weights : Val source (.tensor [count] .nnreal)) (weightsIH : Lawful budget weights) :
    Lawful budget (Categorical.code count weights) := by
  intro interpretable lowered scope next slots placed _ found below
  have native : weights.lowered = true := (categorical_lowered weights).symm.trans lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child weightsIH interpretable.1 native found below
  simp only [emit_categorical_call]
  refine finishCode run (emit_quiet (budget := budget) weights scope next) _ counter
    (.mk .categorical [(emit budget weights scope next).1] (.index [count]) [] []) _ rfl
    (QuasiBorel.Hom.comp (Laws.widenLeft .prob .sfin _)
      (QuasiBorel.Hom.comp (categoricalValue count) result)) ?_ ?_
  · simp only [opLaw.eq_def]
    exact (dif_pos (NeZero.ne count)).trans (by rw [reading]; rfl)
  · apply QuasiBorel.Hom.ext
    intro input
    have atWeights := hom_apply equal input
    show Laws.embed .prob _ (categoricalValue count (result (extended input))) =
      Laws.embed .prob _ (interpret (Categorical.code count weights) interpretable (placed input))
    change result (extended input) = interpret weights interpretable.1 (placed input) at atWeights
    rw [Categorical.code_law]
    exact congrArg (fun value => Laws.embed .prob _ (categoricalValue count value)) atWeights

/-- A phrase the guard refuses holds vacuously. -/
theorem lawful_of_refused {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    (refused : phrase.lowered = false) : Lawful budget phrase := by
  cases judgment with
  | val ty =>
      intro _ _ _ _ _ lowered
      rw [refused] at lowered
      cases lowered
  | args types =>
      intro _ _ _ _ _ lowered
      rw [refused] at lowered
      cases lowered
  | code grade ty =>
      intro _ lowered
      rw [refused] at lowered
      cases lowered

/-- A delivery at one law is a delivery at an equal one. -/
theorem CodeLawful.of_eq {source : Ctx} {grade : Grade} {ty : Ty}
    {code : Phrase source (.code grade ty)}
    {law law' : QuasiBorel.Hom (environment source) (laws .sfin (space ty))}
    (lawful : CodeLawful budget code law) (equal : law = law') : CodeLawful budget code law' :=
  equal ▸ lawful

/-- Binding a law at a placed environment, then a body that reads it and binds
the rest, is binding the law bound against the body, then the rest. -/
theorem bindContext_assoc {outer inner first result codomain : QuasiBorel.Space randomSource}
    (source : QuasiBorel.Hom inner (laws .sfin first))
    (body : QuasiBorel.Hom (QuasiBorel.Space.product first inner) (laws .sfin result))
    (placed : QuasiBorel.Hom outer inner)
    (kernel : QuasiBorel.Hom (QuasiBorel.Space.product result outer) (laws .sfin codomain)) :
    Laws.bindContext .sfin (QuasiBorel.Hom.comp source placed)
        (QuasiBorel.Hom.comp
          (Laws.bindContext .sfin
            (QuasiBorel.Hom.comp body
              (QuasiBorel.Space.pair (QuasiBorel.Space.first first outer)
                (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second first outer))))
            (QuasiBorel.Hom.comp
              (QuasiBorel.Hom.comp kernel
                (QuasiBorel.Space.pair
                  (QuasiBorel.Space.first result (QuasiBorel.Space.product first outer))
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second first outer)
                    (QuasiBorel.Space.second result (QuasiBorel.Space.product first outer)))))
              (QuasiBorel.Space.swap (QuasiBorel.Space.product first outer) result)))
          (QuasiBorel.Space.swap outer first)) =
      Laws.bindContext .sfin
        (QuasiBorel.Hom.comp
          (Laws.bindContext .sfin source
            (QuasiBorel.Hom.comp body (QuasiBorel.Space.swap inner first)))
          placed)
        (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.swap outer result)) := by
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply, Laws.bindContext_apply]
  show QuasiBorel.SFinite.bind (source (placed point)) _ =
    QuasiBorel.SFinite.bind
      (Laws.bindContext .sfin source
        (QuasiBorel.Hom.comp body (QuasiBorel.Space.swap inner first)) (placed point)) _
  rw [Laws.bindContext_apply]
  show _ = QuasiBorel.SFinite.bind (QuasiBorel.SFinite.bind (source (placed point)) _) _
  rw [QuasiBorel.SFinite.bind_assoc]
  congr 1
  apply QuasiBorel.Hom.ext
  intro value
  exact Laws.bindContext_apply .sfin
    (QuasiBorel.Hom.comp body
      (QuasiBorel.Space.pair (QuasiBorel.Space.first first outer)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second first outer))))
    (QuasiBorel.Hom.comp
      (QuasiBorel.Hom.comp kernel
        (QuasiBorel.Space.pair
          (QuasiBorel.Space.first result (QuasiBorel.Space.product first outer))
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second first outer)
            (QuasiBorel.Space.second result (QuasiBorel.Space.product first outer)))))
      (QuasiBorel.Space.swap (QuasiBorel.Space.product first outer) result))
    (value, point)

/-- Sequencing lowers the source and then the body, which reads the source's
result at the source's result level. Its law binds the source's law against the
body's, by the monad's associativity. -/
theorem codeLawful_bind {source : Ctx} {first result : Ty} {left right : Grade}
    (sourcePhrase : Phrase source (.code left first))
    (body : Phrase (first :: source) (.code right result))
    (miss : Categorical.call? (.bind sourcePhrase body) = none)
    {sourceMeaning : QuasiBorel.Hom (environment source) (laws .sfin (space first))}
    {bodyMeaning : QuasiBorel.Hom (environment (first :: source)) (laws .sfin (space result))}
    (sourceLawful : CodeLawful budget sourcePhrase sourceMeaning)
    (bodyLawful : CodeLawful budget body bodyMeaning) :
    CodeLawful budget (Phrase.bind sourcePhrase body)
      (Laws.bindContext .sfin sourceMeaning
        (QuasiBorel.Hom.comp bodyMeaning (QuasiBorel.Space.swap _ _))) := by
  intro scope next slots placed lowerable found below
  simp only [emit_bind_of_miss _ _ _ miss]
  simp only [Lowerable, Bool.and_eq_true] at lowerable
  obtain ⟨middle, sourceDrop, sourceResult, sourceRead, sourceFrame, sourceLaw⟩ :=
    sourceLawful scope next slots placed lowerable.1 found below
  have sourceEmitted := emit_lowerable_scoped (budget := budget) sourcePhrase scope next
    lowerable.1 (place_long slots source scope placed found) below
  have bodyPlaced : place middle (first :: source)
      ((emit budget sourcePhrase scope next).1 :: scope) =
      some (QuasiBorel.Space.pair sourceResult (QuasiBorel.Hom.comp placed sourceDrop)) := by
    rw [place_cons, place_frame sourceDrop sourceFrame source scope below, found]
    simp only [sourceRead, Option.bind_some, Option.map_some] <;> rfl
  have bodyBelow : ∀ level : Nat, level ∈ (emit budget sourcePhrase scope next).1 :: scope →
      level < (emit budget sourcePhrase scope next).2.2 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with same | member
    · rw [same]
      exact sourceEmitted.2.2
    · have := below level member
      have := sourceEmitted.growth
      omega
  obtain ⟨final, bodyDrop, bodyResult, bodyRead, bodyFrame, bodyLaw⟩ :=
    bodyLawful ((emit budget sourcePhrase scope next).1 :: scope)
      (emit budget sourcePhrase scope next).2.2 middle _ lowerable.2 bodyPlaced bodyBelow
  refine ⟨final, QuasiBorel.Hom.comp sourceDrop bodyDrop, bodyResult, bodyRead, ?_, ?_⟩
  · intro other otherBelow ty
    have := sourceEmitted.growth
    rw [bodyFrame other (by show other < (emit budget sourcePhrase scope next).2.2; omega) ty,
      sourceFrame other otherBelow ty]
    rcases read slots other ty with _ | value
    · rfl
    · rfl
  · intro codomain continuation kernel reads
    have bodyStep := bodyLaw continuation
      (QuasiBorel.Hom.comp kernel
        (QuasiBorel.Space.pair
          (QuasiBorel.Space.first (space result) (environment (context middle)))
          (QuasiBorel.Hom.comp sourceDrop
            (QuasiBorel.Space.second (space result) (environment (context middle))))))
      reads
    show opsLaw .sfin slots next ((emit budget sourcePhrase scope next).2.1 ++
      (emit budget body ((emit budget sourcePhrase scope next).1 :: scope)
        (emit budget sourcePhrase scope next).2.2).2.1) continuation = _
    rw [opsLaw_append, sourceLaw _
      (Laws.bindContext .sfin
        (QuasiBorel.Hom.comp bodyMeaning
          (QuasiBorel.Space.pair
            (QuasiBorel.Space.first (space first) (environment (context slots)))
            (QuasiBorel.Hom.comp placed
              (QuasiBorel.Space.second (space first) (environment (context slots))))))
        (QuasiBorel.Hom.comp
          (QuasiBorel.Hom.comp kernel
            (QuasiBorel.Space.pair
              (QuasiBorel.Space.first (space result)
                (QuasiBorel.Space.product (space first) (environment (context slots))))
              (QuasiBorel.Hom.comp
                (QuasiBorel.Space.second (space first) (environment (context slots)))
                (QuasiBorel.Space.second (space result)
                  (QuasiBorel.Space.product (space first) (environment (context slots)))))))
          (QuasiBorel.Space.swap _ _)))
      (bodyStep.trans (congrArg some (by
        apply QuasiBorel.Hom.ext
        intro point
        show Laws.bindContext .sfin _ _ point =
          Laws.bindContext (parameter := QuasiBorel.Space.product (space first)
            (environment (context slots))) .sfin _ _ (sourceResult point, sourceDrop point)
        rw [Laws.bindContext_apply, Laws.bindContext_apply]
        rfl)))]
    exact congrArg some (bindContext_assoc sourceMeaning bodyMeaning placed kernel)

/-- Sequencing's meaning, read as an s-finite law, binds the readings of its
source and body. -/
theorem embed_interpret_bind {source : Ctx} {first result : Ty} {left right : Grade}
    (sourcePhrase : Phrase source (.code left first))
    (body : Phrase (first :: source) (.code right result))
    (interpretable : Interpretable (Phrase.bind sourcePhrase body)) :
    Laws.bindContext .sfin
        (QuasiBorel.Hom.comp (Laws.embed left (space first))
          (interpret sourcePhrase interpretable.1))
        (QuasiBorel.Hom.comp
          (QuasiBorel.Hom.comp (Laws.embed right (space result)) (interpret body interpretable.2))
          (QuasiBorel.Space.swap _ _)) =
      QuasiBorel.Hom.comp (Laws.embed (Grade.join left right) (space result))
        (interpret (Phrase.bind sourcePhrase body) interpretable) := by
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact (interpret_bind_embed sourcePhrase body interpretable point).symm

theorem lawful_bind {source : Ctx} {first result : Ty} {left right : Grade}
    (sourcePhrase : Phrase source (.code left first))
    (body : Phrase (first :: source) (.code right result))
    (sourceIH : Lawful budget sourcePhrase) (bodyIH : Lawful budget body)
    (returnedIH : WithReturned (fun _ _ phrase => Lawful budget phrase) sourcePhrase) :
    Lawful budget (Phrase.bind sourcePhrase body) := by
  have ordinary (miss : Categorical.call? (.bind sourcePhrase body) = none) :
      Lawful budget (.bind sourcePhrase body) := by
    intro interpretable lowered
    simp only [Phrase.lowered, Bool.and_eq_true] at lowered
    exact (codeLawful_bind sourcePhrase body miss (sourceIH interpretable.1 lowered.1)
      (bodyIH interpretable.2 lowered.2)).of_eq
      (embed_interpret_bind sourcePhrase body interpretable)
  cases sourcePhrase with
  | ret weights =>
      cases found : Categorical.tail? body with
      | none => exact ordinary (by simp [Categorical.call?, found])
      | some tail =>
          obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
          obtain rfl := eq_of_heq same
          letI : NeZero count := nonzero
          exact lawful_categorical_call weights returnedIH
  | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))

/-- A code region has, at its block argument, the law its body delivers. -/
theorem regionLaw_lawful {source : Ctx} {argument result : Ty} {grade : Grade}
    {body : Phrase (argument :: source) (.code grade result)}
    {meaning : QuasiBorel.Hom (environment (argument :: source)) (laws .sfin (space result))}
    (bodyLawful : CodeLawful budget body meaning) (lowerable : Lowerable body = true)
    {slots : Slots} {next start : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next)
    (counter : start = next + 1) :
    regionLaw .sfin slots next
      (.mk (some argument) (emit budget body (next :: scope) start).2.1
        (emit budget body (next :: scope) start).1) argument result =
      some (QuasiBorel.Hom.comp meaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))) := by
  subst counter
  have bodyBelow : ∀ level ∈ next :: scope, level < next + 1 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with same | member
    · omega
    · have := below level member
      omega
  obtain ⟨final, drop, value, reading, _, law⟩ :=
    bodyLawful (next :: scope) (next + 1) _ _ lowerable
      (place_bind slots next argument source scope placed found below) bodyBelow
  rw [regionLaw.eq_1]
  show opsLaw .sfin _ (next + 1) (emit budget body (next :: scope) (next + 1)).2.1 _ = _
  rw [law _ (QuasiBorel.Hom.comp (Laws.unit .sfin (space result))
      (QuasiBorel.Space.first (space result)
        (environment (context (⟨next, argument, none⟩ :: slots)))))
    (by
      show (read final (emit budget body (next :: scope) (next + 1)).1 result).map _ = _
      rw [reading]
      rfl)]
  congr 1
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact Laws.bind_unit .sfin _

/-- Post-composition moves into both alternatives of a sum elimination. -/
theorem comp_sumCases {context : Ctx} {left right : Ty}
    {codomain target : QuasiBorel.Space randomSource}
    (after : QuasiBorel.Hom codomain target)
    (scrutinee : QuasiBorel.Hom (environment context) (space (.sum left right)))
    (onLeft : QuasiBorel.Hom (environment (left :: context)) codomain)
    (onRight : QuasiBorel.Hom (environment (right :: context)) codomain) :
    QuasiBorel.Hom.comp after (sumCases scrutinee onLeft onRight) =
      sumCases scrutinee (QuasiBorel.Hom.comp after onLeft)
        (QuasiBorel.Hom.comp after onRight) := by
  apply QuasiBorel.Hom.ext
  intro point
  show after (sumCases scrutinee onLeft onRight point) = _
  rw [sumCases_apply, sumCases_apply]
  cases scrutinee point
  · rfl
  · rfl

theorem opLaw_codeCase (slots : Slots) (next scrutinee : Nat) (result left right : Ty)
    (attributes : List (String × Attr)) (leftOps rightOps : List Op) (leftLevel rightLevel : Nat) :
    opLaw .sfin slots next (.mk .codeCase [scrutinee] result attributes
        [.mk (some left) leftOps leftLevel, .mk (some right) rightOps rightLevel]) =
      (read slots scrutinee (.sum left right)).bind fun value =>
        (regionLaw .sfin slots (next + 1) (.mk (some left) leftOps leftLevel) left result).bind
          fun first =>
            (regionLaw .sfin slots (next + 1 + Region.levels (.mk (some left) leftOps leftLevel))
              (.mk (some right) rightOps rightLevel) right result).map fun second =>
                sumCases value first second := by
  rw [opLaw.eq_def]
  try rfl

/-- A code case lowers its scrutinee, then one region per alternative. Its law
is the case over the alternatives' laws. -/
theorem codeLawful_sumCases {source : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (scrutineeIH : Lawful budget scrutinee) (interpretable : Interpretable scrutinee)
    {leftMeaning : QuasiBorel.Hom (environment (left :: source)) (laws .sfin (space result))}
    {rightMeaning : QuasiBorel.Hom (environment (right :: source)) (laws .sfin (space result))}
    (leftLawful : CodeLawful budget onLeft leftMeaning)
    (rightLawful : CodeLawful budget onRight rightMeaning) :
    CodeLawful budget (Phrase.sumCases scrutinee onLeft onRight)
      (sumCases (interpret scrutinee interpretable) leftMeaning rightMeaning) := by
  intro scope next slots placed lowerable found below
  simp only [Lowerable, Bool.and_eq_true] at lowerable
  obtain ⟨middle, extended, drop, run, ⟨scrutineeValue, scrutineeRead, scrutineeEqual⟩,
      counter, _⟩ :=
    first_child scrutineeIH interpretable lowerable.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have long := place_long middle source scope _ placedMiddle
  have leftRegion := regionLaw_lawful leftLawful lowerable.2.1 placedMiddle
    (next := (emit budget scrutinee scope next).2.2 + 1)
    (start := (emit budget scrutinee scope next).2.2 + 2)
    (fun level member => by have := below level member; omega) rfl
  have leftEmitted := emit_lowerable_scoped (budget := budget) onLeft
    (((emit budget scrutinee scope next).2.2 + 1) :: scope)
    ((emit budget scrutinee scope next).2.2 + 2)
    lowerable.2.1 (by simp only [List.length_cons]; omega)
    (by
      intro level member
      simp only [List.mem_cons] at member
      rcases member with same | member
      · omega
      · have := below level member
        omega)
  have levelEq : (emit budget scrutinee scope next).2.2 + 1 +
      Region.levels (.mk (some left)
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.1
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).1) =
      (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2)).2.2 := by
    rw [leftEmitted.2.1]
    simp [Region.levels] <;> omega
  have rightEmitted := emit_lowerable_scoped (budget := budget) onRight
    ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
      ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
    ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
      ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)
    lowerable.2.2 (by simp only [List.length_cons]; omega)
    (by
      intro level member
      simp only [List.mem_cons] at member
      have := leftEmitted.growth
      rcases member with same | member
      · omega
      · have := below level member
        omega)
  have rightRegion := regionLaw_lawful rightLawful lowerable.2.2 placedMiddle
    (next := (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
      ((emit budget scrutinee scope next).2.2 + 2)).2.2)
    (fun level member => by have := below level member; have := leftEmitted.growth; omega) rfl
  exact finishCode run (emit_quiet (budget := budget) scrutinee scope next) _ counter
    (.mk .codeCase [(emit budget scrutinee scope next).1] result []
      [.mk (some left)
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.1
        (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).1,
       .mk (some right)
        (emit budget onRight
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)).2.1
        (emit budget onRight
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
          ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
            ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)).1])
    (emit budget onRight
      ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
      ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)).2.2
    (by
      rw [rightEmitted.2.1, leftEmitted.2.1]
      simp [Op.levels, Region.levelsOf, Region.levels] <;> omega)
    (sumCases scrutineeValue
      (QuasiBorel.Hom.comp leftMeaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _))))
      (QuasiBorel.Hom.comp rightMeaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _)))))
    (by
      simp only [opLaw_codeCase, scrutineeRead, Option.bind_some, leftRegion, levelEq,
        rightRegion, Option.map_some] <;> rfl)
    (sumCases_meaning leftMeaning rightMeaning placed run.2.1 scrutineeEqual)

/-- A code case's meaning, read as an s-finite law, is the case over its
alternatives' readings. -/
theorem embed_interpret_sumCases {source : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (interpretable : Interpretable (Phrase.sumCases scrutinee onLeft onRight)) :
    sumCases (interpret scrutinee interpretable.1)
        (QuasiBorel.Hom.comp (Laws.embed grade (space result)) (interpret onLeft interpretable.2.1))
        (QuasiBorel.Hom.comp (Laws.embed grade (space result))
          (interpret onRight interpretable.2.2)) =
      QuasiBorel.Hom.comp (Laws.embed grade (space result))
        (interpret (Phrase.sumCases scrutinee onLeft onRight) interpretable) :=
  (comp_sumCases (Laws.embed grade (space result)) (interpret scrutinee interpretable.1)
    (interpret onLeft interpretable.2.1) (interpret onRight interpretable.2.2)).symm

theorem lawful_codeSumCases {source : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (scrutineeIH : Lawful budget scrutinee) (leftIH : Lawful budget onLeft)
    (rightIH : Lawful budget onRight) :
    Lawful budget (Phrase.sumCases scrutinee onLeft onRight) := by
  intro interpretable lowered
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  exact (codeLawful_sumCases scrutinee onLeft onRight scrutineeIH interpretable.1
    (leftIH interpretable.2.1 lowered.2.1) (rightIH interpretable.2.2 lowered.2.2)).of_eq
    (embed_interpret_sumCases scrutinee onLeft onRight interpretable)

theorem opLaw_vmap (slots : Slots) (next values : Nat) (shape : Shape) (element argument : Ty)
    (attributes : List (String × Attr)) (ops : List Op) (level : Nat) :
    opLaw .sfin slots next (.mk .vmap [values] (.tensor shape element) attributes
        [.mk (some argument) ops level]) =
      (read slots values (.tensor shape argument)).bind fun table =>
        (regionLaw .sfin slots (next + 1) (.mk (some argument) ops level) argument element).map
          fun body => vmapValue table body := by
  rw [opLaw.eq_def]
  try rfl

/-- A map lowers its tensor, then one region for its body. Its law is the
product of the body's laws over the tensor's entries. -/
theorem codeLawful_vmap {source : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result))
    (valuesIH : Lawful budget values) (interpretable : Interpretable values)
    {meaning : QuasiBorel.Hom (environment (argument :: source)) (laws .sfin (space result))}
    (bodyLawful : CodeLawful budget body meaning) :
    CodeLawful budget (Phrase.vmap values body)
      (vmapValue (interpret values interpretable) meaning) := by
  intro scope next slots placed lowerable found below
  simp only [Lowerable, Bool.and_eq_true] at lowerable
  obtain ⟨middle, extended, drop, run, ⟨table, tableRead, tableEqual⟩, counter, _⟩ :=
    first_child valuesIH interpretable lowerable.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have long := place_long middle source scope _ placedMiddle
  have bodyEmitted := emit_lowerable_scoped (budget := budget) body
    (((emit budget values scope next).2.2 + 1) :: scope) ((emit budget values scope next).2.2 + 2)
    lowerable.2 (by simp only [List.length_cons]; omega)
    (by
      intro level member
      simp only [List.mem_cons] at member
      rcases member with same | member
      · omega
      · have := below level member
        omega)
  have bodyRegion := regionLaw_lawful bodyLawful lowerable.2 placedMiddle
    (next := (emit budget values scope next).2.2 + 1)
    (start := (emit budget values scope next).2.2 + 2)
    (fun level member => by have := below level member; omega) rfl
  refine finishCode run (emit_quiet (budget := budget) values scope next) _ counter
    (.mk .vmap [(emit budget values scope next).1] (.tensor shape result) []
      [.mk (some argument)
        (emit budget body (((emit budget values scope next).2.2 + 1) :: scope)
          ((emit budget values scope next).2.2 + 2)).2.1
        (emit budget body (((emit budget values scope next).2.2 + 1) :: scope)
          ((emit budget values scope next).2.2 + 2)).1])
    (emit budget body (((emit budget values scope next).2.2 + 1) :: scope)
      ((emit budget values scope next).2.2 + 2)).2.2
    (by
      rw [bodyEmitted.2.1]
      simp [Op.levels, Region.levelsOf, Region.levels] <;> omega)
    (vmapValue table
      (QuasiBorel.Hom.comp meaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _)))))
    (by simp only [opLaw_vmap, tableRead, Option.bind_some, bodyRegion, Option.map_some] <;> rfl)
    ?_
  apply QuasiBorel.Hom.ext
  intro point
  have tablePoint : table (extended point) = interpret values interpretable (placed point) :=
    hom_apply tableEqual point
  have back : drop (extended point) = point := hom_apply run.2.1 point
  show vmapValue (grade := .sfin) table _ (extended point) =
    vmapValue (grade := .sfin) (interpret values interpretable) meaning (placed point)
  exact vmapValue_congr_at table (interpret values interpretable) _ meaning tablePoint
    fun entry => congrArg (fun environment => meaning (entry, placed environment)) back

/-- A map's meaning, read as an s-finite law, is the map over its body's
reading: reading commutes with the product and the tensor's assembly. -/
theorem embed_interpret_vmap {source : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result))
    (interpretable : Interpretable (Phrase.vmap values body)) :
    vmapValue (grade := .sfin) (interpret values interpretable.1)
        (QuasiBorel.Hom.comp (Laws.embed grade (space result)) (interpret body interpretable.2)) =
      QuasiBorel.Hom.comp (Laws.embed grade (space (.tensor shape result)))
        (interpret (Phrase.vmap values body) interpretable) := by
  apply QuasiBorel.Hom.ext
  intro point
  show vmapValue (grade := .sfin) (interpret values interpretable.1)
      (QuasiBorel.Hom.comp (Laws.embed grade (space result)) (interpret body interpretable.2))
      point =
    Laws.embed grade (space (.tensor shape result))
      (Laws.map grade (ofEntries shape result)
        (Laws.product grade shape
          (vmapFactor (interpret values interpretable.1) (interpret body interpretable.2)) point))
  rw [Laws.embed_map, Laws.embed_product]
  try rfl

theorem lawful_vmap {source : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result))
    (valuesIH : Lawful budget values) (bodyIH : Lawful budget body) :
    Lawful budget (Phrase.vmap values body) := by
  intro interpretable lowered
  simp only [Phrase.lowered, Bool.and_eq_true] at lowered
  exact (codeLawful_vmap values body valuesIH interpretable.1
    (bodyIH interpretable.2 lowered.2)).of_eq
    (embed_interpret_vmap values body interpretable)

theorem lawful {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    Lawful budget phrase := by
  induction phrase using Phrase.loop_induction with
  | var bound => exact lawful_var bound
  | unit => exact lawful_unit
  | pair first second firstIH secondIH => exact lawful_pair first second firstIH secondIH
  | bool value => exact lawful_bool value
  | atom value => exact lawful_atom value
  | nat value => exact lawful_nat value
  | real value => exact lawful_real value
  | inl value valueIH => exact lawful_inl value valueIH
  | inr value valueIH => exact lawful_inr value valueIH
  | unary op value valueIH => exact lawful_unary op value valueIH
  | binary op first second firstIH secondIH => exact lawful_binary op first second firstIH secondIH
  | atomEq first second firstIH secondIH => exact lawful_atomEq first second firstIH secondIH
  | projectFirst value valueIH => exact lawful_projectFirst value valueIH
  | projectSecond value valueIH => exact lawful_projectSecond value valueIH
  | app function input functionIH inputIH => exact lawful_app function input functionIH inputIH
  | ite condition onTrue onFalse conditionIH trueIH falseIH =>
      exact lawful_ite condition onTrue onFalse conditionIH trueIH falseIH
  | lam body bodyIH => exact lawful_lam body bodyIH
  | tabulate body bodyIH => exact lawful_tabulate body bodyIH
  | valueSumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH =>
      exact lawful_valueSumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH
  | indexEq first second firstIH secondIH => exact lawful_indexEq first second firstIH secondIH
  | tensorIndex tensor index tensorIH indexIH =>
      exact lawful_tensorIndex tensor index tensorIH indexIH
  | listNil => exact lawful_listNil
  | listCons head tail headIH tailIH => exact lawful_listCons head tail headIH tailIH
  | listView value valueIH => exact lawful_listView value valueIH
  | reduce op numeric tensor tensorIH => exact lawful_reduce op numeric tensor tensorIH
  | nnrat value => exact lawful_nnrat value
  | positive value => exact lawful_positive value
  | interval value => exact lawful_interval value
  | nullary op => exact lawful_nullary op
  | listFold step initial values stepIH initialIH valuesIH =>
      exact lawful_listFold step initial values stepIH initialIH valuesIH
  | literal form value =>
      cases form with
      | index shape => exact lawful_literalIndex shape value
      | tensor shape kind => exact lawful_literalTensor shape kind value
  | indexArith op left right leftIH rightIH => exact lawful_indexArith op left right leftIH rightIH
  | argsNil => exact lawful_argsNil
  | argsCons first rest firstIH restIH => exact lawful_argsCons first rest firstIH restIH
  | ret value valueIH => exact lawful_ret value valueIH
  | realFn function value valueIH => exact lawful_realFn function value valueIH
  | prim primitive arguments argumentsIH => exact lawful_prim primitive arguments argumentsIH
  | lift => exact lawful_of_refused _ rfl
  | score => exact lawful_of_refused _ rfl
  | normalize => exact lawful_of_refused _ rfl
  | superpose => exact lawful_of_refused _ rfl
  | mem => exact lawful_of_refused _ rfl
  | thunk => exact lawful_of_refused _ rfl
  | force => exact lawful_of_refused _ rfl
  | recur => exact lawful_of_refused _ rfl
  | bind sourcePhrase body sourceIH bodyIH returnedIH =>
      exact lawful_bind sourcePhrase body sourceIH bodyIH returnedIH
  | sumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH =>
      exact lawful_codeSumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH
  | vmap values body valuesIH bodyIH => exact lawful_vmap values body valuesIH bodyIH

/-! ### The module -/

/-- A closed code's operations, run from no slots at level one and ending in the
Dirac law of the level the lowering hands back, have the law the code delivers. -/
theorem opsLaw_closed {result : Ty} {code : ⊢ Prob result}
    {meaning : QuasiBorel.Hom (environment []) (laws .sfin (space result))}
    (lawful : CodeLawful budget code meaning) (lowerable : Lowerable code = true) :
    opsLaw .sfin [] 1 (emit budget code [] 1).2.1
        (fun final _ => (read final (emit budget code [] 1).1 result).map fun value =>
          QuasiBorel.Hom.comp (Laws.unit .sfin _) value) =
      some meaning := by
  obtain ⟨final, drop, value, reading, _, law⟩ :=
    lawful [] 1 [] (QuasiBorel.Space.terminate _) lowerable rfl (fun _ member => nomatch member)
  rw [law _ (QuasiBorel.Hom.comp (Laws.unit .sfin (space result))
      (QuasiBorel.Space.first (space result) (environment (context ([] : Slots)))))
    (by
      show (read final (emit budget code [] 1).1 result).map _ = _
      rw [reading]
      rfl)]
  congr 1
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact Laws.bind_unit .sfin _

end Deliver

/-- A lowered closed program's module has, as its law, the program's meaning
read as an s-finite law. Lowered code holds no loop, so no mass is lost. -/
@[trust_claim] theorem lowerModule_law {result : Ty} (code : ⊢ Prob result)
    (lowered : code.lowered = true) (interpretable : Interpretable code) :
    lowerModule code = some (moduleOf 0 code) ∧
      Module.law result (moduleOf 0 code) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (interpret code interpretable)) :=
  ⟨lowerModule_moduleOf code lowered,
    opsLaw_closed (lawful (budget := 0) code interpretable lowered)
      (lowerable_of_lowered code lowered)⟩

end RePPL.Choir.Law
