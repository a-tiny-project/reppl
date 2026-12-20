module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Choir.Law.Safety
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Choir.Lower.Quiet
public import RePPL.Choir.Lower.Wellformed
public import RePPL.Choir.Law.Fusion
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Sound

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open Probability Probability.Discrete

theorem opsValue_append {codomain : QuasiBorel.Space randomSource} :
    (slots : Slots) →
      (next : Nat) →
      (ops rest : List Dialect.Op) →
      (continuation : (final : Slots) →
        Nat →
        Option (QuasiBorel.Hom (environment (context final)) codomain)) →
      opsValue slots next (ops ++ rest) continuation = opsValue slots next ops fun final level =>
        opsValue final level rest continuation
  | slots, next, [], rest, continuation => by simp only [List.nil_append, opsValue.eq_1]
  | slots, next, op :: ops, rest, continuation => by
      simp only [List.cons_append, opsValue.eq_2, opsValue_append]

theorem opsLaw_append {codomain : QuasiBorel.Space randomSource} (grade : Grade) :
    (slots : Slots) →
      (next : Nat) →
      (ops rest : List Dialect.Op) →
      (continuation : (final : Slots) →
        Nat →
        Option (QuasiBorel.Hom (environment (context final)) (laws grade codomain))) →
      opsLaw grade slots next (ops ++ rest) continuation =
        opsLaw grade slots next ops fun final level => opsLaw grade final level rest continuation
  | slots, next, [], rest, continuation => by simp only [List.nil_append, opsLaw.eq_1]
  | slots, next, op :: ops, rest, continuation => by
      simp only [List.cons_append, opsLaw.eq_2, opsLaw_append]

theorem opLaw_quiet (grade : Grade) (slots : Slots) (next : Nat) (op : Dialect.Op)
    (quiet : Lower.Quiet op) :
    opLaw grade slots next op = (opValue slots next op).map fun value =>
      QuasiBorel.Hom.comp (Laws.unit grade _) value := by
  cases op with
  | mk mnemonic operands result attributes regions =>
      rw [opLaw.eq_def]
      dsimp only
      split <;> first | rfl | simp_all [Lower.Quiet, Dialect.Op.mnemonic]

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
    (slots : Slots) →
      (next : Nat) →
      (ops : List Dialect.Op) →
      (∀ op ∈ ops, Lower.Quiet op) →
      (continuation : (final : Slots) →
        Nat →
        Option (QuasiBorel.Hom (environment (context final)) (laws grade codomain))) →
      opsLaw grade slots next ops continuation = opsValue slots next ops continuation
  | slots, next, [], _, continuation => by simp only [opsLaw.eq_1, opsValue.eq_1]
  | slots, next, op :: rest, quiet, continuation => by
      rw [opsLaw.eq_2, opsValue.eq_2, opLaw_quiet grade slots next op (quiet op
            (by simp)),
        opsLaw_quiet grade _ _ rest (fun other member => quiet other (by simp [member]))]
      rcases opValue slots next op with _ | value
      · rfl
      · exact congrArg (fun function => Option.map function _)
          (funext fun run => bindContext_unit grade value run)

theorem read_cons_ne (slot : Slot) (slots : Slots) (level : Nat) (ty : Ty)
    (other : level ≠ slot.level) :
    read (slot :: slots) level ty = (read slots level ty).map fun value =>
      QuasiBorel.Hom.comp value (QuasiBorel.Space.second _ _) := by
  unfold read find
  rw [entry.eq_2, ite_eq_right other]
  rcases entry slots level with _ | ⟨stored, bound⟩
  · rfl
  · by_cases same : stored = ty
    · subst same
      simp
      rfl
    · simp [same] <;> rfl

noncomputable def place (slots : Slots) :
    (source : Ctx) →
      List Nat →
      Option (QuasiBorel.Hom (environment (context slots)) (environment source))
  | [], _ => some (QuasiBorel.Space.terminate _)
  | ty :: rest, level :: scope =>
      (read slots level ty).bind fun head =>
        (place slots rest scope).map fun tail => QuasiBorel.Space.pair head tail
  | _ :: _, [] => none

theorem place_cons (slots : Slots) (ty : Ty) (rest : Ctx) (level : Nat) (scope : List Nat) :
    place slots (ty :: rest) (level :: scope) = (read slots level ty).bind fun head =>
      (place slots rest scope).map fun tail => QuasiBorel.Space.pair head tail :=
  rfl

theorem place_cons_nil (slots : Slots) (ty : Ty) (rest : Ctx) :
    place slots (ty :: rest) [] = none :=
  rfl

theorem place_var (slots : Slots) {source : Ctx} {ty : Ty} (bound : Var source ty) :
    ∀ (scope : List Nat)
      (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
      place slots source scope = some placed →
        read slots (scope.getD (Lower.Fragment.varIndex bound) 0) ty =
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
        simp only [Lower.Fragment.varIndex, List.getD_cons_zero, reading]
        rfl
  | tail bound induction =>
      intro scope placed found
      rcases scope with _ | ⟨level, scope⟩
      · rw [place_cons_nil] at found
        cases found
      · rw [place_cons] at found
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
        obtain ⟨head, _, tail, rest, rfl⟩ := found
        simp only [Lower.Fragment.varIndex, List.getD_cons_succ, induction scope tail rest]
        rfl

def Extends (slots : Slots) (next : Nat) (ops : List Dialect.Op) (final : Slots)
    (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
    (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))) : Prop :=
  (∀ {codomain : QuasiBorel.Space randomSource}
      (continuation : (after : Slots) →
        Nat →
        Option (QuasiBorel.Hom (environment (context after)) codomain)),
      opsValue slots next ops continuation =
        (continuation final (next + Dialect.Op.levelsOf ops)).map fun run =>
          QuasiBorel.Hom.comp run extended) ∧
    QuasiBorel.Hom.comp drop extended = QuasiBorel.Hom.identity _ ∧
    ∀ level < next, ∀ ty : Ty,
      read final level ty = (read slots level ty).map fun value => QuasiBorel.Hom.comp value drop

theorem Extends.nil (slots : Slots) (next : Nat) :
    Extends slots next [] slots (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.identity _) := by
  refine ⟨fun continuation => ?_, rfl, fun level _ ty => ?_⟩
  · rw [opsValue.eq_1, Dialect.Op.levelsOf, Nat.add_zero]
    rcases continuation slots next with _ | run
    · rfl
    · rfl
  · rcases read slots level ty with _ | value
    · rfl
    · rfl

theorem Extends.single (slots : Slots) (next : Nat) (op : Dialect.Op)
    (value : QuasiBorel.Hom (environment (context slots)) (space op.result))
    (found : opValue slots next op = some value) :
    Extends slots next [op] (Slot.of next op :: slots)
      (QuasiBorel.Space.pair value (QuasiBorel.Hom.identity _)) (QuasiBorel.Space.second _ _) := by
  refine ⟨fun continuation => ?_, rfl, fun level below ty => ?_⟩
  · rw [opsValue.eq_2, found, Option.bind_some, opsValue.eq_1]
    simp only [Dialect.Op.levelsOf, Nat.add_zero]
    rfl
  · exact read_cons_ne _ _ _ _ (by simp [Slot.of]; omega)

theorem Extends.append {slots middle final : Slots} {next middleNext : Nat}
    {ops rest : List Dialect.Op}
    {first : QuasiBorel.Hom (environment (context slots)) (environment (context middle))}
    {firstDrop : QuasiBorel.Hom (environment (context middle)) (environment (context slots))}
    {second : QuasiBorel.Hom (environment (context middle)) (environment (context final))}
    {secondDrop : QuasiBorel.Hom (environment (context final)) (environment (context middle))}
    (head : Extends slots next ops middle first firstDrop)
    (tail : Extends middle middleNext rest final second secondDrop)
    (counter : middleNext = next + Dialect.Op.levelsOf ops) :
    Extends slots next (ops ++ rest) final (QuasiBorel.Hom.comp second first)
      (QuasiBorel.Hom.comp firstDrop secondDrop) := by
  subst counter
  refine ⟨fun continuation => ?_, ?_, fun level below ty => ?_⟩
  · rw [opsValue_append, head.1, tail.1, Dialect.Op.levelsOf_append, Nat.add_assoc]
    rcases continuation final (next + (Dialect.Op.levelsOf ops + Dialect.Op.levelsOf rest)) with _ | run
    · rfl
    · rfl
  · show QuasiBorel.Hom.comp firstDrop
        (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp secondDrop second) first) = _
    rw [tail.2.1]
    exact head.2.1
  · rw [tail.2.2 level (by omega) ty, head.2.2 level below ty]
    rcases read slots level ty with _ | value
    · rfl
    · rfl

theorem hom_apply {domain codomain : QuasiBorel.Space randomSource}
    {left right : QuasiBorel.Hom domain codomain} (equal : left = right) (point : domain.Carrier) :
    left point = right point :=
  equal ▸ rfl

theorem read_cons_self (slot : Slot) (slots : Slots) :
    read (slot :: slots) slot.level slot.ty = some (QuasiBorel.Space.first _ _) := by
  unfold read find
  rw [entry.eq_2, ite_eq_left rfl]
  simp only [Option.bind_some]
  rfl

theorem place_frame {slots final : Slots} {next : Nat}
    (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
    (frame : ∀ level < next, ∀ ty : Ty,
      read final level ty = (read slots level ty).map fun value => QuasiBorel.Hom.comp value drop) :
    (source : Ctx) →
      (scope : List Nat) →
      (∀ level ∈ scope, level < next) →
      place final source scope = (place slots source scope).map fun placed =>
        QuasiBorel.Hom.comp placed drop
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ty :: rest, level :: scope, below => by
      rw [place_cons, place_cons, frame level (below level
            (by simp)) ty,
        place_frame drop frame rest scope (fun other member => below other (by simp [member]))]
      rcases read slots level ty with _ | head
      · rfl
      · rcases place slots rest scope with _ | tail
        · rfl
        · rfl

theorem place_long (slots : Slots) :
    (source : Ctx) →
      (scope : List Nat) →
      (placed : QuasiBorel.Hom (environment (context slots)) (environment source)) →
      place slots source scope = some placed →
      source.length ≤ scope.length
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

section Deliver

variable {budget : Dialect.Loops}

def CodeLawful [Lower.Fusion.Fusions] (budget : Dialect.Loops) {source : Ctx} {grade : Grade} {ty : Ty}
    (code : Phrase source (.code grade ty))
    (law : QuasiBorel.Hom (environment source) (laws .sfin (space ty))) : Prop :=
  ∀ (scope : List Nat) (next : Nat) (slots : Slots)
    (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
    Lower.Fragment.Lowerable code = true →
      place slots source scope = some placed →
      (∀ level ∈ scope, level < next) →
      ∃ (final : Slots)
        (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
        (result : QuasiBorel.Hom (environment (context final)) (space ty)),
        read final (Lower.emitUnchecked budget code scope next).1 ty = some result ∧
          (∀ other < next, ∀ ty' : Ty,
            read final other ty' = (read slots other ty').map fun value =>
              QuasiBorel.Hom.comp value drop) ∧
          ∀ {codomain : QuasiBorel.Space randomSource}
            (continuation : (after : Slots) →
              Nat →
              Option (QuasiBorel.Hom (environment (context after)) (laws .sfin codomain)))
            (kernel : QuasiBorel.Hom (environment (ty :: context slots)) (laws .sfin codomain)),
            continuation final (Lower.emitUnchecked budget code scope next).2.2 =
                some (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.pair result drop)) →
              opsLaw .sfin slots next (Lower.emitUnchecked budget code scope next).2.1
                  continuation =
                some (Laws.bindContext .sfin (QuasiBorel.Hom.comp law placed)
                  (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.swap _ _)))

def Lawful [Lower.Fusion.Fusions] (budget : Dialect.Loops) :
    {source : Ctx} → {judgment : Judgment} → Phrase source judgment → Prop
  | source, .val ty, value =>
      ∀ (safe : Safe value Probability.Measure.Set.univ) (scope : List Nat) (next : Nat)
        (slots : Slots)
        (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
        value.lowered = true →
          place slots source scope = some placed →
          (∀ level ∈ scope, level < next) →
          ∃ (final : Slots)
            (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
            (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
            (result : QuasiBorel.Hom (environment (context final)) (space ty)),
            Extends slots next (Lower.emitUnchecked budget value scope next).2.1 final extended
                drop ∧
              read final (Lower.emitUnchecked budget value scope next).1 ty = some result ∧
              QuasiBorel.Hom.comp result extended =
                QuasiBorel.Hom.comp (Safe.Meaning.meaning value safe) placed
  | source, .args types, args =>
      ∀ (safe : Safe args Probability.Measure.Set.univ) (scope : List Nat) (next : Nat)
        (slots : Slots)
        (placed : QuasiBorel.Hom (environment (context slots)) (environment source)),
        args.lowered = true →
          place slots source scope = some placed →
          (∀ level ∈ scope, level < next) →
          ∃ (final : Slots)
            (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
            (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots)))
            (result : QuasiBorel.Hom (environment (context final)) (environment types)),
            Extends slots next (Lower.emitUnchecked budget args scope next).2.1 final extended
                drop ∧
              place final types (Lower.emitUnchecked budget args scope next).1 = some result ∧
              QuasiBorel.Hom.comp result extended =
                QuasiBorel.Hom.comp (Safe.Meaning.meaning args safe) placed ∧
              (Lower.emitUnchecked budget args scope next).1.length = types.length
  | _, .code grade ty, code =>
      ∀ safe : Safe code Probability.Measure.Set.univ,
        code.lowered = true →
          CodeLawful budget code
            (QuasiBorel.Hom.comp (Laws.embed grade (space ty)) (Safe.Meaning.meaning code safe))

theorem lawful_var [Lower.Fusion.Fusions] {source : Ctx} {ty : Ty} (bound : Var source ty) :
    Lawful budget (Phrase.var bound) := by
  intro safe scope next slots placed _ found _
  exact ⟨slots, QuasiBorel.Hom.identity _, QuasiBorel.Hom.identity _,
    QuasiBorel.Hom.comp (lookup bound) placed, Extends.nil slots next,
    place_var slots bound scope placed found,
    QuasiBorel.Hom.ext fun input => (Safe.Values.var_apply bound safe (placed input)).symm⟩

theorem lawful_unit [Lower.Fusion.Fusions] {source : Ctx} :
    Lawful budget (Phrase.unit (context := source)) := by
  intro _ scope next slots placed _ _ _
  refine ⟨_, _, _, _,
    Extends.single slots next (.mk .unit [] .unit [] []) (QuasiBorel.Hom.constant _ _ ())
      (by rw [opValue.eq_def]; rfl),
    read_cons_self _ _, ?_⟩
  apply QuasiBorel.Hom.ext
  intro point
  rfl

def ReadsAt {domain : QuasiBorel.Space randomSource} (final : Slots)
    (extended : QuasiBorel.Hom domain (environment (context final))) (level : Nat) (ty : Ty)
    (meaning : QuasiBorel.Hom domain (space ty)) : Prop :=
  ∃ result, read final level ty = some result ∧ QuasiBorel.Hom.comp result extended = meaning

theorem ReadsAt.lift {domain : QuasiBorel.Space randomSource} {middle final : Slots}
    {extended : QuasiBorel.Hom domain (environment (context middle))} {level next : Nat} {ty : Ty}
    {meaning : QuasiBorel.Hom domain (space ty)} {ops : List Dialect.Op}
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

theorem child [Lower.Fusion.Fusions] {source : Ctx} {ty : Ty} {value : Phrase source (.val ty)}
    (lawfulChild : Lawful budget value) (safe : Safe value Probability.Measure.Set.univ)
    (lowered : value.lowered = true) {slots middle : Slots} {next middleNext : Nat}
    {scope : List Nat} {ops : List Dialect.Op}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    {extended : QuasiBorel.Hom (environment (context slots)) (environment (context middle))}
    {drop : QuasiBorel.Hom (environment (context middle)) (environment (context slots))}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next)
    (run : Extends slots next ops middle extended drop)
    (counter : middleNext = next + Dialect.Op.levelsOf ops) :
    ∃ (final : Slots)
      (second : QuasiBorel.Hom (environment (context middle)) (environment (context final)))
      (secondDrop : QuasiBorel.Hom (environment (context final)) (environment (context middle))),
      Extends middle middleNext (Lower.emitUnchecked budget value scope middleNext).2.1 final second
          secondDrop ∧
        ReadsAt final (QuasiBorel.Hom.comp second extended)
          (Lower.emitUnchecked budget value scope middleNext).1 ty
          (QuasiBorel.Hom.comp (Safe.Meaning.meaning value safe) placed) ∧
        (Lower.emitUnchecked budget value scope middleNext).2.2 =
          middleNext + Dialect.Op.levelsOf (Lower.emitUnchecked budget value scope middleNext).2.1 ∧
        Nat.lt (Lower.emitUnchecked budget value scope middleNext).1
          (Lower.emitUnchecked budget value scope middleNext).2.2 := by
  have grown : ∀ level ∈ scope, level < middleNext := fun level member => by
    have := below level member
    omega
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  obtain ⟨final, second, secondDrop, result, runChild, reading, equal⟩ :=
    lawfulChild safe scope middleNext middle _ lowered placedMiddle grown
  have emitted := Lower.Wellformed.emit_lowerable_scoped (budget := budget) value scope middleNext
    (Lower.Fragment.lowerable_of_lowered value lowered)
    (place_long middle source scope _ placedMiddle) grown
  refine ⟨final, second, secondDrop, runChild, ⟨result, reading, ?_⟩, emitted.2.1, emitted.2.2⟩
  show QuasiBorel.Hom.comp (QuasiBorel.Hom.comp result second) extended = _
  rw [equal]
  show QuasiBorel.Hom.comp (Safe.Meaning.meaning value safe)
      (QuasiBorel.Hom.comp placed (QuasiBorel.Hom.comp drop extended)) = _
  rw [run.2.1]
  rfl

theorem first_child [Lower.Fusion.Fusions] {source : Ctx} {ty : Ty}
    {value : Phrase source (.val ty)} (lawfulChild : Lawful budget value)
    (safe : Safe value Probability.Measure.Set.univ) (lowered : value.lowered = true)
    {slots : Slots} {next : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next) :
    ∃ (final : Slots)
      (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
      (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))),
      Extends slots next (Lower.emitUnchecked budget value scope next).2.1 final extended drop ∧
        ReadsAt final extended (Lower.emitUnchecked budget value scope next).1 ty
          (QuasiBorel.Hom.comp (Safe.Meaning.meaning value safe) placed) ∧
        (Lower.emitUnchecked budget value scope next).2.2 =
          next + Dialect.Op.levelsOf (Lower.emitUnchecked budget value scope next).2.1 ∧
        Nat.lt (Lower.emitUnchecked budget value scope next).1
          (Lower.emitUnchecked budget value scope next).2.2 :=
  child lawfulChild safe lowered found below (Extends.nil slots next)
    (by simp [Dialect.Op.levelsOf]) (middleNext := next)

theorem finish {slots final : Slots} {next : Nat} {ops : List Dialect.Op}
    {extended : QuasiBorel.Hom (environment (context slots)) (environment (context final))}
    {drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))}
    (run : Extends slots next ops final extended drop) (level : Nat)
    (counter : level = next + Dialect.Op.levelsOf ops) (op : Dialect.Op)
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
  exact ⟨_, _, _, _, Extends.append run (Extends.single _ _ op value found) rfl, read_cons_self _ _,
    equal⟩

theorem comp_meaning {domain middle codomain target : QuasiBorel.Space randomSource}
    (after : QuasiBorel.Hom codomain target) {value : QuasiBorel.Hom middle codomain}
    {extended : QuasiBorel.Hom domain middle} {meaning : QuasiBorel.Hom domain codomain}
    (equal : QuasiBorel.Hom.comp value extended = meaning) :
    QuasiBorel.Hom.comp (QuasiBorel.Hom.comp after value) extended =
      QuasiBorel.Hom.comp after meaning := by
  rw [← equal]
  rfl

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

theorem binaryLaw_read {slots : Slots} {left right result : Ty} (op : BinaryOp left right result)
    {leftLevel rightLevel : Nat} {first : QuasiBorel.Hom (environment (context slots)) (space left)}
    {second : QuasiBorel.Hom (environment (context slots)) (space right)}
    (leftRead : read slots leftLevel left = some first)
    (rightRead : read slots rightLevel right = some second) :
    binaryLaw slots (Dialect.Mnemonic.binary op) leftLevel rightLevel result =
      some (QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair first second)) := by
  obtain ⟨_, leftEntry⟩ := entry_of_read leftRead
  obtain ⟨_, rightEntry⟩ := entry_of_read rightRead
  unfold binaryLaw
  simp only [leftEntry, rightEntry, Option.bind_some, Dialect.Law.binaryOf_binary, leftRead,
    rightRead, Option.map_some]

theorem unaryLaw_read {slots : Slots} {operand result : Ty} (op : UnaryOp operand result)
    {level : Nat} {value : QuasiBorel.Hom (environment (context slots)) (space operand)}
    (found : read slots level operand = some value) :
    unaryLaw slots (Dialect.Mnemonic.unary op) level result =
      some (QuasiBorel.Hom.comp (unaryValue op) value) := by
  obtain ⟨_, reading⟩ := entry_of_read found
  unfold unaryLaw
  simp only [reading, Option.bind_some, Dialect.Law.unaryOf_unary, found, Option.map_some]

theorem opValue_unary {operand result : Ty} (op : UnaryOp operand result) (slots : Slots)
    (next : Nat) (operands : List Nat) (attributes : List (String × Dialect.Attr)) :
    opValue slots next (.mk (Dialect.Mnemonic.unary op) operands result attributes []) =
      pureValue slots (Dialect.Mnemonic.unary op) operands result attributes [] := by
  cases op <;> (rw [opValue.eq_def]; try rfl)

theorem opValue_binary {left right result : Ty} (op : BinaryOp left right result) (slots : Slots)
    (next : Nat) (operands : List Nat) (attributes : List (String × Dialect.Attr)) :
    opValue slots next (.mk (Dialect.Mnemonic.binary op) operands result attributes []) =
      pureValue slots (Dialect.Mnemonic.binary op) operands result attributes [] := by
  cases op <;> (rw [opValue.eq_def]; try rfl)

theorem pureValue_unary {slots : Slots} {operand result : Ty} (op : UnaryOp operand result)
    {level : Nat} {value : QuasiBorel.Hom (environment (context slots)) (space operand)}
    (found : read slots level operand = some value) :
    pureValue slots (Dialect.Mnemonic.unary op) [level] result [] [] =
      some (QuasiBorel.Hom.comp (unaryValue op) value) := by
  have law := unaryLaw_read (result := result) op found
  cases op <;> exact law

theorem pureValue_binary {slots : Slots} {left right result : Ty} (op : BinaryOp left right result)
    {leftLevel rightLevel : Nat} {first : QuasiBorel.Hom (environment (context slots)) (space left)}
    {second : QuasiBorel.Hom (environment (context slots)) (space right)}
    (leftRead : read slots leftLevel left = some first)
    (rightRead : read slots rightLevel right = some second) :
    pureValue slots (Dialect.Mnemonic.binary op) [leftLevel, rightLevel] result [] [] =
      some (QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair first second)) := by
  have law := binaryLaw_read op leftRead rightRead
  obtain ⟨_, leftEntry⟩ := entry_of_read leftRead
  cases op <;>
    first
      | exact law
      | (show ((entry slots leftLevel).bind fun found => _) = _
         rw [leftEntry, Option.bind_some]
         exact law)

theorem lawful_pair [Lower.Fusion.Fusions] {source : Ctx} {left right : Ty}
    (first : Phrase source (.val left)) (second : Phrase source (.val right))
    (firstIH : Lawful budget first) (secondIH : Lawful budget second) :
    Lawful budget (Phrase.pair first second) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH safe.pair_first lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH safe.pair_second lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget second scope (Lower.emitUnchecked budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk .pair
      [(Lower.emitUnchecked budget first scope next).1,
        (Lower.emitUnchecked budget second scope
          (Lower.emitUnchecked budget first scope next).2.2).1]
      (.product left right) [] [])
    (QuasiBorel.Space.pair firstValue secondValue) (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, firstRead, secondRead, Option.bind_some, Option.map_some] <;> rfl)
    ((pair_meaning firstEqual secondEqual).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.pair_apply first second safe safe.pair_first safe.pair_second
        (placed input)).symm))

theorem lawful_constant [Lower.Fusion.Fusions] {source : Ctx} (op : Dialect.Op)
    {value : Phrase source (.val op.result)} (point : (space op.result).Carrier)
    (emitted : ∀ scope next, Lower.emitUnchecked budget value scope next = (next, [op], next + 1))
    (constant : ∀ (slots : Slots) (next : Nat),
      opValue slots next op = some (QuasiBorel.Hom.constant _ _ point))
    (meaning : ∀ safe : Safe value Probability.Measure.Set.univ,
      Safe.Meaning.meaning value safe = QuasiBorel.Hom.constant _ _ point) :
    Lawful budget value := by
  intro safe scope next slots placed _ _ _
  rw [emitted, meaning safe]
  exact finish (Extends.nil slots next) next
    (by simp [Dialect.Op.levelsOf]) op _ (constant slots next) rfl

theorem lawful_bool [Lower.Fusion.Fusions] {source : Ctx} (value : Bool) :
    Lawful budget (Phrase.bool (context := source) value) :=
  lawful_constant (.mk .boolean [] .bool [("value", .bool value)] []) value (fun _ _ => rfl)
    (fun _ _ => by rw [opValue.eq_def]; rfl)
    (fun safe => QuasiBorel.Hom.ext fun input => Safe.Rules.bool_apply value safe input)

theorem lawful_atom [Lower.Fusion.Fusions] {source : Ctx} (value : String) :
    Lawful budget (Phrase.atom (context := source) value) :=
  lawful_constant (.mk .atom [] .atom [("value", .string value)] []) value (fun _ _ => rfl)
    (fun _ _ => by rw [opValue.eq_def]; rfl) (fun safe =>
      QuasiBorel.Hom.ext fun input =>
        (Safe.Meaning.meaning_apply _ safe input).trans (Safe.atomOn_apply value safe _))

theorem lawful_nat [Lower.Fusion.Fusions] {source : Ctx} (value : Nat) :
    Lawful budget (Phrase.nat (context := source) value) :=
  lawful_constant (.mk .natural [] .nat [("value", .int (value : Int))] []) value (fun _ _ => rfl)
    (fun _ _ => by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def]
      simp [naturalOf, Dialect.Read.attribute?, Dialect.Attr.int?] <;> rfl)
    (fun safe => QuasiBorel.Hom.ext fun input => Safe.Rules.nat_apply value safe input)

theorem lawful_rat [Lower.Fusion.Fusions] {source : Ctx} (domain : Domain) (value : RatIn domain) :
    Lawful budget (Phrase.rat (context := source) domain value) :=
  lawful_constant
    (.mk (Dialect.realLiteralMnemonic domain) [] (.real domain) (Lower.rational value.val) [])
    (literalPoint (LiteralForm.real (place := .top) domain) value) (fun _ _ => rfl) (fun _ _ => by
      rw [opValue_pure, pureValue_real, scalarLiteralLaw_real]
      simp only [beq_self_eq_true, Lower.Quiet.rational?_rational, Option.bind_some,
          dite_eq_left value.property, ↓reduceIte] <;> rfl) (fun safe =>
            QuasiBorel.Hom.ext fun input =>
              Safe.Rules.literal_apply (.real domain) value safe input)

theorem lawful_inl [Lower.Fusion.Fusions] {source : Ctx} {left right : Ty}
    (value : Phrase source (.val left)) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.inl (right := right) value) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.inl_child lowered.2.2 found below
  exact finish run _ counter
    (.mk .inl [(Lower.emitUnchecked budget value scope next).1] (.sum left right) [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.inl _ _) result) (by
      rw [opValue.eq_def]
      show (read final _ left).map _ = _
      rw [reading, Option.map_some] <;> rfl)
    ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.inl_apply value safe safe.inl_child (placed input)).symm))

theorem lawful_inr [Lower.Fusion.Fusions] {source : Ctx} {left right : Ty}
    (value : Phrase source (.val right)) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.inr (left := left) value) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.inr_child lowered.2.2 found below
  exact finish run _ counter
    (.mk .inr [(Lower.emitUnchecked budget value scope next).1] (.sum left right) [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.inr _ _) result) (by
      rw [opValue.eq_def]
      show (read final _ right).map _ = _
      rw [reading, Option.map_some] <;> rfl)
    ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.inr_apply value safe safe.inr_child (placed input)).symm))

theorem lawful_unary [Lower.Fusion.Fusions] {source : Ctx} {operand result : Ty}
    (op : UnaryOp operand result) (value : Phrase source (.val operand))
    (valueIH : Lawful budget value) : Lawful budget (Phrase.unary op value) := by
  intro safe scope next slots placed lowered found below
  obtain ⟨final, extended, drop, run, ⟨operandValue, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.unary_operand lowered found below
  exact finish run _ counter
    (.mk (Dialect.Mnemonic.unary op) [(Lower.emitUnchecked budget value scope next).1] result [] [])
    (QuasiBorel.Hom.comp (unaryValue op) operandValue) (by
      rw [opValue_unary]
      exact pureValue_unary op reading)
    ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Values.unary_apply op value safe safe.unary_operand (placed input)).symm))

theorem lawful_binary [Lower.Fusion.Fusions] {source : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (first : Phrase source (.val left))
    (second : Phrase source (.val right)) (firstIH : Lawful budget first)
    (secondIH : Lawful budget second) : Lawful budget (Phrase.binary op first second) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH safe.binary_left lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH safe.binary_right lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget second scope (Lower.emitUnchecked budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk (Dialect.Mnemonic.binary op)
      [(Lower.emitUnchecked budget first scope next).1,
        (Lower.emitUnchecked budget second scope
          (Lower.emitUnchecked budget first scope next).2.2).1]
      result [] [])
    (QuasiBorel.Hom.comp (binaryValue op) (QuasiBorel.Space.pair firstValue secondValue)) (by
      rw [opValue_binary]
      exact pureValue_binary op firstRead secondRead)
    ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Values.binary_apply op first second safe safe.binary_left safe.binary_right
        (placed input)).symm))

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

theorem lawful_atomEq [Lower.Fusion.Fusions] {source : Ctx}
    (first second : Phrase source (.val .atom)) (firstIH : Lawful budget first)
    (secondIH : Lawful budget second) : Lawful budget (Phrase.atomEq first second) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH safe.atomEq_left lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH safe.atomEq_right lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget second scope (Lower.emitUnchecked budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk .atomEq
      [(Lower.emitUnchecked budget first scope next).1,
        (Lower.emitUnchecked budget second scope
          (Lower.emitUnchecked budget first scope next).2.2).1]
      .bool [] [])
    (QuasiBorel.Hom.comp atomEq (QuasiBorel.Space.pair firstValue secondValue)) (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, firstRead, secondRead, Option.bind_some, Option.map_some] <;> rfl)
    ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans (QuasiBorel.Hom.ext
      fun input => by
        have read := Safe.atomEqOn_apply first second safe safe.atomEq_left safe.atomEq_right
          ⟨placed input, trivial⟩
        simp only [← Safe.Meaning.meaning_apply] at read
        exact read.symm))

theorem lawful_projectFirst [Lower.Fusion.Fusions] {source : Ctx} {left right : Ty}
    (value : Phrase source (.val (.product left right))) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.projectFirst value) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.projectFirst_child lowered.2.2 found below
  obtain ⟨_, entryFound⟩ := entry_of_read reading
  exact finish run _ counter
    (.mk .first [(Lower.emitUnchecked budget value scope next).1] left [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) result) (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, entryFound, Option.bind_some, reading, Option.map_some] <;> rfl)
    ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.projectFirst_apply value safe safe.projectFirst_child (placed input)).symm))

theorem lawful_projectSecond [Lower.Fusion.Fusions] {source : Ctx} {left right : Ty}
    (value : Phrase source (.val (.product left right))) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.projectSecond value) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.projectSecond_child lowered.2.2 found below
  obtain ⟨_, entryFound⟩ := entry_of_read reading
  exact finish run _ counter
    (.mk .second [(Lower.emitUnchecked budget value scope next).1] right [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) result) (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, entryFound, Option.bind_some, reading, Option.map_some] <;> rfl)
    ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.projectSecond_apply value safe safe.projectSecond_child (placed input)).symm))

theorem lawful_app [Lower.Fusion.Fusions] {source : Ctx} {argument result : Ty}
    (function : Phrase source (.val (.arrow argument result)))
    (input : Phrase source (.val argument)) (functionIH : Lawful budget function)
    (inputIH : Lawful budget input) : Lawful budget (Phrase.app function input) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child functionIH safe.app_function lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child inputIH safe.app_argument lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, entryFound⟩ := entry_of_read firstRead
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget input scope
      (Lower.emitUnchecked budget function scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk .app
      [(Lower.emitUnchecked budget function scope next).1,
        (Lower.emitUnchecked budget input scope
          (Lower.emitUnchecked budget function scope next).2.2).1]
      result [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
      (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, entryFound, firstRead, secondRead, Option.bind_some,
          Option.map_some] <;> rfl)
    ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans (QuasiBorel.Hom.ext fun point =>
      (Safe.Values.app_apply function input safe safe.app_function safe.app_argument
        (placed point)).symm))

theorem lawful_ite [Lower.Fusion.Fusions] {source : Ctx} {result : Ty}
    (condition : Phrase source (.val .bool)) (onTrue onFalse : Phrase source (.val result))
    (conditionIH : Lawful budget condition) (trueIH : Lawful budget onTrue)
    (falseIH : Lawful budget onFalse) : Lawful budget (Phrase.ite condition onTrue onFalse) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  have trueSafe := Safety.lowered_safe onTrue lowered.2.1 Probability.Measure.Set.univ
  have falseSafe := Safety.lowered_safe onFalse lowered.2.2 Probability.Measure.Set.univ
  obtain ⟨first, firstExtended, firstDrop, firstRun, conditionReads, firstCounter,
      conditionBelow⟩ :=
    first_child conditionIH safe.ite_condition lowered.1 found below
  obtain ⟨second, secondExtended, secondDrop, secondRun, trueReads, secondCounter, trueBelow⟩ :=
    child trueIH trueSafe lowered.2.1 found below firstRun firstCounter
  have bothRun := Extends.append firstRun secondRun firstCounter
  have bothCounter : (Lower.emitUnchecked budget onTrue scope
        (Lower.emitUnchecked budget condition scope next).2.2).2.2 =
      next +
        Dialect.Op.levelsOf ((Lower.emitUnchecked budget condition scope next).2.1 ++
          (Lower.emitUnchecked budget onTrue scope
            (Lower.emitUnchecked budget condition scope next).2.2).2.1) := by
    rw [secondCounter, firstCounter, Dialect.Op.levelsOf_append]
    omega
  obtain ⟨final, thirdExtended, thirdDrop, thirdRun, ⟨falseValue, falseRead, falseEqual⟩,
      thirdCounter, _⟩ :=
    child falseIH falseSafe lowered.2.2 found below bothRun bothCounter
  obtain ⟨trueValue, trueRead, trueEqual⟩ := trueReads.lift thirdRun trueBelow
  obtain ⟨flagValue, flagRead, flagEqual⟩ :=
    (conditionReads.lift secondRun conditionBelow).lift thirdRun
      (Nat.lt_of_lt_of_le conditionBelow (by rw [secondCounter]; omega))
  exact finish (Extends.append bothRun thirdRun bothCounter)
    (Lower.emitUnchecked budget onFalse scope
      (Lower.emitUnchecked budget onTrue scope
        (Lower.emitUnchecked budget condition scope next).2.2).2.2).2.2
    (by rw [thirdCounter, bothCounter]; simp only [Dialect.Op.levelsOf_append]; omega)
    (.mk .select
      [(Lower.emitUnchecked budget condition scope next).1,
        (Lower.emitUnchecked budget onTrue scope
          (Lower.emitUnchecked budget condition scope next).2.2).1,
        (Lower.emitUnchecked budget onFalse scope
          (Lower.emitUnchecked budget onTrue scope
            (Lower.emitUnchecked budget condition scope next).2.2).2.2).1]
      result [] [])
    (choose flagValue trueValue falseValue) (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, flagRead, trueRead, falseRead, Option.bind_some, Option.map_some] <;>
        rfl) (by
          refine (choose_meaning flagEqual trueEqual falseEqual).trans ?_
          apply QuasiBorel.Hom.ext
          intro input
          exact (Safe.Values.ite_apply condition onTrue onFalse safe safe.ite_condition trueSafe
            falseSafe (placed input)).symm)

theorem read_head (next : Nat) (argument : Ty) (slots : Slots) :
    read (⟨next, argument, none⟩ :: slots) next argument = some (QuasiBorel.Space.first _ _) :=
  read_cons_self _ _

theorem place_bind (slots : Slots) (next : Nat) (argument : Ty) (source : Ctx) (scope : List Nat)
    (placed : QuasiBorel.Hom (environment (context slots)) (environment source))
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next) :
    place (⟨next, argument, none⟩ :: slots) (argument :: source) (next :: scope) =
      some (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _))) := by
  rw [place_cons,
    place_frame (slots := slots) (final := ⟨next, argument, none⟩ :: slots)
      (QuasiBorel.Space.second (space argument) (environment (context slots)))
      (fun level below ty =>
        read_cons_ne _ _ _ _ (by show level ≠ next; omega)) source scope below,
    found]
  simp only [read_head, Option.map_some] <;> rfl

theorem regionValue_lawful [Lower.Fusion.Fusions] {source : Ctx} {argument result : Ty}
    {body : Phrase (argument :: source) (.val result)} (bodyIH : Lawful budget body)
    (safe : Safe body Probability.Measure.Set.univ) (lowered : body.lowered = true) {slots : Slots}
    {next start : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next)
    (counter : start = next + 1) :
    regionValue slots next
        (.mk (some argument) (Lower.emitUnchecked budget body (next :: scope) start).2.1
          (Lower.emitUnchecked budget body (next :: scope) start).1)
        argument result =
      some (QuasiBorel.Hom.comp (Safe.Meaning.meaning body safe)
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
    bodyIH safe (next :: scope) (next + 1) _ _ lowered
      (place_bind slots next argument source scope placed found below) bodyBelow
  rw [regionValue.eq_1]
  show opsValue _ (next + 1) (Lower.emitUnchecked budget body (next :: scope) (next + 1)).2.1 _ = _
  rw [run.1]
  show (read final (Lower.emitUnchecked budget body (next :: scope) (next + 1)).1 result).map _ = _
  rw [reading, Option.map_some, equal] <;> rfl

theorem opValue_lam (slots : Slots) (next : Nat) (argument result : Ty)
    (attributes : List (String × Dialect.Attr)) (ops : List Dialect.Op) (level : Nat) :
    opValue slots next
        (.mk .lam [] (.arrow argument result) attributes [.mk (some argument) ops level]) =
      (regionValue slots (next + 1) (.mk (some argument) ops level) argument result).map
        abstractValue := by
  rw [opValue.eq_def]
  exact ite_eq_left rfl

theorem opValue_tabulate (slots : Slots) (next : Nat) (shape : Shape) (element : Ty)
    (attributes : List (String × Dialect.Attr)) (ops : List Dialect.Op) (level : Nat) :
    opValue slots next
        (.mk .tabulate [] (.tensor shape element) attributes
          [.mk (some (.index shape)) ops level]) =
      (regionValue slots (next + 1) (.mk (some (.index shape)) ops level) (.index shape)
          element).map
        abstractValue := by
  rw [opValue.eq_def]
  exact ite_eq_left rfl

theorem abstract_meaning {source target : Ctx} {argument result : Ty}
    (body : QuasiBorel.Hom (environment (argument :: source)) (space result))
    (placed : QuasiBorel.Hom (environment target) (environment source)) :
    abstractValue (QuasiBorel.Hom.comp body
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))) =
      QuasiBorel.Hom.comp (abstractValue body) placed :=
  rfl

theorem lawful_lam [Lower.Fusion.Fusions] {source : Ctx} {argument result : Ty}
    (body : Phrase (argument :: source) (.val result)) (bodyIH : Lawful budget body) :
    Lawful budget (Phrase.lam body) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  have bodySafe := Safety.lowered_safe body lowered.2.2 Probability.Measure.Set.univ
  have region := regionValue_lawful (start := next + 2) bodyIH bodySafe lowered.2.2 found
    (next := next + 1) (fun level member => by have := below level member; omega) rfl
  exact finish (Extends.nil slots next) next
    (by simp [Dialect.Op.levelsOf])
    (.mk .lam [] (.arrow argument result) []
      [.mk (some argument) (Lower.emitUnchecked budget body ((next + 1) :: scope) (next + 2)).2.1
          (Lower.emitUnchecked budget body ((next + 1) :: scope) (next + 2)).1])
    (abstractValue (QuasiBorel.Hom.comp (Safe.Meaning.meaning body bodySafe)
      (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))))
    (by rw [opValue_lam, region] <;> rfl)
    ((abstract_meaning (Safe.Meaning.meaning body bodySafe) placed).trans (congrArg
      (fun reading => QuasiBorel.Hom.comp reading placed)
      (QuasiBorel.Hom.ext fun input =>
        QuasiBorel.Hom.ext fun value =>
          (Safe.Values.lam_apply body safe bodySafe input value).symm)))

theorem lawful_tabulate [Lower.Fusion.Fusions] {source : Ctx} {shape : Shape} {element : Ty}
    (body : Phrase (.index shape :: source) (.val element)) (bodyIH : Lawful budget body) :
    Lawful budget (Phrase.tabulate body) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk] at lowered
  have bodySafe := Safety.lowered_safe body lowered Probability.Measure.Set.univ
  have region := regionValue_lawful (start := next + 2) bodyIH bodySafe lowered found
    (next := next + 1) (fun level member => by have := below level member; omega) rfl
  exact finish (Extends.nil slots next) next
    (by simp [Dialect.Op.levelsOf])
    (.mk .tabulate [] (.tensor shape element) []
      [.mk (some (.index shape))
          (Lower.emitUnchecked budget body ((next + 1) :: scope) (next + 2)).2.1
          (Lower.emitUnchecked budget body ((next + 1) :: scope) (next + 2)).1])
    (abstractValue (QuasiBorel.Hom.comp (Safe.Meaning.meaning body bodySafe)
      (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))))
    (by rw [opValue_tabulate, region] <;> rfl)
    ((abstract_meaning (Safe.Meaning.meaning body bodySafe) placed).trans (congrArg
      (fun reading => QuasiBorel.Hom.comp reading placed)
      (QuasiBorel.Hom.ext fun input =>
        QuasiBorel.Hom.ext fun value =>
          (Safe.Values.tabulate_apply body safe bodySafe input value).symm)))

theorem opValue_valueCase (slots : Slots) (next scrutinee : Nat) (result left right : Ty)
    (attributes : List (String × Dialect.Attr)) (leftOps rightOps : List Dialect.Op)
    (leftLevel rightLevel : Nat) :
    opValue slots next
        (.mk .valueCase [scrutinee] result attributes
          [.mk (some left) leftOps leftLevel, .mk (some right) rightOps rightLevel]) =
      (read slots scrutinee (.sum left right)).bind fun value =>
        (regionValue slots (next + 1) (.mk (some left) leftOps leftLevel) left result).bind
          fun first =>
            (regionValue slots
                (next + 1 + Dialect.Region.levels (.mk (some left) leftOps leftLevel))
                (.mk (some right) rightOps rightLevel) right result).map
              fun second => sumCases value first second := by
  rw [opValue.eq_def]
  try rfl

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
          (QuasiBorel.Hom.comp onLeft
            (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
              (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop)
                (QuasiBorel.Space.second _ _))))
          (QuasiBorel.Hom.comp onRight
            (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
              (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop)
                (QuasiBorel.Space.second _ _)))))
        extended = QuasiBorel.Hom.comp (sumCases meaning onLeft onRight) placed := by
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

theorem lawful_valueSumCases [Lower.Fusion.Fusions] {source : Ctx} {left right result : Ty}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.val result))
    (onRight : Phrase (right :: source) (.val result)) (scrutineeIH : Lawful budget scrutinee)
    (leftIH : Lawful budget onLeft) (rightIH : Lawful budget onRight) :
    Lawful budget (Phrase.valueSumCases scrutinee onLeft onRight) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  have leftSafe := Safety.lowered_safe onLeft lowered.2.1 Probability.Measure.Set.univ
  have rightSafe := Safety.lowered_safe onRight lowered.2.2 Probability.Measure.Set.univ
  obtain ⟨middle, extended, drop, run, ⟨scrutineeValue, scrutineeRead, scrutineeEqual⟩,
      counter, _⟩ :=
    first_child scrutineeIH safe.valueSumCases_scrutinee lowered.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have long := place_long middle source scope _ placedMiddle
  have leftRegion := regionValue_lawful leftIH leftSafe lowered.2.1 placedMiddle
    (next := (Lower.emitUnchecked budget scrutinee scope next).2.2 + 1)
    (start := (Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)
    (fun level member => by have := below level member; omega) rfl
  have leftEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) onLeft
      (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)
      (Lower.Fragment.lowerable_of_lowered onLeft lowered.2.1)
      (by simp only [List.length_cons]; omega) (by
        intro level member
        simp only [List.mem_cons] at member
        rcases member with same | member
        · omega
        · have := below level member
          omega)
  have levelEq : (Lower.emitUnchecked budget scrutinee scope next).2.2 +
        1 +
        Dialect.Region.levels (.mk (some left)
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.1
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).1) =
      (Lower.emitUnchecked budget onLeft
        (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
        ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 := by
    rw [leftEmitted.2.1]
    simp [Dialect.Region.levels] <;> omega
  have rightRegion := regionValue_lawful rightIH rightSafe lowered.2.2 placedMiddle
    (next := (Lower.emitUnchecked budget onLeft
      (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2)
    (fun level member => by have := below level member; have := leftEmitted.growth; omega) rfl
  exact finish run _ counter
    (.mk .valueCase [(Lower.emitUnchecked budget scrutinee scope next).1] result []
      [.mk (some left)
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.1
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).1,
        .mk (some right)
          (Lower.emitUnchecked budget onRight
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)).2.1
          (Lower.emitUnchecked budget onRight
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)).1])
    _
    (by
      simp only [opValue_valueCase, scrutineeRead, Option.bind_some, leftRegion, levelEq,
          rightRegion, Option.map_some] <;> rfl)
    (by
      refine (sumCases_meaning (Safe.Meaning.meaning onLeft leftSafe)
          (Safe.Meaning.meaning onRight rightSafe) placed run.2.1 scrutineeEqual).trans
        ?_
      apply QuasiBorel.Hom.ext
      intro input
      exact (Safe.Values.valueSumCases_apply scrutinee onLeft onRight safe
        safe.valueSumCases_scrutinee leftSafe rightSafe (placed input)).symm)

theorem lawful_indexEq [Lower.Fusion.Fusions] {source : Ctx} {shape : Shape}
    (first second : Phrase source (.val (.index shape))) (firstIH : Lawful budget first)
    (secondIH : Lawful budget second) : Lawful budget (Phrase.indexEq first second) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH safe.indexEq_left lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child secondIH safe.indexEq_right lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, entryFound⟩ := entry_of_read firstRead
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget second scope (Lower.emitUnchecked budget first scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk .indexEq
      [(Lower.emitUnchecked budget first scope next).1,
        (Lower.emitUnchecked budget second scope
          (Lower.emitUnchecked budget first scope next).2.2).1]
      .bool [] [])
    (QuasiBorel.Hom.comp (indexEq shape) (QuasiBorel.Space.pair firstValue secondValue)) (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, entryFound, firstRead, secondRead, Option.bind_some,
          Option.map_some] <;> rfl) ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans
      (QuasiBorel.Hom.ext fun input => by
        have read := Safe.indexEqOn_apply first second safe safe.indexEq_left safe.indexEq_right
          ⟨placed input, trivial⟩
        simp only [← Safe.Meaning.meaning_apply] at read
        exact read.symm))

theorem lawful_tensorIndex [Lower.Fusion.Fusions] {source : Ctx} {shape : Shape} {element : Ty}
    (tensor : Phrase source (.val (.tensor shape element)))
    (index : Phrase source (.val (.index shape))) (tensorIH : Lawful budget tensor)
    (indexIH : Lawful budget index) : Lawful budget (Phrase.tensorIndex tensor index) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child tensorIH safe.tensorIndex_tensor lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child indexIH safe.tensorIndex_index lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, entryFound⟩ := entry_of_read firstRead
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget index scope (Lower.emitUnchecked budget tensor scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk .tensorIndex
      [(Lower.emitUnchecked budget tensor scope next).1,
        (Lower.emitUnchecked budget index scope
          (Lower.emitUnchecked budget tensor scope next).2.2).1]
      element [] [])
    (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
      (QuasiBorel.Space.pair firstValue secondValue))
    (by
      rw [opValue.eq_def]
      show pureValue _ _ _ _ _ _ = _
      simp only [pureValue.eq_def, entryFound, firstRead, secondRead, Option.bind_some,
          Option.map_some] <;> rfl)
    ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.tensorIndex_apply tensor index safe safe.tensorIndex_tensor safe.tensorIndex_index
        (placed input)).symm))

theorem lawful_dotGeneral [Lower.Fusion.Fusions] {source : Ctx}
    {lhsShape rhsShape outShape : Shape} {element : Ty} (spec : DotGeneralSpec)
    (numeric : Numeric element) (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Phrase source (.val (.tensor lhsShape element)))
    (rhs : Phrase source (.val (.tensor rhsShape element)))
    (lhsIH : Lawful budget lhs) (rhsIH : Lawful budget rhs) :
    Lawful budget (Phrase.dotGeneral spec numeric valid lhs rhs) := by
  cases numeric with
  | real d row =>
      intro safe scope next slots placed lowered found below
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
        first_child lhsIH safe.dotGeneral_lhs lowered.1 found below
      obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
          secondCounter, _⟩ :=
        child rhsIH safe.dotGeneral_rhs lowered.2 found below run counter
      obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
      obtain ⟨_, firstEntry⟩ := entry_of_read firstRead
      obtain ⟨_, secondEntry⟩ := entry_of_read secondRead
      exact finish (Extends.append run runSecond counter)
        (Lower.emitUnchecked budget rhs scope (Lower.emitUnchecked budget lhs scope next).2.2).2.2
        (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
        (.mk .dotGeneral
          [(Lower.emitUnchecked budget lhs scope next).1,
            (Lower.emitUnchecked budget rhs scope
              (Lower.emitUnchecked budget lhs scope next).2.2).1]
          (.tensor outShape (.real d)) (Lower.dotGeneralAttrs spec) [])
        (QuasiBorel.Hom.comp (dotGeneral spec (.real d row) valid.down)
          (QuasiBorel.Space.pair firstValue secondValue))
        (by
          rw [opValue.eq_def]
          show pureValue _ _ _ _ _ _ = _
          simp only [pureValue.eq_def, dotGeneralLaw, row, ↓reduceDIte,
            Lower.Quiet.dotGeneralSpec?_attrs, firstEntry, secondEntry, Option.bind_some,
            valid.down, firstRead, secondRead, Option.map_some] <;> rfl)
        ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans
          (QuasiBorel.Hom.ext fun input =>
            (Safe.Rules.dotGeneral_apply spec (.real d row) valid lhs rhs safe safe.dotGeneral_lhs
              safe.dotGeneral_rhs (placed input)).symm))

theorem lawful_scatterAdd [Lower.Fusion.Fusions] {source : Ctx}
    {targetShape updateShape : Shape} {element : Ty} (numeric : Numeric element)
    (baseTensor : Phrase source (.val (.tensor targetShape element)))
    (indices : Phrase source (.val (.tensor updateShape (.index targetShape))))
    (updates : Phrase source (.val (.tensor updateShape element)))
    (baseIH : Lawful budget baseTensor) (indicesIH : Lawful budget indices)
    (updatesIH : Lawful budget updates) :
    Lawful budget (Phrase.scatterAdd numeric baseTensor indices updates) := by
  cases numeric with
  | real d row =>
      intro safe scope next slots placed lowered found below
      simp only [phrase_walk, Bool.and_eq_true] at lowered
      obtain ⟨first, firstExtended, firstDrop, firstRun, baseReads, firstCounter, baseBelow⟩ :=
        first_child baseIH safe.scatterAdd_base lowered.1 found below
      obtain ⟨second, secondExtended, secondDrop, secondRun, idxReads, secondCounter, idxBelow⟩ :=
        child indicesIH safe.scatterAdd_indices lowered.2.1 found below firstRun firstCounter
      have bothRun := Extends.append firstRun secondRun firstCounter
      have bothCounter : (Lower.emitUnchecked budget indices scope
            (Lower.emitUnchecked budget baseTensor scope next).2.2).2.2 =
          next +
            Dialect.Op.levelsOf ((Lower.emitUnchecked budget baseTensor scope next).2.1 ++
              (Lower.emitUnchecked budget indices scope
                (Lower.emitUnchecked budget baseTensor scope next).2.2).2.1) := by
        rw [secondCounter, firstCounter, Dialect.Op.levelsOf_append]
        omega
      obtain ⟨final, thirdExtended, thirdDrop, thirdRun, ⟨updValue, updRead, updEqual⟩,
          thirdCounter, _⟩ :=
        child updatesIH safe.scatterAdd_updates lowered.2.2 found below bothRun bothCounter
      obtain ⟨idxValue, idxRead, idxEqual⟩ := idxReads.lift thirdRun idxBelow
      obtain ⟨baseValue, baseRead, baseEqual⟩ :=
        (baseReads.lift secondRun baseBelow).lift thirdRun
          (Nat.lt_of_lt_of_le baseBelow (by rw [secondCounter]; omega))
      obtain ⟨_, idxEntry⟩ := entry_of_read idxRead
      exact finish (Extends.append bothRun thirdRun bothCounter)
        (Lower.emitUnchecked budget updates scope
          (Lower.emitUnchecked budget indices scope
            (Lower.emitUnchecked budget baseTensor scope next).2.2).2.2).2.2
        (by rw [thirdCounter, bothCounter]; simp only [Dialect.Op.levelsOf_append]; omega)
        (.mk .scatterAdd
          [(Lower.emitUnchecked budget baseTensor scope next).1,
            (Lower.emitUnchecked budget indices scope
              (Lower.emitUnchecked budget baseTensor scope next).2.2).1,
            (Lower.emitUnchecked budget updates scope
              (Lower.emitUnchecked budget indices scope
                (Lower.emitUnchecked budget baseTensor scope next).2.2).2.2).1]
          (.tensor targetShape (.real d)) [] [])
        (QuasiBorel.Hom.comp (scatterAdd (.real d row))
          (QuasiBorel.Space.pair baseValue (QuasiBorel.Space.pair idxValue updValue)))
        (by
          rw [opValue.eq_def]
          show pureValue _ _ _ _ _ _ = _
          simp only [pureValue.eq_def, scatterAddLaw, row, ↓reduceDIte, baseRead, idxEntry,
            Option.bind_some, idxRead, updRead, Option.map_some] <;> rfl)
        ((comp_meaning _ (pair_meaning baseEqual (pair_meaning idxEqual updEqual))).trans
          (QuasiBorel.Hom.ext fun input =>
            (Safe.Rules.scatterAdd_apply (.real d row) baseTensor indices updates safe
              safe.scatterAdd_base safe.scatterAdd_indices safe.scatterAdd_updates
              (placed input)).symm))

theorem declared_same {domain : QuasiBorel.Space randomSource} {ty : Ty}
    (value : QuasiBorel.Hom domain (space ty)) : declared (target := ty) value = some value := by
  unfold declared
  rw [dite_eq_left rfl]

theorem lawful_roll [Lower.Fusion.Fusions] {source : Ctx} {children : Children}
    {fields : Fields children} {sort : Nat}
    (value : Phrase source (.val (Ty.layer children fields sort))) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.roll value) := by
  intro safe scope next slots placed lowered found below
  have lowered := Pure.right lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.roll_child lowered found below
  exact finish run _ counter
    (.mk .dataRoll [(Lower.emitUnchecked budget value scope next).1] (.data children fields sort) []
      [])
    (QuasiBorel.Hom.comp (Data.roll fields sort) result) (by
      rw [opValue_pure, pureValue_dataRoll]
      simp only [rollLaw_data, reading, Option.map_some] <;> rfl) ((comp_meaning _ equal).trans
      (QuasiBorel.Hom.ext fun input => by
        have reading := Safe.rollOn_apply value safe safe.roll_child ⟨placed input, trivial⟩
        simp only [← Safe.Meaning.meaning_apply] at reading
        exact reading.symm))

theorem lawful_unroll [Lower.Fusion.Fusions] {source : Ctx} {children : Children}
    {fields : Fields children} {sort : Nat} {layer : Ty}
    (value : Phrase source (.val (.data children fields sort)))
    (same : PLift (Ty.layer children fields sort = layer)) (valueIH : Lawful budget value) :
    Lawful budget (Phrase.unroll value same) := by
  obtain ⟨rfl⟩ := same
  intro safe scope next slots placed lowered found below
  have lowered := Pure.right lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.unroll_child lowered found below
  obtain ⟨_, entryFound⟩ := entry_of_read reading
  exact finish run _ counter
    (.mk .dataUnroll [(Lower.emitUnchecked budget value scope next).1]
      (Ty.layer children fields sort) [] [])
    (QuasiBorel.Hom.comp (Data.unroll fields sort) result) (by
      rw [opValue_pure, pureValue_dataUnroll]
      simp only [unrollLaw_data, entryFound, Option.bind_some, ↓reduceDIte, reading,
          Option.map_some] <;> rfl) ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext
            fun input => by
              have reading :=
                Safe.unrollOn_apply value safe safe.unroll_child ⟨placed input, trivial⟩
              simp only [← Safe.Meaning.meaning_apply] at reading
              exact reading.symm))

theorem lawful_fold [Lower.Fusion.Fusions] {source : Ctx} {children : Children}
    {fields : Fields children} {results : List Ty} {sort : Nat} {result : Ty}
    (algebra : Phrase source (.val (Ty.algebra fields results)))
    (tree : Phrase source (.val (.data children fields sort)))
    (same : PLift (results.getD sort .unit = result)) (algebraIH : Lawful budget algebra)
    (treeIH : Lawful budget tree) : Lawful budget (Phrase.fold algebra tree same) := by
  obtain ⟨rfl⟩ := same
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true, beq_iff_eq] at lowered
  obtain ⟨middle, extended, drop, run, algebraReads, counter, algebraBelow⟩ :=
    first_child algebraIH safe.fold_algebra lowered.2.2.1 found below
  obtain ⟨final, second, secondDrop, runTree, ⟨treeValue, treeRead, treeEqual⟩,
      treeCounter, _⟩ :=
    child treeIH safe.fold_tree lowered.2.2.2 found below run counter
  obtain ⟨algebraValue, algebraRead, algebraEqual⟩ := algebraReads.lift runTree algebraBelow
  obtain ⟨_, treeEntry⟩ := entry_of_read treeRead
  obtain ⟨_, algebraEntry⟩ := entry_of_read algebraRead
  exact finish (Extends.append run runTree counter)
    (Lower.emitUnchecked budget tree scope (Lower.emitUnchecked budget algebra scope next).2.2).2.2
    (by rw [treeCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk .dataFold
      [(Lower.emitUnchecked budget algebra scope next).1,
        (Lower.emitUnchecked budget tree scope
          (Lower.emitUnchecked budget algebra scope next).2.2).1]
      (results.getD sort .unit) [] [])
    (QuasiBorel.Hom.comp (Data.fold fields results sort)
      (QuasiBorel.Space.pair treeValue algebraValue))
    (by
      rw [opValue_pure, pureValue_dataFold]
      simp only [foldLaw_data, treeEntry, algebraEntry, Option.bind_some,
          Semantics.Data.algebraResults_algebra fields lowered.1, ↓reduceDIte, algebraRead,
          treeRead, Option.map_some] <;> rfl) ((comp_meaning _
        (pair_meaning treeEqual algebraEqual)).trans
      (QuasiBorel.Hom.ext fun input => by
        have reading := Safe.foldOn_apply algebra tree safe safe.fold_algebra safe.fold_tree
          ⟨placed input, trivial⟩
        simp only [← Safe.Meaning.meaning_apply] at reading
        exact reading.symm))

theorem reduceLaw_read {slots : Slots} {shape : Shape} {element : Ty} (op : Reduction)
    (numeric : Numeric element) {level : Nat}
    {value : QuasiBorel.Hom (environment (context slots)) (space (.tensor shape element))}
    (found : read slots level (.tensor shape element) = some value) :
    reduceLaw slots op level element =
      some (QuasiBorel.Hom.comp (reduce shape op numeric) value) := by
  obtain ⟨_, reading⟩ := entry_of_read found
  cases numeric <;>
    simp_all only [reduceLaw, Option.bind_some, reductionType_tensor_real, Option.map_some,
      ↓reduceDIte]

theorem opValue_reduction (op : Reduction) (slots : Slots) (next : Nat) (operands : List Nat)
    (result : Ty) (attributes : List (String × Dialect.Attr)) :
    opValue slots next (.mk (Dialect.Mnemonic.reduction op) operands result attributes []) =
      pureValue slots (Dialect.Mnemonic.reduction op) operands result attributes [] := by
  cases op <;> (rw [opValue.eq_def]; try rfl)

theorem pureValue_reduction (op : Reduction) (slots : Slots) (level : Nat) (result : Ty) :
    pureValue slots (Dialect.Mnemonic.reduction op) [level] result [] [] =
      reduceLaw slots op level result := by
  cases op <;> rfl

theorem lawful_reduce [Lower.Fusion.Fusions] {source : Ctx} {shape : Shape} {element : Ty}
    (op : Reduction) (numeric : Numeric element)
    (tensor : Phrase source (.val (.tensor shape element))) (tensorIH : Lawful budget tensor) :
    Lawful budget (Phrase.reduce op numeric tensor) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child tensorIH safe.reduce_child lowered found below
  exact finish run _ counter
    (.mk (Dialect.Mnemonic.reduction op) [(Lower.emitUnchecked budget tensor scope next).1] element
      [] [])
    (QuasiBorel.Hom.comp (reduce shape op numeric) result)
    (by rw [opValue_reduction, pureValue_reduction, reduceLaw_read op numeric reading] <;> rfl)
    ((comp_meaning _ equal).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Values.reduce_apply op numeric tensor safe safe.reduce_child (placed input)).symm))

theorem natural_cons (slot : Slot) (slots : Slots) (level : Nat) :
    natural (slot :: slots) level =
      bif slot.level == level then slot.natural else natural slots level := by
  unfold natural
  rw [List.find?_cons]
  cases slot.level == level <;> rfl

theorem naturalOf_value (value : Nat) : naturalOf [("value", .int (value : Int))] = some value := by
  simp [naturalOf, Dialect.Read.attribute?, Dialect.Attr.int?]

theorem opValue_naturalOp (slots : Slots) (next value : Nat) :
    opValue slots next (Lower.naturalOp value) = some (QuasiBorel.Hom.constant _ _ value) := by
  unfold Lower.naturalOp
  rw [opValue.eq_def]
  show pureValue _ _ _ _ _ _ = _
  simp only [pureValue.eq_def, naturalOf_value, Option.map_some] <;> rfl

theorem levelsOf_naturals (coordinates : List Nat) :
    Dialect.Op.levelsOf (coordinates.map Lower.naturalOp) = coordinates.length := by
  induction coordinates with
  | nil => rfl
  | cons coordinate rest induction =>
      show (Lower.naturalOp coordinate).levels + Dialect.Op.levelsOf (rest.map Lower.naturalOp) =
        rest.length + 1
      rw [induction]
      show 1 + 0 + rest.length = rest.length + 1
      omega

theorem naturals_run (coordinates : List Nat) :
    ∀ (slots : Slots) (next : Nat),
      ∃ (final : Slots)
        (extended : QuasiBorel.Hom (environment (context slots)) (environment (context final)))
        (drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))),
        Extends slots next (coordinates.map Lower.naturalOp) final extended drop ∧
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
        induction (Slot.of next (Lower.naturalOp coordinate) :: slots) (next + 1)
      refine ⟨final, _, _,
        Extends.append
          (Extends.single slots next (Lower.naturalOp coordinate) _
            (opValue_naturalOp slots next coordinate))
          run rfl,
        ?_, ?_⟩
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
        rw [show (next == level) = false
            from Bool.eq_false_iff.mpr fun same => by have := beq_iff_eq.mp same; omega]
        rfl

theorem indexPoint_range (slots : Slots) :
    (shape : Shape) →
      (value : Shape.Index shape) →
      (next : Nat) →
      (∀ k,
        k < shape.length → natural slots (next + k) = (Lower.indexCoordinates shape value)[k]?) →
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
      simp only [head, Option.bind_some, dite_eq_left coordinate.isLt, later, Option.map_some] <;>
        rfl

theorem lawful_literalIndex [Lower.Fusion.Fusions] {source : Ctx} (shape : Shape)
    (value : Shape.Index shape) :
    Lawful budget (Phrase.literal (context := source) (.index shape) value) := by
  intro safe scope next slots placed _ _ _
  obtain ⟨final, extended, drop, run, written, _⟩ :=
    naturals_run (Lower.indexCoordinates shape value) slots next
  have length := Lower.indexCoordinates_length shape value
  exact finish run (next + shape.length)
    (by rw [levelsOf_naturals, length])
    (.mk .index (List.range' next shape.length) (.index shape) [] [])
    (QuasiBorel.Hom.constant _ _ value) (by
      rw [opValue.eq_def]
      show (indexPoint final (List.range' next shape.length) shape).map _ = _
      rw [indexPoint_range final shape value next (fun k below =>
          written k (by omega))] <;> rfl)
    (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.literal_apply (.index shape) value safe (placed input)).symm)

def scalarAgreementAlgebra :
    TyFold.Algebra
      (fun ty =>
        (kind : LiteralForm .entry ty) →
          (value : kind.Carrier) →
          scalarPoint ty (Lower.scalarAttr kind value) = some (literalPoint kind value))
      (fun _ => True) (fun _ => True) where
  unit := by intro kind; cases kind
  bool := by intro kind; cases kind; intro value; rfl
  atom := by intro kind; cases kind
  nat := by
    intro kind
    cases kind
    intro value
    simp [scalarPoint_nat, Lower.scalarAttr_nat, Dialect.Attr.int?, literalPoint]
  real := by
    intro domain kind
    cases kind
    intro value
    simp only [scalarPoint_real, Lower.scalarAttr_real, Lower.Quiet.rational?_rationalAttr,
      Option.bind_some, dite_eq_left value.property]
  index := by
    intro shape kind
    cases kind
    intro value
    exact Lower.Quiet.readCoordinates_indexCoordinates shape value
  product := by
    intro left right first second kind
    cases kind with
    | product leftForm rightForm =>
        intro value
        simp only [scalarPoint_product, Lower.scalarAttr_product, first leftForm value.1,
          second rightForm value.2, Option.bind_some, Option.map_some]
        rfl
  sum := by intro left right first second kind; cases kind
  arrow := by intro left right first second kind; cases kind
  tensor := by
    intro shape element reading kind
    cases kind with
    | tensor _ form =>
        intro value
        obtain ⟨table, read, related⟩ := Lower.Quiet.readTensorWith_attributes (Lower.scalarAttr form)
          (scalarPoint _) (fun stored value => stored = literalPoint form value)
          (fun value => ⟨literalPoint form value, reading form value, rfl⟩) shape value
        have same : table = fun index => literalPoint form (value.apply index) := funext related
        simp only [scalarPoint_tensor, Lower.scalarAttr_tensor, read, Option.map_some, same]
        rfl
  thunk := by intro grade result reading kind; cases kind
  data := by intro children fields sort reading kind; cases kind
  fieldsNil := trivial
  fieldsCons := fun _ _ _ _ => trivial
  listNil := trivial
  listCons := fun _ _ _ _ => trivial

theorem scalarPoint_scalarAttr {ty : Ty} (kind : LiteralForm .entry ty) (value : kind.Carrier) :
    scalarPoint ty (Lower.scalarAttr kind value) = some (literalPoint kind value) :=
  TyFold.walk scalarAgreementAlgebra ty kind value

theorem tensorPoint_entries {ty : Ty} (kind : LiteralForm .entry ty) (shape : Shape)
    (value : Shape.Curried shape kind.Carrier) :
    tensorPoint ty shape (Lower.tensorEntries kind shape value) = some fun index =>
      literalPoint kind (value.apply index) := by
  obtain ⟨table, read, related⟩ := Lower.Quiet.readTensorWith_attributes (Lower.scalarAttr kind)
    (scalarPoint ty) (fun stored value => stored = literalPoint kind value)
    (fun value => ⟨literalPoint kind value, scalarPoint_scalarAttr kind value, rfl⟩) shape value
  exact read.trans (congrArg some (funext related))

theorem attribute?_single (name : String) (value : Dialect.Attr) :
    Dialect.Read.attribute? [(name, value)] name = some value := by
  simp [Dialect.Read.attribute?]

theorem lawful_nullary [Lower.Fusion.Fusions] {source : Ctx} {result : Ty} (op : NullaryOp result) :
    Lawful budget (Phrase.nullary (context := source) op) := by
  cases op with
  | pi =>
      intro safe scope next slots placed _ _ _
      have zero :=
        Extends.single slots next (.mk .real [] (.real .all) (Lower.rational 0) [])
          (QuasiBorel.Hom.constant _ _
            (literalPoint (LiteralForm.real (place := .top) .all) (⟨0, rfl⟩ : RatIn .all)))
          (by
            rw [opValue.eq_def]
            show pureValue _ _ _ _ _ _ = _
            simp only [pureValue.eq_def, Domain.HoldsRat] <;> rfl)
      exact finish zero (next + 1)
        (by simp [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf])
        (.mk .realPi [next] (.real .positive) [] []) (QuasiBorel.Hom.constant _ _ (nullaryValue .pi))
        (by rw [opValue.eq_def]; rfl) (QuasiBorel.Hom.ext fun input => by
          have read := Safe.nullaryOn_apply _ safe ⟨placed input, trivial⟩
          simp only [← Safe.Meaning.meaning_apply] at read
          exact read.symm)
  | positions shape =>
      intro safe scope next slots placed _ _ _
      exact finish (Extends.nil slots next) next (by simp [Dialect.Op.levelsOf])
        (.mk .positions [] (.list (.index shape)) [] [])
        (QuasiBorel.Hom.constant _ _ (nullaryValue (.positions shape)))
        (by rw [opValue_pure, pureValue_positions, positionsLaw_list] <;> rfl)
        (QuasiBorel.Hom.ext fun input => by
          have read := Safe.nullaryOn_apply _ safe ⟨placed input, trivial⟩
          simp only [← Safe.Meaning.meaning_apply] at read
          exact read.symm)

theorem lawful_literalTensor [Lower.Fusion.Fusions] {source : Ctx} (shape : Shape) {element : Ty}
    (kind : LiteralForm .entry element) (value : (LiteralForm.tensor shape kind).Carrier) :
    Lawful budget (Phrase.literal (context := source) (.tensor shape kind) value) := by
  intro safe scope next slots placed lowered _ _
  simp only [phrase_walk, LiteralForm.lowered] at lowered
  exact finish (Extends.nil slots next) next
    (by simp [Dialect.Op.levelsOf])
    (.mk .tensor [] (.tensor shape element) [("entries", Lower.tensorEntries kind shape value)] [])
    (QuasiBorel.Hom.constant _ _ (ofIndex fun index => literalPoint kind (value.apply index))) (by
      rw [opValue.eq_def]
      show ((Dialect.Read.attribute? [("entries", Lower.tensorEntries kind shape value)]
              "entries").bind
            (tensorPoint element shape)).map
          _ = _
      rw [attribute?_single, Option.bind_some, tensorPoint_entries kind shape value] <;> rfl)
    (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.literal_apply (.tensor shape kind) value safe (placed input)).symm)

theorem lawful_indexArith [Lower.Fusion.Fusions] {source : Ctx} {n m : Nat} (op : IndexArith)
    (left : Phrase source (.val (.index [n]))) (right : Phrase source (.val (.index [m])))
    (leftIH : Lawful budget left) (rightIH : Lawful budget right) :
    Lawful budget (Phrase.indexArith op left right) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child leftIH safe.indexArith_left lowered.1 found below
  obtain ⟨final, second', secondDrop, runSecond, ⟨secondValue, secondRead, secondEqual⟩,
      secondCounter, _⟩ :=
    child rightIH safe.indexArith_right lowered.2 found below run counter
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runSecond firstBelow
  obtain ⟨_, firstEntry⟩ := entry_of_read firstRead
  obtain ⟨_, secondEntry⟩ := entry_of_read secondRead
  exact finish (Extends.append run runSecond counter)
    (Lower.emitUnchecked budget right scope (Lower.emitUnchecked budget left scope next).2.2).2.2
    (by rw [secondCounter, counter, Dialect.Op.levelsOf_append]; omega)
    (.mk (Dialect.Mnemonic.indexArith op)
      [(Lower.emitUnchecked budget left scope next).1,
        (Lower.emitUnchecked budget right scope (Lower.emitUnchecked budget left scope next).2.2).1]
      (Checked n) [] [])
    (QuasiBorel.Hom.comp (indexArith op) (QuasiBorel.Space.pair firstValue secondValue)) (by
      rw [opValue.eq_def]
      cases op <;>
        simp only [Dialect.Mnemonic.indexArith, pureValue.eq_def, indexLaw, firstEntry, secondEntry,
          firstRead, secondRead, Option.bind_some, declared_same] <;>
        rfl) ((comp_meaning _ (pair_meaning firstEqual secondEqual)).trans (QuasiBorel.Hom.ext
          fun input => by
            have read := Safe.indexArithOn_apply op left right safe safe.indexArith_left
              safe.indexArith_right ⟨placed input, trivial⟩
            simp only [← Safe.Meaning.meaning_apply] at read
            exact read.symm))

theorem lawful_argsNil [Lower.Fusion.Fusions] {source : Ctx} :
    Lawful budget (Phrase.argsNil (context := source)) := by
  intro _ scope next slots placed _ _ _
  exact ⟨slots, _, _, QuasiBorel.Space.terminate _, Extends.nil slots next, rfl, rfl, rfl⟩

theorem lawful_argsCons [Lower.Fusion.Fusions] {source : Ctx} {ty : Ty} {types : List Ty}
    (first : Phrase source (.val ty)) (rest : Phrase source (.args types))
    (firstIH : Lawful budget first) (restIH : Lawful budget rest) :
    Lawful budget (Phrase.argsCons first rest) := by
  intro safe scope next slots placed lowered found below
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  obtain ⟨middle, extended, drop, run, firstReads, counter, firstBelow⟩ :=
    first_child firstIH safe.argsCons_first lowered.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have grown : ∀ level ∈ scope, level < (Lower.emitUnchecked budget first scope next).2.2 := fun level member => by
    have := below level member
    omega
  obtain ⟨final, second, secondDrop, restValue, runRest, restPlace, restEqual, restLength⟩ :=
    restIH safe.argsCons_rest scope _ middle _ lowered.2 placedMiddle grown
  obtain ⟨firstValue, firstRead, firstEqual⟩ := firstReads.lift runRest firstBelow
  have restMeaning : QuasiBorel.Hom.comp restValue (QuasiBorel.Hom.comp second extended) =
      QuasiBorel.Hom.comp (Safe.Meaning.meaning rest safe.argsCons_rest) placed := by
    show QuasiBorel.Hom.comp (QuasiBorel.Hom.comp restValue second) extended = _
    rw [restEqual]
    show QuasiBorel.Hom.comp (Safe.Meaning.meaning rest safe.argsCons_rest)
        (QuasiBorel.Hom.comp placed (QuasiBorel.Hom.comp drop extended)) = _
    rw [run.2.1]
    rfl
  refine ⟨final, _, _, QuasiBorel.Space.pair firstValue restValue,
    Extends.append run runRest counter, ?_,
    (pair_meaning firstEqual restMeaning).trans (QuasiBorel.Hom.ext fun input =>
      (Safe.Rules.argsCons_apply first rest safe safe.argsCons_first safe.argsCons_rest
        (placed input)).symm),
    ?_⟩
  · show place final (ty :: types)
        ((Lower.emitUnchecked budget first scope next).1 ::
          (Lower.emitUnchecked budget rest scope
            (Lower.emitUnchecked budget first scope next).2.2).1) = _
    rw [place_cons, firstRead, Option.bind_some, restPlace] <;> rfl
  · show ((Lower.emitUnchecked budget first scope next).1 ::
        (Lower.emitUnchecked budget rest scope
          (Lower.emitUnchecked budget first scope next).2.2).1).length = types.length + 1
    rw [List.length_cons, restLength]

theorem finishCode {slots final : Slots} {next : Nat} {ops : List Dialect.Op}
    {extended : QuasiBorel.Hom (environment (context slots)) (environment (context final))}
    {drop : QuasiBorel.Hom (environment (context final)) (environment (context slots))}
    (run : Extends slots next ops final extended drop) (quiet : ∀ op ∈ ops, Lower.Quiet op)
    (level : Nat) (counter : level = next + Dialect.Op.levelsOf ops) (op : Dialect.Op) (after : Nat)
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
          (continuation : (after : Slots) →
            Nat →
            Option (QuasiBorel.Hom (environment (context after)) (laws .sfin codomain)))
          (kernel : QuasiBorel.Hom (environment (op.result :: context slots))
            (laws .sfin codomain)),
          continuation final' after =
              some (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.pair result drop')) →
            opsLaw .sfin slots next (ops ++ [op]) continuation =
              some (Laws.bindContext .sfin meaning
                (QuasiBorel.Hom.comp kernel (QuasiBorel.Space.swap _ _))) := by
  subst counter
  subst afterEq
  refine ⟨Slot.of (next + Dialect.Op.levelsOf ops) op :: final,
    QuasiBorel.Hom.comp drop
      (QuasiBorel.Space.second (space op.result) (environment (context final))),
    QuasiBorel.Space.first _ _, read_cons_self _ _, fun other below ty => ?_,
    fun continuation kernel reads => ?_⟩
  · rw [read_cons_ne _ _ _ _
        (by show other ≠ next + Dialect.Op.levelsOf ops; omega), run.2.2 other below ty]
    rcases read slots other ty with _ | value
    · rfl
    · rfl
  · rw [opsLaw_append, opsLaw_quiet _ _ _ ops quiet, run.1]
    show (opsLaw .sfin final (next + Dialect.Op.levelsOf ops) [op] continuation).map _ = _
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

theorem lawful_ret [Lower.Fusion.Fusions] {source : Ctx} {ty : Ty} (value : Phrase source (.val ty))
    (valueIH : Lawful budget value) : Lawful budget (Phrase.ret value) := by
  intro safe lowered scope next slots placed _ found below
  simp only [phrase_walk] at lowered
  obtain ⟨final, extended, drop, run, ⟨result, reading, equal⟩, counter, _⟩ :=
    first_child valueIH safe.ret_value lowered found below
  exact finishCode run (Lower.Quiet.emit_quiet (budget := budget) value scope next) _ counter
    (.mk .ret [(Lower.emitUnchecked budget value scope next).1] ty [] []) _ rfl
    (QuasiBorel.Hom.comp (Laws.unit .sfin _) result) (by
      rw [opLaw_quiet .sfin _ _ _ (by simp [Lower.Quiet, Dialect.Op.mnemonic]), opValue.eq_def]
      show (pureValue _ _ _ _ _ _).map _ = _
      simp only [pureValue.eq_def]
      show Option.map _ (read final (Lower.emitUnchecked budget value scope next).1 ty) = _
      rw [reading]
      try rfl) ((unit_meaning equal).trans (QuasiBorel.Hom.ext fun input => by
        have read := Safe.ret_apply value safe ⟨placed input, trivial⟩
        simp only [← Safe.Meaning.meaning_apply] at read
        exact congrArg (Laws.embed .prob (space ty)) read.symm))

theorem lawful_prim [Lower.Fusion.Fusions] {source : Ctx} (primitive : Prim)
    (arguments : Phrase source (.args primitive.parameters))
    (argumentsIH : Lawful budget arguments) : Lawful budget (Phrase.prim primitive arguments) := by
  intro safe lowered scope next slots placed _ found below
  simp only [phrase_walk] at lowered
  obtain ⟨final, extended, drop, argumentsValue, run, placeArguments, equal, length⟩ :=
    argumentsIH safe.prim_arguments scope next slots placed lowered found below
  have emitted := Lower.Wellformed.emit_lowerable_scoped (budget := budget) arguments scope next
    (Lower.Fragment.lowerable_of_lowered arguments lowered)
    (place_long slots source scope placed found) below
  have quiet := Lower.Quiet.emit_quiet (budget := budget) arguments scope next
  cases primitive with
  | uniform =>
      have levelsEq : (Lower.emitUnchecked budget arguments scope next).1 = [] :=
        List.eq_nil_of_length_eq_zero length
      exact finishCode run quiet _ emitted.2.1
        (.mk .uniform (Lower.emitUnchecked budget arguments scope next).1 (.real .unitInterval) []
          [])
        _ rfl
        (QuasiBorel.Hom.comp (Laws.widenLeft .prob .sfin _)
          (QuasiBorel.Hom.comp (primitiveValue .uniform) (QuasiBorel.Space.terminate _)))
        (by rw [levelsEq, opLaw.eq_def])
        (QuasiBorel.Hom.ext fun input =>
          congrArg (Laws.embed .prob _)
            (Safe.Rules.prim_apply _ arguments safe safe.prim_arguments (placed input)).symm)
  | require requirement =>
      cases requirement with
      | positiveTotal shape =>
          obtain ⟨weights, levelsEq⟩ :
              ∃ weights, (Lower.emitUnchecked budget arguments scope next).1 = [weights] := by
            rcases levels : (Lower.emitUnchecked budget arguments scope next).1 with
              _ | ⟨weights, _ | ⟨other, rest⟩⟩
            · rw [levels] at length
              simp at length
            · exact ⟨weights, rfl⟩
            · rw [levels] at length
              simp at length
          rw [levelsEq, place_cons] at placeArguments
          obtain ⟨table, tableRead, argumentsEq⟩ :
              ∃ table, read final weights (.tensor shape (.real .nonneg)) = some table ∧
                argumentsValue = QuasiBorel.Space.pair table (QuasiBorel.Space.terminate _) := by
            rcases tableRead : read final weights (.tensor shape (.real .nonneg)) with _ | table
            · rw [tableRead] at placeArguments
              cases placeArguments
            · rw [tableRead] at placeArguments
              exact ⟨table, rfl, (Option.some.inj placeArguments).symm⟩
          subst argumentsEq
          exact finishCode run quiet _ emitted.2.1
            (.mk .requirePositiveTotal (Lower.emitUnchecked budget arguments scope next).1
              (.tensor shape (.real .nonneg)) [] [])
            _ rfl
            (QuasiBorel.Hom.comp (Laws.embed .prob _)
              (QuasiBorel.Hom.comp (primitiveValue (.require (.positiveTotal shape)))
                (QuasiBorel.Space.pair table (QuasiBorel.Space.terminate _))))
            (by
              rw [levelsEq, opLaw_quiet .sfin _ _ _
                  (by simp [Lower.Quiet, Dialect.Op.mnemonic]), opValue.eq_def]
              simp only [pureValue.eq_def, tableRead]
              congr 1) (by
                show QuasiBorel.Hom.comp (Laws.embed .prob _)
                    (QuasiBorel.Hom.comp (primitiveValue (.require (.positiveTotal shape)))
                      (QuasiBorel.Hom.comp
                        (QuasiBorel.Space.pair table (QuasiBorel.Space.terminate _)) extended)) = _
                rw [equal]
                exact QuasiBorel.Hom.ext fun input =>
                  congrArg (Laws.embed .prob _)
                    (Safe.Rules.prim_apply _ arguments safe safe.prim_arguments
                      (placed input)).symm)

/-- A bind of a returned value into a body a registered lawful fusion reads lowers
to the fusion's operation on the value, which has the bind's law. -/
@[trust_claim] theorem lawful_fused [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {source : Ctx} {bound : Ty} {grade : Grade} {result : Ty} (weights : Val source bound)
    (body : Code (bound :: source) grade result) {fused : Lower.Fusion.Fused result}
    (fusedFound : Lower.Fusion.Fusions.fused? body = some fused)
    (weightsIH : Lawful budget weights) :
    Lawful budget (Phrase.bind (Phrase.ret weights) body) := by
  obtain ⟨bodyLowered, kernel, opEq, bodyEq⟩ := Lower.Fusion.Fusions.lawful_of_fused fusedFound
  intro safe lowered scope next slots placed _ found below
  have native : weights.lowered = true := by
    simp only [phrase_walk, Bool.and_eq_true] at lowered
    first
      | exact lowered.1
      | simpa only [phrase_walk] using lowered.1
  have weightsSafe := Safety.lowered_safe weights native Probability.Measure.Set.univ
  have bodySafe := Safety.lowered_safe body bodyLowered Probability.Measure.Set.univ
  obtain ⟨final, extended, drop, run, ⟨value, reading, equal⟩, counter, _⟩ :=
    first_child weightsIH weightsSafe native found below
  simp only [Lower.emit_bind_of_fused budget weights body fusedFound]
  refine finishCode run (Lower.Quiet.emit_quiet (budget := budget) weights scope next) _ counter
    (fused.op (Lower.emitUnchecked budget weights scope next).1) _ rfl
    (QuasiBorel.Hom.comp kernel value) ?_ ?_
  · rw [opEq, reading]
    rfl
  · apply QuasiBorel.Hom.ext
    intro input
    have atWeights := hom_apply equal input
    change value (extended input) = Safe.Meaning.meaning weights weightsSafe (placed input) at atWeights
    show kernel (value (extended input)) =
      Laws.embed grade (space result)
        (Safe.Meaning.meaning (Phrase.bind (Phrase.ret weights) body) safe (placed input))
    rw [Safe.Equations.bind_ret_apply weights body safe weightsSafe bodySafe, bodyEq bodySafe]
    exact congrArg (fun point => kernel point) atWeights

theorem lawful_of_refused [Lower.Fusion.Fusions] {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (refused : phrase.lowered = false) :
    Lawful budget phrase := by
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

theorem CodeLawful.of_eq [Lower.Fusion.Fusions] {source : Ctx} {grade : Grade} {ty : Ty}
    {code : Phrase source (.code grade ty)}
    {law law' : QuasiBorel.Hom (environment source) (laws .sfin (space ty))}
    (lawful : CodeLawful budget code law) (equal : law = law') : CodeLawful budget code law' :=
  equal ▸ lawful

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
      (Laws.bindContext .sfin source (QuasiBorel.Hom.comp body (QuasiBorel.Space.swap inner first))
        (placed point))
      _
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

theorem codeLawful_bind [Lower.Fusion.Fusions] {source : Ctx} {first result : Ty}
    {left right : Grade} (sourcePhrase : Phrase source (.code left first))
    (body : Phrase (first :: source) (.code right result))
    (miss : Lower.Fusion.Fusions.fuses (.bind sourcePhrase body) = false)
    {sourceMeaning : QuasiBorel.Hom (environment source) (laws .sfin (space first))}
    {bodyMeaning : QuasiBorel.Hom (environment (first :: source)) (laws .sfin (space result))}
    (sourceLawful : CodeLawful budget sourcePhrase sourceMeaning)
    (bodyLawful : CodeLawful budget body bodyMeaning) :
    CodeLawful budget (Phrase.bind sourcePhrase body)
      (Laws.bindContext .sfin sourceMeaning
        (QuasiBorel.Hom.comp bodyMeaning (QuasiBorel.Space.swap _ _))) := by
  intro scope next slots placed lowerable found below
  simp only [Lower.emit_bind_of_miss _ _ _ miss]
  simp only [phrase_walk, Bool.and_eq_true] at lowerable
  obtain ⟨middle, sourceDrop, sourceResult, sourceRead, sourceFrame, sourceLaw⟩ :=
    sourceLawful scope next slots placed lowerable.1 found below
  have sourceEmitted := Lower.Wellformed.emit_lowerable_scoped (budget := budget) sourcePhrase scope
    next lowerable.1 (place_long slots source scope placed found) below
  have bodyPlaced : place middle (first :: source)
        ((Lower.emitUnchecked budget sourcePhrase scope next).1 :: scope) =
      some (QuasiBorel.Space.pair sourceResult (QuasiBorel.Hom.comp placed sourceDrop)) := by
    rw [place_cons, place_frame sourceDrop sourceFrame source scope below, found]
    simp only [sourceRead, Option.bind_some, Option.map_some] <;> rfl
  have bodyBelow : ∀ level : Nat,
      level ∈ (Lower.emitUnchecked budget sourcePhrase scope next).1 :: scope →
        level < (Lower.emitUnchecked budget sourcePhrase scope next).2.2 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with same | member
    · rw [same]
      exact sourceEmitted.2.2
    · have := below level member
      have := sourceEmitted.growth
      omega
  obtain ⟨final, bodyDrop, bodyResult, bodyRead, bodyFrame, bodyLaw⟩ :=
    bodyLawful ((Lower.emitUnchecked budget sourcePhrase scope next).1 :: scope)
      (Lower.emitUnchecked budget sourcePhrase scope next).2.2 middle _ lowerable.2 bodyPlaced bodyBelow
  refine ⟨final, QuasiBorel.Hom.comp sourceDrop bodyDrop, bodyResult, bodyRead, ?_, ?_⟩
  · intro other otherBelow ty
    have := sourceEmitted.growth
    rw [bodyFrame other
        (by show other < (Lower.emitUnchecked budget sourcePhrase scope next).2.2; omega) ty,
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
    show opsLaw .sfin slots next
        ((Lower.emitUnchecked budget sourcePhrase scope next).2.1 ++
          (Lower.emitUnchecked budget body
            ((Lower.emitUnchecked budget sourcePhrase scope next).1 :: scope)
            (Lower.emitUnchecked budget sourcePhrase scope next).2.2).2.1)
        continuation = _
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
            Laws.bindContext
              (parameter := QuasiBorel.Space.product (space first) (environment (context slots)))
              .sfin _ _ (sourceResult point, sourceDrop point)
          rw [Laws.bindContext_apply, Laws.bindContext_apply]
          rfl)))]
    exact congrArg some (bindContext_assoc sourceMeaning bodyMeaning placed kernel)

theorem embed_interpret_bind {source : Ctx} {first result : Ty} {left right : Grade}
    (sourcePhrase : Phrase source (.code left first))
    (body : Phrase (first :: source) (.code right result))
    (safe : Safe (Phrase.bind sourcePhrase body) Probability.Measure.Set.univ)
    (sourceSafe : Safe sourcePhrase Probability.Measure.Set.univ)
    (bodySafe : Safe body Probability.Measure.Set.univ) :
    Laws.bindContext .sfin
        (QuasiBorel.Hom.comp (Laws.embed left (space first))
          (Safe.Meaning.meaning sourcePhrase sourceSafe))
        (QuasiBorel.Hom.comp
          (QuasiBorel.Hom.comp (Laws.embed right (space result))
            (Safe.Meaning.meaning body bodySafe))
          (QuasiBorel.Space.swap _ _)) =
      QuasiBorel.Hom.comp (Laws.embed (Grade.join left right) (space result))
        (Safe.Meaning.meaning (Phrase.bind sourcePhrase body) safe) := by
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact (Safe.Meaning.bind_embed_everywhere sourcePhrase body safe sourceSafe bodySafe point).symm

theorem lawful_bind [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {source : Ctx}
    {first result : Ty} {left right : Grade} (sourcePhrase : Phrase source (.code left first))
    (body : Phrase (first :: source) (.code right result)) (sourceIH : Lawful budget sourcePhrase)
    (bodyIH : Lawful budget body)
    (returnedIH : Lower.Fragment.WithReturned (fun _ _ phrase => Lawful budget phrase)
      sourcePhrase) : Lawful budget (Phrase.bind sourcePhrase body) := by
  have ordinary (miss : Lower.Fusion.Fusions.fuses (.bind sourcePhrase body) = false) : Lawful
      budget (.bind sourcePhrase body) := by
    intro safe lowered
    simp only [phrase_walk, Bool.and_eq_true] at lowered
    have sourceSafe := Safety.lowered_safe sourcePhrase lowered.1 Probability.Measure.Set.univ
    have bodySafe := Safety.lowered_safe body lowered.2 Probability.Measure.Set.univ
    exact (codeLawful_bind sourcePhrase body miss (sourceIH sourceSafe lowered.1)
        (bodyIH bodySafe lowered.2)).of_eq
      (embed_interpret_bind sourcePhrase body safe sourceSafe bodySafe)
  cases sourcePhrase with
  | ret weights =>
      cases found : Lower.Fusion.Fusions.fused? body with
      | none => exact ordinary (by simp [Lower.Fusion.Fusions.fuses_ret, found])
      | some fused => exact lawful_fused weights body found returnedIH
  | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))

theorem regionLaw_lawful [Lower.Fusion.Fusions] {source : Ctx} {argument result : Ty}
    {grade : Grade} {body : Phrase (argument :: source) (.code grade result)}
    {meaning : QuasiBorel.Hom (environment (argument :: source)) (laws .sfin (space result))}
    (bodyLawful : CodeLawful budget body meaning) (lowerable : Lower.Fragment.Lowerable body = true)
    {slots : Slots} {next start : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < next)
    (counter : start = next + 1) :
    regionLaw .sfin slots next
        (.mk (some argument) (Lower.emitUnchecked budget body (next :: scope) start).2.1
          (Lower.emitUnchecked budget body (next :: scope) start).1)
        argument result =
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
  show opsLaw .sfin _ (next + 1) (Lower.emitUnchecked budget body (next :: scope) (next + 1)).2.1
      _ = _
  rw [law _
      (QuasiBorel.Hom.comp (Laws.unit .sfin (space result))
        (QuasiBorel.Space.first (space result)
          (environment (context (⟨next, argument, none⟩ :: slots)))))
      (by
        show (read final (Lower.emitUnchecked budget body (next :: scope) (next + 1)).1 result).map
            _ = _
        rw [reading]
        rfl)]
  congr 1
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact Laws.bind_unit .sfin _

theorem comp_sumCases {context : Ctx} {left right : Ty}
    {codomain target : QuasiBorel.Space randomSource} (after : QuasiBorel.Hom codomain target)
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
    (attributes : List (String × Dialect.Attr)) (leftOps rightOps : List Dialect.Op)
    (leftLevel rightLevel : Nat) :
    opLaw .sfin slots next
        (.mk .codeCase [scrutinee] result attributes
          [.mk (some left) leftOps leftLevel, .mk (some right) rightOps rightLevel]) =
      (read slots scrutinee (.sum left right)).bind fun value =>
        (regionLaw .sfin slots (next + 1) (.mk (some left) leftOps leftLevel) left result).bind
          fun first =>
            (regionLaw .sfin slots
                (next + 1 + Dialect.Region.levels (.mk (some left) leftOps leftLevel))
                (.mk (some right) rightOps rightLevel) right result).map
              fun second => sumCases value first second := by
  rw [opLaw.eq_def]
  try rfl

theorem codeLawful_sumCases [Lower.Fusion.Fusions] {source : Ctx} {left right result : Ty}
    {grade : Grade} (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (scrutineeIH : Lawful budget scrutinee) (safe : Safe scrutinee Probability.Measure.Set.univ)
    {leftMeaning : QuasiBorel.Hom (environment (left :: source)) (laws .sfin (space result))}
    {rightMeaning : QuasiBorel.Hom (environment (right :: source)) (laws .sfin (space result))}
    (leftLawful : CodeLawful budget onLeft leftMeaning)
    (rightLawful : CodeLawful budget onRight rightMeaning) :
    CodeLawful budget (Phrase.sumCases scrutinee onLeft onRight)
      (sumCases (Safe.Meaning.meaning scrutinee safe) leftMeaning rightMeaning) := by
  intro scope next slots placed lowerable found below
  simp only [phrase_walk, Bool.and_eq_true] at lowerable
  obtain ⟨middle, extended, drop, run, ⟨scrutineeValue, scrutineeRead, scrutineeEqual⟩,
      counter, _⟩ :=
    first_child scrutineeIH safe lowerable.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have long := place_long middle source scope _ placedMiddle
  have leftRegion := regionLaw_lawful leftLawful lowerable.2.1 placedMiddle
    (next := (Lower.emitUnchecked budget scrutinee scope next).2.2 + 1)
    (start := (Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)
    (fun level member => by have := below level member; omega) rfl
  have leftEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) onLeft
      (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2) lowerable.2.1
      (by simp only [List.length_cons]; omega) (by
        intro level member
        simp only [List.mem_cons] at member
        rcases member with same | member
        · omega
        · have := below level member
          omega)
  have levelEq : (Lower.emitUnchecked budget scrutinee scope next).2.2 +
        1 +
        Dialect.Region.levels (.mk (some left)
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.1
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).1) =
      (Lower.emitUnchecked budget onLeft
        (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
        ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 := by
    rw [leftEmitted.2.1]
    simp [Dialect.Region.levels] <;> omega
  have rightEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) onRight
      ((Lower.emitUnchecked budget onLeft
          (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
          ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
      ((Lower.emitUnchecked budget onLeft
          (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
          ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)
      lowerable.2.2 (by simp only [List.length_cons]; omega) (by
        intro level member
        simp only [List.mem_cons] at member
        have := leftEmitted.growth
        rcases member with same | member
        · omega
        · have := below level member
          omega)
  have rightRegion := regionLaw_lawful rightLawful lowerable.2.2 placedMiddle
    (next := (Lower.emitUnchecked budget onLeft
      (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2)
    (fun level member => by have := below level member; have := leftEmitted.growth; omega) rfl
  exact finishCode run (Lower.Quiet.emit_quiet (budget := budget) scrutinee scope next) _ counter
    (.mk .codeCase [(Lower.emitUnchecked budget scrutinee scope next).1] result []
      [.mk (some left)
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.1
          (Lower.emitUnchecked budget onLeft
            (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).1,
        .mk (some right)
          (Lower.emitUnchecked budget onRight
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)).2.1
          (Lower.emitUnchecked budget onRight
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
            ((Lower.emitUnchecked budget onLeft
                (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
                ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)).1])
    (Lower.emitUnchecked budget onRight
      ((Lower.emitUnchecked budget onLeft
          (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
          ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
      ((Lower.emitUnchecked budget onLeft
          (((Lower.emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
          ((Lower.emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)).2.2
    (by
      rw [rightEmitted.2.1, leftEmitted.2.1]
      simp [Dialect.Op.levels, Dialect.Region.levelsOf, Dialect.Region.levels] <;> omega)
    (sumCases scrutineeValue
      (QuasiBorel.Hom.comp leftMeaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _))))
      (QuasiBorel.Hom.comp rightMeaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _)))))
    (by
      simp only [opLaw_codeCase, scrutineeRead, Option.bind_some, leftRegion, levelEq, rightRegion,
          Option.map_some] <;> rfl)
    (sumCases_meaning leftMeaning rightMeaning placed run.2.1 scrutineeEqual)

theorem embed_interpret_sumCases {source : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (safe : Safe (Phrase.sumCases scrutinee onLeft onRight) Probability.Measure.Set.univ)
    (leftSafe : Safe onLeft Probability.Measure.Set.univ)
    (rightSafe : Safe onRight Probability.Measure.Set.univ) :
    sumCases (Safe.Meaning.meaning scrutinee safe.sumCases_scrutinee)
        (QuasiBorel.Hom.comp (Laws.embed grade (space result))
          (Safe.Meaning.meaning onLeft leftSafe))
        (QuasiBorel.Hom.comp (Laws.embed grade (space result))
          (Safe.Meaning.meaning onRight rightSafe)) =
      QuasiBorel.Hom.comp (Laws.embed grade (space result))
        (Safe.Meaning.meaning (Phrase.sumCases scrutinee onLeft onRight) safe) := by
  refine (comp_sumCases (Laws.embed grade (space result))
      (Safe.Meaning.meaning scrutinee safe.sumCases_scrutinee)
      (Safe.Meaning.meaning onLeft leftSafe) (Safe.Meaning.meaning onRight rightSafe)).symm.trans
    ?_
  apply QuasiBorel.Hom.ext
  intro input
  exact congrArg (Laws.embed grade (space result))
    (Safe.Meaning.sumCases_everywhere scrutinee onLeft onRight safe safe.sumCases_scrutinee leftSafe
      rightSafe input).symm

theorem lawful_codeSumCases [Lower.Fusion.Fusions] {source : Ctx} {left right result : Ty}
    {grade : Grade} (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (scrutineeIH : Lawful budget scrutinee) (leftIH : Lawful budget onLeft)
    (rightIH : Lawful budget onRight) :
    Lawful budget (Phrase.sumCases scrutinee onLeft onRight) := by
  intro safe lowered
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  have leftSafe := Safety.lowered_safe onLeft lowered.2.1 Probability.Measure.Set.univ
  have rightSafe := Safety.lowered_safe onRight lowered.2.2 Probability.Measure.Set.univ
  exact (codeLawful_sumCases scrutinee onLeft onRight scrutineeIH safe.sumCases_scrutinee
      (leftIH leftSafe lowered.2.1) (rightIH rightSafe lowered.2.2)).of_eq
    (embed_interpret_sumCases scrutinee onLeft onRight safe leftSafe rightSafe)

theorem opLaw_vmap (slots : Slots) (next values : Nat) (shape : Shape) (element argument : Ty)
    (attributes : List (String × Dialect.Attr)) (ops : List Dialect.Op) (level : Nat) :
    opLaw .sfin slots next
        (.mk .vmap [values] (.tensor shape element) attributes [.mk (some argument) ops level]) =
      (read slots values (.tensor shape argument)).bind fun table =>
        (regionLaw .sfin slots (next + 1) (.mk (some argument) ops level) argument element).map
          fun body => vmapValue table body := by
  rw [opLaw.eq_def]
  try rfl

theorem codeLawful_vmap [Lower.Fusion.Fusions] {source : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result)) (valuesIH : Lawful budget values)
    (safe : Safe values Probability.Measure.Set.univ)
    {meaning : QuasiBorel.Hom (environment (argument :: source)) (laws .sfin (space result))}
    (bodyLawful : CodeLawful budget body meaning) :
    CodeLawful budget (Phrase.vmap values body)
      (vmapValue (Safe.Meaning.meaning values safe) meaning) := by
  intro scope next slots placed lowerable found below
  simp only [phrase_walk, Bool.and_eq_true] at lowerable
  obtain ⟨middle, extended, drop, run, ⟨table, tableRead, tableEqual⟩, counter, _⟩ :=
    first_child valuesIH safe lowerable.1 found below
  have placedMiddle : place middle source scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [place_frame drop run.2.2 source scope below, found]
    rfl
  have long := place_long middle source scope _ placedMiddle
  have bodyEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) body
      (((Lower.emitUnchecked budget values scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget values scope next).2.2 + 2) lowerable.2
      (by simp only [List.length_cons]; omega) (by
        intro level member
        simp only [List.mem_cons] at member
        rcases member with same | member
        · omega
        · have := below level member
          omega)
  have bodyRegion := regionLaw_lawful bodyLawful lowerable.2 placedMiddle
    (next := (Lower.emitUnchecked budget values scope next).2.2 + 1)
    (start := (Lower.emitUnchecked budget values scope next).2.2 + 2)
    (fun level member => by have := below level member; omega) rfl
  refine finishCode run (Lower.Quiet.emit_quiet (budget := budget) values scope next) _ counter
    (.mk .vmap [(Lower.emitUnchecked budget values scope next).1] (.tensor shape result) []
      [.mk (some argument)
          (Lower.emitUnchecked budget body
            (((Lower.emitUnchecked budget values scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget values scope next).2.2 + 2)).2.1
          (Lower.emitUnchecked budget body
            (((Lower.emitUnchecked budget values scope next).2.2 + 1) :: scope)
            ((Lower.emitUnchecked budget values scope next).2.2 + 2)).1])
    (Lower.emitUnchecked budget body
      (((Lower.emitUnchecked budget values scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget values scope next).2.2 + 2)).2.2
    (by
      rw [bodyEmitted.2.1]
      simp [Dialect.Op.levels, Dialect.Region.levelsOf, Dialect.Region.levels] <;> omega)
    (vmapValue table
      (QuasiBorel.Hom.comp meaning
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _)))))
    (by simp only [opLaw_vmap, tableRead, Option.bind_some, bodyRegion, Option.map_some] <;> rfl) ?_
  apply QuasiBorel.Hom.ext
  intro point
  have tablePoint : table (extended point) = Safe.Meaning.meaning values safe (placed point) :=
    hom_apply tableEqual point
  have back : drop (extended point) = point := hom_apply run.2.1 point
  show vmapValue (grade := .sfin) table _ (extended point) =
    vmapValue (grade := .sfin) (Safe.Meaning.meaning values safe) meaning (placed point)
  exact vmapValue_congr_at table (Safe.Meaning.meaning values safe) _ meaning tablePoint
    fun entry => congrArg (fun environment => meaning (entry, placed environment)) back

theorem embed_interpret_vmap {source : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result))
    (safe : Safe (Phrase.vmap values body) Probability.Measure.Set.univ)
    (bodySafe : Safe body Probability.Measure.Set.univ) :
    vmapValue (grade := .sfin) (Safe.Meaning.meaning values safe.vmap_values)
        (QuasiBorel.Hom.comp (Laws.embed grade (space result))
          (Safe.Meaning.meaning body bodySafe)) =
      QuasiBorel.Hom.comp (Laws.embed grade (space (.tensor shape result)))
        (Safe.Meaning.meaning (Phrase.vmap values body) safe) := by
  apply QuasiBorel.Hom.ext
  intro point
  rw [QuasiBorel.Hom.comp_apply,
    Safe.Values.vmap_apply values body safe safe.vmap_values bodySafe point, Laws.embed_map,
    Laws.embed_product]
  rfl

theorem lawful_vmap [Lower.Fusion.Fusions] {source : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result)) (valuesIH : Lawful budget values)
    (bodyIH : Lawful budget body) : Lawful budget (Phrase.vmap values body) := by
  intro safe lowered
  simp only [phrase_walk, Bool.and_eq_true] at lowered
  have bodySafe := Safety.lowered_safe body lowered.2 Probability.Measure.Set.univ
  exact (codeLawful_vmap values body valuesIH safe.vmap_values (bodyIH bodySafe lowered.2)).of_eq
    (embed_interpret_vmap values body safe bodySafe)

theorem lawful [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {source : Ctx}
    {judgment : Judgment} (phrase : Phrase source judgment) : Lawful budget phrase := by
  induction phrase using Lower.Fragment.Phrase.loop_induction with
  | var bound => exact lawful_var bound
  | unit => exact lawful_unit
  | pair first second firstIH secondIH => exact lawful_pair first second firstIH secondIH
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
  | dotGeneral spec numeric valid lhs rhs lhsIH rhsIH =>
      exact lawful_dotGeneral spec numeric valid lhs rhs lhsIH rhsIH
  | scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH =>
      exact lawful_scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH
  | reduce op numeric tensor tensorIH => exact lawful_reduce op numeric tensor tensorIH
  | nullary op => exact lawful_nullary op
  | literal form value =>
      cases form with
      | index shape => exact lawful_literalIndex shape value
      | tensor shape kind => exact lawful_literalTensor shape kind value
      | bool => exact lawful_bool value
      | nat => exact lawful_nat value
      | atom => exact lawful_atom value
      | real domain => exact lawful_rat domain value
  | indexArith op left right leftIH rightIH => exact lawful_indexArith op left right leftIH rightIH
  | argsNil => exact lawful_argsNil
  | argsCons first rest firstIH restIH => exact lawful_argsCons first rest firstIH restIH
  | ret value valueIH => exact lawful_ret value valueIH
  | prim primitive arguments argumentsIH => exact lawful_prim primitive arguments argumentsIH
  | lift => exact lawful_of_refused _ rfl
  | score => exact lawful_of_refused _ rfl
  | superpose => exact lawful_of_refused _ rfl
  | mem => exact lawful_of_refused _ rfl
  | memRec => exact lawful_of_refused _ rfl
  | thunk => exact lawful_of_refused _ rfl
  | force => exact lawful_of_refused _ rfl
  | roll value induction => exact lawful_roll value induction
  | unroll value same induction => exact lawful_unroll value same induction
  | fold algebra tree same algebraInduction treeInduction =>
      exact lawful_fold algebra tree same algebraInduction treeInduction
  | promote | fail | fix | rankFix | foldM | normalizeTotal => exact lawful_of_refused _ rfl
  | bind sourcePhrase body sourceIH bodyIH returnedIH =>
      exact lawful_bind sourcePhrase body sourceIH bodyIH returnedIH
  | sumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH =>
      exact lawful_codeSumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH
  | vmap values body valuesIH bodyIH => exact lawful_vmap values body valuesIH bodyIH

theorem opsLaw_closed [Lower.Fusion.Fusions] {result : Ty} {code : ⊢ Prob result}
    {meaning : QuasiBorel.Hom (environment []) (laws .sfin (space result))}
    (lawful : CodeLawful budget code meaning) (lowerable : Lower.Fragment.Lowerable code = true) :
    opsLaw .sfin [] 1 (Lower.emitUnchecked budget code [] 1).2.1 (fun final _ =>
        (read final (Lower.emitUnchecked budget code [] 1).1 result).map fun value =>
          QuasiBorel.Hom.comp (Laws.unit .sfin _) value) = some meaning := by
  obtain ⟨final, drop, value, reading, _, law⟩ :=
    lawful [] 1 [] (QuasiBorel.Space.terminate _) lowerable rfl (fun _ member => nomatch member)
  rw [law _
      (QuasiBorel.Hom.comp (Laws.unit .sfin (space result))
        (QuasiBorel.Space.first (space result) (environment (context ([] : Slots)))))
      (by
        show (read final (Lower.emitUnchecked budget code [] 1).1 result).map _ = _
        rw [reading]
        rfl)]
  congr 1
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact Laws.bind_unit .sfin _

end Deliver

/-- A closed probability program in the direct lowering fragment lowers
successfully to a module with the same mathematical law. `lowered` is the
syntactic fragment check, and `safe` justifies the source meaning on every
input environment. `Fusions` selects recognized source patterns, and
`Fusions.Lawful` provides proofs for replacing those patterns with individual
dialect operations.

The conclusion both identifies the produced module (`moduleOf 0 code`) and
states that its independent interpretation `Module.law` succeeds.
`Laws.embed` regards the source probability law as an s-finite law without
altering its mass. This fragment contains no state loop, so the zero budget
does not discard outcomes. The equality concerns module semantics and does
not prove correspondence with native execution. -/
@[trust_claim] theorem lowerModule_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {result : Ty} (code : ⊢ Prob result) (lowered : code.lowered = true)
    (safe : Safe code Probability.Measure.Set.univ) :
    Lower.lowerModule code = some (Lower.moduleOf 0 code) ∧
      Dialect.Module.law result (Lower.moduleOf 0 code) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (Safe.Meaning.meaning code safe)) :=
  ⟨Lower.Wellformed.lowerModule_moduleOf code lowered,
    opsLaw_closed (lawful (budget := 0) code safe lowered)
      (Lower.Fragment.lowerable_of_lowered code lowered)⟩

end RePPL.Choir.Law.Sound
