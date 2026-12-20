module

public import RePPL.Ch.Syntax
import RePPL.Ch.Surface.Core
public import RePPL.Ch.Syntax.Walk
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Code

/-! The total normalizer's projection, and the views that recognize it. A
recognizer reads `normalizeOk`'s fixed shape here, so every reader shares one
encoding of it: the source is the total normalizer (`totalView`) and the
continuation is `okTail` (`okTail?`), and `normalizeOk?` reads both at once.
-/

/-- Normalize a scored model (`Measure ty`) into its posterior distribution
whenever its total evidence is finite and positive, falling back to the zero
measure (`fail`) if the evidence is zero or infinite.

Takes `body : Code context .sfin ty`, invokes `Code.normalizeTotal body`,
forces the normalized probability thunk on `inl`, and fails on `inr`. Promoting
`normalizeOk body` yields a `Prob ty` posterior wherever `body` has positive
finite total mass. -/
@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Code.normalizeOk {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (body : Syntax.Core.Code context .sfin ty) :
    Syntax.Core.Code context .sfin ty :=
  ch% do
    let outcome ← normalizeTotal body
    match outcome with
    | inl normalized => lift (force normalized)
    | inr _ => fail

/-- Whether a phrase is the total normalizer. -/
def _root_.RePPL.Ch.Syntax.Core.Code.normalizerAlgebra :
    Syntax.Core.Phrase.LazyAlgebra (fun _ _ _ => Bool) := by
  constructor <;> intros
  case normalizeTotal => exact true
  all_goals exact false

def _root_.RePPL.Ch.Syntax.Core.Phrase.isNormalizeTotal {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Bool :=
  Syntax.Core.Phrase.walkLazy Syntax.Core.Code.normalizerAlgebra phrase

/-- A source read as the total normalizer or as any other code. A recursion
over phrases matches on it to reach the normalized body, which is a subterm. -/
inductive _root_.RePPL.Ch.Syntax.Core.Code.TotalView {context : Syntax.Core.Ctx} : {grade : Syntax.Type.Grade} → {ty : Syntax.Type.Ty} → Syntax.Core.Code context grade ty → Type
  | total {result : Syntax.Type.Ty} (body : Syntax.Core.Code context .sfin result) : TotalView (.normalizeTotal body)
  | plain {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} {source : Syntax.Core.Code context grade ty}
      (plain : source.isNormalizeTotal = false) : TotalView source

/-- Every source has its view. -/
def _root_.RePPL.Ch.Syntax.Core.Code.totalView {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} (source : Syntax.Core.Code context grade ty) :
    Syntax.Core.Code.TotalView source :=
  match plain : source.isNormalizeTotal with
  | false => .plain plain
  | true => by cases source <;> first | exact .total _ | cases plain

/-- The continuation `normalizeOk` binds the total normalizer to. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Code.okTail (context : Syntax.Core.Ctx)
    (result : Syntax.Type.Ty) :
    Syntax.Core.Code (Syntax.Core.Normalized result :: context) .sfin result :=
  ch% outcome ⊢ match outcome with
    | inl normalized => lift (force normalized)
    | inr _ => fail

/-- A continuation is `okTail`, at its grade and type. -/
structure _root_.RePPL.Ch.Syntax.Core.Code.OkTail {context : Syntax.Core.Ctx} {normalized result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (continuation : Syntax.Core.Code (Syntax.Core.Normalized normalized :: context) grade result) : Prop where
  grade : grade = .sfin
  same : result = normalized
  code : HEq continuation (Syntax.Core.Code.okTail context normalized)

/-- The innermost binder, at any judgment. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.isHeadVar :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, _, .var .head => true
  | _, _, _ => false

/-- Forcing the innermost binder, at any judgment. The judgment stays general,
so a case split on a phrase meets no constructor whose index it cannot solve. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.forcesHead :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, _, .force thunk => thunk.isHeadVar
  | _, _, _ => false

/-- Forcing the innermost binder beneath a lift, at any judgment. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.liftsForcedHead :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, _, .lift forced => forced.forcesHead
  | _, _, _ => false

/-- Failure, at any judgment. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.isFail :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, _, .fail => true
  | _, _, _ => false

/-- The `okTail` shape, at any judgment: a sum split of the innermost binder whose
left arm forces its payload and whose right arm fails. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.okTailShape :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Bool
  | _, _, .sumCases scrutinee onLeft onRight =>
      scrutinee.isHeadVar && (onLeft.liftsForcedHead && onRight.isFail)
  | _, _, _ => false

theorem _root_.RePPL.Ch.Syntax.Core.Code.isHeadVar_spec {head : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase (head :: context) judgment) (found : phrase.isHeadVar = true) :
    judgment = .val head ∧
      HEq phrase
        (Syntax.Core.Phrase.var .head : Syntax.Core.Phrase (head :: context) (.val head)) := by
  cases phrase <;> try (cases found; done)
  rename_i boundVar
  cases boundVar
  · exact ⟨rfl, HEq.rfl⟩
  · cases found

theorem _root_.RePPL.Ch.Syntax.Core.Code.forcesHead_spec {grade : Syntax.Type.Grade}
    {normalized : Syntax.Type.Ty} {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase (.thunk grade normalized :: context) judgment)
    (found : phrase.forcesHead = true) :
    judgment = .code grade normalized ∧
      HEq phrase
        (Syntax.Core.Phrase.force (.var .head) : Syntax.Core.Phrase
          (.thunk grade normalized :: context) (.code grade normalized)) := by
  cases phrase <;> try (cases found; done)
  rename_i thunk
  obtain ⟨same, headSame⟩ := Syntax.Core.Code.isHeadVar_spec thunk found
  cases same
  obtain rfl := eq_of_heq headSame
  exact ⟨rfl, HEq.rfl⟩

theorem _root_.RePPL.Ch.Syntax.Core.Code.isFail_spec {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (found : phrase.isFail = true) :
    ∃ result,
      judgment = .code .sfin result ∧
        HEq phrase (Syntax.Core.Phrase.fail : Syntax.Core.Phrase context (.code .sfin result)) := by
  cases phrase <;> try (cases found; done)
  exact ⟨_, rfl, HEq.rfl⟩

theorem _root_.RePPL.Ch.Syntax.Core.Code.liftsForcedHead_spec {normalized : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase (.thunk .prob normalized :: context) judgment)
    (found : phrase.liftsForcedHead = true) :
    judgment = .code .sfin normalized ∧
      HEq phrase
        (Syntax.Core.Phrase.lift (.force (.var .head)) : Syntax.Core.Phrase
          (.thunk .prob normalized :: context) (.code .sfin normalized)) := by
  cases phrase <;> try (cases found; done)
  rename_i forced
  obtain ⟨same, forcedSame⟩ := Syntax.Core.Code.forcesHead_spec forced found
  cases same
  obtain rfl := eq_of_heq forcedSame
  exact ⟨rfl, HEq.rfl⟩

theorem _root_.RePPL.Ch.Syntax.Core.Code.okTailShape_spec {normalized : Syntax.Type.Ty}
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase (Syntax.Core.Normalized normalized :: context) judgment)
    (found : phrase.okTailShape = true) :
    judgment = .code .sfin normalized ∧
      HEq phrase (Syntax.Core.Code.okTail context normalized) := by
  cases phrase <;> try (cases found; done)
  rename_i scrutinee onLeft onRight
  obtain ⟨headFound, forces, fails⟩ := (Bool.and_eq_true _ _).mp found |>.imp_right
    (Bool.and_eq_true _ _).mp
  obtain ⟨headSame, scrutineeSame⟩ := Syntax.Core.Code.isHeadVar_spec scrutinee headFound
  cases headSame
  obtain rfl := eq_of_heq scrutineeSame
  obtain ⟨same, onLeftSame⟩ := Syntax.Core.Code.liftsForcedHead_spec onLeft forces
  cases same
  obtain rfl := eq_of_heq onLeftSame
  obtain ⟨_, failSame, onRightSame⟩ := Syntax.Core.Code.isFail_spec onRight fails
  cases failSame
  obtain rfl := eq_of_heq onRightSame
  exact ⟨rfl, HEq.rfl⟩

/-- A continuation of the `okTail` shape is `okTail`. -/
theorem _root_.RePPL.Ch.Syntax.Core.Code.OkTail.of_shape {context : Syntax.Core.Ctx}
    {normalized result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (continuation : Syntax.Core.Code (Syntax.Core.Normalized normalized :: context) grade result)
    (found : continuation.okTailShape = true) : Syntax.Core.Code.OkTail continuation := by
  obtain ⟨same, code⟩ := Syntax.Core.Code.okTailShape_spec continuation found
  cases same
  exact ⟨rfl, rfl, code⟩

/-- Decide that a continuation is `okTail`. The decision reads a
judgment-general shape, so renaming commutes with it. -/
def _root_.RePPL.Ch.Syntax.Core.Code.okTail? {context : Syntax.Core.Ctx}
    {normalized result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (continuation : Syntax.Core.Code (Syntax.Core.Normalized normalized :: context) grade result) :
    Option (PLift (Syntax.Core.Code.OkTail continuation)) :=
  if found : continuation.okTailShape = true then
    some ⟨Syntax.Core.Code.OkTail.of_shape continuation found⟩
  else none

/-- `normalizeOk` is the total normalizer bound to `okTail`. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Code.normalizeOk_eq {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (body : Syntax.Core.Code context .sfin ty) :
    Syntax.Core.Code.normalizeOk body =
      .bind (.normalizeTotal body) (Syntax.Core.Code.okTail context ty) :=
  rfl

/-- A code read as the normalizer's projection of a body. -/
structure _root_.RePPL.Ch.Syntax.Core.Code.NormalizeOkView {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (phrase : Syntax.Core.Code context grade result) : Type where
  body : Syntax.Core.Code context .sfin result
  grade : grade = .sfin
  code : HEq phrase (Syntax.Core.Code.normalizeOk body)

/-- The normalizer's projection a code is, where it is one: the total
normalizer bound to a continuation of the `okTail` shape. -/
def _root_.RePPL.Ch.Syntax.Core.Code.normalizeOk? {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (phrase : Syntax.Core.Code context grade result) :
    Option (Syntax.Core.Code.NormalizeOkView phrase) :=
  match grade, result, phrase with
  | _, _, .bind (left := left) (first := first) source continuation =>
      match left, first, source, continuation, Syntax.Core.Code.totalView source with
      | _, _, .normalizeTotal body, continuation, .total _ =>
          (Syntax.Core.Code.okTail? continuation).map fun (found : PLift
            (Syntax.Core.Code.OkTail continuation)) =>
              ⟨found.down.same ▸ body, found.down.grade, by
                obtain ⟨rfl, rfl, code⟩ := found.down
                cases eq_of_heq code
                rfl⟩
      | _, _, _, _, .plain _ => none
  | _, _, _ => none

/-- The view reads `normalizeOk` as its own body. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Code.normalizeOk?_normalizeOk
    {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (body : Syntax.Core.Code context .sfin ty) :
    Syntax.Core.Code.normalizeOk? (Syntax.Core.Code.normalizeOk body) = some ⟨body, rfl, HEq.rfl⟩ :=
  rfl

end RePPL.Ch.Code
