module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.FirstOrder.Fold
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# Folds whose steps score and then return

A `ScoreThenReturn` step draws a choice, scores a weight of the choice, and
returns the state an update of the choice gives. Its only draw is the choice.
Its weight and update are values.

`interpret_foldM_separate` moves every score of such a fold to its end. The
separated program first runs a trace fold. It draws the same choices, applies
the same updates, and records each step's element, prior state and choice,
newest first. It then scores, once, the product of the weights over the
record. The two programs have one law for every list, context and weight.

The trace fold reads only the step's `Recorder`, its choice and update, never
its weight. A weight may therefore read variables that the trace fold does
not, such as a table that `RePPL.Ch.Meaning.Memo.Chain.MemoChain` draws before the
fold.
-/

namespace RePPL.Ch.Meaning.Fold.Score

open Probability Probability.QuasiBorel

/-- One step's record: its element, the state before it, and its choice. -/
abbrev Entry (element state choice : Syntax.Type.Ty) : Syntax.Type.Ty :=
  .product element (.product state choice)

/-- A state with the record of the steps that led to it, newest first. -/
abbrev Traced (element state choice : Syntax.Type.Ty) : Syntax.Type.Ty :=
  .product state (.list (Entry element state choice))

/-- The drawn half of a step: the choice, and the update it determines. The
step reads its element at the head of its context and the state beneath it. -/
structure Recorder (context : Syntax.Core.Ctx) (element state choice : Syntax.Type.Ty) where
  choose : Syntax.Core.Code (element :: state :: context) .sfin choice
  update : Syntax.Core.Val (choice :: element :: state :: context) state

/-- A fold step that draws a choice, scores a weight of it, and returns the
state the update gives. -/
structure ScoreThenReturn (context : Syntax.Core.Ctx) (element state choice : Syntax.Type.Ty)
    extends Recorder context element state choice where
  weight : Syntax.Core.Val (choice :: element :: state :: context) (.real .nonneg)

namespace Recorder

variable {context : Syntax.Core.Ctx} {element state choice : Syntax.Type.Ty}
  (r : Recorder context element state choice)

/-- `choose` reads the state from the traced pair. -/
def chooseImages :
    Syntax.Binding.Substitution (element :: state :: context)
      (element :: Traced element state choice :: context)
  | _, .head => ch% traced, element ⊢ element
  | _, .tail .head => ch% traced, element ⊢ traced.1
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

/-- `update` reads the state from the traced pair beneath the choice. -/
def updateImages :
    Syntax.Binding.Substitution (choice :: element :: state :: context)
      (choice :: element :: Traced element state choice :: context)
  | _, .head => ch% traced, element, choice ⊢ choice
  | _, .tail .head => ch% traced, element, choice ⊢ element
  | _, .tail (.tail .head) => ch% traced, element, choice ⊢ traced.1
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail (.tail boundVar)))

/-- The traced state after a step: the update, and the record with the step's
entry in front. -/
def traceRecord :
    Syntax.Core.Val (choice :: element :: Traced element state choice :: context)
      (Traced element state choice) :=
  let updated := r.update.subst updateImages
  ch% traced, element, choice ⊢ (updated, (element, traced.1, choice) :: traced.2)

/-- A trace step draws the choice and records the step. -/
def traceStep :
    Syntax.Core.Code (element :: Traced element state choice :: context) .sfin
      (Traced element state choice) :=
  let draw := r.choose.subst chooseImages
  ch% do
    let choice ← draw
    lift (pure r.traceRecord)

/-- The trace starts from the initial state with an empty record. -/
def traceInitial (initial : Syntax.Core.Code context .sfin state) :
    Syntax.Core.Code context .sfin (Traced element state choice) :=
  ch% do
    let state ← initial
    lift (pure (state, []))

variable {r}

section Host

end Host

end Recorder

namespace ScoreThenReturn

variable {context : Syntax.Core.Ctx} {element state choice : Syntax.Type.Ty}
  (str : ScoreThenReturn context element state choice)

/-- After the choice: score its weight, then return the update. -/
def scored : Syntax.Core.Code (choice :: element :: state :: context) .sfin state :=
  ch% do
    score str.weight
    lift (pure str.update)

/-- The step: draw the choice, then score and return. -/
def step : Syntax.Core.Code (element :: state :: context) .sfin state :=
  ch% do
    let choice ← str.choose
    str.scored

/-- The weight reads one record beneath the product's accumulator. -/
def weightImages :
    Syntax.Binding.Substitution (choice :: element :: state :: context)
      ((.real .nonneg) :: Entry element state choice :: Traced element state choice :: context)
  | _, .head => ch% traced, entry, total ⊢ entry.2.2
  | _, .tail .head => ch% traced, entry, total ⊢ entry.1
  | _, .tail (.tail .head) => ch% traced, entry, total ⊢ entry.2.1
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail (.tail boundVar)))

/-- The product of the weights over a traced state's record. -/
def traceWeight : Syntax.Core.Val (Traced element state choice :: context) (.real .nonneg) :=
  let weight := str.weight.subst weightImages
  ch% traced ⊢ foldr (fun (entry : Entry element state choice) =>
    fun (total : ℝ≥0) => weight * total) 1 traced.2

/-- Score the record's product, then return the state. -/
def finish : Syntax.Core.Code (Traced element state choice :: context) .sfin state :=
  ch% traced ⊢ do
    score str.traceWeight
    lift (pure traced.1)

/-- The fold with its scores moved to the end. -/
def separated (initial : Syntax.Core.Code context .sfin state)
    (ys : Syntax.Core.Val context (.list element)) : Syntax.Core.Code context .sfin state :=
  let traced := Syntax.Core.Code.foldM (Recorder.traceInitial initial) str.traceStep ys
  ch% do
    let record ← traced
    str.finish

variable {str}

section Host

/-- A score of a weight, then a fixed law. -/
noncomputable def scoreThen {result : Space SFinite.realSource}
    (weight : (Space.Types.space (.real .nonneg)).Carrier) (law : SFinite.Law result) :
    SFinite.Law result :=
  SFinite.bind (Space.Primitive.scoreValue weight)
    (Hom.constant (Space.Types.space .unit) (SFinite.object result) law)

theorem scoreThen_one {result : Space SFinite.realSource} (law : SFinite.Law result) :
    scoreThen (Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, rfl⟩) law = law := by
  have one : (Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, rfl⟩) =
      Probability.Real.NNReal.one := Probability.Real.NNReal.ofRat_one
  rw [scoreThen, Space.Primitive.scoreValue_apply, one]
  show SFinite.bind
      (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (Space.Types.space .unit) ())
        (SFinite.score Probability.Real.ENNReal.one))
      (Hom.constant (Space.Types.space .unit) (SFinite.object result) law) = law
  rw [SFinite.score_one, SFinite.map_pure, SFinite.pure_bind]
  rfl

end Host

end ScoreThenReturn

end RePPL.Ch.Meaning.Fold.Score

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
