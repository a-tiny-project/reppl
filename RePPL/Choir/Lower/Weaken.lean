module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Lower.Weaken

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

variable {budget : Dialect.Loops}

/-! ### The lowering -/

/-- A renaming that sends every variable to a position `renamed` gives the level
`scope` gives it, lifted under one more binder bound at the same level. -/
theorem getD_lift {source target : Ctx} {bound : Ty} (contextMap : Renaming source target)
    (scope renamed : List Nat) (level : Nat)
    (agree : ∀ {ty : Ty} (boundVar : Var source ty),
      renamed.getD (Fragment.varIndex (contextMap boundVar)) 0 =
        scope.getD (Fragment.varIndex boundVar) 0) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      (level :: renamed).getD (Fragment.varIndex (contextMap.lift boundVar)) 0 =
        (level :: scope).getD (Fragment.varIndex boundVar) 0
  | _, .head => rfl
  | _, .tail boundVar => by
      rw [show Fragment.varIndex (contextMap.lift (Var.tail boundVar)) =
          Fragment.varIndex (contextMap boundVar) + 1
          from rfl,
        show Fragment.varIndex (Var.tail (other := bound) boundVar) = Fragment.varIndex boundVar + 1
          from rfl,
        List.getD_cons_succ, List.getD_cons_succ]
      exact agree boundVar

/-- The scopes that agree with a renaming on every variable's level. -/
abbrev LevelsAgree {source target : Ctx} (contextMap : Renaming source target)
    (scope renamed : List Nat) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty),
    renamed.getD (Fragment.varIndex (contextMap boundVar)) 0 =
      scope.getD (Fragment.varIndex boundVar) 0

/-- A route keeps its output across scopes `related` relates. -/
def _root_.RePPL.Choir.Lower.Route.Renames (related : List Nat → List Nat → Prop)
    (after before : Route) : Prop :=
  ∀ scope renamed next, related scope renamed → after.run renamed next = before.run scope next

theorem _root_.RePPL.Choir.Lower.Route.Renames.mono {related wider : List Nat → List Nat → Prop}
    {after before : Route} (narrow : ∀ scope renamed, wider scope renamed → related scope renamed)
    (held : after.Renames related before) : after.Renames wider before :=
  fun scope renamed next agree => held scope renamed next (narrow _ _ agree)

/-- Two readings of one shape, with routes that keep their output across `related`
scopes. -/
def _root_.RePPL.Choir.Lower.Reading.Renames (related : List Nat → List Nat → Prop) :
    Reading → Reading → Prop
  | .other, .other => True
  | .ret after, .ret before | .bound after, .bound before | .loop after, .loop before =>
      after.Renames related before
  | _, _ => False

theorem _root_.RePPL.Choir.Lower.Reading.Renames.step {related : List Nat → List Nat → Prop}
    {after before : Reading} (held : after.Renames related before) :
    after.step.Renames related before.step := by
  cases before <;>
    cases after <;>
    first
      | exact held
      | exact held.elim
      | exact fun _ _ _ _ => rfl

/-- A renamed phrase is a shape's positions exactly when the phrase is. -/
theorem positional_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (contextMap : Renaming source target) :
    positional (phrase.rename contextMap) = positional phrase := by
  cases phrase <;>
    first
      | rfl
      | (simp only [phrase_walk]; rfl)
      | simp only [phrase_walk]

/-- Renaming a phrase keeps its reading's shape and its routes, and so its lowering. -/
theorem emission_rename [Fusion.Fusions] {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (contextMap : Renaming source target),
      Reading.Renames (LevelsAgree contextMap)
          (emissionUnchecked budget (phrase.rename contextMap)).reading
          (emissionUnchecked budget phrase).reading ∧
        ∀ (scope renamed : List Nat) (next : Nat),
          LevelsAgree contextMap scope renamed →
            emitUnchecked budget (phrase.rename contextMap) renamed next =
              emitUnchecked budget phrase scope next := by
  induction phrase with
  | var boundVar =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [agree]
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(scrutineeIH contextMap).2 scope renamed next agree]
      rw [(leftIH contextMap.lift).2 _ _ _ (getD_lift contextMap scope renamed _ agree)]
      rw [(rightIH contextMap.lift).2 _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | lam _ bodyIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(bodyIH contextMap.lift).2 _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | tabulate _ bodyIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(bodyIH contextMap.lift).2 _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | vmap _ _ valuesIH bodyIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(valuesIH contextMap).2 scope renamed next agree]
      rw [(bodyIH contextMap.lift).2 _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | bind source body sourceIH bodyIH =>
      intro target contextMap
      refine ⟨?_, fun scope renamed next agree => ?_⟩
      · simp only [phrase_walk, choir_emit, Reading.Renames]
        exact (sourceIH contextMap).2
      · have ordinary (miss : Fusion.Fusions.fuses (.bind source body) = false) : emitUnchecked
              budget ((Phrase.bind source body).rename contextMap) renamed next =
            emitUnchecked budget (.bind source body) scope next := by
          have renamedMiss : Fusion.Fusions.fuses ((Phrase.bind source body).rename contextMap) =
              false := (Fusion.Fusions.fuses_rename contextMap _).trans miss
          simp only [phrase_walk] at renamedMiss ⊢
          rw [emit_bind_of_miss _ _ _ renamedMiss, emit_bind_of_miss _ _ _ miss]
          rw [(sourceIH contextMap).2 scope renamed next agree]
          rw [(bodyIH contextMap.lift).2 _ _ _ (getD_lift contextMap scope renamed _ agree)]
        cases source with
        | ret weights =>
            cases found : Fusion.Fusions.fused? body with
            | none => exact ordinary (by simp [Fusion.Fusions.fuses_ret, found])
            | some fused =>
                have returned := (sourceIH contextMap).1
                simp only [phrase_walk, choir_emit, Reading.Renames, Route.Renames] at returned
                have renamedFound : Fusion.Fusions.fused? (body.rename contextMap.lift) =
                    some fused := (Fusion.Fusions.fused?_rename contextMap body).trans found
                show emitUnchecked budget
                    (Phrase.bind (Phrase.ret (weights.rename contextMap))
                      (body.rename contextMap.lift))
                    renamed next =
                  emitUnchecked budget (Phrase.bind (Phrase.ret weights) body) scope next
                rw [emit_bind_of_fused budget _ _ renamedFound, emit_bind_of_fused budget _ _ found,
                  returned scope renamed next agree]
        | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))
  | fix _ _ initIH bodyIH =>
      intro target contextMap
      refine ⟨?_, fun _ _ _ _ => by simp only [phrase_walk, choir_emit]⟩
      simp only [phrase_walk, choir_emit, Reading.Renames]
      intro scope renamed next agree
      have step := Reading.Renames.step (bodyIH (Renaming.lift contextMap.lift)).1
      have step := fun (self : Nat) =>
        step ((self + 1) :: 0 :: scope) ((self + 1) :: 0 :: renamed) (self + 2)
          (getD_lift _ _ _ _ (getD_lift contextMap scope renamed _ agree))
      simp only [(initIH contextMap).2 scope renamed next agree, step]
  | foldM _ _ _ initialIH stepIH rowsIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      have rows := fun next => (rowsIH contextMap).2 scope renamed next agree
      have step := fun (self : Nat) =>
        (stepIH (Renaming.lift contextMap.lift)).2 ((self + 4) :: (self + 5) :: scope)
          ((self + 4) :: (self + 5) :: renamed) (self + 6)
          (getD_lift _ _ _ _ (getD_lift contextMap scope renamed _ agree))
      simp only [phrase_walk, choir_emit]
      simp only [positional_rename, (initialIH contextMap).2 scope renamed next agree, rows, step]
  | superpose | mem | memRec | rankFix | score | literal | fail | normalizeTotal | thunk | force =>
      intro target contextMap
      exact ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun _ _ _ _ => by simp only [phrase_walk, choir_emit]⟩
  | lift _ codeIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      exact (codeIH contextMap).2 scope renamed next agree
  | promote code codeIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      have held := (codeIH contextMap).1
      have whole := (codeIH contextMap).2 scope renamed next agree
      simp only [phrase_walk, choir_emit]
      unfold emitUnchecked at whole
      generalize (emissionUnchecked budget (Phrase.rename _ _)).reading = after at held ⊢
      generalize (emissionUnchecked budget _).reading = before at held ⊢
      cases before <;>
        cases after <;>
        first
          | exact held.elim
          | exact whole
          | exact held scope renamed next agree
  | unit | nullary _ | argsNil =>
      intro target contextMap
      exact ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun _ _ _ _ => by simp only [phrase_walk, choir_emit]⟩
  | projectFirst _ childIH
  | projectSecond _ childIH
  | inl _ childIH
  | inr _ childIH
  | unary _ _ childIH
  | reduce _ _ _ childIH
  | roll _ childIH
  | unroll _ _ childIH
  | prim _ _ childIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(childIH contextMap).2 scope renamed _ agree]
  | ret _ childIH =>
      intro target contextMap
      refine ⟨?_, fun scope renamed next agree => ?_⟩
      · simp only [phrase_walk, choir_emit, Reading.Renames]
        exact (childIH contextMap).2
      · simp only [phrase_walk, choir_emit]
        rw [(childIH contextMap).2 scope renamed _ agree]
  | atomEq _ _ leftIH rightIH
  | pair _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | binary _ _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH
  | dotGeneral _ _ _ _ _ leftIH rightIH
  | app _ _ leftIH rightIH
  | fold _ _ _ leftIH rightIH
  | argsCons _ _ leftIH rightIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(leftIH contextMap).2 scope renamed _ agree, (rightIH contextMap).2 scope renamed _ agree]
  | ite _ _ _ conditionIH trueIH falseIH
  | scatterAdd _ _ _ _ conditionIH trueIH falseIH =>
      intro target contextMap
      refine ⟨by simp only [phrase_walk, choir_emit, Reading.Renames],
        fun scope renamed next agree => ?_⟩
      simp only [phrase_walk, choir_emit]
      rw [(conditionIH contextMap).2 scope renamed _ agree,
        (trueIH contextMap).2 scope renamed _ agree, (falseIH contextMap).2 scope renamed _ agree]

/-- Renaming a phrase changes its lowering only through the levels its variables
read, so a renaming that preserves every variable's level preserves the whole
lowering. -/
theorem emit_rename [Fusion.Fusions] {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (contextMap : Renaming source target) (scope renamed : List Nat) (next : Nat),
      (∀ {ty : Ty} (boundVar : Var source ty),
          renamed.getD (Fragment.varIndex (contextMap boundVar)) 0 =
            scope.getD (Fragment.varIndex boundVar) 0) →
        emitUnchecked budget (phrase.rename contextMap) renamed next =
          emitUnchecked budget phrase scope next :=
  fun contextMap scope renamed next agree =>
    (emission_rename phrase contextMap).2 scope renamed next agree

/-! ### The finite output graph -/

/-- A partial renaming that undoes a total one gives the phrase back. -/
theorem renameOption_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {middle target : Ctx} (forward : Renaming source middle)
      (backward : PartialRenaming middle target) (composite : Renaming source target),
      (∀ {ty : Ty} (boundVar : Var source ty),
          backward (forward boundVar) = some (composite boundVar)) →
        PartialRenaming.renameOption (phrase.rename forward) backward =
          some (phrase.rename composite) := by
  have lifted : ∀ {source middle target : Ctx} {bound : Ty} (forward : Renaming source middle)
      (backward : PartialRenaming middle target) (composite : Renaming source target),
      (∀ {ty : Ty} (boundVar : Var source ty),
          backward (forward boundVar) = some (composite boundVar)) →
        ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
          backward.lift (forward.lift boundVar) = some (composite.lift boundVar) := by
    intro source middle target bound forward backward composite inverse ty boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        show Var.tail <$> backward (forward boundVar) = some (Var.tail (composite boundVar))
        rw [inverse boundVar]
        rfl
  induction phrase with
  | var boundVar =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, inverse]
      rfl
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, scrutineeIH forward backward composite inverse,
        leftIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse),
        rightIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, scrutineeIH forward backward composite inverse,
        leftIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse),
        rightIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | lam _ bodyIH | tabulate _ bodyIH | superpose _ _ bodyIH | mem _ _ bodyIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk,
        bodyIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | vmap _ _ valuesIH bodyIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, valuesIH forward backward composite inverse,
        bodyIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | bind _ _ sourceIH bodyIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, sourceIH forward backward composite inverse,
        bodyIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | unit | nullary _ | literal _ _ | argsNil | fail =>
      intro middle target forward backward composite inverse
      rfl
  | projectFirst _ childIH
  | projectSecond _ childIH
  | inl _ childIH
  | inr _ childIH
  | unary _ _ childIH
  | reduce _ _ _ childIH
  | ret _ childIH
  | prim _ _ childIH
  | lift _ childIH
  | score _ childIH
  | thunk _ childIH
  | force _ childIH
  | promote _ childIH
  | normalizeTotal _ childIH
  | roll _ childIH
  | unroll _ _ childIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, childIH forward backward composite inverse]
      rfl
  | atomEq _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | pair _ _ leftIH rightIH
  | app _ _ leftIH rightIH
  | fold _ _ _ leftIH rightIH
  | binary _ _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH
  | dotGeneral _ _ _ _ _ leftIH rightIH
  | argsCons _ _ leftIH rightIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, leftIH forward backward composite inverse,
        rightIH forward backward composite inverse]
      rfl
  | memRec _ _ _ _ _ bodyIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk,
        bodyIH (Renaming.lift forward.lift) (PartialRenaming.lift backward.lift)
          (Renaming.lift composite.lift)
          (lifted _ _ _ (lifted forward backward composite inverse))]
      rfl
  | fix _ _ initialIH bodyIH | rankFix _ _ _ _ _ initialIH bodyIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, initialIH forward backward composite inverse,
        bodyIH (Renaming.lift forward.lift) (PartialRenaming.lift backward.lift)
          (Renaming.lift composite.lift)
          (lifted _ _ _ (lifted forward backward composite inverse))]
      rfl
  | foldM _ _ _ initialIH stepIH rowsIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, initialIH forward backward composite inverse,
        stepIH (Renaming.lift forward.lift) (PartialRenaming.lift backward.lift)
          (Renaming.lift composite.lift)
          (lifted _ _ _ (lifted forward backward composite inverse)),
        rowsIH forward backward composite inverse]
      rfl
  | ite _ _ _ conditionIH trueIH falseIH
  | scatterAdd _ _ _ _ conditionIH trueIH falseIH =>
      intro middle target forward backward composite inverse
      simp only [phrase_walk, conditionIH forward backward composite inverse,
        trueIH forward backward composite inverse, falseIH forward backward composite inverse]
      rfl

/-- A state loop lowers its initial state, then one operation around a region
that takes the state and runs the step. The step's scope gives `again` a
placeholder level, and the step, renamed past `again`, never reads it. -/
theorem emit_stateLoop [Fusion.Fusions] {context : Ctx} {state result : Ty} {grade : Grade}
    (init : Val context state) (step : Code (state :: context) grade (.sum state result))
    (scope : List Nat) (next : Nat) :
    emitUnchecked budget (Code.stateLoop init step) scope next =
      ((emitUnchecked budget init scope next).2.2,
        (emitUnchecked budget init scope next).2.1 ++
          [.mk .stateLoop [(emitUnchecked budget init scope next).1] result budget.attributes
              [.mk (some state)
                  (emitUnchecked budget step
                    (((emitUnchecked budget init scope next).2.2 + 1) :: scope)
                    ((emitUnchecked budget init scope next).2.2 + 2)).2.1
                  (emitUnchecked budget step
                    (((emitUnchecked budget init scope next).2.2 + 1) :: scope)
                    ((emitUnchecked budget init scope next).2.2 + 2)).1]],
        (emitUnchecked budget step (((emitUnchecked budget init scope next).2.2 + 1) :: scope)
          ((emitUnchecked budget init scope next).2.2 + 2)).2.2) := by
  rw [← emit_rename (budget := budget) step
      (Renaming.lift (Renaming.weaken (Code.stateAgain state result)))
      (((emitUnchecked budget init scope next).2.2 + 1) :: scope)
      (((emitUnchecked budget init scope next).2.2 + 1) :: 0 :: scope)
      ((emitUnchecked budget init scope next).2.2 + 2)
      (getD_lift (Renaming.weaken _) _ _ _ fun _ => rfl)]
  cases grade <;> rfl

end RePPL.Choir.Lower.Weaken
