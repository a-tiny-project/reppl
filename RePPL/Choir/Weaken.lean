import RePPL.Choir.Fragment
import RePPL.Choir.Lower
import RePPL.Ch.Finite.Phrase
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! What weakening does to a lowering, and to the finite output graph.

A threshold tree's leaf is a weakening: a value of the outer context moved under
the draw's binder, which therefore cannot mention the draw. Two readers see such
a leaf, and each must see through the weakening to the value underneath.

`emit` reads a variable only through `scope`, so a weakened phrase lowered under
`draw :: scope` is the phrase itself lowered under `scope`: the same operations,
the same levels, the same counter. The finite output graph reads a leaf through
`dropHead?`, which undoes the weakening exactly, and through
`uniformValueTable?`, which reads a weakened leaf as one leaf because its
conditions cannot compare the draw.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open RePPL.Distributions

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### The lowering -/

/-- A renaming that sends every variable to a position `renamed` gives the level
`scope` gives it, lifted under one more binder bound at the same level. -/
theorem getD_lift {source target : Ctx} {bound : Ty} (contextMap : Renaming source target)
    (scope renamed : List Nat) (level : Nat)
    (agree : ∀ {ty : Ty} (boundVar : Var source ty),
      renamed.getD (varIndex (contextMap boundVar)) 0 = scope.getD (varIndex boundVar) 0) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      (level :: renamed).getD (varIndex (contextMap.lift boundVar)) 0 =
        (level :: scope).getD (varIndex boundVar) 0
  | _, .head => rfl
  | _, .tail boundVar => by
      rw [show varIndex (contextMap.lift (Var.tail boundVar))
          = varIndex (contextMap boundVar) + 1 from rfl,
        show varIndex (Var.tail (other := bound) boundVar) = varIndex boundVar + 1 from rfl,
        List.getD_cons_succ, List.getD_cons_succ]
      exact agree boundVar

/-- Renaming a phrase changes its lowering only through the levels its variables
read, so a renaming that preserves every variable's level preserves the whole
lowering. -/
theorem emit_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (contextMap : Renaming source target) (scope renamed : List Nat)
      (next : Nat),
      (∀ {ty : Ty} (boundVar : Var source ty),
        renamed.getD (varIndex (contextMap boundVar)) 0 = scope.getD (varIndex boundVar) 0) →
      emit budget (phrase.rename contextMap) renamed next = emit budget phrase scope next := by
  induction phrase using Phrase.loop_induction with
  | var boundVar =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [agree]
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [scrutineeIH contextMap scope renamed next agree]
      rw [leftIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
      rw [rightIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [scrutineeIH contextMap scope renamed next agree]
      rw [leftIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
      rw [rightIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | lam _ bodyIH | tabulate _ bodyIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [bodyIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | vmap _ _ valuesIH bodyIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [valuesIH contextMap scope renamed next agree]
      rw [bodyIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
  | bind source body sourceIH bodyIH returnedIH =>
      intro target contextMap scope renamed next agree
      have ordinary (miss : Categorical.call? (.bind source body) = none) :
          emit budget ((Phrase.bind source body).rename contextMap) renamed next =
            emit budget (.bind source body) scope next := by
        have renamedMiss : Categorical.call? ((Phrase.bind source body).rename contextMap) = none := by
          cases found : Categorical.call? ((Phrase.bind source body).rename contextMap) with
          | none => rfl
          | some call =>
              have preserved := Categorical.call?_rename_isSome contextMap (.bind source body)
              simp [found, miss] at preserved
        simp only [Phrase.rename] at renamedMiss ⊢
        rw [emit_bind_of_miss _ _ _ renamedMiss, emit_bind_of_miss _ _ _ miss]
        rw [sourceIH contextMap scope renamed next agree]
        rw [bodyIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed _ agree)]
      cases source with
      | ret weights =>
          cases found : Categorical.tail? body with
          | none => exact ordinary (by simp [Categorical.call?, found])
          | some tail =>
              obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
              obtain rfl := eq_of_heq same
              letI : NeZero count := nonzero
              change emit budget ((Categorical.code count weights).rename contextMap) renamed next =
                emit budget (Categorical.code count weights) scope next
              rw [Categorical.code_rename, emit_categorical_call, emit_categorical_call,
                returnedIH contextMap scope renamed next agree]
      | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))
  | force value _ iterated =>
      intro target contextMap scope renamed next agree
      cases_iterate value as step rest done values start then
        obtain ⟨startIH, valuesIH, stepIH⟩ := iterated
        simp only [Phrase.rename, emit]
        rw [valuesIH contextMap scope renamed next agree]
        rw [startIH contextMap scope renamed _ agree]
        rw [stepIH _ _ _ _ (getD_lift _ _ _ _ (getD_lift _ _ _ _
          (getD_lift contextMap scope renamed _ agree)))]
      else rfl
  | superpose _ _ _ | mem _ _ _ | lift _ _ | score _ | normalize _
  | thunk _ _ | literal _ _ =>
      intro target contextMap scope renamed next agree
      rfl
  | recur body _ sourceIH =>
      intro target contextMap scope renamed next agree
      cases body with
      | bind source continuation =>
          simp only [Phrase.rename, emit]
          rw [sourceIH contextMap.lift _ _ _ (getD_lift contextMap scope renamed 0 agree)]
      | _ => rfl
  | listNil | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | nullary _
  | argsNil =>
      intro target contextMap scope renamed next agree
      rfl
  | projectFirst _ childIH | projectSecond _ childIH | inl _ childIH | inr _ childIH
  | listView _ childIH | unary _ _ childIH
  | reduce _ _ _ childIH
  | ret _ childIH | realFn _ _ childIH | prim _ _ childIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [childIH contextMap scope renamed _ agree]
  | listCons _ _ leftIH rightIH | atomEq _ _ leftIH rightIH | pair _ _ leftIH rightIH | app _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH | indexArith _ _ _ leftIH rightIH
  | binary _ _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH | argsCons _ _ leftIH rightIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [leftIH contextMap scope renamed _ agree, rightIH contextMap scope renamed _ agree]
  | listFold _ _ _ conditionIH trueIH falseIH | ite _ _ _ conditionIH trueIH falseIH =>
      intro target contextMap scope renamed next agree
      simp only [Phrase.rename, emit]
      rw [conditionIH contextMap scope renamed _ agree, trueIH contextMap scope renamed _ agree,
        falseIH contextMap scope renamed _ agree]

/-- A weakened phrase lowered under one more binder is the phrase itself. -/
theorem emit_weaken {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (bound : Ty) (level : Nat) (scope : List Nat) (next : Nat) :
    emit budget (phrase.weaken bound) (level :: scope) next = emit budget phrase scope next :=
  emit_rename phrase (Renaming.weaken bound) scope (level :: scope) next
    fun boundVar => by
      rw [show varIndex (Renaming.weaken bound boundVar) = varIndex boundVar + 1 from rfl,
        List.getD_cons_succ]

/-! ### The finite output graph -/

/-- A partial renaming that undoes a total one gives the phrase back. -/
theorem renameOption_rename {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {middle target : Ctx} (forward : Renaming source middle)
      (backward : Finite.PartialRenaming middle target) (composite : Renaming source target),
      (∀ {ty : Ty} (boundVar : Var source ty),
        backward (forward boundVar) = some (composite boundVar)) →
      Finite.renameOption (phrase.rename forward) backward = some (phrase.rename composite) := by
  have lifted : ∀ {source middle target : Ctx} {bound : Ty} (forward : Renaming source middle)
      (backward : Finite.PartialRenaming middle target) (composite : Renaming source target),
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
      simp only [Phrase.rename, Finite.renameOption, inverse]
      rfl
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption,
        scrutineeIH forward backward composite inverse,
        leftIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse),
        rightIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption,
        scrutineeIH forward backward composite inverse,
        leftIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse),
        rightIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | lam _ bodyIH | tabulate _ bodyIH | superpose _ _ bodyIH | mem _ _ bodyIH | recur _ bodyIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption,
        bodyIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | vmap _ _ valuesIH bodyIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption,
        valuesIH forward backward composite inverse,
        bodyIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | bind _ _ sourceIH bodyIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption,
        sourceIH forward backward composite inverse,
        bodyIH forward.lift backward.lift composite.lift (lifted forward backward composite inverse)]
      rfl
  | listNil | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | nullary _
  | literal _ _ | argsNil =>
      intro middle target forward backward composite inverse
      rfl
  | projectFirst _ childIH | projectSecond _ childIH | inl _ childIH | inr _ childIH
  | listView _ childIH | unary _ _ childIH
  | reduce _ _ _ childIH | ret _ childIH | realFn _ _ childIH | prim _ _ childIH
  | lift _ childIH | score _ childIH | normalize _ childIH | thunk _ childIH | force _ childIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption, childIH forward backward composite inverse]
      rfl
  | listCons _ _ leftIH rightIH | atomEq _ _ leftIH rightIH | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | pair _ _ leftIH rightIH | app _ _ leftIH rightIH
  | binary _ _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH | argsCons _ _ leftIH rightIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption, leftIH forward backward composite inverse,
        rightIH forward backward composite inverse]
      rfl
  | listFold _ _ _ conditionIH trueIH falseIH | ite _ _ _ conditionIH trueIH falseIH =>
      intro middle target forward backward composite inverse
      simp only [Phrase.rename, Finite.renameOption, conditionIH forward backward composite inverse,
        trueIH forward backward composite inverse, falseIH forward backward composite inverse]
      rfl

/-- `dropHead?` undoes a weakening. -/
theorem dropHead?_weaken {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (bound : Ty) :
    Finite.dropHead? (phrase.weaken bound) = some phrase := by
  rw [Finite.dropHead?, Phrase.weaken,
    renameOption_rename phrase (Renaming.weaken bound) _ Renaming.id (fun _ => rfl),
    Phrase.rename_id]

/-- A weakened real is never the draw times a factor. -/
theorem drawScale?_weaken {context : Ctx} (value : context ⊢ ℝ) :
    Finite.drawScale? (value.weaken .unitInterval) = none := by
  cases value <;> try rfl
  rename_i left right op
  cases op <;> try rfl
  cases left <;> try rfl
  rename_i child op
  cases op <;> try rfl
  cases child <;> rfl

/-- A weakened condition does not compare the draw. -/
theorem headSplit?_weaken {context : Ctx} (read : Finite.DrawFreeReader (.unitInterval :: context))
    (condition : context ⊢ 𝔹) :
    Finite.headSplit? read (condition.weaken .unitInterval) = none := by
  cases condition with
  | binary op left right =>
      cases op
      case intervalLt =>
        cases left <;> rfl
      case realLt =>
        show Finite.headSplit? read
          (Phrase.realLt (left.weaken .unitInterval) (right.weaken .unitInterval)) = none
        simp only [Finite.headSplit?, drawScale?_weaken]
      -- `headSplit?` reads no other comparison, so its last arm answers `none`.
      all_goals rfl
  | _ => rfl

/-- A leaf on an interval the decoder knows is empty reads as the empty table. -/
@[trust_claim] theorem decoderLeaf_of_empty {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (read : Finite.DrawFreeReader context) {lower upper : Finite.Term}
    (empty : Finite.Term.le? upper lower = some true) :
    Finite.decoderLeaf value read lower upper = some 0 := by
  simp only [Finite.decoderLeaf]
  split <;> simp_all

/-- A leaf on an interval whose emptiness is undecided has no table. -/
@[trust_claim] theorem decoderLeaf_of_undecided {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (read : Finite.DrawFreeReader context) {lower upper : Finite.Term}
    (undecided : Finite.Term.le? upper lower = none) :
    Finite.decoderLeaf value read lower upper = none := by
  simp only [Finite.decoderLeaf]
  split <;> simp_all

/-- A leaf on an interval the decoder knows is nonempty reads its value over the
band. -/
@[trust_claim] theorem decoderLeaf_of_nonempty {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (read : Finite.DrawFreeReader context) {lower upper : Finite.Term}
    (nonempty : Finite.Term.le? upper lower = some false) :
    Finite.decoderLeaf value read lower upper =
      (read value).map fun output => ⟨[(output, Finite.bandWidth lower upper nonempty)]⟩ := by
  simp only [Finite.decoderLeaf]
  split <;> simp_all

/-- `uniformValueTable?` reads a weakened value as one leaf, because none of its
conditions can compare the draw. -/
theorem uniformValueTable?_weaken {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (read : Finite.DrawFreeReader (.unitInterval :: context)) (lower upper : Finite.Term) :
    Finite.uniformValueTable? (value.weaken .unitInterval) read lower upper =
      Finite.decoderLeaf (value.weaken .unitInterval) read lower upper := by
  cases value with
  | ite condition onTrue onFalse =>
      show Finite.uniformValueTable?
          (Phrase.ite (condition.weaken .unitInterval) (onTrue.weaken .unitInterval)
            (onFalse.weaken .unitInterval)) read lower upper = _
      simp only [Finite.uniformValueTable?_ite, headSplit?_weaken]
      cases empty : Finite.Term.le? upper lower with
      | none =>
          exact (decoderLeaf_of_undecided _ _ empty).symm
      | some decided =>
          cases decided with
          | true =>
              exact (decoderLeaf_of_empty _ _ empty).symm
          | false => rfl
  | _ => rfl

end RePPL.Choir
