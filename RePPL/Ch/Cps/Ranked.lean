module

import RePPL.Ch.Surface
public import RePPL.Ch.Cps.Translate
public import RePPL.Ch.Meaning.Fix.Congr
public import RePPL.Ch.Meaning.Memo.Recursive.Guard
public import RePPL.Ch.Meaning.Memo.Translate.Sound
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Guarding a `.prob` `rankFix` body as a promoted `fix`

Where a `.prob`-graded `Code.rankFix order rank init body` uses its masked
handle only in calls at `accept`-certified arguments beneath binds and case
splits (`guardRankBody?`), replacing each call by `guardedCall` produces an
`.sfin` `fix` body (`Readable .root`) whose least law agrees at every state and
environment with `rankFixStates` (`guardRankBody?_lawRefines`), so the ranked
recursion refines to `Code.promote (.fix init guarded)` and lowers through
`Ch.Cps`.
-/

namespace RePPL.Ch.Cps.Ranked

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Memo
open RePPL.Ch.Cps.Translate (again)

/-- The masked recursive handle of a `.prob`-graded `rankFix`. -/
abbrev RankAgain (state result : Ty) : Ty :=
  .arrow state (.thunk .prob (.sum .unit result))

/-- A context pair replacing `RankAgain state result` with `Fix`'s `again state result`. -/
inductive AgainSwap (state result : Ty) : Ctx → Ctx → Type where
  | here (rest : Ctx) :
      AgainSwap state result (RankAgain state result :: rest) (again state result :: rest)
  | cons (bound : Ty) {source target : Ctx} :
      AgainSwap state result source target →
      AgainSwap state result (bound :: source) (bound :: target)

namespace AgainSwap

variable {state result : Ty}

def keep : {source target : Ctx} → AgainSwap state result source target → PartialRenaming source target
  | _, _, .here _, _, .head => none
  | _, _, .here _, _, .tail boundVar => some (.tail boundVar)
  | _, _, .cons _ _, _, .head => some .head
  | _, _, .cons _ inner, _, .tail boundVar => Var.tail <$> inner.keep boundVar

def old : {source target : Ctx} → AgainSwap state result source target →
    Var source (RankAgain state result)
  | _, _, .here _ => .head
  | _, _, .cons _ inner => .tail inner.old

def replaced : {source target : Ctx} → AgainSwap state result source target →
    Var target (again state result)
  | _, _, .here _ => .head
  | _, _, .cons _ inner => .tail inner.replaced

def hidden {target : Ctx} : Val target (RankAgain state result) :=
  ch% fun state => thunk (pure (inl ()))

theorem hidden_safe {target : Ctx} :
    Safe (hidden (state := state) (result := result) (target := target)) Measure.Set.univ :=
  Safe.lam (Safe.thunk (Safe.ret (Safe.inl Safe.unit)))

def fill : {source target : Ctx} → AgainSwap state result source target → Substitution source target
  | _, _, .here _, _, .head => hidden
  | _, _, .here _, _, .tail boundVar => .var (.tail boundVar)
  | _, _, .cons _ _, _, .head => .var .head
  | _, _, .cons _ inner, _, .tail boundVar => (inner.fill boundVar).weaken _

theorem fill_safe : {source target : Ctx} → (swap : AgainSwap state result source target) →
    ∀ {ty : Ty} (boundVar : Var source ty), Safe (swap.fill boundVar) Measure.Set.univ
  | _, _, .here _, _, .head => hidden_safe
  | _, _, .here _, _, .tail _ => Safe.var _
  | _, _, .cons _ _, _, .head => Safe.var _
  | _, _, .cons _ inner, _, .tail boundVar => Safe.rename _ _ (inner.fill_safe boundVar)

end AgainSwap

section GuardedCall

variable {state result rankTy : Ty} (order : RankType rankTy) (rank : Val [state] rankTy)

/-- A call of a `fix` handle guarded by `rankGuard`: wraps the drawn result in
`Sum.inr` below the bound and returns `Sum.inl ()` otherwise. -/
def guardedCall {context : Ctx} (fixAgain : Var context (again state result))
    (bound argument : Val context state) : Code context .sfin (.sum .unit result) :=
  let recur := Val.var fixAgain
  ch% match Recursive.rankGuard order (Recursive.rankAt rank argument) (Recursive.rankAt rank bound) with
    | inl _ => do
      let value ← force (recur argument)
      return inr value
    | inr _ => lift (pure (inl ()))

theorem rankValue_eq_toAtomic : {ty : Ty} → (ord : RankType ty) →
    (value : (Space.Types.space ty).Carrier) →
    Recursive.rankValue ord value = Space.Comparison.toAtomic ord.key.firstOrder value
  | _, .nat, _ => rfl
  | _, .product left right, value =>
      Prod.ext (rankValue_eq_toAtomic left value.1) (rankValue_eq_toAtomic right value.2)

variable (rankSafe : Safe rank Measure.Set.univ)

open Classical in
noncomputable def guardedCallLaw (sfinAgain : (Space.Types.space (again state result)).Carrier)
    (bound target : (Space.Types.space state).Carrier) :
    SFinite.Law (Space.Types.space (.sum .unit result)) :=
  if (order.order Carrier.Base.base).lt
      (Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe (target, ())))
      (Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe (bound, ()))) then
    SFinite.map (Space.inr (Space.Types.space .unit) (Space.Types.space result))
      (sfinAgain target)
  else
    SFinite.pure _ (Sum.inl ())

include rankSafe in
theorem guardedCall_safe {context : Ctx} {fixAgain : Var context (again state result)}
    {bound argument : Val context state} (boundSafe : Safe bound Measure.Set.univ)
    (argumentSafe : Safe argument Measure.Set.univ) :
    Safe (guardedCall order rank fixAgain bound argument) Measure.Set.univ :=
  Translate.Sound.sumCases_safe
    (Recursive.rankGuard_safe order (Recursive.rankAt_safe rank rankSafe argumentSafe)
      (Recursive.rankAt_safe rank rankSafe boundSafe))
    (Safe.Meaning.bind_safe _ _
      (Safe.force (Safe.app (Safe.var _) (Safe.rename _ _ argumentSafe)))
      (Safe.ret (Safe.inr (Safe.var _))))
    (Safe.lift (Safe.ret (Safe.inl Safe.unit)))

include rankSafe in
theorem guardedCall_apply {context : Ctx} {fixAgain : Var context (again state result)}
    {bound argument : Val context state} (boundSafe : Safe bound Measure.Set.univ)
    (argumentSafe : Safe argument Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (guardedCall order rank fixAgain bound argument)
        (guardedCall_safe order rank rankSafe boundSafe argumentSafe) input =
      guardedCallLaw order rank rankSafe (Space.Types.lookup fixAgain input)
        (Safe.Meaning.meaning bound boundSafe input)
        (Safe.Meaning.meaning argument argumentSafe input) := by
  letI := Classical.propDecidable
  have weakSafe : Safe (argument.weaken .unit) Measure.Set.univ := Safe.rename _ _ argumentSafe
  have scrutineeSafe := Recursive.rankGuard_safe order
    (Recursive.rankAt_safe rank rankSafe argumentSafe)
    (Recursive.rankAt_safe rank rankSafe boundSafe)
  have callSafe : Safe (Phrase.force (.app (.var (.tail fixAgain)) (argument.weaken .unit)))
      Measure.Set.univ := Safe.force (Safe.app (Safe.var _) weakSafe)
  have wrapSafe : Safe (Code.ret (.inr (left := .unit) (.var .head)) :
      Code (result :: .unit :: context) .prob (.sum .unit result)) Measure.Set.univ :=
    Safe.ret (Safe.inr (Safe.var _))
  have firstSafe := Safe.Meaning.bind_safe _ _ callSafe wrapSafe
  have secondSafe : Safe (Phrase.lift (.ret (.inl (right := result) .unit)) :
      Code (.unit :: context) .sfin (.sum .unit result)) Measure.Set.univ :=
    Safe.lift (Safe.ret (Safe.inl Safe.unit))
  refine (Safe.Meaning.sumCases_everywhere _ _ _
    (guardedCall_safe (fixAgain := fixAgain) order rank rankSafe boundSafe argumentSafe)
    scrutineeSafe firstSafe secondSafe input).trans ?_
  rw [Space.Operations.sumCases_apply, Recursive.rankGuard_apply order _ _
      (Recursive.rankAt_safe rank rankSafe argumentSafe)
      (Recursive.rankAt_safe rank rankSafe boundSafe) input,
    Recursive.rankAt_apply rank rankSafe argumentSafe input,
    Recursive.rankAt_apply rank rankSafe boundSafe input]
  unfold guardedCallLaw
  by_cases below : (order.order Carrier.Base.base).lt
      (Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe
        (Safe.Meaning.meaning argument argumentSafe input, ())))
      (Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe
        (Safe.Meaning.meaning bound boundSafe input, ())))
  · rw [ite_eq_left below, ite_eq_left below]
    refine (Safe.Meaning.bind_embed_everywhere _ _ firstSafe callSafe wrapSafe _).trans ?_
    have callEq : Safe.Meaning.meaning (.force (.app (.var (.tail fixAgain)) (argument.weaken .unit)))
        callSafe ((), input) =
        (Space.Types.lookup fixAgain input) (Safe.Meaning.meaning argument argumentSafe input) := by
      rw [Safe.Values.force_apply _ callSafe (Safe.app (Safe.var _) weakSafe),
        Safe.Values.app_apply _ _ (Safe.app (Safe.var _) weakSafe) (Safe.var _) weakSafe,
        Safe.Values.var_apply, Safe.Meaning.weaken argument argumentSafe weakSafe]
      rfl
    rw [callEq]
    change _ = SFinite.bind _ (Hom.comp (SFinite.unit _) _)
    refine SFinite.bind_congr rfl fun value => ?_
    show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning _ wrapSafe (value, (), input)) =
      SFinite.pure _ (Sum.inr value)
    rw [Translate.Sound.ret_embed _ wrapSafe (Safe.inr (Safe.var _)),
      Safe.Rules.inr_apply _ _ (Safe.var _), Safe.Values.var_apply]
    rfl
  · rw [ite_eq_right below, ite_eq_right below]
    dsimp only
    rw [Translate.Sound.lift_embed _ secondSafe (Safe.ret (Safe.inl Safe.unit)),
      Translate.Sound.ret_embed _ _ (Safe.inl Safe.unit),
      Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]

end GuardedCall

section Relation

variable {state result rankTy : Ty} (order : RankType rankTy) (rank : Val [state] rankTy)

inductive RankGuards : {source target : Ctx} → AgainSwap state result source target →
    Val target state → {grade : Grade} → {ty : Ty} →
    Code source grade ty → Code target .sfin ty → Prop where
  | lifted {source target : Ctx} {swap : AgainSwap state result source target}
      {bound : Val target state} {ty : Ty} {code : Code source .prob ty} {kept : Code target .prob ty}
      (found : PartialRenaming.renameOption code swap.keep = some kept)
      (safe : Safe code Measure.Set.univ) :
      RankGuards swap bound code (.lift kept)
  | kept {source target : Ctx} {swap : AgainSwap state result source target}
      {bound : Val target state} {ty : Ty} {code : Code source .sfin ty} {kept : Code target .sfin ty}
      (found : PartialRenaming.renameOption code swap.keep = some kept)
      (safe : Safe code Measure.Set.univ) :
      RankGuards swap bound code kept
  | lift {source target : Ctx} {swap : AgainSwap state result source target}
      {bound : Val target state} {ty : Ty} {inner : Code source .prob ty}
      {inner' : Code target .sfin ty} (inners : RankGuards swap bound inner inner') :
      RankGuards swap bound (.lift inner) inner'
  | bind {source target : Ctx} {swap : AgainSwap state result source target}
      {bound : Val target state} {left right : Grade} {first ty : Ty}
      {head : Code source left first} {rest : Code (first :: source) right ty}
      {head' : Code target .sfin first} {rest' : Code (first :: target) .sfin ty}
      (heads : RankGuards swap bound head head')
      (rests : RankGuards (.cons first swap) (bound.weaken first) rest rest') :
      RankGuards swap bound (.bind head rest) (.bind head' rest')
  | cases {source target : Ctx} {swap : AgainSwap state result source target}
      {bound : Val target state} {left right ty : Ty} {grade : Grade}
      {scrutinee : Val source (.sum left right)} {first : Code (left :: source) grade ty}
      {second : Code (right :: source) grade ty} {scrutinee' : Val target (.sum left right)}
      {first' : Code (left :: target) .sfin ty} {second' : Code (right :: target) .sfin ty}
      (found : PartialRenaming.renameOption scrutinee swap.keep = some scrutinee')
      (safe : Safe scrutinee Measure.Set.univ)
      (firsts : RankGuards (.cons left swap) (bound.weaken left) first first')
      (seconds : RankGuards (.cons right swap) (bound.weaken right) second second') :
      RankGuards swap bound (.sumCases scrutinee first second) (.sumCases scrutinee' first' second')
  | call {source target : Ctx} {swap : AgainSwap state result source target}
      {bound : Val target state} {argument : Val source state} {argument' : Val target state}
      (found : PartialRenaming.renameOption argument swap.keep = some argument')
      (safe : Safe argument Measure.Set.univ) :
      RankGuards swap bound (.force (.app (.var swap.old) argument))
        (guardedCall order rank swap.replaced bound argument')

theorem RankGuards.safe {order : RankType rankTy} {rank : Val [state] rankTy}
    {source target : Ctx} {swap : AgainSwap state result source target}
    {bound : Val target state} {grade : Grade} {ty : Ty} {code : Code source grade ty}
    {out : Code target .sfin ty} (guards : RankGuards order rank swap bound code out) :
    Safe code Measure.Set.univ := by
  induction guards with
  | lifted _ safe => exact safe
  | kept _ safe => exact safe
  | lift _ innerSafe => exact Safe.lift innerSafe
  | bind _ _ headSafe restSafe => exact Safe.Meaning.bind_safe _ _ headSafe restSafe
  | cases _ safe _ _ firstSafe secondSafe =>
      exact Translate.Sound.sumCases_safe safe firstSafe secondSafe
  | call _ safe => exact Safe.force (Safe.app (Safe.var _) safe)

structure Agrees (rankSafe : Safe rank Measure.Set.univ) {source target : Ctx}
    (swap : AgainSwap state result source target) {bound : Val target state}
    (boundSafe : Safe bound Measure.Set.univ)
    (sourceInput : (Space.Types.environment source).Carrier)
    (targetInput : (Space.Types.environment target).Carrier) : Prop where
  kept : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
    swap.keep boundVar = some image →
      Space.Types.lookup boundVar sourceInput = Space.Types.lookup image targetInput
  call : ∀ argument : (Space.Types.space state).Carrier,
    Space.Monad.Laws.embed .prob _
      ((show Hom (Space.Types.space state)
          (Space.Monad.laws .prob (Space.Types.space (.sum .unit result))) from
        Space.Types.lookup swap.old sourceInput) argument) =
    guardedCallLaw order rank rankSafe (Space.Types.lookup swap.replaced targetInput)
      (Safe.Meaning.meaning bound boundSafe targetInput) argument

theorem Agrees.cons {rankSafe : Safe rank Measure.Set.univ} {source target : Ctx}
    {swap : AgainSwap state result source target} {bound : Val target state}
    {boundSafe : Safe bound Measure.Set.univ}
    {sourceInput : (Space.Types.environment source).Carrier}
    {targetInput : (Space.Types.environment target).Carrier}
    (agrees : Agrees order rank rankSafe swap boundSafe sourceInput targetInput)
    (extra : Ty) (value : (Space.Types.space extra).Carrier) :
    Agrees order rank rankSafe (.cons extra swap)
      (Safe.rename _ _ boundSafe : Safe (bound.weaken extra) _)
      (value, sourceInput) (value, targetInput) where
  kept := by
    intro ty boundVar image found
    cases boundVar with
    | head =>
        cases found
        rfl
    | tail inner =>
        obtain ⟨kept, keptFound, same⟩ := Option.map_eq_some_iff.mp found
        subst same
        exact agrees.kept inner kept keptFound
  call := fun argument => (agrees.call argument).trans
    (congrArg (fun point => guardedCallLaw order rank rankSafe
        (Space.Types.lookup swap.replaced targetInput) point argument)
      (Safe.Meaning.weaken bound boundSafe (Safe.rename _ _ boundSafe) value targetInput).symm)

theorem RankGuards.sound {order : RankType rankTy} {rank : Val [state] rankTy}
    (rankSafe : Safe rank Measure.Set.univ) {source target : Ctx}
    {swap : AgainSwap state result source target} {bound : Val target state}
    {grade : Grade} {ty : Ty} {code : Code source grade ty} {out : Code target .sfin ty}
    (guards : RankGuards order rank swap bound code out) :
    ∀ (boundSafe : Safe bound Measure.Set.univ),
      ∃ outSafe : Safe out Measure.Set.univ,
        ∀ (codeSafe : Safe code Measure.Set.univ) sourceInput targetInput,
          Agrees order rank rankSafe swap boundSafe sourceInput targetInput →
            Safe.Meaning.meaning out outSafe targetInput =
              Space.Monad.Laws.embed grade (Space.Types.space ty)
                (Safe.Meaning.meaning code codeSafe sourceInput) := by
  induction guards with
  | @lifted _ _ swap _ _ code kept found safe =>
      intro boundSafe
      have keptSafe := Safe.PartialRenaming.safe_of_renameOption code kept swap.keep found
        swap.fill swap.fill_safe safe
      refine ⟨Safe.lift keptSafe, fun codeSafe sourceInput targetInput agrees => ?_⟩
      rw [Translate.Sound.lift_embed kept (Safe.lift keptSafe) keptSafe targetInput,
        Safe.PartialRenaming.meaning_at code kept swap.keep found codeSafe keptSafe
          sourceInput targetInput agrees.kept]
  | @kept _ _ swap _ _ code kept found safe =>
      intro boundSafe
      have keptSafe := Safe.PartialRenaming.safe_of_renameOption code kept swap.keep found
        swap.fill swap.fill_safe safe
      refine ⟨keptSafe, fun codeSafe sourceInput targetInput agrees => ?_⟩
      rw [Safe.PartialRenaming.meaning_at code kept swap.keep found codeSafe keptSafe
        sourceInput targetInput agrees.kept]
      rfl
  | lift inners innerSound =>
      intro boundSafe
      obtain ⟨outSafe, innerEqual⟩ := innerSound boundSafe
      have innerSafe := inners.safe
      refine ⟨outSafe, fun codeSafe sourceInput targetInput agrees => ?_⟩
      refine (innerEqual innerSafe sourceInput targetInput agrees).trans ?_
      exact (Translate.Sound.lift_embed _ codeSafe innerSafe sourceInput).symm
  | bind heads rests headSound restSound =>
      intro boundSafe
      obtain ⟨headSafe', headEqual⟩ := headSound boundSafe
      obtain ⟨restSafe', restEqual⟩ := restSound (Safe.rename _ _ boundSafe)
      have headSafe := heads.safe
      have restSafe := rests.safe
      refine ⟨Safe.Meaning.bind_safe _ _ headSafe' restSafe',
        fun codeSafe sourceInput targetInput agrees => ?_⟩
      refine (Safe.Meaning.bind_embed_everywhere _ _ _ headSafe' restSafe' targetInput).trans ?_
      rw [Safe.Meaning.bind_embed_everywhere _ _ codeSafe headSafe restSafe sourceInput]
      refine SFinite.bind_congr (headEqual headSafe sourceInput targetInput agrees) fun value => ?_
      exact restEqual restSafe (value, sourceInput) (value, targetInput)
        (agrees.cons order rank _ value)
  | @cases _ _ swap _ _ _ _ _ scrutinee _ _ scrutinee' _ _ found scrutineeSafe firsts seconds
      firstSound secondSound =>
      intro boundSafe
      have scrutineeSafe' := Safe.PartialRenaming.safe_of_renameOption scrutinee scrutinee'
        swap.keep found swap.fill swap.fill_safe scrutineeSafe
      obtain ⟨firstSafe', firstEqual⟩ := firstSound (Safe.rename _ _ boundSafe)
      obtain ⟨secondSafe', secondEqual⟩ := secondSound (Safe.rename _ _ boundSafe)
      have firstSafe := firsts.safe
      have secondSafe := seconds.safe
      refine ⟨Translate.Sound.sumCases_safe scrutineeSafe' firstSafe' secondSafe',
        fun codeSafe sourceInput targetInput agrees => ?_⟩
      rw [Safe.Meaning.sumCases_everywhere _ _ _ _ scrutineeSafe' firstSafe' secondSafe' targetInput,
        Safe.Meaning.sumCases_everywhere _ _ _ codeSafe scrutineeSafe firstSafe secondSafe sourceInput,
        Space.Operations.sumCases_apply, Space.Operations.sumCases_apply,
        ← Safe.PartialRenaming.meaning_at scrutinee scrutinee' swap.keep found scrutineeSafe
          scrutineeSafe' sourceInput targetInput agrees.kept]
      cases Safe.Meaning.meaning scrutinee scrutineeSafe sourceInput with
      | inl value =>
          exact firstEqual firstSafe (value, sourceInput) (value, targetInput)
            (agrees.cons order rank _ value)
      | inr value =>
          exact secondEqual secondSafe (value, sourceInput) (value, targetInput)
            (agrees.cons order rank _ value)
  | @call _ _ swap _ argument argument' found argumentSafe =>
      intro boundSafe
      have argumentSafe' := Safe.PartialRenaming.safe_of_renameOption argument argument'
        swap.keep found swap.fill swap.fill_safe argumentSafe
      have childSafe : Safe (Phrase.app (Phrase.var swap.old) argument) Measure.Set.univ :=
        Safe.app (Safe.var _) argumentSafe
      refine ⟨guardedCall_safe order rank rankSafe boundSafe argumentSafe',
        fun codeSafe sourceInput targetInput agrees => ?_⟩
      refine (guardedCall_apply order rank rankSafe boundSafe argumentSafe' targetInput).trans ?_
      rw [← Safe.PartialRenaming.meaning_at argument argument' swap.keep found
          argumentSafe argumentSafe' sourceInput targetInput agrees.kept,
        ← agrees.call,
        Safe.Values.force_apply _ codeSafe childSafe,
        Safe.Values.app_apply _ _ childSafe (Safe.var _) argumentSafe,
        Safe.Values.var_apply]

end Relation

section Decide

variable {state result rankTy : Ty} (accept : Safe.Accept)
  (order : RankType rankTy) (rank : Val [state] rankTy)

def keptCode? {source target : Ctx} (swap : AgainSwap state result source target) :
    {grade : Grade} → {ty : Ty} → Code source grade ty → Option (Code target .sfin ty)
  | .prob, _, code =>
      match PartialRenaming.renameOption code swap.keep with
      | some kept => if accept.code code then some (.lift kept) else none
      | none => none
  | .sfin, _, code =>
      match PartialRenaming.renameOption code swap.keep with
      | some kept => if accept.code code then some kept else none
      | none => none

theorem keptCode?_guards {source target : Ctx} {swap : AgainSwap state result source target}
    {bound : Val target state} {grade : Grade} {ty : Ty}
    {code : Code source grade ty} {out : Code target .sfin ty}
    (found : keptCode? accept swap code = some out) :
    RankGuards order rank swap bound code out := by
  cases grade with
  | prob =>
      dsimp only [keptCode?] at found
      cases ren : PartialRenaming.renameOption code swap.keep with
      | none => rw [ren] at found; cases found
      | some kept =>
          rw [ren] at found
          dsimp only at found
          by_cases accepted : accept.code code = true
          · rw [ite_eq_left accepted] at found
            cases found
            exact .lifted ren (accept.code_safe code accepted)
          · rw [ite_eq_right accepted] at found
            cases found
  | sfin =>
      dsimp only [keptCode?] at found
      cases ren : PartialRenaming.renameOption code swap.keep with
      | none => rw [ren] at found; cases found
      | some kept =>
          rw [ren] at found
          dsimp only at found
          by_cases accepted : accept.code code = true
          · rw [ite_eq_left accepted] at found
            cases found
            exact .kept ren (accept.code_safe code accepted)
          · rw [ite_eq_right accepted] at found
            cases found

def callVar? {source target : Ctx} (swap : AgainSwap state result source target)
    (bound : Val target state) {argTy : Ty} {grade : Grade} {ty : Ty}
    (boundVar : Var source (.arrow argTy (.thunk grade ty)))
    (argument : Val source argTy) : Option (Code target .sfin ty) :=
  if same : Ty.arrow argTy (.thunk grade ty) = RankAgain state result then
    let arrowInj := Ty.arrow.inj same
    let thunkInj := Ty.thunk.inj arrowInj.2
    let castArg : Val source state := arrowInj.1 ▸ argument
    if _ : (same ▸ boundVar : Var source (RankAgain state result)) = swap.old then
      match PartialRenaming.renameOption castArg swap.keep with
      | some argument' =>
          if accept.val castArg then
            some (thunkInj.2 ▸ guardedCall order rank swap.replaced bound argument')
          else none
      | none => none
    else none
  else none

def callThunk? {source target : Ctx} (swap : AgainSwap state result source target)
    (bound : Val target state) {grade : Grade} {ty : Ty}
    (suspended : Val source (.thunk grade ty)) : Option (Code target .sfin ty) :=
  match suspended with
  | .app function argument =>
      match function with
      | .var boundVar => callVar? accept order rank swap bound boundVar argument
      | _ => none
  | _ => none

theorem callThunk?_guards {source target : Ctx} {swap : AgainSwap state result source target}
    {bound : Val target state} {grade : Grade} {ty : Ty}
    {suspended : Val source (.thunk grade ty)} {out : Code target .sfin ty}
    (found : callThunk? accept order rank swap bound suspended = some out) :
    RankGuards order rank swap bound (.force suspended) out := by
  cases suspended with
  | @app _ argTy _ function argument =>
      cases function with
      | var boundVar =>
          change callVar? accept order rank swap bound boundVar argument = some out at found
          unfold callVar? at found
          by_cases same : Ty.arrow argTy (.thunk grade ty) = RankAgain state result
          · rw [dite_eq_left same] at found
            obtain ⟨argEq, thunkEq⟩ := Ty.arrow.inj same
            obtain ⟨gradeEq, tyEq⟩ := Ty.thunk.inj thunkEq
            subst argEq gradeEq tyEq
            dsimp only at found
            by_cases varSame : boundVar = swap.old
            · rw [dite_eq_left varSame] at found
              subst varSame
              cases ren : PartialRenaming.renameOption argument swap.keep with
              | none => rw [ren] at found; cases found
              | some argument' =>
                  rw [ren] at found
                  dsimp only at found
                  by_cases accepted : accept.val argument = true
                  · rw [ite_eq_left accepted] at found
                    cases found
                    exact .call ren (accept.val_safe argument accepted)
                  · rw [ite_eq_right accepted] at found
                    cases found
            · rw [dite_eq_right varSame] at found
              cases found
          · rw [dite_eq_right same] at found
            cases found
      | _ => cases found
  | _ => cases found

def guardCode? : {source target : Ctx} → AgainSwap state result source target →
    Val target state → {grade : Grade} → {ty : Ty} →
    Code source grade ty → Option (Code target .sfin ty)
  | _, _, swap, bound, _, _, .bind head rest =>
      match keptCode? accept swap (.bind head rest) with
      | some out => some out
      | none => do
          let head' ← guardCode? swap bound head
          let rest' ← guardCode? (.cons _ swap) (bound.weaken _) rest
          pure (.bind head' rest')
  | _, _, swap, bound, _, _, .sumCases scrutinee first second =>
      match keptCode? accept swap (.sumCases scrutinee first second) with
      | some out => some out
      | none =>
          match PartialRenaming.renameOption scrutinee swap.keep with
          | some scrutinee' =>
              if accept.val scrutinee then do
                let first' ← guardCode? (.cons _ swap) (bound.weaken _) first
                let second' ← guardCode? (.cons _ swap) (bound.weaken _) second
                pure (.sumCases scrutinee' first' second')
              else none
          | none => none
  | _, _, swap, bound, _, _, .lift inner =>
      match keptCode? accept swap (.lift inner) with
      | some out => some out
      | none => guardCode? swap bound inner
  | _, _, swap, bound, _, _, .force suspended =>
      match keptCode? accept swap (.force suspended) with
      | some out => some out
      | none => callThunk? accept order rank swap bound suspended
  | _, _, swap, _, _, _, .ret v => keptCode? accept swap (.ret v)
  | _, _, swap, _, _, _, .prim p a => keptCode? accept swap (.prim p a)
  | _, _, swap, _, _, _, .score w => keptCode? accept swap (.score w)
  | _, _, swap, _, _, _, .superpose l r => keptCode? accept swap (.superpose l r)
  | _, _, swap, _, _, _, .mem k b => keptCode? accept swap (.mem k b)
  | _, _, swap, _, _, _, .memRec k o r b => keptCode? accept swap (.memRec k o r b)
  | _, _, swap, _, _, _, .vmap vs b => keptCode? accept swap (.vmap vs b)
  | _, _, swap, _, _, _, .promote c => keptCode? accept swap (.promote c)
  | _, _, swap, _, _, _, .fail => keptCode? accept swap .fail
  | _, _, swap, _, _, _, .fix i b => keptCode? accept swap (.fix i b)
  | _, _, swap, _, _, _, .rankFix o r i b => keptCode? accept swap (.rankFix o r i b)
  | _, _, swap, _, _, _, .foldM i s rs => keptCode? accept swap (.foldM i s rs)
  | _, _, swap, _, _, _, .normalizeTotal c => keptCode? accept swap (.normalizeTotal c)

theorem guardCode?_guards : {source target : Ctx} →
    {swap : AgainSwap state result source target} → {bound : Val target state} →
    {grade : Grade} → {ty : Ty} → {code : Code source grade ty} → {out : Code target .sfin ty} →
    guardCode? accept order rank swap bound code = some out →
    RankGuards order rank swap bound code out
  | _, _, swap, bound, _, _, .bind head rest, _, found => by
      rw [guardCode?] at found
      cases kept : keptCode? accept swap (.bind head rest) with
      | some out =>
          rw [kept] at found
          cases found
          exact keptCode?_guards accept order rank kept
      | none =>
          rw [kept] at found
          dsimp only at found
          cases headFound : guardCode? accept order rank swap bound head with
          | none => rw [headFound] at found; cases found
          | some head' =>
              rw [headFound] at found
              dsimp only [bind, Option.bind] at found
              cases restFound : guardCode? accept order rank (.cons _ swap) (bound.weaken _) rest with
              | none => rw [restFound] at found; cases found
              | some rest' =>
                  rw [restFound] at found
                  cases found
                  exact .bind (guardCode?_guards headFound) (guardCode?_guards restFound)
  | _, _, swap, bound, _, _, .sumCases scrutinee first second, _, found => by
      rw [guardCode?] at found
      cases kept : keptCode? accept swap (.sumCases scrutinee first second) with
      | some out =>
          rw [kept] at found
          cases found
          exact keptCode?_guards accept order rank kept
      | none =>
          rw [kept] at found
          dsimp only at found
          cases ren : PartialRenaming.renameOption scrutinee swap.keep with
          | none => rw [ren] at found; cases found
          | some scrutinee' =>
              rw [ren] at found
              dsimp only at found
              by_cases accepted : accept.val scrutinee = true
              · rw [ite_eq_left accepted] at found
                cases firstFound : guardCode? accept order rank (.cons _ swap) (bound.weaken _) first with
                | none => rw [firstFound] at found; cases found
                | some first' =>
                    rw [firstFound] at found
                    dsimp only [bind, Option.bind] at found
                    cases secondFound : guardCode? accept order rank (.cons _ swap) (bound.weaken _) second with
                    | none => rw [secondFound] at found; cases found
                    | some second' =>
                        rw [secondFound] at found
                        cases found
                        exact .cases ren (accept.val_safe scrutinee accepted)
                          (guardCode?_guards firstFound) (guardCode?_guards secondFound)
              · rw [ite_eq_right accepted] at found
                cases found
  | _, _, swap, bound, _, _, .lift inner, _, found => by
      rw [guardCode?] at found
      cases kept : keptCode? accept swap (.lift inner) with
      | some out =>
          rw [kept] at found
          cases found
          exact keptCode?_guards accept order rank kept
      | none =>
          rw [kept] at found
          exact .lift (guardCode?_guards found)
  | _, _, swap, bound, _, _, .force suspended, _, found => by
      rw [guardCode?] at found
      cases kept : keptCode? accept swap (.force suspended) with
      | some out =>
          rw [kept] at found
          cases found
          exact keptCode?_guards accept order rank kept
      | none =>
          rw [kept] at found
          exact callThunk?_guards accept order rank found
  | _, _, _, _, _, _, .ret _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .prim _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .score _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .superpose _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .mem _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .memRec _ _ _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .vmap _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .promote _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .fail, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .fix _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .rankFix _ _ _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .foldM _ _ _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found
  | _, _, _, _, _, _, .normalizeTotal _, _, found => by
      rw [guardCode?] at found; exact keptCode?_guards accept order rank found

/-- Guard a `.prob`-graded `rankFix` body as a readable `.sfin` `fix` body. -/
def guardRankBody? {context : Ctx}
    (body : Code (state :: RankAgain state result :: context) .prob result) :
    Option (Code (state :: again state result :: context) .sfin result) :=
  if accept.val rank then
    match guardCode? accept order rank (.cons state (.here context)) (.var .head) body with
    | some guarded =>
        if Fix.Congr.readable accept Safe.FixScope.dropSecond (.tail .head) guarded then
          some guarded
        else none
    | none => none
  else none

@[trust_claim] theorem guardRankBody?_lawRefines {context : Ctx} (init : Val context state)
    {body : Code (state :: RankAgain state result :: context) .prob result}
    {guarded : Code (state :: again state result :: context) .sfin result}
    (found : guardRankBody? accept order rank body = some guarded) :
    Rewrite.LawRefines (.rankFix order rank init body) (.promote (.fix init guarded)) := by
  letI := Classical.propDecidable
  unfold guardRankBody? at found
  by_cases rankAccepted : accept.val rank = true
  · rw [ite_eq_left rankAccepted] at found
    cases codeFound : guardCode? accept order rank (.cons state (.here context)) (.var .head) body with
    | none => rw [codeFound] at found; cases found
    | some candidate =>
        rw [codeFound] at found
        dsimp only at found
        by_cases readableOk :
            Fix.Congr.readable accept Safe.FixScope.dropSecond (.tail .head) candidate = true
        · rw [ite_eq_left readableOk, Option.some.injEq] at found
          subst found
          have rankSafe := accept.val_safe rank rankAccepted
          have guards := guardCode?_guards accept order rank codeFound
          have bodySafe := guards.safe
          have readable := Fix.Congr.readable_sound (accept := accept) _ Fix.Congr.Opened.root
            candidate (Nat.le_refl _) readableOk
          obtain ⟨guardedSafe, reads, specializes⟩ := readable.operator_specializes
          obtain ⟨outSafe, guardsSound⟩ := guards.sound rankSafe (Safe.var .head)
          intro region safe
          have initSafe := safe.rankFix_init
          let rankHom : Hom (Space.Types.space state) (Space.Types.space rankTy) :=
            Hom.comp (Safe.meaningOn rank Measure.Set.univ safe.rankFix_rank)
              (Safe.Region.closedState state)
          let bodyHom : Hom
              (Space.product (Space.Types.space state)
                (Space.product (Space.Types.space (RankAgain state result)) region.space))
              (Space.Monad.laws .prob (Space.Types.space result)) :=
            Hom.comp (Safe.meaningOn body _ safe.rankFix_body)
              (region.foldMap (RankAgain state result) state)
          have rankHomEq : ∀ s, Space.Ranking.rankValue order rankHom s =
              Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe (s, ())) := by
            intro s
            have meaningEq : rankHom s = Safe.Meaning.meaning rank rankSafe (s, ()) :=
              Safe.Meaning.meaningOn_eq_meaning rank rankSafe safe.rankFix_rank ⟨(s, ()), trivial⟩
            show Space.Comparison.toAtomic order.key.firstOrder (rankHom s) = _
            rw [meaningEq, rankValue_eq_toAtomic]
          have bodyHomEq : ∀ s handle (point : region.space.Carrier),
              bodyHom (s, (handle, point)) =
                Safe.Meaning.meaning body bodySafe (s, (handle, point.val)) :=
            fun s handle point =>
              Safe.Meaning.meaningOn_eq_meaning body bodySafe safe.rankFix_body
                ⟨(s, (handle, point.val)), point.property⟩
          let leastFamily := SFinite.least (Fix.Law.fixOperator candidate Measure.Set.univ reads)
          have statesEq : ∀ (point : region.space.Carrier) level current,
              Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe (current, ())) = level →
              SFinite.ofProbability (Space.Ranking.rankFixStates order .prob rankHom bodyHom
                  (current, point)) =
                leastFamily ⟨(current, point.val), trivial⟩ := by
            intro point level
            induction level using (order.order Carrier.Base.base).wf.induction with
            | _ level ih =>
              intro current located
              rw [Space.Ranking.rankFixStates_unfold, bodyHomEq]
              have unfoldLeast : leastFamily ⟨(current, point.val), trivial⟩ =
                  Safe.Meaning.meaning candidate guardedSafe
                    (current, (Fix.Instantiation.againAt leastFamily point.val, point.val)) := by
                refine (congrArg (fun f : Fix.Congr.Family state result context =>
                    f ⟨(current, point.val), trivial⟩)
                  (SFinite.least_unfold (Fix.Law.fixOperator candidate Measure.Set.univ reads)).symm).trans ?_
                exact specializes leastFamily ⟨(current, point.val), trivial⟩
              rw [unfoldLeast, Safe.Meaning.meaning_congr guardedSafe outSafe rfl]
              let probHandle := Space.Ranking.rankMask order .prob result rankHom
                (Hom.comp (Space.Ranking.wrapResult .prob result)
                  (Space.Ranking.rankFixStates order .prob rankHom bodyHom))
                (current, point)
              have agrees : Agrees order rank rankSafe (.cons state (.here context))
                  (Safe.var .head)
                  (current, (probHandle, point.val))
                  (current, (Fix.Instantiation.againAt leastFamily point.val, point.val)) := by
                refine ⟨?_, fun target => ?_⟩
                · intro ty boundVar image keptFound
                  cases boundVar with
                  | head => cases keptFound; rfl
                  | tail inner =>
                      cases inner with
                      | head => cases keptFound
                      | tail outer => cases keptFound; rfl
                · have boundVal : Safe.Meaning.meaning (Phrase.var .head :
                      Val (state :: again state result :: context) state) (Safe.var .head)
                      (current, (Fix.Instantiation.againAt leastFamily point.val, point.val)) =
                      current := Safe.Values.var_apply _ _ _
                  rw [boundVal]
                  unfold guardedCallLaw
                  by_cases descends : (order.order Carrier.Base.base).lt
                      (Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe (target, ())))
                      (Recursive.rankValue order (Safe.Meaning.meaning rank rankSafe (current, ())))
                  · have maskDescends : (order.order Carrier.Base.base).lt
                        (Space.Ranking.rankValue order rankHom target)
                        (Space.Ranking.rankValue order rankHom current) := by
                      rwa [rankHomEq, rankHomEq]
                    have maskEq : probHandle target =
                        Space.Ranking.wrapResult .prob result
                          (Space.Ranking.rankFixStates order .prob rankHom bodyHom (target, point)) :=
                      Space.Ranking.rankMask_lt order .prob result rankHom _ point maskDescends
                    change SFinite.ofProbability (probHandle target) = _
                    rw [maskEq, ite_eq_left descends]
                    show SFinite.ofProbability (QuasiBorel.Probability.map _ _) = _
                    rw [SFinite.ofProbability_map, ih _ (located ▸ descends) target rfl]
                    rfl
                  · have maskBlocked : ¬ (order.order Carrier.Base.base).lt
                        (Space.Ranking.rankValue order rankHom target)
                        (Space.Ranking.rankValue order rankHom current) := by
                      rwa [rankHomEq, rankHomEq]
                    have maskEq : probHandle target = Space.Ranking.blankLaw .prob result :=
                      Space.Ranking.rankMask_not_lt order .prob result rankHom _ point maskBlocked
                    change Space.Monad.Laws.embed .prob _ (probHandle target) = _
                    rw [maskEq, ite_eq_right descends]
                    exact Space.Laws.embed_unit
                      (domain := Space.Types.space (.sum .unit result)) .prob (Sum.inl ())
              exact (guardsSound bodySafe _ _ agrees).symm
          have fixSafe : Safe (.fix init candidate) region :=
            Fix.Law.fix_safe initSafe (Measure.Set.univ : Safe.Invariant state context)
              (Safe.measurable_of_forall fun _ => trivial) (fun _ => trivial) reads
          have pointEq : ∀ point : region.space.Carrier,
              SFinite.ofProbability
                  (Safe.meaningOn (.rankFix order rank init body) region safe point) =
                Safe.meaningOn (.fix init candidate) region fixSafe point := by
            intro point
            rw [Safe.rankFixOn_apply, Space.Ranking.rankFixValue_apply,
              Fix.Law.fix_get fixSafe (Measure.Set.univ : Safe.Invariant state context) initSafe
                (fun _ => trivial) reads point]
            have initValEq : Safe.meaningOn init region safe.rankFix_init point =
                (Safe.denoteOn init region).get initSafe point :=
              congrArg (fun f => f point) (Safe.meaningOn_eq_get init region initSafe)
            rw [initValEq]
            exact statesEq point _ _ rfl
          have promoteSafe : Safe (.promote (.fix init candidate)) region :=
            Safe.promoteOn fixSafe fun point => by
              rw [← pointEq point]
              exact SFinite.ofProbability_probability _
          refine ⟨promoteSafe, Hom.ext fun point => ?_⟩
          exact SFinite.ofProbability_injective
            ((pointEq point).trans
              (Safe.promoteOn_apply _ promoteSafe fixSafe point).symm).symm
        · rw [ite_eq_right readableOk] at found
          cases found
  · rw [ite_eq_right rankAccepted] at found
    cases found

end Decide

end RePPL.Ch.Cps.Ranked
