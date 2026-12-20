module

public import RePPL.Ch.Meaning.Memo.Translate.Sound
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Closed
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Called
public import RePPL.Ch.Meaning.Memo.Translate.Bundle
public import RePPL.Ch.Meaning.Memo.Recursive.Allocate
public import RePPL.Ch.Meaning.Rewrite.Closure
public import RePPL.Ch.Meaning.Rewrite.Fallback
public import RePPL.Ch.Meaning.Rewrite.Value
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Fix.Tail
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

/-!
# Store passing, checked by derivation

`TranslatesAt` (`Typed`) is the certificate: one rule per construct, each
carrying the safety its square needs, and `Typed.fundamental` relates a
derivation's translation to its source. `Translates reader guard hole code out`
is its first-order part as the compiler builds it: code whose value is a value
(latent `fill .pure`), translated at `.reads` by a reader of the table, with the
code's safety and the translation's safety given the guard. A memo table's
reader draws its body on a miss, and its guard is the body's safety. Its rules
are lemmas of `TranslatesAt`,
one per construct the compiler walks, and each computes both safeties from its
parts', except a promotion's, whose safety is a premise: a state loop is safe
wherever its initial state and step are (`stateFix_safe`). The
typed rules ask the safety of every source part, so a walk that asked it of
each node would prove the safety of a spine's tail at every bind; here a
source's safety is asked only at a kept node, a read, a promotion and a
rewrite. A kept node reads no
table (`kept`), a memo read looks the key up in the store (`read`), and the source
may be replaced by code it rewrites to (`rewrite`). A value translates by
`TranslatesValue`, the same pair for the value judgment; a value bound in a
code or a value translates first (`Translates.bindValue`,
`TranslatesValue.bind`), which is how a read inside a value is bound.

`Compiled program out` places those walks on the program's spine: at each
`bind (mem body) rest`, the rest is compiled, walked from the empty store, and
projected (`allocate`). Elsewhere along the spine the program is kept or
rebuilt from its compiled parts. `Compiled.lawRefines` gives the program's law
wherever the program is safe.
-/

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

/-- A hole whose target embeds back into its source by a total renaming. -/
inductive Hole.Back {carried : Carried} {base : Ctx} :
    {source target : Ctx} → Hole carried base source target → Renaming target source → Prop where
  | here : Hole.Back (.here (carried := carried) (base := base)) (Renaming.weaken carried.table)
  | there (bound : Ty) {source target : Ctx} {inner : Hole carried base source target}
      {back : Renaming target source} :
      Hole.Back inner back → Hole.Back (.there bound inner) (Renaming.lift back)

theorem Hole.Back.drop {carried : Carried} {base source target : Ctx}
    {hole : Hole carried base source target} {back : Renaming target source}
    (holds : Hole.Back hole (@back)) :
    ∀ {ty : Ty} (boundVar : Var target ty), hole.drop (back boundVar) = some boundVar := by
  induction holds with
  | here => intro _ _; rfl
  | there _ _ ih =>
      intro _ boundVar
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          show Var.tail <$> _ = _
          rw [ih boundVar]
          rfl

theorem Hole.Back.renameOption {carried : Carried} {base source target : Ctx}
    {hole : Hole carried base source target} {back : Renaming target source}
    (holds : Hole.Back hole back) {judgment : Judgment}
    {code : Phrase source judgment} {kept : Phrase target judgment}
    (same : kept.rename back = code) :
    PartialRenaming.renameOption code hole.drop = some kept := by
  subst same
  exact (PartialRenaming.renameOption_rename kept back hole.drop
    (fun {_} boundVar => some boundVar) holds.drop).trans
    (PartialRenaming.renameOption_identity kept)

theorem Hole.Back.safe {carried : Carried} {base source target : Ctx}
    {hole : Hole carried base source target} {back : Renaming target source}
    (_holds : Hole.Back hole back) {judgment : Judgment}
    {code : Phrase source judgment} {kept : Phrase target judgment}
    (same : kept.rename back = code) (keptSafe : Safe kept Measure.Set.univ) :
    Safe code Measure.Set.univ := by
  subst same
  exact Safe.rename kept back keptSafe

/-- A hole whose erased core embeds into both its source and its target by total renamings. -/
inductive Hole.Embed {carried : Carried} {base : Ctx} :
    {erased source target : Ctx} → Hole carried base source target →
    Renaming erased source → Renaming erased target → Prop where
  | here :
      Hole.Embed (.here (carried := carried) (base := base))
        (Renaming.weaken carried.table) Renaming.id
  | there (bound : Ty) {erased source target : Ctx} {inner : Hole carried base source target}
      {toSource : Renaming erased source} {toTarget : Renaming erased target} :
      Hole.Embed inner toSource toTarget →
      Hole.Embed (.there bound inner) (Renaming.lift toSource) (Renaming.lift toTarget)
  | reading {bound passed : Ty} (latent : Latent Effect bound)
      (mapped : Latent.passing carried.store latent = passed)
      {erased source target : Ctx} {inner : Hole carried base source target}
      {toSource : Renaming erased source} {toTarget : Renaming erased target} :
      Hole.Embed inner toSource toTarget →
      Hole.Embed (.reading latent mapped inner)
        (Renaming.skip bound toSource)
        (Renaming.skip passed toTarget)
  | rankAgain (state answer : Ty)
      {erased source target : Ctx} {inner : Hole carried base source target}
      {toSource : Renaming erased source} {toTarget : Renaming erased target} :
      Hole.Embed inner toSource toTarget →
      Hole.Embed (.rankAgain state answer inner)
        (Renaming.skip (RankAgain state answer) toSource)
        (Renaming.skip (RankAgainCarried carried.store state answer) toTarget)
  | extra (bound : Ty)
      {erased source target : Ctx} {inner : Hole carried base source target}
      {toSource : Renaming erased source} {toTarget : Renaming erased target} :
      Hole.Embed inner toSource toTarget →
      Hole.Embed (.extra bound inner) toSource (Renaming.skip bound toTarget)

theorem Hole.Embed.drop {carried : Carried} {base erased source target : Ctx}
    {hole : Hole carried base source target}
    {toSource : Renaming erased source} {toTarget : Renaming erased target}
    (holds : Hole.Embed hole (@toSource) (@toTarget)) :
    ∀ {ty : Ty} (boundVar : Var erased ty), hole.drop (toSource boundVar) = some (toTarget boundVar) := by
  induction holds with
  | here => intro _ _; rfl
  | there _ _ ih =>
      intro _ boundVar
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          show Var.tail <$> _ = _
          rw [ih boundVar]
          rfl
  | reading _ _ _ ih | rankAgain _ _ _ ih | extra _ _ ih =>
      intro _ boundVar
      show Var.tail <$> _ = _
      rw [ih boundVar]
      rfl

theorem Hole.Embed.renameOption {carried : Carried} {base erased source target : Ctx}
    {hole : Hole carried base source target}
    {toSource : Renaming erased source} {toTarget : Renaming erased target}
    (holds : Hole.Embed hole toSource toTarget) {judgment : Judgment}
    {core : Phrase erased judgment} {code : Phrase source judgment} {kept : Phrase target judgment}
    (sameSource : core.rename toSource = code) (sameTarget : core.rename toTarget = kept) :
    PartialRenaming.renameOption code hole.drop = some kept := by
  subst sameSource
  subst sameTarget
  refine (PartialRenaming.renameOption_rename core toSource hole.drop
    (fun {_} boundVar => some (toTarget boundVar)) holds.drop).trans ?_
  rw [← PartialRenaming.renameOption_rename core toTarget
    (fun {_} boundVar => some boundVar) (fun {_} boundVar => some (toTarget boundVar)) (fun _ => rfl)]
  exact PartialRenaming.renameOption_identity (core.rename toTarget)

theorem Hole.Embed.safeSource {carried : Carried} {base erased source target : Ctx}
    {hole : Hole carried base source target}
    {toSource : Renaming erased source} {toTarget : Renaming erased target}
    (_holds : Hole.Embed hole toSource toTarget) {judgment : Judgment}
    {core : Phrase erased judgment} {code : Phrase source judgment}
    (sameSource : core.rename toSource = code) (coreSafe : Safe core Measure.Set.univ) :
    Safe code Measure.Set.univ := by
  subst sameSource
  exact Safe.rename core toSource coreSafe

theorem Hole.Embed.safeTarget {carried : Carried} {base erased source target : Ctx}
    {hole : Hole carried base source target}
    {toSource : Renaming erased source} {toTarget : Renaming erased target}
    (_holds : Hole.Embed hole toSource toTarget) {judgment : Judgment}
    {core : Phrase erased judgment} {kept : Phrase target judgment}
    (sameTarget : core.rename toTarget = kept) (coreSafe : Safe core Measure.Set.univ) :
    Safe kept Measure.Set.univ := by
  subst sameTarget
  exact Safe.rename core toTarget coreSafe

theorem argumentStore_images {store : Ty} {context : Ctx} {bound : Ty} :
    ∀ {ty : Ty} (boundVar : Var (store :: bound :: context) ty),
      Safe (Evaluation.argumentStore boundVar) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

theorem plug_images {store : Ty} {context : Ctx} {bound : Ty}
    (value : Val context bound) (safe : Safe value Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (store :: bound :: context) ty),
      Safe (Evaluation.plug value boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.rename value _ safe
  | _, .tail (.tail _) => Safe.var _

variable {result : Ty} {base : Ctx}

/-- `out` is the store-passing form of `code` through the hole, for a table
read by `reader`: the code is safe, and by a typed derivation at `.reads`
whose translation is safe wherever the guard holds. The memo table's guard is
its body's safety. -/
def Translates {carried : Carried} (reader : Option (Reader carried base)) (guard : Prop) {source target : Ctx}
    (hole : Hole carried base source target) {grade : Grade} {ty : Ty} (code : Code source grade ty)
    (out : Code (carried.store :: target) grade (.product ty carried.store)) : Prop :=
  Safe code Measure.Set.univ ∧
    (guard →
      Safe out Measure.Set.univ ∧
        TranslatesAtWith reader hole .reads (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty)
          code out)

namespace Translates

variable {carried : Carried} {reader : Option (Reader carried base)} {guard : Prop} {source target : Ctx}
  {hole : Hole carried base source target}

theorem kept {grade : Grade} {ty : Ty} {code : Code source grade ty} {kept : Code target grade ty}
    (found : PartialRenaming.renameOption code hole.drop = some kept)
    (codeSafe : Safe code Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ) :
    Translates reader guard hole code (Translate.keep kept) :=
  ⟨codeSafe, fun _ => ⟨Sound.keep_safe keptSafe, .raise keptSafe (.kept found)⟩⟩

theorem bind {left right : Grade} {bound ty : Ty} {first : Code source left bound}
    {rest : Code (bound :: source) right ty}
    {first' : Code (carried.store :: target) left (.product bound (carried.store))}
    {rest' : Code (carried.store :: bound :: target) right (.product ty (carried.store))}
    (firstHolds : Translates reader guard hole first first')
    (restHolds : Translates reader guard (.there bound hole) rest rest') :
    Translates reader guard hole (.bind first rest) (seq first' rest') :=
  ⟨Safe.bind firstHolds.1 restHolds.1, fun guarded =>
    match firstHolds.2 guarded, restHolds.2 guarded with
    | ⟨firstOut, firstAt⟩, ⟨restOut, restAt⟩ =>
        ⟨Sound.seq_safe firstOut restOut,
          .bind (left := .reads) (right := .reads) (Binder.stable bound) firstHolds.1 restHolds.1
            firstOut restOut firstAt restAt⟩⟩

theorem sumCases {left right ty : Ty} {grade : Grade} {scrutinee : Val source (.sum left right)}
    {kept : Val target (.sum left right)} {first : Code (left :: source) grade ty}
    {second : Code (right :: source) grade ty}
    {first' : Code (carried.store :: left :: target) grade (.product ty (carried.store))}
    {second' : Code (carried.store :: right :: target) grade (.product ty (carried.store))}
    (found : PartialRenaming.renameOption scrutinee hole.drop = some kept)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (firstHolds : Translates reader guard (.there left hole) first first')
    (secondHolds : Translates reader guard (.there right hole) second second') :
    Translates reader guard hole (.sumCases scrutinee first second)
      (.sumCases (kept.weaken (carried.store)) (first'.rename swapTop) (second'.rename swapTop)) :=
  ⟨Sound.sumCases_safe scrutineeSafe firstHolds.1 secondHolds.1, fun guarded =>
    match firstHolds.2 guarded, secondHolds.2 guarded with
    | ⟨firstOut, firstAt⟩, ⟨secondOut, secondAt⟩ =>
        ⟨Sound.sumCases_safe (Safe.rename _ _ keptSafe) (Safe.rename _ _ firstOut)
            (Safe.rename _ _ secondOut),
          .sumCases (effect := .reads) found scrutineeSafe keptSafe firstHolds.1 secondHolds.1
            firstOut secondOut firstAt secondAt⟩⟩

theorem lift {ty : Ty} {inner : Code source .prob ty}
    {inner' : Code (carried.store :: target) .prob (.product ty (carried.store))}
    (innerHolds : Translates reader guard hole inner inner') :
    Translates reader guard hole (.lift inner) (.lift inner') :=
  ⟨Safe.lift innerHolds.1, fun guarded =>
    ⟨Safe.lift (innerHolds.2 guarded).1, .lift (innerHolds.2 guarded).2⟩⟩

theorem promote {ty : Ty} {inner : Code source .sfin ty}
    {inner' : Code (carried.store :: target) .sfin (.product ty (carried.store))}
    (codeSafe : Safe (Code.promote inner) Measure.Set.univ)
    (outSafe : Safe (Code.promote inner') Measure.Set.univ)
    (innerHolds : Translates reader guard hole inner inner') :
    Translates reader guard hole (.promote inner) (.promote inner') :=
  ⟨codeSafe, fun guarded => ⟨outSafe, .promote (innerHolds.2 guarded).2⟩⟩

/-- A promotion through a total reader on a hole with no reading position: its
translation's safety follows from its inner square, so only the source's
safety is asked. -/
theorem promoteTotal {ty : Ty} {r : Reader carried base} {inner : Code source .sfin ty}
    {inner' : Code (carried.store :: target) .sfin (.product ty (carried.store))}
    (total : Typed.Total r guard) (uniform : hole.uniform = true)
    (codeSafe : Safe (Code.promote inner) Measure.Set.univ)
    (innerHolds : Translates (some r) guard hole inner inner') :
    Translates (some r) guard hole (.promote inner) (.promote inner') :=
  ⟨codeSafe, fun guarded =>
    ⟨total.promote_safe guarded uniform (innerHolds.2 guarded).2 codeSafe (innerHolds.2 guarded).1,
      .promote (innerHolds.2 guarded).2⟩⟩

/-- A state loop is safe where its initial state and its step are: its
invariant is every state. -/
theorem stateFix_safe {context : Ctx} {grade : Grade} {state answer : Ty} {initial : Val context state}
    {step : Code (state :: context) grade (.sum state answer)}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ) :
    Safe (Code.stateFix initial step) Measure.Set.univ :=
  have stepOn : Safe step (Safe.Invariant.anyState state Measure.Set.univ) :=
    Safe.safe_restrict _ (fun _ _ => trivial) stepSafe
  Fix.StateLoop.stateFix_safe _ _ initialSafe (Safe.Invariant.anyState _ Measure.Set.univ)
    Safe.Invariant.anyState_measurable (fun _ => trivial) stepOn (Safe.Invariant.anyState_stays stepOn)

theorem stateFix {grade : Grade} {state answer : Ty} {initial : Val source state} {kept : Val target state}
    {step : Code (state :: source) grade (.sum state answer)}
    {step' : Code (carried.store :: state :: target) grade (.product (.sum state answer) (carried.store))}
    (found : PartialRenaming.renameOption initial hole.drop = some kept)
    (initialSafe : Safe initial Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (stepHolds : Translates reader guard (.there state hole) step step') :
    Translates reader guard hole (Code.stateFix initial step)
      (Code.stateFix (.pair (kept.weaken (carried.store)) (.var .head)) (outcome step')) :=
  ⟨stateFix_safe initialSafe stepHolds.1, fun guarded =>
    ⟨stateFix_safe (Safe.pair (Safe.rename _ _ keptSafe) (Safe.var _))
        (Sound.outcome_safe (stepHolds.2 guarded).1),
      .stateFix found initialSafe keptSafe stepHolds.1 (stepHolds.2 guarded).1
        (stepHolds.2 guarded).2⟩⟩

theorem rankCall {state answer : Ty} {sourceVar : Var source (RankAgain state answer)}
    {targetVar : Var target (RankAgainCarried carried.store state answer)}
    {argument : Val source state} {argument' : Val target state}
    (varFound : Hole.RankVar hole sourceVar targetVar)
    (argFound : PartialRenaming.renameOption argument hole.drop = some argument')
    (argumentSafe : Safe argument Measure.Set.univ) (argumentSafe' : Safe argument' Measure.Set.univ) :
    Translates reader guard hole (.force (.app (.var sourceVar) argument))
      (callRankAgain targetVar argument') :=
  ⟨Safe.force (Safe.app (Safe.var _) argumentSafe), fun _ =>
    ⟨Sound.callRankAgain_safe argumentSafe',
      .rankCall varFound argFound argumentSafe argumentSafe'⟩⟩

theorem rankFix {state answer rankTy : Ty} {order : RankType rankTy} {rank : Val [state] rankTy}
    {initial : Val source state} {kept : Val target state}
    {body : Code (state :: RankAgain state answer :: source) .prob answer}
    {body' : Code (carried.store :: state :: RankAgainCarried carried.store state answer :: target) .prob
      (.product answer carried.store)}
    (found : PartialRenaming.renameOption initial hole.drop = some kept)
    (rankSafe : Safe rank Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (bodyHolds : Translates reader guard (.there state (.rankAgain state answer hole)) body body') :
    Translates reader guard hole (Code.rankFix order rank initial body)
      (Code.rankFix order (rankPair rank) (.pair (kept.weaken carried.store) (.var .head))
        (body'.subst rankUnpair)) :=
  ⟨Safe.rankFixOn order rankSafe initialSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) bodyHolds.1), fun guarded =>
    match bodyHolds.2 guarded with
    | ⟨bodyOut, bodyAt⟩ =>
        ⟨Safe.rankFixOn order (Sound.rankPair_safe rankSafe)
            (Safe.pair (Safe.rename _ _ keptSafe) (Safe.var _))
            (Safe.safe_restrict _ (fun _ _ => trivial)
              (Safe.subst _ _ Sound.rankUnpair_safe bodyOut)),
          .rankFix found rankSafe initialSafe keptSafe bodyHolds.1 bodyOut bodyAt⟩⟩

theorem foldM {grade : Grade} {element state : Ty} {initial : Code source grade state}
    {step : Code (element :: state :: source) grade state}
    {rows : Val source (.list element)} {kept : Val target (.list element)}
    {initial' : Code (carried.store :: target) grade (.product state (carried.store))}
    {step' : Code (carried.store :: element :: state :: target) grade (.product state (carried.store))}
    (found : PartialRenaming.renameOption rows hole.drop = some kept)
    (rowsSafe : Safe rows Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (initialHolds : Translates reader guard hole initial initial')
    (stepHolds : Translates reader guard (.there element (.there state hole)) step step') :
    Translates reader guard hole (.foldM initial step rows)
      (.foldM initial' (step'.subst foldSubst) (kept.weaken (carried.store))) :=
  ⟨Fold.Rule.Fold.foldM_safe initialHolds.1 stepHolds.1 rowsSafe, fun guarded =>
    match initialHolds.2 guarded, stepHolds.2 guarded with
    | ⟨initialOut, initialAt⟩, ⟨stepOut, stepAt⟩ =>
        ⟨Fold.Rule.Fold.foldM_safe initialOut (Safe.subst _ _ Sound.foldSubst_safe stepOut)
            (Safe.rename _ _ keptSafe),
          .foldM (Binder.stable state) found rowsSafe keptSafe initialHolds.1 stepHolds.1 initialOut
            stepOut initialAt stepAt⟩⟩

/-- Code that a program safe everywhere rewrites to is safe everywhere. -/
theorem rewritten_safe {context : Ctx} {judgment : Judgment} {program rewritten : Phrase context judgment}
    (refines : Rewrite.LawRefines program rewritten) (safe : Safe program Measure.Set.univ) :
    Safe rewritten Measure.Set.univ :=
  let ⟨rewrittenSafe, _⟩ := refines _ safe
  rewrittenSafe

theorem rewrite {grade : Grade} {ty : Ty} {code other : Code source grade ty}
    {out : Code (carried.store :: target) grade (.product ty (carried.store))}
    (refines : Rewrite.LawRefines other code) (otherSafe : Safe other Measure.Set.univ)
    (holds : Translates reader guard hole code out) :
    Translates reader guard hole other out :=
  ⟨otherSafe, fun guarded => ⟨(holds.2 guarded).1, .rewrite refines (holds.2 guarded).2⟩⟩

theorem tailFix {state answer : Ty} {initial : Val source state}
    {body : Code (state :: Code.stateAgain state answer :: source) .sfin answer}
    {step : Code (state :: source) .sfin (.sum state answer)}
    {out : Code (carried.store :: target) .sfin (.product answer carried.store)}
    (readable : Fix.Congr.Readable Fix.Congr.Opened.root body)
    (stepped : Fix.Tail.tailStep (Safe.FixScope.root state answer source).drop (.tail .head) body =
      some step)
    (holds : Translates reader guard hole (Code.stateFix initial step) out) :
    Translates reader guard hole (.fix initial body) out := by
  obtain ⟨safe, same⟩ := (Fix.Tail.stateFix_lawRefines initial readable stepped).meaning holds.1
  exact rewrite (Rewrite.LawRefines.of_meaning_eq safe holds.1 same.symm) safe holds

/-- A promotion translated through its total form, with fallbacks the type
gives: the source rewrites to its total form, and that translates to the
translation's total form, safe wherever the translation's body is. Only the
source promote's safety is asked. -/
theorem promoteTotalForm {ty : Ty} {inner : Code source .sfin ty}
    {inner' : Code (carried.store :: target) .sfin (.product ty (carried.store))}
    {fallback : Rewrite.Fallback.Code source ty}
    {fallback' : Rewrite.Fallback.Code (carried.store :: target) (.product ty carried.store)}
    (_found : Rewrite.Fallback.fallback? source ty = some fallback)
    (_found' : Rewrite.Fallback.fallback? (carried.store :: target) (.product ty carried.store) = some fallback')
    (codeSafe : Safe (Code.promote inner) Measure.Set.univ)
    (innerHolds : Translates reader guard hole inner inner') :
    Translates reader guard hole (.promote inner) (Rewrite.total inner' fallback'.val) :=
  have totalHolds : Translates reader guard hole (Rewrite.total inner fallback.val) (Rewrite.total inner' fallback'.val) :=
    ⟨Rewrite.total_safe _ _ fallback.property innerHolds.1, fun guarded =>
      ⟨Rewrite.total_safe _ _ fallback'.property (innerHolds.2 guarded).1,
        .total fallback.val fallback'.val fallback.property fallback'.property codeSafe (innerHolds.2 guarded).2⟩⟩
  rewrite (Rewrite.promote_total_lawRefines inner fallback.val fallback.property) codeSafe totalHolds

end Translates

/-- `out` is the store-passing form of the value `value` through the hole, at
`effect`: its first-order part, at latent `fill .pure`, with the value's safety
and the translation's given the guard. A returned value that translates is a
returned code that translates (`returned`). -/
def TranslatesValue {carried : Carried} (reader : Option (Reader carried base)) (guard : Prop) {source target : Ctx}
    (hole : Hole carried base source target) (effect : Effect) {ty : Ty} (value : Val source ty)
    (out : Evaluation carried.store effect target ty) : Prop :=
  Safe value Measure.Set.univ ∧
    (guard →
      Execution.valueSafe effect out ∧
        TranslatesValWith reader hole effect (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty)
          value out)

namespace TranslatesValue

variable {carried : Carried} {reader : Option (Reader carried base)} {guard : Prop} {source target : Ctx}
  {hole : Hole carried base source target}

theorem kept {ty : Ty} {value : Val source ty} {kept : Val target ty}
    (found : PartialRenaming.renameOption value hole.drop = some kept)
    (valueSafe : Safe value Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ) :
    TranslatesValue reader guard hole .pure value kept :=
  ⟨valueSafe, fun _ => ⟨keptSafe, .kept found⟩⟩

theorem raise {ty : Ty} {value : Val source ty} {out : Val target ty}
    (holds : TranslatesValue reader guard hole .pure value out) :
    TranslatesValue reader guard hole .reads value (Evaluation.raise out) :=
  ⟨holds.1, fun guarded =>
    ⟨Safe.ret (Safe.pair (Safe.rename _ _ (holds.2 guarded).1) (Safe.var _)),
      .raise (holds.2 guarded).1 (holds.2 guarded).2⟩⟩

theorem valueSumCases {left right ty : Ty} {scrutinee : Val source (.sum left right)}
    {scrutinee' : Val target (.sum left right)} {first : Val (left :: source) ty}
    {second : Val (right :: source) ty}
    {first' : Evaluation (carried.store) .reads (left :: target) ty}
    {second' : Evaluation (carried.store) .reads (right :: target) ty}
    (scrutineeHolds : TranslatesValue reader guard hole .pure scrutinee scrutinee')
    (firstHolds : TranslatesValue reader guard (.there left hole) .reads first first')
    (secondHolds : TranslatesValue reader guard (.there right hole) .reads second second') :
    TranslatesValue reader guard hole .reads (.valueSumCases scrutinee first second)
      (Evaluation.valueBranch .reads scrutinee' first' second') :=
  ⟨Safe.valueSumCases scrutineeHolds.1 firstHolds.1 secondHolds.1, fun guarded =>
    match scrutineeHolds.2 guarded, firstHolds.2 guarded, secondHolds.2 guarded with
    | ⟨scrutineeOut, scrutineeAt⟩, ⟨firstOut, firstAt⟩, ⟨secondOut, secondAt⟩ =>
        ⟨Sound.sumCases_safe (Safe.rename _ _ scrutineeOut) (Safe.rename _ _ firstOut)
            (Safe.rename _ _ secondOut),
          .valueSumCases (Binder.stable left) (Binder.stable right) scrutineeHolds.1 scrutineeOut
            firstHolds.1 secondHolds.1 firstOut secondOut scrutineeAt firstAt secondAt⟩⟩

/-- A returned value that translates at `.reads` is a returned code that translates. -/
theorem returned {ty : Ty} {value : Val source ty}
    {out : Code (carried.store :: target) .prob (.product ty (carried.store))}
    (holds : TranslatesValue reader guard hole .reads value out) :
    Translates reader guard hole (Code.ret value) out :=
  ⟨Safe.ret holds.1, fun guarded => ⟨(holds.2 guarded).1, .ret (holds.2 guarded).2⟩⟩

/-- A value translates at `.reads` as the code that returns it. -/
theorem returning {ty : Ty} {value : Val source ty}
    {out : Code (carried.store :: target) .prob (.product ty (carried.store))}
    (holds : Translates reader guard hole (Code.ret value) out) :
    TranslatesValue reader guard hole .reads value out :=
  ⟨Safe.ret_value holds.1, fun guarded => ⟨(holds.2 guarded).1, .returning (holds.2 guarded).2⟩⟩

/-- A value with a value bound in it translates as the bound value's
translation, then the rest's. -/
theorem bind {bound ty : Ty} {first : Val source bound} {rest : Val (bound :: source) ty}
    {first' : Evaluation (carried.store) .reads target bound}
    {rest' : Evaluation (carried.store) .reads (bound :: target) ty}
    (firstHolds : TranslatesValue reader guard hole .reads first first')
    (restHolds : TranslatesValue reader guard (.there bound hole) .reads rest rest') :
    TranslatesValue reader guard hole .reads (rest.instantiate first) (seq first' rest') :=
  ⟨Safe.subst rest _ (Safe.Equations.single_images first firstHolds.1) restHolds.1, fun guarded =>
    match firstHolds.2 guarded, restHolds.2 guarded with
    | ⟨firstOut, firstAt⟩, ⟨restOut, restAt⟩ =>
        ⟨Sound.seq_safe firstOut restOut,
          .bind (Binder.stable bound) firstHolds.1 restHolds.1 firstOut restOut firstAt restAt⟩⟩

theorem beta {bound ty : Ty} {first : Val source bound} {rest : Val (bound :: source) ty}
    {first' : Evaluation (carried.store) .reads target bound}
    {rest' : Evaluation (carried.store) .reads (bound :: target) ty}
    (firstHolds : TranslatesValue reader guard hole .reads first first')
    (restHolds : TranslatesValue reader guard (.there bound hole) .reads rest rest') :
    TranslatesValue reader guard hole .reads (.app (.lam rest) first) (seq first' rest') :=
  ⟨Safe.app (Safe.lam restHolds.1) firstHolds.1, fun guarded =>
    match firstHolds.2 guarded, restHolds.2 guarded with
    | ⟨firstOut, firstAt⟩, ⟨restOut, restAt⟩ =>
        ⟨Sound.seq_safe firstOut restOut,
          .rewrite (Rewrite.beta_lawRefines rest first)
            (.bind (Binder.stable bound) firstHolds.1 restHolds.1 firstOut restOut firstAt restAt)⟩⟩

end TranslatesValue

/-- `out` is the store-passing form of `value` through `hole` at `effect` and
`latent`, carrying safety of both source and output. -/
def TranslatesValAt {carried : Carried} (reader : Option (Reader carried base)) (guard : Prop)
    {source target : Ctx} (hole : Hole carried base source target)
    (effect : Effect) {ty passed : Ty} (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (value : Val source ty) (out : Evaluation carried.store effect target passed) : Prop :=
  Safe value Measure.Set.univ ∧
    (guard →
      Execution.valueSafe effect out ∧
        TranslatesValWith reader hole effect latent mapped value out)

namespace TranslatesValAt

variable {carried : Carried} {reader : Option (Reader carried base)} {guard : Prop} {source target : Ctx}
  {hole : Hole carried base source target}

theorem kept {ty : Ty} {value : Val source ty} {kept : Val target ty}
    (found : PartialRenaming.renameOption value hole.drop = some kept)
    (valueSafe : Safe value Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ) :
    TranslatesValAt reader guard hole .pure (Latent.fill .pure ty)
      (Latent.passing_fill_pure carried.store ty) value kept :=
  ⟨valueSafe, fun _ => ⟨keptSafe, .kept found⟩⟩

theorem var {ty passed : Ty} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed}
    (boundVar : Var source ty) (targetVar : Var target passed)
    (found : hole.image? boundVar = some ⟨passed, latent, mapped, targetVar⟩) :
    TranslatesValAt reader guard hole .pure latent mapped
      (.var boundVar) (.var targetVar) :=
  ⟨Safe.var _, fun _ => ⟨Safe.var _, .var boundVar ⟨passed, latent, mapped, targetVar⟩ found⟩⟩

/-- Structural witness of `hole.image? sourceVar = some ⟨passed, latent, mapped, targetVar⟩`
so the kernel checks variable images in `O(depth)` without reducing `Option.map`. -/
inductive ImageAt {carried : Carried} {base : Ctx} :
    {source target : Ctx} → Hole carried base source target → {ty passed : Ty} →
    (latent : Latent Effect ty) → (mapped : Latent.passing carried.store latent = passed) →
    Var source ty → Var target passed → Prop where
  | here {ty : Ty} (boundVar : Var base ty) :
      ImageAt (.here (carried := carried) (base := base))
        (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty)
        (.tail boundVar) boundVar
  | thereHead (bound : Ty) {source target : Ctx} (inner : Hole carried base source target) :
      ImageAt (.there bound inner)
        (Latent.fill .pure bound) (Latent.passing_fill_pure carried.store bound)
        .head .head
  | thereTail (bound : Ty) {source target : Ctx} {inner : Hole carried base source target}
      {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {v : Var source ty} {w : Var target passed} :
      ImageAt inner latent mapped v w →
      ImageAt (.there bound inner) latent mapped (.tail v) (.tail w)
  | readingHead {bound passed : Ty} (latent : Latent Effect bound)
      (mapped : Latent.passing carried.store latent = passed)
      {source target : Ctx} (inner : Hole carried base source target) :
      ImageAt (.reading latent mapped inner) latent mapped .head .head
  | readingTail {bound passedB : Ty} (latentB : Latent Effect bound)
      (mappedB : Latent.passing carried.store latentB = passedB)
      {source target : Ctx} {inner : Hole carried base source target}
      {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {v : Var source ty} {w : Var target passed} :
      ImageAt inner latent mapped v w →
      ImageAt (.reading latentB mappedB inner) latent mapped (.tail v) (.tail w)
  | rankAgainTail (state answer : Ty) {source target : Ctx} {inner : Hole carried base source target}
      {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {v : Var source ty} {w : Var target passed} :
      ImageAt inner latent mapped v w →
      ImageAt (.rankAgain state answer inner) latent mapped (.tail v) (.tail w)
  | extra (bound : Ty) {source target : Ctx} {inner : Hole carried base source target}
      {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {v : Var source ty} {w : Var target passed} :
      ImageAt inner latent mapped v w →
      ImageAt (.extra bound inner) latent mapped v (.tail w)

theorem ImageAt.image? {carried : Carried} {base source target : Ctx}
    {hole : Hole carried base source target} {ty passed : Ty}
    {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {v : Var source ty} {w : Var target passed}
    (holds : ImageAt hole latent mapped v w) :
    hole.image? v = some ⟨passed, latent, mapped, w⟩ := by
  induction holds with
  | here _ => rfl
  | thereHead _ _ => rfl
  | thereTail _ _ ih => show Hole.Image.tail _ <$> _ = _; rw [ih]; rfl
  | readingHead _ _ _ => rfl
  | readingTail _ _ _ ih => show Hole.Image.tail _ <$> _ = _; rw [ih]; rfl
  | rankAgainTail _ _ _ ih => show Hole.Image.tail _ <$> _ = _; rw [ih]; rfl
  | extra _ _ ih => show Hole.Image.tail _ <$> _ = _; rw [ih]; rfl

theorem varAt {ty passed : Ty} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed}
    (boundVar : Var source ty) (targetVar : Var target passed)
    (found : ImageAt hole latent mapped boundVar targetVar) :
    TranslatesValAt reader guard hole .pure latent mapped
      (.var boundVar) (.var targetVar) :=
  var boundVar targetVar found.image?

theorem pair {left right left' right' : Ty}
    {first : Latent Effect left} {second : Latent Effect right}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {firstValue : Val source left} {secondValue : Val source right}
    {first' : Val target left'} {second' : Val target right'}
    (firstHolds : TranslatesValAt reader guard hole .pure first firstMap firstValue first')
    (secondHolds : TranslatesValAt reader guard hole .pure second secondMap secondValue second') :
    TranslatesValAt reader guard hole .pure (first, second)
      (Evaluation.passing_pair first second firstMap secondMap)
      (.pair firstValue secondValue) (Phrase.pair first' second') :=
  ⟨Safe.pair firstHolds.1 secondHolds.1, fun guarded =>
    match firstHolds.2 guarded, secondHolds.2 guarded with
    | ⟨firstOut, firstAt⟩, ⟨secondOut, secondAt⟩ =>
        ⟨Safe.pair firstOut secondOut, .pair firstAt secondAt⟩⟩

theorem projectFirst {left right left' right' : Ty}
    {first : Latent Effect left} {second : Latent Effect right}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {value : Val source (.product left right)} {out : Val target (.product left' right')}
    (holds : TranslatesValAt reader guard hole .pure (first, second)
      (Evaluation.passing_pair first second firstMap secondMap) value out) :
    TranslatesValAt reader guard hole .pure first firstMap (.projectFirst value) (.projectFirst out) :=
  ⟨Safe.projectFirst holds.1, fun guarded =>
    match holds.2 guarded with
    | ⟨outSafe, at_⟩ => ⟨Safe.projectFirst outSafe, .projectFirst (secondMap := secondMap) holds.1 outSafe at_⟩⟩

theorem projectSecond {left right left' right' : Ty}
    {first : Latent Effect left} {second : Latent Effect right}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {value : Val source (.product left right)} {out : Val target (.product left' right')}
    (holds : TranslatesValAt reader guard hole .pure (first, second)
      (Evaluation.passing_pair first second firstMap secondMap) value out) :
    TranslatesValAt reader guard hole .pure second secondMap (.projectSecond value) (.projectSecond out) :=
  ⟨Safe.projectSecond holds.1, fun guarded =>
    match holds.2 guarded with
    | ⟨outSafe, at_⟩ => ⟨Safe.projectSecond outSafe, .projectSecond (firstMap := firstMap) holds.1 outSafe at_⟩⟩

theorem lamPure {argument answer argument' answer' : Ty}
    {«given» : Latent Effect argument} {returned : Latent Effect answer}
    {givenMap : Latent.passing carried.store «given» = argument'}
    {returnedMap : Latent.passing carried.store returned = answer'}
    {inner : Val (argument :: source) answer} {out : Val (argument' :: target) answer'}
    (binder : Binder hole «given» givenMap)
    (innerHolds : TranslatesValAt reader guard binder.extended .pure returned returnedMap inner out) :
    TranslatesValAt reader guard hole .pure (.pure, «given», returned)
      (Evaluation.passing_arrow .pure «given» returned givenMap returnedMap)
      (.lam inner) (Evaluation.lambda .pure out) :=
  ⟨Safe.lam innerHolds.1, fun guarded =>
    match innerHolds.2 guarded with
    | ⟨outSafe, at_⟩ => ⟨Safe.lam outSafe, .lam binder outSafe at_⟩⟩

theorem lamReads {argument answer argument' answer' : Ty}
    {«given» : Latent Effect argument} {returned : Latent Effect answer}
    {givenMap : Latent.passing carried.store «given» = argument'}
    {returnedMap : Latent.passing carried.store returned = answer'}
    {inner : Val (argument :: source) answer}
    {out : Evaluation carried.store .reads (argument' :: target) answer'}
    (binder : Binder hole «given» givenMap)
    (innerHolds : TranslatesValAt reader guard binder.extended .reads returned returnedMap inner out) :
    TranslatesValAt reader guard hole .pure (.reads, «given», returned)
      (Evaluation.passing_arrow .reads «given» returned givenMap returnedMap)
      (.lam inner) (Evaluation.lambda .reads out) :=
  ⟨Safe.lam innerHolds.1, fun guarded =>
    match innerHolds.2 guarded with
    | ⟨outSafe, at_⟩ =>
        ⟨Safe.lam (Safe.thunk (Safe.subst _ _ Execution.argumentStore_safe outSafe)),
          .lam binder outSafe at_⟩⟩

theorem appPure {argument answer argument' answer' : Ty}
    {«given» : Latent Effect argument} {returned : Latent Effect answer}
    {givenMap : Latent.passing carried.store «given» = argument'}
    {returnedMap : Latent.passing carried.store returned = answer'}
    {function : Val source (.arrow argument answer)} {argumentValue : Val source argument}
    {function' : Val target (Evaluation.Arrow carried.store .pure argument' answer')}
    {argumentValue' : Val target argument'}
    (fnHolds : TranslatesValAt reader guard hole .pure (.pure, «given», returned)
      (Evaluation.passing_arrow .pure «given» returned givenMap returnedMap) function function')
    (argHolds : TranslatesValAt reader guard hole .pure «given» givenMap argumentValue argumentValue') :
    TranslatesValAt reader guard hole .pure returned returnedMap
      (.app function argumentValue) (Evaluation.call .pure function' argumentValue') :=
  ⟨Safe.app fnHolds.1 argHolds.1, fun guarded =>
    match fnHolds.2 guarded, argHolds.2 guarded with
    | ⟨fnOut, fnAt⟩, ⟨argOut, argAt⟩ =>
        ⟨Safe.app fnOut argOut, .app fnOut argOut fnAt argAt⟩⟩

theorem appReads {argument answer argument' answer' : Ty}
    {«given» : Latent Effect argument} {returned : Latent Effect answer}
    {givenMap : Latent.passing carried.store «given» = argument'}
    {returnedMap : Latent.passing carried.store returned = answer'}
    {function : Val source (.arrow argument answer)} {argumentValue : Val source argument}
    {function' : Val target (Evaluation.Arrow carried.store .reads argument' answer')}
    {argumentValue' : Val target argument'}
    (fnHolds : TranslatesValAt reader guard hole .pure (.reads, «given», returned)
      (Evaluation.passing_arrow .reads «given» returned givenMap returnedMap) function function')
    (argHolds : TranslatesValAt reader guard hole .pure «given» givenMap argumentValue argumentValue') :
    TranslatesValAt reader guard hole .reads returned returnedMap
      (.app function argumentValue) (Evaluation.call .reads function' argumentValue') :=
  ⟨Safe.app fnHolds.1 argHolds.1, fun guarded =>
    match fnHolds.2 guarded, argHolds.2 guarded with
    | ⟨fnOut, fnAt⟩, ⟨argOut, argAt⟩ =>
        ⟨Safe.force (Safe.app (Safe.rename _ _ fnOut) (Safe.pair (Safe.rename _ _ argOut) (Safe.var _))),
          .app fnOut argOut fnAt argAt⟩⟩

theorem valueSumCasesPure {left right left' right' ty passed : Ty}
    {first : Latent Effect left} {second : Latent Effect right} {latent : Latent Effect ty}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {mapped : Latent.passing carried.store latent = passed}
    {scrutinee : Val source (.sum left right)} {scrutinee' : Val target (.sum left' right')}
    {firstBranch : Val (left :: source) ty} {secondBranch : Val (right :: source) ty}
    {firstBranch' : Val (left' :: target) passed} {secondBranch' : Val (right' :: target) passed}
    (firstBinder : Binder hole first firstMap) (secondBinder : Binder hole second secondMap)
    (scrutineeHolds : TranslatesValAt reader guard hole .pure (first, second)
      (Evaluation.passing_sum first second firstMap secondMap) scrutinee scrutinee')
    (firstHolds : TranslatesValAt reader guard firstBinder.extended .pure latent mapped firstBranch firstBranch')
    (secondHolds : TranslatesValAt reader guard secondBinder.extended .pure latent mapped secondBranch secondBranch') :
    TranslatesValAt reader guard hole .pure latent mapped
      (.valueSumCases scrutinee firstBranch secondBranch)
      (Evaluation.valueBranch .pure scrutinee' firstBranch' secondBranch') :=
  ⟨Safe.valueSumCases scrutineeHolds.1 (Safe.safe_restrict _ (fun _ _ => trivial) firstHolds.1)
      (Safe.safe_restrict _ (fun _ _ => trivial) secondHolds.1), fun guarded =>
    match scrutineeHolds.2 guarded, firstHolds.2 guarded, secondHolds.2 guarded with
    | ⟨scrutOut, scrutAt⟩, ⟨firstOut, firstAt⟩, ⟨secondOut, secondAt⟩ =>
        ⟨Safe.valueSumCases scrutOut (Safe.safe_restrict _ (fun _ _ => trivial) firstOut)
            (Safe.safe_restrict _ (fun _ _ => trivial) secondOut),
          .valueSumCases firstBinder secondBinder scrutineeHolds.1 scrutOut
            firstHolds.1 secondHolds.1 firstOut secondOut scrutAt firstAt secondAt⟩⟩

theorem fold {children : Children} {fields : Fields children} {results results' : List Ty} {sort : Nat}
    {latents : Latents results}
    {passes : ∀ sort, Latent.passing carried.store (latents.get sort) = results'.getD sort .unit}
    {mapped : Latent.passing carried.store (Ty.algebraLatent fields latents) = Ty.algebra fields results'}
    {algebra : Val source (Ty.algebra fields results)} {tree : Val source (.data children fields sort)}
    {algebra' : Val target (Ty.algebra fields results')} {tree' : Val target (.data children fields sort)}
    (algebraHolds : TranslatesValAt reader guard hole .pure (Ty.algebraLatent fields latents) mapped algebra algebra')
    (treeHolds : TranslatesValAt reader guard hole .pure (Latent.fill .pure _)
      (Latent.passing_fill_pure carried.store _) tree tree') :
    TranslatesValAt reader guard hole .pure (latents.get sort) (passes sort)
      (.fold algebra tree ⟨rfl⟩) (.fold algebra' tree' ⟨rfl⟩) :=
  ⟨Safe.fold algebraHolds.1 treeHolds.1, fun guarded =>
    match algebraHolds.2 guarded, treeHolds.2 guarded with
    | ⟨algOut, algAt⟩, ⟨treeOut, treeAt⟩ =>
        ⟨Safe.fold algOut treeOut, .fold algAt treeAt⟩⟩

theorem thunkReads {grade : Grade} {answer : Ty}
    {code : Code source grade answer}
    {out : Code (carried.store :: target) grade (.product answer carried.store)}
    (codeHolds : Translates reader guard hole code out) :
    TranslatesValAt reader guard hole .pure (.reads, Latent.fill .pure answer)
      (Evaluation.passing_thunk .reads (Latent.fill .pure answer) (Latent.passing_fill_pure carried.store answer))
      (.thunk code) (Evaluation.thunk .reads out) :=
  ⟨Safe.thunk codeHolds.1, fun guarded =>
    match codeHolds.2 guarded with
    | ⟨outSafe, outAt⟩ => ⟨Safe.lam (Safe.thunk outSafe), .thunk outSafe outAt⟩⟩

end TranslatesValAt

theorem Translates.thunkForce {carried : Carried} {reader : Option (Reader carried base)} {guard : Prop}
    {source target : Ctx} {hole : Hole carried base source target} {grade : Grade} {ty : Ty}
    {value : Val source (.thunk grade ty)}
    {out : Val target (Evaluation.Thunk carried.store .reads grade ty)}
    (holds : TranslatesValAt reader guard hole .pure (.reads, Latent.fill .pure ty)
      (Evaluation.passing_thunk .reads (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty))
      value out) :
    Translates reader guard hole (.force value) (Evaluation.forceAt .reads out) :=
  ⟨Safe.force holds.1, fun guarded =>
    match holds.2 guarded with
    | ⟨outSafe, outAt⟩ =>
        ⟨Safe.force (Safe.app (Safe.rename _ _ outSafe) (Safe.var _)),
          .thunkForce outSafe outAt⟩⟩

theorem Translates.bindReading {carried : Carried} {reader : Option (Reader carried base)} {guard : Prop}
    {source target : Ctx} {hole : Hole carried base source target}
    {bound passedBound ty : Ty} {grade : Grade}
    {«given» : Latent Effect bound}
    {givenMap : Latent.passing carried.store «given» = passedBound}
    {value : Val source bound} {value' : Val target passedBound}
    {rest : Code (bound :: source) grade ty}
    {rest' : Code (carried.store :: passedBound :: target) grade (.product ty carried.store)}
    (binder : Binder hole «given» givenMap)
    (valHolds : TranslatesValAt reader guard hole .pure «given» givenMap value value')
    (restHolds : Translates reader guard binder.extended rest rest') :
    Translates reader guard hole (.bind (.ret value) rest)
      (Evaluation.sequence .pure .reads (.ret value') rest') := by
  refine ⟨Safe.bind (Safe.ret valHolds.1) restHolds.1, fun guarded => ?_⟩
  match valHolds.2 guarded, restHolds.2 guarded with
  | ⟨valOut, valAt⟩, ⟨restOut, restAt⟩ =>
      cases grade with
      | prob =>
          exact ⟨Safe.bind (Safe.rename _ _ (Safe.ret valOut)) (Safe.rename _ _ restOut),
            .bind (left := .pure) (right := .reads) binder (Safe.ret valHolds.1) restHolds.1
              (Safe.ret valOut) restOut (.ret valAt) restAt⟩
      | sfin =>
          exact ⟨Safe.bind (Safe.rename _ _ (Safe.ret valOut)) (Safe.rename _ _ restOut),
            .bind (left := .pure) (right := .reads) binder (Safe.ret valHolds.1) restHolds.1
              (Safe.ret valOut) restOut (.ret valAt) restAt⟩

/-- A code with a value bound in it translates as the value's translation, then
the rest's. -/
theorem Translates.bindValue {carried : Carried} {reader : Option (Reader carried base)} {guard : Prop}
    {source target : Ctx} {hole : Hole carried base source target} {grade : Grade} {bound ty : Ty}
    {first : Val source bound} {rest : Code (bound :: source) grade ty}
    {first' : Evaluation (carried.store) .reads target bound}
    {rest' : Code (carried.store :: bound :: target) grade (.product ty (carried.store))}
    (firstHolds : TranslatesValue reader guard hole .reads first first')
    (restHolds : Translates reader guard (.there bound hole) rest rest') :
    Translates reader guard hole (rest.instantiate first) (seq first' rest') :=
  ⟨Safe.subst rest _ (Safe.Equations.single_images first firstHolds.1) restHolds.1, fun guarded =>
    match firstHolds.2 guarded, restHolds.2 guarded with
    | ⟨firstOut, firstAt⟩, ⟨restOut, restAt⟩ =>
        ⟨Sound.seq_safe firstOut restOut,
          .bindValue (Binder.stable bound) firstHolds.1 restHolds.1 firstOut restOut firstAt restAt⟩⟩

/-! ### Reads -/

section Reads

variable {carried : Carried} {reader : Reader carried base} {guard : Prop}
  {source target : Ctx} {hole : Hole carried base source target}

/-- A read of the table is safe where its key is. -/
@[safe_rule] theorem readAt_safe {carried : Carried} {origin : Ctx} {source target : Ctx}
    {hole : Hole carried origin source target} {key : Val source carried.key}
    {region : Safe.Region source} (keySafe : Safe key region) : Safe (readAt hole key) region :=
  Safe.app (Safe.var _) keySafe

def SafeReader {carried : Carried} {base : Ctx} (reader : Reader carried base) (guard : Prop) : Prop :=
  ∀ {source target : Ctx} {hole : Hole carried base source target} {key : Val target carried.key},
    guard → Safe key Measure.Set.univ → Safe (reader hole key) Measure.Set.univ

variable {fetch : Var base (Evaluation.Arrow carried.store .reads carried.key carried.answer)}

@[safe_rule] theorem call_safe {key' : Val target carried.key} (keySafe' : Safe key' Measure.Set.univ) :
    Safe (Typed.Called.reader fetch hole key') Measure.Set.univ :=
  Safe.force (Safe.app (Safe.rename _ _ (Safe.var _)) (Safe.pair (Safe.rename _ _ keySafe') (Safe.var _)))

theorem TranslatesValue.read {key : Val source carried.key} {key' : Val target carried.key}
    (responds : SafeReader reader guard)
    (found : PartialRenaming.renameOption key hole.drop = some key')
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ) :
    TranslatesValue (some reader) guard hole .reads (readAt hole key) (reader hole key') :=
  ⟨readAt_safe keySafe, fun guarded =>
    ⟨responds guarded keySafe', .readSome rfl found keySafe keySafe'⟩⟩

end Reads

theorem project_promote {target : Ctx} {element ty : Ty}
    {code : Code (.list element :: target) .sfin (.product ty (.list element))}
    (mass : Safe (Code.promote (code.instantiate .listNil)) Measure.Set.univ) :
    Rewrite.LawRefines (project code)
      (.lift (.bind (.promote (code.instantiate .listNil)) (.ret (.projectFirst (.var .head))))) := by
  refine (Rewrite.Value.bind_ret_lawRefines .listNil
    (Phrase.bind code (.lift (.ret (.projectFirst (.var .head)))))).trans ?_
  let first := code.instantiate Phrase.listNil
  let pick : Code (.product ty (.list element) :: target) .prob ty :=
    .ret (.projectFirst (.var .head))
  have pickSafe : Safe pick Measure.Set.univ := Safe.ret (Safe.projectFirst (Safe.var _))
  have lifted : Rewrite.LawRefines first (.lift (.promote first)) :=
    Rewrite.LawRefines.of_meaning_eq mass.promote_body (Safe.lift mass)
      (Hom.ext fun point => by
        rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
        exact (Safe.lift_apply _ (Safe.lift mass) _).trans
          (Safe.promoteOn_apply first mass mass.promote_body _))
  exact (Rewrite.bind_source_lawRefines (.lift pick) lifted).trans
    (Rewrite.LawRefines.of_meaning_eq (Safe.bind (Safe.lift mass) (Safe.lift pickSafe))
      (Safe.lift (Safe.bind mass pickSafe)) (Safe.Equations.lift_bind _ _ _ mass pickSafe))

/-- An allocation whose rest, rewritten, translates from the empty store: the
memo table on the spine carried as a store. -/
inductive Rule : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Phrase context judgment → Prop where
  | allocate {insertion : Insertion} {context : Ctx} {keyTy result : Ty} {keyed : Key keyTy} {grade : Grade} {ty : Ty}
      {body : Code (keyTy :: context) .prob result} {rest inner : Code (Table keyTy result :: context) grade ty}
      {out : Code (Store keyTy result :: context) grade (.product ty (Store keyTy result))}
      (firstOrder : Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
      (restSafe : Safe rest Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
      (refines : Rewrite.LawRefines rest inner) :
      TranslatesAt (readCodeWith keyed body insertion) .here .reads (Latent.fill .pure ty) (Latent.passing_fill_pure (Store keyTy result) ty) inner out →
      Rule (.bind (Code.mem keyed body) rest) (project out)
  | allocateRec {context : Ctx} {key result rankTy : Ty} {grade : Grade} {ty : Ty}
      {keyed : Key key} {order : RankType rankTy} {rank : Val [key] rankTy}
      {body : Code (key :: Recursive.Masked key result :: context) .prob result}
      {rest inner : Code (.arrow key result :: context) grade ty}
      {out : Code (Store key result :: Recursive.Outer key result :: context) grade
        (.product ty (Store key result))}
      {translated : Code (Store key result ::
          Recursive.bodyBase (Recursive.fetchBase context key result) key result) .prob
        (.product result (Store key result))}
      {step : Code (Recursive.missContext (Recursive.fetchBase context key result) key result) .prob
        (.product result (Store key result))}
      (output : Syntax.FirstOrder result)
      (rankSafe : Safe rank Measure.Set.univ) (pure : Pure rank) (bodySafe : Safe body Measure.Set.univ)
      (restSafe : Safe rest Measure.Set.univ)
      (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ)
      (refines : Rewrite.LawRefines rest inner) (translatedSafe : Safe translated Measure.Set.univ)
      (sharpens : Recursive.Sharpens Recursive.missSwap translated step)
      (outSafe : Safe out Measure.Set.univ)
      (bodyAt : TranslatesAt (Typed.Called.reader (.tail .head :
          Var (Recursive.bodyBase (Recursive.fetchBase context key result) key result)
            (Recursive.Fetch key result)))
        (Hole.here : Hole (Recursive.bodyCarried key result)
          (Recursive.bodyBase (Recursive.fetchBase context key result) key result)
          (Recursive.Masked key result :: Recursive.bodyBase (Recursive.fetchBase context key result) key result)
          (Recursive.bodyBase (Recursive.fetchBase context key result) key result)) .reads (Latent.fill .pure result) (Latent.passing_fill_pure _ result)
        (body.rename Recursive.bodyRenaming) translated)
      (restAt : TranslatesAt (Typed.Called.reader (.head :
          Var (Recursive.Outer key result :: context) (Recursive.Outer key result)))
        (Hole.here : Hole (Recursive.carried key result) (Recursive.Outer key result :: context)
          (.arrow key result :: Recursive.Outer key result :: context) (Recursive.Outer key result :: context)) .reads (Latent.fill .pure ty) (Latent.passing_fill_pure _ ty)
        (inner.rename Recursive.restWeakening) out) :
      Rule (.bind (Code.memRec keyed order rank body) rest)
        (.bind (.ret (.lam (.thunk (Recursive.certifiedFetch
          (.rankFix order (Recursive.fetchRank rank) (.var .head) (Recursive.fetchStep keyed step))
          (Recursive.fetch_safe_of keyed order rank rankSafe translatedSafe sharpens))))) (project out))
  | allocateWith {context : Ctx} {key result rankTy : Ty} {grade : Grade} {ty : Ty}
      {keyed : Key key} {order : RankType rankTy} {rank : Val [key] rankTy}
      {body : Code (key :: Recursive.Masked key result :: context) .prob result}
      {rest inner : Code (.arrow key result :: context) grade ty}
      {out : Code (Store key result :: Recursive.Outer key result :: context) grade
        (.product ty (Store key result))}
      {code : Code (Recursive.fetchBase context key result) .prob
        (.product result (Store key result))}
      (restSafe : Safe rest Measure.Set.univ)
      (memSafe : Safe (Code.memRec keyed order rank body) Measure.Set.univ)
      (refines : Rewrite.LawRefines rest inner)
      (supplies : Recursive.Supplies keyed order rank body code)
      (outSafe : Safe out Measure.Set.univ)
      (restAt : TranslatesAt (Typed.Called.reader (.head :
          Var (Recursive.Outer key result :: context) (Recursive.Outer key result)))
        (Hole.here : Hole (Recursive.carried key result) (Recursive.Outer key result :: context)
          (.arrow key result :: Recursive.Outer key result :: context) (Recursive.Outer key result :: context)) .reads (Latent.fill .pure ty) (Latent.passing_fill_pure _ ty)
        (inner.rename Recursive.restWeakening) out) :
      Rule (.bind (Code.memRec keyed order rank body) rest)
        (.bind (.ret (.lam (.thunk (Recursive.certifiedFetch code supplies.safe)))) (project out))
  | bundle {tree : Bundle.StoreTree} {context : Ctx} {grade : Grade} {ty : Ty}
      {program out : Code context grade ty}
      (spine : Bundle.Spine tree context .nil [] program out) :
      Rule program out

/-- A derivation that `out` is `program` with the memo tables on its spine
carried as stores. -/
abbrev Compiled {context : Ctx} {grade : Grade} {ty : Ty} (program out : Code context grade ty) : Prop :=
  Rewrite.Closure Rule program out

/-- A compiled program rewrites to its compilation: it has the program's law
wherever the program is safe. -/
theorem Compiled.lawRefines {context : Ctx} {grade : Grade} {ty : Ty}
    {program out : Code context grade ty} (compiled : Compiled program out) :
    Rewrite.LawRefines program out :=
  Rewrite.Closure.lawRefines (fun step => by
    cases step with
    | allocate firstOrder bodySafe restSafe outSafe refines translates =>
        obtain ⟨innerSafe, _⟩ := refines.meaning restSafe
        exact (Rewrite.bind_congr_lawRefines _ refines).trans
          (Typed.Closed.allocation_lawRefines _ firstOrder bodySafe innerSafe outSafe
            (Typed.code_fundamental (Typed.Closed.model _ firstOrder bodySafe) (Typed.Closed.readsWith _ firstOrder bodySafe _)
              (Typed.Closed.normalized _ firstOrder bodySafe) translates))
    | allocateRec output rankSafe pure bodySafe restSafe memSafe refines translatedSafe sharpens
        outSafe bodyAt restAt =>
        obtain ⟨innerSafe, _⟩ := refines.meaning restSafe
        exact (Rewrite.bind_congr_lawRefines _ refines).trans
          (Recursive.allocateRec_lawRefines _ output _ _ rankSafe bodySafe pure innerSafe memSafe
            translatedSafe bodyAt sharpens outSafe restAt)
    | allocateWith restSafe memSafe refines supplies outSafe restAt =>
        obtain ⟨innerSafe, _⟩ := refines.meaning restSafe
        exact (Rewrite.bind_congr_lawRefines _ refines).trans
          (Recursive.allocateWith_lawRefines _ _ _ innerSafe memSafe supplies outSafe restAt)
    | bundle spine =>
        exact spine.lawRefines) compiled

/-- A multi-store spine derivation compiles the program in a single pass. -/
theorem Compiled.bundle {tree : Bundle.StoreTree} {context : Ctx} {grade : Grade} {ty : Ty}
    {program out : Code context grade ty}
    (spine : Bundle.Spine tree context .nil [] program out) :
    Compiled program out :=
  .rule (.bundle spine)

/-- A compilation followed by a rewrite of it: the program rewrites to what
the compilation rewrites to. -/
theorem Compiled.prepared_lawRefines {context : Ctx} {grade : Grade} {ty : Ty}
    {program prepared : Code context grade ty}
    (compiled : ∃ out, Compiled program out ∧ Rewrite.LawRefines out prepared) :
    Rewrite.LawRefines program prepared := by
  obtain ⟨_, compiles, refines⟩ := compiled
  exact compiles.lawRefines.trans refines

/-- An allocation whose compiled rest translates from the empty store. -/
theorem Compiled.allocate {insertion : Insertion} {context : Ctx} {keyTy result : Ty} {keyed : Key keyTy} {grade : Grade} {ty : Ty}
    {body : Code (keyTy :: context) .prob result} {rest inner : Code (Table keyTy result :: context) grade ty}
    {out : Code (Store keyTy result :: context) grade (.product ty (Store keyTy result))}
    (firstOrder : Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (compiled : Compiled rest inner)
    (translates : TranslatesAt (readCodeWith keyed body insertion) .here .reads (Latent.fill .pure ty)
      (Latent.passing_fill_pure (Store keyTy result) ty) inner out) :
    Compiled (.bind (Code.mem keyed body) rest) (project out) :=
  .rule (.allocate firstOrder bodySafe restSafe outSafe compiled.lawRefines translates)

/-- An allocation whose rest translates, as the compiler finds it. -/
theorem Translates.allocate {insertion : Insertion} {context : Ctx} {keyTy result : Ty} {keyed : Key keyTy} {grade : Grade} {ty : Ty}
    {body : Code (keyTy :: context) .prob result} {rest inner : Code (Table keyTy result :: context) grade ty}
    {out : Code (Store keyTy result :: context) grade (.product ty (Store keyTy result))}
    (firstOrder : Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (compiled : Compiled rest inner)
    (translates : Translates (some (readCodeWith keyed body insertion)) (Safe body Measure.Set.univ) .here inner out) :
    Compiled (.bind (Code.mem keyed body) rest) (project out) :=
  .allocate firstOrder bodySafe restSafe (translates.2 bodySafe).1 compiled (translates.2 bodySafe).2

/-- A recursive table's allocation as the compiler finds it: the rest compiles,
and beneath the fetch it translates from the empty store; the body translates
read through a fetch, and its translation is placed into `missContext` by the
swap renaming. -/
theorem Translates.allocateRec {context : Ctx} {key result rankTy : Ty} {grade : Grade} {ty : Ty}
    {keyed : Key key} {order : RankType rankTy} {rank : Val [key] rankTy}
    {body : Code (key :: Recursive.Masked key result :: context) .prob result}
    {rest inner : Code (.arrow key result :: context) grade ty}
    {out : Code (Store key result :: Recursive.Outer key result :: context) grade
      (.product ty (Store key result))}
    {translated : Code (Store key result ::
        Recursive.bodyBase (Recursive.fetchBase context key result) key result) .prob
      (.product result (Store key result))}
    {step : Code (Recursive.missContext (Recursive.fetchBase context key result) key result) .prob
      (.product result (Store key result))}
    (output : Syntax.FirstOrder result)
    (rankSafe : Safe rank Measure.Set.univ) (pure : Pure rank) (bodySafe : Safe body Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ)
    (compiled : Compiled rest inner)
    (bodyTranslates : Translates (some (Typed.Called.reader (.tail .head :
        Var (Recursive.bodyBase (Recursive.fetchBase context key result) key result)
          (Recursive.Fetch key result)))) True
      (Hole.here : Hole (Recursive.bodyCarried key result)
          (Recursive.bodyBase (Recursive.fetchBase context key result) key result)
          (Recursive.Masked key result :: Recursive.bodyBase (Recursive.fetchBase context key result) key result)
          (Recursive.bodyBase (Recursive.fetchBase context key result) key result)) (body.rename Recursive.bodyRenaming) translated)
    (sharpens : Recursive.Sharpens Recursive.missSwap translated step)
    (restTranslates : Translates (some (Typed.Called.reader (.head :
        Var (Recursive.Outer key result :: context) (Recursive.Outer key result)))) True
      (Hole.here : Hole (Recursive.carried key result) (Recursive.Outer key result :: context)
          (.arrow key result :: Recursive.Outer key result :: context) (Recursive.Outer key result :: context)) (inner.rename Recursive.restWeakening) out) :
    Compiled (.bind (Code.memRec keyed order rank body) rest)
      (.bind (.ret (.lam (.thunk (Recursive.certifiedFetch
        (.rankFix order (Recursive.fetchRank rank) (.var .head) (Recursive.fetchStep keyed step))
        (Recursive.fetch_safe_of keyed order rank rankSafe
          (bodyTranslates.2 trivial).1 sharpens)))))
        (project out)) :=
  .rule (.allocateRec output rankSafe pure bodySafe restSafe
    (Safe.memRecOn keyed order pure output (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe))
    compiled.lawRefines
    (bodyTranslates.2 trivial).1 sharpens (restTranslates.2 trivial).1
    (bodyTranslates.2 trivial).2 (restTranslates.2 trivial).2)

/-- A recursive table's allocation with a supplied fetch, as the compiler finds
it: the rest compiles, and beneath the fetch it translates from the empty
store. -/
theorem Translates.allocateWith {context : Ctx} {key result rankTy : Ty} {grade : Grade} {ty : Ty}
    {keyed : Key key} {order : RankType rankTy} {rank : Val [key] rankTy}
    {body : Code (key :: Recursive.Masked key result :: context) .prob result}
    {rest inner : Code (.arrow key result :: context) grade ty}
    {out : Code (Store key result :: Recursive.Outer key result :: context) grade
      (.product ty (Store key result))}
    {code : Code (Recursive.fetchBase context key result) .prob
      (.product result (Store key result))}
    (supplies : Recursive.Supplies keyed order rank body code)
    (output : Syntax.FirstOrder result) (pure : Pure rank) (bodySafe : Safe body Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ)
    (compiled : Compiled rest inner)
    (restTranslates : Translates (some (Typed.Called.reader (.head :
        Var (Recursive.Outer key result :: context) (Recursive.Outer key result)))) True
      (Hole.here : Hole (Recursive.carried key result) (Recursive.Outer key result :: context)
          (.arrow key result :: Recursive.Outer key result :: context) (Recursive.Outer key result :: context)) (inner.rename Recursive.restWeakening) out) :
    Compiled (.bind (Code.memRec keyed order rank body) rest)
      (.bind (.ret (.lam (.thunk (Recursive.certifiedFetch code supplies.safe)))) (project out)) :=
  .rule (.allocateWith restSafe
    (Safe.memRecOn keyed order pure output (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe))
    compiled.lawRefines supplies (restTranslates.2 trivial).1 (restTranslates.2 trivial).2)

/-- Finish a multi-store spine via `Translates`. -/
theorem Bundle.Spine.finishTranslates {tree : Bundle.StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : Bundle.PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)} {grade : Grade} {ty : Ty}
    {rest inner : Code src grade ty}
    {out : Code (tree.ty :: tgt) grade (.product ty tree.ty)}
    (restSafe : Safe rest Measure.Set.univ)
    (compiled : Compiled rest inner)
    (restTranslates : Translates (base := base) none True (ph.toHole tablesTy)
      (inner.rename (ph.weakenDummy (Bundle.bundleCarried tablesTy tree.ty).table)) out) :
    Bundle.Spine tree base ph active rest (Bundle.projectTree tree out) :=
  .finish restSafe compiled.lawRefines (restTranslates.2 trivial).1 (restTranslates.2 trivial).2

/-- Step a multi-store spine past a `mem` allocation via `Translates`, deriving
the tail's safety from `tail.safe`. -/
theorem Bundle.Spine.consMemTranslates {tree : Bundle.StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : Bundle.PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)} {key result : Ty} {grade : Grade} {ty : Ty}
    (p0 : Bundle.Slot tree key result) (fresh : p0.path ∉ active)
    (keyed : Key key) (firstOrder : Syntax.FirstOrder result)
    {body : Code (key :: src) .prob result}
    {body' : Code (tree.ty :: key :: tgt) .prob (.product result tree.ty)}
    {rest : Code (.arrow key result :: src) grade ty}
    {restOut : Code (Bundle.FetchS tree.ty key result :: tgt) grade ty}
    (bodySafe : Safe body Measure.Set.univ)
    (bodyTranslates : Translates (base := base) none True (.there key (ph.toHole tablesTy))
      (body.rename (Renaming.lift (ph.weakenDummy (Bundle.bundleCarried tablesTy tree.ty).table))) body')
    (tail : Bundle.Spine tree base (.table key result ph) (p0.path :: active) rest restOut) :
    Bundle.Spine tree base ph active (.bind (.mem keyed body) rest)
      (.bind (.ret (Bundle.memFetchVal p0 keyed body' (bodyTranslates.2 trivial).1)) restOut) :=
  .consMem p0 fresh keyed firstOrder bodySafe tail.safe.1 (bodyTranslates.2 trivial).1
    (bodyTranslates.2 trivial).2 tail

/-- Step a multi-store spine past a `memRec` allocation via `Translates`, deriving
the tail's safety from `tail.safe`. -/
theorem Bundle.Spine.consMemRecTranslates {tree : Bundle.StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : Bundle.PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)} {key result rankTy : Ty} {grade : Grade} {ty : Ty}
    (p0 : Bundle.Slot tree key result) (fresh : p0.path ∉ active)
    (keyed : Key key) (output : Syntax.FirstOrder result)
    (order : RankType rankTy) (rank : Val [key] rankTy)
    {body : Code (key :: Recursive.Masked key result :: src) .prob result}
    {body' : Code (tree.ty :: key :: Bundle.MaskedFetchS tree.ty key result :: tgt) .prob (.product result tree.ty)}
    {rest : Code (.arrow key result :: src) grade ty}
    {restOut : Code (Bundle.FetchS tree.ty key result :: tgt) grade ty}
    (rankSafe : Safe rank Measure.Set.univ) (pure : Pure rank)
    (bodySafe : Safe body Measure.Set.univ)
    (bodyTranslates : Translates (base := base) none True
      (.there key (.reading (Bundle.tableLatent key (.sum .unit result))
        (Bundle.tableLatent_passing tree.ty key (.sum .unit result))
        (ph.toHole (.product (Recursive.Masked key result) tablesTy))))
      (body.rename (Renaming.lift (Renaming.lift (ph.weakenDummy
        (Bundle.bundleCarried (.product (Recursive.Masked key result) tablesTy) tree.ty).table))))
      body')
    (tail : Bundle.Spine tree base (.table key result ph) (p0.path :: active) rest restOut) :
    Bundle.Spine tree base ph active (.bind (.memRec keyed order rank body) rest)
      (.bind (.ret (Bundle.memRecFetchVal p0 keyed order rank rankSafe body' (bodyTranslates.2 trivial).1)) restOut) :=
  .consMemRec p0 fresh keyed output order rank rankSafe pure bodySafe tail.safe.1
    (bodyTranslates.2 trivial).1 (bodyTranslates.2 trivial).2 tail

/-- Step a multi-store spine past a pure binding, deriving the tail's safety from `tail.safe`. -/
theorem Bundle.Spine.consPureTranslates {tree : Bundle.StoreTree} {base : Ctx}
    {tablesTy : Ty} {src tgt : Ctx} {ph : Bundle.PrefixHole tree base tablesTy src tgt}
    {active : List (List Bool)} {bound : Ty} {grade : Grade} {ty : Ty}
    {val : Val src bound} {val' : Val tgt bound}
    {rest : Code (bound :: src) grade ty}
    {restOut : Code (bound :: tgt) grade ty}
    (found : PartialRenaming.renameOption
      (val.rename (ph.weakenDummy (Bundle.bundleCarried tablesTy tree.ty).table))
      (ph.toHole tablesTy).drop = some val')
    (valSafe : Safe val Measure.Set.univ) (valSafe' : Safe val' Measure.Set.univ)
    (tail : Bundle.Spine tree base (.pure bound ph) active rest restOut) :
    Bundle.Spine tree base ph active (.bind (.ret val) rest) (.bind (.ret val') restOut) :=
  .consPure found valSafe valSafe' tail.safe.1 tail

@[safe_rule] theorem unpair_safe_rule {storeTy bound : Ty} {target : Ctx} {ty : Ty}
    {boundVar : Var (storeTy :: bound :: target) ty} :
    Safe (unpair (store := storeTy) (target := target) (bound := bound) boundVar) Measure.Set.univ :=
  Sound.unpair_safe boundVar

@[safe_rule] theorem drawSubst_safe_rule {keyTy result : Ty} {base source target : Ctx}
    {hole : Hole (Carried.memo keyTy result) base source target} {key : Val target keyTy}
    (keySafe : Safe key Measure.Set.univ) {ty : Ty} {boundVar : Var (keyTy :: base) ty} :
    Safe (drawSubst hole key boundVar) Measure.Set.univ :=
  Sound.drawSubst_safe hole keySafe boundVar

@[safe_rule] theorem foldSubst_safe_rule {storeTy element state : Ty} {target : Ctx} {ty : Ty}
    {boundVar : Var (storeTy :: element :: state :: target) ty} :
    Safe (foldSubst (store := storeTy) (target := target) (element := element) (state := state) boundVar)
      Measure.Set.univ :=
  Sound.foldSubst_safe boundVar

@[safe_rule] theorem rankUnpair_safe_rule {storeTy againTy state : Ty} {target : Ctx} {ty : Ty}
    {boundVar : Var (storeTy :: state :: againTy :: target) ty} :
    Safe (rankUnpair (store := storeTy) (target := target) (againTy := againTy) (state := state) boundVar)
      Measure.Set.univ :=
  Sound.rankUnpair_safe boundVar

@[safe_rule] theorem evaluation_raise_safe {store : Ty} {context : Ctx} {ty : Ty}
    {value : Val context ty} (valueSafe : Safe value Measure.Set.univ) :
    Safe (Evaluation.raise (store := store) value) Measure.Set.univ :=
  Safe.ret (Safe.pair (Safe.rename _ _ valueSafe) (Safe.var _))

@[safe_rule] theorem evaluation_valueBranch_pure_safe {store : Ty} {context : Ctx}
    {left right answer : Ty} {scrutinee : Val context (.sum left right)}
    {first : Evaluation store .pure (left :: context) answer}
    {second : Evaluation store .pure (right :: context) answer}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    Safe (Evaluation.valueBranch .pure scrutinee first second) Measure.Set.univ :=
  Safe.valueSumCases scrutineeSafe (Safe.safe_restrict _ (fun _ _ => trivial) firstSafe)
    (Safe.safe_restrict _ (fun _ _ => trivial) secondSafe)

@[safe_rule] theorem evaluation_valueBranch_reads_safe {store : Ty} {context : Ctx}
    {left right answer : Ty} {scrutinee : Val context (.sum left right)}
    {first : Evaluation store .reads (left :: context) answer}
    {second : Evaluation store .reads (right :: context) answer}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    Safe (Evaluation.valueBranch .reads scrutinee first second) Measure.Set.univ :=
  Sound.sumCases_safe (Safe.rename _ _ scrutineeSafe)
    (Safe.rename _ _ firstSafe) (Safe.rename _ _ secondSafe)

attribute [safe_rule] Sound.keep_safe Sound.seq_safe Sound.project_safe Sound.projectFrom_safe
  Sound.readCode_safe Sound.readCodeWith_safe Sound.hitCode_safe Sound.heldCode_safe Sound.missCode_safe Sound.extendedCode_safe
  Sound.distribute_safe Sound.outcome_safe Sound.rankPair_safe Sound.callRankAgain_safe Sound.curriedRankAgain_safe
  call_safe
  Recursive.fetchRank_safe Recursive.showCode_safe Recursive.maskedFetch_safe
  Recursive.fetchStep_safe Recursive.rankFix_safe Recursive.fetchValue_safe
  Recursive.rankAt_safe Recursive.keyAt_safe Recursive.clampCode_safe
  Recursive.appendCode_safe Recursive.fetchMiss_safe
  Bundle.StoreTree.empty_safe Bundle.Slot.get_safe Bundle.Slot.set_safe Bundle.projectTree_safe
  Bundle.fetchRankS_safe Bundle.maskedFetchS_safe Recursive.certifiedFetchCode_safe
  Bundle.memFetchCode_safe Bundle.memRecStep_safe Bundle.memRecFetchCode_safe

theorem empty_images {target : Ctx} (substitution : Substitution [] target) :
    ∀ {ty : Ty} (boundVar : Var [] ty), Safe (substitution boundVar) Measure.Set.univ :=
  fun boundVar => nomatch boundVar

end RePPL.Ch.Meaning.Memo.Translate
