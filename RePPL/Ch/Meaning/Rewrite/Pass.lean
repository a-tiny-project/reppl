module

public import RePPL.Ch.Meaning.Fix.Congr
public import RePPL.Ch.Meaning.Rewrite.Closure
public import RePPL.Ch.Syntax.Site
meta import Trust.Claim

@[expose] public section

/-!
# A normalizing pass over rewrite steps

A `Step` is a partial rewrite at a phrase's root with its law: whatever it
rewrites, it refines (`LawRefines`). `normalize` runs a list of steps over any
phrase, bottom-up: it normalizes a phrase's children, tries the steps at the
root in order, and normalizes again what the first step that fires returns.
Fuel bounds the passes, so the pass is total; fuel bounds only how far it
normalizes, never what its result means.

The children it reads are those a rewrite carries through: a bind's two sides
(`bind_source_lawRefines`, `bind_congr_lawRefines`), a case split's branches, a
`vmap`'s body, a fold's initial code and step, a lift's and a promotion's body,
and a `fix` body. A `fix` carries a rewrite of its body only where both bodies read
(`Fix.Congr.fix_congr_lawRefines`), so the pass decides that for both, with the
`Accept` it is given, and keeps the `fix` as it was when either does not read.
Its law is unconditional (`normalize_lawRefines`).

`association` reassociates a bind of a bind after a source of either grade
(`bind_assoc_lawRefines`, `bind_assoc_sfin_lawRefines`), and `commuting` moves a
bind into the branches of a case split it binds (`bind_sumCases_lawRefines`).
Together they bring a bind's source to one that is neither a bind nor a case
split: the shape the CPS compiler reads a `fix` body's calls in.

A step states, beside its law, where the binders of the nodes it reads go
(`Step.occurrences`): each to the binders of the rewritten phrase it becomes,
or to none when the step removes it; a step that does not track them removes
them all (`Occurrences.removes`). A binder is named by its position, never by
the code it binds, since two binders can bind equal code. Preparation
(`Rewrite.Prepare`) composes these maps to carry a written binder to its
occurrences in the prepared program.

A step also runs alone, as a computation `Step.run` with its law
(`Step.run_lawRefines`). `association_lawRefines` and `commuting_lawRefines`
state each step's law in the form a law-rewrite registry reads: the one premise
`run phrase = .ok rewritten` computes the rewritten program.

`returning` reduces a bind of a return of a value that is not first order, such
as a thunk, to its body at the returned value (`ret_bind_lawRefines`). A
binding of a value whose type `firstOrder?` decides stays as written: no step
reduces what a first-order value meets, so putting it for its binder would only
copy it. `forcing` reduces a forced thunk
to the code it suspends (`force_thunk_lawRefines`), and a forced abstraction
applied to a value to the force of its body at the value (`beta_lawRefines`,
`force_congr_lawRefines`). `regrouping` groups a return with the source before
it where the code after the return reads only the returned value
(`ret_regroup_lawRefines`, `ret_regroup_sfin_lawRefines`): `x ← p; y ← ret v; k`
becomes `y ← (x ← p; ret v); k`, so a draw and the value computed from it stand
as one source, the shape a walk reads a uniform and its comparison in. That law
asks the code after the return to be safe on every region, so the step takes
only code the builder reconstructs at a first-order result (`Safe.build`).
`reduce` runs the three as a pass that rewrites no `fix` body
(`Accept.nothing`), and `reduce_lawRefines` states its law in the registry's
form. `fires` tells, without running a pass, whether any of its steps
fires in a phrase, so `reducible` tells whether `reduce` rewrites one.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite.Pass

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning.Safe (Accept)
open RePPL.Ch.Meaning.Fix.Congr (Opened readable readable_sound fix_congr_lawRefines)

/-- Where a rewrite takes the binders of the phrase it rewrites. -/
inductive Occurrences where
  /-- Each binder of the nodes the rewrite reads, named by its slot, the path
  (`Syntax.Site`) from the rewrite's root to the body it binds, goes to the
  listed slots of the rewritten phrase, to none when the rewrite removes it. A
  slot the phrase does not have is not read. A binder beneath the nodes the
  rewrite reads moves with its subterm. -/
  | moves (slots : List (Syntax.Site × List Syntax.Site))
  /-- The rewrite keeps no binder's identity: every binder of the phrase it
  rewrites is removed. -/
  | removes

/-- A partial rewrite at a phrase's root, with its law and where it takes
binders. -/
structure Step where
  apply : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  sound : ∀ {context : Ctx} {judgment : Judgment} (phrase rewritten : Phrase context judgment),
    apply phrase = some rewritten → LawRefines phrase rewritten
  occurrences : Occurrences

/-- The first step that rewrites a phrase, and what it returns. -/
def first : List Step → {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  | [], _, _, _ => none
  | step :: steps, _, _, phrase =>
      match step.apply phrase with
      | some rewritten => some rewritten
      | none => first steps phrase

theorem first_sound : (steps : List Step) → ∀ {context : Ctx} {judgment : Judgment}
    (phrase rewritten : Phrase context judgment), first steps phrase = some rewritten →
      LawRefines phrase rewritten
  | [], _, _, _, _, found => by cases found
  | step :: steps, _, _, phrase, rewritten, found => by
      unfold first at found
      cases applied : step.apply phrase with
      | some stepped =>
          rw [applied] at found
          cases found
          exact step.sound phrase _ applied
      | none =>
          rw [applied] at found
          exact first_sound steps phrase rewritten found

section Descend

variable (accept : Accept)

/-- A `fix` with its body rewritten, where both bodies read. -/
def fixWith {context : Ctx} {state result : Ty} (init : Val context state)
    (body rewritten : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result) :
    Code context .sfin result :=
  if readable accept Safe.FixScope.dropSecond (.tail .head) body &&
      readable accept Safe.FixScope.dropSecond (.tail .head) rewritten then
    .fix init rewritten
  else .fix init body

/-- A phrase with `normalized` run on the children a rewrite carries through. -/
def descend (normalized : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
      Phrase context judgment) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Phrase context judgment
  | _, _, .bind source body => .bind (normalized source) (normalized body)
  | _, _, .sumCases scrutinee first second => .sumCases scrutinee (normalized first) (normalized second)
  | _, _, .vmap values body => .vmap values (normalized body)
  | _, _, .foldM initial step rows => .foldM (normalized initial) (normalized step) rows
  | _, _, .lift body => .lift (normalized body)
  | _, _, .promote body => .promote (normalized body)
  | _, _, .fix init body => fixWith accept init body (normalized body)
  | _, _, .rankFix order rank init body => .rankFix order rank init (normalized body)
  | _, _, phrase => phrase

theorem fixWith_lawRefines {context : Ctx} {state result : Ty} (init : Val context state)
    {body rewritten : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    (refines : LawRefines body rewritten) :
    LawRefines (Phrase.fix init body) (fixWith accept init body rewritten) := by
  unfold fixWith
  split
  next both =>
    simp only [Bool.and_eq_true] at both
    exact fix_congr_lawRefines (readable_sound _ Opened.root body (Nat.le_refl _) both.1)
      (readable_sound _ Opened.root rewritten (Nat.le_refl _) both.2) refines
  next => exact LawRefines.refl _

theorem descend_lawRefines
    {normalized : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
      Phrase context judgment}
    (refines : ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      LawRefines phrase (normalized phrase)) :
    ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      LawRefines phrase (descend accept normalized phrase) := by
  intro context judgment phrase
  cases phrase with
  | bind source body =>
      exact (bind_source_lawRefines body (refines source)).trans
        (bind_congr_lawRefines _ (refines body))
  | sumCases scrutinee first second =>
      exact sumCases_congr_lawRefines scrutinee (refines first) (refines second)
  | vmap values body => exact vmap_congr_lawRefines values (refines body)
  | foldM initial step rows => exact foldM_congr_lawRefines rows (refines initial) (refines step)
  | lift body => exact lift_congr_lawRefines (refines body)
  | promote body => exact promote_congr_lawRefines (refines body)
  | fix init body => exact fixWith_lawRefines accept init (refines body)
  | rankFix order rank init body => exact rankFix_congr_lawRefines order rank init (refines body)
  | _ => exact LawRefines.refl _

end Descend

/-- Run the steps over a phrase, bottom-up, for `fuel` passes: normalize the
children, then rewrite at the root by the first step that fires and normalize
its result. -/
def normalize (steps : List Step) (accept : Accept) :
    Nat → {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
      Phrase context judgment
  | 0, _, _, phrase => phrase
  | fuel + 1, _, _, phrase =>
      let children := descend accept (normalize steps accept fuel) phrase
      match first steps children with
      | some rewritten => normalize steps accept fuel rewritten
      | none => children

/-- THE LAW. The pass refines every phrase. -/
@[trust_claim] theorem normalize_lawRefines (steps : List Step) (accept : Accept) :
    (fuel : Nat) → ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      LawRefines phrase (normalize steps accept fuel phrase)
  | 0, _, _, phrase => LawRefines.refl phrase
  | fuel + 1, _, _, phrase => by
      have descended :=
        descend_lawRefines accept (normalize_lawRefines steps accept fuel) phrase
      unfold normalize
      dsimp only
      split
      next rewritten found =>
        exact (descended.trans (first_sound steps _ _ found)).trans
          (normalize_lawRefines steps accept fuel rewritten)
      next => exact descended

def sweep (steps : List Step) (accept : Accept) :
    Nat → {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Phrase context judgment
  | 0, _, _, phrase => phrase
  | fuel + 1, _, _, phrase =>
      let children := descend accept (sweep steps accept fuel) phrase
      match first steps children with
      | some rewritten => rewritten
      | none => children

theorem sweep_lawRefines (steps : List Step) (accept : Accept) :
    (fuel : Nat) → ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      LawRefines phrase (sweep steps accept fuel phrase)
  | 0, _, _, phrase => LawRefines.refl phrase
  | fuel + 1, _, _, phrase => by
      have descended := descend_lawRefines accept (sweep_lawRefines steps accept fuel) phrase
      unfold sweep
      dsimp only
      split
      next rewritten found => exact descended.trans (first_sound steps _ _ found)
      next => exact descended

/-! ### Two steps -/

/-- A bind of a bind, reassociated after its source, at the source's grade. -/
def reassociate {context : Ctx} {first middle ty : Ty} :
    {left inner outer : Grade} → Code context left first → Code (first :: context) inner middle →
      Code (middle :: context) outer ty →
      Code context (Grade.join (Grade.join left inner) outer) ty
  | .prob, inner, outer, program, next, body =>
      .bind (left := .prob) (right := Grade.join inner outer) program (.bind next
        (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))))
  | .sfin, inner, outer, program, next, body =>
      .bind (left := .sfin) (right := Grade.join inner outer) program (.bind next
        (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))))

theorem reassociate_lawRefines {context : Ctx} {first middle ty : Ty} :
    {left inner outer : Grade} → (program : Code context left first) →
      (next : Code (first :: context) inner middle) → (body : Code (middle :: context) outer ty) →
      LawRefines (Phrase.bind (Phrase.bind program next) body) (reassociate program next body)
  | .prob, _, _, program, next, body => bind_assoc_lawRefines program next body
  | .sfin, _, _, program, next, body => bind_assoc_sfin_lawRefines program next body

/-- A bind's source, when it is a bind, reassociated. -/
def associateSource {context : Ctx} {first ty : Ty} :
    {left right : Grade} → Code context left first → Code (first :: context) right ty →
      Option (Code context (Grade.join left right) ty)
  | _, _, .bind program next, body => some (reassociate program next body)
  | _, _, _, _ => none

/-- A bind of a bind, reassociated. -/
def associate : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  | _, _, .bind source body => associateSource source body
  | _, _, _ => none

/-- Reassociate a bind of a bind. -/
def association : Step where
  apply := associate
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | bind source body =>
        cases source with
        | bind program next =>
            cases found
            exact reassociate_lawRefines program next body
        | _ => cases found
    | _ => cases found
  occurrences := .moves [
    ([Syntax.Site.bindBody], [[Syntax.Site.bindBody, Syntax.Site.bindBody]]),
    ([Syntax.Site.bindFirst, Syntax.Site.bindBody], [[Syntax.Site.bindBody]])]

/-- A bind's source, when it is a case split, with the bind moved into its
branches. -/
def commuteSource {context : Ctx} {first ty : Ty} :
    {grade right : Grade} → Code context grade first → Code (first :: context) right ty →
      Option (Code context (Grade.join grade right) ty)
  | _, _, .sumCases (left := left) (right := rightTy) scrutinee firstBranch secondBranch, body =>
      some (.sumCases scrutinee
        (.bind firstBranch
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken left))))
        (.bind secondBranch
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken rightTy)))))
  | _, _, _, _ => none

/-- A bind of a case split, moved into its branches. -/
def commute : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  | _, _, .bind source body => commuteSource source body
  | _, _, _ => none

/-- Move a bind into the branches of a case split it binds. -/
def commuting : Step where
  apply := commute
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | bind source body =>
        cases source with
        | sumCases scrutinee firstBranch secondBranch =>
            cases found
            exact bind_sumCases_lawRefines scrutinee firstBranch secondBranch body
        | _ => cases found
    | _ => cases found
  occurrences := .moves [
    ([Syntax.Site.bindBody],
      [[Syntax.Site.sumCasesLeft, Syntax.Site.bindBody],
        [Syntax.Site.sumCasesRight, Syntax.Site.bindBody]]),
    ([Syntax.Site.bindFirst, Syntax.Site.sumCasesLeft], [[Syntax.Site.sumCasesLeft]]),
    ([Syntax.Site.bindFirst, Syntax.Site.sumCasesRight], [[Syntax.Site.sumCasesRight]])]

/-- The steps that bring a bind's source to one that is neither a bind nor a
case split. -/
def sequencing : List Step := [association, commuting]

/-! ### One step at a time -/

/-- A step as a computation: what it rewrites a phrase to, or why it does
not. -/
def Step.run (step : Step) {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Except String (Phrase context judgment) :=
  match step.apply phrase with
  | some rewritten => .ok rewritten
  | none => .error "the step does not rewrite this phrase"

theorem Step.run_lawRefines (step : Step) {context : Ctx} {judgment : Judgment}
    {phrase rewritten : Phrase context judgment} (computed : step.run phrase = .ok rewritten) :
    LawRefines phrase rewritten := by
  unfold Step.run at computed
  cases applied : step.apply phrase with
  | some stepped =>
      rw [applied] at computed
      cases computed
      exact step.sound phrase _ applied
  | none =>
      rw [applied] at computed
      cases computed

/-- A bind of a bind reassociates, as one rewrite. -/
@[trust_claim] theorem association_lawRefines {context : Ctx} {judgment : Judgment}
    {phrase rewritten : Phrase context judgment} (computed : association.run phrase = .ok rewritten) :
    LawRefines phrase rewritten :=
  association.run_lawRefines computed

/-- A bind of a case split moves into its branches, as one rewrite. -/
@[trust_claim] theorem commuting_lawRefines {context : Ctx} {judgment : Judgment}
    {phrase rewritten : Phrase context judgment} (computed : commuting.run phrase = .ok rewritten) :
    LawRefines phrase rewritten :=
  commuting.run_lawRefines computed

/-! ### Reduction -/

/-- A forced abstraction applied to a value: the force of its body at the
value. -/
def forceApplied {context : Ctx} {argument : Ty} {grade : Grade} {result : Ty} :
    Val context (.arrow argument (.thunk grade result)) → Val context argument →
      Option (Code context grade result)
  | .lam body, value => some (.force (body.instantiate value))
  | _, _ => none

/-- A forced suspension, reduced: a thunk to the code it suspends, and an
abstraction applied to a value to the force of its body at the value. -/
def forceValue {context : Ctx} {grade : Grade} {result : Ty} :
    Val context (.thunk grade result) → Option (Code context grade result)
  | .thunk body => some body
  | .app function value => forceApplied function value
  | _ => none

/-- A force, reduced where its suspension is a thunk or an abstraction applied
to a value. -/
def reduceForce : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  | _, _, .force suspended => forceValue suspended
  | _, _, _ => none

/-- Reduce a forced thunk, and a forced abstraction applied to a value. -/
def forcing : Step where
  apply := reduceForce
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | force suspended =>
        cases suspended with
        | thunk body =>
            cases found
            exact force_thunk_lawRefines _
        | app function value =>
            cases function with
            | lam body =>
                cases found
                exact force_congr_lawRefines (beta_lawRefines _ _)
            | _ => cases found
        | _ => cases found
    | _ => cases found
  occurrences :=
    .moves [([Syntax.Site.forceSuspended, Syntax.Site.appFunction, Syntax.Site.lamBody], [])]

/-- A bind's source, when it returns a value that is not first order, with the
value put for the body's binder. -/
def returnSource {context : Ctx} {first ty : Ty} :
    {left right : Grade} → Code context left first → Code (first :: context) right ty →
      Option (Code context (Grade.join left right) ty)
  | _, _, .ret value, body =>
      if (Syntax.FirstOrderDecision.firstOrder? first).isSome then none
      else some (body.instantiate value)
  | _, _, _, _ => none

/-- A bind of a return of a value that is not first order, reduced. -/
def reduceBind : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Option (Phrase context judgment)
  | _, _, .bind source body => returnSource source body
  | _, _, _ => none

/-- Reduce a bind of a return of a value that is not first order, such as a
thunk. -/
def returning : Step where
  apply := reduceBind
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | bind source body =>
        cases source with
        | ret value =>
            simp only [reduceBind, returnSource] at found
            split at found
            · cases found
            · cases found
              exact ret_bind_lawRefines (LawRefines.refl value) body
        | _ => cases found
    | _ => cases found
  occurrences := .moves [([Syntax.Site.bindBody], [])]

/-- A return after a source, grouped with the source, at the source's grade. -/
def regroup {context : Ctx} {first middle ty : Ty} :
    {left outer : Grade} → Code context left first → Val (first :: context) middle →
      Code (middle :: context) outer ty →
      Code context (Grade.join left (Grade.join .prob outer)) ty
  | .prob, _, program, value, body => .bind (.bind (left := .prob) program (.ret value)) body
  | .sfin, _, program, value, body => .bind (.bind (left := .sfin) program (.ret value)) body

theorem regroup_lawRefines {context : Ctx} {first middle ty : Ty} :
    {left outer : Grade} → (program : Code context left first) →
      (value : Val (first :: context) middle) → (body : Code (middle :: context) outer ty) →
      Safe body Probability.Measure.Set.univ →
      LawRefines
        (Phrase.bind program (Phrase.bind (Phrase.ret value)
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
        (regroup program value body)
  | .prob, _, program, value, body, bodySafe => ret_regroup_lawRefines program value body bodySafe
  | .sfin, _, program, value, body, bodySafe =>
      ret_regroup_sfin_lawRefines program value body bodySafe

/-- A continuation's source, when it returns a value and the code after it reads
only that value, grouped with the bind's source. The code after the return is
asked to be one the builder reconstructs at a first-order result, so that it
is safe on every region (`Safe.build`). -/
noncomputable def regroupReturn {context : Ctx} {first middle ty : Ty} :
    {left grade right : Grade} → Code context left first → Code (first :: context) grade middle →
      Code (middle :: first :: context) right ty →
      Option (Code context (Grade.join left (Grade.join grade right)) ty)
  | _, _, _, program, .ret value, rest =>
      match Syntax.Binding.PartialRenaming.dropSecond? rest with
      | some body =>
          if Meaning.FirstOrder.Buildable.buildable body &&
              (Syntax.FirstOrderDecision.firstOrder? ty).isSome then
            some (regroup program value body)
          else none
      | none => none
  | _, _, _, _, _, _ => none

/-- A bind's continuation, when it is a bind, with its source grouped with the
bind's source where `regroupReturn` does so. -/
noncomputable def regroupBody {context : Ctx} {first ty : Ty} :
    {left right : Grade} → Code context left first → Code (first :: context) right ty →
      Option (Code context (Grade.join left right) ty)
  | _, _, program, .bind returned rest => regroupReturn program returned rest
  | _, _, _, _ => none

/-- A bind whose continuation returns a value read alone by the code after it,
regrouped. -/
noncomputable def regroupAt : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Option (Phrase context judgment)
  | _, _, .bind source body => regroupBody source body
  | _, _, _ => none

/-- Group a return with the source before it, where the code after the return
reads only the returned value. -/
noncomputable def regrouping : Step where
  apply := regroupAt
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | bind source continuation =>
        cases continuation with
        | bind returned rest =>
            cases returned with
            | ret value =>
                simp only [regroupAt, regroupBody, regroupReturn] at found
                split at found
                next body dropped =>
                  split at found
                  next fits =>
                    cases found
                    simp only [Bool.and_eq_true] at fits
                    obtain rfl := Syntax.Binding.PartialRenaming.lift_weaken_of_dropSecond? dropped
                    exact regroup_lawRefines source value body
                      (Safe.build body (Syntax.FirstOrder.of_isSome fits.2) fits.1)
                  next => cases found
                next => cases found
            | _ => cases found
        | _ => cases found
    | _ => cases found
  occurrences := .moves [
    ([Syntax.Site.bindBody], [[Syntax.Site.bindFirst, Syntax.Site.bindBody]]),
    ([Syntax.Site.bindBody, Syntax.Site.bindBody], [[Syntax.Site.bindBody]])]

/-- The steps that reduce binds of returns of values that are not first order,
and forces of thunks and of abstractions applied to values, and that group a
return with the source before it where the code after the return reads only the
returned value. -/
noncomputable def reduction : List Step := [returning, forcing, regrouping]

/-- Whether a step fires in a phrase: at its root, or in a child that `descend`
normalizes, a `fix` body only where it reads. Where none fires, `normalize`
returns the phrase. -/
def fires (steps : List Step) (accept : Accept) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body =>
      (first steps (Phrase.bind source body)).isSome ||
        (fires steps accept source || fires steps accept body)
  | _, _, .sumCases scrutinee left right =>
      (first steps (Phrase.sumCases scrutinee left right)).isSome ||
        (fires steps accept left || fires steps accept right)
  | _, _, .vmap values body =>
      (first steps (Phrase.vmap values body)).isSome || fires steps accept body
  | _, _, .foldM initial step rows =>
      (first steps (Phrase.foldM initial step rows)).isSome ||
        (fires steps accept initial || fires steps accept step)
  | _, _, .lift body => (first steps (Phrase.lift body)).isSome || fires steps accept body
  | _, _, .promote body => (first steps (Phrase.promote body)).isSome || fires steps accept body
  | _, _, .fix init body =>
      (first steps (Phrase.fix init body)).isSome ||
        (readable accept Safe.FixScope.dropSecond (.tail .head) body && fires steps accept body)
  | _, _, phrase => (first steps phrase).isSome
termination_by structural _ _ phrase => phrase

/-- A phrase reduced by `reduction` wherever a rewrite carries through, outside
`fix` bodies. -/
noncomputable def reduce {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Except String (Phrase context judgment) :=
  .ok (normalize reduction Accept.nothing (2 * phrase.size + 16) phrase)

/-- Whether `reduce` rewrites a phrase. -/
noncomputable def reducible {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  fires reduction Accept.nothing phrase

/-- A phrase refines to its reduction, as one rewrite. -/
@[trust_claim] theorem reduce_lawRefines {context : Ctx} {judgment : Judgment}
    {phrase rewritten : Phrase context judgment} (computed : reduce phrase = .ok rewritten) :
    LawRefines phrase rewritten := by
  unfold reduce at computed
  cases computed
  exact normalize_lawRefines reduction Accept.nothing _ phrase

end RePPL.Ch.Meaning.Rewrite.Pass
