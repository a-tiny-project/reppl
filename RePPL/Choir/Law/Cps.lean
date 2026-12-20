module

import RePPL.Ch.Surface
public import RePPL.Choir.Law.Plain
public import RePPL.Choir.Law.Certified
public import RePPL.Ch.Cps.Promote
public import RePPL.Ch.Cps.Ranked
public import RePPL.Ch.Cps.AppliedFold
public import RePPL.Ch.Meaning.Fix.Tail
public import RePPL.Ch.Meaning.Rewrite.Pass
meta import Trust.Claim

@[expose] public section

/-! # A promoted `fix` lowers exactly through its stack loop

`rewrite` replaces a promoted `fix` by the state loop over an explicit stack
that its body compiles to (`Ch.Cps.Compile.compile`), when Choir lowers that
loop exactly (`Exact`): its step and every site body are plain, and the native
loop can carry its state. A call-free piece is taken when it is a lowered value
or plain code (`accept`).

Every entry point takes a list of certificates (`Choir.Law.Certified`), empty
by default. A piece is then taken when it is plain up to them: it may hold a
promoted loop, such as a sampler the step draws from, that a certificate covers,
since the certificate supplies the safety everywhere that the CPS law reads and
no syntactic test can decide. With no certificates, a piece holding a promote
or a `fail` is refused, as a plain one would be.

Before it rewrites, `lower` normalizes the program (`normalized`): it
reassociates binds (`Ch.Meaning.Rewrite.Pass.association`), and puts a bound
thunk or abstraction for its binder and reduces what forces it
(`Ch.Meaning.Rewrite.Pass.returning`, `Ch.Meaning.Rewrite.Pass.forcing`),
inside a `fix` body wherever both the body and its rewrite read
(`Ch.Meaning.Fix.Congr.Readable`). That brings a call that sits inside a bind's
source, as in the bodies weighted samplers build, to the head of a bind, where
the compiler reads it, and a promoted `fix` bound as a function, as a recursive
memo table's fetch is, to each place it is called. A bind of a case split stays
as written where the compiler can join it: it pushes the bind's rest once and
runs the split over it (`Ch.Cps.Translate.Translates.join`), so the rest is not
copied into each branch. A join resumes an s-finite rest with the recursion's
result, so where a branch forces a call and the rest is probability code, or
the call is of another type than the bind binds, the pass moves the bind into
the branches (`splitting`), where each call is bound into its own rest. `lower` then lowers the
rewritten code with exact loops.

`moduleLaw_fix_exact` is the law of the rewrite: the module of a closed
promoted `fix` that rewrites has, at mass one, the `fix`'s own meaning, the
least fixed point of its body. Its premise is the promoted `fix`'s safety,
where a termination certificate enters. The proof joins the compiler's
translation (`compile_translates`), the CPS law
(`Ch.Cps.Law.promote_eq_loop`), and the loop's exact law from its plain step
(`Certified.plainWith_exactLaw`, `ExactLaw.stateLoop`). `moduleLaw_program` is the law of
`lower`: a closed program that normalizes to such a `fix` lowers to a module
whose law is the program's own meaning, since normalization refines
(`Ch.Meaning.Rewrite.Pass.normalize_lawRefines`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Cps

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability
open RePPL.Ch.Cps.Translate (loop step frame machine again)
open RePPL.Ch.Meaning.Safe (Accept Certificate)
open RePPL.Ch.Cps.Compile (Compiled compile compile_translates paths mem_paths)
open RePPL.Choir.Law.Loop (Plain ExactLaw)
open RePPL.Choir.Law.Certified (PlainWith plainWith_exactLaw)

/-- Choir's call-free pieces: lowered values, and code plain up to the
certificates. -/
def accept (certificates : List Certificate := []) : Accept where
  val := fun value => value.lowered
  code := fun piece => PlainWith certificates piece
  val_safe := fun value lowered => Iterate.safe_of_lowered value lowered
  code_safe := fun _ plain => (plainWith_exactLaw plain).1

variable {context : Ctx} {state result : Ty} {certificates : List Certificate}

/-- The loop's start: a call at the initial state on the empty stack. -/
@[reducible] def start (init : Val context state) (compiled : Compiled state result context) :
    Val context (machine state result compiled.layout) := ch% (inl init, [])

/-- Whether Choir lowers a compiled body's loop exactly: the native loop
carries its state, and its step and every site body are plain up to the
certificates. -/
def Exact (init : Val context state) (compiled : Compiled state result context)
    (certificates : List Certificate := []) : Bool :=
  Lower.Fragment.StateFrame (start init compiled) (step compiled.entry compiled.bodies) &&
    (PlainWith certificates (step compiled.entry compiled.bodies) &&
      (paths compiled.layout).all fun path => PlainWith certificates (compiled.bodies path))

def compiledLoop? {context : Ctx} {result : Ty} (code : Code context .sfin result)
    (certificates : List Certificate := []) : Option (Code context .prob result) :=
  match code with
  | .fix init body =>
      match compile (accept certificates) body with
      | some compiled =>
          if Exact init compiled certificates then some (loop init compiled.entry compiled.bodies)
          else none
      | none => none
  | _ => none

def rewriteFix {context : Ctx} {result : Ty} (code : Code context .sfin result)
    (certificates : List Certificate := []) : Code context .prob result :=
  (compiledLoop? code certificates).getD (.promote code)

/-- Replace a promoted `fix` whose body compiles, and whose loop Choir lowers
exactly, by that loop. -/
def rewrite {context : Ctx} {result : Ty} (code : Code context .prob result)
    (certificates : List Certificate := []) : Code context .prob result :=
  match code with
  | .promote code => rewriteFix code certificates
  | code => code

/-- Whether a promoted `fix` of a body rewrites to its loop. -/
def Lowers (init : Val context state) (body : Code (state :: again state result :: context) .sfin result)
    (certificates : List Certificate := []) : Bool :=
  match compile (accept certificates) body with
  | some compiled => Exact init compiled certificates
  | none => false

/-- Whether a code position of a phrase forces an application of a variable to
code of a type `chosen` picks. -/
def forces (chosen : Ty → Bool) : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, .code _ ty, .force (.app (.var _) _) => chosen ty
  | _, _, .bind source body => forces chosen source || forces chosen body
  | _, _, .sumCases _ first second => forces chosen first || forces chosen second
  | _, _, .lift code => forces chosen code
  | _, _, _ => false

/-- Whether a phrase binds a case split into a rest a join cannot resume: a
branch forces a call, and the rest is probability code or the call is of
another type than the bind binds. -/
def splitsOther : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, @Phrase.bind _ first _ _ restGrade (.sumCases _ left right) _ =>
      let chosen := fun ty => decide (restGrade = .prob) || decide (ty ≠ first)
      forces chosen left || forces chosen right
  | _, _, _ => false

/-- `Rewrite.Pass.commuting` at a bind a join cannot take. -/
def splitting : Rewrite.Pass.Step where
  apply := fun phrase => if splitsOther phrase then Rewrite.Pass.commuting.apply phrase else none
  sound := by
    intro _ _ phrase rewritten found
    split at found
    next => exact Rewrite.Pass.commuting.sound phrase rewritten found
    next => cases found
  occurrences := Rewrite.Pass.commuting.occurrences

/-- Guard a `.prob`-graded `rankFix` whose body calls its handle at certified
arguments as a promoted `fix`. -/
def rankGuarding (certificates : List Certificate := []) : Rewrite.Pass.Step where
  apply := fun phrase => match phrase with
    | @Phrase.rankFix _ _ _ _ .prob order rank init body =>
        match Ch.Cps.Ranked.guardRankBody? (accept certificates) order rank body with
        | some guarded => some (.promote (.fix init guarded))
        | none => none
    | _ => none
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | @rankFix _ _ _ _ grade order rank init body =>
        cases grade with
        | prob =>
            dsimp only at found
            cases guardedEq : Ch.Cps.Ranked.guardRankBody? (accept certificates) order rank body with
            | some guarded =>
                rw [guardedEq] at found
                cases found
                exact Ch.Cps.Ranked.guardRankBody?_lawRefines (accept certificates) order rank init guardedEq
            | none =>
                rw [guardedEq] at found
                cases found
        | sfin => cases found
    | _ => cases found
  occurrences := .removes

/-- The steps of the pass: association, commuting where a join cannot take a
bind, the reductions of a bound thunk or abstraction, rewriting applied
arrow-returning folds into top-down `rankFix` recursions, and guarding a ranked
state recursion as a promoted `fix`. -/
def steps (certificates : List Certificate := []) : List Rewrite.Pass.Step :=
  [Rewrite.Pass.association, splitting, Rewrite.Pass.returning, Rewrite.Pass.forcing,
    Ch.Cps.AppliedFold.step (accept certificates), rankGuarding certificates]

/-- A program after the pass: binds reassociated, moved into the case splits
they bind where a join cannot take them, bound thunks and abstractions put for
their binders, and ranked state recursions guarded as promoted `fix`es, inside
every `fix` body that reads before and after. -/
def normalized {context : Ctx} {result : Ty} (code : Code context .prob result)
    (certificates : List Certificate := []) : Code context .prob result :=
  Rewrite.Pass.normalize (steps certificates) (accept certificates) (2 * code.size + 16) code

/-- Whether code is a `fix` that rewrites to its loop. -/
def LowersFix {context : Ctx} {result : Ty} (code : Code context .sfin result)
    (certificates : List Certificate := []) : Bool :=
  match code with
  | .fix init body => Lowers init body certificates
  | _ => false

/-- Whether code is a promoted `fix` that rewrites to its loop. -/
def LowersPromoted {context : Ctx} {result : Ty} (code : Code context .prob result)
    (certificates : List Certificate := []) : Bool :=
  match code with
  | .promote code => LowersFix code certificates
  | _ => false

/-- Whether a program normalizes to a promoted `fix` that rewrites to its
loop. -/
def ProgramLowers {context : Ctx} {result : Ty} (code : Code context .prob result)
    (certificates : List Certificate := []) : Bool :=
  LowersPromoted (normalized code certificates) certificates

theorem bodies_plain {state result : Ty} {context : Ctx} {init : Val context state}
    {compiled : Compiled state result context} (exact : Exact init compiled certificates = true)
    (path : Ch.Defun.Records.Layout.Path compiled.layout) :
    PlainWith certificates (compiled.bodies path) = true := by
  simp only [Exact, Bool.and_eq_true, List.all_eq_true] at exact
  exact exact.2.2 path (mem_paths path)

theorem compiledLoop?_lawRefines {context : Ctx} {result : Ty} {source : Code context .sfin result}
    {target : Code context .prob result} (found : compiledLoop? source certificates = some target) :
    Rewrite.LawRefines (.promote source) target := by
  unfold compiledLoop? at found
  split at found
  next init body =>
    split at found
    next compiled compiledEq =>
      split at found
      next exact =>
        cases found
        have bodiesSafe := fun path => (plainWith_exactLaw (bodies_plain exact path)).1
        exact Ch.Cps.promote_lawRefines compiledEq bodiesSafe
      next => cases found
    next => cases found
  next => cases found

def promotion (certificates : List Certificate := []) : Rewrite.Pass.Step where
  apply := fun phrase => match phrase with
    | .promote code => compiledLoop? code certificates
    | _ => none
  sound := by
    intro context judgment phrase rewritten found
    cases phrase with
    | promote code => exact compiledLoop?_lawRefines found
    | _ => cases found
  occurrences := .removes

theorem rewriteFix_lawRefines {context : Ctx} {result : Ty} (code : Code context .sfin result) :
    Rewrite.LawRefines (.promote code) (rewriteFix code certificates) := by
  unfold rewriteFix
  cases found : compiledLoop? code certificates with
  | none => exact Rewrite.LawRefines.refl _
  | some target => exact compiledLoop?_lawRefines found

theorem rewrite_lawRefines {context : Ctx} {result : Ty} (code : Code context .prob result) :
    Rewrite.LawRefines code (rewrite code certificates) := by
  unfold rewrite
  split
  next body => exact rewriteFix_lawRefines body
  next => exact Rewrite.LawRefines.refl _

/-- Lowerable code up to `certificates`, additionally allowing ranked
recursions whose rank, initial state and body pass. -/
def PlainOrRanked (certificates : List Certificate) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body =>
      PlainOrRanked certificates source && PlainOrRanked certificates body
  | _, _, .sumCases scrutinee first second =>
      scrutinee.lowered &&
        (PlainOrRanked certificates first && PlainOrRanked certificates second)
  | _, _, .vmap values body =>
      values.lowered && PlainOrRanked certificates body
  | _, _, .foldM initial step rows =>
      rows.lowered &&
        (PlainOrRanked certificates initial && PlainOrRanked certificates step)
  | _, _, .lift body => PlainOrRanked certificates body
  | _, _, .rankFix _ rank init body =>
      rank.lowered && (init.lowered && PlainOrRanked certificates body)
  | _, _, .force suspended =>
      match suspended with
      | .app fn arg =>
          match fn with
          | .var _ => arg.lowered
          | _ => PlainWith certificates (.force (.app fn arg)) ||
              Ch.Cps.AppliedFold.admitsApplied (accept certificates) (.force (.app fn arg))
      | other => PlainWith certificates (.force other)
  | _, _, .ret value =>
      PlainWith certificates (.ret value) ||
        Ch.Cps.AppliedFold.admitsApplied (accept certificates) (.ret value)
  | _, _, .promote body =>
      PlainWith certificates (.promote body) || Ch.Meaning.Safe.Covered certificates (.promote body)
  | _, _, phrase => PlainWith certificates phrase

theorem plainOrRanked_safe {certificates : List Certificate} :
    {context : Ctx} → {grade : Grade} → {ty : Ty} → (code : Code context grade ty) →
      PlainOrRanked certificates code = true → Safe code Probability.Measure.Set.univ
  | _, _, _, .bind source body, accepted => by
      simp only [PlainOrRanked, Bool.and_eq_true] at accepted
      exact Safe.Meaning.bind_safe source body
        (plainOrRanked_safe source accepted.1) (plainOrRanked_safe body accepted.2)
  | _, _, _, .sumCases scrutinee first second, accepted => by
      simp only [PlainOrRanked, Bool.and_eq_true] at accepted
      exact Safe.sumCases (Iterate.safe_of_lowered scrutinee accepted.1)
        (Safe.safe_restrict first (fun _ _ => trivial) (plainOrRanked_safe first accepted.2.1))
        (Safe.safe_restrict second (fun _ _ => trivial) (plainOrRanked_safe second accepted.2.2))
  | _, _, _, .vmap values body, accepted => by
      simp only [PlainOrRanked, Bool.and_eq_true] at accepted
      exact Safe.vmap (Iterate.safe_of_lowered values accepted.1)
        (Safe.safe_restrict body (fun _ _ => trivial) (plainOrRanked_safe body accepted.2))
  | _, _, _, .foldM initial step rows, accepted => by
      simp only [PlainOrRanked, Bool.and_eq_true] at accepted
      exact Safe.foldM (plainOrRanked_safe initial accepted.2.1)
        (Safe.safe_restrict step (fun _ _ => trivial) (plainOrRanked_safe step accepted.2.2))
        (Iterate.safe_of_lowered rows accepted.1)
  | _, _, _, .lift body, accepted => by
      simp only [PlainOrRanked] at accepted
      exact Safe.lift (plainOrRanked_safe body accepted)
  | _, _, _, .rankFix order rank init body, accepted => by
      simp only [PlainOrRanked, Bool.and_eq_true] at accepted
      exact Safe.rankFixOn order (Iterate.safe_of_lowered rank accepted.1)
        (Iterate.safe_of_lowered init accepted.2.1)
        (Safe.safe_restrict body (fun _ _ => trivial) (plainOrRanked_safe body accepted.2.2))
  | _, _, _, .force suspended, accepted => by
      simp only [PlainOrRanked] at accepted
      cases suspended with
      | app fn arg =>
          cases fn with
          | var boundVar =>
              exact Safe.force (Safe.app (Safe.var boundVar) (Iterate.safe_of_lowered arg accepted))
          | _ =>
              simp only [Bool.or_eq_true] at accepted
              rcases accepted with plain | admitted
              · exact (plainWith_exactLaw plain).1
              · exact Ch.Cps.AppliedFold.admitsApplied_safe (accept certificates) admitted
      | _ => exact (plainWith_exactLaw accepted).1
  | _, _, _, .ret value, accepted => by
      simp only [PlainOrRanked, Bool.or_eq_true] at accepted
      rcases accepted with plain | admitted
      · exact (plainWith_exactLaw plain).1
      · exact Ch.Cps.AppliedFold.admitsApplied_safe (accept certificates) admitted
  | _, _, _, .prim _ _, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .score _, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .superpose _ _, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .mem _ _, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .memRec _ _ _ _, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .promote body, accepted => by
      simp only [PlainOrRanked, Bool.or_eq_true] at accepted
      rcases accepted with plain | covered
      · exact (plainWith_exactLaw plain).1
      · exact Ch.Meaning.Safe.covered_safe covered
  | _, _, _, .fail, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .fix _ _, accepted => (plainWith_exactLaw accepted).1
  | _, _, _, .normalizeTotal _, accepted => (plainWith_exactLaw accepted).1

/-- Acceptance of lowered values and `PlainOrRanked` code, allowing inner
ranked recursions to stay intact while an outer ranked recursion compiles. -/
def rankAccept (certificates : List Certificate := []) : Accept where
  val := fun value => value.lowered
  code := fun piece => PlainOrRanked certificates piece
  val_safe := fun value lowered => Iterate.safe_of_lowered value lowered
  code_safe := fun piece accepted => plainOrRanked_safe piece accepted

theorem stateLoop_congr_lawRefines {context : Ctx} {state result : Ty}
    (init : Val context state)
    {step step' : Code (state :: context) .sfin (.sum state result)}
    (stepSafe : Safe step Probability.Measure.Set.univ)
    (refines : Rewrite.LawRefines step step') :
    Rewrite.LawRefines (Code.stateLoop init step) (Code.stateLoop init step') := by
  obtain ⟨stepSafe', same⟩ := refines.meaning stepSafe
  have srcRefines : Rewrite.LawRefines (Code.stateSource step) (Code.stateSource step') := by
    refine Rewrite.LawRefines.of_meaning_eq
      (Safe.rename step _ stepSafe) (Safe.rename step' _ stepSafe') ?_
    rw [Safe.Meaning.rename step' stepSafe', Safe.Meaning.rename step stepSafe, same]
  exact Rewrite.promote_congr_lawRefines
    (Fix.Congr.fix_congr_lawRefines (Fix.Tail.stateBody_readable stepSafe)
      (Fix.Tail.stateBody_readable stepSafe') (Rewrite.bind_source_lawRefines _ srcRefines))

/-- Guard and CPS-compile one `.prob`-graded `rankFix` while treating any
nested `rankFix`es as safe call-free pieces. Tries direct CPS compilation before
running bounded normalization so large multi-table bodies avoid redundant
re-traversals. -/
def compileRankOnce? {context : Ctx} {state result rankTy : Ty}
    (certificates : List Certificate) (order : RankType rankTy)
    (rank : Val [state] rankTy) (init : Val context state)
    (body : Code (state :: Ch.Cps.Ranked.RankAgain state result :: context) .prob result) :
    Option (Σ loopState : Ty, Val context loopState ×
      Code (loopState :: context) .sfin (.sum loopState result)) :=
  let accepted := rankAccept certificates
  match Ch.Cps.Ranked.guardRankBody? accepted order rank body with
  | some guarded =>
      let body' :=
        if (compile accepted guarded).isSome then guarded
        else
          let guardedNorm := Rewrite.Pass.normalize [Rewrite.Pass.association, splitting]
            Ch.Meaning.Safe.Accept.nothing 64 guarded
          if Fix.Congr.readable accepted Safe.FixScope.dropSecond (.tail .head) guarded &&
              Fix.Congr.readable accepted Safe.FixScope.dropSecond (.tail .head) guardedNorm then
            guardedNorm
          else guarded
      match compile accepted body' with
      | some compiled =>
          let loopStart := start init compiled
          let loopStep := step compiled.entry compiled.bodies
          if Lower.Fragment.StateFrame loopStart loopStep &&
              PlainOrRanked certificates loopStep &&
              (paths compiled.layout).all fun path =>
                PlainOrRanked certificates (compiled.bodies path) then
            some ⟨_, loopStart, loopStep⟩
          else none
      | none => none
  | none => none

theorem compileRankOnce?_sound {context : Ctx} {state result rankTy : Ty}
    {certificates : List Certificate} {order : RankType rankTy}
    {rank : Val [state] rankTy} {init : Val context state}
    {body : Code (state :: Ch.Cps.Ranked.RankAgain state result :: context) .prob result}
    {loopState : Ty} {loopStart : Val context loopState}
    {loopStep : Code (loopState :: context) .sfin (.sum loopState result)}
    (found : compileRankOnce? certificates order rank init body =
      some ⟨loopState, loopStart, loopStep⟩) :
    Rewrite.LawRefines (.rankFix order rank init body) (Code.stateLoop loopStart loopStep) ∧
      Safe loopStep Probability.Measure.Set.univ := by
  unfold compileRankOnce? at found
  dsimp only at found
  cases guardedEq : Ch.Cps.Ranked.guardRankBody? (rankAccept certificates) order rank body with
  | none => rw [guardedEq] at found; cases found
  | some guarded =>
      rw [guardedEq] at found
      dsimp only at found
      let guardedNorm := Rewrite.Pass.normalize [Rewrite.Pass.association, splitting]
        Ch.Meaning.Safe.Accept.nothing 64 guarded
      let body' :=
        if (compile (rankAccept certificates) guarded).isSome then guarded
        else if Fix.Congr.readable (rankAccept certificates) Safe.FixScope.dropSecond (.tail .head) guarded &&
            Fix.Congr.readable (rankAccept certificates) Safe.FixScope.dropSecond (.tail .head) guardedNorm then
          guardedNorm
        else guarded
      have rankRefines := Ch.Cps.Ranked.guardRankBody?_lawRefines (rankAccept certificates)
        order rank init guardedEq
      have normRefines := Rewrite.Pass.normalize_lawRefines [Rewrite.Pass.association, splitting]
        Ch.Meaning.Safe.Accept.nothing 64 guarded
      have promoteRefines : Rewrite.LawRefines (.promote (.fix init guarded)) (.promote (.fix init body')) := by
        apply Rewrite.promote_congr_lawRefines
        dsimp only [body']
        split
        · exact Rewrite.LawRefines.refl _
        · split
          next ok =>
            simp only [Bool.and_eq_true] at ok
            exact Fix.Congr.fix_congr_lawRefines
              (Fix.Congr.readable_sound _ Fix.Congr.Opened.root guarded (Nat.le_refl _) ok.1)
              (Fix.Congr.readable_sound _ Fix.Congr.Opened.root guardedNorm (Nat.le_refl _) ok.2)
              normRefines
          next => exact Rewrite.LawRefines.refl _
      cases compiledEq : compile (rankAccept certificates) body' with
      | none => rw [compiledEq] at found; cases found
      | some compiled =>
          rw [compiledEq] at found
          dsimp only at found
          split at found
          next ok =>
            cases found
            simp only [Bool.and_eq_true, List.all_eq_true] at ok
            have bodiesSafe : ∀ path, Safe (compiled.bodies path) Probability.Measure.Set.univ :=
              fun path => plainOrRanked_safe (compiled.bodies path) (ok.2 path (mem_paths path))
            exact ⟨(rankRefines.trans promoteRefines).trans (Ch.Cps.promote_lawRefines compiledEq bodiesSafe),
              plainOrRanked_safe _ ok.1.2⟩
          next => cases found

/-- Normalize and CPS-compile one promoted non-loop `fix` (such as a certified
branching sampler) into a state loop while leaving already-lowerable promotes
untouched. -/
def compilePromotedOnce? {context : Ctx} {result : Ty}
    (certificates : List Certificate) (inner : Code context .sfin result) :
    Option (Σ loopState : Ty, Val context loopState ×
      Code (loopState :: context) .sfin (.sum loopState result)) :=
  if PlainWith certificates (.promote inner) then none
  else
    match inner with
    | .fix init body =>
        let accepted := rankAccept certificates
        let body' :=
          if (compile accepted body).isSome then body
          else
            let bodyNorm := Rewrite.Pass.normalize
              [Rewrite.Pass.association, splitting, Rewrite.Pass.returning, Rewrite.Pass.forcing]
              Ch.Meaning.Safe.Accept.nothing 64 body
            if Fix.Congr.readable accepted Safe.FixScope.dropSecond (.tail .head) body &&
                Fix.Congr.readable accepted Safe.FixScope.dropSecond (.tail .head) bodyNorm then
              bodyNorm
            else body
        match compile accepted body' with
        | some compiled =>
            let loopStart := start init compiled
            let loopStep := step compiled.entry compiled.bodies
            if Lower.Fragment.StateFrame loopStart loopStep &&
                PlainOrRanked certificates loopStep &&
                (paths compiled.layout).all fun path =>
                  PlainOrRanked certificates (compiled.bodies path) then
              some ⟨_, loopStart, loopStep⟩
            else none
        | none => none
    | _ => none

theorem compilePromotedOnce?_sound {context : Ctx} {result : Ty}
    {certificates : List Certificate} {inner : Code context .sfin result}
    {loopState : Ty} {loopStart : Val context loopState}
    {loopStep : Code (loopState :: context) .sfin (.sum loopState result)}
    (found : compilePromotedOnce? certificates inner =
      some ⟨loopState, loopStart, loopStep⟩) :
    Rewrite.LawRefines (.promote inner) (Code.stateLoop loopStart loopStep) ∧
      Safe loopStep Probability.Measure.Set.univ := by
  unfold compilePromotedOnce? at found
  by_cases hPlain : PlainWith certificates (.promote inner) = true
  · rw [ite_eq_left hPlain] at found
    cases found
  · rw [ite_eq_right hPlain] at found
    split at found
    next init body =>
      dsimp only at found
      let bodyNorm := Rewrite.Pass.normalize
        [Rewrite.Pass.association, splitting, Rewrite.Pass.returning, Rewrite.Pass.forcing]
        Ch.Meaning.Safe.Accept.nothing 64 body
      let body' :=
        if (compile (rankAccept certificates) body).isSome then body
        else if Fix.Congr.readable (rankAccept certificates) Safe.FixScope.dropSecond (.tail .head) body &&
            Fix.Congr.readable (rankAccept certificates) Safe.FixScope.dropSecond (.tail .head) bodyNorm then
          bodyNorm
        else body
      have normRefines := Rewrite.Pass.normalize_lawRefines
        [Rewrite.Pass.association, splitting, Rewrite.Pass.returning, Rewrite.Pass.forcing]
        Ch.Meaning.Safe.Accept.nothing 64 body
      have promoteRefines : Rewrite.LawRefines (.promote (.fix init body)) (.promote (.fix init body')) := by
        apply Rewrite.promote_congr_lawRefines
        dsimp only [body']
        split
        · exact Rewrite.LawRefines.refl _
        · split
          next ok =>
            simp only [Bool.and_eq_true] at ok
            exact Fix.Congr.fix_congr_lawRefines
              (Fix.Congr.readable_sound _ Fix.Congr.Opened.root body (Nat.le_refl _) ok.1)
              (Fix.Congr.readable_sound _ Fix.Congr.Opened.root bodyNorm (Nat.le_refl _) ok.2)
              normRefines
          next => exact Rewrite.LawRefines.refl _
      split at found
      next compiled compiledEq =>
        split at found
        next ok =>
          cases found
          simp only [Bool.and_eq_true, List.all_eq_true] at ok
          have bodiesSafe : ∀ path, Safe (compiled.bodies path) Probability.Measure.Set.univ :=
            fun path => plainOrRanked_safe (compiled.bodies path) (ok.2 path (mem_paths path))
          exact ⟨promoteRefines.trans (Ch.Cps.promote_lawRefines compiledEq bodiesSafe), plainOrRanked_safe _ ok.1.2⟩
        next => cases found
      next => cases found
    next => cases found

/-- Descend through a phrase compiling `.prob`-graded `rankFix` and promoted
non-loop `fix` nodes top-down and invoking `recurse` on each compiled loop's
step. -/
def compileRankedDescend (certificates : List Certificate)
    (recurse : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
      Phrase context judgment) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Phrase context judgment
  | _, _, @Phrase.rankFix _ _ _ _ .prob order rank init body =>
      match compileRankOnce? certificates order rank init body with
      | some ⟨_, loopStart, loopStep⟩ => Code.stateLoop loopStart (recurse loopStep)
      | none => .rankFix order rank init (compileRankedDescend certificates recurse body)
  | _, _, .bind source body =>
      .bind (compileRankedDescend certificates recurse source)
        (compileRankedDescend certificates recurse body)
  | _, _, .sumCases scrutinee first second =>
      .sumCases scrutinee (compileRankedDescend certificates recurse first)
        (compileRankedDescend certificates recurse second)
  | _, _, .vmap values body => .vmap values (compileRankedDescend certificates recurse body)
  | _, _, .foldM initial step rows =>
      .foldM (compileRankedDescend certificates recurse initial)
        (compileRankedDescend certificates recurse step) rows
  | _, _, .lift body => .lift (compileRankedDescend certificates recurse body)
  | _, _, .promote body =>
      match compilePromotedOnce? certificates body with
      | some ⟨_, loopStart, loopStep⟩ => Code.stateLoop loopStart (recurse loopStep)
      | none => .promote (compileRankedDescend certificates recurse body)
  | _, _, .fix init body =>
      Rewrite.Pass.fixWith (rankAccept certificates) init body
        (compileRankedDescend certificates recurse body)
  | _, _, @Phrase.rankFix _ _ _ _ .sfin order rank init body =>
      .rankFix order rank init (compileRankedDescend certificates recurse body)
  | _, _, .ret value =>
      match Ch.Cps.AppliedFold.apply (rankAccept certificates) (.ret value) with
      | some rewritten => rewritten
      | none => .ret value
  | _, _, .force suspended =>
      match Ch.Cps.AppliedFold.apply (rankAccept certificates) (.force suspended) with
      | some rewritten => rewritten
      | none => .force suspended
  | _, _, phrase => phrase

theorem compileRankedDescend_lawRefines (certificates : List Certificate)
    {recurse : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
      Phrase context judgment}
    (recRefines : ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      Rewrite.LawRefines phrase (recurse phrase)) :
    ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      Rewrite.LawRefines phrase (compileRankedDescend certificates recurse phrase)
  | _, _, @Phrase.rankFix _ _ _ _ .prob order rank init body => by
      unfold compileRankedDescend
      cases found : compileRankOnce? certificates order rank init body with
      | some entry =>
          obtain ⟨_, loopStart, loopStep⟩ := entry
          obtain ⟨stepRefines, stepSafe⟩ := compileRankOnce?_sound found
          exact stepRefines.trans (stateLoop_congr_lawRefines loopStart stepSafe (recRefines loopStep))
      | none =>
          exact Rewrite.rankFix_congr_lawRefines order rank init
            (compileRankedDescend_lawRefines certificates recRefines body)
  | _, _, @Phrase.rankFix _ _ _ _ .sfin order rank init body =>
      Rewrite.rankFix_congr_lawRefines order rank init
        (compileRankedDescend_lawRefines certificates recRefines body)
  | _, _, .bind source body =>
      (Rewrite.bind_source_lawRefines body
        (compileRankedDescend_lawRefines certificates recRefines source)).trans
        (Rewrite.bind_congr_lawRefines _
          (compileRankedDescend_lawRefines certificates recRefines body))
  | _, _, .sumCases scrutinee first second =>
      Rewrite.sumCases_congr_lawRefines scrutinee
        (compileRankedDescend_lawRefines certificates recRefines first)
        (compileRankedDescend_lawRefines certificates recRefines second)
  | _, _, .vmap values body =>
      Rewrite.vmap_congr_lawRefines values
        (compileRankedDescend_lawRefines certificates recRefines body)
  | _, _, .foldM initial step rows =>
      Rewrite.foldM_congr_lawRefines rows
        (compileRankedDescend_lawRefines certificates recRefines initial)
        (compileRankedDescend_lawRefines certificates recRefines step)
  | _, _, .lift body =>
      Rewrite.lift_congr_lawRefines
        (compileRankedDescend_lawRefines certificates recRefines body)
  | _, _, .promote body => by
      unfold compileRankedDescend
      cases found : compilePromotedOnce? certificates body with
      | some entry =>
          obtain ⟨_, loopStart, loopStep⟩ := entry
          obtain ⟨stepRefines, stepSafe⟩ := compilePromotedOnce?_sound found
          exact stepRefines.trans (stateLoop_congr_lawRefines loopStart stepSafe (recRefines loopStep))
      | none =>
          exact Rewrite.promote_congr_lawRefines
            (compileRankedDescend_lawRefines certificates recRefines body)
  | _, _, .fix init body =>
      Rewrite.Pass.fixWith_lawRefines (rankAccept certificates) init
        (compileRankedDescend_lawRefines certificates recRefines body)
  | _, _, .var _ => Rewrite.LawRefines.refl _
  | _, _, .unit => Rewrite.LawRefines.refl _
  | _, _, .atomEq _ _ => Rewrite.LawRefines.refl _
  | _, _, .indexEq _ _ => Rewrite.LawRefines.refl _
  | _, _, .indexArith _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .literal _ _ => Rewrite.LawRefines.refl _
  | _, _, .pair _ _ => Rewrite.LawRefines.refl _
  | _, _, .projectFirst _ => Rewrite.LawRefines.refl _
  | _, _, .projectSecond _ => Rewrite.LawRefines.refl _
  | _, _, .inl _ => Rewrite.LawRefines.refl _
  | _, _, .inr _ => Rewrite.LawRefines.refl _
  | _, _, .valueSumCases _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .lam _ => Rewrite.LawRefines.refl _
  | _, _, .app _ _ => Rewrite.LawRefines.refl _
  | _, _, .ite _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .nullary _ => Rewrite.LawRefines.refl _
  | _, _, .unary _ _ => Rewrite.LawRefines.refl _
  | _, _, .binary _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .reduce _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .tabulate _ => Rewrite.LawRefines.refl _
  | _, _, .tensorIndex _ _ => Rewrite.LawRefines.refl _
  | _, _, .dotGeneral _ _ _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .scatterAdd _ _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .roll _ => Rewrite.LawRefines.refl _
  | _, _, .unroll _ _ => Rewrite.LawRefines.refl _
  | _, _, .fold _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .argsNil => Rewrite.LawRefines.refl _
  | _, _, .argsCons _ _ => Rewrite.LawRefines.refl _
  | _, _, .ret value => by
      unfold compileRankedDescend
      cases found : Ch.Cps.AppliedFold.apply (rankAccept certificates) (.ret value) with
      | some rewritten => exact Ch.Cps.AppliedFold.apply_lawRefines _ _ _ found
      | none => exact Rewrite.LawRefines.refl _
  | _, _, .prim _ _ => Rewrite.LawRefines.refl _
  | _, _, .score _ => Rewrite.LawRefines.refl _
  | _, _, .superpose _ _ => Rewrite.LawRefines.refl _
  | _, _, .mem _ _ => Rewrite.LawRefines.refl _
  | _, _, .memRec _ _ _ _ => Rewrite.LawRefines.refl _
  | _, _, .thunk _ => Rewrite.LawRefines.refl _
  | _, _, .force suspended => by
      unfold compileRankedDescend
      cases found : Ch.Cps.AppliedFold.apply (rankAccept certificates) (.force suspended) with
      | some rewritten => exact Ch.Cps.AppliedFold.apply_lawRefines _ _ _ found
      | none => exact Rewrite.LawRefines.refl _
  | _, _, .fail => Rewrite.LawRefines.refl _
  | _, _, .normalizeTotal _ => Rewrite.LawRefines.refl _

/-- Compile arbitrarily nested `.prob`-graded `rankFix` nodes up to `depth`
nesting levels into state loops. -/
def compileRanked (certificates : List Certificate) :
    Nat → {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
      Phrase context judgment
  | 0, _, _, phrase => phrase
  | depth + 1, _, _, phrase =>
      compileRankedDescend certificates (compileRanked certificates depth) phrase

theorem compileRanked_lawRefines (certificates : List Certificate) :
    (depth : Nat) → ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      Rewrite.LawRefines phrase (compileRanked certificates depth phrase)
  | 0, _, _, phrase => Rewrite.LawRefines.refl phrase
  | depth + 1, _, _, phrase =>
      compileRankedDescend_lawRefines certificates (compileRanked_lawRefines certificates depth) phrase

/-- Fast top-down preparation for programs containing `.prob`-graded `rankFix`
nodes (such as multi-table compiled recursive memo bundles): reduces bound
fetches with `[returning, forcing]` and compiles nested `rankFix`, promoted
`fix`, and applied arrow-returning fold nodes top-down into state loops without
whole-program continuation duplication or quadratic sweeps. -/
def prepareRanked {context : Ctx} {result : Ty} (code : Code context .prob result)
    (certificates : List Certificate := []) : Code context .prob result :=
  let reduced := Rewrite.Pass.normalize
    [Rewrite.Pass.returning, Rewrite.Pass.forcing]
    Ch.Meaning.Safe.Accept.nothing 256 code
  compileRanked certificates 32 reduced

theorem prepareRanked_lawRefines {context : Ctx} {result : Ty}
    (code : Code context .prob result) (certificates : List Certificate := []) :
    Rewrite.LawRefines code (prepareRanked code certificates) :=
  (Rewrite.Pass.normalize_lawRefines
    [Rewrite.Pass.returning, Rewrite.Pass.forcing]
    Ch.Meaning.Safe.Accept.nothing 256 code).trans
    (compileRanked_lawRefines certificates 32 _)

/-- Normalize a program, then replace its promoted `fix`es whose bodies compile
with code plain up to the certificates by their loops. When nested ranked
recursions remain, try `prepareRanked` before running a bounded promotion sweep
so multi-table programs avoid quadratic sweeps while preserving `prepare_root`. -/
def prepare {context : Ctx} {result : Ty} (code : Code context .prob result)
    (certificates : List Certificate := []) : Code context .prob result :=
  let normal := normalized code certificates
  let ready := rewrite normal certificates
  if LowersPromoted normal certificates || Lower.Fragment.Lowerable ready then ready
  else
    let ranked := prepareRanked code certificates
    if Lower.Fragment.Lowerable ranked then ranked
    else
      let swept := Rewrite.Pass.sweep [promotion certificates] (accept certificates) 64 normal
      if Lower.Fragment.Lowerable swept then swept
      else ranked

theorem prepare_root {context : Ctx} {result : Ty} {code : Code context .prob result}
    (lowers : ProgramLowers code certificates = true) :
    prepare code certificates = rewrite (normalized code certificates) certificates := by
  have root : LowersPromoted (normalized code certificates) certificates = true := lowers
  simp only [prepare, root, Bool.true_or, ite_true]

theorem prepare_lawRefines {context : Ctx} {result : Ty} (code : Code context .prob result) :
    Rewrite.LawRefines code (prepare code certificates) := by
  have normalizes := Rewrite.Pass.normalize_lawRefines (steps certificates) (accept certificates)
    (2 * code.size + 16) code
  unfold prepare
  dsimp only
  split
  · exact normalizes.trans (rewrite_lawRefines _)
  · split
    · exact prepareRanked_lawRefines code certificates
    · split
      · exact normalizes.trans (Rewrite.Pass.sweep_lawRefines _ _ _ _)
      · exact prepareRanked_lawRefines code certificates

def lower [Lower.Fusion.Fusions] {result : Ty} (code : Code [] .prob result)
    (certificates : List Certificate := []) : Option Dialect.Module :=
  Lower.lowerWithin .exact (prepare code certificates)

variable {init : Val context state} {body : Code (state :: again state result :: context) .sfin result}
  {compiled : Compiled state result context}

theorem rewrite_fix (compiled_eq : compile (accept certificates) body = some compiled)
    (exact : Exact init compiled certificates = true) :
    rewrite (Code.promote (Phrase.fix init body)) certificates =
      loop init compiled.entry compiled.bodies := by
  simp only [rewrite, rewriteFix, compiledLoop?, compiled_eq, exact, ite_true, Option.getD]

theorem lowers_compiled (lowers : Lowers init body certificates = true) :
    ∃ compiled, compile (accept certificates) body = some compiled ∧
      Exact init compiled certificates = true := by
  unfold Lowers at lowers
  split at lowers
  next compiled found => exact ⟨compiled, found, lowers⟩
  next => cases lowers

/-- The loop of a body that compiles and lowers exactly has its meaning as its
law. -/
theorem loop_exactLaw (exact : Exact init compiled certificates = true) :
    ExactLaw (loop init compiled.entry compiled.bodies) := by
  simp only [Exact, Bool.and_eq_true] at exact
  obtain ⟨frameHolds, stepPlain, _⟩ := exact
  obtain ⟨stepSafe, stepExact⟩ := plainWith_exactLaw stepPlain
  have startLowered : (start init compiled).lowered = true := by
    simp only [Lower.Fragment.StateFrame, Lower.Fragment.StateLayout, Lower.Fragment.StateLayoutAt,
      Bool.and_eq_true] at frameHolds
    exact frameHolds.1
  exact ExactLaw.stateLoop frameHolds (Iterate.safe_of_lowered _ startLowered) stepExact stepSafe

/-- THE LAW. A closed promoted `fix` whose body compiles, and whose stack loop
Choir lowers exactly, lowers to a module whose law is the `fix`'s meaning, at
mass one, wherever the promoted `fix` is safe. -/
@[trust_claim] theorem moduleLaw_fix_exact [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {init : Val [] state} {body : Code (state :: again state result :: []) .sfin result}
    {compiled : Compiled state result []} (compiled_eq : compile (accept certificates) body = some compiled)
    (exact : Exact init compiled certificates = true)
    (safe : Safe (Code.promote (Phrase.fix init body)) Measure.Set.univ) :
    Lower.lowerWithin .exact (rewrite (Code.promote (Phrase.fix init body)) certificates) =
        some (Lower.moduleOf .exact (rewrite (Code.promote (Phrase.fix init body)) certificates)) ∧
      Dialect.Module.law result (Lower.moduleOf .exact (rewrite (Code.promote (Phrase.fix init body)) certificates)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (meaning (Code.promote (Phrase.fix init body)) safe)) := by
  have translates := compile_translates compiled_eq
  have bodiesSafe : ∀ path, Safe (compiled.bodies path) Measure.Set.univ :=
    fun path => (plainWith_exactLaw (bodies_plain exact path)).1
  have loopSafe := Cps.Law.loop_safe translates bodiesSafe init safe
  rw [rewrite_fix compiled_eq exact]
  obtain ⟨lowers, law⟩ := Loop.moduleLaw_exact (loop_exactLaw exact) loopSafe
  refine ⟨lowers, law.trans (congrArg some (QuasiBorel.Hom.ext fun environment => ?_))⟩
  exact Cps.Law.promote_eq_loop translates bodiesSafe init safe loopSafe environment

/-- A closed promoted `fix` that rewrites lowers to a module whose law is its
meaning, at mass one, wherever it is safe. -/
@[trust_claim] theorem moduleLaw_lowers [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {init : Val [] state} {body : Code (state :: again state result :: []) .sfin result}
    (lowers : Lowers init body certificates = true)
    (safe : Safe (Code.promote (Phrase.fix init body)) Measure.Set.univ) :
    ∃ module, Lower.lowerWithin .exact (rewrite (Code.promote (Phrase.fix init body)) certificates) = some module ∧
      Dialect.Module.law result module =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (meaning (Code.promote (Phrase.fix init body)) safe)) := by
  obtain ⟨_, found, exact⟩ := lowers_compiled lowers
  obtain ⟨lowered, law⟩ := moduleLaw_fix_exact found exact safe
  exact ⟨_, lowered, law⟩

theorem lowersFix_shape {result : Ty} {code : Code [] .sfin result} (lowers : LowersFix code certificates = true) :
    ∃ (state : Ty) (init : Val [] state) (body : Code (state :: again state result :: []) .sfin result),
      code = Phrase.fix init body ∧ Lowers init body certificates = true := by
  unfold LowersFix at lowers
  split at lowers
  next init body => exact ⟨_, init, body, rfl, lowers⟩
  next => cases lowers

theorem lowersPromoted_shape {result : Ty} {code : Code [] .prob result}
    (lowers : LowersPromoted code certificates = true) :
    ∃ fixCode : Code [] .sfin result, code = Code.promote fixCode ∧ LowersFix fixCode certificates = true := by
  unfold LowersPromoted at lowers
  split at lowers
  next fixCode => exact ⟨fixCode, rfl, lowers⟩
  next => cases lowers

/-- THE LAW of `lower`. A closed program that normalizes to a promoted `fix`
that rewrites lowers to a module whose law is the program's meaning, at mass
one, wherever the program is safe. -/
@[trust_claim] theorem moduleLaw_program [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {code : Code [] .prob result} (lowers : ProgramLowers code certificates = true)
    (safe : Safe code Measure.Set.univ) :
    ∃ module, lower code certificates = some module ∧
      Dialect.Module.law result module =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) := by
  obtain ⟨fixCode, shape, fixLowers⟩ := lowersPromoted_shape (code := normalized code certificates) lowers
  obtain ⟨_, init, body, fixShape, bodyLowers⟩ := lowersFix_shape fixLowers
  have refines : Rewrite.LawRefines code (normalized code certificates) :=
    Rewrite.Pass.normalize_lawRefines _ _ _ code
  rw [shape, fixShape] at refines
  obtain ⟨fixSafe, same⟩ := refines.meaning safe
  obtain ⟨module, lowered, law⟩ := moduleLaw_lowers bodyLowers fixSafe
  refine ⟨module, ?_, ?_⟩
  · unfold lower
    rw [prepare_root lowers, shape, fixShape]
    exact lowered
  · rw [law, same]

end RePPL.Choir.Law.Cps
