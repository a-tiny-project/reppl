module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Plain
public import RePPL.Choir.Law.Lowerable
public import RePPL.Ch.Meaning.Safe.Certificate
meta import Trust.Claim

@[expose] public section

/-! # Certified loops have their meaning as their law

A promoted loop's safety is its termination, which no test on its syntax
decides, so plain code (`Plain`) holds no promote. Safety certificates and
their coverage are Ch's (`Ch.Meaning.Safe.Certificate`), and Ch's one
acceptance of safety is `Generative` over them. Choir asks one more thing of
the code it lowers: that its module law under exact loops is its meaning.

`Certified` is the shape of code whose law is its meaning given its safety:
lowered leaves, sequencing, a case on a lowered scrutinee, a map, a fold, a
lift, `fail`, a promote that is safe and not a `fix`, and a state loop that is
safe, has its native frame, and whose step is again `Certified`. Such code is
safe everywhere and has its meaning as its law under exact loops
(`Certified.exactLaw`), by the rules of `ExactLaw`.

`PlainWith` is the test the compiler runs: lowerable, and every promote it
holds is covered and is a state loop or promote whose step or body passes
again, with `fail` only beneath a covered promote, where the certificate's
safety says it carries no mass. A code that passes is `Certified`
(`certified_of_admits`). With no certificates, it refuses every promote and
every `fail`, as `Plain` does. Unlike `Generative`, it looks inside a covered
loop: the certificate gives the loop's safety, and the walk gives its law.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Certified

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning
open RePPL.Ch.Syntax.Binding (Renaming Substitution PartialRenaming)
open RePPL.Ch.Syntax.Binding.PartialRenaming (renameOption dropSecond? dropping)
open RePPL.Choir.Law.Loop (ExactLaw)
open RePPL.Ch.Meaning.Safe (Certificate Covered covered_safe)

/-! ### Code whose law is its meaning -/

/-- Code whose module law under exact loops is its meaning given the safety
of its promotes. -/
inductive Certified : {context : Ctx} → {grade : Grade} → {ty : Ty} → Code context grade ty → Prop
  | lowered {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty} :
      code.lowered = true → Certified code
  | bind {context : Ctx} {first result : Ty} {left right : Grade}
      {source : Code context left first} {body : Code (first :: context) right result} :
      Certified source → Certified body → Certified (Code.bind source body)
  | sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : context ⊢ left ⊕ right} {onLeft : Code (left :: context) grade result}
      {onRight : Code (right :: context) grade result} :
      scrutinee.lowered = true → Certified onLeft → Certified onRight →
        Certified (Code.sumCases scrutinee onLeft onRight)
  | vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
      {values : context ⊢ argument^shape} {body : Code (argument :: context) grade result} :
      values.lowered = true → Certified body → Certified (Code.vmap values body)
  | foldM {context : Ctx} {element state : Ty} {grade : Grade} {initial : Code context grade state}
      {step : Code (element :: state :: context) grade state} {rows : Val context (.list element)} :
      element.total = true ∧ state.total = true → rows.lowered = true →
        Certified initial → Certified step → Certified (Code.foldM initial step rows)
  | lift {context : Ctx} {ty : Ty} {code : Code context .prob ty} :
      Certified code → Certified (Phrase.lift code)
  | fail {context : Ctx} {ty : Ty} : Certified (Phrase.fail : Code context .sfin ty)
  | promote {context : Ctx} {ty : Ty} {code : Code context .sfin ty} :
      Lower.Fragment.IsFix code = false → Safe (Code.promote code) Probability.Measure.Set.univ →
        Certified code → Certified (Code.promote code)
  | stateLoop {context : Ctx} {state result : Ty} {grade : Grade} {init : Val context state}
      {step : Code (state :: context) grade (.sum state result)} :
      Lower.Fragment.StateFrame init step = true → init.lowered = true →
        Safe (Code.stateLoop init step) Probability.Measure.Set.univ →
        Certified step → Certified (Code.stateLoop init step)

/-- Failure has the zero law, which is its meaning. -/
theorem exactLaw_fail {context : Ctx} {ty : Ty} : ExactLaw (Phrase.fail : Code context .sfin ty) :=
  ⟨_, .fail, fun safe => Probability.QuasiBorel.Hom.ext fun input =>
    (Safe.Promote.fail_apply safe input).symm⟩

/-- Certified code is safe everywhere, and its module law under exact loops is
its meaning. -/
@[trust_claim] theorem Certified.exactLaw {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (certified : Certified code) :
    Safe code Probability.Measure.Set.univ ∧ ExactLaw code := by
  induction certified with
  | lowered lowered => exact ⟨Iterate.safe_of_lowered _ lowered, ExactLaw.lowered lowered⟩
  | bind _ _ sourceIH bodyIH =>
      exact ⟨Safe.bind sourceIH.1 bodyIH.1,
        ExactLaw.bind sourceIH.2 bodyIH.2 sourceIH.1 bodyIH.1⟩
  | @sumCases _ _ _ _ _ scrutinee onLeft onRight lowered _ _ leftIH rightIH =>
      exact ⟨Safe.sumCases (Iterate.safe_of_lowered scrutinee lowered)
          (Safe.safe_restrict onLeft (fun _ _ => trivial) leftIH.1)
          (Safe.safe_restrict onRight (fun _ _ => trivial) rightIH.1),
        ExactLaw.sumCases lowered leftIH.2 rightIH.2 leftIH.1 rightIH.1⟩
  | @vmap _ _ _ _ _ values body lowered _ bodyIH =>
      exact ⟨Safe.vmap (Iterate.safe_of_lowered values lowered)
          (Safe.safe_restrict body (fun _ _ => trivial) bodyIH.1),
        ExactLaw.vmap lowered bodyIH.2 bodyIH.1⟩
  | @foldM _ _ _ _ initial step rows total lowered _ _ initialIH stepIH =>
      exact ⟨Safe.foldM initialIH.1 (Safe.safe_restrict step (fun _ _ => trivial) stepIH.1)
          (Iterate.safe_of_lowered rows lowered),
        ExactLaw.foldM total lowered initialIH.2 stepIH.2 initialIH.1 stepIH.1⟩
  | lift _ codeIH => exact ⟨Safe.lift codeIH.1, ExactLaw.lift codeIH.2⟩
  | fail => exact ⟨Safe.fail, exactLaw_fail⟩
  | promote unfixed safe _ codeIH => exact ⟨safe, ExactLaw.promote unfixed codeIH.2⟩
  | @stateLoop _ _ _ _ init _ frame lowered safe _ stepIH =>
      exact ⟨safe, ExactLaw.stateLoop frame (Iterate.safe_of_lowered init lowered) stepIH.2
        stepIH.1⟩

/-! ### The test -/

theorem dropSecond?_lift_weaken {context : Ctx} {first bound : Ty} {judgment : Judgment}
    (phrase : Phrase (first :: context) judgment) :
    dropSecond? (phrase.rename (Renaming.lift (Renaming.weaken bound))) = some phrase := by
  unfold dropSecond?
  rw [PartialRenaming.renameOption_rename phrase (Renaming.lift (Renaming.weaken bound))
      (PartialRenaming.lift dropping) (fun boundVar => some boundVar)
      (fun boundVar => by cases boundVar <;> rfl)]
  exact PartialRenaming.renameOption_identity phrase

/-- The source of a bind. -/
def bindSource? {context : Ctx} {judgment : Judgment} :
    Phrase context judgment → Option (Σ judgment, Phrase context judgment)
  | .bind source _ => some ⟨_, source⟩
  | _ => none

/-- Whether code holds only covered promotes, each a state loop whose step, or
a promote whose body, passes again, and `fail` only beneath one. `fuel` bounds
the depth, so a run out of fuel refuses. -/
def Admits (certificates : List Certificate) (beneath : Bool) :
    Nat → {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | 0, _, _, _ => false
  | fuel + 1, _, _, .bind source body =>
      Admits certificates beneath fuel source && Admits certificates beneath fuel body
  | fuel + 1, _, _, .sumCases _ first second =>
      Admits certificates beneath fuel first && Admits certificates beneath fuel second
  | fuel + 1, _, _, .vmap _ body => Admits certificates beneath fuel body
  | fuel + 1, _, _, .foldM initial step _ =>
      Admits certificates beneath fuel initial && Admits certificates beneath fuel step
  | fuel + 1, _, _, .lift code => Admits certificates beneath fuel code
  | fuel + 1, _, _, .promote code =>
      Covered certificates (.promote code) &&
        match code with
        | .fix _ body =>
            match bindSource? body with
            | some ⟨_, step⟩ =>
                match dropSecond? step with
                | some step0 => Admits certificates true fuel step0
                | none => false
            | none => false
        | code => Admits certificates true fuel code
  | _ + 1, _, _, .fail => beneath
  | _ + 1, _, _, _ => true

/-- The lowerable phrases whose promotes are covered and whose loops pass. -/
def PlainWith (certificates : List Certificate) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Bool :=
  Lower.Fragment.Lowerable phrase && Admits certificates false (phrase.size + 1) phrase

theorem stateLoop_parts {context : Ctx} {state result : Ty} {grade : Grade}
    {init : Val context state} {step : Code (state :: context) grade (.sum state result)}
    {code : Code context .sfin result}
    (shape : Phrase.promote code = Code.stateLoop init step) : code = Code.stateFix init step := by
  unfold Code.stateLoop at shape
  exact Phrase.promote.inj shape

set_option linter.unnecessarySimpa false in
theorem certified_of_admits (certificates : List Certificate) :
    (fuel : Nat) → ∀ (beneath : Bool) {context : Ctx} {grade : Grade} {ty : Ty}
      (code : Code context grade ty),
      Lower.Fragment.Lowerable code = true → Admits certificates beneath fuel code = true →
        Certified code
  | 0, _, _, _, _, _, _, admits => by simp [Admits] at admits
  | fuel + 1, beneath, _, _, _, code, lowerable, admits => by
      cases code with
      | bind source body =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Admits, Bool.and_eq_true] at admits
          exact .bind (certified_of_admits certificates fuel beneath source lowerable.1 admits.1)
            (certified_of_admits certificates fuel beneath body lowerable.2 admits.2)
      | sumCases scrutinee first second =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Admits, Bool.and_eq_true] at admits
          exact .sumCases lowerable.1
            (certified_of_admits certificates fuel beneath first lowerable.2.1 admits.1)
            (certified_of_admits certificates fuel beneath second lowerable.2.2 admits.2)
      | vmap values body =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Admits] at admits
          exact .vmap lowerable.1 (certified_of_admits certificates fuel beneath body lowerable.2 admits)
      | foldM initial step rows =>
          obtain ⟨elementTotal, stateTotal, initialLowerable, stepLowerable, rowsLowered⟩ :=
            Lower.Fragment.lowerable_foldM lowerable
          simp only [Admits, Bool.and_eq_true] at admits
          exact .foldM ⟨elementTotal, stateTotal⟩ rowsLowered
            (certified_of_admits certificates fuel beneath initial initialLowerable admits.1)
            (certified_of_admits certificates fuel beneath step stepLowerable admits.2)
      | lift code =>
          simp only [Admits] at admits
          exact .lift (certified_of_admits certificates fuel beneath code
            (by simpa only [phrase_walk] using lowerable) admits)
      | promote inner =>
          simp only [Admits, Bool.and_eq_true] at admits
          obtain ⟨covered, promoted⟩ := admits
          have safe := covered_safe covered
          rcases Lower.Fragment.lowerable_promote lowerable with ⟨_, loop⟩ | ⟨unfixed, innerLowerable⟩
          · obtain ⟨state, stepGrade, init, step, initLowered, _, _, _, _, stepLowerable, shape⟩ :=
              Lowerable.stateLoop_of_lowerable inner loop
            have same := stateLoop_parts shape
            subst same
            have stepAdmits : Admits certificates true fuel step = true := by
              cases stepGrade <;>
                simpa [Code.stateFix, Code.stateBody, bindSource?, Code.stateSource,
                  dropSecond?_lift_weaken] using promoted
            exact .stateLoop (Loop.stateFrame_of_lowerable lowerable) initLowered safe
              (certified_of_admits certificates fuel true step stepLowerable stepAdmits)
          · have innerAdmits : Admits certificates true fuel inner = true := by
              revert unfixed promoted
              split
              · intros
                simp_all [Lower.Fragment.IsFix]
              · intros
                assumption
            exact .promote unfixed safe
              (certified_of_admits certificates fuel true inner innerLowerable innerAdmits)
      | fail => exact .fail
      | _ => exact .lowered (by simpa [phrase_walk] using lowerable)

/-- Code plain up to certificates is safe everywhere, and its module law under
exact loops is its meaning. -/
@[trust_claim] theorem plainWith_exactLaw {certificates : List Certificate} {context : Ctx}
    {grade : Grade} {ty : Ty} {code : Code context grade ty}
    (plain : PlainWith certificates code = true) :
    Safe code Probability.Measure.Set.univ ∧ ExactLaw code := by
  simp only [PlainWith, Bool.and_eq_true] at plain
  exact (certified_of_admits certificates _ false code plain.1 plain.2).exactLaw

end RePPL.Choir.Law.Certified
