module

public import RePPL.Ch.Meaning.Rewrite
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Fix.StateLoop

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.StateLoop

open Probability Probability.QuasiBorel

theorem stateFix_refine_on {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step rewritten : Syntax.Core.Code (state :: context) grade (.sum state result))
    {region : Meaning.Safe.Region context} (initSafe : Meaning.Safe init region)
    (invariant : Meaning.Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Meaning.Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Meaning.Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Meaning.Space.Monad.Laws.embed grade _)
          (Meaning.Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := result)) point)
    (rewrite : Meaning.Rewrite.LawRefines step rewritten) :
    ∃ rewrittenSafe : Meaning.Safe (Syntax.Core.Code.stateFix init rewritten) region,
      Meaning.Safe.meaningOn (Syntax.Core.Code.stateFix init rewritten) region rewrittenSafe =
        Meaning.Safe.meaningOn (Syntax.Core.Code.stateFix init step) region
          (Meaning.Fix.StateLoop.stateFix_safe init step initSafe invariant measurable roots
            stepSafe stays) := by
  obtain ⟨rewrittenStepSafe, same⟩ := rewrite invariant stepSafe
  have equal : ∀ point,
      Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space (.sum state result))
          (Meaning.Safe.meaningOn step invariant stepSafe point) =
        Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space (.sum state result))
          (Meaning.Safe.meaningOn rewritten invariant rewrittenStepSafe point) := fun point =>
            congrArg
              (Meaning.Space.Monad.Laws.embed grade
                (Meaning.Space.Types.space (.sum state result))).toFun
              (congrArg (fun law => law point) same).symm
  have rewrittenSafe := Meaning.Fix.StateLoop.stateFix_safe init rewritten initSafe invariant
    measurable roots rewrittenStepSafe (Meaning.Fix.StateLoop.stays_congr equal stays)
  exact ⟨rewrittenSafe,
    (Meaning.Fix.StateLoop.meaningOn_stateFix_congr init step rewritten _ rewrittenSafe initSafe
      invariant measurable roots stepSafe rewrittenStepSafe stays equal).symm⟩

theorem stateFix_congr_lawRefines {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step rewritten : Syntax.Core.Code (state :: context) grade (.sum state result))
    (initSafe : Meaning.Safe init Measure.Set.univ) (stepSafe : Meaning.Safe step Measure.Set.univ)
    (rewrite : Meaning.Rewrite.LawRefines step rewritten) :
    Meaning.Rewrite.LawRefines (Syntax.Core.Code.stateFix init step)
      (Syntax.Core.Code.stateFix init rewritten) := by
  intro region sourceSafe
  exact stateFix_refine_on init step rewritten (Meaning.Safe.of_univ initSafe)
    (Meaning.Safe.Invariant.anyState state region) Meaning.Safe.Invariant.anyState_measurable
    (fun point => point.property) (Meaning.Safe.of_univ stepSafe)
    (Meaning.Safe.Invariant.anyState_stays (Meaning.Safe.of_univ stepSafe)) rewrite

theorem stateLoop_congr_lawRefines {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step rewritten : Syntax.Core.Code (state :: context) grade (.sum state result))
    (initSafe : Meaning.Safe init Measure.Set.univ) (stepSafe : Meaning.Safe step Measure.Set.univ)
    (rewrite : Meaning.Rewrite.LawRefines step rewritten) :
    Meaning.Rewrite.LawRefines (Syntax.Core.Code.stateLoop init step)
      (Syntax.Core.Code.stateLoop init rewritten) :=
  Meaning.Rewrite.promote_congr_lawRefines
    (stateFix_congr_lawRefines init step rewritten initSafe stepSafe rewrite)

end RePPL.Ch.MemScope.StateLoop
