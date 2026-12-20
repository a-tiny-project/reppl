module

public import RePPL.Ch.Meaning.Fold.Representation
public import RePPL.Choir.Law.Open
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Choir.Law

open Probability Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Monad Ch.Meaning.Space.Types

variable {argument result : Ty}

@[trust_claim] theorem Loop.ExactLaw.refines {context : Ctx} {grade : Grade}
    {source target : Code context grade result}
    (law : Loop.ExactLaw target) (rewrite : Rewrite.LawRefines source target)
    (safe : Safe source Measure.Set.univ) :
    Loop.WithinLaw .exact target (QuasiBorel.Hom.comp (Laws.embed grade (space result)) (meaning source safe)) := by
  obtain ⟨targetSafe, same⟩ := rewrite.meaning safe
  obtain ⟨_, within, agrees⟩ := law
  rwa [agrees targetSafe, same] at within

theorem Loop.ExactLaw.program {context : Ctx} {element : Ty} {grade finalGrade : Grade}
    (p : Fold.Program context element result grade finalGrade) {rows : Val context (.list element)}
    (total : element.total = true ∧ p.State.total = true) (lowered : rows.lowered = true)
    (initial : Loop.ExactLaw p.initial) (step : Loop.ExactLaw p.step) (finish : Loop.ExactLaw p.finish) :
    Loop.ExactLaw (p.run rows) :=
  .bind (.foldM total lowered initial step p.initialSafe p.stepSafe) finish
    (Fold.Rule.Fold.foldM_safe p.initialSafe p.stepSafe (Iterate.safe_of_lowered _ lowered)) p.finishSafe

variable [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]

@[trust_claim] theorem Open.lowerWithinAt_refines {source target : [argument] ⊢ Prob result}
    (rewrite : Rewrite.LawRefines source target) (safe : Safe source Measure.Set.univ)
    (law : Loop.ExactLaw target) :
    Lower.lowerWithinAt .exact target = some (Lower.moduleAt .exact target) ∧
      Dialect.Module.lawAt argument result (Lower.moduleAt .exact target) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning source safe)) :=
  Open.lowerWithinAt_law (law.refines rewrite safe)

@[trust_claim] theorem Loop.lowerWithin_refines {source target : ⊢ Prob result}
    (rewrite : Rewrite.LawRefines source target) (safe : Safe source Measure.Set.univ)
    (law : Loop.ExactLaw target) :
    Lower.lowerWithin .exact target = some (Lower.moduleOf .exact target) ∧
      Dialect.Module.law result (Lower.moduleOf .exact target) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning source safe)) :=
  Loop.lowerWithin_law (law.refines rewrite safe)

end RePPL.Choir.Law
