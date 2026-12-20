module

public import RePPL.Choir.Lower.Region
public import RePPL.Choir.Law.Region.Density
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

/-- On every region where the source and density are safe, the built mass and
sampler are safe there, and weighting the source equals scaling the sampler.
At zero mass the equation states that the weighted source is zero. -/
def _root_.RePPL.Choir.Dialect.Region.Answers {context : Ctx} :
    {judgment : Judgment} →
      Phrase context judgment →
      Val (Dialect.Region.produces judgment :: context) (.real .nonneg) →
      Dialect.Region.Built context (Dialect.Region.produces judgment) →
      Prop
  | .code grade result, phrase, density, built =>
      ∀ (scope : Region context) (sourceSafe : Safe phrase scope)
        (densitySafe : Safe density (scope.extend result)),
        ∃ (massSafe : Safe built.1 scope) (samplerSafe : Safe built.2 scope),
          ∀ input : scope.space.Carrier,
            SFinite.weight (Dialect.Region.densityAt density scope densitySafe input)
                (Laws.embed grade (space result) (meaningOn phrase scope sourceSafe input)) =
              SFinite.scale (space result)
                (Real.ENNReal.finite (meaningOn built.1 scope massSafe input),
                  Laws.embed .prob (space result) (meaningOn built.2 scope samplerSafe input))
  | .val _, _, _, _ => True
  | .args _, _, _, _ => True

/-- Internal transport for the supported-fragment proof. Once syntax has
derived everywhere safety, one weighted equation supplies the answer on every
caller region. This adds no everywhere-safety premise to `build_answers`. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.Answers.of_everywhere {context : Ctx}
    {grade : Grade} {result : Ty} (phrase : Code context grade result)
    (density : Val (result :: context) (.real .nonneg))
    (built : Dialect.Region.Built context result) (sourceSafe : Safe phrase Measure.Set.univ)
    (densitySafe : Safe density (Region.extend (Measure.Set.univ : Region context) result))
    (massSafe : Safe built.1 Measure.Set.univ) (samplerSafe : Safe built.2 Measure.Set.univ)
    (equation : ∀ input : (environment context).Carrier,
      SFinite.weight
          (Dialect.Region.densityAt density Measure.Set.univ densitySafe
            (Region.everywhere context input))
          (Laws.embed grade (space result) (Meaning.meaning phrase sourceSafe input)) =
        SFinite.scale (space result)
          (Real.ENNReal.finite (Meaning.meaning built.1 massSafe input),
            Laws.embed .prob (space result) (Meaning.meaning built.2 samplerSafe input))) :
    Dialect.Region.Answers phrase density built := by
  intro scope regionalSource regionalDensity
  have massOn := safe_restrict built.1 (smaller := scope) (fun _ _ => trivial) massSafe
  have samplerOn := safe_restrict built.2 (smaller := scope) (fun _ _ => trivial) samplerSafe
  refine ⟨massOn, samplerOn, fun input => ?_⟩
  rw [Dialect.Region.densityAt_everywhere density scope regionalDensity densitySafe input,
    Meaning.meaningOn_eq_meaning phrase sourceSafe regionalSource input,
    Meaning.meaningOn_eq_meaning built.1 massSafe massOn input,
    Meaning.meaningOn_eq_meaning built.2 samplerSafe samplerOn input]
  exact equation input.val

end RePPL.Choir.Region
