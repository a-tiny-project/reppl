module

public import RePPL.Choir.Law.Region.Answers
public import RePPL.Choir.Law.Region.Fragment
public import RePPL.Ch.Meaning.Safe.Region
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open Probability Probability.QuasiBorel

private theorem _root_.RePPL.Choir.Dialect.Region.selected_left {context : Ctx} {left right : Ty}
    {judgment : Judgment} (first : Phrase (left :: context) judgment) (scope : Region context)
    (tag : Hom scope.space (Space.Types.space (.sum left right)))
    (firstSafe : Safe first (scope.leftCases tag)) (extended : Safe first (scope.extend left))
    (input : scope.space.Carrier) {value : (Space.Types.space left).Carrier}
    (tagged : tag input = .inl value) :
    meaningOn first _ firstSafe ⟨(value, input.val), input.property, tagged⟩ =
      meaningOn first (scope.extend left) extended (scope.extendMap left (value, input)) :=
  meaningOn_coherent first firstSafe extended (point := (value, input.val)) ⟨input.property, tagged⟩
    input.property

private theorem _root_.RePPL.Choir.Dialect.Region.selected_right {context : Ctx} {left right : Ty}
    {judgment : Judgment} (second : Phrase (right :: context) judgment) (scope : Region context)
    (tag : Hom scope.space (Space.Types.space (.sum left right)))
    (secondSafe : Safe second (scope.rightCases tag)) (extended : Safe second (scope.extend right))
    (input : scope.space.Carrier) {value : (Space.Types.space right).Carrier}
    (tagged : tag input = .inr value) :
    meaningOn second _ secondSafe ⟨(value, input.val), input.property, tagged⟩ =
      meaningOn second (scope.extend right) extended (scope.extendMap right (value, input)) :=
  meaningOn_coherent second secondSafe extended (point := (value, input.val))
    ⟨input.property, tagged⟩ input.property

/-- A selected branch answers its weighted law on the caller's region. The
supported syntax derives safety on the extended regions needed by generated
zero-mass samplers; no global-reading premise is imposed on the caller. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_sumCases {context : Ctx}
    {left right result : Ty} {grade : Grade} (scrutinee : Val context (.sum left right))
    (first : Code (left :: context) grade result) (second : Code (right :: context) grade result)
    (density : Val (result :: context) (.real .nonneg))
    (leftBuilt : Dialect.Region.Built (left :: context) result)
    (rightBuilt : Dialect.Region.Built (right :: context) result)
    (firstAllowed : Dialect.Region.supported first = true)
    (secondAllowed : Dialect.Region.supported second = true)
    (firstAnswers : Dialect.Region.Answers first
      (density.rename (Renaming.lift (Renaming.weaken left))) leftBuilt)
    (secondAnswers : Dialect.Region.Answers second
      (density.rename (Renaming.lift (Renaming.weaken right))) rightBuilt) :
    Dialect.Region.Answers (Phrase.sumCases scrutinee first second) density
      (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1,
        Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2) := by
  intro scope sourceSafe densitySafe
  have tagSafe : Safe scrutinee scope := sourceSafe.sumCases_scrutinee
  let tag := meaningOn scrutinee scope tagSafe
  have firstSafe := Dialect.Region.code_safe first firstAllowed (scope.extend left)
  have secondSafe := Dialect.Region.code_safe second secondAllowed (scope.extend right)
  obtain ⟨leftDensity, _⟩ := rename_safe density
    (Renaming.lift (Renaming.weaken left))
    (region := scope.extend result) (targetRegion := (scope.extend left).extend result)
    (fun point => (point.1, point.2.2))
    (fun _ _ boundVar => by cases boundVar <;> rfl) (fun _ member => member) densitySafe
  obtain ⟨rightDensity, _⟩ := rename_safe density
    (Renaming.lift (Renaming.weaken right))
    (region := scope.extend result) (targetRegion := (scope.extend right).extend result)
    (fun point => (point.1, point.2.2))
    (fun _ _ boundVar => by cases boundVar <;> rfl) (fun _ member => member) densitySafe
  obtain ⟨leftMass, leftSampler, leftLaw⟩ := firstAnswers (scope.extend left) firstSafe leftDensity
  obtain ⟨rightMass, rightSampler, rightLaw⟩ := secondAnswers (scope.extend right) secondSafe rightDensity
  have massSafe : Safe (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1) scope :=
    Safe.valueSumCasesOn tagSafe (safe_restrict _ (fun _ member => member.1) leftMass)
      (safe_restrict _ (fun _ member => member.1) rightMass)
  have samplerSafe : Safe (Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2) scope :=
    Safe.sumCases tagSafe (safe_restrict _ (fun _ member => member.1) leftSampler)
      (safe_restrict _ (fun _ member => member.1) rightSampler)
  refine ⟨massSafe, samplerSafe, fun input => ?_⟩
  dsimp only [Prod.fst, Prod.snd]
  cases tagged : tag input with
  | inl value =>
      have sourceRead : meaningOn (Phrase.sumCases scrutinee first second) scope sourceSafe input =
          meaningOn first (scope.extend left) firstSafe (scope.extendMap left (value, input)) :=
        (sumCasesOn_left scrutinee first second sourceSafe tagSafe sourceSafe.sumCases_first input
            tagged).trans
          (Dialect.Region.selected_left first scope tag sourceSafe.sumCases_first firstSafe input
            tagged)
      have massRead : meaningOn (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1) scope
            massSafe input =
          meaningOn leftBuilt.1 (scope.extend left) leftMass
            (scope.extendMap left (value, input)) :=
        (valueSumCasesOn_left scrutinee _ _ massSafe tagSafe massSafe.valueSumCases_first input
            tagged).trans
          (Dialect.Region.selected_left _ scope tag massSafe.valueSumCases_first leftMass input
            tagged)
      have samplerRead : meaningOn (Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2) scope
            samplerSafe input =
          meaningOn leftBuilt.2 (scope.extend left) leftSampler
            (scope.extendMap left (value, input)) :=
        (sumCasesOn_left scrutinee _ _ samplerSafe tagSafe samplerSafe.sumCases_first input
            tagged).trans
          (Dialect.Region.selected_left _ scope tag samplerSafe.sumCases_first leftSampler input
            tagged)
      rw [sourceRead, massRead, samplerRead]
      have law := leftLaw (scope.extendMap left (value, input))
      rw [Dialect.Region.densityAt_lift density scope densitySafe leftDensity value input] at law
      exact law
  | inr value =>
      have sourceRead : meaningOn (Phrase.sumCases scrutinee first second) scope sourceSafe input =
          meaningOn second (scope.extend right) secondSafe (scope.extendMap right (value, input)) :=
        (sumCasesOn_right scrutinee first second sourceSafe tagSafe sourceSafe.sumCases_second input
            tagged).trans
          (Dialect.Region.selected_right second scope tag sourceSafe.sumCases_second secondSafe
            input tagged)
      have massRead : meaningOn (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1) scope
            massSafe input =
          meaningOn rightBuilt.1 (scope.extend right) rightMass
            (scope.extendMap right (value, input)) :=
        (valueSumCasesOn_right scrutinee _ _ massSafe tagSafe massSafe.valueSumCases_second input
            tagged).trans
          (Dialect.Region.selected_right _ scope tag massSafe.valueSumCases_second rightMass input
            tagged)
      have samplerRead : meaningOn (Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2) scope
            samplerSafe input =
          meaningOn rightBuilt.2 (scope.extend right) rightSampler
            (scope.extendMap right (value, input)) :=
        (sumCasesOn_right scrutinee _ _ samplerSafe tagSafe samplerSafe.sumCases_second input
            tagged).trans
          (Dialect.Region.selected_right _ scope tag samplerSafe.sumCases_second rightSampler input
            tagged)
      rw [sourceRead, massRead, samplerRead]
      have law := rightLaw (scope.extendMap right (value, input))
      rw [Dialect.Region.densityAt_lift density scope densitySafe rightDensity value input] at law
      exact law

end RePPL.Choir.Region
