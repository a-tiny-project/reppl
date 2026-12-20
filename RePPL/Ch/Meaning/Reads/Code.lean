module

public import RePPL.Ch.Meaning.Reads
meta import Trust.Claim

/-!
# Readings of code constructs over a binder or with no parts

A requirement reads as the point law at its value's reading and failure as the
zero law. A superposition and a memo table read their body beside each index or
key of the region's environments, at any body the region admits. A monadic
fold reads through a state of any type, and code of mass one promotes to the
same law.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Reads

open Probability Probability.QuasiBorel
open Safe (Region)

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- REQUIREMENT. A requirement reads as the point law at its value's reading. -/
@[trust_claim] theorem require {ty : Syntax.Type.Ty}
    (requirement : Syntax.Core.ExecutionRequirement ty) {value : Syntax.Core.Val context ty}
    {reading : Hom region.space (Space.Types.space ty)} (reads : Reads value region reading) :
    Reads (Syntax.Core.Code.require requirement value) region
      (Hom.comp (Space.Monad.Laws.unit .prob (Space.Types.space ty)) reading) :=
  ⟨Safe.require requirement reads.safe, fun point =>
    (Safe.requireOn_apply requirement value (Safe.require requirement reads.safe) reads.safe
        point).trans
      (congrArg (Space.Monad.Laws.unit .prob (Space.Types.space ty))
        (reads.apply reads.safe point))⟩

/-- FAILURE. Failure reads as the zero law. -/
@[trust_claim] theorem fail {result : Syntax.Type.Ty} (region : Region context) :
    Reads (Syntax.Core.Phrase.fail (context := context) (result := result)) region
      (Hom.constant region.space (Space.Monad.laws .sfin (Space.Types.space result))
        (SFinite.zero (Space.Types.space result))) :=
  ⟨Safe.failOn, fun point => Safe.failOn_apply Safe.failOn point⟩

/-- SUPERPOSITION. A superposition reads as the superposition of its body's
reading at every index beside the environment. -/
@[trust_claim] theorem superpose {index result : Syntax.Type.Ty}
    (countable : Syntax.Core.Key index)
    {body : Syntax.Core.Phrase (index :: context) (.code .sfin result)}
    {bodyReading : Hom (region.extend index).space
      (Space.Monad.laws .sfin (Space.Types.space result))}
    (bodyReads : Reads body (region.extend index) bodyReading) :
    Reads (Syntax.Core.Phrase.superpose countable body) region
      (Space.Countable.superposeValue countable
        (Hom.comp bodyReading (region.extendMap index))) := by
  have safe : Safe (Syntax.Core.Phrase.superpose countable body) region :=
    Safe.superpose countable bodyReads.safe
  obtain rfl : bodyReading = Safe.meaningOn body _ safe.superpose_body :=
    (bodyReads.meaningOn_eq _).symm
  exact ⟨safe, fun point => Safe.superposeOn_apply countable body safe point⟩

/-- MEMO TABLE. A memo table reads as the selected memo construction of its
body's reading at every key beside the environment. -/
@[trust_claim] theorem mem {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    {body : Syntax.Core.Phrase (key :: context) (.code .prob result)}
    {bodyReading : Hom (region.extend key).space
      (Space.Monad.laws .prob (Space.Types.space result))}
    (bodyReads : Reads body (region.extend key) bodyReading)
    (evidence : Space.Memo.MemoResult keyEvidence result) :
    Reads (Syntax.Core.Phrase.mem keyEvidence body) region
      (Space.Memo.selectedMemValue keyEvidence evidence
        (Hom.comp bodyReading (region.extendMap key))) := by
  have safe : Safe (Syntax.Core.Phrase.mem keyEvidence body) region :=
    Safe.memOn keyEvidence bodyReads.safe evidence
  obtain rfl : bodyReading = Safe.meaningOn body _ safe.mem_body :=
    (bodyReads.meaningOn_eq _).symm
  exact ⟨safe, fun point => Safe.memOn_apply keyEvidence body safe point⟩

/-- MONADIC FOLD. A fold over a list reads as the fold of its step's reading,
beside each element and state, from its initial code's reading over its rows'. -/
@[trust_claim] theorem foldM {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial : Syntax.Core.Phrase context (.code grade state)}
    {step : Syntax.Core.Phrase (element :: state :: context) (.code grade state)}
    {rows : Syntax.Core.Phrase context (.val (.list element))}
    {initialReading : Hom region.space (Space.Monad.laws grade (Space.Types.space state))}
    {stepReading : Hom ((region.extend state).extend element).space
      (Space.Monad.laws grade (Space.Types.space state))}
    {rowsReading : Hom region.space (Space.Types.space (.list element))}
    (initialReads : Reads initial region initialReading)
    (stepReads : Reads step ((region.extend state).extend element) stepReading)
    (rowsReads : Reads rows region rowsReading) :
    Reads (Syntax.Core.Phrase.foldM initial step rows) region
      (Space.Fold.foldM grade initialReading rowsReading
        (Hom.comp stepReading (region.foldMap state element))) := by
  have safe : Safe (Syntax.Core.Phrase.foldM initial step rows) region :=
    Safe.foldM initialReads.safe stepReads.safe rowsReads.safe
  obtain rfl : initialReading = Safe.meaningOn initial region safe.foldM_initial :=
    (initialReads.meaningOn_eq _).symm
  obtain rfl : stepReading = Safe.meaningOn step _ safe.foldM_step :=
    (stepReads.meaningOn_eq _).symm
  obtain rfl : rowsReading = Safe.meaningOn rows region safe.foldM_rows :=
    (rowsReads.meaningOn_eq _).symm
  exact ⟨safe, fun point => Safe.foldMOn_apply initial step rows safe point⟩

/-- PROMOTION. Code whose reading has mass one at every point of a region
promotes there, to a reading that is the same law. -/
@[trust_claim] theorem promote {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result}
    {bodyReading : Hom region.space (Space.Monad.laws .sfin (Space.Types.space result))}
    (bodyReads : Reads body region bodyReading)
    (probability : ∀ point : region.space.Carrier,
      Measure.Measure.IsProbability (bodyReading point).val) :
    ∃ reading, Reads (Syntax.Core.Code.promote body) region reading ∧
      ∀ point, SFinite.ofProbability (reading point) = bodyReading point := by
  obtain ⟨bodySafe, bodySame⟩ := bodyReads
  obtain rfl : bodyReading = Safe.meaningOn body region bodySafe :=
    Hom.ext fun point => (bodySame point).symm
  have safe : Safe (Syntax.Core.Code.promote body) region := Safe.promoteOn bodySafe probability
  exact ⟨_, Reads.of_safe _ safe, fun point => Safe.promoteOn_apply body safe bodySafe point⟩

/-- TOTAL NORMALIZER. The total normalizer reads as the point law at the class
of its body's reading: the normalized law where the mass is finite and nonzero,
and the mass's class elsewhere. -/
@[trust_claim] theorem normalizeTotal {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result}
    {bodyReading : Hom region.space (Space.Monad.laws .sfin (Space.Types.space result))}
    (bodyReads : Reads body region bodyReading) :
    Reads (Syntax.Core.Code.normalizeTotal body) region
      (Hom.comp (Space.Monad.Laws.unit .prob _)
        (Hom.comp (Safe.normalizedValue result) (SFinite.normalizeTotal bodyReading))) := by
  obtain ⟨bodySafe, bodySame⟩ := bodyReads
  obtain rfl : bodyReading = Safe.meaningOn body region bodySafe :=
    Hom.ext fun point => (bodySame point).symm
  exact ⟨Safe.normalizeTotal bodySafe, fun point =>
    Safe.normalizeTotal_apply body (Safe.normalizeTotal bodySafe) bodySafe point⟩

end RePPL.Ch.Meaning.Reads
