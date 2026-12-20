module

public import RePPL.Ch.Syntax.GradeCoherence
public import RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

open Probability Probability.QuasiBorel Meaning.Space.Monad Meaning Meaning.Safe Meaning.Safe.Meaning Meaning.Space.Types

namespace GradeCoherent

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.GradeCoherence.GradeCoherent.transport
    {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {original : Syntax.Core.Code context grade result}
    {probability : Syntax.Core.Code context .prob result}
    (coherent : Syntax.GradeCoherence.GradeCoherent original probability) :
    ∀ {region : Region context} (originalSafe : Safe original region),
      ∃ probabilitySafe : Safe probability region,
        ∀ point : region.space.Carrier,
          Laws.embed grade (space result) (meaningOn original region originalSafe point) =
            Laws.embed .prob (space result)
              (meaningOn probability region probabilitySafe point) := by
  induction coherent with
  | identity code =>
      intro region originalSafe
      exact ⟨originalSafe, fun _ => rfl⟩
  | lift code =>
      intro region originalSafe
      exact ⟨originalSafe.lift_body, fun point => lift_apply code originalSafe point⟩
  | @bind context left right first result source probabilitySource body probabilityBody
      sourceCoherent bodyCoherent sourceIH bodyIH =>
      intro region originalSafe
      obtain ⟨sourceSafe, continuation, measurable, bodySafe, enters⟩ :=
        bind_safe_witness originalSafe
      obtain ⟨probabilitySourceSafe, sources⟩ := sourceIH sourceSafe
      obtain ⟨probabilityBodySafe, bodies⟩ := bodyIH bodySafe
      have entersProbability : ∀ point,
          SFinite.safe
            (Hom.comp (Laws.embed .prob (space first))
              (meaningOn probabilitySource region probabilitySourceSafe))
            (region.bindRegion continuation) point := by
        have same : Hom.comp (Laws.embed left (space first)) (meaningOn source region sourceSafe) =
            Hom.comp (Laws.embed .prob (space first))
              (meaningOn probabilitySource region probabilitySourceSafe) := Hom.ext sources
        rw [← same]
        exact enters
      have probabilitySafe := bind_safe_on probabilitySource probabilityBody probabilitySourceSafe
        continuation measurable probabilityBodySafe entersProbability
      refine ⟨probabilitySafe, fun point => ?_⟩
      have probabilityGlue := bind_glue probabilitySource probabilityBody probabilitySafe
        probabilitySourceSafe measurable probabilityBodySafe entersProbability point
      change Laws.embed .prob (space result)
        (meaningOn (.bind probabilitySource probabilityBody) region probabilitySafe point) = _
        at probabilityGlue
      rw [bind_glue source body originalSafe sourceSafe measurable bodySafe enters point,
        probabilityGlue]
      apply SFinite.glue_congr_at _ _ measurable measurable _ _ (sources point) (enters point)
        (entersProbability point)
      intro value originalMember probabilityMember
      exact bodies (region.bindMap continuation ⟨(point, value), originalMember⟩)

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.GradeCoherence.GradeCoherent.safe
    {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {original : Syntax.Core.Code context grade result}
    {probability : Syntax.Core.Code context .prob result}
    (coherent : Syntax.GradeCoherence.GradeCoherent original probability) {region : Region context}
    (originalSafe : Safe original region) : Safe probability region :=
  (coherent.transport originalSafe).choose

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.GradeCoherence.GradeCoherent.embed
    {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {original : Syntax.Core.Code context grade result}
    {probability : Syntax.Core.Code context .prob result}
    (coherent : Syntax.GradeCoherence.GradeCoherent original probability) {region : Region context}
    (originalSafe : Safe original region) (probabilitySafe : Safe probability region)
    (point : region.space.Carrier) :
    Laws.embed grade (space result) (meaningOn original region originalSafe point) =
      Laws.embed .prob (space result) (meaningOn probability region probabilitySafe point) :=
  (coherent.transport originalSafe).choose_spec point

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.GradeCoherence.GradeCoherent.embed_everywhere
    {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {original : Syntax.Core.Code context grade result}
    {probability : Syntax.Core.Code context .prob result}
    (coherent : Syntax.GradeCoherence.GradeCoherent original probability)
    (originalSafe : Safe original Measure.Set.univ)
    (probabilitySafe : Safe probability Measure.Set.univ) (point : (environment context).Carrier) :
    Laws.embed grade (space result) (meaning original originalSafe point) =
      Laws.embed .prob (space result) (meaning probability probabilitySafe point) := by
  rw [meaning_apply, meaning_apply]
  exact coherent.embed originalSafe probabilitySafe ⟨point, trivial⟩

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.GradeCoherence.GradeCoherent.safe_reverse
    {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {original : Syntax.Core.Code context grade result}
    {probability : Syntax.Core.Code context .prob result}
    (coherent : Syntax.GradeCoherence.GradeCoherent original probability) :
    ∀ {region : Region context}, Safe probability region → Safe original region := by
  induction coherent with
  | identity code => exact fun safe => safe
  | lift code => exact fun safe => safe.lift
  | @bind context left right first result source probabilitySource body probabilityBody
      sourceCoherent bodyCoherent sourceIH bodyIH =>
      intro region probabilitySafe
      obtain ⟨probabilitySourceSafe, continuation, measurable, probabilityBodySafe, enters⟩ :=
        bind_safe_witness probabilitySafe
      have sourceSafe := sourceIH probabilitySourceSafe
      have bodySafe := bodyIH probabilityBodySafe
      apply bind_safe_on source body sourceSafe continuation measurable bodySafe
      have same : Hom.comp (Laws.embed left (space first)) (meaningOn source region sourceSafe) =
          Hom.comp (Laws.embed .prob (space first))
            (meaningOn probabilitySource region probabilitySourceSafe) :=
        Hom.ext (sourceCoherent.embed sourceSafe probabilitySourceSafe)
      rw [same]
      exact enters

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.GradeCoherence.GradeCoherent.safe_iff
    {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {original : Syntax.Core.Code context grade result}
    {probability : Syntax.Core.Code context .prob result}
    (coherent : Syntax.GradeCoherence.GradeCoherent original probability)
    {region : Region context} : Safe original region ↔ Safe probability region :=
  ⟨coherent.safe, coherent.safe_reverse⟩

end GradeCoherent

end RePPL.Ch
