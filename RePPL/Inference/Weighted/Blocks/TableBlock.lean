module

public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Weighted.ExactBlock
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.TableBlock

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Requests Exact.Plan Exact.Encoded Exact.Blocks.ExactBlock Exact.Enumerate.Discrete Exact.Enumerate.Form Exact.Enumerate.Walk Probability.Measure Probability.Real Probability.Inference
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Draws

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment} {form : TableForm result}


/-- The mass read from the table bound at the head. -/
def tableBoundMass (environment : FirstOrderContext context) (form : TableForm result) :
    ChurchValue (FirstOrderContext.cons form.table environment) (.real .nonneg) where
  value := form.expect TableCertificate.one
  evidence :=
    have pure := form.expect_pure TableCertificate.one_pure
    ⟨pure, Meaning.Measurable.Evidence.valueMeasurable _ _ _ pure⟩

/-- The table bound once, shared by the mass and the draw. -/
def codeBlockCode
    (certificate : CodeCertificate environment result block encoding form.toIntegralForm) :
    Code context .prob (.product ty (.real .nonneg)) :=
  let draw := form.draw.weaken (.real .nonneg)
  let mass := form.expect TableCertificate.one
  ch% do
    let table ← certificate.table.code
    ExactBlock.blockCode mass draw

theorem codeBlockMeaning
    (certificate : CodeCertificate environment result block encoding form.toIntegralForm) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (codeBlockCode certificate) :=
  certificate.table.meaning.bind
    (ExactBlock.blockCodeFirstOrder (tableBoundMass environment form)
      ((form.drawMeaning environment).rename (Renaming.weaken (.real .nonneg)) _))

/-- The exact weighted block over a table that code computes: the draw paired
with the table's mass, properly weighted at every encoded parameter, zero mass
included. The delivered code runs the table's code once, draws an outcome,
and returns the table's total as the weight. -/
@[trust_claim] def codeBlock
    (certificate : CodeCertificate environment result block encoding
      form.toIntegralForm := by assumption) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment block
      encoding where
  exhibit := codeBlockCode certificate
  holds := by
    refine (Weighted.Law.toLaw (e := environment) (o := result)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    let delivered := codeBlockMeaning certificate
    refine law_view_of certificate.sourceMeaning
      ⟨(delivered.kernel).precomp encoding.encode encoding.measurable, ?_, delivered, rfl⟩
    intro parameter
    let input := encoding.encode parameter
    change ProperlyWeighted (certificate.sourceMeaning.kernel input)
      ((delivered.kernel) input)
    rw [certificate.tableLaw]
    have weighted : (delivered.kernel) input =
        ((ExactBlock.blockCodeFirstOrder (tableBoundMass environment form)
            ((form.drawMeaning environment).rename (Renaming.weaken (.real .nonneg)) _)).kernel)
          (certificate.table.eval input, input) :=
      FirstOrderInterpretation.kernel_bind_point form.table delivered certificate.table.meaning
        _ (certificate.table.law input)
    rw [weighted,
      ExactBlock.blockCode_delivers (tableBoundMass environment form)
        ((form.drawMeaning environment).rename (Renaming.weaken (.real .nonneg)) _)]
    rw [FirstOrderInterpretation.kernel_rename_apply _ (form.drawMeaning environment),
      Renaming.eval_weaken]
    have total := TableCertificate.measure_univ (form := form.toIntegralForm) environment
      (certificate.table.eval input) input
    refine normalized_properlyWeighted (FirstOrderInterpretation.kernel_isProbability _ _) _ total
      fun _ => ?_
    exact (Measure.normalize_eq_of_smul_eq _ _ _
      (form.draw_kernel environment (certificate.table.eval input) input)).symm

/-- The table bound once, shared by the mass and the draw. -/
def tableBlockCode
    (certificate : TableCertificate environment result block encoding form.toIntegralForm) :
    Code context .prob (.product ty (.real .nonneg)) :=
  ExactBlock.sharedBlockCode certificate.table.value (form.expect TableCertificate.one)
    (form.draw.weaken (.real .nonneg))

theorem tableBlockMeaning
    (certificate : TableCertificate environment result block encoding form.toIntegralForm) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (tableBlockCode certificate) :=
  codeBlockMeaning certificate.toCode

/-- The exact weighted block: the draw paired with the table's mass, properly
weighted at every encoded parameter, zero mass included.

`certificate` supplies the source's first-order interpretation and equality
between its measure and the table computed at each encoded parameter.
`TableForm` supplies exact integration and normalized sampling operations
with their laws. The delivered code computes the table once, draws an outcome,
and returns its total mass as the weight. Proper weighting means that the
expected weight times any measurable nonnegative observable equals that
observable's integral against the original unnormalized block measure. -/
@[trust_claim] def tableBlock
    (certificate : TableCertificate environment result block encoding
      form.toIntegralForm := by assumption) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment block
      encoding where
  exhibit := tableBlockCode certificate
  holds := (codeBlock certificate.toCode).holds

end Draws

section Law

/-- Bind the table once, shared by the mass and draw, in any context. -/
def tableBlockCodeAt {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {block : Code context grade ty} {form : TableForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm) :
    Code context .prob (.product ty (.real .nonneg)) :=
  ExactBlock.sharedBlockCode certificate.table
    ((form.expect (context := []) TableCertificate.one).rename tableHeadRenaming)
    (((form.draw (context := [])).rename tableHeadRenaming).weaken (.real .nonneg))

/-- Law-level exact weighted block from a `TableCertificateAt` at any parameter
encoding, sharing the table binding without requiring a first-order context. -/
@[trust_claim] def tableBlockAt {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    {form : TableForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm := by assumption) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) block where
  exhibit := tableBlockCodeAt certificate
  holds := by
    let closedMass : Val [form.Table] (.real .nonneg) :=
      form.expect (context := []) TableCertificate.one
    have closedMassPure : Core.Pure closedMass := form.expect_pure TableCertificate.one_pure
    let massVal : Val (form.Table :: context) (.real .nonneg) :=
      closedMass.rename tableHeadRenaming
    have massPure : Core.Pure massVal := (Phrase.admitted_rename _ _).trans closedMassPure
    have massSafe : Meaning.Safe massVal Set.univ := Meaning.Safe.of_pure massPure Set.univ
    have closedMassSafe : Meaning.Safe closedMass Set.univ :=
      Meaning.Safe.of_pure closedMassPure Set.univ
    have tableSafe : Meaning.Safe certificate.table Set.univ :=
      Meaning.Safe.of_pure certificate.tablePure Set.univ
    have closedDrawSafe := (form.drawMeaning (context := []) True.intro).safe
    have renamedDrawSafe : Meaning.Safe
        ((form.draw (context := [])).rename (tableHeadRenaming (context := context))) Set.univ :=
      Meaning.Safe.rename (form.draw (context := [])) tableHeadRenaming closedDrawSafe
    have drawWeakSafe : Meaning.Safe
        (((form.draw (context := [])).rename tableHeadRenaming).weaken (.real .nonneg)) Set.univ :=
      Meaning.Safe.rename _ (Renaming.weaken (.real .nonneg)) renamedDrawSafe
    have bodySafe : Meaning.Safe
        (ExactBlock.blockCode massVal
          (((form.draw (context := [])).rename tableHeadRenaming).weaken (.real .nonneg)))
        Set.univ :=
      ExactBlock.blockCode_safe massSafe drawWeakSafe
    have deliveredSafe : Meaning.Safe (tableBlockCodeAt certificate) Set.univ :=
      Meaning.Safe.bind (Meaning.Safe.ret tableSafe) bodySafe
    refine ⟨_, _, Core.Law.lawDenotation block certificate.sourceSafe, fun parameter => ?_,
      ⟨deliveredSafe, rfl⟩⟩
    let input := encode parameter
    let tableSem := Meaning.Safe.Meaning.meaning certificate.table tableSafe input
    let tableAtom := Meaning.Space.Comparison.toAtomic form.table tableSem
    let total := Meaning.Safe.Meaning.meaning massVal massSafe (tableSem, input)
    show Probability.QuasiBorel.SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob
          (Meaning.Space.Types.space (.product ty (.real .nonneg)))
          (Meaning.Safe.Meaning.meaning (tableBlockCodeAt certificate) deliveredSafe input))
        (Probability.QuasiBorel.SFinite.weightedLane (Meaning.Space.Types.space ty)) =
      Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
        (Meaning.Safe.Meaning.meaning block certificate.sourceSafe input)
    have hUnfold :
        Meaning.Space.Monad.Laws.embed .prob
            (Meaning.Space.Types.space (.product ty (.real .nonneg)))
            (Meaning.Safe.Meaning.meaning (tableBlockCodeAt certificate) deliveredSafe input) =
          Meaning.Space.Monad.Laws.embed .prob
            (Meaning.Space.Types.space (.product ty (.real .nonneg)))
            (Meaning.Safe.Meaning.meaning
              (ExactBlock.blockCode massVal
                (((form.draw (context := [])).rename tableHeadRenaming).weaken (.real .nonneg)))
              bodySafe (tableSem, input)) := by
      change Meaning.Space.Monad.Laws.embed (Grade.prob.join Grade.prob)
          (Meaning.Space.Types.space (.product ty (.real .nonneg)))
          (Meaning.Safe.Meaning.meaning (.bind (.ret certificate.table) _) deliveredSafe input) = _
      erw [Meaning.Safe.Meaning.bind_embed_everywhere (.ret certificate.table) _
          deliveredSafe (Meaning.Safe.ret tableSafe) bodySafe input,
        Meaning.Safe.Rules.ret_everywhere_of certificate.table (Meaning.Safe.ret tableSafe)
          tableSafe input,
        Meaning.Space.Laws.embed_unit, Probability.QuasiBorel.SFinite.pure_bind]
      rfl
    rw [hUnfold, ExactBlock.blockCode_weightedLane massSafe drawWeakSafe bodySafe (tableSem, input)]
    apply Meaning.FirstOrder.Values.lawMeasure_injective .sfin result
    rw [Meaning.FirstOrder.Values.lawMeasure_scale result,
      Meaning.FirstOrder.Values.lawMeasure_embed, certificate.tableLaw input]
    have hTotal : ENNReal.finite total = form.measure tableAtom Set.univ := by
      have hRen : total = Meaning.Safe.Meaning.meaning closedMass closedMassSafe (tableSem, ()) :=
        Meaning.Safe.Meaning.rename_at closedMass closedMassSafe tableHeadRenaming massSafe
          (tableSem, input) (tableSem, ()) fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail empty => nomatch empty
      have hEval := Meaning.Safe.FirstOrder.toAtomic_meaning
        (FirstOrderContext.cons (context := []) form.table True.intro) (.real .nonneg) closedMass closedMassPure
        closedMassSafe (tableSem, ())
      have hAtom : total = closedMass.eval base closedMassPure (tableAtom, ()) :=
        hRen.trans hEval
      rw [hAtom]
      exact (TableCertificate.measure_univ (form := form.toIntegralForm) (context := []) True.intro
        tableAtom ()).symm
    have hDraw :
        Meaning.FirstOrder.Values.lawMeasure .prob result
            (Meaning.Safe.Meaning.meaning
              (((form.draw (context := [])).rename tableHeadRenaming).weaken (.real .nonneg))
              drawWeakSafe (total, tableSem, input)) =
          (form.drawMeaning (context := []) True.intro).kernel (tableAtom, ()) := by
      rw [Meaning.Safe.Meaning.weaken (bound := .real .nonneg)
          ((form.draw (context := [])).rename tableHeadRenaming) renamedDrawSafe drawWeakSafe
          total (tableSem, input)]
      have hRenDraw :
          Meaning.Safe.Meaning.meaning ((form.draw (context := [])).rename tableHeadRenaming)
              renamedDrawSafe (tableSem, input) =
            Meaning.Safe.Meaning.meaning (form.draw (context := [])) closedDrawSafe (tableSem, ()) :=
        Meaning.Safe.Meaning.rename_at (form.draw (context := [])) closedDrawSafe tableHeadRenaming
          renamedDrawSafe (tableSem, input) (tableSem, ()) fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail empty => nomatch empty
      rw [hRenDraw, FirstOrderInterpretation.kernel_apply]
      change _ = Meaning.FirstOrder.Values.lawMeasure .prob result
        (Meaning.Safe.Meaning.meaning (form.draw (context := [])) closedDrawSafe
          (Meaning.Space.Comparison.ofAtomic form.table tableAtom, ()))
      rw [Meaning.Space.Comparison.ofAtomic_toAtomic]
    rw [hDraw, hTotal]
    exact form.draw_kernel (context := []) True.intro tableAtom ()

end Law

end RePPL.Inference.Exact.Blocks.TableBlock

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
