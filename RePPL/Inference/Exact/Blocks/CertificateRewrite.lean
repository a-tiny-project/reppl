module

public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Ch.Meaning.Rewrite.Discard

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.TableBlock

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space
open Exact.Encoded Probability.Measure
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Enumerate.Form (IntegralForm)

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {source rewritten : Code context grade ty}
  {encoding : Encoding parameters environment} {form : IntegralForm result}

noncomputable def CodeCertificate.ofLawRefines
    (refines : Meaning.Rewrite.LawRefines source rewritten)
    (sourceSafe : Meaning.Safe source Set.univ)
    (certificate : CodeCertificate environment result rewritten encoding form) :
    CodeCertificate environment result source encoding form where
  table := certificate.table
  sourceMeaning := ⟨sourceSafe⟩
  tableLaw := by
    intro parameter
    obtain ⟨reading, equal⟩ := refines.kernel
      (⟨sourceSafe⟩ : FirstOrderInterpretation environment result source)
    exact (equal _).symm.trans (certificate.tableLaw parameter)

noncomputable def CodeCertificate.discardProbability {first : Ty}
    {tableForm : Enumerate.Form.TableForm result}
    (program : Code context .prob first) (body : Code (first :: context) grade ty)
    (dropped : Code context grade ty)
    (unused : Ch.Syntax.Binding.PartialRenaming.dropHead? body = some dropped)
    (sourceSafe : Meaning.Safe program Set.univ)
    (certificate : CodeCertificate environment result dropped encoding tableForm.toIntegralForm) :
    CodeCertificate environment result (.bind program body) encoding tableForm.toIntegralForm := by
  have same := Ch.Syntax.Binding.PartialRenaming.weaken_of_dropHead? unused
  have bodySafe : Meaning.Safe body Set.univ := same ▸
    Meaning.Safe.rename dropped (Ch.Syntax.Binding.Renaming.weaken first) certificate.sourceMeaning.safe
  exact CodeCertificate.ofLawRefines
    (Meaning.Rewrite.probability_bind_drop_lawRefines program body dropped unused sourceSafe
      certificate.sourceMeaning.safe)
    (Meaning.Safe.bind sourceSafe bodySafe) certificate

end RePPL.Inference.Exact.Blocks.TableBlock
