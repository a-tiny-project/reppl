module
import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind

public import RePPL.Execution.Tables.TableRequests
public import RePPL.Inference.Exact.Blocks.TableBlock
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.SourceTableArithmetic

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Inference.Exact Probability.Real Probability.Measure
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Encoded.Retained RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Presentation RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Enumerate.Discrete RePPL.Inference.Exact.Enumerate RePPL.Inference.Exact.Enumerate.Form

noncomputable def emittedRows {context : Ctx} {grade : Grade} {ty : Ty}
    {source : Code context grade ty} {code : Val context (Walk.Accum ListOps.listCarrier ty)}
    (total : ty.total = true) (emits : Walk.Emits ListOps.listCarrier source code)
    (input : Env Carrier.Base.base context) : Error.OrderedTables.IdealRows ty :=
  ListOps.listCarrier.read ((Walk.startCode ListOps.listCarrier code).eval Carrier.Base.base
    (Walk.startCode_pure ListOps.listCarrier total emits.pure) input)

@[trust_claim] theorem emitted_rows_measure {context : Ctx} {grade : Grade} {ty : Ty}
    {source : Code context grade ty} {code : Val context (Walk.Accum ListOps.listCarrier ty)}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (total : ty.total = true)
    (emits : Walk.Emits ListOps.listCarrier source code) (input : Env Carrier.Base.base context) :
    ∃ meaning : FirstOrderInterpretation environment result source,
      RuntimeTable.measure result.space (emittedRows total emits input) = meaning.kernel input := by
  obtain ⟨meaning, law⟩ := emits.sound environment result
  exact ⟨meaning, Walk.measure_start ListOps.listCarrier total emits.pure input (law input)⟩

@[trust_claim] theorem emitted_rows_certificate {parameters : Type} {space : Space parameters}
    {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    {code : Val context (Walk.Accum ListOps.listCarrier ty)}
    {environment : FirstOrderContext context} {encoding : Encoding space environment}
    (result : FirstOrder ty) (total : ty.total = true)
    (emits : Walk.Emits ListOps.listCarrier source code) (parameter : parameters) :
    let certificate := emits.certificate (encoding := encoding) result total
    RuntimeTable.measure result.space (emittedRows total emits (encoding.encode parameter)) =
      certificate.sourceMeaning.kernel (encoding.encode parameter) := by
  intro certificate
  have law := certificate.tableLaw parameter
  change _ = RuntimeTable.measure result.space
    (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base (.product ty (.real .nonneg))
      (certificate.table.eval (encoding.encode parameter))) at law
  have read : emittedRows total emits (encoding.encode parameter) =
      Surface.Derived.ListLaw.denoteDecode Carrier.Base.base (.product ty (.real .nonneg))
        (certificate.table.eval (encoding.encode parameter)) := ListOps.listRead_eq _
  rw [read]
  exact law.symm

@[trust_claim] theorem _root_.RePPL.Execution.Error.OrderedTables.TableRel.bind_blocks
    {profile : Identity.ProfileKey} {first second : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy first)} {rows : Storage.StoredTable first}
    {ideals : Error.OrderedTables.IdealRows first}
    (related : Error.OrderedTables.TableRel profile accuracies rows ideals)
    (annotations : Error.OrderedTables.RowAccuracy first →
      List (Error.OrderedTables.RowAccuracy second))
    (profileBody : Storage.StoredRow first → Storage.StoredTable second)
    (kernel : first.denote Carrier.Base.base → Error.OrderedTables.IdealRows second)
    (body : ∀ accuracy row ideal,
      Error.OrderedTables.RowRel profile accuracy row ideal →
        Error.OrderedTables.TableRel profile (annotations accuracy) (profileBody row)
          (Walk.scaled ideal.2 (kernel ideal.1) [])) :
    Error.OrderedTables.TableRel profile (accuracies.flatMap annotations) (rows.flatMap profileBody)
      (ideals.flatMap fun row => Walk.scaled row.2 (kernel row.1) []) :=
  related.flatMap annotations profileBody _ body

@[trust_claim] theorem emitted_summary_refines_ideal {profile : Identity.ProfileKey} {context : Ctx}
    {grade : Grade} {ty : Ty} {source : Code context grade ty}
    {code : Val context (Walk.Accum ListOps.listCarrier ty)}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (total : ty.total = true)
    (emits : Walk.Emits ListOps.listCarrier source code) (input : Env Carrier.Base.base context)
    {accuracies publicAccuracies : List (Error.OrderedTables.RowAccuracy ty)}
    {rows : Storage.StoredTable ty} {test : ty.denote Carrier.Base.base → NNReal}
    {published : List TableRequests.PublishedRow} {z m : UInt64} {zError mError : Rat}
    (exports : TableRequests.ExportRows profile accuracies rows (emittedRows total emits input)
      publicAccuracies published)
    (mass : TableRequests.ExpectCertificate profile accuracies rows (emittedRows total emits input)
      (fun _ => NNReal.one) z zError)
    (integral : TableRequests.ExpectCertificate profile accuracies rows
      (emittedRows total emits input) test m mError) :
    ∃ meaning : FirstOrderInterpretation environment result source,
      RuntimeTable.measure result.space (emittedRows total emits input) = meaning.kernel input ∧
        Error.OrderedTables.TableRel profile accuracies rows (emittedRows total emits input) ∧
        TableRequests.InitialTransport profile (emittedRows total emits input) test
          (.summary publicAccuracies zError mError) (.summary published z m) := by
  obtain ⟨meaning, sourceLaw⟩ := emitted_rows_measure environment result total emits input
  exact ⟨meaning, sourceLaw, TableRequests.ordered_summary_refines_ideal exports mass integral⟩

end RePPL.Execution.Tables.SourceTableArithmetic
