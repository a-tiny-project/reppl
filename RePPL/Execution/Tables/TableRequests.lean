module

public import RePPL.Execution.Error.CombineTrees
public import RePPL.Inference.Exact.RuntimeTable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.TableRequests

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Binary64 Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

noncomputable def idealIntegral {ty : Ty} (rows : Error.OrderedTables.IdealRows ty)
    (test : ty.denote Carrier.Base.base → NNReal) : NNReal :=
  NNReal.additiveLaws.listSum (rows.map fun row => NNReal.mul row.2 (test row.1))

theorem idealIntegral_one {ty : Ty} (rows : Error.OrderedTables.IdealRows ty) :
    idealIntegral rows (fun _ => NNReal.one) = Inference.Exact.RuntimeTable.mass rows := by
  unfold idealIntegral Inference.Exact.RuntimeTable.mass
  apply congrArg NNReal.additiveLaws.listSum
  exact List.map_congr_left (fun _ _ => NNReal.mul_one _)

theorem nnreal_sum_toReal (values : List NNReal) :
    (NNReal.additiveLaws.listSum values).toReal =
      additiveLaws.listSum (values.map NNReal.toReal) := by
  induction values with
  | nil => rfl
  | cons value values induction =>
      change Dedekind.add value.toReal (NNReal.additiveLaws.listSum values).toReal = _
      rw [induction]
      rfl

structure ProductWitness {ty : Ty} (accuracy : Error.OrderedTables.RowAccuracy ty)
    (row : Storage.StoredRow ty) (ideal : ty.denote Carrier.Base.base × NNReal) (test : NNReal) where
  testWords : ProfileSemantics.RealWords
  testError : Rat
  weightBound : Rat
  testBound : Rat
  rounding : Rat
  weightValue : Rat
  testValue : Rat
  output : Storage.WideWeight
  weightRead : row.weight.meaning = .finite weightValue
  testRead : testWords.meaning = .finite testValue
  testRelated : Error.ValueRelations.ScalarError testError testWords test.toReal
  weightNonnegative : 0 ≤ weightBound
  testNonnegative : 0 ≤ testBound
  weightMagnitude : le (Probability.Analysis.Real.abs ideal.2.toReal) (selection.ofRat weightBound)
  testMagnitude : le (Probability.Analysis.Real.abs test.toReal) (selection.ofRat testBound)
  productRound : Error.ValueRelations.ScalarError rounding (.pair output) (selection.ofRat (weightValue * testValue))

noncomputable def ProductWitness.contribution {ty : Ty}
    {accuracy : Error.OrderedTables.RowAccuracy ty} {row : Storage.StoredRow ty}
    {ideal : ty.denote Carrier.Base.base × NNReal} {test : NNReal}
    (witness : ProductWitness accuracy row ideal test) : Error.CombineTrees.Contribution where
  occurrence := row.traversalOrdinal
  value := witness.output
  ideal := (NNReal.mul ideal.2 test).toReal
  error := witness.rounding +
    (accuracy.weight * (witness.testError + witness.testBound) +
      witness.weightBound * witness.testError)

@[trust_claim] theorem ProductWitness.sound {profile : Identity.ProfileKey} {ty : Ty}
    {accuracy : Error.OrderedTables.RowAccuracy ty} {row : Storage.StoredRow ty}
    {ideal : ty.denote Carrier.Base.base × NNReal} {test : NNReal}
    (witness : ProductWitness accuracy row ideal test)
    (related : Error.OrderedTables.RowRel profile accuracy row ideal) :
    witness.contribution.Sound := by
  exact Error.ValueRelations.ScalarError.combine_mul (left := .pair row.weight) witness.weightRead
    witness.testRead related.weight_related witness.testRelated witness.weightNonnegative
    witness.testNonnegative witness.weightMagnitude witness.testMagnitude witness.productRound

inductive ProductRows (profile : Identity.ProfileKey) {ty : Ty} (test : ty.denote Carrier.Base.base → NNReal) :
    List (Error.OrderedTables.RowAccuracy ty) → Storage.StoredTable ty → Error.OrderedTables.IdealRows ty → List Error.CombineTrees.Contribution → Prop where
  | nil : profile.weightMode = .wide → ProductRows profile test [] [] [] []
  | cons {accuracy : Error.OrderedTables.RowAccuracy ty} {row : Storage.StoredRow ty} {ideal : ty.denote Carrier.Base.base × NNReal}
      {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty} {ideals : Error.OrderedTables.IdealRows ty}
      {contributions : List Error.CombineTrees.Contribution} (witness : ProductWitness accuracy row ideal (test ideal.1)) :
    Error.OrderedTables.RowRel profile accuracy row ideal → ProductRows profile test accuracies rows ideals contributions →
    ProductRows profile test (accuracy :: accuracies) (row :: rows) (ideal :: ideals)
      (witness.contribution :: contributions)

theorem ProductRows.table_related {profile : Identity.ProfileKey} {ty : Ty}
    {test : ty.denote Carrier.Base.base → NNReal}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty}
    {contributions : List Error.CombineTrees.Contribution}
    (products : ProductRows profile test accuracies rows ideals contributions) :
    Error.OrderedTables.TableRel profile accuracies rows ideals := by
  induction products with
  | nil wide => exact .nil wide
  | cons _ head _ induction => exact .cons head induction

theorem ProductRows.sound {profile : Identity.ProfileKey} {ty : Ty}
    {test : ty.denote Carrier.Base.base → NNReal}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty}
    {contributions : List Error.CombineTrees.Contribution}
    (products : ProductRows profile test accuracies rows ideals contributions) :
    ∀ contribution, contribution ∈ contributions → contribution.Sound := by
  induction products with
  | nil => intro contribution member; cases member
  | cons witness head _ induction =>
      intro contribution member
      rcases List.mem_cons.mp member with same | member
      · subst contribution
        exact witness.sound head
      · exact induction contribution member

theorem ProductRows.occurrences {profile : Identity.ProfileKey} {ty : Ty}
    {test : ty.denote Carrier.Base.base → NNReal}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty}
    {contributions : List Error.CombineTrees.Contribution}
    (products : ProductRows profile test accuracies rows ideals contributions) :
    contributions.map Error.CombineTrees.Contribution.occurrence =
      rows.map Storage.StoredRow.traversalOrdinal := by
  induction products with
  | nil => rfl
  | cons _ _ _ induction => exact congrArg (List.cons _) induction

theorem ProductRows.ideal_sum {profile : Identity.ProfileKey} {ty : Ty}
    {test : ty.denote Carrier.Base.base → NNReal}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty}
    {contributions : List Error.CombineTrees.Contribution}
    (products : ProductRows profile test accuracies rows ideals contributions) :
    additiveLaws.listSum (contributions.map Error.CombineTrees.Contribution.ideal) =
      (idealIntegral ideals test).toReal := by
  have equal : contributions.map Error.CombineTrees.Contribution.ideal =
      (ideals.map fun row => NNReal.mul row.2 (test row.1)).map NNReal.toReal := by
    induction products with
    | nil => rfl
    | cons _ _ _ induction => exact congrArg (List.cons _) induction
  rw [equal, ← nnreal_sum_toReal]
  rfl

structure PublishedRow where
  outcomeWords : List UInt64
  weightBits : UInt64

def PublicRowRel (profile : Identity.ProfileKey) {ty : Ty}
    (accuracy : Error.OrderedTables.RowAccuracy ty) (row : PublishedRow)
    (ideal : ty.denote Carrier.Base.base × NNReal) : Prop :=
  ∃ outcome : ProfileSemantics.ProfileValue profile ty,
    ProfileSemantics.BoundaryRep profile ty row.outcomeWords outcome ∧
      Error.ValueRelations.ValueRel profile accuracy.outcome outcome ideal.1 ∧
      Error.ValueRelations.ScalarError accuracy.weight (.scalar row.weightBits) ideal.2.toReal

inductive PublicRowsRel (profile : Identity.ProfileKey) {ty : Ty} :
    List (Error.OrderedTables.RowAccuracy ty) → List PublishedRow → Error.OrderedTables.IdealRows ty → Prop where
  | nil : PublicRowsRel profile [] [] []
  | cons {accuracy : Error.OrderedTables.RowAccuracy ty} {row : PublishedRow} {ideal : ty.denote Carrier.Base.base × NNReal}
      {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : List PublishedRow} {ideals : Error.OrderedTables.IdealRows ty} :
    PublicRowRel profile accuracy row ideal → PublicRowsRel profile accuracies rows ideals →
    PublicRowsRel profile (accuracy :: accuracies) (row :: rows) (ideal :: ideals)

theorem PublicRowsRel.length {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : List PublishedRow}
    {ideals : Error.OrderedTables.IdealRows ty}
    (related : PublicRowsRel profile accuracies rows ideals) : rows.length = ideals.length := by
  induction related with
  | nil => rfl
  | cons _ _ induction => exact congrArg Nat.succ induction

inductive ExportRows (profile : Identity.ProfileKey) {ty : Ty} :
    List (Error.OrderedTables.RowAccuracy ty) → Storage.StoredTable ty → Error.OrderedTables.IdealRows ty → List (Error.OrderedTables.RowAccuracy ty) → List PublishedRow → Prop where
  | nil : profile.weightMode = .wide → ExportRows profile [] [] [] [] []
  | cons {accuracy : Error.OrderedTables.RowAccuracy ty} {source : Storage.StoredRow ty} {ideal : ty.denote Carrier.Base.base × NNReal}
      {accuracies publicAccuracies : List (Error.OrderedTables.RowAccuracy ty)} {sources : Storage.StoredTable ty}
      {ideals : Error.OrderedTables.IdealRows ty} {published : List PublishedRow} {output : PublishedRow}
      {outcome : ProfileSemantics.ProfileValue profile ty} {narrowing : Rat} :
    Error.OrderedTables.RowRel profile accuracy source ideal →
    ProfileSemantics.BoundaryRep profile ty output.outcomeWords outcome → Error.ValueRelations.ValueRel profile accuracy.outcome outcome ideal.1 →
    Error.CombineTrees.NarrowingWitness source.weight output.weightBits narrowing →
    ExportRows profile accuracies sources ideals publicAccuracies published →
    ExportRows profile (accuracy :: accuracies) (source :: sources) (ideal :: ideals)
      ({accuracy with weight := narrowing + accuracy.weight} :: publicAccuracies) (output :: published)

@[trust_claim] theorem ExportRows.refines {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies publicAccuracies : List (Error.OrderedTables.RowAccuracy ty)}
    {sources : Storage.StoredTable ty} {ideals : Error.OrderedTables.IdealRows ty}
    {published : List PublishedRow}
    (exports : ExportRows profile accuracies sources ideals publicAccuracies published) :
    Error.OrderedTables.TableRel profile accuracies sources ideals ∧
      PublicRowsRel profile publicAccuracies published ideals := by
  induction exports with
  | nil wide => exact ⟨.nil wide, .nil⟩
  | cons source boundary outcome narrow _ induction =>
      exact ⟨.cons source induction.1,
        .cons ⟨_, boundary, outcome, narrow.refines source.weight_related⟩ induction.2⟩

structure ExpectCertificate (profile : Identity.ProfileKey) {ty : Ty} (accuracies : List (Error.OrderedTables.RowAccuracy ty))
    (rows : Storage.StoredTable ty) (ideals : Error.OrderedTables.IdealRows ty) (test : ty.denote Carrier.Base.base → NNReal)
    (output : UInt64) (error : Rat) where
  contributions : List Error.CombineTrees.Contribution
  products : ProductRows profile test accuracies rows ideals contributions
  reduced : Storage.WideWeight
  reductionError : Rat
  narrowingError : Rat
  tree : Error.CombineTrees.CombineTree contributions reduced reductionError
  narrow : Error.CombineTrees.NarrowingWitness reduced output narrowingError
  budget : error = narrowingError + reductionError

@[trust_claim] theorem ExpectCertificate.refines {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty} {test : ty.denote Carrier.Base.base → NNReal}
    {output : UInt64} {error : Rat}
    (certificate : ExpectCertificate profile accuracies rows ideals test output error) :
    Error.ValueRelations.ScalarError error (.scalar output) (idealIntegral ideals test).toReal := by
  have reduced := certificate.tree.refines certificate.products.sound
  rw [certificate.products.ideal_sum] at reduced
  rw [certificate.budget]
  exact certificate.narrow.refines reduced

inductive InitialRequest where
  | rows
  | mass
  | integral
  | summary

inductive InitialPayload where
  | rows (rows : List PublishedRow)
  | mass (value : UInt64)
  | integral (value : UInt64)
  | summary (rows : List PublishedRow) (mass integral : UInt64)

inductive InitialAccuracy (ty : Ty) : InitialRequest → Type where
  | rows (accuracy : List (Error.OrderedTables.RowAccuracy ty)) : InitialAccuracy ty .rows
  | mass (error : Rat) : InitialAccuracy ty .mass
  | integral (error : Rat) : InitialAccuracy ty .integral
  | summary (accuracy : List (Error.OrderedTables.RowAccuracy ty)) (massError integralError : Rat) : InitialAccuracy ty .summary

inductive InitialTransport (profile : Identity.ProfileKey) {ty : Ty} (ideals : Error.OrderedTables.IdealRows ty)
    (test : ty.denote Carrier.Base.base → NNReal) : {request : InitialRequest} →
      InitialAccuracy ty request → InitialPayload → Prop where
  | rows {rows : List PublishedRow} {accuracy : List (Error.OrderedTables.RowAccuracy ty)} :
    PublicRowsRel profile accuracy rows ideals →
    InitialTransport profile ideals test (.rows accuracy) (.rows rows)
  | mass {bits : UInt64} {error : Rat} : Error.ValueRelations.ScalarError error (.scalar bits) (Inference.Exact.RuntimeTable.mass ideals).toReal →
    InitialTransport profile ideals test (.mass error) (.mass bits)
  | integral {bits : UInt64} {error : Rat} : Error.ValueRelations.ScalarError error (.scalar bits) (idealIntegral ideals test).toReal →
    InitialTransport profile ideals test (.integral error) (.integral bits)
  | summary {rows : List PublishedRow} {accuracy : List (Error.OrderedTables.RowAccuracy ty)} {z m : UInt64} {zError mError : Rat} :
    PublicRowsRel profile accuracy rows ideals → Error.ValueRelations.ScalarError zError (.scalar z) (Inference.Exact.RuntimeTable.mass ideals).toReal →
    Error.ValueRelations.ScalarError mError (.scalar m) (idealIntegral ideals test).toReal →
    InitialTransport profile ideals test (.summary accuracy zError mError) (.summary rows z m)

@[trust_claim] theorem ordered_rows_refines_ideal {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies publicAccuracies : List (Error.OrderedTables.RowAccuracy ty)}
    {rows : Storage.StoredTable ty} {ideals : Error.OrderedTables.IdealRows ty}
    {test : ty.denote Carrier.Base.base → NNReal} {published : List PublishedRow}
    (exports : ExportRows profile accuracies rows ideals publicAccuracies published) :
    Error.OrderedTables.TableRel profile accuracies rows ideals ∧
      InitialTransport profile ideals test (.rows publicAccuracies) (.rows published) :=
  ⟨exports.refines.1, .rows exports.refines.2⟩

@[trust_claim] theorem ordered_mass_refines_ideal {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty} {test : ty.denote Carrier.Base.base → NNReal}
    {bits : UInt64} {error : Rat}
    (mass : ExpectCertificate profile accuracies rows ideals (fun _ => NNReal.one) bits error) :
    Error.OrderedTables.TableRel profile accuracies rows ideals ∧
      InitialTransport profile ideals test (.mass error) (.mass bits) := by
  have related := mass.refines
  rw [idealIntegral_one] at related
  exact ⟨mass.products.table_related, .mass related⟩

@[trust_claim] theorem ordered_integral_refines_ideal {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty} {test : ty.denote Carrier.Base.base → NNReal}
    {bits : UInt64} {error : Rat}
    (integral : ExpectCertificate profile accuracies rows ideals test bits error) :
    Error.OrderedTables.TableRel profile accuracies rows ideals ∧
      InitialTransport profile ideals test (.integral error) (.integral bits) :=
  ⟨integral.products.table_related, .integral integral.refines⟩

@[trust_claim] theorem ordered_summary_refines_ideal {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies publicAccuracies : List (Error.OrderedTables.RowAccuracy ty)}
    {rows : Storage.StoredTable ty} {ideals : Error.OrderedTables.IdealRows ty}
    {test : ty.denote Carrier.Base.base → NNReal} {published : List PublishedRow} {z m : UInt64}
    {zError mError : Rat}
    (exports : ExportRows profile accuracies rows ideals publicAccuracies published)
    (mass : ExpectCertificate profile accuracies rows ideals (fun _ => NNReal.one) z zError)
    (integral : ExpectCertificate profile accuracies rows ideals test m mError) :
    Error.OrderedTables.TableRel profile accuracies rows ideals ∧
      InitialTransport profile ideals test (.summary publicAccuracies zError mError)
        (.summary published z m) := by
  have massRelated := mass.refines
  rw [idealIntegral_one] at massRelated
  exact ⟨exports.refines.1, .summary exports.refines.2 massRelated integral.refines⟩

end RePPL.Execution.Tables.TableRequests
