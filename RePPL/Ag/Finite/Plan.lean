import RePPL.Refinement
import RePPL.Ag.Density.Finite
import RePPL.Ag.Sampling.Categorical
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Checked constructions for finite requests.

Every plan exposes its remaining work as an ordinary Lean type. Dependent
premises retain the chosen table, so later obligations refer to its actual
weights. The plans contain no tactic or compiler code.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Ch Ch.Semantics Problib.Measure Problib.Probability Problib.Real

/-- An exact integral against the kernel of a closed program, delivered as
reusable scalar Church code whose value is a nonnegative term. -/
abbrev IntegralAnswer {grade : Grade} {result : Ty} {resultType : FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop} (source : Code [] grade result)
    (integrand : ExactIntegrand resultType Integrates) :=
  Answer (churchLawSubject [] grade result)
    ((integralRequest resultType integrand).pullback (closedView resultType)) source

/-- An exact unnormalized total mass of the kernel of a closed program,
delivered as scalar code whose value is a nonnegative term. Zero mass is a
valid answer. -/
abbrev MassAnswer {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result := by first_order) :=
  Answer (churchLawSubject [] grade result)
    ((massRequest resultType).pullback (closedView resultType)) source

/-- Every interpretation of a closed program has the kernel the answer's law
reads as, because a program has one law. -/
@[trust_claim] theorem Answer.closed_kernel {grade : Grade} {result : Ty} {resultType : FirstOrder result}
    {request : Request (Kernel (Space.discrete Unit) resultType.space)}
    {source : Code [] grade result}
    (answer : Answer (churchLawSubject [] grade result) (request.pullback (closedView resultType))
      source)
    {environment : FirstOrderContext []}
    (interpretation : Interpretation environment resultType source) :
    ⟦interpretation⟧ () = closedView resultType answer.target () :=
  (Continuous.law_target_apply answer interpretation ()).symm

/-- An exact mass answer is the total mass of the kernel, under every
interpretation of its source. -/
@[trust_claim] theorem MassAnswer.mass {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} (answer : MassAnswer source resultType)
    {environment : FirstOrderContext []}
    (interpretation : Interpretation environment resultType source) :
    ⟦interpretation⟧ () Set.univ = ENNReal.finite answer.witness.denote := by
  rw [answer.closed_kernel interpretation]
  exact answer.satisfaction

/-- An exact integral answer is the Lebesgue integral against the kernel of
each real integrand its integrand names, under every interpretation of its
source. -/
@[trust_claim] theorem IntegralAnswer.integral {grade : Grade} {result : Ty} {resultType : FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop}
    {source : Code [] grade result} {integrand : ExactIntegrand resultType Integrates}
    (answer : IntegralAnswer source integrand) {environment : FirstOrderContext []}
    (interpretation : Interpretation environment resultType source)
    {real : result.denote Semantics.base → ENNReal} (named : Integrates real) :
    lintegral (⟦interpretation⟧ ()) real = ENNReal.finite answer.witness.denote := by
  rw [answer.closed_kernel interpretation]
  exact answer.satisfaction real named

/-- A mass is the integral of one, so every integral path also answers mass. -/
@[trust_claim] def MassAnswer.ofIntegral {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result}
    (answer : IntegralAnswer source (ExactIntegrand.one resultType)) :
    MassAnswer source resultType where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := ⟨answer.target, answer.witness, answer.denotation, by
      have one : lintegral (closedView resultType answer.target ()) (fun _ => ENNReal.one) =
          ENNReal.finite answer.witness.denote := answer.satisfaction _ rfl
      rw [lintegral_const, ENNReal.one_mul] at one
      exact one,
    answer.realization⟩

/-- An integral's term, decided from a table's weights, and its delivery. -/
structure IntegralDelivery {α : Type} (table : Finite.Table α)
    (weight? : α → Option Finite.NNTerm) where
  total : Finite.NNTerm
  weighed : integral? table weight? = some total
  delivered : Delivered total

/-- Integrate a table's weights and deliver the integral's term as code. -/
@[trust_claim] def integralDelivery? {α : Type} (table : Finite.Table α) (weight? : α → Option Finite.NNTerm) :
    Except String (IntegralDelivery table weight?) :=
  match weighed : integral? table weight? with
  | none => .error "the integrand gives no exact weight at a value of the table"
  | some total => (deliver? total).map fun delivered => ⟨total, weighed, delivered⟩

/-- Integration needs the source's exact table, the integrand's weight at each
of its values, and the delivery of their sum as code. -/
@[trust_claim] def integralPlan {grade : Grade} {result : Ty} {resultType : FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop} (source : Code [] grade result)
    (integrand : ExactIntegrand resultType Integrates)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source)) :
    Refinement (IntegralAnswer source integrand) :=
  Refinement.dependent (ExactTable source) fun table =>
    (Refinement.checked (integralDelivery? table.val integrand.weight?)).map fun delivery =>
      exactIntegrate source table.property integrand delivery.weighed delivery.delivered
        interpreted

/-- Mass needs the source's exact table and the delivery of its total as code,
including at zero mass. -/
@[trust_claim] def massPlan {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source)) :
    Refinement (MassAnswer source resultType) :=
  Refinement.dependent (ExactTable source) fun table =>
    (Refinement.checked (deliver? table.val.total)).map fun delivered =>
      exactMass source table.property resultType delivered interpreted

/-- A density needs a decision of equality on the result type, the source's
exact table, and a checked density against the reference. -/
@[trust_claim] def finiteDensityPlan {grade : Grade} {result : Ty} (source : Code [] grade result)
    (reference : Finite.Table (result.denote Finite.base)) (resultType : FirstOrder result)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source)) :
    Refinement (DensityAnswer source reference resultType) :=
  Refinement.dependent (FiniteEquality resultType) fun equality =>
    Refinement.dependent (ExactTable source) fun table =>
      (Refinement.checked (densityTable? equality table.val reference)).map fun densities =>
        exactDensity source table.property reference densities interpreted

/-- A ratio keeps the reference program's exact table, against which the
numerator's density is checked. -/
@[trust_claim] def finiteRatioPlan {grade referenceGrade : Grade} {result : Ty} (source : Code [] grade result)
    (referenceSource : Code [] referenceGrade result) (resultType : FirstOrder result)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source)) :
    Refinement (FiniteDensityRatio source referenceSource resultType) :=
  Refinement.dependent (ExactTable referenceSource) fun reference =>
    (finiteDensityPlan source reference.val resultType interpreted).map fun answer =>
      ⟨reference.val, fun interpretation => Finite.sound interpretation reference.property, answer⟩

/-- A sampler needs a quotable data type, the source's exact table, and a
checked decoder for its normalization. Its answer denotes the normalized
source, which the builder interprets. -/
@[trust_claim] def samplePlan {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result) (buildable : Semantics.Buildable source) :
    Refinement (Sample source resultType) :=
  Refinement.dependent (Data result) fun data =>
    Refinement.dependent (ExactTable source) fun table =>
      Refinement.checked (sampleExactTable data resultType source buildable table)

/-- Deliver just the sampling answer when its cuts are unneeded. -/
@[trust_claim] def samplerPlan {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result) (buildable : Semantics.Buildable source) :
    Refinement (SamplerAnswer source resultType) :=
  (samplePlan source resultType buildable).map Sample.answer

end RePPL.Ag
