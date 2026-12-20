module

public import RePPL.Inference.Exact.Enumerate.Listed
public import RePPL.Inference.Exact.Blocks.TableBlock
public import Probability.Measure.Integral.Density.Algebra
import Probability.Measure.Integral.Density.Atoms

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.SupportedDensity

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Real
open RuntimeTable (Entries)

variable {ty : Ty} {context : Ctx}

theorem pointWeight_measurable (result : FirstOrder ty) (rows : List (ty.denote base × NNReal)) :
    ENNRealMeasurable result.space (Enumerate.Listed.pointWeight rows) := by
  induction rows with
  | nil => exact ENNRealMeasurable.constant _ ENNReal.zero
  | cons row rest previous =>
      exact (ENNRealMeasurable.indicator (result.singleton_measurable row.1)
          (ENNRealMeasurable.constant _ _)).add
        previous

theorem withDensity_point (result : FirstOrder ty) (reference : Measure result.space)
    (point : ty.denote base) (weight : NNReal)
    (unit : weight ≠ NNReal.zero → reference (Set.singleton point) = ENNReal.one) :
    reference.withDensity
        (ennrealIndicator (Set.singleton point) (fun _ => ENNReal.finite weight)) =
      Measure.smul (ENNReal.finite weight) (Measure.dirac result.space point) := by
  rw [Measure.withDensity_singleton_indicator _ _ (result.singleton_measurable point)]
  by_cases zero : weight = NNReal.zero
  · subst weight
    rw [show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, ENNReal.zero_mul]
  · rw [unit zero, ENNReal.mul_one]

theorem withDensity_pointWeight (result : FirstOrder ty) (reference : Measure result.space)
    (rows : List (ty.denote base × NNReal))
    (unit : ∀ point,
      Enumerate.Listed.pointWeight rows point ≠ ENNReal.zero →
        reference (Set.singleton point) = ENNReal.one) :
    reference.withDensity (Enumerate.Listed.pointWeight rows) =
      RuntimeTable.measure result.space rows := by
  classical
  induction rows with
  | nil => exact reference.withDensity_zero
  | cons row rest previous =>
      have tailUnit : ∀ point, Enumerate.Listed.pointWeight rest point ≠ ENNReal.zero →
          reference (Set.singleton point) = ENNReal.one := by
        intro point nonzero
        apply unit point
        intro zero
        exact nonzero (ENNReal.add_eq_zero_iff.mp zero).2
      have headUnit : row.2 ≠ NNReal.zero → reference (Set.singleton row.1) = ENNReal.one := by
        intro nonzero
        apply unit row.1
        intro zero
        have headZero := (ENNReal.add_eq_zero_iff.mp zero).1
        change ennrealIndicator (Set.singleton row.1) (fun _ => ENNReal.finite row.2) row.1 =
          ENNReal.zero at headZero
        rw [ennrealIndicator_of_mem (region := Set.singleton row.1) rfl] at headZero
        exact nonzero (ENNReal.finite_injective headZero)
      change reference.withDensity (fun point => ENNReal.add
        (ennrealIndicator (Set.singleton row.1) (fun _ => ENNReal.finite row.2) point)
        (Enumerate.Listed.pointWeight rest point)) = _
      rw [reference.withDensity_add
        (ENNRealMeasurable.indicator (result.singleton_measurable row.1)
          (ENNRealMeasurable.constant _ _)) (pointWeight_measurable result rest),
        withDensity_point result reference row.1 row.2 headUnit, previous tailUnit]
      rfl

theorem isDensity_pointWeight_iff (result : FirstOrder ty) (reference : Measure result.space)
    (rows : List (ty.denote base × NNReal)) :
    Measure.IsDensity (RuntimeTable.measure result.space rows) reference
        (Enumerate.Listed.pointWeight rows) ↔
      ∀ point, Enumerate.Listed.pointWeight rows point ≠ ENNReal.zero →
        reference (Set.singleton point) = ENNReal.one := by
  constructor
  · intro law point positive
    have mass := Enumerate.Listed.pointWeight_singleton result rows point
    apply law.unit_atom_of_eq_mass (result.singleton_measurable point) mass _ positive
    rw [mass]
    apply ENNReal.finite_of_le ((RuntimeTable.measure result.space rows).mono (Set.subset_univ _))
    rw [RuntimeTable.measure_univ]
    trivial
  · exact fun unit => (withDensity_pointWeight result reference rows unit).symm

end RePPL.Inference.Exact.Blocks.SupportedDensity

namespace RePPL.Inference.Exact.Blocks.SupportedDensity

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Presentation Exact.Plan Exact.Requests Exact.Encoded Exact.Enumerate Exact.Enumerate.Listed Exact.Enumerate Probability.Measure Probability.Real

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment}

noncomputable def tableSupportedDensity
    (certificate : TableBlock.TableCertificate environment result block encoding
      (Discrete.listIntegrals result result.total))
    (equality : Equality ty) (reference : Kernel parameters result.space)
    (unit : ∀ parameter point,
      certificate.sourceMeaning.kernel (encoding.encode parameter) (Set.singleton point) ≠
          ENNReal.zero → reference parameter (Set.singleton point) = ENNReal.one) :
    Encoded.ChurchDensityAnswer parameters environment result grade block reference encoding where
  exhibit :=
    (show TableBlock.TableCertificate environment result block encoding
      (equality.listDensities result).toIntegralForm
      from certificate).densityValue
  holds := by
    let castCertificate : TableBlock.TableCertificate environment result block encoding
        (equality.listDensities result).toIntegralForm := certificate
    refine law_view_of certificate.sourceMeaning
      ⟨fun parameter point =>
          ENNReal.finite (castCertificate.densityValue.eval (point, encoding.encode parameter)),
        ⟨?_, fun parameter => ?_⟩, fun _ _ => rfl⟩
    · exact ennreal_of_nnreal_measurable (MeasurableMap.comp
        castCertificate.densityValue.evidence.measurable
        (stepInput_measurable result encoding.encode encoding.measurable))
    · rw [Kernel.precomp_apply, certificate.tableLaw]
      have reads : (fun point =>
            ENNReal.finite (castCertificate.densityValue.eval (point, encoding.encode parameter))) =
          pointWeight (Surface.Derived.ListLaw.denoteDecode base _
            (certificate.table.eval (encoding.encode parameter))) := by
        funext point
        exact (castCertificate.densityCode_eval point _).trans
          (pointWeight_singleton result _ point).symm
      change RuntimeTable.measure result.space (Surface.Derived.ListLaw.denoteDecode base _
        (certificate.table.eval (encoding.encode parameter))) =
        (reference parameter).withDensity (fun point => ENNReal.finite
          (castCertificate.densityValue.eval (point, encoding.encode parameter)))
      rw [reads]
      apply (isDensity_pointWeight_iff result (reference parameter) _).2
      intro point nonzero
      apply unit parameter point
      rw [certificate.tableLaw]
      exact fun zero => nonzero ((pointWeight_singleton result _ point).trans zero)

theorem tableSupportedDensity_point
    (certificate : TableBlock.TableCertificate environment result block encoding
      (Discrete.listIntegrals result result.total))
    (equality : Equality ty) (reference : Kernel parameters result.space)
    (unit : ∀ parameter point,
      certificate.sourceMeaning.kernel (encoding.encode parameter) (Set.singleton point) ≠
          ENNReal.zero → reference parameter (Set.singleton point) = ENNReal.one)
    (parameter : α) (point : ty.denote base) :
    ENNReal.finite ((tableSupportedDensity certificate equality reference unit).exhibit.eval
        (point, encoding.encode parameter)) =
      certificate.sourceMeaning.kernel (encoding.encode parameter) (Set.singleton point) :=
  (TableBlock.TableCertificate.densityCode_eval (form := equality.listDensities result) certificate
      point (encoding.encode parameter)).trans
    (congrArg (fun measure : Measure result.space => measure (Set.singleton point))
      (certificate.tableLaw parameter).symm)

end RePPL.Inference.Exact.Blocks.SupportedDensity
