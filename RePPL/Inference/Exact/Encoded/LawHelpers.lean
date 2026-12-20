module

public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Ch.Meaning.Safe.Substitution
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Law

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Exact.Encoded (lawEncoding)

/-- The continuation's encoding: a value of the first step beside the
encoding's environment. -/
noncomputable def extendEncoding {context : Ctx} {X : Core.Law.QSpace} (current : Ty)
    (encode : Hom X (environment context)) :
    Hom (Space.product (space current) X) (environment (current :: context)) :=
  Space.productMap (Hom.identity (space current)) encode

section Helpers

variable {Γ : Ch.Syntax.Core.Ctx} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}

/-- The law a first-order law meaning reads as at an encoded parameter, on the
generated quasi-Borel carrier. -/
noncomputable abbrev atParameter
    (μ : Core.Law.LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))
    (parameter : α) : SFinite.Law (Ch.Meaning.Space.Types.atomic o) :=
  SFinite.map (Ch.Meaning.Space.Comparison.toAtomic o)
    (μ (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e (encode parameter)))

/-- The law encoding of `Encoding.extend` reaches every value beside the inner
encoding's environments: the value's atomic reading is its parameter. -/
@[trust_claim] theorem extend_covers {current : Ch.Syntax.Type.Ty}
    (currentType : Ch.Syntax.FirstOrder current) (encoding : Exact.Encoded.Encoding source e) :
    ∀ y, ∃ x, lawEncoding (Exact.Encoded.Encoding.extend currentType (inner := encoding)).measurable x =
      extendEncoding current (lawEncoding encoding.measurable) y :=
  fun y => ⟨(y.2, Ch.Meaning.Space.Comparison.toAtomic currentType y.1),
    Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic currentType y.1) rfl⟩

/-- The law encoding of `Encoding.extend` twice reaches every row and state
beside the inner encoding's environments. -/
@[trust_claim] theorem extend_covers₂ {state row : Ch.Syntax.Type.Ty}
    (stateType : Ch.Syntax.FirstOrder state) (rowType : Ch.Syntax.FirstOrder row)
    (encoding : Exact.Encoded.Encoding source e) :
    ∀ y, ∃ x, lawEncoding (Exact.Encoded.Encoding.extend rowType
        (inner := Exact.Encoded.Encoding.extend stateType (inner := encoding))).measurable x =
      extendEncoding row (extendEncoding state (lawEncoding encoding.measurable)) y :=
  fun y => ⟨((y.2.2, Ch.Meaning.Space.Comparison.toAtomic stateType y.2.1),
      Ch.Meaning.Space.Comparison.toAtomic rowType y.1),
    Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic rowType y.1)
      (Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic stateType y.2.1) rfl)⟩

/-- An exact sampler's code has its program's law at every encoded parameter:
the two first-order kernels agree there, and a first-order law is determined by
its measure. -/
@[trust_claim] theorem sampled_law {program : Ch.Syntax.Core.Code Γ .prob τ}
    (sampler : Exact.Plan.ChurchSampleAnswer source e o encode measurable program)
    (sourceSafe : Ch.Meaning.Safe program Measure.Set.univ)
    (samplerSafe : Ch.Meaning.Safe sampler.exhibit Measure.Set.univ) (parameter : α) :
    Ch.Meaning.Safe.Meaning.meaning sampler.exhibit samplerSafe
        (lawEncoding measurable parameter) =
      Ch.Meaning.Safe.Meaning.meaning program sourceSafe (lawEncoding measurable parameter) := by
  obtain ⟨programMeaning, _, ⟨same, _⟩, ⟨delivered, deliveredLaw⟩⟩ :=
    Exact.Plan.law_view sampler
  subst same
  have law := congrArg (fun kernel : Measure.Kernel source o.space => kernel parameter)
    deliveredLaw
  simp only [Measure.Kernel.precomp_apply] at law
  rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply] at law
  exact Ch.Meaning.FirstOrder.Values.lawMeasure_injective .prob o law

theorem weaken_covers {entry : Ch.Syntax.Type.Ty} (carrier : Ch.Syntax.FirstOrder entry)
    (inner : Exact.Encoded.Encoding source e) :
    ∀ y, ∃ x, lawEncoding inner.measurable x =
      Hom.comp (Ch.Meaning.Space.Renaming.renameEnvironment (Ch.Syntax.Binding.Renaming.weaken entry))
        (lawEncoding (Exact.Encoded.Encoding.extend carrier (inner := inner)).measurable) y :=
  fun y => ⟨y.1, (renameEnvironment_weaken (bound := entry)
    (lawEncoding (Exact.Encoded.Encoding.extend carrier (inner := inner)).measurable y)).symm⟩

/-- The law encoding of `Encoding.extend` twice, its two binders exchanged,
reaches what the exchanged encoding reaches. -/
@[trust_claim] theorem swap_covers {state row : Ch.Syntax.Type.Ty}
    (stateType : Ch.Syntax.FirstOrder state) (rowType : Ch.Syntax.FirstOrder row)
    (encoding : Exact.Encoded.Encoding source e) :
    ∀ y, ∃ x, lawEncoding (Exact.Encoded.Encoding.extend stateType
        (inner := Exact.Encoded.Encoding.extend rowType (inner := encoding))).measurable x =
      Hom.comp (Ch.Meaning.Space.Renaming.renameEnvironment Ch.Meaning.Space.Laws.swap)
        (lawEncoding (Exact.Encoded.Encoding.extend rowType
          (inner := Exact.Encoded.Encoding.extend stateType (inner := encoding))).measurable) y :=
  fun y => ⟨((y.1.1, y.2), y.1.2),
    (Ch.Meaning.Safe.Substitution.environment_ext _ _ fun boundVar =>
      (Ch.Meaning.Space.Traversal.lookup_assemble
          (fun boundVar => Ch.Meaning.Space.Types.lookup (Ch.Meaning.Space.Laws.swap boundVar))
          boundVar _).trans
        (Ch.Meaning.Space.Laws.swap_agreement _ _ _ boundVar)).symm⟩

end Helpers

end RePPL.Inference.Weighted.Law
