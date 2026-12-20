module

public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Core.Rules
public import RePPL.Ch.Meaning.FirstOrder.Measure
public import RePPL.Ch.Meaning.Safe.Rules
public import Probability.QuasiBorel.SFinite.Weight
public import Probability.QuasiBorel.SFinite.Strength
public import Probability.QuasiBorel.SFinite.Probability.Normalize
public import Probability.Measure.Disintegration.Reconstruction
public import Probability.Measure.Kernel.Product.AlmostEverywhere
public import Probability.Measure.Integral.Density.Zero
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Condition

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values

section LawContract

variable {Z X : Core.Law.QSpace}

/-- Reverse semiproduct of an observation reference law and a conditioned slice
morphism: draws `x` from `obsRef`, draws `z` from `slice x`, and returns
`(z, x)`. -/
@[trust_claim] noncomputable def reverseSemiproductLaw (obsRef : SFinite.Law X)
    (slice : Hom X (SFinite.object Z)) : SFinite.Law (Space.product Z X) :=
  SFinite.bind obsRef (Hom.comp (SFinite.costrength Z X) (Space.pair slice (Hom.identity X)))

/-- Semantic conditioning contract between a joint law on `Z × X`, an
observation reference law on `X`, and an unnormalized conditioned slice
`X → Measure Z`: integrating `slice x` against `obsRef` reconstructs `joint`. -/
@[trust_claim] def ConditionsLaw (joint : SFinite.Law (Space.product Z X))
    (obsRef : SFinite.Law X) (slice : Hom X (SFinite.object Z)) : Prop :=
  joint = reverseSemiproductLaw obsRef slice

/-- Projecting `costrength (law, x)` onto its second coordinate yields the
point mass at `x` scaled by the total mass of `law`. -/
@[trust_claim] theorem map_second_costrength (law : SFinite.Law Z) (x : X.Carrier) :
    SFinite.map (Space.second Z X) (SFinite.costrength Z X (law, x)) =
      SFinite.weightedPoint X (SFinite.mass Z law, x) := by
  apply SFinite.Law.ext
  rw [SFinite.map_val, SFinite.costrength_val, Measure.map_comp, SFinite.weightedPoint_val]
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ @measurable, Measure.smul_apply_measurable _ _ @measurable]
  classical
  by_cases member : region x
  · have pre : Set.preimage (fun _ : Z.Carrier => x) region = Set.univ := by
      apply Set.ext
      intro _
      exact ⟨fun _ => trivial, fun _ => member⟩
    change law.val (Set.preimage (fun _ : Z.Carrier => x) region) = _
    rw [pre, Measure.dirac_apply_of_mem _ _ @measurable member, ENNReal.mul_one]
    rfl
  · have pre : Set.preimage (fun _ : Z.Carrier => x) region = Set.empty := by
      apply Set.ext
      intro _
      exact ⟨fun h => False.elim (member h), False.elim⟩
    change law.val (Set.preimage (fun _ : Z.Carrier => x) region) = _
    rw [pre, law.val.empty_apply, Measure.dirac_apply_of_not_mem _ _ @measurable member,
      ENNReal.mul_zero]

/-- The observation marginal of a reverse semiproduct is the observation
reference reweighted by the slice total mass (the evidence). -/
@[trust_claim] theorem map_second_reverseSemiproductLaw (obsRef : SFinite.Law X)
    (slice : Hom X (SFinite.object Z)) :
    SFinite.map (Space.second Z X) (reverseSemiproductLaw obsRef slice) =
      SFinite.weight (Hom.comp (SFinite.mass Z) slice) obsRef := by
  unfold reverseSemiproductLaw
  rw [SFinite.map_bind, SFinite.weight_apply]
  apply congrArg (SFinite.bind obsRef)
  apply Hom.ext
  intro x
  exact map_second_costrength (slice x) x

/-- Under `ConditionsLaw joint obsRef slice`, the observation marginal equals
`obsRef` reweighted by the slice total mass `x ↦ mass(slice x)`. -/
@[trust_claim] theorem ConditionsLaw.secondMarginal_eq
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice) :
    SFinite.map (Space.second Z X) joint =
      SFinite.weight (Hom.comp (SFinite.mass Z) slice) obsRef := by
  rw [cond, map_second_reverseSemiproductLaw]

/-- Measure-level density form of `ConditionsLaw.secondMarginal_eq`: the
observation marginal has `x ↦ (slice x).val Set.univ` as its density against
`obsRef`. -/
@[trust_claim] theorem ConditionsLaw.secondMarginal_val
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice) :
    (SFinite.map (Space.second Z X) joint).val =
      obsRef.val.withDensity (fun x => (slice x).val Set.univ) := by
  rw [cond.secondMarginal_eq, SFinite.weight_val]
  rfl

/-- Under a finite-mass joint law, the slice mass is finite `obsRef`-almost
everywhere. -/
@[trust_claim] theorem ConditionsLaw.obsRef_ae_mass_finite
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointFinite : Measure.IsFinite joint.val) :
    obsRef.val.AE (fun x => ENNReal.Finite (SFinite.mass Z (slice x))) := by
  let infSet : Set X.Carrier := SFinite.infiniteMass slice
  have infMeas : X.toMeasurable.Measurable infSet := SFinite.infiniteMass_measurable slice
  have integralFinite : ENNReal.Finite (lintegral obsRef.val (fun x => (slice x).val Set.univ)) := by
    have margEq := congrArg (fun m : Measure X.toMeasurable => m Set.univ) cond.secondMarginal_val
    have univMeas : X.toMeasurable.Measurable Set.univ := X.toMeasurable.univ
    rw [SFinite.map_val, Measure.map_apply _ _ _ @univMeas, Set.preimage_univ,
      Measure.withDensity_apply _ _ @univMeas, Measure.restrict_univ] at margEq
    rw [← margEq]
    exact jointFinite.univ_finite
  have nullInf : obsRef.val infSet = ENNReal.zero := by
    apply Classical.byContradiction
    intro nonzero
    have lower : ENNReal.le (ENNReal.mul ENNReal.top (obsRef.val infSet))
        (lintegral obsRef.val (fun x => (slice x).val Set.univ)) := by
      have indLe : ∀ x, ENNReal.le (ennrealIndicator infSet (fun _ => ENNReal.top) x)
          ((slice x).val Set.univ) := by
        intro x
        classical
        by_cases mem : infSet x
        · rw [ennrealIndicator_of_mem mem]
          have eqTop : (slice x).val Set.univ = ENNReal.top := mem
          rw [eqTop]
          exact ENNReal.le_refl ENNReal.top
        · rw [ennrealIndicator_of_not_mem mem]
          exact ENNReal.zero_le _
      have mono := lintegral_mono obsRef.val indLe
      rw [lintegral_indicator obsRef.val infSet infMeas, lintegral_const,
        Measure.restrict_apply_univ] at mono
      exact mono
    rw [ENNReal.top_mul_of_ne_zero nonzero] at lower
    have isTop : lintegral obsRef.val (fun x => (slice x).val Set.univ) = ENNReal.top :=
      ENNReal.le_antisymm (ENNReal.le_top _) lower
    rw [isTop] at integralFinite
    exact integralFinite
  refine Measure.NullSet.mono (show obsRef.val.NullSet infSet from nullInf) ?_
  intro x notFinite
  change (slice x).val Set.univ = ENNReal.top
  exact Classical.byContradiction fun neTop => notFinite (ENNReal.finite_iff_ne_top.mpr neTop)

/-- Under a finite-mass joint law, the slice mass is nonzero almost everywhere
under the observation marginal `P_X`. -/
@[trust_claim] theorem ConditionsLaw.ae_mass_ne_zero
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice) :
    (SFinite.map (Space.second Z X) joint).val.AE
      (fun x => SFinite.mass Z (slice x) ≠ ENNReal.zero) := by
  let zeroSet : Set X.Carrier := SFinite.zeroMass slice
  have zeroMeas : X.toMeasurable.Measurable zeroSet := SFinite.zeroMass_measurable slice
  have nullZero : (SFinite.map (Space.second Z X) joint).val zeroSet = ENNReal.zero := by
    rw [cond.secondMarginal_val, Measure.withDensity_apply _ _ @zeroMeas,
      ← lintegral_indicator _ _ @zeroMeas]
    have zeroFn : ennrealIndicator zeroSet (fun x => (slice x).val Set.univ) =
        fun _ => ENNReal.zero := by
      funext x
      classical
      by_cases mem : zeroSet x
      · rw [ennrealIndicator_of_mem mem]
        exact mem
      · exact ennrealIndicator_of_not_mem mem
    rw [zeroFn, lintegral_zero]
  refine Measure.NullSet.mono (show (SFinite.map (Space.second Z X) joint).val.NullSet zeroSet
      from nullZero) ?_
  intro x notNeZero
  exact Classical.not_not.mp notNeZero

/-- Under a finite-mass joint law, the slice mass is finite almost everywhere
under the observation marginal `P_X`. -/
@[trust_claim] theorem ConditionsLaw.ae_mass_finite
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointFinite : Measure.IsFinite joint.val) :
    (SFinite.map (Space.second Z X) joint).val.AE
      (fun x => ENNReal.Finite (SFinite.mass Z (slice x))) := by
  have ac : Measure.AbsolutelyContinuous (SFinite.map (Space.second Z X) joint).val obsRef.val := by
    rw [cond.secondMarginal_val]
    exact Measure.absolutelyContinuous_withDensity obsRef.val _
  exact Measure.AbsolutelyContinuous.ae ac (cond.obsRef_ae_mass_finite jointFinite)

/-- Under a probability (or finite) joint law, the conditioned slice has finite,
strictly positive total mass (`0 < mass(M(x)) < ∞`, i.e., `IsNormalizable`)
almost everywhere under the observation marginal `P_X`. -/
@[trust_claim] theorem ConditionsLaw.ae_normalizable
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointFinite : Measure.IsFinite joint.val) :
    (SFinite.map (Space.second Z X) joint).val.AE
      (fun x => Measure.IsNormalizable (slice x).val) :=
  ((cond.ae_mass_finite jointFinite).and cond.ae_mass_ne_zero).mono fun _ h =>
    ⟨⟨h.1⟩, h.2⟩

/-- Sub-probability normalized slice morphism: equals `Measure.normalize` on
normalizable fibers and the zero law elsewhere, requiring no fallback point. -/
@[trust_claim] noncomputable def normalizedSubKernel
    (slice : Hom X (SFinite.object Z)) : Hom X (SFinite.object Z) :=
  Hom.cases (SFinite.normalizable_measurable slice)
    (Hom.comp (SFinite.ofProbabilityHom Z) (SFinite.normalizedPart slice))
    (Hom.constant _ _ (SFinite.zero Z))

/-- On every normalizable fiber, `normalizedSubKernel` equals
`Measure.normalize`. -/
@[trust_claim] theorem normalizedSubKernel_of_normalizable
    (slice : Hom X (SFinite.object Z)) (x : X.Carrier)
    (ready : Measure.IsNormalizable (slice x).val) :
    (normalizedSubKernel slice x).val = Measure.normalize (slice x).val ready := by
  have mem := (SFinite.normalizable_iff slice x).mpr ready
  let insidePt : (X.subtype (SFinite.normalizable slice)).Carrier := ⟨x, mem⟩
  have inside := Hom.cases_inside (SFinite.normalizable_measurable slice)
    (Hom.comp (SFinite.ofProbabilityHom Z) (SFinite.normalizedPart slice))
    (Hom.constant _ _ (SFinite.zero Z)) x mem
  change (normalizedSubKernel slice x).val = _
  unfold normalizedSubKernel
  rw [inside]
  change (SFinite.normalizedPart slice insidePt).val.val = _
  exact SFinite.normalize_val _ _ insidePt

/-- Off the normalizable fibers, `normalizedSubKernel` returns the zero law. -/
@[trust_claim] theorem normalizedSubKernel_of_not_normalizable
    (slice : Hom X (SFinite.object Z)) (x : X.Carrier)
    (notReady : ¬Measure.IsNormalizable (slice x).val) :
    normalizedSubKernel slice x = SFinite.zero Z := by
  have notMem : ¬SFinite.normalizable slice x := fun mem =>
    notReady ((SFinite.normalizable_iff slice x).mp mem)
  exact Hom.cases_outside (SFinite.normalizable_measurable slice)
    (Hom.comp (SFinite.ofProbabilityHom Z) (SFinite.normalizedPart slice))
    (Hom.constant _ _ (SFinite.zero Z)) x notMem

/-- Every fiber of `normalizedSubKernel` has total mass at most one. -/
@[trust_claim] theorem normalizedSubKernel_univ_le_one
    (slice : Hom X (SFinite.object Z)) (x : X.Carrier) :
    ENNReal.le ((normalizedSubKernel slice x).val Set.univ) ENNReal.one := by
  classical
  by_cases ready : Measure.IsNormalizable (slice x).val
  · rw [normalizedSubKernel_of_normalizable slice x ready,
      (Measure.normalize_isProbability _ ready).univ_eq_one]
    exact ENNReal.le_refl ENNReal.one
  · rw [normalizedSubKernel_of_not_normalizable slice x ready, SFinite.zero_val, Measure.zero_apply]
    exact ENNReal.zero_le ENNReal.one

/-- Everywhere-probability normalized slice morphism: equals `Measure.normalize`
on normalizable fibers and the Dirac law at `fallback` elsewhere. -/
@[trust_claim] noncomputable def normalizedProbabilityKernel
    (slice : Hom X (SFinite.object Z)) (fallback : Z.Carrier) :
    Hom X (Probability.object Z) :=
  Hom.cases (SFinite.normalizable_measurable slice)
    (SFinite.normalizedPart slice)
    (Hom.constant _ _ (Probability.pure Z fallback))

/-- On every normalizable fiber, `normalizedProbabilityKernel` equals
`Measure.normalize`. -/
@[trust_claim] theorem normalizedProbabilityKernel_of_normalizable
    (slice : Hom X (SFinite.object Z)) (fallback : Z.Carrier) (x : X.Carrier)
    (ready : Measure.IsNormalizable (slice x).val) :
    (normalizedProbabilityKernel slice fallback x).val.val =
      Measure.normalize (slice x).val ready := by
  have mem := (SFinite.normalizable_iff slice x).mpr ready
  let insidePt : (X.subtype (SFinite.normalizable slice)).Carrier := ⟨x, mem⟩
  have inside := Hom.cases_inside (SFinite.normalizable_measurable slice)
    (SFinite.normalizedPart slice)
    (Hom.constant _ _ (Probability.pure Z fallback)) x mem
  change (normalizedProbabilityKernel slice fallback x).val.val = _
  unfold normalizedProbabilityKernel
  rw [inside]
  exact SFinite.normalize_val _ _ insidePt

/-- Every fiber of `normalizedProbabilityKernel` is a probability measure. -/
@[trust_claim] theorem normalizedProbabilityKernel_isProbability
    (slice : Hom X (SFinite.object Z)) (fallback : Z.Carrier) (x : X.Carrier) :
    Measure.IsProbability (normalizedProbabilityKernel slice fallback x).val.val :=
  (normalizedProbabilityKernel slice fallback x).val.property

/-- Scaling a slice by its mass after normalization recovers the slice at every
finite-mass point (including zero-mass points). -/
private theorem scale_mass_normalized_eq (slice : Hom X (SFinite.object Z))
    (norm : Hom X (SFinite.object Z))
    (onNorm : ∀ x (ready : Measure.IsNormalizable (slice x).val),
      (norm x).val = Measure.normalize (slice x).val ready)
    (x : X.Carrier) (fin : ENNReal.Finite (SFinite.mass Z (slice x))) :
    SFinite.scale Z (SFinite.mass Z (slice x), norm x) = slice x := by
  classical
  by_cases zero : SFinite.mass Z (slice x) = ENNReal.zero
  · apply SFinite.Law.ext
    rw [SFinite.scale_val, zero, Measure.zero_smul]
    apply Measure.ext
    intro region _
    rw [Measure.zero_apply]
    have leZero := (slice x).val.mono (show Set.Subset region Set.univ from fun _ _ => trivial)
    exact (ENNReal.eq_zero_of_le_zero (zero ▸ leZero)).symm
  · have ready : Measure.IsNormalizable (slice x).val := ⟨⟨fin⟩, zero⟩
    apply SFinite.Law.ext
    rw [SFinite.scale_val, onNorm x ready]
    exact Measure.smul_normalize (slice x).val ready

/-- Scaling `costrength (law, x)` equals `costrength (scale (w, law), x)`. -/
private theorem scale_costrength (w : ENNReal) (law : SFinite.Law Z) (x : X.Carrier) :
    SFinite.scale (Space.product Z X) (w, SFinite.costrength Z X (law, x)) =
      SFinite.costrength Z X (SFinite.scale Z (w, law), x) := by
  apply SFinite.Law.ext
  rw [SFinite.scale_val, SFinite.costrength_val, SFinite.costrength_val, SFinite.scale_val,
    Measure.map_smul]

/-- Normalizing a conditioned slice (using any measurable normalized version
agreeing with `Measure.normalize` on normalizable fibers) yields an exact
conditional disintegration of `joint` along its observation marginal. -/
@[trust_claim] theorem ConditionsLaw.disintegrates_of_normalized
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointFinite : Measure.IsFinite joint.val)
    (norm : Hom X (SFinite.object Z))
    (onNorm : ∀ x (ready : Measure.IsNormalizable (slice x).val),
      (norm x).val = Measure.normalize (slice x).val ready) :
    reverseSemiproductLaw (SFinite.map (Space.second Z X) joint) norm = joint := by
  rw [cond.secondMarginal_eq]
  unfold reverseSemiproductLaw
  rw [SFinite.bind_weight]
  rw [cond]
  unfold reverseSemiproductLaw
  apply SFinite.Law.ext
  rw [SFinite.bind_val, SFinite.bind_val]
  apply Measure.ext
  intro region measurable
  rw [Measure.bind_apply _ _ @measurable, Measure.bind_apply _ _ @measurable]
  apply lintegral_congr_ae
  refine (cond.obsRef_ae_mass_finite jointFinite).mono fun x fin => ?_
  change (SFinite.scale (Space.product Z X)
      (SFinite.mass Z (slice x), SFinite.costrength Z X (norm x, x))).val region =
    (SFinite.costrength Z X (slice x, x)).val region
  rw [scale_costrength, scale_mass_normalized_eq slice norm onNorm x fin]

/-- Exact QBS disintegration via `normalizedSubKernel` (no fallback point
needed). -/
@[trust_claim] theorem ConditionsLaw.disintegrates_subKernel
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointFinite : Measure.IsFinite joint.val) :
    reverseSemiproductLaw (SFinite.map (Space.second Z X) joint) (normalizedSubKernel slice) =
      joint :=
  cond.disintegrates_of_normalized jointFinite (normalizedSubKernel slice)
    (normalizedSubKernel_of_normalizable slice)

/-- Exact QBS disintegration via `normalizedProbabilityKernel`, giving an
everywhere-probability conditional kernel. -/
@[trust_claim] theorem ConditionsLaw.disintegrates_probabilityKernel
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointFinite : Measure.IsFinite joint.val) (fallback : Z.Carrier) :
    reverseSemiproductLaw (SFinite.map (Space.second Z X) joint)
        (Hom.comp (SFinite.ofProbabilityHom Z) (normalizedProbabilityKernel slice fallback)) =
      joint :=
  cond.disintegrates_of_normalized jointFinite
    (Hom.comp (SFinite.ofProbabilityHom Z) (normalizedProbabilityKernel slice fallback))
    (normalizedProbabilityKernel_of_normalizable slice fallback)

/-- Every probability joint satisfying `ConditionsLaw` admits an
everywhere-probability QBS conditional disintegration agreeing with
`Measure.normalize` on every normalizable fiber. -/
@[trust_claim] theorem ConditionsLaw.exists_probabilityDisintegration
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (jointProb : Measure.IsProbability joint.val) :
    ∃ condKernel : Hom X (Probability.object Z),
      (∀ x (ready : Measure.IsNormalizable (slice x).val),
          (condKernel x).val.val = Measure.normalize (slice x).val ready) ∧
        reverseSemiproductLaw (SFinite.map (Space.second Z X) joint)
            (Hom.comp (SFinite.ofProbabilityHom Z) condKernel) = joint := by
  obtain ⟨⟨z₀, _⟩⟩ := jointProb.nonempty
  exact ⟨normalizedProbabilityKernel slice z₀,
    normalizedProbabilityKernel_of_normalizable slice z₀,
    cond.disintegrates_probabilityKernel jointProb.to_finite z₀⟩

end LawContract

section RequestDef

variable {Param Param' : Core.Law.QSpace} {context : Ctx} {Z X : Ty}

/-- Conditioning request at the QBS law: given a generative joint program
returning `Z × X` and an observation reference family on `X`, delivers an
executable conditioned slice `M : (X :: context) ⊢ Measure Z` whose reverse
semiproduct with `obsRef` equals the joint law at every encoded parameter. -/
noncomputable abbrev conditionsAt (encode : Hom Param (environment context)) (Z X : Ty)
    (obsRef : Param.Carrier → SFinite.Law (space X)) :
    Core.Request (Core.Law.LawFamily (environment context) (space (.product Z X))) :=
  Core.Request.request (Exact.Law.lawInterfaceAt (X :: context) .sfin Z)
    fun joint slice =>
      ∀ p, ConditionsLaw (joint (encode p)) (obsRef p) (Exact.Law.sectionLaw slice (encode p))

request_facts {
  key := ``conditionsAt
  category := some .exact }

/-- Completed conditioning `Answer` relating a generative joint program `joint`
and observation reference `obsRef` to an executable conditioned slice exhibit
`M : Code (X :: context) .sfin Z`. -/
abbrev ConditionsAnswer {Param : Core.Law.QSpace} {context : Ctx} {grade : Grade} {Z X : Ty}
    (joint : Code context grade (.product Z X))
    (obsRef : Param.Carrier → SFinite.Law (space X))
    (encoding : Exact.Encoded.LawEncoding Param context) :=
  Core.Law.LawAnswer (conditionsAt encoding.encode Z X obsRef) joint

request_reading {
  key := ``conditionsAt
  answer := ``ConditionsAnswer
  constant := ``ConditionsAnswer
  programs := #[`joint]
  explanation := "Unnormalized conditioned slice whose reverse semiproduct with the observation reference reconstructs the generative joint model at every parameter."
  reading := {
    noun := "an unnormalized conditioned slice of `{program}`"
    run := "given observed data `x`, it runs the model conditioned on `x` with likelihood scores whose total mass is the evidence"
    returns := "an unnormalized measure over latent values given an observation `x`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a joint distribution over \
      latent and observed pairs `(z, x)`. Integrating `{answer}` against the observation \
      reference reconstructs that exact joint law, so normalizing `{answer}` at an observation \
      `x` yields the Bayesian posterior and its total mass is the marginal likelihood." } }

/-- The delivered conditioned slice program `M : (X :: context) ⊢ Measure Z`. -/
abbrev ConditionsAnswer.conditioned {Param : Core.Law.QSpace} {context : Ctx} {grade : Grade}
    {Z X : Ty} {joint : Code context grade (.product Z X)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {encoding : Exact.Encoded.LawEncoding Param context}
    (answer : ConditionsAnswer joint obsRef encoding) : Code (X :: context) .sfin Z :=
  answer.exhibit

/-- The delivered conditioned slice is semantically safe everywhere. -/
@[trust_claim] theorem ConditionsAnswer.sliceSafe {encode : Hom Param (environment context)}
    {obsRef : Param.Carrier → SFinite.Law (space X)} {grade : Grade}
    {joint : Code context grade (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) :
    Safe answer.exhibit Set.univ := by
  obtain ⟨safe, _⟩ := answer.realization
  exact safe

/-- At every encoded parameter, the joint target satisfies `ConditionsLaw` with
the answer's slice witness. -/
@[trust_claim] theorem ConditionsAnswer.target_eq {encode : Hom Param (environment context)}
    {obsRef : Param.Carrier → SFinite.Law (space X)} {grade : Grade}
    {joint : Code context grade (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) (p : Param.Carrier) :
    ConditionsLaw (answer.target (encode p)) (obsRef p)
      (Exact.Law.sectionLaw answer.witness (encode p)) :=
  answer.satisfaction p

/-- A conditioning answer against one observation reference answers against any
pointwise equal observation reference. -/
@[macro_inline, trust_claim] def ConditionsAnswer.congrRef {encode : Hom Param (environment context)}
    {obsRef other : Param.Carrier → SFinite.Law (space X)} {grade : Grade}
    {joint : Code context grade (.product Z X)}
    (same : ∀ p, obsRef p = other p)
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) :
    Core.Law.LawAnswer (conditionsAt encode Z X other) joint where
  exhibit := answer.exhibit
  holds := ⟨answer.target, answer.witness, answer.denotation,
    fun p => by
      have sat := answer.satisfaction p
      rw [same p] at sat
      exact sat,
    answer.realization⟩

/-- Reindex a conditioning answer along any parameter map factoring through its
encoding. -/
@[macro_inline, trust_claim] def ConditionsAnswer.reindex (along : Hom Param' Param)
    {encode : Hom Param (environment context)} {encode' : Hom Param' (environment context)}
    (same : ∀ q, encode (along q) = encode' q)
    {obsRef : Param.Carrier → SFinite.Law (space X)} {grade : Grade}
    {joint : Code context grade (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) :
    Core.Law.LawAnswer (conditionsAt encode' Z X fun q => obsRef (along q)) joint where
  exhibit := answer.exhibit
  holds := ⟨answer.target, answer.witness, answer.denotation,
    fun q => by
      have sat := answer.satisfaction (along q)
      rw [same q] at sat
      exact sat,
    answer.realization⟩

/-- For a probability joint program, the conditioned slice has finite, strictly
positive total mass almost everywhere under the observation marginal at every
encoded parameter. -/
@[trust_claim] theorem ConditionsAnswer.ae_normalizable {encode : Hom Param (environment context)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context .prob (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) (p : Param.Carrier) :
    (SFinite.map (Space.second (space Z) (space X)) (answer.target (encode p))).val.AE
      (fun x => Measure.IsNormalizable (Exact.Law.sectionLaw answer.witness (encode p) x).val) := by
  obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
  have prob : Measure.IsProbability (answer.target (encode p)).val := by
    rw [denotes]
    exact SFinite.ofProbability_probability _
  exact (answer.satisfaction p).ae_normalizable prob.to_finite

/-- For a probability joint program, normalizing the conditioned slice via
`normalizedSubKernel` yields an exact QBS disintegration of the joint law along
its observation marginal at every encoded parameter. -/
@[trust_claim] theorem ConditionsAnswer.disintegrates_subKernel
    {encode : Hom Param (environment context)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context .prob (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) (p : Param.Carrier) :
    reverseSemiproductLaw
        (SFinite.map (Space.second (space Z) (space X)) (answer.target (encode p)))
        (normalizedSubKernel (Exact.Law.sectionLaw answer.witness (encode p))) =
      answer.target (encode p) := by
  obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
  have prob : Measure.IsProbability (answer.target (encode p)).val := by
    rw [denotes]
    exact SFinite.ofProbability_probability _
  exact (answer.satisfaction p).disintegrates_subKernel prob.to_finite

/-- For a probability joint program, normalizing the conditioned slice with any
fallback point yields an everywhere-probability QBS disintegration of the joint
law along its observation marginal at every encoded parameter. -/
@[trust_claim] theorem ConditionsAnswer.disintegrates_probabilityKernel
    {encode : Hom Param (environment context)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context .prob (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) (p : Param.Carrier)
    (fallback : (space Z).Carrier) :
    reverseSemiproductLaw
        (SFinite.map (Space.second (space Z) (space X)) (answer.target (encode p)))
        (Hom.comp (SFinite.ofProbabilityHom (space Z))
          (normalizedProbabilityKernel (Exact.Law.sectionLaw answer.witness (encode p)) fallback)) =
      answer.target (encode p) := by
  obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
  have prob : Measure.IsProbability (answer.target (encode p)).val := by
    rw [denotes]
    exact SFinite.ofProbability_probability _
  exact (answer.satisfaction p).disintegrates_probabilityKernel prob.to_finite fallback

end RequestDef

section KernelContract

/-- First-order kernel-level conditioning contract: at every parameter `a`, the
joint measure equals the reverse semiproduct of `obsRef a` and the fiber slice
`x ↦ slice (a, x)`. -/
@[trust_claim] def ConditionsKernel {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    (joint : Kernel source (Measure.Space.product latent obs))
    (obsRef : Kernel source obs)
    (slice : Kernel (Measure.Space.product source obs) latent)
    (sliceFinite : Kernel.IsSFinite slice) : Prop :=
  ∀ a, joint a =
    Measure.reverseSemiproduct (obsRef a)
      (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a))
      (sliceFinite.precomp _ (Kernel.pair_left_measurable a))

/-- Under `ConditionsKernel`, the second marginal of `joint a` equals `obsRef a`
reweighted by the fiber mass `x ↦ slice (a, x) Set.univ`. -/
@[trust_claim] theorem ConditionsKernel.secondMarginal_eq {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    {joint : Kernel source (Measure.Space.product latent obs)}
    {obsRef : Kernel source obs}
    {slice : Kernel (Measure.Space.product source obs) latent}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : ConditionsKernel joint obsRef slice sliceFinite) (a : α) :
    Measure.secondMarginal (joint a) =
      (obsRef a).withDensity (fun x => slice (a, x) Set.univ) := by
  apply Measure.ext
  intro region measurable
  rw [Measure.secondMarginal_apply _ measurable, cond a,
    Measure.reverseSemiproduct_apply _ _ _ (Measure.Space.second_measurable latent obs measurable),
    Measure.withDensity_apply _ _ measurable, ← lintegral_indicator _ _ measurable]
  apply lintegral_congr
  intro x
  classical
  by_cases mem : region x
  · have pre : Set.preimage (fun z : β => (z, x)) (Set.preimage Prod.snd region) = Set.univ := by
      apply Set.ext
      intro _
      exact ⟨fun _ => trivial, fun _ => mem⟩
    rw [Kernel.precomp_apply, pre, ennrealIndicator_of_mem mem]
  · have pre : Set.preimage (fun z : β => (z, x)) (Set.preimage Prod.snd region) = Set.empty := by
      apply Set.ext
      intro _
      exact ⟨fun h => False.elim (mem h), False.elim⟩
    rw [Kernel.precomp_apply, pre, (slice (a, x)).empty_apply, ennrealIndicator_of_not_mem mem]

/-- Under `ConditionsKernel` for a finite-mass joint fiber `joint a`, the slice
mass is finite `obsRef a`-almost everywhere. -/
@[trust_claim] theorem ConditionsKernel.obsRef_ae_mass_finite {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    {joint : Kernel source (Measure.Space.product latent obs)}
    {obsRef : Kernel source obs}
    {slice : Kernel (Measure.Space.product source obs) latent}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : ConditionsKernel joint obsRef slice sliceFinite) (a : α)
    (jointFinite : Measure.IsFinite (joint a)) :
    (obsRef a).AE (fun x => ENNReal.Finite (slice (a, x) Set.univ)) := by
  have massMeas : ENNRealMeasurable obs (fun x => slice (a, x) Set.univ) :=
    (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)).measurable latent.univ
  let infSet : Set γ := fun x => slice (a, x) Set.univ = ENNReal.top
  have infMeas : obs.Measurable infSet :=
    massMeas.eq_set (ENNRealMeasurable.constant obs ENNReal.top)
  have integralFinite : ENNReal.Finite (lintegral (obsRef a) (fun x => slice (a, x) Set.univ)) := by
    have margEq := congrArg (fun m : Measure obs => m Set.univ) (cond.secondMarginal_eq a)
    rw [Measure.secondMarginal_apply _ obs.univ, Set.preimage_univ,
      Measure.withDensity_apply _ _ obs.univ, Measure.restrict_univ] at margEq
    rw [← margEq]
    exact jointFinite.univ_finite
  have nullInf : obsRef a infSet = ENNReal.zero := by
    apply Classical.byContradiction
    intro nonzero
    have lower : ENNReal.le (ENNReal.mul ENNReal.top (obsRef a infSet))
        (lintegral (obsRef a) (fun x => slice (a, x) Set.univ)) := by
      have indLe : ∀ x, ENNReal.le (ennrealIndicator infSet (fun _ => ENNReal.top) x)
          (slice (a, x) Set.univ) := by
        intro x
        classical
        by_cases mem : infSet x
        · rw [ennrealIndicator_of_mem mem]
          have eqTop : slice (a, x) Set.univ = ENNReal.top := mem
          rw [eqTop]
          exact ENNReal.le_refl ENNReal.top
        · rw [ennrealIndicator_of_not_mem mem]
          exact ENNReal.zero_le _
      have mono := lintegral_mono (obsRef a) indLe
      rw [lintegral_indicator (obsRef a) infSet infMeas, lintegral_const,
        Measure.restrict_apply_univ] at mono
      exact mono
    rw [ENNReal.top_mul_of_ne_zero nonzero] at lower
    have isTop : lintegral (obsRef a) (fun x => slice (a, x) Set.univ) = ENNReal.top :=
      ENNReal.le_antisymm (ENNReal.le_top _) lower
    rw [isTop] at integralFinite
    exact integralFinite
  refine Measure.NullSet.mono (show (obsRef a).NullSet infSet from nullInf) ?_
  intro x notFinite
  exact Classical.byContradiction fun neTop => notFinite (ENNReal.finite_iff_ne_top.mpr neTop)

/-- Under `ConditionsKernel` for a finite-mass joint fiber `joint a`, the slice
`slice (a, x)` is normalizable (`0 < mass < ∞`) almost everywhere under the
observation marginal `secondMarginal (joint a)`. -/
@[trust_claim] theorem ConditionsKernel.ae_normalizable {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    {joint : Kernel source (Measure.Space.product latent obs)}
    {obsRef : Kernel source obs}
    {slice : Kernel (Measure.Space.product source obs) latent}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : ConditionsKernel joint obsRef slice sliceFinite) (a : α)
    (jointFinite : Measure.IsFinite (joint a)) :
    (Measure.secondMarginal (joint a)).AE (fun x => Measure.IsNormalizable (slice (a, x))) := by
  have massMeas : ENNRealMeasurable obs (fun x => slice (a, x) Set.univ) :=
    (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)).measurable latent.univ
  have ac : Measure.AbsolutelyContinuous (Measure.secondMarginal (joint a)) (obsRef a) := by
    rw [cond.secondMarginal_eq a]
    exact Measure.absolutelyContinuous_withDensity (obsRef a) _
  have aeFin := Measure.AbsolutelyContinuous.ae ac (cond.obsRef_ae_mass_finite a jointFinite)
  let zeroSet : Set γ := fun x => slice (a, x) Set.univ = ENNReal.zero
  have zeroMeas : obs.Measurable zeroSet :=
    massMeas.eq_set (ENNRealMeasurable.constant obs ENNReal.zero)
  have nullZero : Measure.secondMarginal (joint a) zeroSet = ENNReal.zero := by
    rw [cond.secondMarginal_eq a, Measure.withDensity_apply _ _ zeroMeas,
      ← lintegral_indicator _ _ zeroMeas]
    have zeroFn : ennrealIndicator zeroSet (fun x => slice (a, x) Set.univ) =
        fun _ => ENNReal.zero := by
      funext x
      classical
      by_cases mem : zeroSet x
      · rw [ennrealIndicator_of_mem mem]
        exact mem
      · exact ennrealIndicator_of_not_mem mem
    rw [zeroFn, lintegral_zero]
  have aeNonzero : (Measure.secondMarginal (joint a)).AE
      (fun x => slice (a, x) Set.univ ≠ ENNReal.zero) :=
    Measure.NullSet.mono (show (Measure.secondMarginal (joint a)).NullSet zeroSet from nullZero)
      fun _ h => Classical.not_not.mp h
  exact (aeFin.and aeNonzero).mono fun _ h => ⟨⟨h.1⟩, h.2⟩

/-- Measurable normalized conditional kernel for a slice kernel at fixed
parameter `a`, falling back to `dirac fallback` off the normalizable set. -/
@[trust_claim] noncomputable def kernelNormalizedAt {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    (slice : Kernel (Measure.Space.product source obs) latent) (a : α) (fallback : β) :
    Kernel obs latent :=
  let fiber : Kernel obs latent := slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)
  let massMeas : ENNRealMeasurable obs (fun x => fiber x Set.univ) := fiber.measurable latent.univ
  let normSet : Set γ := fun x => Measure.IsNormalizable (fiber x)
  have normMeas : obs.Measurable normSet := by
    have eqSet : normSet = Set.inter
        (Set.complement fun x => fiber x Set.univ = ENNReal.top)
        (Set.complement fun x => fiber x Set.univ = ENNReal.zero) := by
      funext x
      apply propext
      constructor
      · intro h
        exact ⟨ENNReal.finite_iff_ne_top.mp h.finite.univ_finite, h.nonzero⟩
      · intro h
        exact ⟨⟨ENNReal.finite_iff_ne_top.mpr h.1⟩, h.2⟩
    rw [eqSet]
    exact obs.inter
      (obs.complement (massMeas.eq_set (ENNRealMeasurable.constant obs ENNReal.top)))
      (obs.complement (massMeas.eq_set (ENNRealMeasurable.constant obs ENNReal.zero)))
  let rescaled : Kernel obs latent :=
    { toFun := fun x => Measure.smul (ENNReal.densityRatio ENNReal.one (fiber x Set.univ)) (fiber x)
      measurable := fun {region} regionMeas => by
        have step : (fun x => Measure.smul (ENNReal.densityRatio ENNReal.one (fiber x Set.univ))
            (fiber x) region) = fun x =>
            ENNReal.mul (ENNReal.densityRatio ENNReal.one (fiber x Set.univ)) (fiber x region) := by
          funext x
          exact Measure.smul_apply_measurable _ _ regionMeas
        rw [step]
        exact (ENNRealMeasurable.densityRatio (ENNRealMeasurable.constant obs ENNReal.one)
          massMeas).mul (fiber.measurable regionMeas) }
  Kernel.piecewise normSet normMeas rescaled (Kernel.const obs (Measure.dirac latent fallback))

/-- On every normalizable fiber, `kernelNormalizedAt` equals `Measure.normalize`. -/
@[trust_claim] theorem kernelNormalizedAt_of_normalizable {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    (slice : Kernel (Measure.Space.product source obs) latent) (a : α) (fallback : β) (x : γ)
    (ready : Measure.IsNormalizable (slice (a, x))) :
    kernelNormalizedAt slice a fallback x = Measure.normalize (slice (a, x)) ready := by
  unfold kernelNormalizedAt
  rw [Kernel.piecewise_apply_of_mem _ _ _ _ x ready]
  rcases ENNReal.exists_finite_of_finite ready.finite.univ_finite with ⟨m, total⟩
  have nonzero : m ≠ NNReal.zero := fun z => ready.nonzero (total.trans (congrArg ENNReal.finite z))
  have inv : ENNReal.mul (slice (a, x) Set.univ) (ENNReal.finite (NNReal.div NNReal.one m)) =
      ENNReal.one := by
    rw [total]
    change ENNReal.finite (NNReal.mul m (NNReal.div NNReal.one m)) = ENNReal.one
    rw [NNReal.mul_div_cancel NNReal.one nonzero]
    rfl
  have ratio := ENNReal.densityRatio_mul_of_finite ready.finite.univ_finite ready.nonzero
    (ENNReal.finite (NNReal.div NNReal.one m))
  rw [inv] at ratio
  change Measure.smul (ENNReal.densityRatio ENNReal.one (slice (a, x) Set.univ)) (slice (a, x)) = _
  rw [ratio, Measure.normalize_eq_of_total_eq _ ready total]

/-- Every fiber of `kernelNormalizedAt` is a probability measure. -/
@[trust_claim] theorem kernelNormalizedAt_isProbability {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    (slice : Kernel (Measure.Space.product source obs) latent) (a : α) (fallback : β) (x : γ) :
    Measure.IsProbability (kernelNormalizedAt slice a fallback x) := by
  classical
  by_cases ready : Measure.IsNormalizable (slice (a, x))
  · rw [kernelNormalizedAt_of_normalizable slice a fallback x ready]
    exact Measure.normalize_isProbability _ ready
  · unfold kernelNormalizedAt
    rw [Kernel.piecewise_apply_of_not_mem _ _ _ _ x ready, Kernel.const_apply]
    exact Measure.IsProbability.dirac latent fallback

/-- `kernelNormalizedAt` is uniformly finite with bound one. -/
@[trust_claim] theorem kernelNormalizedAt_isFinite {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    (slice : Kernel (Measure.Space.product source obs) latent) (a : α) (fallback : β) :
    Kernel.IsFinite (kernelNormalizedAt slice a fallback) :=
  ⟨⟨ENNReal.one, True.intro, fun x => by
    rw [(kernelNormalizedAt_isProbability slice a fallback x).univ_eq_one]
    exact ENNReal.le_refl ENNReal.one⟩⟩

/-- Normalizing a kernel-level conditioned slice produces an exact
`Measure.Disintegration` of `joint a` along its second marginal. -/
@[trust_claim] noncomputable def ConditionsKernel.disintegration {α β γ : Type}
    {source : Measure.Space α} {latent : Measure.Space β} {obs : Measure.Space γ}
    {joint : Kernel source (Measure.Space.product latent obs)}
    {obsRef : Kernel source obs}
    {slice : Kernel (Measure.Space.product source obs) latent}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : ConditionsKernel joint obsRef slice sliceFinite) (a : α)
    (jointFinite : Measure.IsFinite (joint a)) (fallback : β) :
    Measure.Disintegration (joint a) where
  conditional := kernelNormalizedAt slice a fallback
  conditionalSFinite := (kernelNormalizedAt_isFinite slice a fallback).toSFinite
  reconstruction := by
    show Measure.reverseSemiproduct (Measure.secondMarginal (joint a))
        (kernelNormalizedAt slice a fallback)
        (kernelNormalizedAt_isFinite slice a fallback).toSFinite = joint a
    rw [cond.secondMarginal_eq a, cond a]
    apply Measure.ext
    intro region measurable
    have sectionMeas : ENNRealMeasurable obs
        (fun second => kernelNormalizedAt slice a fallback second
          (Set.preimage (fun first => (first, second)) region)) := by
      have attachEq : (fun second => kernelNormalizedAt slice a fallback second
            (Set.preimage (fun first => (first, second)) region)) =
          fun second => (Kernel.attach (kernelNormalizedAt slice a fallback)
            (kernelNormalizedAt_isFinite slice a fallback).toSFinite) second
              (Set.preimage (fun value : γ × β => (value.2, value.1)) region) := by
        funext second
        rw [Kernel.attach_apply,
          Measure.map_apply _ _ (Kernel.pair_left_measurable second)
            ((Measure.Space.swap_measurable obs latent) measurable)]
        rfl
      rw [attachEq]
      exact (Kernel.attach (kernelNormalizedAt slice a fallback)
        (kernelNormalizedAt_isFinite slice a fallback).toSFinite).measurable
        ((Measure.Space.swap_measurable obs latent) measurable)
    have massMeas : ENNRealMeasurable obs (fun x => slice (a, x) Set.univ) :=
      (slice.precomp (fun x => (a, x)) (Kernel.pair_left_measurable a)).measurable latent.univ
    rw [Measure.reverseSemiproduct_apply _ _ _ measurable,
      Measure.reverseSemiproduct_apply _ _ _ measurable,
      lintegral_withDensity (obsRef a) massMeas sectionMeas]
    apply lintegral_congr_ae
    refine (cond.obsRef_ae_mass_finite a jointFinite).mono fun x fin => ?_
    dsimp only
    classical
    by_cases zero : slice (a, x) Set.univ = ENNReal.zero
    · rw [zero, ENNReal.zero_mul, Kernel.precomp_apply]
      have leZero := (slice (a, x)).mono
        (show Set.Subset (Set.preimage (fun first => (first, x)) region) Set.univ
          from fun _ _ => trivial)
      exact (ENNReal.eq_zero_of_le_zero (zero ▸ leZero)).symm
    · have ready : Measure.IsNormalizable (slice (a, x)) := ⟨⟨fin⟩, zero⟩
      rw [kernelNormalizedAt_of_normalizable slice a fallback x ready, Kernel.precomp_apply]
      have secMeas : latent.Measurable (Set.preimage (fun z : β => (z, x)) region) :=
        (Measure.Space.pair_measurable (MeasurableMap.identity latent)
          (MeasurableMap.constant latent obs x)) measurable
      rw [← Measure.smul_apply_measurable _ _ secMeas, Measure.smul_normalize (slice (a, x)) ready]

/-- Reading a QBS `reverseSemiproductLaw` on first-order carrier spaces yields
the measure-level `Measure.reverseSemiproduct`. -/
@[trust_claim] theorem lawMeasure_reverseSemiproductLaw {Z X : Ty}
    (zType : Syntax.FirstOrder Z) (xType : Syntax.FirstOrder X)
    (obsRef : Measure xType.space) (obsRefFinite : Measure.SFinite obsRef)
    (slice : Hom (space X) (SFinite.object (space Z)))
    (sliceKernel : Kernel xType.space zType.space)
    (sliceKernelFinite : Kernel.IsSFinite sliceKernel)
    (sliceEq : ∀ xRaw, sliceKernel xRaw =
      lawMeasure .sfin zType (slice (Ch.Meaning.Space.Comparison.ofAtomic xType xRaw))) :
    lawMeasure .sfin (.product zType xType)
        (reverseSemiproductLaw (ofMeasure xType obsRef obsRefFinite) slice) =
      Measure.reverseSemiproduct obsRef sliceKernel sliceKernelFinite := by
  apply Measure.ext
  intro region measurable
  have preMeas : (space (.product Z X)).toMeasurable.Measurable
      (Set.preimage (Ch.Meaning.Space.Comparison.toAtomic (.product zType xType)) region) :=
    toAtomic_measurable (.product zType xType) measurable
  rw [lawMeasure_eq, Measure.map_apply _ _ (toAtomic_measurable (.product zType xType)) measurable,
    Measure.reverseSemiproduct_apply _ _ _ measurable]
  unfold reverseSemiproductLaw
  change (SFinite.bind (ofMeasure xType obsRef obsRefFinite) _).val _ = _
  rw [SFinite.bind_val, Measure.bind_apply _ _ @preMeas]
  let cont : Hom (space X) (SFinite.object (space (.product Z X))) :=
    Hom.comp (SFinite.costrength (space Z) (space X)) (Space.pair slice (Hom.identity (space X)))
  refine (lintegral_embed xType (grade := .sfin) (ofMeasure xType obsRef obsRefFinite) cont
      @preMeas).trans ?_
  rw [lawMeasure_ofMeasure]
  apply lintegral_congr
  intro xRaw
  change (SFinite.costrength (space Z) (space X)
      (slice (Ch.Meaning.Space.Comparison.ofAtomic xType xRaw),
        Ch.Meaning.Space.Comparison.ofAtomic xType xRaw)).val
      (Set.preimage (Ch.Meaning.Space.Comparison.toAtomic (.product zType xType)) region) =
    sliceKernel xRaw (Set.preimage (fun zRaw => (zRaw, xRaw)) region)
  rw [sliceEq xRaw, lawMeasure_eq, SFinite.costrength_val,
    Measure.map_apply _ _ _ @preMeas,
    Measure.map_apply _ _ (toAtomic_measurable zType)
      ((Measure.Space.pair_measurable (MeasurableMap.identity zType.space)
        (MeasurableMap.constant zType.space xType.space xRaw)) measurable)]
  apply congrArg (slice (Ch.Meaning.Space.Comparison.ofAtomic xType xRaw)).val
  apply Set.ext
  intro zSem
  show region (Ch.Meaning.Space.Comparison.toAtomic zType zSem,
      Ch.Meaning.Space.Comparison.toAtomic xType (Ch.Meaning.Space.Comparison.ofAtomic xType xRaw)) ↔
    region (Ch.Meaning.Space.Comparison.toAtomic zType zSem, xRaw)
  rw [Ch.Meaning.Space.Comparison.toAtomic_ofAtomic xType xRaw]

/-- Every `ConditionsAnswer` on first-order types induces a `ConditionsKernel`
between the first-order interpretations of the joint and conditioned slice
programs. -/
@[trust_claim] theorem ConditionsAnswer.toConditionsKernel {α : Type} {source : Measure.Space α}
    {context : Ctx} {grade : Grade} {Z X : Ty}
    {env : Ch.Carrier.Space.FirstOrderContext context}
    (zType : Syntax.FirstOrder Z) (xType : Syntax.FirstOrder X)
    {encode : α → Env Ch.Carrier.Base.base context}
    (measurable : MeasurableMap source env.space encode)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {joint : Code context grade (.product Z X)}
    (answer : Core.Law.LawAnswer
      (conditionsAt (Exact.Encoded.lawEncoding measurable) Z X
        (Density.Kernel.lawReference xType obsRef obsRefFinite))
      joint)
    (jointInterp : Safe.FirstOrder.FirstOrderInterpretation env (.product zType xType) joint)
    (sliceInterp : Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons xType env) zType answer.exhibit) :
    ConditionsKernel
      (jointInterp.kernel.precomp encode measurable)
      obsRef
      (sliceInterp.kernel.precomp (fun pair : α × X.denote Ch.Carrier.Base.base =>
          (pair.2, encode pair.1))
        (Measure.Space.pair_measurable (Measure.Space.second_measurable source xType.space)
          (MeasurableMap.comp measurable (Measure.Space.first_measurable source xType.space))))
      (sliceInterp.kernel_isSFinite.precomp _ _) := by
  intro a
  obtain ⟨_, denotes⟩ := (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
  obtain ⟨_, sliceReal⟩ := answer.realization
  have sat := answer.satisfaction a
  rw [denotes] at sat
  rw [Kernel.precomp_apply, Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    ← lawMeasure_embed]
  have jointEq : Space.Monad.Laws.embed grade (space (.product Z X))
      (Safe.Meaning.meaning joint jointInterp.safe (ofAtomicEnvironmentHom env (encode a))) =
      reverseSemiproductLaw (Density.Kernel.lawReference xType obsRef obsRefFinite a)
        (Exact.Law.sectionLaw answer.witness (Exact.Encoded.lawEncoding measurable a)) := sat
  rw [jointEq]
  refine lawMeasure_reverseSemiproductLaw zType xType (obsRef a) (obsRefFinite a) _ _ _ fun xRaw => ?_
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  have sliceK : sliceInterp.kernel (xRaw, encode a) =
      lawMeasure .sfin zType
        (Safe.Meaning.meaning (answer.exhibit : Code (X :: context) .sfin Z) sliceInterp.safe
          (ofAtomicEnvironmentHom (Ch.Carrier.Space.FirstOrderContext.cons xType env)
            (xRaw, encode a))) :=
    Safe.FirstOrder.FirstOrderInterpretation.kernel_apply sliceInterp (xRaw, encode a)
  change sliceInterp.kernel (xRaw, encode a) = _
  rw [sliceK]
  apply congrArg (lawMeasure .sfin zType)
  rw [sliceReal]
  rfl

end KernelContract

end RePPL.Inference.Density.Condition
