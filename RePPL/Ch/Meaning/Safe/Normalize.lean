module

public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Surface.Derived.Normalize
meta import Trust.Claim

/-!
# The total normalizer and its projection

The total normalizer is safe wherever its body is, with no further mass
condition (`Safe.normalizeTotal`). At each environment it is the Dirac law
of its body's class: `ok` of the normalized law where the mass is finite and
nonzero, `zeroMass` at zero mass, `infiniteMass` at infinite mass. A finite
nonzero multiple of a law has the law's class and normalized law
(`normalizeTotal_smul_at`), and a pushforward of a law keeps its class and
pushes its normalized law forward (`normalizeTotal_map_at`).

The projection `normalizeOk` is safe wherever its body is. Its s-finite law
is the lifted normalized law where the normalizer answers `ok`, and the zero
law elsewhere (`normalizeOk_embed`), on any region. Promoted, it is safe
exactly where the mass is finite and nonzero at every environment
(`Safe.promote_normalizeOk`, `Safe.promote_normalizeOk_ready`) and
means the normalized law there.

Two equations follow. A probability program's law normalizes to itself
(`normalizeOk_lift`), and a nonzero score the rest ignores scales the body's
law, which leaves every class and every normalized law unchanged
(`normalizeOk_score`), with no readiness premise. A promoted first-order
projection's kernel is the body's kernel normalized
(`kernel_promoteNormalizeOk_apply`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Normalize

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-- A measure is normalizable when its pushforward is: pushforward keeps the
total mass. -/
@[trust_claim] theorem normalizable_of_map {alpha beta : Type} {source : Measure.Space alpha}
    {target : Measure.Space beta} {measure : Measure.Measure source} {function : alpha → beta}
    {measurable : Measure.MeasurableMap source target function}
    (defined : Measure.Measure.IsNormalizable (measure.map function measurable)) :
    Measure.Measure.IsNormalizable measure := by
  have mass : measure Measure.Set.univ = (measure.map function measurable) Measure.Set.univ := by
    rw [Measure.Measure.map_apply measure function measurable target.univ,
      Measure.Set.preimage_univ]
  exact ⟨⟨by rw [mass]; exact defined.finite.univ_finite⟩, by rw [mass]; exact defined.nonzero⟩

/-- A pushforward of a normalizable measure is normalizable: pushforward keeps
the total mass. -/
@[trust_claim] theorem normalizable_map {alpha beta : Type} {source : Measure.Space alpha}
    {target : Measure.Space beta} {measure : Measure.Measure source} {function : alpha → beta}
    (measurable : Measure.MeasurableMap source target function)
    (defined : Measure.Measure.IsNormalizable measure) :
    Measure.Measure.IsNormalizable (measure.map function measurable) := by
  have mass : (measure.map function measurable) Measure.Set.univ = measure Measure.Set.univ := by
    rw [Measure.Measure.map_apply measure function measurable target.univ,
      Measure.Set.preimage_univ]
  exact ⟨⟨by rw [mass]; exact defined.finite.univ_finite⟩, by rw [mass]; exact defined.nonzero⟩

/-- The total normalizer reads a finite nonzero multiple of a law as the law:
the same class, and at a finite nonzero mass the same normalized law. -/
@[trust_claim] theorem normalizeTotal_smul_at {domain other space : Space Space.Types.randomSource}
    (left : Hom domain (SFinite.object space)) (right : Hom other (SFinite.object space))
    {leftPoint : domain.Carrier} {rightPoint : other.Carrier} {factor : Real.ENNReal}
    (finite : Real.ENNReal.Finite factor) (nonzero : factor ≠ Real.ENNReal.zero)
    (scaled : (left leftPoint).val = Measure.Measure.smul factor (right rightPoint).val) :
    SFinite.normalizeTotal left leftPoint = SFinite.normalizeTotal right rightPoint := by
  have total : (left leftPoint).val Measure.Set.univ =
      Real.ENNReal.mul factor ((right rightPoint).val Measure.Set.univ) := by
    rw [scaled, Measure.Measure.smul_apply_measurable _ _ (by exact space.toMeasurable.univ)]
  by_cases zero : (right rightPoint).val Measure.Set.univ = Real.ENNReal.zero
  · rw [SFinite.normalizeTotal_zero right rightPoint zero,
      SFinite.normalizeTotal_zero left leftPoint (by rw [total, zero, Real.ENNReal.mul_zero])]
  · by_cases infinite : (right rightPoint).val Measure.Set.univ = Real.ENNReal.top
    · rw [SFinite.normalizeTotal_infinite right rightPoint infinite,
        SFinite.normalizeTotal_infinite left leftPoint
          (by rw [total, infinite, Real.ENNReal.mul_top_of_ne_zero nonzero])]
    · have rightReady := (SFinite.normalizable_iff right rightPoint).mp ⟨zero, infinite⟩
      have scaledReady := rightReady.smul finite nonzero
      have leftReady : Measure.Measure.IsNormalizable (left leftPoint).val := scaled ▸ scaledReady
      obtain ⟨leftLaw, leftAnswer, leftValue⟩ :=
        SFinite.normalizeTotal_normalizable left leftPoint leftReady
      obtain ⟨rightLaw, rightAnswer, rightValue⟩ :=
        SFinite.normalizeTotal_normalizable right rightPoint rightReady
      rw [leftAnswer, rightAnswer]
      apply congrArg Sum.inl
      apply Probability.Law.ext
      apply Subtype.ext
      rw [leftValue, rightValue]
      exact (Measure.Measure.normalize_congr scaled leftReady scaledReady).trans
        (Measure.Measure.normalize_smul _ rightReady _ scaledReady)

/-- The total normalizer reads a pushforward of a law as the law pushed forward:
the same class, and at a finite nonzero mass the law's normalized law pushed
forward. -/
@[trust_claim] theorem normalizeTotal_map_at
    {domain other space target : Space Space.Types.randomSource} (function : Hom space target)
    (left : Hom domain (SFinite.object target)) (right : Hom other (SFinite.object space))
    {leftPoint : domain.Carrier} {rightPoint : other.Carrier}
    (pushed : left leftPoint = SFinite.map function (right rightPoint)) :
    SFinite.normalizeTotal left leftPoint =
      Sum.map (Probability.map function) id (SFinite.normalizeTotal right rightPoint) := by
  have total : (left leftPoint).val Measure.Set.univ = (right rightPoint).val Measure.Set.univ := by
    rw [pushed, SFinite.map_univ]
  by_cases zero : (right rightPoint).val Measure.Set.univ = Real.ENNReal.zero
  · rw [SFinite.normalizeTotal_zero right rightPoint zero]
    exact SFinite.normalizeTotal_zero left leftPoint (total.trans zero)
  · by_cases infinite : (right rightPoint).val Measure.Set.univ = Real.ENNReal.top
    · rw [SFinite.normalizeTotal_infinite right rightPoint infinite]
      exact SFinite.normalizeTotal_infinite left leftPoint (total.trans infinite)
    · have rightReady := (SFinite.normalizable_iff right rightPoint).mp ⟨zero, infinite⟩
      have mappedReady := rightReady.map function function.toMeasurable
      have leftReady : Measure.Measure.IsNormalizable (left leftPoint).val := by
        rw [pushed, SFinite.map_val]
        exact mappedReady
      obtain ⟨leftLaw, leftAnswer, leftValue⟩ :=
        SFinite.normalizeTotal_normalizable left leftPoint leftReady
      obtain ⟨rightLaw, rightAnswer, rightValue⟩ :=
        SFinite.normalizeTotal_normalizable right rightPoint rightReady
      rw [leftAnswer, rightAnswer]
      show Sum.inl leftLaw = Sum.inl (Probability.map function rightLaw)
      apply congrArg Sum.inl
      apply Probability.Law.ext
      apply Subtype.ext
      rw [Probability.map_val]
      change leftLaw.val.val = rightLaw.val.val.map function function.toMeasurable
      rw [leftValue, rightValue]
      exact (Measure.Measure.normalize_congr
          ((congrArg Subtype.val pushed).trans (SFinite.map_val function (right rightPoint)))
          leftReady mappedReady).trans
        (Measure.Measure.normalize_map _ rightReady function function.toMeasurable)

/-- The projection is safe wherever its body is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.normalizeOk {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} {region : Region context}
    (bodySafe : Safe body region) : Safe (Syntax.Core.Code.normalizeOk body) region :=
  Meaning.bind_safe _ _ (Safe.normalizeTotal bodySafe)
    (Safe.sumCases (Safe.var _) (Safe.lift (Safe.force (Safe.var _))) Safe.failOn)

/-- The projection on a region: the lifted normalized law where the total
normalizer answers `ok`, and the zero law at either other class. -/
@[trust_claim] theorem normalizeOk_embed {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result) {region : Region context}
    (safe : Safe (Syntax.Core.Code.normalizeOk body) region) (bodySafe : Safe body region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Code.normalizeOk body) region safe point =
      Sum.elim SFinite.ofProbability (fun _ => SFinite.zero (Space.Types.space result))
        (SFinite.normalizeTotal (meaningOn body region bodySafe) point) := by
  have tailSafe : Safe
      (Syntax.Core.Phrase.sumCases
        (Syntax.Core.Phrase.var (Syntax.Core.Var.head (context := context)))
        (Syntax.Core.Phrase.lift
          (Syntax.Core.Phrase.force (Syntax.Core.Phrase.var Syntax.Core.Var.head)))
        (Syntax.Core.Phrase.fail (result := result)))
      (region.extend (Syntax.Core.Normalized result)) :=
    Safe.sumCases (Safe.var _) (Safe.lift (Safe.force (Safe.var _))) Safe.failOn
  refine (Meaning.bind_embed (Syntax.Core.Code.normalizeTotal body) _ safe
      (Safe.normalizeTotal bodySafe) tailSafe point).trans
    ?_
  rw [normalizeTotal_apply body _ bodySafe point, Space.Laws.embed_unit, SFinite.pure_bind]
  generalize SFinite.normalizeTotal (meaningOn body region bodySafe) point = answer
  change meaningOn _ (region.extend (Syntax.Core.Normalized result)) tailSafe
    (Region.extendMap region (Syntax.Core.Normalized result) (normalizedValue result answer, point)) = _
  cases answer with
  | inl law =>
      rw [Region.sumCasesOn_left _ _ _ tailSafe (Safe.var _) (Safe.lift (Safe.force (Safe.var _))) _
          (varOn_apply _ _ _)]
      exact (Meaning.meaningOn_eq_meaning _ (Safe.lift (Safe.force (Safe.var _))) _ _).trans
        ((Meaning.meaning_apply _ _ _).trans ((lift_apply _ _ _).trans (congrArg _
          ((Meaning.meaning_apply _ _ _).symm.trans
            ((Values.force_apply _ _ (Safe.var _) _).trans (Values.var_apply _ _ _))))))
  | inr tag =>
      rw [Region.sumCasesOn_right _ _ _ tailSafe (Safe.var _) Safe.failOn _ (varOn_apply _ _ _)]
      exact failOn_apply _ _

/-- The projection everywhere. -/
@[trust_claim] theorem normalizeOk_apply {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.normalizeOk body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Code.normalizeOk body) safe input =
      Sum.elim SFinite.ofProbability (fun _ => SFinite.zero (Space.Types.space result))
        (SFinite.normalizeTotal (Meaning.meaning body bodySafe) input) :=
  (Meaning.meaning_apply _ _ _).trans ((normalizeOk_embed body safe bodySafe _).trans (congrArg
    (Sum.elim _ _) (SFinite.normalizeTotal_congr_at _ _ (Meaning.meaning_apply _ _ _).symm)))

/-- Where the body's mass is finite and nonzero, the projection is the
normalized law. -/
@[trust_claim] theorem normalizeOk_normalized {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.normalizeOk body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (ready : Measure.Measure.IsNormalizable (Meaning.meaning body bodySafe input).val) :
    (Meaning.meaning (Syntax.Core.Code.normalizeOk body) safe input).val =
      Measure.Measure.normalize (Meaning.meaning body bodySafe input).val ready := by
  obtain ⟨law, answer, value⟩ := SFinite.normalizeTotal_normalizable (Meaning.meaning body bodySafe) input ready
  rw [normalizeOk_apply body safe bodySafe input, answer]
  exact value

/-- Where the body's mass is zero, the projection is the zero law. -/
@[trust_claim] theorem normalizeOk_zeroMass {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.normalizeOk body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (zero : (Meaning.meaning body bodySafe input).val Measure.Set.univ = Real.ENNReal.zero) :
    Meaning.meaning (Syntax.Core.Code.normalizeOk body) safe input =
      SFinite.zero (Space.Types.space result) := by
  rw [normalizeOk_apply body safe bodySafe input,
    SFinite.normalizeTotal_zero (Meaning.meaning body bodySafe) input zero]
  rfl

/-- Where the body's mass is infinite, the projection is the zero law. -/
@[trust_claim] theorem normalizeOk_infiniteMass {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.normalizeOk body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (infinite : (Meaning.meaning body bodySafe input).val Measure.Set.univ = Real.ENNReal.top) :
    Meaning.meaning (Syntax.Core.Code.normalizeOk body) safe input =
      SFinite.zero (Space.Types.space result) := by
  rw [normalizeOk_apply body safe bodySafe input,
    SFinite.normalizeTotal_infinite (Meaning.meaning body bodySafe) input infinite]
  rfl

/-- The promoted projection is safe where the body's mass is finite and
nonzero at every environment.

`normalizeOk` retains the successful branch of normalization, and `promote`
requires its law to have total mass one. The body must be semantically safe
at every environment. `IsNormalizable` means its ordinary measure has finite,
nonzero total mass. The result constructs semantic safety for the composed
probability program at every environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote_normalizeOk {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} (bodySafe : Safe body Measure.Set.univ)
    (ready : ∀ input, Measure.Measure.IsNormalizable (Meaning.meaning body bodySafe input).val) :
    Safe (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body)) Measure.Set.univ :=
  Safe.promote (Safe.normalizeOk bodySafe) fun input => by
    obtain ⟨law, answer, _⟩ :=
      SFinite.normalizeTotal_normalizable (Meaning.meaning body bodySafe) input (ready input)
    rw [normalizeOk_apply body _ bodySafe input, answer]
    exact SFinite.ofProbability_probability law

/-- A promoted projection safe everywhere certifies that its body's mass is
finite and nonzero at every environment: at zero or infinite mass the
projection is the zero law, which is no probability. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote_normalizeOk_ready
    {result : Syntax.Type.Ty} {body : Syntax.Core.Code context .sfin result}
    (safe : Safe (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body)) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Measure.Measure.IsNormalizable (Meaning.meaning body bodySafe input).val := by
  have probability : Measure.Measure.IsProbability (Meaning.meaning
    (Syntax.Core.Code.normalizeOk body) (Safe.normalizeOk bodySafe) input).val := by
    rw [← Promote.promote_apply _ safe (Safe.normalizeOk bodySafe) input]
    exact SFinite.ofProbability_probability _
  have improper : ¬Measure.Measure.IsProbability (SFinite.zero (Space.Types.space result)).val := fun zeroProbability =>
    Measure.Measure.zero_not_normalizable _ zeroProbability.to_normalizable
  by_cases zero : (Meaning.meaning body bodySafe input).val Measure.Set.univ = Real.ENNReal.zero
  · rw [normalizeOk_zeroMass body _ bodySafe input zero] at probability
    exact absurd probability improper
  by_cases infinite : (Meaning.meaning body bodySafe input).val Measure.Set.univ = Real.ENNReal.top
  · rw [normalizeOk_infiniteMass body _ bodySafe input infinite] at probability
    exact absurd probability improper
  exact ⟨⟨Real.ENNReal.finite_iff_ne_top.mpr infinite⟩, zero⟩

/-- The promoted projection is the normalized law.

`normalizeOk` selects the successful normalization branch of an s-finite
program, and `promote` treats a mass-one law as probability code. Both the
original body and promoted program must be safe everywhere. At `input`,
`ready` requires the body's total mass to be finite and nonzero. The equality
compares ordinary measures: `normalize` divides by that total mass, while
`ofProbability` forgets only the mass-one certification. -/
@[trust_claim] theorem promote_normalizeOk_apply {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body)) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (ready : Measure.Measure.IsNormalizable (Meaning.meaning body bodySafe input).val) :
    (SFinite.ofProbability (Meaning.meaning
        (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body)) safe input)).val =
      Measure.Measure.normalize (Meaning.meaning body bodySafe input).val ready :=
  (congrArg (fun law => law.val)
      (Promote.promote_apply (Syntax.Core.Code.normalizeOk body) safe (Safe.normalizeOk bodySafe)
        input)).trans
    (normalizeOk_normalized body _ bodySafe input ready)

/-- A probability program's law normalizes to itself. -/
@[trust_claim] theorem normalizeOk_lift {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .prob result)
    (safe : Safe (Syntax.Core.Code.normalizeOk (Syntax.Core.Code.lift body)) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Code.normalizeOk (Syntax.Core.Code.lift body)) safe =
      Hom.comp (SFinite.ofProbabilityHom (Space.Types.space result))
        (Meaning.meaning body bodySafe) := Hom.ext fun input => by
  have read : Meaning.meaning (Syntax.Core.Code.lift body) (Safe.lift bodySafe) input =
      SFinite.ofProbability (Meaning.meaning body bodySafe input) :=
    (Meaning.meaning_apply _ _ _).trans
      ((lift_apply body _ _).trans (congrArg _ (Meaning.meaning_apply _ _ _).symm))
  have probability : Measure.Measure.IsProbability
      (Meaning.meaning (Syntax.Core.Code.lift body) (Safe.lift bodySafe) input).val := by
    rw [read]
    exact SFinite.ofProbability_probability _
  obtain ⟨law, answer, value⟩ := SFinite.normalizeTotal_normalizable
    (Meaning.meaning (Syntax.Core.Code.lift body) (Safe.lift bodySafe)) input probability.to_normalizable
  rw [normalizeOk_apply _ safe (Safe.lift bodySafe) input, answer]
  show SFinite.ofProbability law = SFinite.ofProbability (Meaning.meaning body bodySafe input)
  congr 1
  apply Probability.Law.ext
  apply Subtype.ext
  rw [value]
  exact (Measure.Measure.normalize_eq_self probability).trans (congrArg Subtype.val read)

/-- Promoted, a probability program's normalized law is its law.

The body already has a probability law. `lift` views it as s-finite,
`normalizeOk` selects successful normalization, and `promote` restores the
probability grade. The premises require the body and composed program to be
safe everywhere. Their global meanings coincide because the original total
mass is one. -/
@[trust_claim] theorem promote_normalizeOk_lift {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .prob result)
    (safe : Safe
      (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk (Syntax.Core.Code.lift body)))
      Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) :
    Meaning.meaning
        (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk (Syntax.Core.Code.lift body)))
        safe = Meaning.meaning body bodySafe :=
  Hom.ext fun input =>
    SFinite.ofProbability_injective
      ((Promote.promote_apply _ safe (Safe.normalizeOk (Safe.lift bodySafe)) input).trans (congrArg
        (fun law => Hom.toFun law input)
        (normalizeOk_lift body (Safe.normalizeOk (Safe.lift bodySafe)) bodySafe)))

/-- A score followed by code that ignores it scales that code's law by the
weight. -/
@[trust_claim] theorem score_weaken_val {result : Syntax.Type.Ty}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))
      Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    (Meaning.meaning (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))
        safe input).val =
      Measure.Measure.smul (Real.ENNReal.finite (Meaning.meaning weight weightSafe input))
        (Meaning.meaning body bodySafe input).val := by
  have weakSafe := Safe.rename body (Syntax.Binding.Renaming.weaken .unit) bodySafe
  have kernel : Hom.comp (Space.Monad.Laws.embed .sfin (Space.Types.space result))
        (Hom.comp (Meaning.meaning (body.weaken .unit) weakSafe)
          (Space.pair (Hom.identity (Space.Types.space .unit))
            (Hom.constant (Space.Types.space .unit) (Space.Types.environment context) input))) =
      Hom.constant _ _ (Meaning.meaning body bodySafe input) := Hom.ext fun unitValue =>
    Meaning.rename_at body bodySafe (Syntax.Binding.Renaming.weaken .unit) weakSafe
      (unitValue, input) input (fun _ => rfl)
  have mass : SFinite.mass (Space.Types.space .unit)
        (Space.Monad.Laws.embed .sfin (Space.Types.space .unit)
          (Meaning.meaning (Syntax.Core.Phrase.score weight) (Safe.score weightSafe) input)) =
      Real.ENNReal.finite (Meaning.meaning weight weightSafe input) := by
    rw [Rules.score_apply weight _ weightSafe]
    change SFinite.mass _ (Space.Primitive.scoreValue (Meaning.meaning weight weightSafe input)) = _
    rw [Space.Primitive.scoreValue_apply, SFinite.mass_map, SFinite.mass_score]
  have law :=
    (Meaning.bind_embed_everywhere (Syntax.Core.Phrase.score weight) (body.weaken .unit) safe
        (Safe.score weightSafe) weakSafe input).trans
      ((congrArg (SFinite.bind _) kernel).trans (SFinite.bind_const _ _))
  rw [mass] at law
  exact (congrArg (fun law => law.val) law).trans (SFinite.scale_val _ _)

/-- Normalization forgets a nonzero score the rest ignores: the scaled law has
the body's class and, where it has one, its normalized law. -/
@[trust_claim] theorem normalizeOk_score {result : Syntax.Type.Ty}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe
      (Syntax.Core.Code.normalizeOk
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit)))
      Measure.Set.univ)
    (okSafe : Safe (Syntax.Core.Code.normalizeOk body) Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (nonzero : ∀ input, Meaning.meaning weight weightSafe input ≠ Real.NNReal.zero) :
    Meaning.meaning
        (Syntax.Core.Code.normalizeOk
          (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit)))
        safe = Meaning.meaning (Syntax.Core.Code.normalizeOk body) okSafe := by
  have scaledSafe : Safe
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))
      Measure.Set.univ :=
    Safe.bind (source := Syntax.Core.Phrase.score weight) (Safe.score weightSafe)
      (Safe.rename body _ bodySafe)
  refine Hom.ext fun input => ?_
  rw [normalizeOk_apply _ safe scaledSafe input, normalizeOk_apply body okSafe bodySafe input]
  exact congrArg (Sum.elim _ _)
    (normalizeTotal_smul_at _ _
      (show Real.ENNReal.Finite (Real.ENNReal.finite (Meaning.meaning weight weightSafe input))
        from trivial)
      (fun vanished => nonzero input (Real.ENNReal.finite_injective vanished))
      (score_weaken_val weight body scaledSafe weightSafe bodySafe input))

/-- Promoted, normalization forgets a nonzero score the rest ignores.

The weight may depend on the outer environment, but the body ignores the
score's unit result (`weaken` introduces that unused variable). `nonzero`
requires the finite nonnegative weight to be strictly positive at every
input. The weight, body, and both promoted normalization programs must be
safe everywhere. `normalizeOk` selects successful normalization, and
`promote` reads its mass-one law as a probability law. The equality says the
common multiplicative weight cancels in that normalization. -/
@[trust_claim] theorem promote_normalizeOk_score {result : Syntax.Type.Ty}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe
      (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))))
      Measure.Set.univ)
    (promoted : Safe (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body))
      Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (nonzero : ∀ input, Meaning.meaning weight weightSafe input ≠ Real.NNReal.zero) :
    Meaning.meaning
        (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk
          (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))))
        safe =
      Meaning.meaning (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body)) promoted := by
  have scaledSafe : Safe
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))
      Measure.Set.univ :=
    Safe.bind (source := Syntax.Core.Phrase.score weight) (Safe.score weightSafe)
      (Safe.rename body _ bodySafe)
  have equal := normalizeOk_score weight body (Safe.normalizeOk scaledSafe)
    (Safe.normalizeOk bodySafe) weightSafe bodySafe nonzero
  exact Hom.ext fun input =>
    SFinite.ofProbability_injective
      ((Promote.promote_apply _ safe (Safe.normalizeOk scaledSafe) input).trans
        ((congrArg (fun law => Hom.toFun law input) equal).trans
          (Promote.promote_apply _ promoted (Safe.normalizeOk bodySafe) input).symm))

namespace FirstOrderInterpretation

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ}

/-- A source law whose kernel has finite nonzero mass at a raw environment has
finite nonzero mass there. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.meaning_normalizable
    {source : Syntax.Core.Code Γ .sfin τ} (s : FirstOrder.FirstOrderInterpretation e o source)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (ready : Measure.Measure.IsNormalizable (s.kernel ρ)) :
    Measure.Measure.IsNormalizable
      (Meaning.meaning source s.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)).val := by
  rw [FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq] at ready
  exact normalizable_of_map ready

/-- A source whose kernel has finite nonzero mass at every raw environment has
a first-order promoted projection. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promoteNormalizeOk
    {source : Syntax.Core.Code Γ .sfin τ} (s : FirstOrder.FirstOrderInterpretation e o source)
    (ready : ∀ ρ, Measure.Measure.IsNormalizable (s.kernel ρ)) :
    FirstOrder.FirstOrderInterpretation e o (.promote (Syntax.Core.Code.normalizeOk source)) :=
  ⟨Safe.promote_normalizeOk s.safe fun input => by
    have read := s.meaning_normalizable (FirstOrder.Values.toAtomicEnvironment e input)
      (ready (FirstOrder.Values.toAtomicEnvironment e input))
    rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
    exact read⟩

/-- A promoted projection certifies that its source's kernel has finite nonzero
mass at every raw environment. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promoteNormalizeOk_ready
    {source : Syntax.Core.Code Γ .sfin τ}
    (i : FirstOrder.FirstOrderInterpretation e o (.promote (Syntax.Core.Code.normalizeOk source)))
    (s : FirstOrder.FirstOrderInterpretation e o source) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Measure.Measure.IsNormalizable (s.kernel ρ) := by
  rw [FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq]
  exact normalizable_map _
    (Safe.promote_normalizeOk_ready i.safe s.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))

/-- A promoted projection's kernel is its source's kernel normalized. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promoteNormalizeOk_apply
    {source : Syntax.Core.Code Γ .sfin τ}
    (i : FirstOrder.FirstOrderInterpretation e o (.promote (Syntax.Core.Code.normalizeOk source)))
    (s : FirstOrder.FirstOrderInterpretation e o source) (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (ready : Measure.Measure.IsNormalizable (s.kernel ρ)) :
    i.kernel ρ = Measure.Measure.normalize (s.kernel ρ) ready := by
  have lawReady := s.meaning_normalizable ρ ready
  have measureEqual :
      (Meaning.meaning source s.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)).val.map
            (Space.Comparison.toAtomic o) (FirstOrder.Values.toAtomic_measurable o) = s.kernel ρ :=
    (FirstOrder.Values.lawMeasure_eq .sfin o _).symm.trans (s.kernel_apply ρ).symm
  rw [FirstOrder.FirstOrderInterpretation.kernel_promote_apply i ⟨Safe.normalizeOk s.safe⟩ ρ,
    FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq]
  change (Meaning.meaning (Syntax.Core.Code.normalizeOk source) (Safe.normalizeOk s.safe)
    (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)).val.map _ _ = _
  rw [normalizeOk_normalized source _ s.safe _ lawReady, ← Measure.Measure.normalize_map]
  exact Measure.Measure.normalize_congr measureEqual _ _

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Safe.Normalize
