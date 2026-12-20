module

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import Probability.Measure.AlmostEverywhere.Transport
public import Probability.Measure.Uniform
meta import Trust.Claim

/-!
# Promotion and failure of the global meaning

`promote` reads an `sfin` law of mass one as a probability law and never
changes it: promoted code is safe everywhere when its body is and has mass one
at every environment (`Safe.promote`), and it means its body's law
(`promote_apply`). Both hold on any region whose points all give the body
mass one (`Safe.promoteOn`, `promoteOn_apply`), and the global forms
are their instances. `fail` is safe everywhere and means the zero law.

A bind of a probability source into a continuation of mass one almost surely
under the source has mass one, so it promotes (`Safe.promote_bind_ae`).
This is the shape of a sampler: a draw, then casts that fail only on a null
set. The Uniform draw misses any given point almost surely
(`uniform_ae_ne`), the null set a cast at one point needs.

A promoted first-order program has its body's kernel
(`kernel_promote_apply`), and a body whose kernel is a probability at every
raw environment promotes (`FirstOrderInterpretation.promote`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Promote

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-- On a region, a probability source bound into a continuation of mass one
almost surely under it has mass one at every point, so the bind promotes
there. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote_bind_ae_on
    {first result : Syntax.Type.Ty} {region : Region context}
    (source : Syntax.Core.Code context .prob first)
    (body : Syntax.Core.Code (first :: context) .sfin result) (sourceSafe : Safe source region)
    (bodySafe : Safe body (region.extend first))
    (almost : ∀ point : region.space.Carrier,
      (SFinite.ofProbability (meaningOn source region sourceSafe point)).val.AEEq
        (fun value =>
          SFinite.mass (Space.Types.space result)
            (meaningOn body (region.extend first) bodySafe (region.extendMap first (value, point))))
        (fun _ => Real.ENNReal.one)) :
    Safe (Syntax.Core.Code.promote (Syntax.Core.Code.bind source body)) region := by
  have safe : Safe (Syntax.Core.Code.bind source body) region :=
    Meaning.bind_safe source body sourceSafe bodySafe
  refine Safe.promoteOn safe fun point => ⟨?_⟩
  have mass := congrArg (SFinite.mass (Space.Types.space result))
    (Meaning.bind_embed source body safe sourceSafe bodySafe point)
  rw [SFinite.mass_bind, SFinite.mass_apply] at mass
  refine mass.trans ((Measure.lintegral_congr_ae (almost point)).trans ?_)
  rw [Measure.lintegral_const, (SFinite.ofProbability_probability _).univ_eq_one,
    Real.ENNReal.one_mul]

/-- A measure is a probability when its pushforward is: pushforward keeps the
total mass. -/
@[trust_claim] theorem probability_of_map {alpha beta : Type} {source : Measure.Space alpha}
    {target : Measure.Space beta} {measure : Measure.Measure source} {function : alpha → beta}
    {measurable : Measure.MeasurableMap source target function}
    (probability : Measure.Measure.IsProbability (measure.map function measurable)) :
    Measure.Measure.IsProbability measure := by
  constructor
  have total := probability.univ_eq_one
  rw [Measure.Measure.map_apply measure function measurable target.univ,
    Measure.Set.preimage_univ] at total
  exact total

/-- Promoted code is safe everywhere when its body is and has mass one at every
environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code context .sfin result} (bodySafe : Safe body Measure.Set.univ)
    (probability : ∀ input,
      Measure.Measure.IsProbability (Meaning.meaning body bodySafe input).val) :
    Safe (Syntax.Core.Code.promote body) Measure.Set.univ := Safe.promoteOn bodySafe fun point => by
  rw [Meaning.meaningOn_eq_meaning body bodySafe bodySafe point]
  exact probability point.val

/-- Promoted code everywhere, read as an s-finite law, is its body's law. -/
@[trust_claim] theorem promote_apply {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin result)
    (safe : Safe (Syntax.Core.Code.promote body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    SFinite.ofProbability (Meaning.meaning (Syntax.Core.Code.promote body) safe input) =
      Meaning.meaning body bodySafe input := by
  rw [Meaning.meaning_apply, Meaning.meaning_apply]
  exact promoteOn_apply body safe bodySafe _

/-- Failure is safe everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.fail {result : Syntax.Type.Ty} :
    Safe (Syntax.Core.Code.fail (context := context) (result := result)) Measure.Set.univ :=
  Safe.failOn

/-- Failure everywhere is the zero law. -/
@[trust_claim] theorem fail_apply {result : Syntax.Type.Ty}
    (safe : Safe (Syntax.Core.Code.fail (context := context) (result := result)) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Code.fail (context := context) (result := result)) safe input =
      SFinite.zero (Space.Types.space result) :=
  (Meaning.meaning_apply _ safe input).trans (failOn_apply safe _)

/-- The mass of a bind everywhere is the integral, under the source's law, of
the continuation's mass at the source's value beside the environment. -/
@[trust_claim] theorem bind_mass {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context left first)
    (body : Syntax.Core.Code (first :: context) right result)
    (safe : Safe (Syntax.Core.Code.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    SFinite.mass (Space.Types.space result)
        (Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space result)
          (Meaning.meaning (Syntax.Core.Code.bind source body) safe input)) =
      Measure.lintegral
        (Space.Monad.Laws.embed left (Space.Types.space first)
          (Meaning.meaning source sourceSafe input)).val
        (fun value =>
          SFinite.mass (Space.Types.space result)
            (Space.Monad.Laws.embed right (Space.Types.space result)
              (Meaning.meaning body bodySafe (value, input)))) := by
  rw [Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe input, SFinite.mass_bind]
  rfl

/-- A probability source bound into a continuation of mass one almost surely
under it has mass one everywhere, so the bind promotes. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote_bind_ae {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob first)
    (body : Syntax.Core.Code (first :: context) .sfin result)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (almost : ∀ input,
      (SFinite.ofProbability (Meaning.meaning source sourceSafe input)).val.AEEq
        (fun value =>
          SFinite.mass (Space.Types.space result) (Meaning.meaning body bodySafe (value, input)))
        (fun _ => Real.ENNReal.one)) :
    Safe (Syntax.Core.Code.promote (Syntax.Core.Code.bind source body)) Measure.Set.univ := by
  have safe : Safe (Syntax.Core.Code.bind source body) Measure.Set.univ :=
    Meaning.bind_safe source body sourceSafe (safe_restrict body (fun _ _ => trivial) bodySafe)
  refine Safe.promote safe fun input => ⟨?_⟩
  have mass := bind_mass source body safe sourceSafe bodySafe input
  rw [SFinite.mass_apply] at mass
  refine mass.trans ((Measure.lintegral_congr_ae (almost input)).trans ?_)
  rw [Measure.lintegral_const, (SFinite.ofProbability_probability _).univ_eq_one,
    Real.ENNReal.one_mul]

/-- An s-finite source of mass one everywhere, bound into a continuation of
mass one almost surely under it, has mass one everywhere, so the bind
promotes. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote_bind_sfin_ae
    {first result : Syntax.Type.Ty} (source : Syntax.Core.Code context .sfin first)
    (body : Syntax.Core.Code (first :: context) .sfin result)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (sourceProbability : ∀ input,
      Measure.Measure.IsProbability (Meaning.meaning source sourceSafe input).val)
    (almost : ∀ input,
      (Meaning.meaning source sourceSafe input).val.AEEq
        (fun value =>
          SFinite.mass (Space.Types.space result) (Meaning.meaning body bodySafe (value, input)))
        (fun _ => Real.ENNReal.one)) :
    Safe (Syntax.Core.Code.promote (Syntax.Core.Code.bind source body)) Measure.Set.univ := by
  have safe : Safe (Syntax.Core.Code.bind source body) Measure.Set.univ :=
    Meaning.bind_safe source body sourceSafe (safe_restrict body (fun _ _ => trivial) bodySafe)
  refine Safe.promote safe fun input => ⟨?_⟩
  have mass := bind_mass source body safe sourceSafe bodySafe input
  rw [SFinite.mass_apply] at mass
  refine mass.trans ((Measure.lintegral_congr_ae (almost input)).trans ?_)
  rw [Measure.lintegral_const, (sourceProbability input).univ_eq_one, Real.ENNReal.one_mul]

/-- The Uniform draw gives every point zero mass: its law read across the
first-order comparison is the uniform law on the unit interval. -/
@[trust_claim] theorem uniform_singleton_null (input : (Space.Types.environment context).Carrier)
    (point : (Space.Types.space (.real .unitInterval)).Carrier) :
    (SFinite.ofProbability (Meaning.meaning (Syntax.Core.Uniform (context := context))
        (Safe.prim .uniform Safe.argsNil) input)).val.NullSet
      (Measure.Set.singleton point) := by
  have mapped :
      (SFinite.ofProbability (Meaning.meaning (Syntax.Core.Uniform (context := context))
              (Safe.prim .uniform Safe.argsNil) input)).val.map
            (Space.Comparison.toAtomic (Syntax.FirstOrder.real .unitInterval))
            (FirstOrder.Values.toAtomic_measurable (Syntax.FirstOrder.real .unitInterval)) =
          Measure.Real.uniform01 := by
    have read : Meaning.meaning (Syntax.Core.Uniform (context := context))
          (Safe.prim .uniform Safe.argsNil) input =
        Space.Primitive.primitiveValue .uniform
          (Meaning.meaning (Syntax.Core.Phrase.argsNil (context := context)) Safe.argsNil input) :=
      Rules.prim_apply .uniform .argsNil _ Safe.argsNil _
    rw [read]
    exact Space.Primitive.uniformLaw_toGiry
  have pulled := Measure.Measure.NullSet.preimage_of_map
    (Space.Comparison.toAtomic (Syntax.FirstOrder.real .unitInterval))
    (FirstOrder.Values.toAtomic_measurable (Syntax.FirstOrder.real .unitInterval))
    (show Measure.Measure.NullSet _
      (Measure.Set.singleton
        (Space.Comparison.toAtomic (Syntax.FirstOrder.real .unitInterval) point)) by
      rw [mapped]
      exact Measure.Real.uniform01_singleton _)
  exact pulled.mono fun {_} member =>
    congrArg (fun value => Space.Comparison.toAtomic (Syntax.FirstOrder.real .unitInterval) value)
      member

/-- The Uniform draw misses any given point almost surely.

At any typed input environment `input`, and for any fixed value `point` in
the unit interval, the semantic law of `Uniform` gives probability one to
values different from `point`. `Meaning.meaning` interprets the source
primitive, `ofProbability` views its probability law as s-finite, and `.val`
reads its underlying measure. `AE` means that the predicate fails only on a
null set, here the singleton containing `point`. The primitive's safety proof
is supplied in the statement, so no additional safety premise is required.

This is a fact about the exact continuous uniform law. It supplies the
null-point fact for a later argument about an exceptional branch. It does not
itself prove safety or a normalization identity for a surrounding program.
Finite-grid pseudorandom draws have a separate execution contract. -/
@[trust_claim] theorem uniform_ae_ne (input : (Space.Types.environment context).Carrier)
    (point : (Space.Types.space (.real .unitInterval)).Carrier) :
    (SFinite.ofProbability (Meaning.meaning (Syntax.Core.Uniform (context := context))
        (Safe.prim .uniform Safe.argsNil) input)).val.AE
      (fun value => value ≠ point) :=
  (uniform_singleton_null input point).mono fun {_} member => Classical.byContradiction member

namespace FirstOrderInterpretation

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ}

/-- A promoted first-order program has its body's kernel. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_apply
    {body : Syntax.Core.Code Γ .sfin τ}
    (i : FirstOrder.FirstOrderInterpretation e o (.promote body))
    (b : FirstOrder.FirstOrderInterpretation e o body) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = b.kernel ρ := by
  rw [FirstOrder.FirstOrderInterpretation.kernel_apply,
    FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq,
    FirstOrder.Values.lawMeasure_eq]
  exact congrArg
    (fun law => law.val.map (Space.Comparison.toAtomic o) (FirstOrder.Values.toAtomic_measurable o))
    (promote_apply body i.safe b.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))

/-- A first-order body whose kernel is a probability at every raw environment
promotes. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promote
    {body : Syntax.Core.Code Γ .sfin τ} (b : FirstOrder.FirstOrderInterpretation e o body)
    (probability : ∀ ρ, Measure.Measure.IsProbability (b.kernel ρ)) :
    FirstOrder.FirstOrderInterpretation e o (.promote body) :=
  ⟨Safe.promote b.safe fun input => by
    have read := probability (FirstOrder.Values.toAtomicEnvironment e input)
    rw [FirstOrder.FirstOrderInterpretation.kernel_apply,
      FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment,
      FirstOrder.Values.lawMeasure_eq] at read
    exact probability_of_map read⟩

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Safe.Promote
