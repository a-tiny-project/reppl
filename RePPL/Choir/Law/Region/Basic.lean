module

public import RePPL.Choir.Law.Region.Answers
public import RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space
open Probability Probability.QuasiBorel

/-- A returned value carries the density at that value as its mass. Both
readings stay on the caller's region, including at zero density. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_ret {context : Ctx} {result : Ty}
    (value : Val context result) (density : Val (result :: context) (.real .nonneg)) :
    Dialect.Region.Answers (Phrase.ret value) density
      (density.instantiate value, Phrase.ret value) := by
  intro scope sourceSafe densitySafe
  obtain ⟨massSafe, mass⟩ :=
    Region.instantiate_safe density value sourceSafe.ret_value densitySafe
  refine ⟨massSafe, sourceSafe, fun input => ?_⟩
  simp only [ret_apply, Laws.embed_unit, SFinite.weight_pure]
  rw [mass input]
  rfl

/-- Reweighting commutes with scaling, including a zero factor. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.weight_scale
    {target : Space SFinite.realSource} (density : Hom target SFinite.weightSpace)
    (factor : Real.ENNReal) (law : SFinite.Law target) :
    SFinite.weight density (SFinite.scale target (factor, law)) =
      SFinite.scale target (factor, SFinite.weight density law) := by
  rw [SFinite.scale_apply, SFinite.weight_bind, SFinite.scale_apply]
  rfl

/-- A score's mass is its weight times the density at unit. No positive-mass
premise is needed for the returned unit sampler.

`Answers source density (mass, sampler)` says that, on every input region
where the source and nonnegative density have a meaning, the constructed mass
and probability sampler also have meanings, and the density-weighted source
law equals that mass times the sampler's law. Here `score weight` returns
unit, so the constructed mass is `weight` multiplied by `density` evaluated
at unit, and the sampler deterministically returns unit. The weight may be
zero. The semantic safety requirements are quantified inside `Answers`. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_score {context : Ctx}
    (weight : Val context (.real .nonneg)) (density : Val (.unit :: context) (.real .nonneg)) :
    Dialect.Region.Answers (Phrase.score weight) density
      (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) weight
          (density.instantiate Phrase.unit),
        Phrase.ret Phrase.unit) := by
  intro scope sourceSafe densitySafe
  have weightSafe : Safe weight scope := sourceSafe.score_weight
  have unitSafe : Safe (context := context) Phrase.unit scope := Safe.unit
  obtain ⟨readSafe, read⟩ := Region.instantiate_safe density Phrase.unit unitSafe densitySafe
  have massSafe : Safe
      (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) weight
        (density.instantiate Phrase.unit))
      scope := Safe.binary _ weightSafe readSafe
  refine ⟨massSafe, Safe.ret unitSafe, fun input => ?_⟩
  have mass : meaningOn (density.instantiate Phrase.unit) scope readSafe input =
      meaningOn density (scope.extend .unit) densitySafe (scope.extendMap .unit ((), input)) :=
    read input
  have scored : Laws.embed .sfin (Types.space .unit)
        (meaningOn (Phrase.score weight) scope sourceSafe input) =
      SFinite.scale (Types.space .unit)
        (Real.ENNReal.finite (meaningOn weight scope weightSafe input),
          SFinite.pure (Types.space .unit) ()) := by
    rw [scoreOn_apply weight sourceSafe weightSafe]
    exact (scoreValue_apply _).trans (SFinite.scale_pure _ _).symm
  dsimp only [Prod.fst, Prod.snd]
  simp only [scored, ret_apply, Laws.embed_unit]
  rw [Dialect.Region.weight_scale, SFinite.weight_pure, SFinite.scale_scale]
  apply congrArg
    (fun factor => SFinite.scale (Types.space .unit) (factor, SFinite.pure (Types.space .unit) ()))
  rw [binaryOn_apply _ _ _ massSafe weightSafe readSafe]
  change _ = Real.ENNReal.finite (BinaryOp.eval Carrier.Base.base
    (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
    (meaningOn weight scope weightSafe input)
    (meaningOn (density.instantiate Phrase.unit) scope readSafe input))
  rw [mass]
  exact Real.ENNReal.finite_mul_finite _ _

/-- Lifting a probability region only changes its grade; its mass and
sampler answer the same weighted s-finite law. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_lift {context : Ctx} {result : Ty}
    (body : Code context .prob result) (density : Val (result :: context) (.real .nonneg))
    (built : Dialect.Region.Built context result)
    (answers : Dialect.Region.Answers body density built) :
    Dialect.Region.Answers (Phrase.lift body) density built := by
  intro scope sourceSafe densitySafe
  obtain ⟨massSafe, samplerSafe, law⟩ := answers scope sourceSafe.lift_body densitySafe
  refine ⟨massSafe, samplerSafe, fun input => ?_⟩
  rw [lift_apply]
  exact law input

private theorem _root_.RePPL.Choir.Dialect.Region.ignored_some {context : Ctx} {bound : Ty}
    {density : Val (bound :: context) (.real .nonneg)} {outer : Val context (.real .nonneg)}
    (found : Dialect.Region.ignored density = some outer) :
    Syntax.Binding.PartialRenaming.dropHead? density = some outer ∧ outer.admitted = true := by
  unfold Dialect.Region.ignored at found
  cases dropped : Syntax.Binding.PartialRenaming.dropHead? density with
  | none => rw [dropped] at found; cases found
  | some candidate =>
      rw [dropped] at found
      change (if candidate.admitted then some candidate else none) = some outer at found
      split at found
      · cases found
        exact ⟨rfl, by assumption⟩
      · cases found

/-- The factor returned by the ignored-density recognizer is pure. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.ignored_pure {context : Ctx} {bound : Ty}
    {density : Val (bound :: context) (.real .nonneg)} {outer : Val context (.real .nonneg)}
    (found : Dialect.Region.ignored density = some outer) : Pure outer :=
  (Dialect.Region.ignored_some found).2

/-- A recognized ignored density is the weakening of its returned factor. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.ignored_weaken {context : Ctx} {bound : Ty}
    {density : Val (bound :: context) (.real .nonneg)} {outer : Val context (.real .nonneg)}
    (found : Dialect.Region.ignored density = some outer) : outer.weaken bound = density :=
  Syntax.Binding.PartialRenaming.weaken_of_dropHead? (Dialect.Region.ignored_some found).1

/-- A probability source whose result the density ignores samples itself.
The density's syntactic purity derives its safety on the caller's region. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_ignored {context : Ctx}
    {result : Ty} (code : Code context .prob result)
    (density : Val (result :: context) (.real .nonneg)) (outer : Val context (.real .nonneg))
    (found : Dialect.Region.ignored density = some outer) :
    Dialect.Region.Answers code density (outer, code) := by
  obtain ⟨dropped, pure⟩ := Dialect.Region.ignored_some found
  have weakened := Syntax.Binding.PartialRenaming.weaken_of_dropHead? dropped
  subst density
  intro scope sourceSafe densitySafe
  have outerSafe := of_pure pure scope
  refine ⟨outerSafe, sourceSafe, fun input => ?_⟩
  rw [Dialect.Region.densityAt_weaken outer scope outerSafe densitySafe input, SFinite.weight_const]

end RePPL.Choir.Region
