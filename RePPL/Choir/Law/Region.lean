import RePPL.Choir.Region
import RePPL.Choir.Law.Thunk
import RePPL.Ch.HigherOrder.Laws
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.Finite.Sound.Enumerate
import Problib.Measure.Integral.Density.Zero
import Trust.Claim

/-! The law of a finite measure region's builders.

`Answers` says what `build` returns for code: for every interpretable source and
density, the mass and the sampler have meanings, and at every environment the
source's law reweighted by the density is the mass times the sampler's law.
Laws are read as s-finite laws through `Laws.embed`, so both grades share the
statement, and the equation holds between represented laws, so it determines
the underlying measures (`sample_measure`). Nothing assumes a positive mass: at
mass zero the equation says the reweighted law is zero.

`build_answers` proves it for every phrase `build` accepts, one constructor at a
time. A bind reweights its source by the body's mass (`SFinite.bind_weight`),
which is the bind case of Astra's `μ_s.bind (x ↦ B(x)·P_b(x)) = M_s·(P_s.bind P_b)`.
The body reads the outer density through `lift`, which keeps the result at the
head and inserts the bound value below it (`densityAt_lift`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.QuasiBorel

/-! ### Densities -/

/-- A nonnegative weight read as an extended weight, the embedding `score` reads. -/
noncomputable def weightOf : Hom (space .nnreal) SFinite.weightSpace :=
  Hom.ofMeasurable (Measure.Space.comap_map Real.ENNReal.finite Measure.ennrealBorel)

@[trust_claim] theorem weightOf_apply (value : (space .nnreal).Carrier) :
    weightOf value = Real.ENNReal.finite value :=
  rfl

/-- A density's weight on a result, at one environment. -/
noncomputable def densityAt {context : Ctx} {result : Ty} (density : Val (result :: context) .nnreal)
    (interpretable : Interpretable density) (input : (environment context).Carrier) :
    Hom (space result) SFinite.weightSpace :=
  Hom.comp weightOf (Hom.comp (interpret density interpretable)
    (Space.pair (Hom.identity (space result)) (Hom.constant (space result) (environment context) input)))

@[trust_claim] theorem densityAt_apply {context : Ctx} {result : Ty}
    (density : Val (result :: context) .nnreal) (interpretable : Interpretable density)
    (input : (environment context).Carrier) (point : (space result).Carrier) :
    densityAt density interpretable input point =
      Real.ENNReal.finite (interpret density interpretable (point, input)) :=
  rfl

/-- The outer density read under a new binder below the result: lifting the
weakening keeps the result at the head, so the weight ignores the bound value. -/
@[trust_claim] theorem densityAt_lift {context : Ctx} {bound result : Ty}
    (density : Val (result :: context) .nnreal) (interpretable : Interpretable density)
    (lifted : Interpretable (density.rename (Renaming.lift (Renaming.weaken bound))))
    (point : (space bound).Carrier) (input : (environment context).Carrier) :
    densityAt (density.rename (Renaming.lift (Renaming.weaken bound))) lifted (point, input) =
      densityAt density interpretable input := by
  apply Hom.ext
  intro value
  exact congrArg Real.ENNReal.finite
    (interpret_rename_at density interpretable _ lifted (value, (point, input)) (value, input)
      (renamed_agreement (Renaming.weaken bound) (point, input) input (fun _ => rfl) value))

/-- A density that drops its newest binder weighs every result alike. -/
@[trust_claim] theorem densityAt_weaken {context : Ctx} {result : Ty}
    (outer : Val context .nnreal) (interpretable : Interpretable outer)
    (weakened : Interpretable (outer.rename (Renaming.weaken result)))
    (input : (environment context).Carrier) :
    densityAt (outer.rename (Renaming.weaken result)) weakened input =
      Hom.constant (space result) SFinite.weightSpace
        (Real.ENNReal.finite (interpret outer interpretable input)) := by
  apply Hom.ext
  intro point
  exact congrArg Real.ENNReal.finite
    (interpret_rename_at outer interpretable (Renaming.weaken result) weakened (point, input) input
      (fun _ => rfl))

/-- The density one weighs every result by one. -/
@[trust_claim] theorem densityAt_one {context : Ctx} {result : Ty}
    (interpretable : Interpretable (one (context := result :: context)))
    (input : (environment context).Carrier) :
    densityAt (one (context := result :: context)) interpretable input =
      Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one := by
  apply Hom.ext
  intro point
  exact congrArg Real.ENNReal.finite Real.NNReal.ofRat_one

/-! ### What the builders answer for -/

/-- At code, for an interpretable source and density: the mass and sampler
have meanings, and at every environment the source's law reweighted by the
density is the mass times the sampler's law. Values and argument tuples are
never built. -/
def Answers {context : Ctx} : {judgment : Judgment} → Phrase context judgment →
    Val (produces judgment :: context) .nnreal → Built context (produces judgment) → Prop
  | .code grade result, phrase, density, built =>
      ∀ (interpretable : Interpretable phrase) (densityInterpretable : Interpretable density),
        ∃ (massInterpretable : Interpretable built.1)
          (samplerInterpretable : Interpretable built.2),
          ∀ input, SFinite.weight (densityAt (result := result) density densityInterpretable input)
              (Laws.embed grade (space result) (interpret phrase interpretable input)) =
            SFinite.scale (space result)
              (Real.ENNReal.finite (interpret built.1 massInterpretable input),
                Laws.embed .prob (space result) (interpret built.2 samplerInterpretable input))
  | .val _, _, _, _ => True
  | .args _, _, _, _ => True

/-! ### Small algebra -/

private theorem bound {α β : Type} {option : Option α} {next : α → Option β} {result : β}
    (built : option.bind next = some result) : ∃ value, option = some value ∧ next value = some result := by
  cases option with
  | none => cases built
  | some value => exact ⟨value, rfl, built⟩

private theorem mapped {α β : Type} {option : Option α} {next : α → β} {result : β}
    (built : option.map next = some result) : ∃ value, option = some value ∧ next value = result := by
  cases option with
  | none => cases built
  | some value => exact ⟨value, rfl, Option.some.inj built⟩

/-- What `recognized` returns is a library call's build or `otherwise`'s. -/
theorem recognized_cases {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    {density : Val (produces judgment :: context) .nnreal}
    {otherwise : Unit → Option (Built context (produces judgment))}
    {built : Built context (produces judgment)}
    (found : recognized phrase density otherwise = some built) :
    (∃ call : RePPL.Distributions.Categorical.Call phrase, built = called call density) ∨
      otherwise () = some built := by
  unfold recognized at found
  revert found
  cases (if fewLanes (produces judgment) then RePPL.Distributions.Categorical.call? phrase
      else none) with
  | some call => intro found; exact Or.inl ⟨call, (Option.some.inj found).symm⟩
  | none => intro found; exact Or.inr found

theorem ignored_some {context : Ctx} {bound : Ty} {density : Val (bound :: context) .nnreal}
    {outer : Val context .nnreal} (found : ignored density = some outer) :
    Finite.dropHead? density = some outer ∧ outer.admitted = true := by
  unfold ignored at found
  cases dropped : Finite.dropHead? density with
  | none => rw [dropped] at found; cases found
  | some candidate =>
      rw [dropped] at found
      change (if candidate.admitted then some candidate else none) = some outer at found
      split at found
      next pure =>
        cases found
        exact ⟨rfl, pure⟩
      next => cases found

/-- Reweighting commutes with scaling. -/
@[trust_claim] theorem weight_scale {space : Space SFinite.realSource}
    (density : Hom space SFinite.weightSpace) (factor : Real.ENNReal) (law : SFinite.Law space) :
    SFinite.weight density (SFinite.scale space (factor, law)) =
      SFinite.scale space (factor, SFinite.weight density law) := by
  rw [SFinite.scale_apply, SFinite.weight_bind, SFinite.scale_apply]
  rfl

/-- The quotient value is the numerator over the denominator. -/
@[trust_claim] theorem quotient_value (numerator denominator : Real.NNReal) :
    Semantics.base.toNNReal (Semantics.base.realDiv (Semantics.base.nnrealToReal numerator)
        (Semantics.base.nnrealToReal denominator)) =
      Real.NNReal.div numerator denominator := by
  apply Real.NNReal.ext
  show Real.NNReal.toReal (Real.NNReal.ofReal (Real.Construction.Dedekind.div
      (Real.NNReal.toReal numerator) (Real.NNReal.toReal denominator))) = _
  rw [Real.NNReal.toReal_ofReal (value := Real.Construction.Dedekind.div
      (Real.NNReal.toReal numerator) (Real.NNReal.toReal denominator))
      (Real.Construction.Dedekind.div_nonnegative numerator.property denominator.property),
    Real.NNReal.toReal_div]

/-- Dividing by a value is multiplying by its reciprocal. -/
@[trust_claim] theorem div_eq_reciprocal_mul (numerator denominator : Real.NNReal) :
    Real.NNReal.div numerator denominator =
      Real.NNReal.mul (Real.NNReal.div Real.NNReal.one denominator) numerator := by
  apply Real.NNReal.ext
  rw [Real.NNReal.toReal_mul, Real.NNReal.toReal_div, Real.NNReal.toReal_div, Real.NNReal.toReal_one,
    Real.Construction.Dedekind.div_eq_mul_inverse, Real.Construction.Dedekind.div_eq_mul_inverse,
    Real.Construction.Dedekind.one_mul, Real.Construction.Dedekind.mul_comm]

/-! ### Constructor by constructor -/

@[trust_claim] theorem answers_ret {context : Ctx} {result : Ty} (value : Val context result)
    (density : Val (result :: context) .nnreal) :
    Answers (Phrase.ret value) density (density.instantiate value, Phrase.ret value) := by
  intro interpretable densityInterpretable
  have massInterpretable : Interpretable (density.instantiate value) :=
    Interpretable.subst densityInterpretable _ (SubstitutionInterpretable.single interpretable)
  refine ⟨massInterpretable, interpretable, fun input => ?_⟩
  have mass : interpret (density.instantiate value) massInterpretable input =
      interpret density densityInterpretable (interpret value interpretable input, input) :=
    interpret_subst_at density densityInterpretable (RePPL.Ch.Substitution.single value)
      (SubstitutionInterpretable.single interpretable) massInterpretable input _
      (single_agreement value interpretable input)
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.weight_pure, mass]
  rfl

@[trust_claim] theorem answers_score {context : Ctx} (weight : Val context .nnreal)
    (density : Val (.unit :: context) .nnreal) :
    Answers (Phrase.score weight) density
      (Phrase.nnrealMul weight (density.instantiate Phrase.unit), Phrase.ret Phrase.unit) := by
  intro interpretable densityInterpretable
  have unitInterpretable : Interpretable (context := context) Phrase.unit := trivial
  have read : Interpretable (density.instantiate Phrase.unit) :=
    Interpretable.subst densityInterpretable _ (SubstitutionInterpretable.single unitInterpretable)
  refine ⟨⟨interpretable, read⟩, unitInterpretable, fun input => ?_⟩
  have mass : interpret (density.instantiate Phrase.unit) read input =
      interpret density densityInterpretable ((), input) :=
    interpret_subst_at density densityInterpretable (RePPL.Ch.Substitution.single Phrase.unit)
      (SubstitutionInterpretable.single unitInterpretable) read input _
      (single_agreement Phrase.unit unitInterpretable input)
  have scored : Laws.embed .sfin (space .unit) (interpret (Phrase.score weight) interpretable input) =
      SFinite.scale (space .unit)
        (Real.ENNReal.finite (interpret weight interpretable input), SFinite.pure (space .unit) ()) :=
    (scoreValue_apply _).trans (SFinite.scale_pure _ _).symm
  have returned : Laws.embed .prob (space .unit)
      (interpret (Phrase.ret (context := context) Phrase.unit) unitInterpretable input) =
        SFinite.pure (space .unit) () :=
    Laws.embed_unit .prob _
  rw [scored, returned, weight_scale, SFinite.weight_pure, SFinite.scale_scale]
  apply congrArg (fun factor => SFinite.scale (space .unit) (factor, SFinite.pure (space .unit) ()))
  show _ = Real.ENNReal.finite (Semantics.base.nnrealMul (interpret weight interpretable input)
    (interpret (density.instantiate Phrase.unit) read input))
  rw [mass]
  exact Real.ENNReal.finite_mul_finite _ _

/-- A probability code whose result nothing weighs: the density is the factor
it drops, and the code samples itself. -/
@[trust_claim] theorem answers_ignored {context : Ctx} {result : Ty} (code : Code context .prob result)
    (density : Val (result :: context) .nnreal) (outer : Val context .nnreal)
    (found : ignored density = some outer) : Answers code density (outer, code) := by
  obtain ⟨dropped, pure⟩ := ignored_some found
  have weakened := Finite.weaken_of_dropHead? dropped
  subst weakened
  intro interpretable densityInterpretable
  have outerInterpretable : Interpretable outer := Interpretable.of_pure pure
  refine ⟨outerInterpretable, interpretable, fun input => ?_⟩
  rw [densityAt_weaken outer outerInterpretable densityInterpretable input, SFinite.weight_const]

@[trust_claim] theorem answers_bind {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Code context left first) (body : Code (first :: context) right result)
    (density : Val (result :: context) .nnreal) (continued : Built (first :: context) result)
    (started : Built context first)
    (bodyAnswers : Answers body (density.rename (Renaming.lift (Renaming.weaken first))) continued)
    (sourceAnswers : Answers source continued.1 started) :
    Answers (Phrase.bind source body) density
      (started.1, Phrase.bind (left := .prob) (right := .prob) started.2 continued.2) := by
  intro interpretable densityInterpretable
  obtain ⟨bodyMass, bodySampler, bodyLaw⟩ :=
    bodyAnswers interpretable.2 (Interpretable.rename densityInterpretable _)
  obtain ⟨mass, sampler, sourceLaw⟩ := sourceAnswers interpretable.1 bodyMass
  refine ⟨mass, ⟨sampler, bodySampler⟩, fun input => ?_⟩
  have kernel : Hom.comp (SFinite.weight (densityAt density densityInterpretable input))
      (Hom.comp (Laws.embed right (space result))
        (Hom.comp (interpret body interpretable.2)
          (Space.pair (Hom.identity (space first))
            (Hom.constant (space first) (environment context) input)))) =
      Hom.comp (SFinite.scale (space result))
        (Space.pair (densityAt continued.1 bodyMass input)
          (Hom.comp (Laws.embed .prob (space result))
            (Hom.comp (interpret continued.2 bodySampler)
              (Space.pair (Hom.identity (space first))
                (Hom.constant (space first) (environment context) input))))) := by
    apply Hom.ext
    intro point
    have law := bodyLaw (point, input)
    rw [densityAt_lift density densityInterpretable _ point input] at law
    exact law
  calc SFinite.weight (densityAt density densityInterpretable input)
        (Laws.embed (Grade.join left right) (space result)
          (interpret (Phrase.bind source body) interpretable input))
      = SFinite.weight (densityAt density densityInterpretable input)
          (SFinite.bind (Laws.embed left (space first) (interpret source interpretable.1 input))
            (Hom.comp (Laws.embed right (space result))
              (Hom.comp (interpret body interpretable.2)
                (Space.pair (Hom.identity (space first))
                  (Hom.constant (space first) (environment context) input))))) :=
        congrArg (SFinite.weight (densityAt density densityInterpretable input))
          (interpret_bind_embed source body interpretable input)
    _ = SFinite.bind (Laws.embed left (space first) (interpret source interpretable.1 input))
          (Hom.comp (SFinite.weight (densityAt density densityInterpretable input))
            (Hom.comp (Laws.embed right (space result))
              (Hom.comp (interpret body interpretable.2)
                (Space.pair (Hom.identity (space first))
                  (Hom.constant (space first) (environment context) input))))) :=
        SFinite.weight_bind _ _ _
    _ = SFinite.bind (Laws.embed left (space first) (interpret source interpretable.1 input))
          (Hom.comp (SFinite.scale (space result))
            (Space.pair (densityAt continued.1 bodyMass input)
              (Hom.comp (Laws.embed .prob (space result))
                (Hom.comp (interpret continued.2 bodySampler)
                  (Space.pair (Hom.identity (space first))
                    (Hom.constant (space first) (environment context) input)))))) := by
        rw [kernel]
    _ = SFinite.bind (SFinite.weight (densityAt continued.1 bodyMass input)
            (Laws.embed left (space first) (interpret source interpretable.1 input)))
          (Hom.comp (Laws.embed .prob (space result))
            (Hom.comp (interpret continued.2 bodySampler)
              (Space.pair (Hom.identity (space first))
                (Hom.constant (space first) (environment context) input)))) :=
        (SFinite.bind_weight _ _ _).symm
    _ = SFinite.bind (SFinite.scale (space first)
            (Real.ENNReal.finite (interpret started.1 mass input),
              Laws.embed .prob (space first) (interpret started.2 sampler input)))
          (Hom.comp (Laws.embed .prob (space result))
            (Hom.comp (interpret continued.2 bodySampler)
              (Space.pair (Hom.identity (space first))
                (Hom.constant (space first) (environment context) input)))) := by
        rw [sourceLaw input]
    _ = SFinite.scale (space result)
          (Real.ENNReal.finite (interpret started.1 mass input),
            SFinite.bind (Laws.embed .prob (space first) (interpret started.2 sampler input))
              (Hom.comp (Laws.embed .prob (space result))
                (Hom.comp (interpret continued.2 bodySampler)
                  (Space.pair (Hom.identity (space first))
                    (Hom.constant (space first) (environment context) input))))) :=
        (SFinite.scale_bind _ _ _).symm
    _ = SFinite.scale (space result)
          (Real.ENNReal.finite (interpret started.1 mass input),
            Laws.embed .prob (space result)
              (interpret (Phrase.bind (left := .prob) (right := .prob) started.2 continued.2)
                ⟨sampler, bodySampler⟩ input)) :=
        congrArg (fun law => SFinite.scale (space result)
            (Real.ENNReal.finite (interpret started.1 mass input), law))
          (interpret_bind_embed started.2 continued.2 ⟨sampler, bodySampler⟩ input).symm

/-- A case split on a value, at one environment, is the branch the value selects. -/
@[trust_claim] theorem interpret_sumCases_at {context : Ctx} {left right : Ty} {judgment : Judgment}
    (scrutinee : Val context (.sum left right)) (first : Phrase (left :: context) judgment)
    (second : Phrase (right :: context) judgment) (scrutineeInterpretable : Interpretable scrutinee)
    (firstInterpretable : Interpretable first) (secondInterpretable : Interpretable second)
    (input : (environment context).Carrier) :
    HigherOrder.sumCases (interpret scrutinee scrutineeInterpretable)
        (interpret first firstInterpretable) (interpret second secondInterpretable) input =
      match interpret scrutinee scrutineeInterpretable input with
      | .inl value => interpret first firstInterpretable (value, input)
      | .inr value => interpret second secondInterpretable (value, input) :=
  sumCases_apply _ _ _ input

@[trust_claim] theorem answers_sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Val context (.sum left right)) (first : Code (left :: context) grade result)
    (second : Code (right :: context) grade result) (density : Val (result :: context) .nnreal)
    (leftBuilt : Built (left :: context) result) (rightBuilt : Built (right :: context) result)
    (firstAnswers : Answers first (density.rename (Renaming.lift (Renaming.weaken left))) leftBuilt)
    (secondAnswers : Answers second (density.rename (Renaming.lift (Renaming.weaken right))) rightBuilt) :
    Answers (Phrase.sumCases scrutinee first second) density
      (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1,
        Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2) := by
  intro interpretable densityInterpretable
  obtain ⟨scrutineeInterpretable, firstInterpretable, secondInterpretable⟩ := interpretable
  obtain ⟨leftMass, leftSampler, leftLaw⟩ :=
    firstAnswers firstInterpretable (Interpretable.rename densityInterpretable _)
  obtain ⟨rightMass, rightSampler, rightLaw⟩ :=
    secondAnswers secondInterpretable (Interpretable.rename densityInterpretable _)
  refine ⟨⟨scrutineeInterpretable, leftMass, rightMass⟩,
    ⟨scrutineeInterpretable, leftSampler, rightSampler⟩, fun input => ?_⟩
  change SFinite.weight (densityAt density densityInterpretable input)
      (Laws.embed grade (space result)
        (HigherOrder.sumCases (interpret scrutinee scrutineeInterpretable)
          (interpret first firstInterpretable) (interpret second secondInterpretable) input)) =
    SFinite.scale (space result)
      (Real.ENNReal.finite (HigherOrder.sumCases (interpret scrutinee scrutineeInterpretable)
          (interpret leftBuilt.1 leftMass) (interpret rightBuilt.1 rightMass) input),
        Laws.embed .prob (space result)
          (HigherOrder.sumCases (interpret scrutinee scrutineeInterpretable)
            (interpret leftBuilt.2 leftSampler) (interpret rightBuilt.2 rightSampler) input))
  rw [interpret_sumCases_at, interpret_sumCases_at, interpret_sumCases_at]
  generalize interpret scrutinee scrutineeInterpretable input = selected
  cases selected with
  | inl value =>
      have law := leftLaw (value, input)
      rw [densityAt_lift density densityInterpretable _ value input] at law
      exact law
  | inr value =>
      have law := rightLaw (value, input)
      rw [densityAt_lift density densityInterpretable _ value input] at law
      exact law

/-! ### Categorical sources -/

section Categorical

open RePPL.Distributions.Categorical (laneWeights laneDraw_categorical reduce_laneTotal
  laneTotal_test_zero laneTotal_test_positive)

/-- The lanes read as the lane index's measurable space, along the identity. -/
theorem lanes_measurable (count : Nat) :
    Measure.MeasurableMap (Measure.Space.discrete (Shape.Index [count]))
      (space (.index [count])).toMeasurable (fun lane => lane) := by
  rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real
    (Semantics.FirstOrder.standardBorel (Semantics.FirstOrder.index [count]))]
  exact Measure.MeasurableMap.identity _

/-- A categorical law is the lane draw at its weights, carried to the lane
index along the identity. -/
@[trust_claim] theorem embed_categorical (count : Nat) [NeZero count]
    (weights : (space (.tensor [count] .nnreal)).Carrier) :
    (Laws.embed .prob (space (.index [count])) (categoricalValue count weights)).val =
      (Semantics.laneDraw count fun lane => weights lane).map (fun lane => lane)
        (lanes_measurable count) :=
  Measure.Measure.content_ext fun _ _ => rfl

/-- A categorical draw at its weight tuple, read as the lane draw. -/
@[trust_claim] theorem embed_prim_categorical {context : Ctx} (count : Nat) (nonzero : NeZero count)
    {positive : Bool}
    (weights : Val context (.tensor [count] .nnreal))
    (interpretable : Interpretable
      (Phrase.prim (.categorical count nonzero positive) (Phrase.argsCons weights Phrase.argsNil)))
    (input : (environment context).Carrier) :
    (Laws.embed .prob (space (.index [count]))
        (interpret (Phrase.prim (.categorical count nonzero positive) (Phrase.argsCons weights Phrase.argsNil))
          interpretable input)).val =
      (Semantics.laneDraw count fun lane => interpret weights interpretable.1 input lane).map
        (fun lane => lane) (lanes_measurable count) :=
  @embed_categorical count nonzero (interpret weights interpretable.1 input)

/-- A finite sum of nonnegative values is zero only when each listed value is. -/
private theorem listSum_vanishes {ι : Type} (values : ι → Real.NNReal) :
    ∀ (items : List ι), Real.NNReal.additiveLaws.listSum (items.map values) = Real.NNReal.zero →
      ∀ item, item ∈ items → values item = Real.NNReal.zero
  | [], _, _, member => nomatch member
  | head :: tail, total, item, member => by
      have split := Real.NNReal.add_eq_zero_iff.mp total
      cases member with
      | head => exact split.1
      | tail _ later => exact listSum_vanishes values tail split.2 item later

/-- Weighting a lane draw by a density on its lanes: the tilted weights' total
over the total of the weights the draw reads, times the draw from the tilted
weights. At tilted total zero both sides are zero. -/
@[trust_claim] theorem withDensity_laneDraw (count : Nat) [NeZero count]
    (weights density : Shape.Index [count] → Real.NNReal) :
    (Semantics.laneDraw count weights).withDensity
        (fun lane => Real.ENNReal.finite (density lane)) =
      Measure.Measure.smul (Real.ENNReal.finite (Real.NNReal.div
          (Semantics.laneTotal count fun lane =>
            Real.NNReal.mul (laneWeights count weights lane) (density lane))
          (Semantics.laneTotal count (laneWeights count weights))))
        (Semantics.laneDraw count fun lane =>
          Real.NNReal.mul (laneWeights count weights lane) (density lane)) := by
  rw [laneDraw_categorical count weights]
  by_cases zero : Semantics.laneTotal count (fun lane =>
      Real.NNReal.mul (laneWeights count weights lane) (density lane)) = Real.NNReal.zero
  · rw [zero, Real.NNReal.zero_div]
    refine Eq.trans ?_ (Measure.Measure.zero_smul _).symm
    apply Measure.Measure.ext
    intro set setMeasurable
    rw [Measure.Measure.withDensity_apply _ _ setMeasurable,
      ← Measure.lintegral_indicator _ _ setMeasurable, Analysis.lintegral_categorical,
      Measure.Measure.zero_apply]
    refine Real.ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun lane listed => ?_
    have product := listSum_vanishes _ _ zero lane listed
    cases Real.NNReal.mul_eq_zero_iff.mp product with
    | inl unread =>
        show Real.ENNReal.mul (Real.ENNReal.finite (Real.NNReal.div (laneWeights count weights lane)
          _)) _ = Real.ENNReal.zero
        rw [unread, Real.NNReal.zero_div]
        exact Real.ENNReal.zero_mul _
    | inr unweighed =>
        by_cases member : set lane
        · rw [Measure.ennrealIndicator_of_mem member]
          show Real.ENNReal.mul _ (Real.ENNReal.finite (density lane)) = Real.ENNReal.zero
          rw [unweighed]
          exact Real.ENNReal.mul_zero _
        · rw [Measure.ennrealIndicator_of_not_mem member]
          exact Real.ENNReal.mul_zero _
  · rw [Semantics.laneDraw_positive count _ zero]
    exact Analysis.withDensity_categorical _ _ _ zero

/-- The weight the tilt reads at a lane is the weight the draw reads there. -/
theorem interpret_lane {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) (interpretable : Interpretable weights)
    (laneInterpretable : Interpretable (lane weights)) (input : (environment context).Carrier)
    (index : Shape.Index [count]) :
    interpret (lane weights) laneInterpretable (index, input) =
      laneWeights count (fun other => interpret weights interpretable input other) index := by
  have totalInterpretable : Interpretable
      ((Phrase.reduce .sum .nnreal weights).weaken (.index [count])) :=
    Interpretable.rename (phrase := Phrase.reduce .sum .nnreal weights) interpretable _
  have entryInterpretable : Interpretable (weights.weaken (.index [count])) :=
    Interpretable.rename interpretable _
  have total : interpret ((Phrase.reduce .sum .nnreal weights).weaken (.index [count]))
      totalInterpretable (index, input) =
      Semantics.laneTotal count (fun other => interpret weights interpretable input other) :=
    (interpret_rename_at (Phrase.reduce .sum .nnreal weights) interpretable
      (Renaming.weaken (.index [count])) totalInterpretable (index, input) input
      (fun _ => rfl)).trans (reduce_laneTotal count _)
  have entry : interpret (weights.weaken (.index [count])) entryInterpretable (index, input) =
      interpret weights interpretable input :=
    interpret_rename_at weights interpretable (Renaming.weaken (.index [count]))
      entryInterpretable (index, input) input (fun _ => rfl)
  have shape : interpret (lane weights) laneInterpretable (index, input) =
      bif Semantics.base.realLt (Semantics.base.realLiteral 0)
        (Semantics.base.nnrealToReal (interpret
          ((Phrase.reduce .sum .nnreal weights).weaken (.index [count])) totalInterpretable
          (index, input)))
      then interpret (weights.weaken (.index [count])) entryInterpretable (index, input) index
      else interpret (one (context := .index [count] :: context)) trivial (index, input) :=
    rfl
  rw [shape, total, entry]
  unfold laneWeights
  split
  · rw [laneTotal_test_zero count _ ‹_›]
    exact Real.NNReal.ofRat_one
  · rw [laneTotal_test_positive count _ ‹_›]
    rfl

/-- A categorical source under a density, at its weight tuple. -/
@[trust_claim] theorem answers_categorical_weights {context : Ctx} (count : Nat)
    (nonzero : NeZero count) {positive : Bool} (weights : Val context (.tensor [count] .nnreal))
    (density : Val (.index [count] :: context) .nnreal) :
    Answers (Phrase.prim (.categorical count nonzero positive) (Phrase.argsCons weights Phrase.argsNil))
      density (categorical count nonzero weights density) := by
  intro interpretable densityInterpretable
  have weightsInterpretable : Interpretable weights := interpretable.1
  have laneInterpretable : Interpretable (lane weights) :=
    ⟨⟨trivial, Interpretable.rename (phrase := Phrase.reduce .sum .nnreal weights)
        weightsInterpretable _⟩,
      ⟨Interpretable.rename weightsInterpretable _, trivial⟩, trivial⟩
  have tiltInterpretable : Interpretable (tilt weights density) :=
    ⟨laneInterpretable, densityInterpretable⟩
  refine ⟨⟨tiltInterpretable, laneInterpretable⟩, ⟨tiltInterpretable, trivial⟩, fun input => ?_⟩
  let read : Shape.Index [count] → Real.NNReal :=
    fun other => interpret weights weightsInterpretable input other
  let weigh : Shape.Index [count] → Real.NNReal :=
    fun other => interpret density densityInterpretable (other, input)
  have lanes : (fun index => interpret (lane weights) laneInterpretable (index, input)) =
      laneWeights count read :=
    funext (interpret_lane weights weightsInterpretable laneInterpretable input)
  have tilted : (fun index => interpret (tilt weights density) tiltInterpretable input index) =
      fun index => Real.NNReal.mul (laneWeights count read index) (weigh index) := by
    funext index
    show Semantics.base.nnrealMul (interpret (lane weights) laneInterpretable (index, input))
      (weigh index) = _
    rw [interpret_lane weights weightsInterpretable laneInterpretable input index]
    rfl
  have tiltedTotal : Semantics.base.nnrealReduce (shape := [count]) .sum
      (fun index => interpret (tilt weights density) tiltInterpretable input index) =
      Semantics.laneTotal count
        (fun index => Real.NNReal.mul (laneWeights count read index) (weigh index)) :=
    (congrArg (fun tensor => Semantics.base.nnrealReduce (shape := [count]) .sum tensor)
      tilted).trans (reduce_laneTotal count _)
  have readTotal : Semantics.base.nnrealReduce (shape := [count]) .sum
      (fun index => interpret (lane weights) laneInterpretable (index, input)) =
      Semantics.laneTotal count (laneWeights count read) :=
    (congrArg (fun tensor => Semantics.base.nnrealReduce (shape := [count]) .sum tensor)
      lanes).trans (reduce_laneTotal count _)
  have mass : interpret (categorical count nonzero weights density).1
      ⟨tiltInterpretable, laneInterpretable⟩ input =
      Real.NNReal.div
        (Semantics.laneTotal count
          (fun index => Real.NNReal.mul (laneWeights count read index) (weigh index)))
        (Semantics.laneTotal count (laneWeights count read)) := by
    show Semantics.base.toNNReal (Semantics.base.realDiv
      (Semantics.base.nnrealToReal (Semantics.base.nnrealReduce (shape := [count]) .sum
        (fun index => interpret (tilt weights density) tiltInterpretable input index)))
      (Semantics.base.nnrealToReal (Semantics.base.nnrealReduce (shape := [count]) .sum
        (fun index => interpret (lane weights) laneInterpretable (index, input))))) = _
    rw [tiltedTotal, readTotal]
    exact quotient_value _ _
  apply SFinite.Law.ext
  rw [SFinite.weight_val, SFinite.scale_val]
  show (Laws.embed .prob (space (.index [count]))
      (categoricalValue count (interpret weights weightsInterpretable input))).val.withDensity
        (densityAt density densityInterpretable input) =
    Measure.Measure.smul
      (Real.ENNReal.finite (interpret (categorical count nonzero weights density).1
        ⟨tiltInterpretable, laneInterpretable⟩ input))
      (Laws.embed .prob (space (.index [count]))
        (categoricalValue count (interpret (tilt weights density) tiltInterpretable input))).val
  rw [embed_categorical, embed_categorical, mass]
  refine (Measure.Measure.map_withDensity _ _ (lanes_measurable count)
    (SFinite.weight_measurable (densityAt density densityInterpretable input))).symm.trans
      (Eq.trans ?_ (Measure.Measure.map_smul _ _ _ (lanes_measurable count)))
  apply congrArg (fun law => Measure.Measure.map law (fun lane => lane) (lanes_measurable count))
  exact (withDensity_laneDraw count read weigh).trans
    (congrArg (fun tensor => Measure.Measure.smul _ (Semantics.laneDraw count tensor)) tilted.symm)

end Categorical

@[trust_claim] theorem answers_categorical {context : Ctx} (count : Nat) (nonzero : NeZero count)
    {positive : Bool}
    (arguments : Args context [.tensor [count] .nnreal])
    (density : Val (.index [count] :: context) .nnreal) :
    Answers (Phrase.prim (.categorical count nonzero positive) arguments) density
      (categorical count nonzero (argumentWeights arguments) density) := by
  match arguments with
  | .argsCons weights .argsNil => exact answers_categorical_weights count nonzero weights density

/-! ### Finite superpositions -/

section Superposition

open RePPL.Distributions.Categorical (laneWeights laneDraw_categorical reduce_laneTotal)

/-- Reweighting a countable sum of laws reweights each summand. -/
@[trust_claim] theorem weight_sum_val {space : Space SFinite.realSource}
    (density : Hom space SFinite.weightSpace) (laws : Nat → SFinite.Law space) :
    (SFinite.weight density (SFinite.Law.sum laws)).val =
      Measure.Measure.sum fun index => (SFinite.weight density (laws index)).val := by
  rw [SFinite.weight_apply, SFinite.bind_val, SFinite.Law.sum_val, Measure.Measure.bind_sum_left]
  rfl

/-- Reweighting the zero law leaves it zero. -/
@[trust_claim] theorem weight_zero {space : Space SFinite.realSource}
    (density : Hom space SFinite.weightSpace) :
    SFinite.weight density (SFinite.zero space) = SFinite.zero space :=
  calc SFinite.weight density (SFinite.zero space)
      = SFinite.weight density (SFinite.scale space (Real.ENNReal.zero, SFinite.zero space)) := by
        rw [SFinite.scale_zero]
    _ = SFinite.scale space (Real.ENNReal.zero, SFinite.weight density (SFinite.zero space)) :=
        weight_scale _ _ _
    _ = SFinite.zero space := SFinite.scale_zero _

/-- The superposition's list sum is the extended reals' list sum. -/
private theorem finite_listSum : ∀ values : List Real.ENNReal,
    Finite.listSum values = Real.ENNReal.additiveLaws.listSum values
  | [] => rfl
  | head :: tail => by
      show Real.ENNReal.add head (Finite.listSum tail) = Real.ENNReal.additiveLaws.add head
        (Real.ENNReal.additiveLaws.listSum tail)
      rw [finite_listSum tail]

/-- Lanes of masses `m` summed are the lanes' total times the categorical average
of the lanes: `Σ m_i x_i = (Σ m) Σ (m_i / Σ m) x_i`, and both sides are zero at
total zero. -/
@[trust_claim] theorem superpose_mass (count : Nat) [NeZero count]
    (mass : Shape.Index [count] → Real.NNReal) (lanes : Shape.Index [count] → Real.ENNReal) :
    Real.ENNReal.additiveLaws.listSum ((Semantics.indexLanes count).list.map fun lane =>
        Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) (lanes lane)) =
      Real.ENNReal.mul (Real.ENNReal.finite (Semantics.laneTotal count mass))
        (Real.ENNReal.additiveLaws.listSum ((Semantics.indexLanes count).list.map fun lane =>
          Real.ENNReal.mul (Analysis.categoricalShare (Semantics.indexLanes count).list
            (laneWeights count mass) lane) (lanes lane))) := by
  by_cases zero : Semantics.laneTotal count mass = Real.NNReal.zero
  · have vanish : Real.ENNReal.additiveLaws.listSum ((Semantics.indexLanes count).list.map
        fun lane => Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) (lanes lane)) =
        Real.ENNReal.zero :=
      Real.ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun lane listed => by
        show Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) (lanes lane) = Real.ENNReal.zero
        rw [listSum_vanishes mass (Semantics.indexLanes count).list zero lane listed]
        exact Real.ENNReal.zero_mul _
    rw [vanish, zero]
    exact (Real.ENNReal.zero_mul _).symm
  · have read : laneWeights count mass = mass := by
      unfold laneWeights
      split
      · exact absurd ‹_› zero
      · rfl
    rw [read, Real.ENNReal.additiveLaws.listSum_map_hom Real.ENNReal.additiveLaws
      (Real.ENNReal.mul (Real.ENNReal.finite (Semantics.laneTotal count mass)))
      (Real.ENNReal.mul_zero _) (Real.ENNReal.mul_add _)]
    apply congrArg Real.ENNReal.additiveLaws.listSum
    apply List.map_congr_left
    intro lane _
    show _ = Real.ENNReal.mul (Real.ENNReal.finite (Semantics.laneTotal count mass))
      (Real.ENNReal.mul (Real.ENNReal.finite (Real.NNReal.div (mass lane)
        (Semantics.laneTotal count mass))) (lanes lane))
    rw [← Real.ENNReal.mul_assoc, Real.ENNReal.finite_mul_finite, Real.NNReal.mul_div_cancel _ zero]

/-- A superposition over `[count]` lanes: each lane's tilted law is its mass
times its sampler's law, so the sum is the lanes' total mass times the draw of a
lane by mass followed by that lane's sampler. -/
@[trust_claim] theorem answers_superpose {context : Ctx} {result : Ty} (count : Nat)
    (nonzero : count ≠ 0) (body : Code (.index [count] :: context) .sfin result)
    (density : Val (result :: context) .nnreal) (built : Built (.index [count] :: context) result)
    (bodyAnswers : Answers body (density.rename (Renaming.lift (Renaming.weaken (.index [count])))) built) :
    Answers (Phrase.superpose (.index [count]) body) density
      (superposition count ⟨nonzero⟩ built) := by
  haveI : NeZero count := ⟨nonzero⟩
  intro interpretable densityInterpretable
  obtain ⟨bodyMass, bodySampler, bodyLaw⟩ :=
    bodyAnswers interpretable (Interpretable.rename densityInterpretable _)
  refine ⟨bodyMass, ⟨⟨bodyMass, trivial⟩, bodySampler⟩, fun input => ?_⟩
  let mass : Shape.Index [count] → Real.NNReal := fun lane => interpret built.1 bodyMass (lane, input)
  let sampled : Shape.Index [count] → SFinite.Law (space result) := fun lane =>
    Laws.embed .prob (space result) (interpret built.2 bodySampler (lane, input))
  have lanes : ∀ lane, SFinite.weight (densityAt density densityInterpretable input)
      (interpret body interpretable (lane, input)) =
      SFinite.scale (space result) (Real.ENNReal.finite (mass lane), sampled lane) := by
    intro lane
    have law := bodyLaw (lane, input)
    rw [densityAt_lift density densityInterpretable _ lane input] at law
    exact law
  have total : interpret (superposition count ⟨nonzero⟩ built).1 bodyMass input =
      Semantics.laneTotal count mass :=
    reduce_laneTotal count _
  have bound := interpret_bind_embed
    (Phrase.prim (.categorical count ⟨nonzero⟩ true) (Phrase.argsCons (Phrase.tabulate built.1) Phrase.argsNil))
    built.2 ⟨⟨bodyMass, trivial⟩, bodySampler⟩ input
  apply SFinite.Law.ext
  rw [SFinite.scale_val]
  apply Measure.Measure.ext
  intro region measurable
  have drawn : (Laws.embed .prob (space result)
      (interpret (superposition count ⟨nonzero⟩ built).2 ⟨⟨bodyMass, trivial⟩, bodySampler⟩
        input)).val region =
      Real.ENNReal.additiveLaws.listSum ((Semantics.indexLanes count).list.map fun lane =>
        Real.ENNReal.mul (Analysis.categoricalShare (Semantics.indexLanes count).list
          (laneWeights count mass) lane) ((sampled lane).val region)) := by
    refine (congrArg (fun law : SFinite.Law (space result) => law.val region) bound).trans ?_
    rw [SFinite.bind_val, embed_prim_categorical, Measure.Measure.bind_apply _ _ @measurable]
    refine (Measure.lintegral_map _ _ _ ((SFinite.toKernel (Hom.comp (Laws.embed .prob (space result))
        (Hom.comp (interpret built.2 bodySampler)
          (Space.pair (Hom.identity (space (.index [count])))
            (Hom.constant (space (.index [count])) (environment context) input))))).measurable
      @measurable)).trans ?_
    rw [laneDraw_categorical, Analysis.lintegral_categorical]
    rfl
  rw [Measure.Measure.smul_apply_measurable _ _ @measurable, total, drawn]
  change (SFinite.weight (densityAt density densityInterpretable input)
      (superposeValue (Countable.index [count]) (interpret body interpretable) input)).val region = _
  rw [superposeValue_apply, weight_sum_val, Measure.Measure.sum_apply _ @measurable]
  have decoded := Finite.tsum_decode
    (Countable.enumeration Semantics.base (Countable.index [count]))
    (Semantics.indexLanes count).enumeration
    fun lane => Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) ((sampled lane).val region)
  refine (Real.ENNReal.tsum_congr fun position => ?_).trans
    (decoded.trans ((finite_listSum _).trans (superpose_mass count mass _)))
  cases (Countable.enumeration Semantics.base (Countable.index [count])).decode position with
  | none =>
      rw [weight_zero]
      exact Measure.Measure.zero_apply _
  | some lane =>
      show (SFinite.weight (densityAt density densityInterpretable input)
          (interpret body interpretable (lane, input))).val region =
        Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) ((sampled lane).val region)
      rw [lanes lane, SFinite.scale_val, Measure.Measure.smul_apply_measurable _ _ @measurable]

end Superposition

/-! ### Maps -/

section Maps

/-- A scaled left factor scales the product. -/
@[trust_claim] theorem product_scale_left {left right : Space SFinite.realSource}
    (factor : Real.ENNReal) (first : SFinite.Law left) (second : SFinite.Law right) :
    SFinite.product left right (SFinite.scale left (factor, first), second) =
      SFinite.scale (Space.product left right) (factor, SFinite.product left right (first, second)) := by
  rw [SFinite.product_apply, SFinite.product_apply, SFinite.scale_bind]

/-- A scaled right factor scales the product. -/
@[trust_claim] theorem product_scale_right {left right : Space SFinite.realSource}
    (first : SFinite.Law left) (factor : Real.ENNReal) (second : SFinite.Law right) :
    SFinite.product left right (first, SFinite.scale right (factor, second)) =
      SFinite.scale (Space.product left right) (factor, SFinite.product left right (first, second)) := by
  rw [← SFinite.product_swap, product_scale_left, SFinite.scale_natural, SFinite.product_swap]

/-- Independent scaled factors scale the tuple by the product of their factors. -/
@[trust_claim] theorem sequence_scale {domain space : Space SFinite.realSource} :
    (count : Nat) → (family laws : Fin count → Hom domain (SFinite.object space)) →
      (factor : Fin count → Real.ENNReal) → (point : domain.Carrier) →
      (∀ index, family index point = SFinite.scale space (factor index, laws index point)) →
      SFinite.sequence count family point =
        SFinite.scale (Space.pi fun _ : Fin count => space)
          ((List.finRange count).foldr (fun index total => Real.ENNReal.mul (factor index) total)
            Real.ENNReal.one, SFinite.sequence count laws point)
  | 0, _, _, _, _, _ => by
      rw [SFinite.sequence_zero, SFinite.sequence_zero, List.finRange_zero]
      exact (SFinite.scale_one _).symm
  | count + 1, family, laws, factor, point, each => by
      rw [SFinite.sequence_succ, SFinite.sequence_succ, each 0,
        sequence_scale count (fun index => family index.succ) (fun index => laws index.succ)
          (fun index => factor index.succ) point (fun index => each index.succ),
        product_scale_left, product_scale_right, SFinite.scale_scale, SFinite.scale_natural,
        List.finRange_succ, List.foldr_cons, List.foldr_map] <;> rfl

private theorem foldr_mass_scale {ι : Type} (mass : ι → Real.ENNReal) (scale : Real.ENNReal) :
    (entries : List ι) →
      entries.foldr (fun index total => Real.ENNReal.mul (mass index) total) scale =
        Real.ENNReal.mul
          (entries.foldr (fun index total => Real.ENNReal.mul (mass index) total) Real.ENNReal.one)
          scale
  | [] => (Real.ENNReal.one_mul scale).symm
  | head :: rest => by
      show Real.ENNReal.mul (mass head) (rest.foldr _ scale) =
        Real.ENNReal.mul (Real.ENNReal.mul (mass head) (rest.foldr _ Real.ENNReal.one)) scale
      rw [foldr_mass_scale mass scale rest, Real.ENNReal.mul_assoc]

private theorem foldr_mass_flatMap {κ ι : Type} (mass : ι → Real.ENNReal) (block : κ → List ι) :
    (outer : List κ) →
      (outer.flatMap block).foldr (fun index total => Real.ENNReal.mul (mass index) total)
          Real.ENNReal.one =
        outer.foldr (fun key total => Real.ENNReal.mul
          ((block key).foldr (fun index total => Real.ENNReal.mul (mass index) total)
            Real.ENNReal.one) total)
          Real.ENNReal.one
  | [] => rfl
  | head :: rest => by
      rw [List.flatMap_cons, List.foldr_append, foldr_mass_flatMap mass block rest, foldr_mass_scale]
      rfl

private theorem foldr_mass_pairs {κ ι : Type} (mass : κ × ι → Real.ENNReal) (key : κ) :
    (entries : List ι) →
      (entries.map fun index => (key, index)).foldr
          (fun pair total => Real.ENNReal.mul (mass pair) total) Real.ENNReal.one =
        entries.foldr (fun index total => Real.ENNReal.mul (mass (key, index)) total) Real.ENNReal.one
  | [] => rfl
  | head :: rest => by
      show Real.ENNReal.mul (mass (key, head)) _ = Real.ENNReal.mul (mass (key, head)) _
      rw [foldr_mass_pairs mass key rest]

/-- Scaled lanes scale a shaped product by the product of their factors, in
enumeration order: one factor at shape `[]`, none at a zero extent. -/
@[trust_claim] theorem product_scale {parameter domain : Space SFinite.realSource} :
    (shape : Shape) → (family laws : Shape.Index shape → Hom parameter (SFinite.object domain)) →
      (factor : Shape.Index shape → Real.ENNReal) → (point : parameter.Carrier) →
      (∀ index, family index point = SFinite.scale domain (factor index, laws index point)) →
      Laws.product .sfin shape family point =
        SFinite.scale (Space.pi fun _ : Shape.Index shape => domain)
          (Shape.fold Real.ENNReal.mul Real.ENNReal.one factor, Laws.product .sfin shape laws point)
  | [], family, laws, factor, point, each => by
      show SFinite.map (Space.tuple fun _ : Unit => Hom.identity domain) (family () point) =
        SFinite.scale (Space.pi fun _ : Shape.Index [] => domain)
          (Shape.fold Real.ENNReal.mul Real.ENNReal.one factor,
            SFinite.map (Space.tuple fun _ : Unit => Hom.identity domain) (laws () point))
      rw [each (), SFinite.scale_natural]
      exact congrArg (fun weight => SFinite.scale (Space.pi fun _ : Shape.Index [] => domain)
        (weight, SFinite.map (Space.tuple fun _ : Unit => Hom.identity domain) (laws () point)))
        (Real.ENNReal.mul_one (factor ())).symm
  | extent :: rest, family, laws, factor, point, each => by
      show SFinite.map (Laws.reindex extent rest domain)
          (SFinite.sequence extent (fun coordinate =>
            Laws.product .sfin rest fun index => family (coordinate, index)) point) =
        SFinite.scale (Space.pi fun _ : Shape.Index (extent :: rest) => domain)
          (Shape.fold Real.ENNReal.mul Real.ENNReal.one factor,
            SFinite.map (Laws.reindex extent rest domain)
              (SFinite.sequence extent (fun coordinate =>
                Laws.product .sfin rest fun index => laws (coordinate, index)) point))
      rw [sequence_scale extent _
          (fun coordinate => Laws.product .sfin rest fun index => laws (coordinate, index))
          (fun coordinate => Shape.fold Real.ENNReal.mul Real.ENNReal.one
            fun index => factor (coordinate, index)) point
          (fun coordinate => product_scale rest _ _ _ point fun index => each (coordinate, index)),
        SFinite.scale_natural]
      apply congrArg (fun weight => SFinite.scale (Space.pi fun _ : Shape.Index (extent :: rest) => domain)
        (weight, SFinite.map (Laws.reindex extent rest domain)
          (SFinite.sequence extent (fun coordinate =>
            Laws.product .sfin rest fun index => laws (coordinate, index)) point)))
      unfold Shape.fold
      rw [Shape.enumerate]
      refine Eq.trans ?_ (foldr_mass_flatMap factor
        (fun coordinate => (Shape.enumerate rest).map fun index => (coordinate, index))
        (List.finRange extent)).symm
      apply congrArg (fun step => List.foldr step Real.ENNReal.one (List.finRange extent))
      funext coordinate total
      exact congrArg (fun inner => Real.ENNReal.mul inner total)
        (foldr_mass_pairs factor coordinate (Shape.enumerate rest)).symm

private theorem finite_fold {ι : Type} (mass : ι → Real.NNReal) :
    (entries : List ι) →
      Real.ENNReal.finite (entries.foldr
          (fun index total => Semantics.base.nnrealMul (mass index) total)
          (Semantics.base.nnrealLiteral 1)) =
        entries.foldr (fun index total => Real.ENNReal.mul (Real.ENNReal.finite (mass index)) total)
          Real.ENNReal.one
  | [] => congrArg Real.ENNReal.finite Real.NNReal.ofRat_one
  | head :: rest => by
      show Real.ENNReal.mul (Real.ENNReal.finite (mass head)) (Real.ENNReal.finite (rest.foldr _ _)) = _
      rw [finite_fold mass rest]
      rfl

/-- A product reduction read as an extended weight is the product of the
entries' weights. -/
@[trust_claim] theorem finite_reduce_prod {shape : Shape} (tensor : Shape.Index shape → Real.NNReal) :
    Real.ENNReal.finite (Semantics.base.nnrealReduce (shape := shape) .prod tensor) =
      Shape.fold Real.ENNReal.mul Real.ENNReal.one fun index => Real.ENNReal.finite (tensor index) :=
  finite_fold tensor (Shape.enumerate shape)

/-- A map's mass is its outer factor times the product of its lanes' masses,
each lane's mass read at that lane's entry. -/
@[trust_claim] theorem product_mass {context : Ctx} {shape : Shape} {argument result : Ty}
    (values : Val context (.tensor shape argument)) (outer : Val context .nnreal)
    (built : Built (argument :: context) result) (valuesInterpretable : Interpretable values)
    (outerInterpretable : Interpretable outer) (bodyMass : Interpretable built.1)
    (massInterpretable : Interpretable (product values outer built).1)
    (input : (environment context).Carrier) :
    Real.ENNReal.finite (interpret (product values outer built).1 massInterpretable input) =
      Real.ENNReal.mul (Real.ENNReal.finite (interpret outer outerInterpretable input))
        (Shape.fold Real.ENNReal.mul Real.ENNReal.one fun index => Real.ENNReal.finite
          (interpret built.1 bodyMass (interpret values valuesInterpretable input index, input))) := by
  have entryInterpretable : Interpretable
      (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head) :
        Val (.index shape :: context) argument) :=
    ⟨Interpretable.rename valuesInterpretable _, trivial⟩
  have laneInterpretable : Interpretable
      ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
        (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head))) :=
    massInterpretable.2
  have entry : ∀ index, interpret
      ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
        (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head)))
      laneInterpretable (index, input) =
      interpret built.1 bodyMass (interpret values valuesInterpretable input index, input) := by
    intro index
    have looked : interpret (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head) :
        Val (.index shape :: context) argument) entryInterpretable (index, input) =
        interpret values valuesInterpretable input index :=
      congrArg (fun tensor : (space (.tensor shape argument)).Carrier => tensor index)
        (interpret_rename_at values valuesInterpretable (Renaming.weaken (.index shape))
          entryInterpretable.1 (index, input) input (fun _ => rfl))
    refine (interpret_subst_at _ (Interpretable.rename bodyMass _)
      (RePPL.Ch.Substitution.single _) (SubstitutionInterpretable.single entryInterpretable)
      laneInterpretable (index, input) _
      (single_agreement _ entryInterpretable (index, input))).trans ?_
    refine (interpret_rename_at built.1 bodyMass (Renaming.lift (Renaming.weaken (.index shape)))
      (Interpretable.rename bodyMass _) _ _
      (renamed_agreement (Renaming.weaken (.index shape)) (index, input) input (fun _ => rfl)
        _)).trans ?_
    exact congrArg (fun value => interpret built.1 bodyMass (value, input)) looked
  show Real.ENNReal.mul (Real.ENNReal.finite (interpret outer outerInterpretable input))
    (Real.ENNReal.finite (Semantics.base.nnrealReduce (shape := shape) .prod fun index =>
      interpret ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
        (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head)))
        laneInterpretable (index, input))) = _
  rw [finite_reduce_prod]
  exact congrArg (fun tensor => Real.ENNReal.mul (Real.ENNReal.finite
      (interpret outer outerInterpretable input)) (Shape.fold Real.ENNReal.mul Real.ENNReal.one tensor))
    (funext fun index => congrArg Real.ENNReal.finite (entry index))

/-- A map whose density ignores the mapped tensor: each lane's law is its mass
times its sampler's law, so the map's law is the outer factor times the lanes'
masses times the map of the samplers. -/
@[trust_claim] theorem answers_vmap {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Val context (.tensor shape argument))
    (body : Code (argument :: context) grade result)
    (density : Val (.tensor shape result :: context) .nnreal) (outer : Val context .nnreal)
    (found : ignored density = some outer) (built : Built (argument :: context) result)
    (bodyAnswers : Answers body one built) :
    Answers (Phrase.vmap values body) density (product values outer built) := by
  obtain ⟨dropped, pure⟩ := ignored_some found
  have weakened := Finite.weaken_of_dropHead? dropped
  subst weakened
  intro interpretable densityInterpretable
  have outerInterpretable : Interpretable outer := Interpretable.of_pure pure
  obtain ⟨bodyMass, bodySampler, bodyLaw⟩ := bodyAnswers interpretable.2 trivial
  have entryInterpretable : Interpretable
      (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head) :
        Val (.index shape :: context) argument) :=
    ⟨Interpretable.rename interpretable.1 _, trivial⟩
  have laneInterpretable : Interpretable
      ((built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))).instantiate
        (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head))) :=
    Interpretable.subst (Interpretable.rename bodyMass _) _
      (SubstitutionInterpretable.single entryInterpretable)
  refine ⟨⟨outerInterpretable, laneInterpretable⟩, ⟨interpretable.1, bodySampler⟩, fun input => ?_⟩
  have lanes : ∀ value, Laws.embed grade (space result) (interpret body interpretable.2 (value, input)) =
      SFinite.scale (space result) (Real.ENNReal.finite (interpret built.1 bodyMass (value, input)),
        Laws.embed .prob (space result) (interpret built.2 bodySampler (value, input))) := by
    intro value
    have constant : densityAt (result := result) (one (context := result :: argument :: context))
        trivial (value, input) = Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one :=
      densityAt_one (context := argument :: context) (result := result) trivial (value, input)
    calc Laws.embed grade (space result) (interpret body interpretable.2 (value, input))
        = SFinite.weight (Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one)
            (Laws.embed grade (space result) (interpret body interpretable.2 (value, input))) := by
          rw [SFinite.weight_one]
          rfl
      _ = SFinite.weight (densityAt (result := result) (one (context := result :: argument :: context))
            trivial (value, input))
            (Laws.embed grade (space result) (interpret body interpretable.2 (value, input))) := by
          rw [constant]
      _ = _ := bodyLaw (value, input)
  have sourceLaw : Laws.embed grade (space (.tensor shape result))
      (interpret (Phrase.vmap values body) interpretable input) =
      SFinite.map (ofEntries shape result) (Laws.product .sfin shape (fun index =>
        Hom.comp (Laws.embed grade (space result))
          (vmapFactor (interpret values interpretable.1) (interpret body interpretable.2) index)) input) :=
    (Laws.embed_map grade (ofEntries shape result) (Laws.product grade shape
        (vmapFactor (interpret values interpretable.1) (interpret body interpretable.2)) input)).trans
      (congrArg (SFinite.map (ofEntries shape result)).toFun (Laws.embed_product grade shape _ input))
  have samplerLaw : Laws.embed .prob (space (.tensor shape result))
      (interpret (product values outer built).2 ⟨interpretable.1, bodySampler⟩ input) =
      SFinite.map (ofEntries shape result) (Laws.product .sfin shape (fun index =>
        Hom.comp (Laws.embed .prob (space result))
          (vmapFactor (interpret values interpretable.1) (interpret built.2 bodySampler) index)) input) :=
    (Laws.embed_map .prob (ofEntries shape result) (Laws.product .prob shape
        (vmapFactor (interpret values interpretable.1) (interpret built.2 bodySampler)) input)).trans
      (congrArg (SFinite.map (ofEntries shape result)).toFun (Laws.embed_product .prob shape _ input))
  have scaled := product_scale shape
    (fun index => Hom.comp (Laws.embed grade (space result))
      (vmapFactor (interpret values interpretable.1) (interpret body interpretable.2) index))
    (fun index => Hom.comp (Laws.embed .prob (space result))
      (vmapFactor (interpret values interpretable.1) (interpret built.2 bodySampler) index))
    (fun index => Real.ENNReal.finite
      (interpret built.1 bodyMass (interpret values interpretable.1 input index, input)))
    input (fun index => lanes (interpret values interpretable.1 input index))
  have mass := product_mass values outer built interpretable.1 outerInterpretable bodyMass
    ⟨outerInterpretable, laneInterpretable⟩ input
  rw [densityAt_weaken outer outerInterpretable densityInterpretable input, SFinite.weight_const,
    sourceLaw, scaled, SFinite.scale_natural, SFinite.scale_scale, samplerLaw, mass]

end Maps

/-- A nested `normalize`: its law is its body's law over the body's untilted
mass, so the tilted mass over the untilted mass is its mass under the density,
and the body's tilted sampler samples it. The untilted mass is positive because
the source's `normalize` has a meaning. -/
@[trust_claim] theorem answers_normalize {context : Ctx} {result : Ty}
    (body : Code context .sfin result) (density : Val (result :: context) .nnreal)
    (tilted untilted : Built context result)
    (tiltedAnswers : Answers body density tilted) (untiltedAnswers : Answers body one untilted) :
    Answers (Phrase.normalize body) density (quotient tilted.1 untilted.1, tilted.2) := by
  intro interpretable densityInterpretable
  obtain ⟨tiltedMass, tiltedSampler, tiltedLaw⟩ := tiltedAnswers interpretable.1 densityInterpretable
  obtain ⟨untiltedMass, untiltedSampler, untiltedLaw⟩ := untiltedAnswers interpretable.1 trivial
  refine ⟨⟨tiltedMass, untiltedMass⟩, tiltedSampler, fun input => ?_⟩
  have whole : Laws.embed .sfin (space result) (interpret body interpretable.1 input) =
      SFinite.scale (space result) (Real.ENNReal.finite (interpret untilted.1 untiltedMass input),
        Laws.embed .prob (space result) (interpret untilted.2 untiltedSampler input)) := by
    have constant : densityAt (result := result) (one (context := result :: context)) trivial input =
        Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one :=
      densityAt_one (context := context) (result := result) trivial input
    calc Laws.embed .sfin (space result) (interpret body interpretable.1 input)
        = SFinite.weight (Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one)
            (Laws.embed .sfin (space result) (interpret body interpretable.1 input)) := by
          rw [SFinite.weight_one]
          rfl
      _ = SFinite.weight (densityAt (result := result) (one (context := result :: context)) trivial input)
            (Laws.embed .sfin (space result) (interpret body interpretable.1 input)) := by
          rw [constant]
      _ = _ := untiltedLaw input
  have measure : (interpret body interpretable.1 input).val =
      Measure.Measure.smul (Real.ENNReal.finite (interpret untilted.1 untiltedMass input))
        (Laws.embed .prob (space result) (interpret untilted.2 untiltedSampler input)).val :=
    (congrArg Subtype.val whole).trans (SFinite.scale_val _ _)
  have total : (interpret body interpretable.1 input).val Measure.Set.univ =
      Real.ENNReal.finite (interpret untilted.1 untiltedMass input) := by
    rw [measure, Measure.Measure.smul_apply_measurable _ _ (by exact (space result).toMeasurable.univ)]
    show Real.ENNReal.mul _ ((SFinite.ofProbability _).val Measure.Set.univ) = _
    rw [SFinite.ofProbability_univ, Real.ENNReal.mul_one]
  have normalized : Laws.embed .prob (space result)
      (interpret (Phrase.normalize body) interpretable input) =
      SFinite.scale (space result)
        (Real.ENNReal.finite (Real.NNReal.div Real.NNReal.one
          (interpret untilted.1 untiltedMass input)),
          Laws.embed .sfin (space result) (interpret body interpretable.1 input)) := by
    apply SFinite.Law.ext
    rw [SFinite.scale_val]
    exact (interpret_normalize_val body interpretable input).trans
      (Measure.Measure.normalize_eq_of_total_eq _ _ total)
  rw [normalized, weight_scale, tiltedLaw input, SFinite.scale_scale, Real.ENNReal.finite_mul_finite]
  apply congrArg (fun factor => SFinite.scale (space result) (Real.ENNReal.finite factor,
    Laws.embed .prob (space result) (interpret tilted.2 tiltedSampler input)))
  exact ((quotient_value _ _).trans (div_eq_reciprocal_mul _ _)).symm

/-- A library categorical call answers as the primitive at its weights, since
it means the primitive's law (`Categorical.code_law`). -/
@[trust_claim] theorem answers_called {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (call : RePPL.Distributions.Categorical.Call phrase)
    (density : Val (produces judgment :: context) .nnreal) :
    Answers phrase density (called call density) := by
  obtain ⟨count, nonzero, weights, rfl, same⟩ := call
  obtain rfl := eq_of_heq same
  haveI := nonzero
  intro interpretable densityInterpretable
  obtain ⟨massInterpretable, samplerInterpretable, law⟩ :=
    answers_categorical_weights count nonzero (positive := true) weights density
      ⟨interpretable.1, trivial⟩
      densityInterpretable
  refine ⟨massInterpretable, samplerInterpretable, fun input => ?_⟩
  rw [RePPL.Distributions.Categorical.code_law weights interpretable input]
  exact law input

/-! ### Every built region -/

/-- What `build` returns for a phrase, it answers for. -/
@[trust_claim] theorem build_answers {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ density built, build phrase density = some built → Answers phrase density built := by
  induction phrase with
  | ret value _ =>
      intro density built found
      obtain rfl := Option.some.inj found
      exact answers_ret value density
  | score weight _ =>
      intro density built found
      obtain rfl := Option.some.inj found
      exact answers_score weight density
  | lift body bodyAnswers =>
      intro density built found
      exact bodyAnswers density built found
  | realFn function argument _ =>
      intro density built found
      obtain ⟨outer, outerFound, rfl⟩ := mapped found
      exact answers_ignored _ density outer outerFound
  | prim primitive arguments _ =>
      cases primitive with
      | uniform =>
          intro density built found
          obtain ⟨outer, outerFound, rfl⟩ := mapped found
          exact answers_ignored _ density outer outerFound
      | categorical count nonzero =>
          intro density built found
          obtain rfl := Option.some.inj found
          exact answers_categorical count nonzero arguments density
  | bind source body sourceAnswers bodyAnswers =>
      intro density built found
      have found : recognized (Phrase.bind source body) density _ = some built := found
      rcases recognized_cases found with ⟨call, rfl⟩ | found
      · exact answers_called call density
      · obtain ⟨continued, continuedFound, found⟩ := bound found
        obtain ⟨started, startedFound, found⟩ := bound found
        obtain rfl := Option.some.inj found
        exact answers_bind source body density continued started
          (bodyAnswers _ continued continuedFound) (sourceAnswers _ started startedFound)
  | sumCases scrutinee first second _ firstAnswers secondAnswers =>
      intro density built found
      obtain ⟨leftBuilt, leftFound, found⟩ := bound found
      obtain ⟨rightBuilt, rightFound, found⟩ := bound found
      obtain rfl := Option.some.inj found
      exact answers_sumCases scrutinee first second density leftBuilt rightBuilt
        (firstAnswers _ leftBuilt leftFound) (secondAnswers _ rightBuilt rightFound)
  | superpose countable body bodyAnswers =>
      intro density built found
      cases countable with
      | index shape =>
          match shape, body, bodyAnswers, found with
          | [count], body, bodyAnswers, found =>
              have unfolded : build (Phrase.superpose (.index [count]) body) density =
                  if nonzero : count = 0 then none else
                    (build body (density.rename (Renaming.lift (Renaming.weaken (.index [count]))))).map
                      (superposition count ⟨nonzero⟩) := rfl
              rw [unfolded] at found
              split at found
              next => cases found
              next nonzero =>
                obtain ⟨lane, laneFound, rfl⟩ := mapped found
                exact answers_superpose count nonzero body density lane
                  (bodyAnswers _ lane laneFound)
          | [], _, _, found => cases found
          | _ :: _ :: _, _, _, found => cases found
      | _ => cases found
  | vmap values body _ bodyAnswers =>
      intro density built found
      obtain ⟨outer, outerFound, found⟩ := bound found
      obtain ⟨lane, laneFound, rfl⟩ := mapped found
      exact answers_vmap values body density outer outerFound lane (bodyAnswers _ lane laneFound)
  | normalize body bodyAnswers =>
      intro density built found
      obtain ⟨tilted, tiltedFound, found⟩ := bound found
      obtain ⟨untilted, untiltedFound, rfl⟩ := mapped found
      exact answers_normalize body density tilted untilted (bodyAnswers _ tilted tiltedFound)
        (bodyAnswers _ untilted untiltedFound)
  | _ =>
      intro density built found
      first
        | trivial
        | cases found

/-! ### Samplers -/

/-- A region's sampler, with its mass: at every environment the region's law is
the mass times the sampler's law. Where the mass is positive and finite, the
region's `normalize` is therefore the sampler's law. -/
@[trust_claim] theorem sample_measure {context : Ctx} {result : Ty}
    (region : Code context .sfin result) (sampler : Code context .prob result)
    (found : sample region = some sampler) (interpretable : Interpretable region) :
    ∃ (weight : Val context .nnreal) (weightInterpretable : Interpretable weight)
      (samplerInterpretable : Interpretable sampler),
      mass region = some weight ∧
        ∀ input, (interpret region interpretable input).val =
          Measure.Measure.smul (Real.ENNReal.finite (interpret weight weightInterpretable input))
            (interpret sampler samplerInterpretable input).val.val := by
  unfold sample at found
  split at found
  next => cases found
  next clean =>
    obtain ⟨built, builtFound, rfl⟩ := mapped found
    obtain ⟨massInterpretable, samplerInterpretable, law⟩ :=
      build_answers region one built builtFound interpretable trivial
    refine ⟨built.1, massInterpretable, samplerInterpretable, ?_, fun input => ?_⟩
    · unfold mass
      split
      · exact absurd ‹_› clean
      · exact (congrArg (Option.map Prod.fst) builtFound).trans rfl
    · have whole := law input
      rw [densityAt_one (context := context) (result := result) trivial input, SFinite.weight_one]
        at whole
      exact (congrArg Subtype.val whole).trans (SFinite.scale_val _ _)

/-- Where a region's law is ready to normalize, its sampler's law is the
normalized law: the region's law is the mass times the sampler's law, and the
sampler's law has mass one. -/
@[trust_claim] theorem sample_normalize_at {context : Ctx} {result : Ty}
    {region : Code context .sfin result} {sampler : Code context .prob result}
    (found : sample region = some sampler) (interpretable : Interpretable region)
    (samplerInterpretable : Interpretable sampler) (input : (environment context).Carrier)
    (ready : Measure.Measure.IsNormalizable (interpret region interpretable input).val) :
    (interpret sampler samplerInterpretable input).val.val =
      Measure.Measure.normalize (interpret region interpretable input).val ready := by
  obtain ⟨weight, weightInterpretable, read, _, law⟩ :=
    sample_measure region sampler found interpretable
  have whole := law input
  have total : (interpret region interpretable input).val Measure.Set.univ =
      Real.ENNReal.finite (interpret weight weightInterpretable input) := by
    rw [whole, Measure.Measure.smul_apply_measurable _ _ (Measure.Space.univ _),
      (interpret sampler read input).val.property.univ_eq_one, Real.ENNReal.mul_one]
  refine (Measure.Measure.normalize_eq_of_smul_eq _ ready _ ?_).symm
  rw [total]
  exact whole.symm

/-! ### Rewritten programs -/

/-- A rewritten phrase is plain: each region became a sampler checked plain,
and the rest was plain as written. -/
@[trust_claim] theorem plain_rewriteAt {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ rewritten, rewriteAt phrase = some rewritten → Thunk.plain rewritten true = true := by
  induction phrase with
  | normalize body _ =>
      intro rewritten found
      obtain ⟨sampler, _, found⟩ := bound found
      split at found
      next checked => obtain rfl := Option.some.inj found; exact checked
      next => cases found
  | bind source body sourceIH bodyIH =>
      intro rewritten found
      obtain ⟨newSource, sourceFound, found⟩ := bound found
      obtain ⟨newBody, bodyFound, rfl⟩ := mapped found
      simp only [Thunk.plain, Bool.and_eq_true]
      exact ⟨sourceIH _ sourceFound, bodyIH _ bodyFound⟩
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro rewritten found
      have unfolded : rewriteAt (Phrase.sumCases scrutinee left right) =
          if Thunk.plain scrutinee true then
            (rewriteAt left).bind fun newLeft =>
              (rewriteAt right).map fun newRight => Phrase.sumCases scrutinee newLeft newRight
          else none := rfl
      rw [unfolded] at found
      split at found
      next checked =>
        obtain ⟨newLeft, leftFound, found⟩ := bound found
        obtain ⟨newRight, rightFound, rfl⟩ := mapped found
        simp only [Thunk.plain, Bool.and_eq_true]
        exact ⟨checked, leftIH _ leftFound, rightIH _ rightFound⟩
      next => cases found
  | vmap values body _ bodyIH =>
      intro rewritten found
      have unfolded : rewriteAt (Phrase.vmap values body) =
          if Thunk.plain values true then
            (rewriteAt body).map fun newBody => Phrase.vmap values newBody
          else none := rfl
      rw [unfolded] at found
      split at found
      next checked =>
        obtain ⟨newBody, bodyFound, rfl⟩ := mapped found
        simp only [Thunk.plain, Bool.and_eq_true]
        exact ⟨checked, bodyIH _ bodyFound⟩
      next => cases found
  | lift body bodyIH =>
      intro rewritten found
      obtain ⟨newBody, bodyFound, rfl⟩ := mapped found
      exact bodyIH _ bodyFound
  | _ =>
      intro rewritten found
      have found : (if Thunk.plain _ true = true then some _ else none) = some rewritten := found
      split at found
      next checked => obtain rfl := Option.some.inj found; exact checked
      next => cases found

/-- A rewritten phrase means what the phrase means, read through each
`normalize`'s readiness, which the phrase's own meaning carries. -/
@[trust_claim] theorem interpret_rewriteAt {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ rewritten, rewriteAt phrase = some rewritten →
      ∀ (interpretable : Interpretable phrase) (rewrittenInterpretable : Interpretable rewritten)
        input, interpret rewritten rewrittenInterpretable input = interpret phrase interpretable input := by
  induction phrase with
  | normalize body _ =>
      intro rewritten found interpretable rewrittenInterpretable input
      obtain ⟨sampler, sampled, found⟩ := bound found
      split at found
      next =>
        obtain rfl := Option.some.inj found
        apply Subtype.ext
        apply Subtype.ext
        exact (sample_normalize_at sampled interpretable.1 rewrittenInterpretable input
          (interpretable.2 interpretable.1 input)).trans
          (interpret_normalize_val body interpretable input).symm
      next => cases found
  | bind source body sourceIH bodyIH =>
      intro rewritten found interpretable rewrittenInterpretable input
      obtain ⟨newSource, sourceFound, found⟩ := bound found
      obtain ⟨newBody, bodyFound, rfl⟩ := mapped found
      exact Thunk.interpret_bind_congr_at _ _ _ _ rewrittenInterpretable interpretable input input
        (sourceIH _ sourceFound _ _ input) (fun argument => bodyIH _ bodyFound _ _ (argument, input))
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro rewritten found interpretable rewrittenInterpretable input
      have unfolded : rewriteAt (Phrase.sumCases scrutinee left right) =
          if Thunk.plain scrutinee true then
            (rewriteAt left).bind fun newLeft =>
              (rewriteAt right).map fun newRight => Phrase.sumCases scrutinee newLeft newRight
          else none := rfl
      rw [unfolded] at found
      split at found
      next =>
        obtain ⟨newLeft, leftFound, found⟩ := bound found
        obtain ⟨newRight, rightFound, rfl⟩ := mapped found
        change sumCases (interpret scrutinee (And.left rewrittenInterpretable))
            (interpret newLeft (And.left (And.right rewrittenInterpretable)))
            (interpret newRight (And.right (And.right rewrittenInterpretable))) input =
          sumCases (interpret scrutinee (And.left interpretable))
            (interpret left (And.left (And.right interpretable)))
            (interpret right (And.right (And.right interpretable))) input
        simp only [sumCases_apply]
        have same : interpret scrutinee (And.left rewrittenInterpretable) input =
            interpret scrutinee (And.left interpretable) input := rfl
        rw [same]
        cases interpret scrutinee (And.left interpretable) input with
        | inl argument => exact leftIH _ leftFound _ _ (argument, input)
        | inr argument => exact rightIH _ rightFound _ _ (argument, input)
      next => cases found
  | vmap values body _ bodyIH =>
      intro rewritten found interpretable rewrittenInterpretable input
      have unfolded : rewriteAt (Phrase.vmap values body) =
          if Thunk.plain values true then
            (rewriteAt body).map fun newBody => Phrase.vmap values newBody
          else none := rfl
      rw [unfolded] at found
      split at found
      next =>
        obtain ⟨newBody, bodyFound, rfl⟩ := mapped found
        change vmapValue (interpret values (And.left rewrittenInterpretable))
            (interpret newBody (And.right rewrittenInterpretable)) input =
          vmapValue (interpret values (And.left interpretable))
            (interpret body (And.right interpretable)) input
        exact vmapValue_congr_at _ _ _ _ rfl fun point => bodyIH _ bodyFound _ _ (point, input)
      next => cases found
  | lift body bodyIH =>
      intro rewritten found interpretable rewrittenInterpretable input
      obtain ⟨newBody, bodyFound, rfl⟩ := mapped found
      exact congrArg (fun law => QuasiBorel.SFinite.ofProbabilityHom _ law)
        (bodyIH _ bodyFound interpretable rewrittenInterpretable input)
  | _ =>
      intro rewritten found interpretable rewrittenInterpretable input
      have found : (if Thunk.plain _ true = true then some _ else none) = some rewritten := found
      split at found
      next => obtain rfl := Option.some.inj found; rfl
      next => cases found

/-- `rewrite`'s resource gates only refuse: what it returns is `rewriteAt`'s. -/
theorem rewriteAt_of_rewrite {context : Ctx} {result : Ty} {code : Code context .prob result}
    {rewritten : Code context .prob result} (found : rewrite code = some rewritten) :
    rewriteAt code = some rewritten := by
  unfold rewrite at found
  split at found
  · cases built : rewriteAt code with
    | none => rw [built] at found; cases found
    | some program =>
        rw [built] at found
        change (if runs program ≤ regionEvaluations then some program else none) = _
          at found
        split at found
        · exact found
        · cases found
  · cases found

/-- A rewritten program is plain. -/
@[trust_claim] theorem plain_rewrite {context : Ctx} {result : Ty}
    {code : Code context .prob result} {rewritten : Code context .prob result}
    (found : rewrite code = some rewritten) :
    Thunk.plain rewritten true = true :=
  plain_rewriteAt code rewritten (rewriteAt_of_rewrite found)

/-- A rewritten program means what the program means. -/
@[trust_claim] theorem interpret_rewrite {context : Ctx} {result : Ty}
    {code : Code context .prob result} {rewritten : Code context .prob result}
    (found : rewrite code = some rewritten)
    (interpretable : Interpretable code) :
    interpret rewritten (Thunk.interpretable_of_plain rewritten true (plain_rewrite found)) =
      interpret code interpretable :=
  Hom.ext fun input =>
    interpret_rewriteAt code rewritten (rewriteAt_of_rewrite found) interpretable _ input

/-- A closed program whose regions `rewrite` replaces, and whose rewriting the
lowering accepts once prepared, lowers to a module whose law is the program's
meaning. The rewriting holds no loop, so the law holds at every budget. -/
@[trust_claim] theorem region_meaning (budget : Nat) {result : Ty} {code : Code [] .prob result}
    {rewritten : Code [] .prob result} (found : rewrite code = some rewritten)
    (interpretable : Interpretable code)
    (lowerable : Lowerable (Thunk.prepare rewritten) = true) :
    lowerWithin budget rewritten = some (moduleOf budget (Thunk.prepare rewritten)) ∧
      Module.law result (moduleOf budget (Thunk.prepare rewritten)) =
        some (Hom.comp (Laws.embed .prob (space result)) (interpret code interpretable)) := by
  have plainCode := plain_rewrite found
  rw [← interpret_rewrite found interpretable]
  by_cases accepted : Lowerable rewritten = true
  · rw [Thunk.prepare_of_lowerable accepted]
    exact RePPL.Choir.Law.lowerWithin_law (.leaf
      (Thunk.lowered_of_lowerable_plain rewritten true accepted plainCode) _)
  · exact Thunk.lowerWithin_inline_meaning plainCode _ (Bool.eq_false_iff.mpr accepted) lowerable

/-- A closed program the lowering refuses with its thunks copied, whose regions
`rewrite` replaces, and whose rewriting the lowering accepts once prepared,
lowers to that rewriting's module, and the module's law is the program's
meaning. -/
@[trust_claim] theorem lowerWithin_region_meaning (budget : Nat) {result : Ty}
    {code rewritten : Code [] .prob result} (found : rewrite code = some rewritten)
    (interpretable : Interpretable code) (refused : Lowerable (Thunk.prepare code) = false)
    (lowerable : Lowerable (Thunk.prepare rewritten) = true) :
    lowerWithin budget code = some (moduleOf budget (Thunk.prepare rewritten)) ∧
      Module.law result (moduleOf budget (Thunk.prepare rewritten)) =
        some (Hom.comp (Laws.embed .prob (space result)) (interpret code interpretable)) := by
  have prepared : prepareRegions code = Thunk.prepare rewritten := by
    simp only [prepareRegions, refused, found, Bool.false_eq_true, ite_false]
  refine ⟨?_, (region_meaning budget found interpretable lowerable).2⟩
  simp only [lowerWithin_prepared, prepared, lowerable, ite_true]

/-- Every closed program the lowering accepts lowers by one of two routes: its
code with thunks copied, or, only where that is refused, its rewriting with
thunks copied. So `lowerWithin_prepare` and `lowerWithin_region_meaning` cover
every module it produces. -/
@[trust_claim] theorem lowerWithin_covered (budget : Nat) {result : Ty}
    {code : Code [] .prob result} {module : Module}
    (lowered : lowerWithin budget code = some module) :
    (Lowerable (Thunk.prepare code) = true ∧ module = moduleOf budget (Thunk.prepare code)) ∨
      ∃ rewritten, rewrite code = some rewritten ∧ Lowerable (Thunk.prepare code) = false ∧
        Lowerable (Thunk.prepare rewritten) = true ∧
          module = moduleOf budget (Thunk.prepare rewritten) := by
  rw [lowerWithin_prepared] at lowered
  split at lowered
  · next lowerable =>
      obtain rfl := (Option.some.inj lowered).symm
      rcases prepareRegions_cases code with prepared | ⟨refused, rewritten, found, prepared⟩
      · rw [prepared] at lowerable ⊢
        exact Or.inl ⟨lowerable, rfl⟩
      · rw [prepared] at lowerable ⊢
        exact Or.inr ⟨rewritten, found, refused, lowerable, rfl⟩
  · cases lowered

/-! ### Guarded samplers -/

/-- The judgment of a guarded phrase: a code becomes an s-finite code, since a
guard can lose mass, and values and argument tuples stay as they are. -/
@[reducible] def guarded : Judgment → Judgment
  | .code _ ty => .code .sfin ty
  | .val ty => .val ty
  | .args tys => .args tys

/-- A code read as an s-finite code. -/
def asSFinite {context : Ctx} : {grade : Grade} → {ty : Ty} → Code context grade ty →
    Code context .sfin ty
  | .prob, _, code => Phrase.lift code
  | .sfin, _, code => code

/-- A phrase kept as written under the guarded judgment. -/
def kept {context : Ctx} : {judgment : Judgment} → Phrase context judgment →
    Phrase context (guarded judgment)
  | .code _ _, phrase => asSFinite phrase
  | .val _, phrase => phrase
  | .args _, phrase => phrase

/-- One when the weights' total is positive and zero otherwise, by the test the
categorical draw itself reads. -/
def positiveTotal {context : Ctx} {count : Nat} (weights : Val context (.tensor [count] .nnreal)) :
    Val context .nnreal :=
  Phrase.ite
    (Phrase.realLt (Phrase.real 0) (Phrase.nnrealToReal (Phrase.reduce .sum .nnreal weights)))
    one (Phrase.nnrat 0)

/-- A sampler with each categorical draw guarded by its weights' total: the
draw is scored by `positiveTotal` first, so where the total is zero the guarded
sampler has no mass instead of drawing uniformly. Binds, cases and maps are
guarded through, and everything else is kept. The guarded sampler is used in
proofs and tests and never emitted by lowering: `draw_positive` says it means
the sampler wherever the region's mass is positive. -/
def guard : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Phrase context (guarded judgment)
  | _, _, .prim (.categorical count nonzero positive) arguments =>
      Phrase.bind (left := .sfin) (right := .sfin)
        (Phrase.score (positiveTotal (argumentWeights arguments)))
        (Phrase.lift ((Phrase.prim (.categorical count nonzero positive) arguments).weaken .unit))
  | _, _, .bind source body => Phrase.bind (guard source) (guard body)
  | _, _, .sumCases scrutinee left right => Phrase.sumCases scrutinee (guard left) (guard right)
  | _, _, .vmap values body => Phrase.vmap values (guard body)
  | _, _, phrase => kept phrase
termination_by structural _ _ phrase => phrase

section Guards

open RePPL.Distributions.Categorical (reduce_laneTotal laneTotal_test_positive)

private theorem nonzero_of_finite {value : Real.NNReal}
    (positive : Real.ENNReal.finite value ≠ Real.ENNReal.zero) : value ≠ Real.NNReal.zero :=
  fun zero => positive (zero ▸ rfl)

private theorem finite_nonzero {value : Real.NNReal} (positive : value ≠ Real.NNReal.zero) :
    Real.ENNReal.finite value ≠ Real.ENNReal.zero :=
  fun zero => positive (Real.ENNReal.finite_injective zero)

/-- A phrase kept under the guarded judgment has a meaning where it has one. -/
@[trust_claim] theorem interpretable_kept {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (interpretable : Interpretable phrase) :
    Interpretable (kept phrase) := by
  cases judgment with
  | code grade ty => cases grade <;> exact interpretable
  | val ty => exact interpretable
  | args tys => exact interpretable

theorem interpretable_argumentWeights {context : Ctx} {count : Nat}
    (arguments : Args context [.tensor [count] .nnreal]) (interpretable : Interpretable arguments) :
    Interpretable (argumentWeights arguments) := by
  match arguments, interpretable with
  | .argsCons _ .argsNil, interpretable => exact interpretable.1

/-- A guarded phrase has a meaning where the phrase has one. -/
@[trust_claim] theorem interpretable_guard {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Interpretable phrase → Interpretable (guard phrase) := by
  induction phrase with
  | prim primitive arguments _ =>
      intro interpretable
      cases primitive with
      | uniform => exact interpretable_kept _ interpretable
      | categorical count nonzero positive =>
          exact ⟨⟨⟨trivial, interpretable_argumentWeights arguments interpretable⟩, trivial, trivial⟩,
            Interpretable.rename (phrase := Phrase.prim (.categorical count nonzero positive) arguments)
              interpretable _⟩
  | bind source body sourceIH bodyIH =>
      intro interpretable
      exact ⟨sourceIH interpretable.1, bodyIH interpretable.2⟩
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro interpretable
      exact ⟨interpretable.1, leftIH interpretable.2.1, rightIH interpretable.2.2⟩
  | vmap values body _ bodyIH =>
      intro interpretable
      exact ⟨interpretable.1, bodyIH interpretable.2⟩
  | _ =>
      intro interpretable
      exact interpretable_kept _ interpretable

/-- A law whose reweighting by a density is a positive multiple of a sampler's
law: the sampler is concentrated where the density is positive, since the
reweighted law gives the density's zero set no mass. -/
@[trust_claim] theorem concentrated_of_tilt {space : Space SFinite.realSource}
    (density : Hom space SFinite.weightSpace) (law sampler : SFinite.Law space)
    (factor : Real.ENNReal) (positive : factor ≠ Real.ENNReal.zero)
    (tilted : SFinite.weight density law = SFinite.scale space (factor, sampler)) :
    SFinite.Concentrated sampler (fun point => density point ≠ Real.ENNReal.zero) := by
  apply SFinite.concentrated_of_ae
  have measurable : space.toMeasurable.Measurable
      (fun point => density point = Real.ENNReal.zero) :=
    Measure.ENNRealMeasurable.eq_set (SFinite.weight_measurable density)
      (Measure.ENNRealMeasurable.constant _ _)
  have unweighed : (SFinite.weight density law).val
      (fun point => density point = Real.ENNReal.zero) = Real.ENNReal.zero := by
    rw [SFinite.weight_val]
    exact (Measure.Measure.withDensity_apply_eq_zero_iff (SFinite.weight_measurable density)
      @measurable).mpr ((Measure.Measure.null_empty _).mono fun {_} member => member.2 member.1)
  rw [tilted, SFinite.scale_val, Measure.Measure.smul_apply_measurable _ _ @measurable] at unweighed
  exact Measure.Measure.NullSet.mono ((Real.ENNReal.mul_eq_zero_iff.mp unweighed).resolve_left positive)
    fun {_} failure => Classical.byContradiction failure

/-- Every set of lanes is measurable. -/
theorem lanes_measurable_set (count : Nat) (set : Measure.Set (space (.index [count])).Carrier) :
    (space (.index [count])).toMeasurable.Measurable set := by
  rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real
    (Semantics.FirstOrder.standardBorel (Semantics.FirstOrder.index [count]))]
  exact Measure.Space.discrete_measurable _

/-- A categorical draw at a positive total is concentrated on its weighted
lanes: an unweighted lane's share is zero. -/
@[trust_claim] theorem concentrated_categorical (count : Nat) [NeZero count]
    (weights : (space (.tensor [count] .nnreal)).Carrier)
    (positive : Semantics.laneTotal count (fun lane => weights lane) ≠ Real.NNReal.zero) :
    SFinite.Concentrated
      (Laws.embed .prob (space (.index [count])) (categoricalValue count weights))
      (fun lane => weights lane ≠ Real.NNReal.zero) := by
  apply SFinite.concentrated_of_ae
  have measurable : (space (.index [count])).toMeasurable.Measurable
      (fun lane => weights lane = Real.NNReal.zero) :=
    @lanes_measurable_set count _
  have unweighed : (Laws.embed .prob (space (.index [count])) (categoricalValue count weights)).val
      (fun lane => weights lane = Real.NNReal.zero) = Real.ENNReal.zero := by
    rw [embed_categorical]
    refine (Measure.Measure.map_apply _ _ _ @measurable).trans ?_
    rw [Semantics.laneDraw_positive count _ positive, Analysis.categorical_apply]
    refine Real.ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun lane _ => ?_
    by_cases unread : weights lane = Real.NNReal.zero
    · show Real.ENNReal.mul (Real.ENNReal.finite (Real.NNReal.div (weights lane) _)) _ =
        Real.ENNReal.zero
      rw [unread, Real.NNReal.zero_div]
      exact Real.ENNReal.zero_mul _
    · rw [Measure.Measure.dirac_apply_of_not_mem _ lane (Measure.Space.discrete_measurable _) unread]
      exact Real.ENNReal.mul_zero _
  exact Measure.Measure.NullSet.mono unweighed fun {_} failure => Classical.byContradiction failure

/-- A guarded categorical draw at a positive total is the draw: the guard
scores one. -/
@[trust_claim] theorem guarded_draw {context : Ctx} (count : Nat) (nonzero : NeZero count)
    {mark : Bool} (weights : Val context (.tensor [count] .nnreal))
    (interpretable : Interpretable
      (Phrase.prim (.categorical count nonzero mark) (Phrase.argsCons weights Phrase.argsNil)))
    (guardedInterpretable : Interpretable
      (guard (Phrase.prim (.categorical count nonzero mark) (Phrase.argsCons weights Phrase.argsNil))))
    (input : (environment context).Carrier)
    (positive : Semantics.laneTotal count (fun lane => interpret weights interpretable.1 input lane) ≠
      Real.NNReal.zero) :
    Laws.embed .sfin (space (.index [count]))
        (interpret (guard (Phrase.prim (.categorical count nonzero mark)
          (Phrase.argsCons weights Phrase.argsNil))) guardedInterpretable input) =
      Laws.embed .prob (space (.index [count]))
        (interpret (Phrase.prim (.categorical count nonzero mark) (Phrase.argsCons weights Phrase.argsNil))
          interpretable input) := by
  have totalInterpretable : Interpretable (positiveTotal weights) :=
    ⟨⟨trivial, interpretable.1⟩, trivial, trivial⟩
  have drawInterpretable : Interpretable ((Phrase.prim (.categorical count nonzero mark)
      (Phrase.argsCons weights Phrase.argsNil)).weaken .unit) :=
    Interpretable.rename interpretable _
  have total : interpret (positiveTotal weights) totalInterpretable input = Real.NNReal.one := by
    have reduced : interpret (Phrase.reduce .sum .nnreal weights) interpretable.1 input =
        Semantics.laneTotal count (fun lane => interpret weights interpretable.1 input lane) :=
      reduce_laneTotal count _
    show (bif Semantics.base.realLt (Semantics.base.realLiteral 0) (Semantics.base.nnrealToReal
        (interpret (Phrase.reduce .sum .nnreal weights) interpretable.1 input))
      then interpret (one (context := context)) trivial input
      else interpret (Phrase.nnrat (context := context) 0) trivial input) = _
    rw [reduced, laneTotal_test_positive count _ positive]
    exact Real.NNReal.ofRat_one
  have scored : Laws.embed .sfin (space .unit)
      (interpret (Phrase.score (positiveTotal weights)) totalInterpretable input) =
      SFinite.pure (space .unit) () := by
    refine (scoreValue_apply _).trans ((SFinite.scale_pure _ _).symm.trans ?_)
    exact (congrArg (fun weight => SFinite.scale (space .unit)
      (Real.ENNReal.finite weight, SFinite.pure (space .unit) ())) total).trans (SFinite.scale_one _)
  refine (interpret_bind_embed (left := .sfin) (right := .sfin)
    (Phrase.score (positiveTotal weights))
    (Phrase.lift ((Phrase.prim (.categorical count nonzero mark)
      (Phrase.argsCons weights Phrase.argsNil)).weaken .unit))
    ⟨totalInterpretable, drawInterpretable⟩ input).trans ?_
  rw [scored, SFinite.pure_bind]
  exact congrArg (Laws.embed .prob (space (.index [count])))
    (interpret_rename_at _ interpretable (Renaming.weaken .unit) drawInterpretable ((), input) input
      (fun _ => rfl))

/-- At code, for an interpretable source and density: wherever the mass is
positive, the guarded sampler means the sampler. Values and argument tuples are
never built. -/
def Guards {context : Ctx} : {judgment : Judgment} → Phrase context judgment →
    Val (produces judgment :: context) .nnreal → Built context (produces judgment) → Prop
  | .code _ result, phrase, density, built =>
      ∀ (_ : Interpretable phrase) (_ : Interpretable density)
        (massInterpretable : Interpretable built.1) (samplerInterpretable : Interpretable built.2)
        (guardedInterpretable : Interpretable (guard built.2)) input,
        interpret built.1 massInterpretable input ≠ Real.NNReal.zero →
        Laws.embed .sfin (space result) (interpret (guard built.2) guardedInterpretable input) =
          Laws.embed .prob (space result) (interpret built.2 samplerInterpretable input)
  | .val _, _, _, _ => True
  | .args _, _, _, _ => True

/-- A categorical build, whatever phrase it stands for: a positive mass is a
positive tilted total, at which the guard scores one. -/
@[trust_claim] theorem guards_categorical {context : Ctx} {grade : Grade} (count : Nat)
    (nonzero : NeZero count) (weights : Val context (.tensor [count] .nnreal))
    (density : Val (.index [count] :: context) .nnreal) (phrase : Code context grade (.index [count])) :
    Guards phrase density (categorical count nonzero weights density) := by
  intro _ _ massInterpretable samplerInterpretable guardedInterpretable input positive
  refine guarded_draw count nonzero (tilt weights density) samplerInterpretable guardedInterpretable
    input fun zero => positive ?_
  have total : interpret (Phrase.reduce .sum .nnreal (tilt weights density)) massInterpretable.1 input =
      Semantics.laneTotal count
        (fun lane => interpret (tilt weights density) massInterpretable.1 input lane) :=
    reduce_laneTotal count _
  show Semantics.base.toNNReal (Semantics.base.realDiv
      (Semantics.base.nnrealToReal
        (interpret (Phrase.reduce .sum .nnreal (tilt weights density)) massInterpretable.1 input))
      (Semantics.base.nnrealToReal
        (interpret (Phrase.reduce .sum .nnreal (Phrase.tabulate (lane weights))) massInterpretable.2
          input))) = _
  rw [quotient_value, total, zero, Real.NNReal.zero_div]

@[trust_claim] theorem guards_called {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} (call : RePPL.Distributions.Categorical.Call phrase)
    (density : Val (produces judgment :: context) .nnreal) :
    Guards phrase density (called call density) := by
  obtain ⟨count, nonzero, weights, rfl, _⟩ := call
  exact guards_categorical count nonzero weights density phrase

/-- A bind: the source's guarded sampler is its sampler at a positive mass, and
the source's sampler is concentrated where the body's mass is positive, since
the source's law reweighted by that mass is a positive multiple of it. -/
@[trust_claim] theorem guards_bind {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Code context left first) (body : Code (first :: context) right result)
    (density : Val (result :: context) .nnreal) (continued : Built (first :: context) result)
    (started : Built context first)
    (bodyAnswers : Answers body (density.rename (Renaming.lift (Renaming.weaken first))) continued)
    (sourceAnswers : Answers source continued.1 started)
    (bodyGuards : Guards body (density.rename (Renaming.lift (Renaming.weaken first))) continued)
    (sourceGuards : Guards source continued.1 started) :
    Guards (Phrase.bind source body) density
      (started.1, Phrase.bind (left := .prob) (right := .prob) started.2 continued.2) := by
  intro interpretable densityInterpretable massInterpretable samplerInterpretable guardedInterpretable
    input positive
  have renamed : Interpretable (density.rename (Renaming.lift (Renaming.weaken first))) :=
    Interpretable.rename densityInterpretable _
  obtain ⟨bodyMass, _, _⟩ := bodyAnswers interpretable.2 renamed
  obtain ⟨_, _, sourceLaw⟩ := sourceAnswers interpretable.1 bodyMass
  refine (interpret_bind_embed (left := .sfin) (right := .sfin) (guard started.2) (guard continued.2)
    guardedInterpretable input).trans ?_
  refine Eq.trans ?_ (interpret_bind_embed started.2 continued.2 samplerInterpretable input).symm
  rw [sourceGuards interpretable.1 bodyMass massInterpretable samplerInterpretable.1
    guardedInterpretable.1 input positive]
  refine concentrated_of_tilt (densityAt continued.1 bodyMass input)
    (Laws.embed left (space first) (interpret source interpretable.1 input))
    (Laws.embed .prob (space first) (interpret started.2 samplerInterpretable.1 input))
    (Real.ENNReal.finite (interpret started.1 massInterpretable input))
    (finite_nonzero positive) (sourceLaw input) _ _ fun point weighed => ?_
  exact bodyGuards interpretable.2 renamed bodyMass samplerInterpretable.2 guardedInterpretable.2
    (point, input) (nonzero_of_finite (value := interpret continued.1 bodyMass (point, input)) weighed)

@[trust_claim] theorem guards_sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Val context (.sum left right)) (first : Code (left :: context) grade result)
    (second : Code (right :: context) grade result) (density : Val (result :: context) .nnreal)
    (leftBuilt : Built (left :: context) result) (rightBuilt : Built (right :: context) result)
    (firstGuards : Guards first (density.rename (Renaming.lift (Renaming.weaken left))) leftBuilt)
    (secondGuards : Guards second (density.rename (Renaming.lift (Renaming.weaken right))) rightBuilt) :
    Guards (Phrase.sumCases scrutinee first second) density
      (Phrase.valueSumCases scrutinee leftBuilt.1 rightBuilt.1,
        Phrase.sumCases scrutinee leftBuilt.2 rightBuilt.2) := by
  intro interpretable densityInterpretable massInterpretable samplerInterpretable guardedInterpretable
    input positive
  change HigherOrder.sumCases (interpret scrutinee interpretable.1)
      (interpret leftBuilt.1 massInterpretable.2.1) (interpret rightBuilt.1 massInterpretable.2.2)
      input ≠ Real.NNReal.zero at positive
  change Laws.embed .sfin (space result)
      (HigherOrder.sumCases (interpret scrutinee interpretable.1)
        (interpret (guard leftBuilt.2) guardedInterpretable.2.1)
        (interpret (guard rightBuilt.2) guardedInterpretable.2.2) input) =
    Laws.embed .prob (space result)
      (HigherOrder.sumCases (interpret scrutinee interpretable.1)
        (interpret leftBuilt.2 samplerInterpretable.2.1)
        (interpret rightBuilt.2 samplerInterpretable.2.2) input)
  rw [interpret_sumCases_at] at positive
  rw [interpret_sumCases_at, interpret_sumCases_at]
  generalize interpret scrutinee interpretable.1 input = selected at positive ⊢
  cases selected with
  | inl value =>
      exact firstGuards interpretable.2.1 (Interpretable.rename densityInterpretable _) _ _ _
        (value, input) positive
  | inr value =>
      exact secondGuards interpretable.2.2 (Interpretable.rename densityInterpretable _) _ _ _
        (value, input) positive

/-- A superposition: its mass is the lanes' total, at which the guarded lane
draw is the draw, and the draw is concentrated on lanes of positive mass. -/
@[trust_claim] theorem guards_superpose {context : Ctx} {result : Ty} (count : Nat)
    (nonzero : count ≠ 0) (body : Code (.index [count] :: context) .sfin result)
    (density : Val (result :: context) .nnreal) (built : Built (.index [count] :: context) result)
    (bodyGuards : Guards body (density.rename (Renaming.lift (Renaming.weaken (.index [count])))) built) :
    Guards (Phrase.superpose (.index [count]) body) density
      (superposition count ⟨nonzero⟩ built) := by
  haveI : NeZero count := ⟨nonzero⟩
  intro interpretable densityInterpretable massInterpretable samplerInterpretable guardedInterpretable
    input positive
  let mass : Shape.Index [count] → Real.NNReal :=
    fun lane => interpret built.1 massInterpretable (lane, input)
  have total : interpret (superposition count ⟨nonzero⟩ built).1 massInterpretable input =
      Semantics.laneTotal count mass :=
    reduce_laneTotal count _
  rw [total] at positive
  refine (interpret_bind_embed (left := .sfin) (right := .sfin)
    (guard (Phrase.prim (.categorical count ⟨nonzero⟩ true)
      (Phrase.argsCons (Phrase.tabulate built.1) Phrase.argsNil)))
    (guard built.2) guardedInterpretable input).trans ?_
  refine Eq.trans ?_ (interpret_bind_embed
    (Phrase.prim (.categorical count ⟨nonzero⟩ true)
      (Phrase.argsCons (Phrase.tabulate built.1) Phrase.argsNil))
    built.2 samplerInterpretable input).symm
  rw [guarded_draw count ⟨nonzero⟩ (Phrase.tabulate built.1) samplerInterpretable.1
    guardedInterpretable.1 input positive]
  refine concentrated_categorical count (interpret (Phrase.tabulate built.1) massInterpretable input)
    positive _ _ fun lane weighed => ?_
  exact bodyGuards interpretable (Interpretable.rename densityInterpretable _) massInterpretable
    samplerInterpretable.2 guardedInterpretable.2 (lane, input) weighed

/-- A product of extended weights in list order vanishes when any listed factor does. -/
private theorem foldr_mul_nonzero {ι : Type} (factor : ι → Real.ENNReal) :
    ∀ entries : List ι,
      entries.foldr (fun index total => Real.ENNReal.mul (factor index) total) Real.ENNReal.one ≠
        Real.ENNReal.zero →
      ∀ index, index ∈ entries → factor index ≠ Real.ENNReal.zero
  | [], _, _, member => nomatch member
  | head :: tail, product, index, member => by
      have rest : tail.foldr (fun index total => Real.ENNReal.mul (factor index) total)
          Real.ENNReal.one ≠ Real.ENNReal.zero := fun zero => product (by
        show Real.ENNReal.mul (factor head) (tail.foldr _ _) = _
        rw [zero]
        exact Real.ENNReal.mul_zero _)
      cases member with
      | head =>
          exact fun zero => product (by
            show Real.ENNReal.mul (factor head) (tail.foldr _ _) = _
            rw [zero]
            exact Real.ENNReal.zero_mul _)
      | tail _ later => exact foldr_mul_nonzero factor tail rest index later

/-- A shaped product of extended weights vanishes when any lane's factor does. -/
private theorem fold_mul_nonzero (shape : Shape) (factor : Shape.Index shape → Real.ENNReal)
    (product : Shape.fold Real.ENNReal.mul Real.ENNReal.one factor ≠ Real.ENNReal.zero)
    (index : Shape.Index shape) : factor index ≠ Real.ENNReal.zero :=
  foldr_mul_nonzero factor (Shape.enumerate shape) product index (Shape.mem_enumerate shape index)

/-- A map: a positive mass makes each lane's mass positive, so each lane's
guarded sampler is its sampler. -/
@[trust_claim] theorem guards_vmap {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : Val context (.tensor shape argument))
    (body : Code (argument :: context) grade result)
    (density : Val (.tensor shape result :: context) .nnreal) (outer : Val context .nnreal)
    (built : Built (argument :: context) result) (bodyAnswers : Answers body one built)
    (bodyGuards : Guards body one built) :
    Guards (Phrase.vmap values body) density (product values outer built) := by
  intro interpretable _ massInterpretable samplerInterpretable guardedInterpretable input positive
  obtain ⟨bodyMass, _, _⟩ := bodyAnswers interpretable.2 trivial
  have weighed := finite_nonzero positive
  rw [product_mass values outer built interpretable.1 massInterpretable.1 bodyMass massInterpretable
    input] at weighed
  have lanes : ∀ index, interpret built.1 bodyMass (interpret values interpretable.1 input index, input) ≠
      Real.NNReal.zero := fun index => nonzero_of_finite
    (fold_mul_nonzero shape _
      (fun zero => weighed ((congrArg (Real.ENNReal.mul _) zero).trans (Real.ENNReal.mul_zero _)))
      index)
  have guardedLaw : Laws.embed .sfin (space (.tensor shape result))
      (interpret (guard (product values outer built).2) guardedInterpretable input) =
      SFinite.map (ofEntries shape result) (Laws.product .sfin shape (fun index =>
        Hom.comp (Laws.embed .sfin (space result))
          (vmapFactor (interpret values interpretable.1)
            (interpret (guard built.2) guardedInterpretable.2) index)) input) :=
    (Laws.embed_map .sfin (ofEntries shape result) (Laws.product .sfin shape
        (vmapFactor (interpret values interpretable.1)
          (interpret (guard built.2) guardedInterpretable.2)) input)).trans
      (congrArg (SFinite.map (ofEntries shape result)).toFun (Laws.embed_product .sfin shape _ input))
  have samplerLaw : Laws.embed .prob (space (.tensor shape result))
      (interpret (product values outer built).2 samplerInterpretable input) =
      SFinite.map (ofEntries shape result) (Laws.product .sfin shape (fun index =>
        Hom.comp (Laws.embed .prob (space result))
          (vmapFactor (interpret values interpretable.1) (interpret built.2 samplerInterpretable.2)
            index)) input) :=
    (Laws.embed_map .prob (ofEntries shape result) (Laws.product .prob shape
        (vmapFactor (interpret values interpretable.1) (interpret built.2 samplerInterpretable.2))
          input)).trans
      (congrArg (SFinite.map (ofEntries shape result)).toFun (Laws.embed_product .prob shape _ input))
  rw [guardedLaw, samplerLaw]
  exact congrArg (SFinite.map (ofEntries shape result)).toFun
    (Laws.product_congr_at .sfin shape _ _ fun index =>
      bodyGuards interpretable.2 trivial bodyMass samplerInterpretable.2 guardedInterpretable.2
        (interpret values interpretable.1 input index, input) (lanes index))

/-- A nested `normalize`: a positive quotient has a positive tilted mass, and
the tilted build's guarded sampler is the one kept. -/
@[trust_claim] theorem guards_normalize {context : Ctx} {result : Ty}
    (body : Code context .sfin result) (density : Val (result :: context) .nnreal)
    (tilted untilted : Built context result) (tiltedGuards : Guards body density tilted) :
    Guards (Phrase.normalize body) density (quotient tilted.1 untilted.1, tilted.2) := by
  intro interpretable densityInterpretable massInterpretable samplerInterpretable guardedInterpretable
    input positive
  refine tiltedGuards interpretable.1 densityInterpretable massInterpretable.1 samplerInterpretable
    guardedInterpretable input fun zero => positive ?_
  show Semantics.base.toNNReal (Semantics.base.realDiv
      (Semantics.base.nnrealToReal (interpret tilted.1 massInterpretable.1 input))
      (Semantics.base.nnrealToReal (interpret untilted.1 massInterpretable.2 input))) = _
  rw [quotient_value, zero, Real.NNReal.zero_div]

/-- What `build` returns for a phrase, its guarded sampler answers for. -/
@[trust_claim] theorem build_guards {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ density built, build phrase density = some built → Guards phrase density built := by
  induction phrase with
  | ret value _ =>
      intro density built found
      obtain rfl := Option.some.inj found
      intro _ _ _ _ _ _ _
      rfl
  | score weight _ =>
      intro density built found
      obtain rfl := Option.some.inj found
      intro _ _ _ _ _ _ _
      rfl
  | lift body bodyGuards =>
      intro density built found
      exact bodyGuards density built found
  | realFn function argument _ =>
      intro density built found
      obtain ⟨outer, _, rfl⟩ := mapped found
      intro _ _ _ _ _ _ _
      rfl
  | prim primitive arguments _ =>
      cases primitive with
      | uniform =>
          intro density built found
          obtain ⟨outer, _, rfl⟩ := mapped found
          intro _ _ _ _ _ _ _
          rfl
      | categorical count nonzero =>
          intro density built found
          obtain rfl := Option.some.inj found
          exact guards_categorical count nonzero (argumentWeights arguments) density _
  | bind source body sourceGuards bodyGuards =>
      intro density built found
      have found : recognized (Phrase.bind source body) density _ = some built := found
      rcases recognized_cases found with ⟨call, rfl⟩ | found
      · exact guards_called call density
      · obtain ⟨continued, continuedFound, found⟩ := bound found
        obtain ⟨started, startedFound, found⟩ := bound found
        obtain rfl := Option.some.inj found
        exact guards_bind source body density continued started
          (build_answers body _ continued continuedFound) (build_answers source _ started startedFound)
          (bodyGuards _ continued continuedFound) (sourceGuards _ started startedFound)
  | sumCases scrutinee first second _ firstGuards secondGuards =>
      intro density built found
      obtain ⟨leftBuilt, leftFound, found⟩ := bound found
      obtain ⟨rightBuilt, rightFound, found⟩ := bound found
      obtain rfl := Option.some.inj found
      exact guards_sumCases scrutinee first second density leftBuilt rightBuilt
        (firstGuards _ leftBuilt leftFound) (secondGuards _ rightBuilt rightFound)
  | superpose countable body bodyGuards =>
      intro density built found
      cases countable with
      | index shape =>
          match shape, body, bodyGuards, found with
          | [count], body, bodyGuards, found =>
              have unfolded : build (Phrase.superpose (.index [count]) body) density =
                  if nonzero : count = 0 then none else
                    (build body (density.rename (Renaming.lift (Renaming.weaken (.index [count]))))).map
                      (superposition count ⟨nonzero⟩) := rfl
              rw [unfolded] at found
              split at found
              next => cases found
              next nonzero =>
                obtain ⟨lane, laneFound, rfl⟩ := mapped found
                exact guards_superpose count nonzero body density lane (bodyGuards _ lane laneFound)
          | [], _, _, found => cases found
          | _ :: _ :: _, _, _, found => cases found
      | _ => cases found
  | vmap values body _ bodyGuards =>
      intro density built found
      obtain ⟨outer, _, found⟩ := bound found
      obtain ⟨lane, laneFound, rfl⟩ := mapped found
      exact guards_vmap values body density outer lane (build_answers body one lane laneFound)
        (bodyGuards _ lane laneFound)
  | normalize body bodyGuards =>
      intro density built found
      obtain ⟨tilted, tiltedFound, found⟩ := bound found
      obtain ⟨untilted, _, rfl⟩ := mapped found
      exact guards_normalize body density tilted untilted (bodyGuards _ tilted tiltedFound)
  | _ =>
      intro density built found
      first
        | trivial
        | cases found

end Guards

/-- Where a region's mass is positive, its guarded sampler means its sampler:
scoring each categorical draw the sampler makes by whether its weights' total is
positive loses no mass. The guarded law is the sampler's law restricted to the
runs whose every such draw meets a positive total, and both laws have mass one,
so the null-event corollary follows: under the sampler's law, the event that
some draw meets a total of zero has probability zero, and almost no run reaches
the categorical's uniform convention at total zero.

The statement is almost sure and exact. It says nothing of a single run, which
may still meet a zero total on a null set, and nothing of a floating-point total
that rounds to zero. `sample_normalize_at` has no zero-mass branch and takes
`IsNormalizable`. For an `Interpretable` original program, readiness at each
`normalize` excludes zero region mass; successful rewriting alone does not. -/
@[trust_claim] theorem draw_positive {context : Ctx} {result : Ty}
    {region : Code context .sfin result} {sampler : Code context .prob result}
    {weight : Val context .nnreal} (sampled : sample region = some sampler)
    (massed : mass region = some weight) (interpretable : Interpretable region)
    (weightInterpretable : Interpretable weight) (samplerInterpretable : Interpretable sampler)
    (input : (environment context).Carrier)
    (positive : Real.ENNReal.finite (interpret weight weightInterpretable input) ≠ Real.ENNReal.zero) :
    Laws.embed .sfin (space result)
        (interpret (guard sampler) (interpretable_guard sampler samplerInterpretable) input) =
      Laws.embed .prob (space result) (interpret sampler samplerInterpretable input) := by
  unfold sample at sampled
  unfold mass at massed
  split at sampled
  next => cases sampled
  next clean =>
    obtain ⟨built, builtFound, rfl⟩ := mapped sampled
    split at massed
    next => exact absurd ‹_› clean
    next =>
      rw [builtFound] at massed
      obtain rfl : built.1 = weight := Option.some.inj massed
      exact build_guards region one built builtFound interpretable trivial weightInterpretable
        samplerInterpretable _ input (nonzero_of_finite positive)

end RePPL.Choir.Region
