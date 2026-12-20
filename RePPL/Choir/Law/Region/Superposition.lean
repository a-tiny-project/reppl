module

public import RePPL.Choir.Law.Region.Categorical
public import RePPL.Choir.Law.Region.Basic
public import RePPL.Ch.Exact.Check.Enumeration
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Distributions.Categorical.Law (laneWeights laneDraw_categorical reduce_laneTotal)

/-- Reweighting a countable sum of laws reweights each summand. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.weight_sum_val
    {space : Space SFinite.realSource} (density : Hom space SFinite.weightSpace)
    (laws : Nat → SFinite.Law space) :
    (SFinite.weight density (SFinite.Law.sum laws)).val = Measure.Measure.sum fun index =>
      (SFinite.weight density (laws index)).val := by
  rw [SFinite.weight_apply, SFinite.bind_val, SFinite.Law.sum_val, Measure.Measure.bind_sum_left]
  rfl

/-- Reweighting the zero law leaves it zero. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.weight_zero
    {space : Space SFinite.realSource} (density : Hom space SFinite.weightSpace) :
    SFinite.weight density (SFinite.zero space) = SFinite.zero space :=
  calc
    SFinite.weight density (SFinite.zero space) =
      SFinite.weight density (SFinite.scale space (Real.ENNReal.zero, SFinite.zero space)) := by
      rw [SFinite.scale_zero]
    _ = SFinite.scale space (Real.ENNReal.zero, SFinite.weight density (SFinite.zero space)) :=
      Dialect.Region.weight_scale _ _ _
    _ = SFinite.zero space := SFinite.scale_zero _

/-- The superposition's list sum is the extended reals' list sum. -/
private theorem _root_.RePPL.Choir.Dialect.Region.finite_listSum :
    ∀ values : List Real.ENNReal,
      Exact.Check.Enumeration.listSum values = Real.ENNReal.additiveLaws.listSum values
  | [] => rfl
  | head :: tail => by
      show Real.ENNReal.add head (Exact.Check.Enumeration.listSum tail) =
        Real.ENNReal.additiveLaws.add head (Real.ENNReal.additiveLaws.listSum tail)
      rw [finite_listSum tail]

/-- Lanes of masses `m` summed are the lanes' total times the categorical average
of the lanes: `Σ m_i x_i = (Σ m) Σ (m_i / Σ m) x_i`, and both sides are zero at
total zero. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.superpose_mass (count : Nat) [NeZero count]
    (mass : Shape.Index [count] → Real.NNReal) (lanes : Shape.Index [count] → Real.ENNReal) :
    Real.ENNReal.additiveLaws.listSum ((Carrier.Lanes.indexLanes count).list.map fun lane =>
        Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) (lanes lane)) =
      Real.ENNReal.mul (Real.ENNReal.finite (Carrier.Lanes.laneTotal count mass))
        (Real.ENNReal.additiveLaws.listSum ((Carrier.Lanes.indexLanes count).list.map fun lane =>
          Real.ENNReal.mul
            (Analysis.categoricalShare (Carrier.Lanes.indexLanes count).list
              (laneWeights count mass) lane)
            (lanes lane))) := by
  by_cases zero : Carrier.Lanes.laneTotal count mass = Real.NNReal.zero
  · have vanish : Real.ENNReal.additiveLaws.listSum ((Carrier.Lanes.indexLanes count).list.map
          fun lane => Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) (lanes lane)) =
        Real.ENNReal.zero := Real.ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun lane listed => by
      show Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) (lanes lane) = Real.ENNReal.zero
      rw [Dialect.Region.listSum_vanishes mass (Carrier.Lanes.indexLanes count).list zero lane
          listed]
      exact Real.ENNReal.zero_mul _
    rw [vanish, zero]
    exact (Real.ENNReal.zero_mul _).symm
  · have read : laneWeights count mass = mass := by
      unfold laneWeights
      split
      · exact absurd ‹_› zero
      · rfl
    rw [read,
      Real.ENNReal.additiveLaws.listSum_map_hom Real.ENNReal.additiveLaws
        (Real.ENNReal.mul (Real.ENNReal.finite (Carrier.Lanes.laneTotal count mass)))
        (Real.ENNReal.mul_zero _) (Real.ENNReal.mul_add _)]
    apply congrArg Real.ENNReal.additiveLaws.listSum
    apply List.map_congr_left
    intro lane _
    show _ = Real.ENNReal.mul (Real.ENNReal.finite (Carrier.Lanes.laneTotal count mass))
        (Real.ENNReal.mul
          (Real.ENNReal.finite (Real.NNReal.div (mass lane) (Carrier.Lanes.laneTotal count mass)))
          (lanes lane))
    rw [← Real.ENNReal.mul_assoc, Real.ENNReal.finite_mul_finite, Real.NNReal.mul_div_cancel _ zero]

/-- A finite superposition answers the sum of its lanes' weighted laws.
Supported syntax supplies a reading at every lane, even when all masses vanish.

The positive `count` is the number of branches. `body` is an s-finite
program parameterized by an index of that many branches, and `density` is
a nonnegative function of its result and the outer variables. `built`
provides a mass expression and probability sampler for each branch.
`bodyAnswers` states that the branch's density-weighted law is its mass times
that sampler's law. The renaming in this premise makes the density ignore
the added branch index.

The conclusion gives the same relation for the sum of all branch laws:
`superposition` sums their masses and selects a branch sampler using those
masses. `bodyAllowed` and `densityAllowed` restrict the expressions to the
supported syntax. `Answers` includes safety and the weighted-law equality on
every input region where the source and density have meanings. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_superpose {context : Ctx}
    {result : Ty} (count : Nat) (nonzero : count ≠ 0)
    (body : Code (.index [count] :: context) .sfin result)
    (density : Val (result :: context) (.real .nonneg))
    (built : Dialect.Region.Built (.index [count] :: context) result)
    (bodyAllowed : Dialect.Region.supported body = true)
    (densityAllowed : Dialect.Region.suspends density = false)
    (bodyAnswers : Dialect.Region.Answers body
      (density.rename (Renaming.lift (Renaming.weaken (.index [count])))) built) :
    Dialect.Region.Answers (Phrase.superpose (.index [count]) body) density
      (Dialect.Region.superposition count ⟨nonzero⟩ built) := by
  haveI : NeZero count := ⟨nonzero⟩
  have bodySafe := Dialect.Region.code_safe body bodyAllowed Measure.Set.univ
  have sourceSafe : Safe (Phrase.superpose (.index [count]) body) Measure.Set.univ :=
    Safe.superpose _ (safe_restrict body (fun _ _ => trivial) bodySafe)
  have densitySafe := Dialect.Region.value_safe density densityAllowed Measure.Set.univ
  have densityExtended := Dialect.Region.value_safe density densityAllowed
    (Region.extend (Measure.Set.univ : Region context) result)
  have liftedAllowed :=
    (Dialect.Region.suspends_rename density
        (Renaming.lift (Renaming.weaken (.index [count])))).trans
      densityAllowed
  have liftedGlobal := Dialect.Region.value_safe _ liftedAllowed Measure.Set.univ
  have liftedSafe := Dialect.Region.value_safe _ liftedAllowed
    (Region.extend (Measure.Set.univ : Region (.index [count] :: context)) result)
  obtain ⟨bodyMass, bodySampler, bodyLaw⟩ := bodyAnswers Measure.Set.univ bodySafe liftedSafe
  have weightsSafe := tabulate bodyMass
  have massSafe : Safe (Dialect.Region.superposition count ⟨nonzero⟩ built).1 Measure.Set.univ :=
    Safe.reduce _ _ weightsSafe
  have drawSafe : Safe (Dialect.Region.draw count ⟨nonzero⟩ (Phrase.tabulate built.1))
      Measure.Set.univ := Dialect.Region.draw_safe count ⟨nonzero⟩ _ weightsSafe
  have samplerSafe : Safe (Dialect.Region.superposition count ⟨nonzero⟩ built).2 Measure.Set.univ :=
    Meaning.bind_safe _ _ drawSafe bodySampler
  refine Dialect.Region.Answers.of_everywhere _ _ _ sourceSafe densityExtended massSafe samplerSafe
    fun input => ?_
  let mass : Shape.Index [count] → Real.NNReal := fun lane =>
    Meaning.meaning built.1 bodyMass (lane, input)
  let sampled : Shape.Index [count] → SFinite.Law (space result) := fun lane =>
    Laws.embed .prob (space result) (Meaning.meaning built.2 bodySampler (lane, input))
  let densityInput := Dialect.Region.densityAt density Measure.Set.univ densityExtended
    (Region.everywhere context input)
  have lanes : ∀ lane,
      SFinite.weight densityInput (Meaning.meaning body bodySafe (lane, input)) =
        SFinite.scale (space result) (Real.ENNReal.finite (mass lane), sampled lane) := by
    intro lane
    have law := bodyLaw (Region.everywhere (.index [count] :: context) (lane, input))
    have densityEqual : Dialect.Region.densityAt
          (density.rename (Renaming.lift (Renaming.weaken (.index [count])))) Measure.Set.univ
          liftedSafe (Region.everywhere (.index [count] :: context) (lane, input)) =
        densityInput := by
      apply Hom.ext
      intro value
      rw [Dialect.Region.densityAt_meaning _ liftedSafe liftedGlobal,
        Dialect.Region.densityAt_meaning density densityExtended densitySafe]
      exact congrArg Real.ENNReal.finite
        (Meaning.rename_at density densitySafe (Renaming.lift (Renaming.weaken (.index [count])))
          liftedGlobal (value, (lane, input)) (value, input)
          (fun boundVar => by cases boundVar <;> rfl))
    rw [densityEqual] at law
    simp only [mass, sampled, Meaning.meaning_eq_comp]
    exact law
  have weightsRead : (fun lane =>
        Meaning.meaning (Phrase.tabulate built.1) weightsSafe input lane) = mass :=
    funext fun lane => Values.tabulate_apply _ weightsSafe bodyMass input lane
  have total : Meaning.meaning (Dialect.Region.superposition count ⟨nonzero⟩ built).1 massSafe
        input = Carrier.Lanes.laneTotal count mass := by
    refine (Values.reduce_apply .sum (.real .nonneg rfl) (Phrase.tabulate built.1) massSafe
        weightsSafe input).trans
      ?_
    change Carrier.Base.base.reduce (shape := [count]) .sum (.real .nonneg rfl)
      (fun lane => Meaning.meaning (Phrase.tabulate built.1) weightsSafe input lane) = _
    erw [weightsRead]
    exact reduce_laneTotal count _
  have drawRead : (Laws.embed .prob (space (.index [count]))
        (Meaning.meaning (Dialect.Region.draw count ⟨nonzero⟩ (Phrase.tabulate built.1)) drawSafe
          input)).val =
      (Carrier.Lanes.laneDraw count mass).map (fun lane => lane)
        (Dialect.Region.lanes_measurable count) := by
    have read := Dialect.Region.embed_categorical count
      (Meaning.meaning (Phrase.tabulate built.1) weightsSafe input)
    erw [weightsRead] at read
    rw [Dialect.Region.draw_law count ⟨nonzero⟩ _ weightsSafe drawSafe input]
    exact read
  have bound := Meaning.bind_embed_everywhere
    (Dialect.Region.draw count ⟨nonzero⟩ (Phrase.tabulate built.1)) built.2 samplerSafe drawSafe
    bodySampler input
  let samplerKernel := Hom.comp (Laws.embed .prob (space result))
    (Hom.comp (Meaning.meaning built.2 bodySampler)
      (Space.pair (Hom.identity (space (.index [count])))
        (Hom.constant (space (.index [count])) (environment context) input)))
  apply SFinite.Law.ext
  rw [SFinite.scale_val]
  apply Measure.Measure.ext
  intro region measurable
  have drawn :
      (Laws.embed .prob (space result)
              (Meaning.meaning (Dialect.Region.superposition count ⟨nonzero⟩ built).2 samplerSafe
                input)).val
            region =
          Real.ENNReal.additiveLaws.listSum ((Carrier.Lanes.indexLanes count).list.map fun lane =>
            Real.ENNReal.mul
              (Analysis.categoricalShare (Carrier.Lanes.indexLanes count).list
                (laneWeights count mass) lane)
              ((sampled lane).val region)) := by
    refine (congrArg (fun law : SFinite.Law (space result) => law.val region) bound).trans ?_
    rw [SFinite.bind_val, drawRead, Measure.Measure.bind_apply _ _ @measurable]
    refine (Measure.lintegral_map _ _ (Dialect.Region.lanes_measurable count)
        ((SFinite.toKernel samplerKernel).measurable @measurable)).trans
      ?_
    rw [laneDraw_categorical, Analysis.lintegral_categorical]
    rfl
  rw [Measure.Measure.smul_apply_measurable _ _ @measurable, total, drawn]
  change (SFinite.weight densityInput
    (Meaning.meaning (Phrase.superpose (.index [count]) body) sourceSafe input)).val region = _
  rw [Meaning.superpose_everywhere _ body sourceSafe bodySafe, superposeValue_apply,
    Dialect.Region.weight_sum_val, Measure.Measure.sum_apply _ @measurable]
  have decoded :=
    Exact.Check.Enumeration.tsum_decode (Key.enumeration Carrier.Base.base (Key.index [count]))
      (Carrier.Lanes.indexLanes count).enumeration fun lane =>
        Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) ((sampled lane).val region)
  refine (Real.ENNReal.tsum_congr fun position => ?_).trans (decoded.trans
    ((Dialect.Region.finite_listSum _).trans (Dialect.Region.superpose_mass count mass _)))
  cases (Key.enumeration Carrier.Base.base (Key.index [count])).decode position with
  | none =>
      rw [Dialect.Region.weight_zero]
      exact Measure.Measure.zero_apply _
  | some lane =>
      show (SFinite.weight densityInput (Meaning.meaning body bodySafe (lane, input))).val region =
        Real.ENNReal.mul (Real.ENNReal.finite (mass lane)) ((sampled lane).val region)
      rw [lanes lane, SFinite.scale_val, Measure.Measure.smul_apply_measurable _ _ @measurable]

end RePPL.Choir.Region
