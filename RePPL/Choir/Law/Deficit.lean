module

public import RePPL.Choir.Law.Converge
public import Probability.Measure.Additive.Subtract
public import Probability.Measure.Additive.Partition
public import Probability.Measure.Normalization
public import Probability.Measure.Integral.Lebesgue.Measure
public import Probability.QuasiBorel.SFinite.Shortfall
public import Probability.Real.Extended.Natural
public import Probability.Measure.Kernel.Rejection.Attempt
public import RePPL.Ch.Meaning.Safe.FirstOrder

@[expose] public section

/-! Budget-indexed deficit certificates.

At an attempt budget a lowered module computes `WithinLaw`, the law its
constructs compose, and that law can fall short of the program's meaning. A
`Deficit budget code lost` says by how much: the module's law lies below the
meaning and misses at most `lost x` of it on every measurable set, at every
input `x`.

The laws are stated per construct and take certificates as premises. A lowered
phrase misses nothing. A bind misses its continuation's mass bound times its
source's deficit, plus its continuation's deficit integrated under the source's
law, so a continuation whose deficit depends on its input is weighed by how
often the source reaches that input. A code case misses its taken branch's
deficit, a map its lanes' deficits, a fold its steps', and a state loop its exact
tail at the budget plus the budget times its step's deficit. A retry's exact
tail is the rejection mass to the budget. `Deficit.normalize` says conditioning
on success moves a probability program's law by at most its deficit in total
variation.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Retry.Rule RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)

namespace Deficit

/-! ### Closeness of measures -/

/-- `lower` lies below `upper` and misses at most `lost` of it, on every
measurable set. -/
def Close {α : Type _} {space : Measure.Space α} (lower upper : Measure.Measure space)
    (lost : ENNReal) : Prop :=
  (∀ set, space.Measurable set → ENNReal.le (lower set) (upper set)) ∧
    ∀ set, space.Measurable set → ENNReal.le (upper set) (ENNReal.add (lower set) lost)

section Close

variable {α β : Type _} {space : Measure.Space α} {target : Measure.Space β}

theorem Close.refl (measure : Measure.Measure space) : Close measure measure ENNReal.zero :=
  ⟨fun _ _ => ENNReal.le_refl _, fun set _ => by rw [ENNReal.add_zero]; exact ENNReal.le_refl _⟩

theorem Close.mono {lower upper : Measure.Measure space} {lost more : ENNReal}
    (close : Close lower upper lost) (le : ENNReal.le lost more) : Close lower upper more :=
  ⟨close.1,
    fun set measurable => ENNReal.le_trans (close.2 set measurable) (ENNReal.add_le_add_left le _)⟩

theorem Close.trans {first second third : Measure.Measure space} {near far : ENNReal}
    (left : Close first second near) (right : Close second third far) :
    Close first third (ENNReal.add near far) :=
  ⟨fun set measurable => ENNReal.le_trans (left.1 set measurable) (right.1 set measurable),
    fun set measurable => by
      refine ENNReal.le_trans (right.2 set measurable)
        (ENNReal.le_trans (ENNReal.add_le_add_right (left.2 set measurable) far) ?_)
      rw [ENNReal.add_assoc]
      exact ENNReal.le_refl _⟩

theorem Close.map {lower upper : Measure.Measure space} {lost : ENNReal}
    (close : Close lower upper lost) (function : α → β)
    (measurable : Measure.MeasurableMap space target function) :
    Close (lower.map function measurable) (upper.map function measurable) lost :=
  ⟨fun set setMeasurable => by
      rw [Measure.Measure.map_apply _ _ _ setMeasurable,
        Measure.Measure.map_apply _ _ _ setMeasurable]
      exact close.1 _ (measurable setMeasurable), fun set setMeasurable => by
        rw [Measure.Measure.map_apply _ _ _ setMeasurable,
          Measure.Measure.map_apply _ _ _ setMeasurable]
        exact close.2 _ (measurable setMeasurable)⟩

/-- THE BIND COMPARISON. Binding a close source against close fibers misses at
most the fibers' mass bound times the source's deficit, plus the fibers'
deficits integrated under the larger source. -/
theorem Close.bind {sourceLower sourceUpper : Measure.Measure space}
    {kernelLower kernelUpper : Measure.Kernel space target} {lost bound : ENNReal}
    {fiberLost : α → ENNReal} (source : Close sourceLower sourceUpper lost)
    (finite : ENNReal.Finite (sourceUpper Measure.Set.univ))
    (fibers : ∀ value, Close (kernelLower value) (kernelUpper value) (fiberLost value))
    (mass : ∀ value, ENNReal.le (kernelUpper value Measure.Set.univ) bound) :
    Close (sourceLower.bind kernelLower) (sourceUpper.bind kernelUpper)
      (ENNReal.add (ENNReal.mul bound lost) (Measure.lintegral sourceUpper fiberLost)) := by
  refine ⟨fun set measurable => ?_, fun set measurable => ?_⟩
  · rw [Measure.Measure.bind_apply _ _ measurable, Measure.Measure.bind_apply _ _ measurable]
    exact ENNReal.le_trans (Measure.lintegral_mono _ fun value => (fibers value).1 set measurable)
      (Measure.lintegral_mono_measure _ _ _ source.1)
  · have lowerFinite : Measure.Measure.IsFinite sourceLower :=
      ⟨ENNReal.finite_of_le (source.1 _ space.univ) finite⟩
    have split := Measure.Measure.subtract_add lowerFinite source.1
    have restMass : ENNReal.le (Measure.Measure.subtract lowerFinite source.1 Measure.Set.univ)
        lost := by
      rw [Measure.Measure.subtract_apply lowerFinite source.1 space.univ]
      apply ENNReal.sub_le_iff_le_add.mpr
      rw [ENNReal.add_comm]
      exact source.2 _ space.univ
    have lowerMeasurable := kernelLower.measurable measurable
    have upperMeasurable := kernelUpper.measurable measurable
    have pointwise : (fun value => kernelUpper value set) =
        fun value =>
          ENNReal.add (ENNReal.sub (kernelUpper value set) (kernelLower value set))
            (kernelLower value set) := funext fun value =>
      (ENNReal.sub_add_cancel ((fibers value).1 set measurable)).symm
    rw [Measure.Measure.bind_apply _ _ measurable, Measure.Measure.bind_apply _ _ measurable,
      pointwise, Measure.lintegral_add _ (upperMeasurable.sub lowerMeasurable) lowerMeasurable]
    have excess : ENNReal.le
        (Measure.lintegral sourceUpper fun value =>
          ENNReal.sub (kernelUpper value set) (kernelLower value set))
        (Measure.lintegral sourceUpper fiberLost) :=
      Measure.lintegral_mono _ fun value => ENNReal.sub_le_iff_le_add.mpr (by
        rw [ENNReal.add_comm]
        exact (fibers value).2 set measurable)
    have restBound : ENNReal.le
        (Measure.lintegral (Measure.Measure.subtract lowerFinite source.1) fun value =>
          kernelLower value set)
        (ENNReal.mul bound lost) := by
      refine ENNReal.le_trans
        (Measure.lintegral_mono _ fun value =>
          ENNReal.le_trans ((fibers value).1 set measurable)
            (ENNReal.le_trans ((kernelUpper value).mono (Measure.Set.subset_univ set))
              (mass value)))
        ?_
      rw [Measure.lintegral_const]
      exact ENNReal.mul_le_mul_left restMass bound
    have restSplit : Measure.lintegral sourceUpper (fun value => kernelLower value set) =
        ENNReal.add
          (Measure.lintegral (Measure.Measure.subtract lowerFinite source.1) fun value =>
            kernelLower value set)
          (Measure.lintegral sourceLower fun value => kernelLower value set) := by
      conv => lhs; rw [← split]
      exact Measure.lintegral_add_measure _ _ _
    rw [restSplit]
    refine ENNReal.le_trans (ENNReal.add_le_add excess (ENNReal.add_le_add_right restBound _)) ?_
    rw [← ENNReal.add_assoc, ENNReal.add_comm _ (Measure.lintegral sourceLower _),
      ENNReal.add_comm (Measure.lintegral sourceUpper fiberLost)]
    exact ENNReal.le_refl _

/-- Conditioning a close probability measure's lower part on its mass moves it
by at most the deficit, in each direction, on every measurable set. Nothing is
asked of the deficit or of the lower part's mass: a conditioned measure is any
probability measure that the mass scales back to the lower part. -/
theorem Close.condition {lower upper conditioned : Measure.Measure space} {lost : ENNReal}
    (close : Close lower upper lost) (probability : Measure.Measure.IsProbability upper)
    (conditionedProbability : Measure.Measure.IsProbability conditioned)
    (scaled : Measure.Measure.smul (lower Measure.Set.univ) conditioned = lower)
    (set : Measure.Set α) (measurable : space.Measurable set) :
    ENNReal.le (conditioned set) (ENNReal.add (upper set) lost) ∧
      ENNReal.le (upper set) (ENNReal.add (conditioned set) lost) := by
  have massBelow : ENNReal.le (lower Measure.Set.univ) ENNReal.one :=
    probability.univ_eq_one ▸ close.1 _ space.univ
  have massFinite : ENNReal.Finite (lower Measure.Set.univ) :=
    ENNReal.finite_of_le massBelow (ENNReal.natural_one ▸ ENNReal.natural_finite 1)
  have gap : ENNReal.le (ENNReal.sub ENNReal.one (lower Measure.Set.univ)) lost := by
    apply ENNReal.sub_le_iff_le_add.mpr
    rw [← probability.univ_eq_one, ENNReal.add_comm]
    exact close.2 _ space.univ
  have lowerAt : lower set = ENNReal.mul (lower Measure.Set.univ) (conditioned set) := by
    conv => lhs; rw [← scaled]
    exact Measure.Measure.smul_apply_measurable _ _ measurable
  have conditionedBelow : ENNReal.le (conditioned set) ENNReal.one :=
    conditionedProbability.univ_eq_one ▸ conditioned.mono (Measure.Set.subset_univ set)
  have whole : ENNReal.add (ENNReal.sub ENNReal.one (lower Measure.Set.univ))
        (lower Measure.Set.univ) = ENNReal.one := ENNReal.sub_add_cancel massBelow
  constructor
  · have split : conditioned set =
        ENNReal.add
          (ENNReal.mul (ENNReal.sub ENNReal.one (lower Measure.Set.univ)) (conditioned set))
          (lower set) := by
      rw [lowerAt, ENNReal.mul_comm (ENNReal.sub _ _), ENNReal.mul_comm (lower Measure.Set.univ),
        ← ENNReal.mul_add, whole, ENNReal.mul_one]
    rw [split]
    have scaledGap : ENNReal.le
        (ENNReal.mul (ENNReal.sub ENNReal.one (lower Measure.Set.univ)) (conditioned set))
        lost := by
      refine ENNReal.le_trans (ENNReal.mul_le_mul_left conditionedBelow _) ?_
      rw [ENNReal.mul_one]
      exact gap
    refine ENNReal.le_trans (ENNReal.add_le_add scaledGap (close.1 set measurable)) ?_
    rw [ENNReal.add_comm]
    exact ENNReal.le_refl _
  · have parts := upper.add_complement measurable
    have lowerParts := lower.add_complement measurable
    rw [probability.univ_eq_one] at parts
    have complementBelow := close.1 _ (space.complement measurable)
    have sum : ENNReal.le (ENNReal.add (upper set) (lower Measure.Set.univ))
        (ENNReal.add (ENNReal.add (ENNReal.sub ENNReal.one (lower Measure.Set.univ)) (lower set))
          (lower Measure.Set.univ)) := by
      have expand : ENNReal.add (upper set) (lower Measure.Set.univ) =
          ENNReal.add (ENNReal.add (upper set) (lower set))
            (lower (Measure.Set.complement set)) := by rw [← lowerParts, ENNReal.add_assoc]
      have collapse : ENNReal.add (ENNReal.add (upper set) (lower set))
            (upper (Measure.Set.complement set)) =
          ENNReal.add (ENNReal.add (ENNReal.sub ENNReal.one (lower Measure.Set.univ)) (lower set))
            (lower Measure.Set.univ) := by
        rw [ENNReal.add_comm (upper set) (lower set), ENNReal.add_assoc (lower set), parts,
          ENNReal.add_comm (ENNReal.sub ENNReal.one _) (lower set), ENNReal.add_assoc (lower set),
          whole]
      rw [expand, ← collapse]
      exact ENNReal.add_le_add_left complementBelow _
    have upperAt := ENNReal.le_of_add_le_add_right_of_finite massFinite sum
    refine ENNReal.le_trans upperAt ?_
    have lowerBelow : ENNReal.le (lower set) (conditioned set) := by
      rw [lowerAt]
      refine ENNReal.le_trans (ENNReal.mul_le_mul_right massBelow _) ?_
      rw [ENNReal.one_mul]
      exact ENNReal.le_refl _
    refine ENNReal.le_trans (ENNReal.add_le_add gap lowerBelow) ?_
    rw [ENNReal.add_comm]
    exact ENNReal.le_refl _

end Close

end Deficit

/-! ### The certificate -/

/-- At budget `budget`, the module's law lies below the program's meaning and
misses at most `lost x` of it on every measurable set, at every input `x`. -/
def Deficit {context : Ctx} {grade : Grade} {ty : Ty} (budget : Nat) (code : Code context grade ty)
    (lost : (environment context).Carrier → ENNReal) : Prop :=
  ∃ (law : Hom (environment context) (laws .sfin (space ty)))
    (safe : Safe code Measure.Set.univ),
    Loop.WithinLaw budget code law ∧
      ∀ point,
        Deficit.Close (law point).val (Laws.embed grade (space ty) (meaning code safe point)).val
          (lost point)

namespace Deficit

variable {budget : Nat}

/-! ### Laws -/

theorem one_finite : ENNReal.Finite ENNReal.one := ENNReal.natural_one ▸ ENNReal.natural_finite 1

theorem probability_mass_le {space : Space SFinite.realSource} (law : (laws .prob space).Carrier) :
    ENNReal.le ((Laws.embed .prob space law).val Measure.Set.univ) ENNReal.one := by
  show ENNReal.le ((SFinite.ofProbability law).val Measure.Set.univ) _
  rw [(SFinite.ofProbability_probability law).univ_eq_one]
  exact ENNReal.le_refl _

theorem sfinite_pure_mass_le {space : Space SFinite.realSource} (value : space.Carrier) :
    ENNReal.le ((SFinite.pure space value).val Measure.Set.univ) ENNReal.one := by
  have equal := SFinite.mass_pure (space := space) value
  rw [SFinite.mass_apply] at equal
  rw [equal]
  exact ENNReal.le_refl _

theorem pure_mass_le {ty : Ty} (value : (space ty).Carrier) :
    ENNReal.le ((Laws.unit .sfin (space ty) value).val Measure.Set.univ) ENNReal.one :=
  sfinite_pure_mass_le (space := space ty) value

/-- A lowered phrase's module computes its meaning, so it misses nothing. -/
theorem lowered {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    (lowered : code.lowered = true) : Deficit budget code fun _ => ENNReal.zero :=
  ⟨_, Iterate.safe_of_lowered code lowered, .leaf lowered _, fun _ => Close.refl _⟩

/-- A deficit bound may be raised. -/
theorem mono {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {lost more : (environment context).Carrier → ENNReal} (deficit : Deficit budget code lost)
    (le : ∀ point, ENNReal.le (lost point) (more point)) : Deficit budget code more :=
  let ⟨law, safe, within, close⟩ := deficit
  ⟨law, safe, within, fun point => (close point).mono (le point)⟩

/-- A deficit bounded at every input is bounded uniformly. -/
theorem uniform {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {lost : (environment context).Carrier → ENNReal} {bound : ENNReal}
    (deficit : Deficit budget code lost) (le : ∀ point, ENNReal.le (lost point) bound) :
    Deficit budget code fun _ => bound :=
  deficit.mono le

/-- A lift carries its body's law and meaning, so its body's deficit. -/
theorem lift {context : Ctx} {ty : Ty} {code : Code context .prob ty}
    {lost : (environment context).Carrier → ENNReal} (deficit : Deficit budget code lost) :
    Deficit budget (Phrase.lift code) lost :=
  let ⟨law, safe, within, close⟩ := deficit
  ⟨law, Safe.lift safe, .lift within, fun point => by
    have equal : meaning (Phrase.lift code) (Safe.lift safe) point =
        SFinite.ofProbability (meaning code safe point) :=
      (meaning_apply _ _ point).trans ((lift_apply code _ _).trans
        (congrArg SFinite.ofProbability (meaning_apply code safe point).symm))
    show Close _ (meaning (Phrase.lift code) (Safe.lift safe) point).val _
    rw [equal]
    exact close point⟩

/-- A promote that is not a state loop carries its body's law, and its meaning
reads as its body's. -/
theorem promote {context : Ctx} {ty : Ty} {code : Code context .sfin ty}
    {lost : (environment context).Carrier → ENNReal} (unfixed : Lower.Fragment.IsFix code = false)
    (safe : Safe (Code.promote code) Measure.Set.univ) (deficit : Deficit budget code lost) :
    Deficit budget (Code.promote code) lost :=
  let ⟨law, bodySafe, within, close⟩ := deficit
  ⟨law, safe, .promote unfixed within, fun point => by
    have equal := promote_apply code safe bodySafe point
    show Close _ (SFinite.ofProbability _).val _
    rw [equal]
    exact close point⟩

/-- `fail` has the zero law and the zero meaning. -/
theorem fail {context : Ctx} {ty : Ty} :
    Deficit budget (Phrase.fail : Code context .sfin ty) fun _ => ENNReal.zero :=
  ⟨_, Safe.fail, .fail, fun point => by
    show Close _ (meaning (Phrase.fail : Code context .sfin ty) Safe.fail point).val _
    rw [fail_apply]
    exact Close.refl _⟩

/-- `Close.bind` for laws bound in context, at one point of the context. -/
theorem Close.bindContext {parameter domain codomain : Space SFinite.realSource}
    {sourceLower sourceUpper : Hom parameter (laws .sfin domain)}
    {kernelLower kernelUpper : Hom (Space.product parameter domain) (laws .sfin codomain)}
    {lost bound : ENNReal} {fiberLost : domain.Carrier → ENNReal} (point : parameter.Carrier)
    (source : Close (sourceLower point).val (sourceUpper point).val lost)
    (finite : ENNReal.Finite ((sourceUpper point).val Measure.Set.univ))
    (fibers : ∀ value,
      Close (kernelLower (point, value)).val (kernelUpper (point, value)).val (fiberLost value))
    (mass : ∀ value, ENNReal.le ((kernelUpper (point, value)).val Measure.Set.univ) bound) :
    Close (Laws.bindContext .sfin sourceLower kernelLower point).val
      (Laws.bindContext .sfin sourceUpper kernelUpper point).val
      (ENNReal.add (ENNReal.mul bound lost)
        (Measure.lintegral (sourceUpper point).val fiberLost)) := by
  rw [Laws.bindContext_apply, Laws.bindContext_apply]
  exact Close.bind source finite fibers mass

/-- BIND. The continuation's deficit is integrated under the source's law, and
the source's deficit is weighed by a bound on the continuation's mass. -/
theorem bind {context : Ctx} {first result : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right result}
    {sourceLost : (environment context).Carrier → ENNReal}
    {bodyLost : (environment (first :: context)).Carrier → ENNReal}
    (bound : (environment context).Carrier → ENNReal) (sourceSafe : Safe source Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (sourceDeficit : Deficit budget source sourceLost)
    (bodyDeficit : Deficit budget body bodyLost)
    (finite : ∀ point,
      ENNReal.Finite
        ((Laws.embed left (space first) (meaning source sourceSafe point)).val Measure.Set.univ))
    (mass : ∀ value point,
      ENNReal.le
        ((Laws.embed right (space result) (meaning body bodySafe (value, point))).val
          Measure.Set.univ)
        (bound point)) :
    Deficit budget (Code.bind source body) fun point =>
      ENNReal.add (ENNReal.mul (bound point) (sourceLost point))
        (Measure.lintegral (Laws.embed left (space first) (meaning source sourceSafe point)).val
          fun value => bodyLost (value, point)) := by
  obtain ⟨sourceLaw, _, sourceWithin, sourceClose⟩ := sourceDeficit
  obtain ⟨bodyLaw, _, bodyWithin, bodyClose⟩ := bodyDeficit
  have safe : Safe (Code.bind source body) Measure.Set.univ :=
    bind_safe source body sourceSafe (safe_restrict body (fun _ _ => trivial) bodySafe)
  refine ⟨_, safe, .bind sourceWithin bodyWithin, fun point => ?_⟩
  have equal := congrArg
    (fun law : Hom (environment context) (laws .sfin (space result)) => (law point).val)
    (Sound.embed_interpret_bind source body safe sourceSafe bodySafe)
  rw [QuasiBorel.Hom.comp_apply] at equal
  rw [← equal]
  exact Close.bindContext point (sourceClose point) (finite point)
    (fun value => bodyClose (value, point)) (fun value => mass value point)

/-- BIND, at the probability grade: the source has mass one and the
continuation has mass one, so the source's deficit counts once. -/
theorem bind_probability {context : Ctx} {first result : Ty} {source : Code context .prob first}
    {body : Code (first :: context) .prob result}
    {sourceLost : (environment context).Carrier → ENNReal}
    {bodyLost : (environment (first :: context)).Carrier → ENNReal}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (sourceDeficit : Deficit budget source sourceLost)
    (bodyDeficit : Deficit budget body bodyLost) :
    Deficit budget (Code.bind source body) fun point =>
      ENNReal.add (sourceLost point)
        (Measure.lintegral (Laws.embed .prob (space first) (meaning source sourceSafe point)).val
          fun value => bodyLost (value, point)) :=
  (bind (fun _ => ENNReal.one) sourceSafe bodySafe sourceDeficit bodyDeficit
      (fun _ => ENNReal.finite_of_le (probability_mass_le _) one_finite)
      (fun _ _ => probability_mass_le _)).mono
    fun _ => by
      rw [ENNReal.one_mul]
      exact ENNReal.le_refl _

/-- CODE CASE. A case misses its taken branch's deficit. -/
theorem sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    {scrutinee : context ⊢ left ⊕ right} {onLeft : Code (left :: context) grade result}
    {onRight : Code (right :: context) grade result}
    {leftLost : (environment (left :: context)).Carrier → ENNReal}
    {rightLost : (environment (right :: context)).Carrier → ENNReal}
    (lowered : scrutinee.lowered = true) (leftSafe : Safe onLeft Measure.Set.univ)
    (rightSafe : Safe onRight Measure.Set.univ) (leftDeficit : Deficit budget onLeft leftLost)
    (rightDeficit : Deficit budget onRight rightLost) :
    Deficit budget (Code.sumCases scrutinee onLeft onRight) fun point =>
      match meaning scrutinee (Iterate.safe_of_lowered scrutinee lowered) point with
      | .inl value => leftLost (value, point)
      | .inr value => rightLost (value, point) := by
  obtain ⟨leftLaw, _, leftWithin, leftClose⟩ := leftDeficit
  obtain ⟨rightLaw, _, rightWithin, rightClose⟩ := rightDeficit
  have scrutineeSafe := Iterate.safe_of_lowered scrutinee lowered
  have safe : Safe (Code.sumCases scrutinee onLeft onRight) Measure.Set.univ := Safe.sumCases
    scrutineeSafe (safe_restrict onLeft (fun _ _ => trivial) leftSafe)
    (safe_restrict onRight (fun _ _ => trivial) rightSafe)
  refine ⟨_, safe, .sumCases lowered scrutineeSafe leftWithin rightWithin, fun point => ?_⟩
  have equal := congrArg
    (fun law : Hom (environment context) (laws .sfin (space result)) => (law point).val)
    (Sound.embed_interpret_sumCases scrutinee onLeft onRight safe leftSafe rightSafe)
  rw [QuasiBorel.Hom.comp_apply] at equal
  rw [← equal, sumCases_apply, sumCases_apply]
  show Close _ _ (match meaning scrutinee scrutineeSafe point with
    | .inl value => leftLost (value, point)
    | .inr value => rightLost (value, point))
  cases meaning scrutinee scrutineeSafe point with
  | inl value => exact leftClose (value, point)
  | inr value => exact rightClose (value, point)

/-! ### State loops -/

section Loop

variable {context : Ctx} {state result : Ty}

theorem stateAccepted_mass
    (step : Hom (environment (state :: context)) (laws .sfin (space (.sum state result))))
    (stepMass : ∀ point, ENNReal.le ((step point).val Measure.Set.univ) ENNReal.one) :
    (count : Nat) →
      ∀ point, ENNReal.le ((stateAccepted step count point).val Measure.Set.univ) ENNReal.one
  | 0, _ => by
      show ENNReal.le ((SFinite.zero _).val Measure.Set.univ) _
      rw [SFinite.zero_val, Measure.Measure.zero_apply]
      exact ENNReal.zero_le _
  | count + 1, point => by
      show ENNReal.le ((Laws.bindContext .sfin step _ point).val Measure.Set.univ) _
      rw [Laws.bindContext_apply]
      refine ENNReal.le_trans (SFinite.bind_mass_le _ _ fun outcome => ?_) (stepMass point)
      cases outcome with
      | inl next =>
          rw [StateLoop.stateKernel_inl]
          exact stateAccepted_mass step stepMass count _
      | inr value =>
          rw [StateLoop.stateKernel_inr]
          exact pure_mass_le value

/-- `count` runs of close steps answer close parts: each run adds the step's
deficit. -/
theorem stateAccepted_close
    {lower upper : Hom (environment (state :: context)) (laws .sfin (space (.sum state result)))}
    {lost : (environment context).Carrier → ENNReal}
    (close : ∀ point, Close (lower point).val (upper point).val (lost point.2))
    (upperMass : ∀ point, ENNReal.le ((upper point).val Measure.Set.univ) ENNReal.one) :
    (count : Nat) →
      ∀ point,
        Close (stateAccepted lower count point).val (stateAccepted upper count point).val
          (ENNReal.mul (ENNReal.natural count) (lost point.2))
  | 0, _ => by
      rw [ENNReal.natural_zero, ENNReal.zero_mul]
      exact Close.refl _
  | count + 1, point => by
      have run :=
        Close.bindContext (fiberLost := fun _ => ENNReal.mul (ENNReal.natural count) (lost point.2))
          (bound := ENNReal.one) (kernelLower := stateKernel (stateAccepted lower count))
          (kernelUpper := stateKernel (stateAccepted upper count)) point (close point)
          (ENNReal.finite_of_le (upperMass point) (ENNReal.natural_one ▸ ENNReal.natural_finite 1))
          (fun outcome => by
            cases outcome with
            | inl next =>
                show Close (Space.curry (stateKernel _) point (Sum.inl next)).val
                  (Space.curry (stateKernel _) point (Sum.inl next)).val _
                rw [StateLoop.stateKernel_inl, StateLoop.stateKernel_inl]
                exact stateAccepted_close close upperMass count (next, point.2)
            | inr value =>
                show Close (Space.curry (stateKernel _) point (Sum.inr value)).val
                  (Space.curry (stateKernel _) point (Sum.inr value)).val _
                rw [StateLoop.stateKernel_inr, StateLoop.stateKernel_inr]
                exact (Close.refl _).mono (ENNReal.zero_le _)) (fun outcome => by
                  cases outcome with
                  | inl next =>
                      show ENNReal.le
                        ((Space.curry (stateKernel (stateAccepted upper count)) point
                            (Sum.inl next)).val
                          Measure.Set.univ)
                        ENNReal.one
                      rw [StateLoop.stateKernel_inl]
                      exact stateAccepted_mass upper upperMass count _
                  | inr value =>
                      show ENNReal.le
                        ((Space.curry (stateKernel (stateAccepted upper count)) point
                            (Sum.inr value)).val
                          Measure.Set.univ)
                        ENNReal.one
                      rw [StateLoop.stateKernel_inr]
                      exact pure_mass_le value)
      refine run.mono ?_
      rw [Measure.lintegral_const, ENNReal.one_mul, ENNReal.natural_add, ENNReal.natural_one,
        ENNReal.mul_comm (ENNReal.add _ _), ENNReal.mul_add, ENNReal.mul_one, ENNReal.add_comm,
        ENNReal.mul_comm (lost point.2)]
      refine ENNReal.add_le_add_right ?_ _
      refine ENNReal.le_trans (ENNReal.mul_le_mul_left (upperMass point) _) ?_
      rw [ENNReal.mul_one]
      exact ENNReal.le_refl _

/-- STATE LOOP. A state loop misses its exact tail at the budget, the gap
between `budget` runs of its step's own law and its meaning, plus the budget
times a bound on its step's deficit that holds at every state. The bound is
uniform over states; a law that integrates the step's deficit along the states
the loop visits is tighter and waits for a model that needs it. -/
theorem stateLoop {grade : Grade} {init : Val context state}
    {step : Code (state :: context) grade (.sum state result)}
    {stepLost : (environment (state :: context)).Carrier → ENNReal}
    {lost tail : (environment context).Carrier → ENNReal}
    (frame : Lower.Fragment.StateFrame init step = true) (initSafe : Safe init Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ)
    (safe : Safe (Code.stateLoop init step) Measure.Set.univ)
    (stepDeficit : Deficit budget step stepLost)
    (uniform : ∀ point, ENNReal.le (stepLost point) (lost point.2))
    (stepMass : ∀ point,
      ENNReal.le
        ((Laws.embed grade (space (.sum state result)) (meaning step stepSafe point)).val
          Measure.Set.univ)
        ENNReal.one)
    (exact : ∀ point,
      Close
        (stateAccepted (Hom.comp (Laws.embed grade _) (meaning step stepSafe)) budget
          (meaning init initSafe point, point)).val
        (Laws.embed .prob (space result) (meaning (Code.stateLoop init step) safe point)).val
        (tail point)) :
    Deficit budget (Code.stateLoop init step) fun point =>
      ENNReal.add (tail point) (ENNReal.mul (ENNReal.natural budget) (lost point)) := by
  obtain ⟨stepLaw, _, within, close⟩ := stepDeficit
  refine ⟨_, safe, .stateLoop frame initSafe within, fun point => ?_⟩
  have near := stateAccepted_close (lower := stepLaw)
    (upper := Hom.comp (Laws.embed grade _) (meaning step stepSafe))
    (fun current => (close current).mono (uniform current)) stepMass budget
    (meaning init initSafe point, point)
  refine (near.trans (exact point)).mono ?_
  rw [ENNReal.add_comm]
  exact ENNReal.le_refl _

end Loop

/-! ### Products and maps -/

section Product

theorem Close.lawBind {domain codomain : Space SFinite.realSource}
    {sourceLower sourceUpper : SFinite.Law domain}
    {kernelLower kernelUpper : Hom domain (SFinite.object codomain)} {lost bound : ENNReal}
    {fiberLost : domain.Carrier → ENNReal} (source : Close sourceLower.val sourceUpper.val lost)
    (finite : ENNReal.Finite (sourceUpper.val Measure.Set.univ))
    (fibers : ∀ value, Close (kernelLower value).val (kernelUpper value).val (fiberLost value))
    (mass : ∀ value, ENNReal.le ((kernelUpper value).val Measure.Set.univ) bound) :
    Close (SFinite.bind sourceLower kernelLower).val (SFinite.bind sourceUpper kernelUpper).val
      (ENNReal.add (ENNReal.mul bound lost) (Measure.lintegral sourceUpper.val fiberLost)) := by
  rw [SFinite.bind_val, SFinite.bind_val]
  exact Close.bind source finite fibers mass

theorem Close.lawMap {domain codomain : Space SFinite.realSource} {lower upper : SFinite.Law domain}
    {lost : ENNReal} (close : Close lower.val upper.val lost) (function : Hom domain codomain) :
    Close (SFinite.map function lower).val (SFinite.map function upper).val lost := by
  rw [SFinite.map_val, SFinite.map_val]
  exact close.map _ _

theorem Close.product {left right : Space SFinite.realSource}
    {firstLower firstUpper : SFinite.Law left} {secondLower secondUpper : SFinite.Law right}
    {firstLost secondLost bound : ENNReal} (first : Close firstLower.val firstUpper.val firstLost)
    (second : Close secondLower.val secondUpper.val secondLost)
    (finite : ENNReal.Finite (firstUpper.val Measure.Set.univ))
    (mass : ENNReal.le (secondUpper.val Measure.Set.univ) bound) :
    Close (SFinite.product left right (firstLower, secondLower)).val
      (SFinite.product left right (firstUpper, secondUpper)).val
      (ENNReal.add (ENNReal.mul bound firstLost)
        (ENNReal.mul secondLost (firstUpper.val Measure.Set.univ))) := by
  rw [SFinite.product_apply, SFinite.product_apply, ← Measure.lintegral_const]
  exact Close.lawBind first finite
    (fun value =>
      show Close (SFinite.map (Space.pairLeft left right value) secondLower).val
        (SFinite.map (Space.pairLeft left right value) secondUpper).val secondLost
        from second.lawMap _)
    (fun value => by
      show ENNReal.le
        ((SFinite.map (Space.pairLeft left right value) secondUpper).val Measure.Set.univ) bound
      rw [SFinite.map_univ]
      exact mass)

theorem product_mass {left right : Space SFinite.realSource} (first : SFinite.Law left)
    (second : SFinite.Law right) :
    (SFinite.product left right (first, second)).val Measure.Set.univ =
      ENNReal.mul (second.val Measure.Set.univ) (first.val Measure.Set.univ) := by
  rw [SFinite.product_apply, SFinite.bind_univ, ← Measure.lintegral_const]
  exact congrArg _ (funext fun value => SFinite.map_univ (Space.pairLeft left right value) second)

theorem mul_le_one {first second : ENNReal} (firstBelow : ENNReal.le first ENNReal.one)
    (secondBelow : ENNReal.le second ENNReal.one) :
    ENNReal.le (ENNReal.mul first second) ENNReal.one :=
  ENNReal.le_trans (ENNReal.mul_le_mul firstBelow secondBelow) (by
    rw [ENNReal.mul_one]
    exact ENNReal.le_refl _)

/-- Independent products of close factors of mass at most one miss at most the
count times the factors' deficit. -/
theorem Close.sequence {domain space : Space SFinite.realSource} (point : domain.Carrier)
    {lost : ENNReal} :
    (count : Nat) →
      (lower upper : Fin count → Hom domain (SFinite.object space)) →
      (∀ index, Close (lower index point).val (upper index point).val lost) →
      (∀ index, ENNReal.le ((upper index point).val Measure.Set.univ) ENNReal.one) →
      Close (SFinite.sequence count lower point).val (SFinite.sequence count upper point).val
          (ENNReal.mul (ENNReal.natural count) lost) ∧
        ENNReal.le ((SFinite.sequence count upper point).val Measure.Set.univ) ENNReal.one
  | 0, _, _, _, _ => by
      rw [ENNReal.natural_zero, ENNReal.zero_mul, SFinite.sequence_zero, SFinite.sequence_zero]
      exact ⟨Close.refl _, sfinite_pure_mass_le _⟩
  | count + 1, lower, upper, close, mass => by
      obtain ⟨restClose, restMass⟩ := Close.sequence point count (fun index => lower index.succ)
        (fun index => upper index.succ) (fun index => close index.succ)
        (fun index => mass index.succ)
      rw [SFinite.sequence_succ, SFinite.sequence_succ]
      refine ⟨((Close.product (close 0) restClose (ENNReal.finite_of_le (mass 0) one_finite)
              restMass).lawMap
            _).mono
          ?_,
        ?_⟩
      · rw [ENNReal.one_mul, ENNReal.natural_add, ENNReal.natural_one,
          ENNReal.mul_comm (ENNReal.add _ _), ENNReal.mul_add, ENNReal.mul_one, ENNReal.add_comm]
        refine ENNReal.add_le_add_right ?_ _
        refine ENNReal.le_trans (ENNReal.mul_le_mul_left (mass 0) _) ?_
        rw [ENNReal.mul_one, ENNReal.mul_comm]
        exact ENNReal.le_refl _
      · rw [SFinite.map_univ, product_mass]
        exact mul_le_one restMass (mass 0)

/-- A shape's product of close factors of mass at most one misses at most the
shape's size times the factors' deficit. -/
theorem Close.shapeProduct {domain space : Space SFinite.realSource} (point : domain.Carrier)
    {lost : ENNReal} (shape : Shape)
    (lower upper : Shape.Index shape → Hom domain (SFinite.object space))
    (close : ∀ index, Close (lower index point).val (upper index point).val lost)
    (mass : ∀ index, ENNReal.le ((upper index point).val Measure.Set.univ) ENNReal.one) :
    Close (Laws.product .sfin shape lower point).val (Laws.product .sfin shape upper point).val
        (ENNReal.mul (ENNReal.natural (Shape.size shape)) lost) ∧
      ENNReal.le ((Laws.product .sfin shape upper point).val Measure.Set.univ) ENNReal.one := by
  obtain ⟨outer, outerMass⟩ := Close.sequence point (Shape.size shape)
    (fun place => lower (Shape.unposition shape place))
    (fun place => upper (Shape.unposition shape place))
    (fun place => close _) (fun place => mass _)
  rw [Space.Tensor.Laws.product_flat, Space.Tensor.Laws.product_flat]
  show Close
      (SFinite.map (Space.Tensor.Laws.readPositions shape space)
        (SFinite.sequence (Shape.size shape)
          (fun place => lower (Shape.unposition shape place)) point)).val
      (SFinite.map (Space.Tensor.Laws.readPositions shape space)
        (SFinite.sequence (Shape.size shape)
          (fun place => upper (Shape.unposition shape place)) point)).val _ ∧
    ENNReal.le
      ((SFinite.map (Space.Tensor.Laws.readPositions shape space)
        (SFinite.sequence (Shape.size shape)
          (fun place => upper (Shape.unposition shape place)) point)).val Measure.Set.univ)
      ENNReal.one
  rw [SFinite.map_univ]
  exact ⟨outer.lawMap _, outerMass⟩

end Product

/-- MAP. A `vmap` misses at most its shape's size times a bound on its body's deficit
at every lane. -/
theorem vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    {values : context ⊢ argument^shape} {body : Code (argument :: context) grade result}
    {bodyLost : (environment (argument :: context)).Carrier → ENNReal}
    {lost : (environment context).Carrier → ENNReal} (lowered : values.lowered = true)
    (bodySafe : Safe body Measure.Set.univ) (bodyDeficit : Deficit budget body bodyLost)
    (uniform : ∀ point, ENNReal.le (bodyLost point) (lost point.2))
    (bodyMass : ∀ point,
      ENNReal.le
        ((Laws.embed grade (space result) (meaning body bodySafe point)).val Measure.Set.univ)
        ENNReal.one) :
    Deficit budget (Code.vmap values body) fun point =>
      ENNReal.mul (ENNReal.natural (Shape.size shape)) (lost point) := by
  obtain ⟨bodyLaw, _, bodyWithin, bodyClose⟩ := bodyDeficit
  have valuesSafe := Iterate.safe_of_lowered values lowered
  have safe : Safe (Code.vmap values body) Measure.Set.univ :=
    Safe.vmap valuesSafe (safe_restrict body (fun _ _ => trivial) bodySafe)
  refine ⟨_, safe, .vmap lowered valuesSafe bodyWithin, fun point => ?_⟩
  have equal := congrArg
    (fun law : Hom (environment context) (laws .sfin (space (.tensor shape result))) =>
      (law point).val)
    (Sound.embed_interpret_vmap values body safe bodySafe)
  rw [QuasiBorel.Hom.comp_apply] at equal
  rw [← equal, vmapValue_apply, vmapValue_apply]
  exact (Close.shapeProduct point shape _ _ (fun index => (bodyClose _).mono (uniform _))
      (fun index => bodyMass _)).1.lawMap
    _

/-! ### Folds -/

/-- A fold of close steps of mass at most one misses at most the list's length
times the steps' deficit. -/
theorem iterate_close {parameter : Space randomSource} {element state : Ty}
    (values : Hom parameter (space (.list element))) (start : Hom parameter (space state))
    (lower upper : Hom (Space.product (space (.product element state)) parameter)
      (laws .sfin (space state)))
    (point : parameter.Carrier) {lost : ENNReal}
    (close : ∀ head current,
      Close (lower ((head, current), point)).val (upper ((head, current), point)).val lost)
    (mass : ∀ head current,
      ENNReal.le ((upper ((head, current), point)).val Measure.Set.univ) ENNReal.one) :
    Close (iterateLaw .sfin values start lower point).val
        (iterateLaw .sfin values start upper point).val
        (ENNReal.mul (ENNReal.natural (FirstOrder.List.decode (values point)).length) lost) ∧
      ENNReal.le ((iterateLaw .sfin values start upper point).val Measure.Set.univ)
        ENNReal.one := by
  let kernel (step : Hom (Space.product (space (.product element state)) parameter)
      (laws .sfin (space state))) (head : (space element).Carrier) :
      Hom (space state) (laws .sfin (space state)) :=
    Hom.comp step (Space.pair
      (Space.pair (Hom.constant _ _ head) (Hom.identity _)) (Hom.constant _ _ point))
  let fold (step : Hom (Space.product (space (.product element state)) parameter)
      (laws .sfin (space state))) (elements : List (space element).Carrier) :
      Hom (space state) (laws .sfin (space state)) :=
    elements.foldr (fun head rest => Hom.comp (SFinite.extend rest) (kernel step head))
      (Laws.unit .sfin (space state))
  have fold_nil (step) (current : (space state).Carrier) :
      fold step [] current = Laws.unit .sfin (space state) current := rfl
  have fold_cons (step) (head : (space element).Carrier) (tail : List (space element).Carrier)
      (current : (space state).Carrier) :
      fold step (head :: tail) current =
        SFinite.bind (step ((head, current), point)) (fold step tail) := rfl
  have reading (step) : iterateLaw .sfin values start step point =
      fold step (FirstOrder.List.decode (values point)) (start point) := by
    apply Iterate.iterateLaw_fold values start step point (fun elements current => fold step elements current)
      (fold_nil step)
    intro head tail current rest restAt
    rw [fold_cons]
    exact SFinite.bind_congr rfl fun next => (restAt next).symm
  rw [reading lower, reading upper]
  generalize start point = current
  generalize FirstOrder.List.decode (values point) = elements
  induction elements generalizing current with
  | nil =>
      rw [fold_nil, fold_nil, List.length_nil, ENNReal.natural_zero, ENNReal.zero_mul]
      exact ⟨Close.refl _, pure_mass_le (ty := state) current⟩
  | cons head tail induction =>
      simp only [fold_cons]
      refine ⟨(Close.lawBind (bound := ENNReal.one)
            (fiberLost := fun _ => ENNReal.mul (ENNReal.natural tail.length) lost)
            (close head current) (ENNReal.finite_of_le (mass head current) one_finite)
            (fun next => (induction next).1) (fun next => (induction next).2)).mono
          ?_,
        ENNReal.le_trans (SFinite.bind_mass_le _ _ fun next => (induction next).2)
          (mass head current)⟩
      rw [Measure.lintegral_const, ENNReal.one_mul, List.length_cons, ENNReal.natural_add,
        ENNReal.natural_one, ENNReal.mul_comm (ENNReal.add _ _), ENNReal.mul_add, ENNReal.mul_one,
        ENNReal.add_comm, ENNReal.mul_comm lost]
      refine ENNReal.add_le_add_right ?_ _
      refine ENNReal.le_trans (ENNReal.mul_le_mul_left (mass head current) _) ?_
      rw [ENNReal.mul_one]
      exact ENNReal.le_refl _


/-- FOLD. A fold misses at most its initial code's deficit, then its list's
length times a bound on its step's deficit at every element and state. -/
theorem foldM {context : Ctx} {element state : Ty} {initial : Code context .prob state}
    {step : Code (element :: state :: context) .prob state} {rows : Val context (.list element)}
    {initialLost : (environment context).Carrier → ENNReal}
    {stepLost : (environment (element :: state :: context)).Carrier → ENNReal}
    {lost : (environment context).Carrier → ENNReal}
    (total : element.total = true ∧ state.total = true) (rowsLowered : rows.lowered = true)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (initialDeficit : Deficit budget initial initialLost)
    (stepDeficit : Deficit budget step stepLost)
    (uniform : ∀ point, ENNReal.le (stepLost point) (lost point.2.2)) :
    Deficit budget (Phrase.foldM initial step rows) fun point =>
      ENNReal.add (initialLost point)
        (Measure.lintegral (Laws.embed .prob (space state) (meaning initial initialSafe point)).val
          fun _ =>
            ENNReal.mul
              (ENNReal.natural (FirstOrder.List.decode
                (meaning rows (Iterate.safe_of_lowered rows rowsLowered) point)).length)
              (lost point)) := by
  obtain ⟨initialLaw, _, initialWithin, initialClose⟩ := initialDeficit
  obtain ⟨stepLaw, _, stepWithin, stepClose⟩ := stepDeficit
  have rowsSafe := Iterate.safe_of_lowered rows rowsLowered
  have safe : Safe (Phrase.foldM initial step rows) Measure.Set.univ :=
    Ch.Meaning.Fold.Rule.Fold.foldM_safe initialSafe stepSafe rowsSafe
  refine ⟨_, safe, .foldM total rowsLowered rowsSafe initialWithin stepWithin, fun point => ?_⟩
  have equal := congrArg
    (fun law : Hom (environment context) (laws .sfin (space state)) => (law point).val)
    (Iterate.foldMLaw_meaning initial step rows safe initialSafe stepSafe rowsSafe)
  rw [QuasiBorel.Hom.comp_apply] at equal
  rw [← equal]
  have folds := fun current : (space state).Carrier =>
    iterate_close (QuasiBorel.Hom.comp (meaning rows rowsSafe) (Space.second _ _))
      (Space.first _ _)
      (QuasiBorel.Hom.comp stepLaw (Iterate.stepPoint context element state))
      (QuasiBorel.Hom.comp
        (QuasiBorel.Hom.comp (Laws.embed .prob (space state)) (meaning step stepSafe))
        (Iterate.stepPoint context element state))
      (current, point) (lost := lost point)
      (fun head now => (stepClose (head, now, point)).mono (uniform (head, now, point)))
      (fun _ _ => probability_mass_le _)
  refine (Close.bindContext (bound := ENNReal.one) point (initialClose point)
      (ENNReal.finite_of_le (probability_mass_le _) one_finite)
      (fun current => (folds current).1) (fun current => (folds current).2)).mono ?_
  rw [ENNReal.one_mul]
  exact ENNReal.le_refl _

/-! ### Retries -/

section Retry

variable {context : Ctx} {ty : Ty}

theorem accepted_count_below (law : Hom (environment context) (laws .sfin (space (.sum .unit ty))))
    (count : Nat) : (more : Nat) → SFinite.Below (accepted law count) (accepted law (count + more))
  | 0 => SFinite.below_refl _
  | more + 1 =>
      SFinite.below_trans (accepted_count_below law count more)
        (Converge.accepted_below law (count + more))

theorem accepted_mass {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Measure.Set.univ) (count : Nat) (point : (environment context).Carrier) :
    ENNReal.le ((accepted (Converge.attemptLaw safe) count point).val Measure.Set.univ)
      ENNReal.one := by
  rw [← Loop.stateAccepted_unit (Converge.attemptLaw safe) () point count]
  exact stateAccepted_mass _ (fun current => probability_mass_le _) count _

/-- After `count` attempts the accepted part misses at most the rejection rate
to the `count`, however many attempts follow. -/
theorem accepted_tail {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Measure.Set.univ) {rate : (environment context).Carrier → ENNReal}
    (reject : ∀ point,
      ENNReal.le ((Converge.attemptLaw safe point).val (retryRejected ty)) (rate point)) :
    (count more : Nat) →
      ∀ point,
        Close (accepted (Converge.attemptLaw safe) count point).val
          (accepted (Converge.attemptLaw safe) (count + more) point).val
          (ENNReal.pow (rate point) count)
  | 0, more, point => by
      refine ⟨fun set _ => ?_, fun set _ => ?_⟩
      · show ENNReal.le ((SFinite.zero _).val set) _
        rw [SFinite.zero_val, Measure.Measure.zero_apply]
        exact ENNReal.zero_le _
      · show ENNReal.le _ (ENNReal.add ((SFinite.zero _).val set) _)
        rw [SFinite.zero_val, Measure.Measure.zero_apply, ENNReal.zero_add, ENNReal.pow_zero]
        exact ENNReal.le_trans
          ((accepted (Converge.attemptLaw safe) (0 + more) point).val.mono
            (Measure.Set.subset_univ set))
          (accepted_mass safe _ point)
  | count + 1, more, point => by
      rw [Nat.add_right_comm]
      have measurable : (space (.sum .unit ty)).toMeasurable.Measurable (retryRejected ty) :=
        Hom.leftRegion_measurable (Hom.identity _)
      have run :=
        Close.bindContext (bound := ENNReal.one)
          (fiberLost := Measure.ennrealIndicator (retryRejected ty) fun _ =>
            ENNReal.pow (rate point) count)
          (sourceLower := Converge.attemptLaw safe) (sourceUpper := Converge.attemptLaw safe)
          (kernelLower := retryKernel (accepted (Converge.attemptLaw safe) count))
          (kernelUpper := retryKernel (accepted (Converge.attemptLaw safe) (count + more))) point
          (Close.refl _)
          (ENNReal.finite_of_le (probability_mass_le (meaning attempt safe point)) one_finite)
          (fun outcome => by
            cases outcome with
            | inl blank =>
                show Close
                  (Space.curry (retryKernel (accepted (Converge.attemptLaw safe) count)) point
                    (Sum.inl blank)).val
                  (Space.curry (retryKernel (accepted (Converge.attemptLaw safe) (count + more)))
                    point (Sum.inl blank)).val
                  _
                rw [Loop.retryKernel_inl, Loop.retryKernel_inl,
                  Measure.ennrealIndicator_of_mem (region := retryRejected ty) (point := Sum.inl _)
                    rfl]
                exact accepted_tail safe reject count more point
            | inr value =>
                show Close
                  (Space.curry (retryKernel (accepted (Converge.attemptLaw safe) count)) point
                    (Sum.inr value)).val
                  (Space.curry (retryKernel (accepted (Converge.attemptLaw safe) (count + more)))
                    point (Sum.inr value)).val
                  _
                rw [Loop.retryKernel_inr, Loop.retryKernel_inr]
                exact (Close.refl _).mono (ENNReal.zero_le _)) (fun outcome => by
                  cases outcome with
                  | inl blank =>
                      show ENNReal.le
                        ((Space.curry
                            (retryKernel (accepted (Converge.attemptLaw safe) (count + more))) point
                            (Sum.inl blank)).val
                          Measure.Set.univ)
                        ENNReal.one
                      rw [Loop.retryKernel_inl]
                      exact accepted_mass safe _ point
                  | inr value =>
                      show ENNReal.le
                        ((Space.curry
                            (retryKernel (accepted (Converge.attemptLaw safe) (count + more))) point
                            (Sum.inr value)).val
                          Measure.Set.univ)
                        ENNReal.one
                      rw [Loop.retryKernel_inr]
                      exact pure_mass_le value)
      refine run.mono ?_
      rw [ENNReal.mul_zero, ENNReal.zero_add, Measure.lintegral_indicator _ _ @measurable,
        Measure.lintegral_const, Measure.Measure.restrict_apply_univ, ENNReal.pow_succ,
        ENNReal.mul_comm]
      exact ENNReal.mul_le_mul_right (reject point) _

/-- RETRY. A retry misses the rejection rate to the budget, plus the budget
times its attempt's deficit. -/
theorem retry {attempt : Code context .prob (.sum .unit ty)}
    {lost rate : (environment context).Carrier → ENNReal}
    (frame : Lower.Fragment.StateFrame .unit (attempt.weaken .unit) = true)
    (attemptSafe : Safe attempt Measure.Set.univ)
    (safe : Safe (Code.stateLoop .unit (attempt.weaken .unit)) Measure.Set.univ)
    (attemptDeficit : Deficit budget (attempt.weaken .unit) fun point => lost point.2)
    (reject : ∀ point,
      ENNReal.le ((Converge.attemptLaw attemptSafe point).val (retryRejected ty)) (rate point)) :
    Deficit budget (Code.stateLoop .unit (attempt.weaken .unit)) fun point =>
      ENNReal.add (ENNReal.pow (rate point) budget)
        (ENNReal.mul (ENNReal.natural budget) (lost point)) := by
  have copy := attemptDeficit
  obtain ⟨_, weakenedSafe, _, _⟩ := copy
  have initSafe : Safe (.unit : Val context .unit) Measure.Set.univ := Iterate.safe_of_lowered _ rfl
  have equal : Hom.comp (Laws.embed .prob _) (meaning (attempt.weaken .unit) weakenedSafe) =
      Hom.comp (Converge.attemptLaw attemptSafe) (Space.second _ _) := Hom.ext fun ⟨head, image⟩ =>
    congrArg (Laws.embed .prob (space (.sum .unit ty)))
      (Meaning.weaken attempt attemptSafe weakenedSafe head image)
  refine stateLoop frame initSafe weakenedSafe safe attemptDeficit (fun _ => ENNReal.le_refl _)
    (fun _ => probability_mass_le _) (fun point => ?_)
  rw [equal, Loop.stateAccepted_unit]
  refine ⟨fun set measurable => ?_, fun set measurable => ?_⟩
  · rw [Converge.meaning_unitRetry_apply safe point @measurable]
    exact ENNReal.le_iSup
      (fun count =>
        (accepted (Converge.attemptLaw (Converge.unitRetry_attempt_safe safe)) count point).val set)
      budget
  · rw [Converge.meaning_unitRetry_apply safe point @measurable]
    refine ENNReal.iSup_le fun count => ?_
    refine ENNReal.le_trans ?_
      ((accepted_tail attemptSafe reject budget count point).2 set @measurable)
    rw [Nat.add_comm]
    exact accepted_count_below _ count budget point set @measurable

/-- An attempt's rejection mass is the rejection mass of any first-order reading
of it, at the environment carried to the reading's carriers. -/
theorem rejected_reading {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Measure.Set.univ) {evidence : Carrier.Space.FirstOrderContext context}
    {result : Syntax.FirstOrder ty}
    (reading : FirstOrderInterpretation evidence (.sum .unit result) attempt)
    (point : (environment context).Carrier) :
    (Converge.attemptLaw safe point).val (retryRejected ty) =
      Measure.Kernel.rejection reading.kernel (toAtomicEnvironment evidence point) := by
  have same : Measure.Set.preimage (toAtomic (Syntax.FirstOrder.sum .unit result))
        (Measure.Set.range
          (Measure.MeasurableEmbedding.inl (Measure.Space.discrete Unit) result.space).function) =
      retryRejected ty := by
    funext outcome
    apply propext
    cases outcome with
    | inl blank => exact ⟨fun _ => rfl, fun _ => ⟨(), rfl⟩⟩
    | inr value =>
        exact ⟨fun ⟨_, equal⟩ => Bool.noConfusion (congrArg Sum.isLeft equal),
          fun rejected => Bool.noConfusion rejected⟩
  rw [Measure.Kernel.rejection, Measure.Kernel.comap_apply_univ, reading.kernel_apply,
    ofAtomicEnvironment_toAtomicEnvironment, lawMeasure_eq .prob]
  refine Eq.trans ?_
    (Measure.Measure.map_apply _ _ _ (Measure.MeasurableEmbedding.inl _ _).range_measurable).symm
  exact congrArg
    (fun set => (Laws.embed .prob (space (.sum .unit ty)) (meaning attempt safe point)).val set)
    same.symm

/-- RETRY, read on first-order carriers. A bound on the rejection mass of a
first-order reading of the attempt, such as an attempt certificate's failure
bound, bounds the retry's tail. -/
theorem retry_reading {attempt : Code context .prob (.sum .unit ty)}
    {lost rate : (environment context).Carrier → ENNReal}
    {evidence : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    (reading : FirstOrderInterpretation evidence (.sum .unit result) attempt)
    (frame : Lower.Fragment.StateFrame .unit (attempt.weaken .unit) = true)
    (safe : Safe (Code.stateLoop .unit (attempt.weaken .unit)) Measure.Set.univ)
    (attemptDeficit : Deficit budget (attempt.weaken .unit) fun point => lost point.2)
    (reject : ∀ point,
      ENNReal.le (Measure.Kernel.rejection reading.kernel (toAtomicEnvironment evidence point))
        (rate point)) :
    Deficit budget (Code.stateLoop .unit (attempt.weaken .unit)) fun point =>
      ENNReal.add (ENNReal.pow (rate point) budget)
        (ENNReal.mul (ENNReal.natural budget) (lost point)) :=
  retry frame reading.safe safe attemptDeficit fun point => by
    rw [rejected_reading (result := result) reading.safe reading point]
    exact reject point

end Retry

/-! ### Consumption -/

/-- NORMALIZE. Conditioning a probability program's module law on success moves
it by at most the deficit in total variation: on every measurable set, in each
direction, whatever the deficit and the success mass. A conditioned law is any
probability measure the success mass scales back to the module's law, so at
zero success mass every probability measure is one. -/
theorem normalize {context : Ctx} {ty : Ty} {code : Code context .prob ty}
    {lost : (environment context).Carrier → ENNReal} (deficit : Deficit budget code lost) :
    ∃ (law : Hom (environment context) (laws .sfin (space ty)))
      (safe : Safe code Measure.Set.univ),
      Loop.WithinLaw budget code law ∧
        ∀ point (conditioned : Measure.Measure (space ty).toMeasurable),
          Measure.Measure.IsProbability conditioned →
            Measure.Measure.smul ((law point).val Measure.Set.univ) conditioned = (law point).val →
            ∀ set,
              (space ty).toMeasurable.Measurable set →
                ENNReal.le (conditioned set)
                    (ENNReal.add ((Laws.embed .prob (space ty) (meaning code safe point)).val set)
                      (lost point)) ∧
                  ENNReal.le ((Laws.embed .prob (space ty) (meaning code safe point)).val set)
                    (ENNReal.add (conditioned set) (lost point)) :=
  let ⟨law, safe, within, close⟩ := deficit
  ⟨law, safe, within,
    fun point _ probability scaled set measurable =>
      (close point).condition (SFinite.ofProbability_probability _) probability scaled set
        measurable⟩

end Deficit

end RePPL.Choir.Law
