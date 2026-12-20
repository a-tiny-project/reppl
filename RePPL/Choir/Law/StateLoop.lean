module

public import RePPL.Choir.Law.Iterate
public import RePPL.Ch.Meaning.Fix.StateLoop
meta import Trust.Claim

@[expose] public section

/-! A state loop preserves the law.

A state loop, `Code.stateLoop init step`, lowers to its initial state and one
`church.state_loop` whose region takes the state and runs the step. Within a
bound its law is the answered part of that many runs of the step's law from the
initial state (`stateAccepted`). Exact, it carries no bound and its law is every
run until the loop answers (`stateLeast`): the sum over the run at which it
first answers. That law is the supremum of the bounded ones
(`stateLeast_apply_iSup`), it is the least law of Probability's state loop at
each environment (`stateLeast_apply`), and so a safe loop's exact law is its
meaning (`stateLeast_meaning`). A loop is safe only where that least law has mass
one, which each certificate of `Fix.StateLoop` and `Fix.Generator` proves.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.StateLoop

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Types
open Probability Probability.Discrete

/-! ### The answered part -/

theorem stateKernel_inl {context : Ctx} {state ty : Ty}
    (rest : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty)))
    (point : (environment (state :: context)).Carrier) (next : (space state).Carrier) :
    QuasiBorel.Space.curry (stateKernel rest) point (Sum.inl next) = rest (next, point.2) := by
  show sumCases (context := .sum state ty :: state :: context) (codomain := laws .sfin (space ty))
      (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))))
      (QuasiBorel.Hom.comp (Laws.unit .sfin _) (QuasiBorel.Space.first _ _)) (Sum.inl next, point) =
    rest (next, point.2)
  rw [sumCases_apply]
  rfl

theorem stateKernel_inr {context : Ctx} {state ty : Ty}
    (rest : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty)))
    (point : (environment (state :: context)).Carrier) (value : (space ty).Carrier) :
    QuasiBorel.Space.curry (stateKernel rest) point (Sum.inr value) =
      Laws.unit .sfin (space ty) value := by
  show sumCases (context := .sum state ty :: state :: context) (codomain := laws .sfin (space ty))
      (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))))
      (QuasiBorel.Hom.comp (Laws.unit .sfin _) (QuasiBorel.Space.first _ _))
      (Sum.inr value, point) = Laws.unit .sfin (space ty) value
  rw [sumCases_apply]
  rfl

/-- The answered part reads its step only at the loop's environment, at every
state, so steps that agree there answer alike. -/
theorem stateAccepted_congr {context other : Ctx} {state ty : Ty}
    (first : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (second : QuasiBorel.Hom (environment (state :: other)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) (original : (environment other).Carrier)
    (equal : ∀ current, first (current, input) = second (current, original)) :
    (count : Nat) →
      ∀ current,
        stateAccepted first count (current, input) = stateAccepted second count (current, original)
  | 0 => fun _ => rfl
  | count + 1 =>
      fun current => by
        show Laws.bindContext .sfin first _ (current, input) =
          Laws.bindContext .sfin second _ (current, original)
        rw [Laws.bindContext_apply, Laws.bindContext_apply, equal]
        congr 1
        apply QuasiBorel.Hom.ext
        intro outcome
        cases outcome with
        | inl next =>
            rw [stateKernel_inl, stateKernel_inl]
            exact stateAccepted_congr first second input original equal count next
        | inr value => rw [stateKernel_inr, stateKernel_inr]

theorem stateOnward_inl {context : Ctx} {state ty : Ty}
    (rest : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty)))
    (point : (environment (state :: context)).Carrier) (next : (space state).Carrier) :
    QuasiBorel.Space.curry (stateOnward rest) point (Sum.inl next) = rest (next, point.2) := by
  show sumCases (context := .sum state ty :: state :: context) (codomain := laws .sfin (space ty))
      (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))))
      (rejected (ty :: .sum state ty :: state :: context) ty) (Sum.inl next, point) =
    rest (next, point.2)
  rw [sumCases_apply]
  rfl

theorem stateOnward_inr {context : Ctx} {state ty : Ty}
    (rest : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space ty)))
    (point : (environment (state :: context)).Carrier) (value : (space ty).Carrier) :
    QuasiBorel.Space.curry (stateOnward rest) point (Sum.inr value) =
      QuasiBorel.SFinite.zero (space ty) := by
  show sumCases (context := .sum state ty :: state :: context) (codomain := laws .sfin (space ty))
      (lookup .head)
      (QuasiBorel.Hom.comp rest
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))))
      (rejected (ty :: .sum state ty :: state :: context) ty) (Sum.inr value, point) =
    QuasiBorel.SFinite.zero (space ty)
  rw [sumCases_apply]
  rfl

/-- The exits read their step only at the loop's environment, at every state,
so steps that agree there exit alike. -/
theorem stateExit_congr {context other : Ctx} {state ty : Ty}
    (first : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (second : QuasiBorel.Hom (environment (state :: other)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) (original : (environment other).Carrier)
    (equal : ∀ current, first (current, input) = second (current, original)) :
    (count : Nat) →
      ∀ current, stateExit first count (current, input) = stateExit second count (current, original)
  | 0 => fun current => by
      show Laws.bindContext .sfin first _ (current, input) =
        Laws.bindContext .sfin second _ (current, original)
      rw [Laws.bindContext_apply, Laws.bindContext_apply, equal]
      congr 1
      apply QuasiBorel.Hom.ext
      intro outcome
      cases outcome with
      | inl next =>
          rw [stateKernel_inl, stateKernel_inl]
          rfl
      | inr value => rw [stateKernel_inr, stateKernel_inr]
  | count + 1 => fun current => by
      show Laws.bindContext .sfin first _ (current, input) =
        Laws.bindContext .sfin second _ (current, original)
      rw [Laws.bindContext_apply, Laws.bindContext_apply, equal]
      congr 1
      apply QuasiBorel.Hom.ext
      intro outcome
      cases outcome with
      | inl next =>
          rw [stateOnward_inl, stateOnward_inl]
          exact stateExit_congr first second input original equal count next
      | inr value => rw [stateOnward_inr, stateOnward_inr]

/-- The exact law reads its step only at the loop's environment, at every
state, so steps that agree there answer alike. -/
theorem stateLeast_congr {context other : Ctx} {state ty : Ty}
    (first : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (second : QuasiBorel.Hom (environment (state :: other)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) (original : (environment other).Carrier)
    (equal : ∀ current, first (current, input) = second (current, original))
    (current : (space state).Carrier) :
    stateLeast first (current, input) = stateLeast second (current, original) :=
  QuasiBorel.SFinite.sum_congr_at _ _ fun count =>
    stateExit_congr first second input original equal count current

/-- A state loop's law under either loops reads its step only at the loop's
environment. -/
theorem stateLaw_congr {context other : Ctx} {state ty : Ty}
    (first : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (second : QuasiBorel.Hom (environment (state :: other)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) (original : (environment other).Carrier)
    (equal : ∀ current, first (current, input) = second (current, original)) :
    (loops : Dialect.Loops) →
      ∀ current, stateLaw first loops (current, input) = stateLaw second loops (current, original)
  | .within count => stateAccepted_congr first second input original equal count
  | .exact => stateLeast_congr first second input original equal

/-- A state loop's law commutes with a change of the loop's environment. -/
theorem stateLaw_comp {context other : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (move : QuasiBorel.Hom (environment other) (environment context)) (loops : Dialect.Loops) :
    stateLaw
        (QuasiBorel.Hom.comp step
          (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
            (QuasiBorel.Hom.comp move (QuasiBorel.Space.second _ _))))
        loops =
      QuasiBorel.Hom.comp (stateLaw step loops)
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp move (QuasiBorel.Space.second _ _))) :=
  QuasiBorel.Hom.ext fun point =>
    stateLaw_congr _ _ point.2 (move point.2) (fun _ => rfl) loops point.1

/-! ### The least law -/

/-- A state loop's step at one environment, as a family over states. -/
noncomputable def stepAt {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) :
    QuasiBorel.SFinite.FamilyHom (space state) (space (.sum state ty)) :=
  QuasiBorel.Hom.comp step
    (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _)
      (QuasiBorel.Hom.constant _ (environment context) input))

/-- At each environment the exits are Probability's first exits of the step
there. -/
theorem firstExit_stepAt {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) :
    (count : Nat) → ∀ current,
      QuasiBorel.SFinite.firstExit (stepAt step input) count current =
        stateExit step count (current, input)
  | 0 => fun current => by
      show QuasiBorel.SFinite.bind (step (current, input)) _ =
        Laws.bindContext .sfin step _ (current, input)
      rw [Laws.bindContext_apply]
      refine congrArg (QuasiBorel.SFinite.bind _) (QuasiBorel.Hom.ext fun outcome => ?_)
      cases outcome with
      | inl next =>
          rw [stateKernel_inl]
          rfl
      | inr value =>
          rw [stateKernel_inr]
          rfl
  | count + 1 => fun current => by
      show QuasiBorel.SFinite.bind (step (current, input)) _ =
        Laws.bindContext .sfin step _ (current, input)
      rw [Laws.bindContext_apply]
      refine congrArg (QuasiBorel.SFinite.bind _) (QuasiBorel.Hom.ext fun outcome => ?_)
      cases outcome with
      | inl next =>
          rw [stateOnward_inl]
          exact firstExit_stepAt step input count next
      | inr value =>
          rw [stateOnward_inr]
          rfl

/-- At each environment the exact law is the least law of Probability's state
loop whose step is the step there. -/
@[trust_claim] theorem stateLeast_apply {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (current : (space state).Carrier) (input : (environment context).Carrier) :
    stateLeast step (current, input) =
      QuasiBorel.SFinite.least (QuasiBorel.SFinite.stateLoop (stepAt step input)) current := by
  rw [QuasiBorel.SFinite.least_stateLoop]
  exact (QuasiBorel.SFinite.sum_congr_at _ _ fun count =>
    (firstExit_stepAt step input count current).symm)

/-- At each environment the answered part of `count` runs is the `count`-th
Kleene approximant, from the empty law, of Probability's state loop whose step
is the step there. -/
theorem stateAccepted_unroll {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (input : (environment context).Carrier) :
    (count : Nat) → ∀ current,
      stateAccepted step count (current, input) =
        QuasiBorel.SFinite.unroll (QuasiBorel.SFinite.stateLoop (stepAt step input)) count current
  | 0 => fun _ => rfl
  | count + 1 => fun current => by
      rw [QuasiBorel.SFinite.unroll, QuasiBorel.SFinite.stateLoop_operator]
      show Laws.bindContext .sfin step _ (current, input) =
        QuasiBorel.SFinite.bind (step (current, input)) _
      rw [Laws.bindContext_apply]
      refine congrArg (QuasiBorel.SFinite.bind _) (QuasiBorel.Hom.ext fun outcome => ?_)
      cases outcome with
      | inl next =>
          rw [stateKernel_inl]
          exact stateAccepted_unroll step input count next
      | inr value =>
          rw [stateKernel_inr]
          rfl

/-- On each measurable set the exact law is the supremum of the laws within
every bound: no bound is left in it, and each bounded law lies below it. -/
@[trust_claim] theorem stateLeast_apply_iSup {context : Ctx} {state ty : Ty}
    (step : QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space (.sum state ty))))
    (point : (environment (state :: context)).Carrier) {set : Measure.Set (space ty).Carrier}
    (measurable : (space ty).toMeasurable.Measurable set) :
    (stateLeast step point).val set =
      Real.ENNReal.iSup fun count => (stateAccepted step count point).val set := by
  obtain ⟨current, input⟩ := point
  rw [stateLeast_apply, QuasiBorel.SFinite.least_apply _ _ @measurable]
  exact congrArg Real.ENNReal.iSup
    (funext fun count =>
      congrArg (fun law : QuasiBorel.SFinite.Law (space ty) => law.val set)
        (stateAccepted_unroll step input count current).symm)

/-- A safe state loop whose step is safe everywhere has, at each environment,
its meaning as the exact law of the step's meaning from its initial state. The
safety is where a certificate enters: a promoted loop is safe only where its
least law has mass one. -/
@[trust_claim] theorem stateLeast_meaning {context : Ctx} {state result : Ty} {grade : Grade}
    {init : Val context state} {step : Code (state :: context) grade (.sum state result)}
    (safe : Safe (Code.stateLoop init step) Probability.Measure.Set.univ)
    (initSafe : Safe init Probability.Measure.Set.univ)
    (stepSafe : Safe step Probability.Measure.Set.univ) (input : (environment context).Carrier) :
    Laws.embed .prob (space result) (Safe.Meaning.meaning (Code.stateLoop init step) safe input) =
      stateLeast (QuasiBorel.Hom.comp (Laws.embed grade _) (Safe.Meaning.meaning step stepSafe))
        (Safe.Meaning.meaning init initSafe input, input) := by
  have loopSafe : Safe (Code.stateFix init step) Probability.Measure.Set.univ :=
    Safe.promote_body safe
  refine (Safe.Promote.promote_apply (Code.stateFix init step) safe loopSafe input).trans ?_
  rw [Safe.Meaning.meaning_apply]
  refine (Ch.Meaning.Fix.StateLoop.stateFix_get_of_safe init step loopSafe initSafe stepSafe
    _).trans ?_
  rw [stateLeast_apply, Safe.Meaning.meaning_apply]
  rfl

/-- A state loop whose initial state and step are safe everywhere is safe
everywhere when its exact law has mass one at every environment. Any law
rewrite that keeps the exact law keeps this premise. -/
@[trust_claim] theorem stateLoop_safe_univ {context : Ctx} {state result : Ty} {grade : Grade}
    {init : Val context state} {step : Code (state :: context) grade (.sum state result)}
    (initSafe : Safe init Probability.Measure.Set.univ)
    (stepSafe : Safe step Probability.Measure.Set.univ)
    (probability : ∀ input : (environment context).Carrier,
      Measure.Measure.IsProbability
        (stateLeast (QuasiBorel.Hom.comp (Laws.embed grade _) (Safe.Meaning.meaning step stepSafe))
          (Safe.Meaning.meaning init initSafe input, input)).val) :
    Safe (Code.stateLoop init step) Probability.Measure.Set.univ := by
  have anySafe : Safe step (Safe.Invariant.anyState state Probability.Measure.Set.univ) :=
    Safe.safe_restrict step (fun _ _ => trivial) stepSafe
  refine Ch.Meaning.Fix.StateLoop.stateLoop_safe init step initSafe
    (Safe.Invariant.anyState state Probability.Measure.Set.univ)
    Safe.Invariant.anyState_measurable (fun point => point.property) anySafe
    (Safe.Invariant.anyState_stays anySafe)
    (fun point => stepAt
      (QuasiBorel.Hom.comp (Laws.embed grade _) (Safe.Meaning.meaning step stepSafe)) point.val)
    (fun point current member =>
      congrArg (Laws.embed grade (space (.sum state result))).toFun
        (Safe.Meaning.meaningOn_eq_meaning step stepSafe anySafe
          ⟨(current, point.val), member⟩).symm)
    fun point => ?_
  have mass := probability point.val
  rw [stateLeast_apply] at mass
  rw [Safe.Meaning.meaningOn_eq_meaning init initSafe initSafe point]
  exact mass

/-! ### The lowering -/

variable {budget : Dialect.Loops}

theorem opLaw_stateLoop (slots : Slots) (next initial : Nat) (state result : Ty)
    (loops : Dialect.Loops) (ops : List Dialect.Op) (level : Nat) :
    opLaw .sfin slots next
        (.mk .stateLoop [initial] result loops.attributes [.mk (some state) ops level]) =
      (read slots initial state).bind fun start =>
        (regionLaw .sfin slots (next + 1) (.mk (some state) ops level) state
            (.sum state result)).map
          fun step =>
            QuasiBorel.Hom.comp (stateLaw step loops)
              (QuasiBorel.Space.pair start (QuasiBorel.Hom.identity _)) := by
  rw [opLaw.eq_def]
  simp only [Dialect.Loops.of_attributes]
  try rfl

/-- A state loop's region has, at the state, the law of the step. -/
theorem regionLaw_stateLoop [Lower.Fusion.Fusions] {source : Ctx} {state result : Ty}
    {grade : Grade} {step : Code (state :: source) grade (.sum state result)}
    {stepLaw : QuasiBorel.Hom (environment (state :: source))
      (laws .sfin (space (.sum state result)))}
    (lowerable : Lower.Fragment.Lowerable step = true)
    (stepLawful : Sound.CodeLawful budget step stepLaw) {slots : Slots} {self : Nat}
    {scope : List Nat} {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : Sound.place slots source scope = some placed)
    (below : ∀ level ∈ scope, level < self + 1) :
    regionLaw .sfin slots (self + 1)
        (.mk (some state) (Lower.emitUnchecked budget step ((self + 1) :: scope) (self + 2)).2.1
          (Lower.emitUnchecked budget step ((self + 1) :: scope) (self + 2)).1)
        state (.sum state result) =
      some (QuasiBorel.Hom.comp stepLaw
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp placed (QuasiBorel.Space.second _ _)))) := by
  have regionBelow : ∀ level ∈ (self + 1) :: scope, level < self + 2 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · omega
    · have := below level member
      omega
  obtain ⟨final, drop, value, reading, _, law⟩ :=
    stepLawful _ (self + 2) _ _ lowerable
      (Sound.place_bind slots (self + 1) state source scope placed found below) regionBelow
  rw [regionLaw.eq_1]
  refine (law _
      (QuasiBorel.Hom.comp (Laws.unit .sfin (space (.sum state result)))
        (QuasiBorel.Space.first (space (.sum state result))
          (environment (context (⟨self + 1, state, none⟩ :: slots)))))
      (by
        show (read final (Lower.emitUnchecked budget step ((self + 1) :: scope) (self + 2)).1
              (.sum state result)).map
            _ = _
        rw [reading]
        rfl)).trans ?_
  rw [Iterate.bindContext_unit_first]
  try rfl

/-- A state loop's lowering delivers its law under the lowering's loops, from
its initial state, whatever law the step's own lowering delivers: the answered
part of that many runs within a bound, and every run until it answers when
exact. -/
theorem codeLawful_stateLoop [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {context : Ctx}
    {state result : Ty} {grade : Grade} {init : Val context state}
    {step : Code (state :: context) grade (.sum state result)}
    {stepLaw : QuasiBorel.Hom (environment (state :: context))
      (laws .sfin (space (.sum state result)))}
    (lowerable : Lower.Fragment.Lowerable (Code.stateLoop init step) = true)
    (initSafe : Safe init Probability.Measure.Set.univ)
    (stepLawful : Sound.CodeLawful budget step stepLaw) :
    Sound.CodeLawful budget (Code.stateLoop init step)
      (QuasiBorel.Hom.comp (stateLaw stepLaw budget)
        (QuasiBorel.Space.pair (Safe.Meaning.meaning init initSafe)
          (QuasiBorel.Hom.identity _))) := by
  obtain ⟨initLowered, stepLowerable⟩ := Lower.Fragment.lowerable_stateLoop lowerable
  intro scope next slots placed _ found below
  rw [Lower.Weaken.emit_stateLoop]
  obtain ⟨final, extended, drop, run, ⟨startValue, startRead, startEqual⟩, counter, _⟩ :=
    Sound.first_child (Sound.lawful (budget := budget) init) initSafe initLowered found below
  have selfBelow : ∀ level ∈ scope, level < (Lower.emitUnchecked budget init scope next).2.2 + 1 := by
    intro level member
    have := below level member
    omega
  have placedFinal : Sound.place final context scope = some (QuasiBorel.Hom.comp placed drop) := by
    rw [Sound.place_frame _ run.2.2 context scope below, found]
    rfl
  have region :=
    regionLaw_stateLoop (budget := budget) stepLowerable stepLawful placedFinal selfBelow
  have stepEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) step
      (((Lower.emitUnchecked budget init scope next).2.2 + 1) :: scope)
      ((Lower.emitUnchecked budget init scope next).2.2 + 2) stepLowerable
      (by
        simp only [List.length_cons]; have :=
          Sound.place_long slots context scope placed found; omega)
      (by
        intro level member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · omega
        · have := selfBelow level member
          omega)
  refine Sound.finishCode run
    (fun op member => Lower.Quiet.emit_quiet (budget := budget) init scope next op member) _ counter
    (.mk .stateLoop _ result _ _) _ ?after
    (QuasiBorel.Hom.comp
      (stateLaw (ty := result)
        (QuasiBorel.Hom.comp stepLaw
          (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed drop) (QuasiBorel.Space.second _ _))))
        budget)
      (QuasiBorel.Space.pair startValue (QuasiBorel.Hom.identity _)))
    ?found ?equal
  case after =>
    rw [stepEmitted.2.1]
    simp [Dialect.Op.levels, Dialect.Region.levelsOf, Dialect.Region.levels] <;> omega
  case found =>
    simp only [opLaw_stateLoop, startRead, Option.bind_some, region, Option.map_some] <;> rfl
  case equal =>
    rw [stateLaw_comp]
    apply QuasiBorel.Hom.ext
    intro point
    have back : drop (extended point) = point := Sound.hom_apply run.2.1 point
    have startAt : startValue (extended point) =
        Safe.Meaning.meaning init initSafe (placed point) := Sound.hom_apply startEqual point
    show stateLaw stepLaw budget (startValue (extended point), placed (drop (extended point))) =
      stateLaw stepLaw budget (Safe.Meaning.meaning init initSafe (placed point), placed point)
    rw [startAt, back]

end RePPL.Choir.Law.StateLoop
