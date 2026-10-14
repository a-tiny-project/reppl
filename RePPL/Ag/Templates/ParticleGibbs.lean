import RePPL.Ag.Templates.SMC
import RePPL.Ag.Templates.Gibbs
import Problib.Inference.ParticleMCMC.Gibbs
import Problib.Measure.Kernel.Product.Transport

/-! # Conditional SMC and particle Gibbs over target programs

Particle Gibbs keeps one lane of a population fixed: conditional SMC draws a
population around a retained value, and the step reads a lane back. Problib
states this with a conditional law (`ConditionalLaw`), a kernel from a value to
a population with one lane marked, and composes conditional steps by
`conditional_step_comp`. An unconditional move says nothing about a retained
lane, so it cannot supply one.

Here a conditional law is a Church program from a value to a marked
population (`ConditionalProgram`), and a conditional move transforms one such
program into the next (`ConditionalMoveAnswer`). `csmc` applies the composed
moves to an initial conditional program. The templates are replication
(`conditionalImportance`), multinomial resampling (`conditionalResample`) and
extension that keeps the retained path (`conditionalExtendPath`).

`particleGibbs` turns a conditional law for a model into a kernel that keeps
the model: draw a marked population around the current value, redraw the marked
lane from the weights (`refreshProgram`), and read it. When every weight is
zero, Problib's `particleGibbs` takes lane 0, which Church cannot name, so the
Church refresh takes a uniform lane (`uniformFallback`). The delivered uniform
lane refresh keeps the marked extended target by Problib's
`laneRefresh_invariant`, and the conditional disintegration projects that
target back to the model.

A lane is the marked one when its index equals the mark (`laneEntries`,
`parentEntries`), which Church's `indexEq` decides. Problib's lanes are `Fin (extent + 1)` and Church's are `Shape.Index [n]`, and
`finConditional` reads a program on `Fin` lanes. -/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference Problib.Analysis
open RePPL.Ag.Continuous
open Ch Ch.Semantics

/-! ### Church lanes as `Fin` lanes -/

section Transport

variable {β : Type} {target : Space β}

/-- A tensor over `[n]` read as a function of `Fin n`: `reindex` along the
lane bijection. -/
abbrev tableFin {n : Nat} : (Shape.Index [n] → β) → Fin n → β :=
  reindex (laneIndex n).inverse

theorem tableFin_measurable (n : Nat) :
    MeasurableMap (Space.pi fun _ : Shape.Index [n] => target) (Space.pi fun _ : Fin n => target)
      (tableFin (β := β) (n := n)) :=
  reindex_pi_measurable target (laneIndex n).inverse

variable {carrier : Type} {source : Space carrier} {grade : Grade}

/-- Products of equal measures are equal, whatever their certificates. -/
theorem prod_congr_measures {γ : Type} {between : Space γ} {left left' : Measure target}
    {right right' : Measure between} (finite : Measure.SFinite right)
    (finite' : Measure.SFinite right') (leftEqual : left = left') (rightEqual : right = right') :
    Measure.prod left right finite = Measure.prod left' right' finite' := by
  subst leftEqual
  subst rightEqual
  exact Measure.prod_certificate_irrelevant _ _ _ _

/-- A finite product of graded kernels, pushed forward coordinatewise, is
Problib's finite product of the pushed factors. -/
theorem finProduct_map_apply {γ : Type} {between : Space γ} :
    (n : Nat) → (family : Fin n → GradedKernel source between grade) →
    (factors : Fin n → Kernel source target) → (finite : ∀ lane, Kernel.IsSFinite (factors lane)) →
    (function : γ → β) → (measurable : MeasurableMap between target function) →
    (input : carrier) →
    (∀ lane, ((family lane).kernel input).map function measurable = factors lane input) →
    ((GradedKernel.finProduct n family).kernel input).map (fun table lane => function (table lane))
        (Space.pi_measurable fun lane =>
          MeasurableMap.comp measurable
            (Space.coordinate_measurable (fun _ : Fin n => between) lane)) =
      Kernel.finProduct n factors finite input
  | 0, family, factors, finite, function, measurable, input, _ => by
      show (Measure.dirac _ _).map _ _ = Measure.dirac _ _
      rw [Measure.map_dirac]
      exact congrArg _ (funext fun lane => lane.elim0)
  | n + 1, family, factors, finite, function, measurable, input, equal => by
      rw [Kernel.finProduct_succ_apply]
      change (((GradedKernel.pair (family 0) (GradedKernel.finProduct n fun lane =>
          family lane.succ)).kernel input).map _ _).map _ _ = _
      rw [GradedKernel.pair_apply, Measure.map_comp]
      have split := Measure.prod_map ((family 0).kernel input)
        ((GradedKernel.finProduct n fun lane => family lane.succ).kernel input)
        ((GradedKernel.finProduct n fun lane => family lane.succ).sfinite.measure input)
        function (fun table lane => function (table lane)) measurable
        (Space.pi_measurable fun lane =>
          MeasurableMap.comp measurable
            (Space.coordinate_measurable (fun _ : Fin n => between) lane))
      have rest := finProduct_map_apply n (fun lane => family lane.succ)
        (fun lane => factors lane.succ) (fun lane => finite lane.succ) function measurable input
        (fun lane => equal lane.succ)
      have joined := split.trans (prod_congr_measures _
        ((Kernel.IsSFinite.finProduct n _ fun lane => finite lane.succ).measure input) (equal 0) rest)
      rw [← joined, Measure.map_comp]
      exact Measure.map_congr_function _ _ _ (funext fun pair => funext fun lane => by
        cases lane using Fin.cases <;> rfl)

/-- A `vmap` product over `[n]`, read on `Fin` lanes, is Problib's finite
product of its factors. -/
theorem product_fin_apply (n : Nat) (family : Shape.Index [n] → GradedKernel source target grade)
    (input : carrier) :
    ((GradedKernel.product [n] family).kernel input).map tableFin (tableFin_measurable n) =
      Kernel.finProduct n (fun lane => (family (lane, ())).kernel)
        (fun lane => (family (lane, ())).sfinite) input := by
  change (((GradedKernel.finProduct n _).kernel input).map _ _).map _ _ = _
  rw [Measure.map_comp]
  refine Eq.trans ?_ (finProduct_map_apply n
    (fun lane => GradedKernel.product [] fun index => family (lane, index)) _ _ (fun table : Shape.Index [] → β => table ())
    (Space.coordinate_measurable (fun _ : Shape.Index [] => target) ()) input fun lane => ?_)
  · exact Measure.map_congr_function _ _ _ rfl
  · change ((((family (lane, ())).kernel input).map _ _).map _ _) = _
    rw [Measure.map_comp]
    exact Measure.map_id _

end Transport

/-! ### Church populations read on `Fin` lanes

A forward population program runs on Church lanes, and a conditional law reads
lanes on `Fin (extent + 1)`. The two tables carry the same draws, so a
population, and a step between populations, reads on `Fin` lanes by relabeling.
-/

section Populations

variable {β γ δ : Type} {target : Space β} {result : Space γ} {last : Space δ}

/-- A function of `Fin n` read as a tensor over `[n]`: `reindex` back along
the lane bijection. -/
abbrev churchTable {n : Nat} : (Fin n → β) → Shape.Index [n] → β :=
  reindex (laneIndex n).forward

theorem churchTable_measurable (n : Nat) :
    MeasurableMap (Space.pi fun _ : Fin n => target) (Space.pi fun _ : Shape.Index [n] => target)
      (churchTable (β := β) (n := n)) :=
  reindex_pi_measurable target (laneIndex n).forward

/-- A measure of Church tables read on `Fin` lanes. -/
noncomputable def finPopulation {n : Nat}
    (population : Measure (Space.pi fun _ : Shape.Index [n] => target)) :
    Measure (Space.pi fun _ : Fin n => target) :=
  population.map tableFin (tableFin_measurable n)

/-- A kernel between Church tables read on `Fin` lanes: relabel the input, run
the kernel, and relabel its draw. -/
noncomputable def finStep {n : Nat}
    (step : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result)) :
    Kernel (Space.pi fun _ : Fin n => target) (Space.pi fun _ : Fin n => result) :=
  (step.precomp churchTable (churchTable_measurable n)).map tableFin (tableFin_measurable n)

theorem finStep_apply {n : Nat}
    (step : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result)) (table : Fin n → β) :
    finStep step table = finPopulation (step (churchTable table)) :=
  rfl

/-- Running a step, then relabeling, is relabeling, then running the step on
`Fin` lanes. -/
theorem finPopulation_bind {n : Nat}
    (population : Measure (Space.pi fun _ : Shape.Index [n] => target))
    (step : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result)) :
    finPopulation (population.bind step) = (finPopulation population).bind (finStep step) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  unfold finPopulation
  rw [lintegral_map _ _ _ measurable,
    Measure.lintegral_bind _ _ (ENNRealMeasurable.comp measurable (tableFin_measurable n)),
    Measure.lintegral_bind _ _ measurable,
    lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable)]
  refine congrArg (lintegral population) (funext fun table => ?_)
  have relabeled : churchTable (tableFin table) = table := reindex_forward_inverse (laneIndex n) table
  rw [finStep_apply, relabeled, finPopulation, lintegral_map _ _ _ measurable]

/-- Composed steps read on `Fin` lanes compose. -/
theorem finStep_comp {n : Nat}
    (first : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result))
    (second : Kernel (Space.pi fun _ : Shape.Index [n] => result)
      (Space.pi fun _ : Shape.Index [n] => last)) :
    finStep (first.comp second) = (finStep first).comp (finStep second) :=
  Kernel.ext fun table => finPopulation_bind (first (churchTable table)) second

end Populations

/-! ### Marked populations -/

section Names

variable (extent : Nat)

/-- The Church type of a population with one lane marked. -/
abbrev markedTy (ty : Ty) : Ty := .product (populationTy (extent + 1) ty) (.index [extent + 1])

/-- A marked population of a first-order type is first-order. -/
abbrev markedType {ty : Ty} (result : FirstOrder ty) : FirstOrder (markedTy extent ty) :=
  .product (populationType (extent + 1) result) (.index [extent + 1])

variable {β : Type}

/-- Every map between discrete spaces is measurable. -/
theorem discrete_measurable {γ δ : Type} (function : γ → δ) :
    MeasurableMap (Space.discrete γ) (Space.discrete δ) function :=
  fun _ => Space.discrete_measurable _

/-- A marked Church population read on `Fin` lanes. -/
def markedFin (marked : (Shape.Index [extent + 1] → β) × Shape.Index [extent + 1]) :
    (Fin (extent + 1) → β) × Fin (extent + 1) :=
  (tableFin marked.1, marked.2.1)

/-- A marked population on `Fin` lanes read as a Church population. -/
def markedChurch (marked : (Fin (extent + 1) → β) × Fin (extent + 1)) :
    (Shape.Index [extent + 1] → β) × Shape.Index [extent + 1] :=
  (fun lane => marked.1 lane.1, (marked.2, ()))

theorem markedFin_measurable (space : Space β) :
    MeasurableMap (Space.product (Space.pi fun _ : Shape.Index [extent + 1] => space)
        (Space.discrete (Shape.Index [extent + 1])))
      (Space.product (Space.pi fun _ : Fin (extent + 1) => space)
        (Space.discrete (Fin (extent + 1))))
      (markedFin extent) :=
  Space.pair_measurable
    (MeasurableMap.comp (tableFin_measurable (extent + 1)) (Space.first_measurable _ _))
    (MeasurableMap.comp (discrete_measurable fun lane : Shape.Index [extent + 1] => lane.1)
      (Space.second_measurable _ _))

theorem markedChurch_measurable (space : Space β) :
    MeasurableMap (Space.product (Space.pi fun _ : Fin (extent + 1) => space)
        (Space.discrete (Fin (extent + 1))))
      (Space.product (Space.pi fun _ : Shape.Index [extent + 1] => space)
        (Space.discrete (Shape.Index [extent + 1])))
      (markedChurch extent) :=
  Space.pair_measurable
    (MeasurableMap.comp
      (Space.pi_measurable fun lane : Shape.Index [extent + 1] =>
        Space.coordinate_measurable (fun _ : Fin (extent + 1) => space) lane.1)
      (Space.first_measurable _ _))
    (MeasurableMap.comp
      (discrete_measurable fun lane : Fin (extent + 1) => ((lane, ()) : Shape.Index [extent + 1]))
      (Space.second_measurable _ _))

end Names

/-! ### Conditional programs -/

section Conditional

variable (extent : Nat) {context : Ctx} {environment : FirstOrderContext context}
  {current next : Ty} {currentType : FirstOrder current} {nextType : FirstOrder next}

/-- A conditional kernel of Church programs, read at one environment on `Fin`
lanes. -/
noncomputable def finConditional (environment : FirstOrderContext context) {γ : Type}
    {space : Space γ}
    (kernel : Kernel (Space.product space environment.space)
      (markedSpace (Shape.Index [extent + 1]) space))
    (input : Env base context) : Kernel space (markedSpace (Fin (extent + 1)) space) :=
  (sectionAt (environment := environment) kernel input).map (markedFin extent)
    (markedFin_measurable extent _)

/-- The lift of a conditional step that reads the new value's parent, draws the
marked population there, and moves it. `propagateConditional` is this lift at
`pinnedMove`. -/
noncomputable def conditionalLift {γ δ : Type} {space : Space γ} {result : Space δ}
    (parent : δ → γ) (parentMeasurable : MeasurableMap result space parent)
    (move : Kernel (Space.product result (markedSpace (Fin (extent + 1)) space))
      (markedSpace (Fin (extent + 1)) result))
    (conditional : Kernel space (markedSpace (Fin (extent + 1)) space))
    (finite : Kernel.IsSFinite conditional) : Kernel result (markedSpace (Fin (extent + 1)) result) :=
  ((conditional.precomp parent parentMeasurable).attach (finite.precomp parent parentMeasurable)).comp
    move

/-- A conditional step's move of Church programs, read at one environment on
`Fin` lanes. -/
noncomputable def finMove (environment : FirstOrderContext context) {γ δ : Type}
    {space : Space γ} {result : Space δ}
    (kernel : Kernel (Space.product (markedSpace (Shape.Index [extent + 1]) space)
      (Space.product result environment.space)) (markedSpace (Shape.Index [extent + 1]) result))
    (input : Env base context) :
    Kernel (Space.product result (markedSpace (Fin (extent + 1)) space))
      (markedSpace (Fin (extent + 1)) result) :=
  (kernel.precomp (fun pair => (markedChurch extent pair.2, pair.1, input))
    (Space.pair_measurable
      (MeasurableMap.comp (markedChurch_measurable extent _) (Space.second_measurable _ _))
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ _ input)))).map (markedFin extent)
    (markedFin_measurable extent _)

/-- Continue a conditional program: read the new value's parent, draw a marked
population at the parent, and move it. -/
def conditionalThen (parent : Val (next :: context) current)
    (move : Code (markedTy extent current :: next :: context) .prob
      (markedTy extent next))
    (conditional : Code (current :: context) .prob (markedTy extent current)) :
    Code (next :: context) .prob (markedTy extent next) :=
  .bind (.ret parent) (.bind (conditional.rename (Renaming.lift (Renaming.weaken next)))
    (move.rename (Renaming.lift (Renaming.weaken current))))

/-- The continued conditional program's interpretation. -/
noncomputable def conditionalThenInterpretation (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {parent : Val (next :: context) current} {pure : Pure parent}
    (parentMeasurable : ValueMeasurable (FirstOrderContext.cons nextType
      environment) currentType parent pure)
    {move : Code (markedTy extent current :: next :: context) .prob
      (markedTy extent next)}
    (moveMeaning : Interpretation (FirstOrderContext.cons (markedType extent currentType)
      (FirstOrderContext.cons nextType environment))
      (markedType extent nextType) move)
    {conditional : Code (current :: context) .prob (markedTy extent current)}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional) :
    Interpretation (FirstOrderContext.cons nextType
        environment)
      (markedType extent nextType) (conditionalThen extent parent move conditional) :=
  (Interpretation.ret parent parentMeasurable).bind
    ((meaning.rename _ (Renaming.lift (Renaming.weaken next))).bind
      (moveMeaning.rename _ (Renaming.lift (Renaming.weaken current))))

variable {parent : Val (next :: context) current} {pure : Pure parent}
  (parentMeasurable : ValueMeasurable (FirstOrderContext.cons nextType
    environment) currentType parent pure)
  {move : Code (markedTy extent current :: next :: context) .prob
    (markedTy extent next)}
  (moveMeaning : Interpretation (FirstOrderContext.cons (markedType extent currentType)
    (FirstOrderContext.cons nextType environment))
    (markedType extent nextType) move)
  {conditional : Code (current :: context) .prob (markedTy extent current)}
  (meaning : Interpretation (FirstOrderContext.cons currentType
    environment) (markedType extent currentType)
    conditional)

/-- The continued program at a new value draws the marked population at the
value's parent, then moves it. -/
theorem conditionalThen_apply (value : next.denote base)
    (input : Env base (context)) :
    ⟦conditionalThenInterpretation extent environment currentType nextType parentMeasurable
      moveMeaning meaning⟧ (value, input) =
      (⟦meaning⟧ (parent.eval base pure (value, input), input)).bind
        (⟦moveMeaning⟧.precomp (fun marked => (marked, value, input))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ _ (value, input)))) := by
  refine (Meaning.bind_apply (Interpretation.ret parent parentMeasurable).meaning
    ((meaning.rename _ (Renaming.lift (Renaming.weaken next))).bind
      (moveMeaning.rename _ (Renaming.lift (Renaming.weaken current)))).meaning
    (value, input)).trans ?_
  change (Measure.dirac _ (parent.eval base pure (value, input))).bind _ = _
  rw [Measure.dirac_bind, Kernel.precomp_apply]
  refine (Meaning.bind_apply (meaning.rename _ (Renaming.lift (Renaming.weaken next))).meaning
    (moveMeaning.rename _ (Renaming.lift (Renaming.weaken current))).meaning
    (parent.eval base pure (value, input), value, input)).trans ?_
  rw [Interpretation.rename_apply, Renaming.eval_lift, Renaming.eval_weaken]
  refine congrArg _ (Kernel.ext fun marked => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Interpretation.rename_apply,
    Renaming.eval_lift, Renaming.eval_weaken]

/-- On `Fin` lanes, the continued program is the conditional lift of its parent
and move. -/
theorem conditionalThen_fin (input : Env base (context))
    (finite : Kernel.IsSFinite (finConditional extent
      environment ⟦meaning⟧ input)) :
    finConditional extent environment
        ⟦conditionalThenInterpretation extent environment currentType nextType parentMeasurable
          moveMeaning meaning⟧ input =
      conditionalLift extent (fun value => parent.eval base pure (value, input))
        (MeasurableMap.comp parentMeasurable
          (section_pair_measurable (environment := environment) nextType.space input))
        (finMove extent environment ⟦moveMeaning⟧
          input)
        (finConditional extent environment
          ⟦meaning⟧ input) finite := by
  apply Kernel.ext
  intro value
  rw [finConditional, Kernel.map_apply, sectionAt_apply, conditionalThen_apply]
  refine (Measure.map_bind _ _ _ _).trans ?_
  rw [conditionalLift, Kernel.comp_apply, Kernel.attach_apply, Kernel.precomp_apply]
  refine Eq.trans ?_ (Measure.bind_map _ _ _ _).symm
  rw [finConditional, Kernel.map_apply, sectionAt_apply]
  refine Eq.trans ?_ (Measure.bind_map _ _ _ _).symm
  refine congrArg _ (Kernel.ext fun marked => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply, finMove,
    Kernel.map_apply, Kernel.precomp_apply]
  rfl
  all_goals first
    | exact markedFin_measurable extent _
    | exact Space.pair_measurable
        (MeasurableMap.comp (markedChurch_measurable extent _) (Space.second_measurable _ _))
        (Space.pair_measurable (Space.first_measurable _ _) (MeasurableMap.constant _ _ input))

end Conditional

/-! ### Pinned propagation -/

section Pinned

/-- A `vmap` over `[n]`, read on `Fin` lanes, is Problib's finite product of
its body at each lane's entry. -/
theorem vmap_fin_apply {context : Ctx} {environment : FirstOrderContext context}
    {argument ty : Ty} {grade : Grade} (extent : Nat) (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ .tensor [extent + 1] argument)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor [extent + 1] argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade)
    (input : Env base context) :
    ((Meaning.vmap argumentType values measurable body).kernel input).map tableFin
        (tableFin_measurable (extent + 1)) =
      Kernel.finProduct (extent + 1)
        (fun lane => body.kernel.precomp (fun input => (values.eval base pure input (lane, ()), input))
          (Space.pair_measurable
            (MeasurableMap.comp
              (Space.coordinate_measurable (fun _ : Shape.Index [extent + 1] => argumentType.space)
                (lane, ())) measurable)
            (MeasurableMap.identity environment.space)))
        (fun _ => body.sfinite.precomp _ _) input :=
  product_fin_apply (extent + 1) (fun index =>
    GradedKernel.precomp ⟨body.kernel, body.sfinite, body.probability⟩
      (fun input => (values.eval base pure input index, input))
      (Space.pair_measurable
        (MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : Shape.Index [extent + 1] => argumentType.space)
            index) measurable)
        (MeasurableMap.identity environment.space))) input

variable (extent : Nat) {context : Ctx} {current next : Ty}

/-- A lane's draw, and `inl` at the marked lane and `inr` elsewhere. -/
abbrev laneEntryTy (current : Ty) : Ty := .product (.product current .nnreal) (.sum .unit .unit)

/-- One lane of a pinned propagation: the pinned value at the marked lane, and
the lane program at every other lane. The context is the lane's entry, then the
new value. -/
def pinnedLane (lane : Code (.product current .nnreal :: context) .prob (.product next .nnreal))
    (pinned : Val (.product current .nnreal :: next :: context) (.product next .nnreal)) :
    Code (laneEntryTy current :: next :: context) .prob (.product next .nnreal) :=
  .bind (.ret (.fst (.var .head)))
    (.sumCases (.snd (.var (.tail .head)))
      (.ret (pinned.rename (Renaming.comp (Renaming.lift (Renaming.weaken (laneEntryTy current)))
        (Renaming.weaken .unit))))
      (lane.rename (Renaming.comp (Renaming.lift (Renaming.comp (Renaming.weaken next)
        (Renaming.weaken (laneEntryTy current)))) (Renaming.weaken .unit))))

/-- Each lane's entry: its draw, and whether it is the marked lane. The context
is the marked population, then the new value. -/
def laneEntries :
    Val (markedTy extent current :: next :: context)
      (.tensor [extent + 1] (laneEntryTy current)) :=
  .tabulate (.pair (.tensorIndex (.fst (.var (.tail .head))) (.var .head))
    (.ite (.indexEq (.var .head) (.snd (.var (.tail .head))))
      (.inl .unit) (.inr .unit)))

/-- A pinned propagation: every lane but the marked one runs the lane program,
the marked lane takes the pinned value at the new value, and the mark stays. -/
def pinnedPropagate (lane : Code (.product current .nnreal :: context) .prob
      (.product next .nnreal))
    (pinned : Val (.product current .nnreal :: next :: context) (.product next .nnreal)) :
    Code (markedTy extent current :: next :: context) .prob
      (markedTy extent next) :=
  .bind (.vmap (laneEntries extent)
      ((pinnedLane lane pinned).rename (Renaming.lift
        (Renaming.weaken (markedTy extent current)))))
    (.ret (.pair (.var .head) (.snd (.var (.tail .head)))))

variable {environment : FirstOrderContext context} (currentType : FirstOrder current)
  (nextType : FirstOrder next)

/-- A lane entry is first-order. -/
abbrev laneEntryType : FirstOrder (laneEntryTy current) :=
  .product (.product currentType .nnreal) (.sum .unit .unit)

/-- The pinned lane's interpretation. -/
noncomputable def pinnedLaneInterpretation (environment : FirstOrderContext context)
    {lane : Code (.product current .nnreal :: context) .prob (.product next .nnreal)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) (.product nextType .nnreal) lane)
    {pinned : Val (.product current .nnreal :: next :: context) (.product next .nnreal)}
    {pure : Pure pinned}
    (pinnedMeasurable : ValueMeasurable (FirstOrderContext.cons (.product currentType .nnreal)
      (FirstOrderContext.cons nextType environment)) (.product nextType .nnreal) pinned pure) :
    Interpretation (FirstOrderContext.cons (laneEntryType currentType)
        (FirstOrderContext.cons nextType environment))
      (.product nextType .nnreal) (pinnedLane lane pinned) :=
  let entryEnvironment := FirstOrderContext.cons (laneEntryType currentType)
    (FirstOrderContext.cons nextType environment)
  let drawEnvironment := FirstOrderContext.cons (.product currentType .nnreal) entryEnvironment
  (Interpretation.ret _ (ValueMeasurable.fst (leftType := .product currentType .nnreal)
      (rightType := .sum .unit .unit) (ValueMeasurable.var entryEnvironment .head))).bind
    (Interpretation.sumCases .unit .unit _
      (ValueMeasurable.snd (leftType := .product currentType .nnreal)
        (rightType := .sum .unit .unit) (ValueMeasurable.var drawEnvironment (.tail .head)))
      (Interpretation.ret _ (ValueMeasurable.rename pinnedMeasurable
        (FirstOrderContext.cons .unit drawEnvironment) _))
      (laneMeaning.rename (FirstOrderContext.cons .unit drawEnvironment) _))

/-- The lane entries, as a measurable tensor. -/
noncomputable def laneEntriesEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (markedType extent currentType)
        (FirstOrderContext.cons nextType environment))
      (.tensor [extent + 1] (laneEntryType currentType)) (laneEntries extent) :=
  let laneEnvironment := FirstOrderContext.cons (.index [extent + 1])
    (FirstOrderContext.cons (markedType extent currentType)
      (FirstOrderContext.cons nextType environment))
  ⟨_, ValueMeasurable.tabulate (ValueMeasurable.pair
    (ValueMeasurable.tensorIndex (elementType := .product currentType .nnreal)
      (ValueMeasurable.fst (leftType := populationType (extent + 1) currentType)
        (rightType := .index [extent + 1]) (ValueMeasurable.var laneEnvironment (.tail .head)))
      (ValueMeasurable.var laneEnvironment .head))
    (ValueMeasurable.ite (result := .sum .unit .unit)
      (ValueMeasurable.indexEq
        (ValueMeasurable.var laneEnvironment .head)
        (ValueMeasurable.snd (leftType := populationType (extent + 1) currentType)
          (rightType := .index [extent + 1])
          (ValueMeasurable.var laneEnvironment (.tail .head))))
      (ValueMeasurable.inl .unit (ValueMeasurable.unit laneEnvironment))
      (ValueMeasurable.inr .unit (ValueMeasurable.unit laneEnvironment))))⟩

/-- The pinned propagation's interpretation. -/
noncomputable def pinnedPropagateInterpretation (environment : FirstOrderContext context)
    {lane : Code (.product current .nnreal :: context) .prob (.product next .nnreal)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) (.product nextType .nnreal) lane)
    {pinned : Val (.product current .nnreal :: next :: context) (.product next .nnreal)}
    {pure : Pure pinned}
    (pinnedMeasurable : ValueMeasurable (FirstOrderContext.cons (.product currentType .nnreal)
      (FirstOrderContext.cons nextType environment)) (.product nextType .nnreal) pinned pure) :
    Interpretation (FirstOrderContext.cons (markedType extent currentType)
        (FirstOrderContext.cons nextType environment))
      (markedType extent nextType) (pinnedPropagate extent lane pinned) :=
  let movedEnvironment := FirstOrderContext.cons (markedType extent currentType)
    (FirstOrderContext.cons nextType environment)
  let body := (pinnedLaneInterpretation currentType nextType environment laneMeaning
    pinnedMeasurable).rename (FirstOrderContext.cons (laneEntryType currentType) movedEnvironment)
      (Renaming.lift (Renaming.weaken (markedTy extent current)))
  let lanes : Interpretation movedEnvironment (populationType (extent + 1) nextType)
      (.vmap (laneEntries extent) _) :=
    ⟨Meaning.vmap (laneEntryType currentType) (laneEntries extent)
        (laneEntriesEvidence extent currentType nextType environment).measurable body.meaning,
      Derivation.vmap (laneEntryType currentType)
        (laneEntriesEvidence extent currentType nextType environment).measurable body.derivation⟩
  lanes.bind (Interpretation.ret _ (ValueMeasurable.pair
    (ValueMeasurable.var (FirstOrderContext.cons (populationType (extent + 1) nextType)
      movedEnvironment) .head)
    (ValueMeasurable.snd (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1])
      (ValueMeasurable.var (FirstOrderContext.cons (populationType (extent + 1) nextType)
        movedEnvironment) (.tail .head)))))

/-- The pinned lane is a Dirac mass at the pinned value at the marked lane, and
the lane program's law elsewhere. -/
theorem pinnedLane_apply (environment : FirstOrderContext context)
    {lane : Code (.product current .nnreal :: context) .prob (.product next .nnreal)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) (.product nextType .nnreal) lane)
    {pinned : Val (.product current .nnreal :: next :: context) (.product next .nnreal)}
    {pure : Pure pinned}
    (pinnedMeasurable : ValueMeasurable (FirstOrderContext.cons (.product currentType .nnreal)
      (FirstOrderContext.cons nextType environment)) (.product nextType .nnreal) pinned pure)
    (entry : (laneEntryTy current).denote base) (value : next.denote base)
    (input : Env base context) :
    ⟦pinnedLaneInterpretation currentType nextType environment laneMeaning pinnedMeasurable⟧
        (entry, value, input) =
      Sum.elim (fun _ => Measure.dirac _ (pinned.eval base pure (entry.1, value, input)))
        (fun _ => ⟦laneMeaning⟧ (entry.1, input)) entry.2 := by
  refine (Meaning.bind_apply (context := laneEntryTy current :: next :: context) _ _
    (entry, value, input)).trans ?_
  change (Measure.dirac _ entry.1).bind _ = _
  rw [Measure.dirac_bind, Kernel.precomp_apply]
  refine (Meaning.sumCases_apply .unit .unit _
    (ValueMeasurable.snd (leftType := .product currentType .nnreal)
      (rightType := .sum .unit .unit) (ValueMeasurable.var (FirstOrderContext.cons
        (.product currentType .nnreal) (FirstOrderContext.cons (laneEntryType currentType)
          (FirstOrderContext.cons nextType environment))) (.tail .head))) _ _ _).trans ?_
  change Sum.elim _ _ entry.2 = _
  cases entry.2 with
  | inl mark =>
      change Measure.dirac _ ((pinned.rename _).eval base _ _) = _
      have read : Renaming.eval base (Renaming.comp (Renaming.lift
            (Renaming.weaken (laneEntryTy current))) (Renaming.weaken .unit))
          ((mark, entry.1, entry, value, input) :
            Env base (.unit :: .product current .nnreal :: laneEntryTy current :: next :: context)) =
          (entry.1, value, input) := by
        apply Env.ext
        intro ty boundVar
        simp only [Renaming.eval, Var.get_tabulate]
        cases boundVar <;> rfl
      rw [Phrase.eval_rename]
      simp only [JDen.comap]
      rw [read]
      rfl
  | inr mark =>
      have read : Renaming.eval base (Renaming.comp (Renaming.lift (Renaming.comp
            (Renaming.weaken next) (Renaming.weaken (laneEntryTy current)))) (Renaming.weaken .unit))
          ((mark, entry.1, entry, value, input) :
            Env base (.unit :: .product current .nnreal :: laneEntryTy current :: next :: context)) =
          (entry.1, input) := by
        apply Env.ext
        intro ty boundVar
        simp only [Renaming.eval, Var.get_tabulate]
        cases boundVar <;> rfl
      change ⟦laneMeaning.rename _ _⟧ _ = _
      rw [Interpretation.rename_apply, read]
      rfl

/-- A lane's entry holds its draw, and `inl` exactly at the marked lane. -/
theorem laneEntries_eval {pure : Pure (laneEntries (context := context) (next := next) extent
      (current := current))}
    (environmentValue : Env base (markedTy extent current :: next :: context))
    (index : Shape.Index [extent + 1]) :
    (laneEntries extent).eval base pure environmentValue index =
      (environmentValue.1.1 index,
        if index = environmentValue.1.2 then Sum.inl () else Sum.inr ()) := by
  obtain ⟨marked, value, input⟩ := environmentValue
  simp only [laneEntries, Phrase.eval, Var.get]
  by_cases same : index = marked.2
  · (simp [same, (Shape.indexEqual_iff (shape := [extent + 1])).mpr rfl]) <;> rfl
  · have differ : Shape.indexEqual [extent + 1] index marked.2 = false :=
      Bool.eq_false_iff.mpr fun equal => same (Shape.indexEqual_iff.mp equal)
    (simp [same, differ]) <;> rfl

/-- On `Fin` lanes, a pinned propagation whose lane program is `laneStep` and
whose pinned value is `pinnedValue` is Problib's `pinnedMove`. -/
theorem pinnedPropagate_fin (environment : FirstOrderContext context)
    {lane : Code (.product current .nnreal :: context) .prob (.product next .nnreal)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) (.product nextType .nnreal) lane)
    {pinned : Val (.product current .nnreal :: next :: context) (.product next .nnreal)}
    {pure : Pure pinned}
    (pinnedMeasurable : ValueMeasurable (FirstOrderContext.cons (.product currentType .nnreal)
      (FirstOrderContext.cons nextType environment)) (.product nextType .nnreal) pinned pure)
    (input : Env base context) (proposal : Kernel currentType.space nextType.space)
    (proposalFinite : Kernel.IsSFinite proposal)
    (increment : current.denote base × next.denote base → NNReal)
    (incrementMeasurable : MeasurableMap (Space.product currentType.space nextType.space)
      weightSpace increment)
    (laneLaw : ∀ draw, ⟦laneMeaning⟧ (draw, input) =
      laneStep proposal proposalFinite increment incrementMeasurable draw)
    (pinnedLaw : ∀ draw value, pinned.eval base pure (draw, value, input) =
      (value, NNReal.mul draw.2 (increment (draw.1, value)))) :
    finMove extent environment
        ⟦pinnedPropagateInterpretation extent currentType nextType environment laneMeaning
          pinnedMeasurable⟧ input =
      pinnedMove extent proposal proposalFinite increment incrementMeasurable := by
  apply Kernel.ext
  rintro ⟨value, draws, marked⟩
  rw [finMove, Kernel.map_apply, Kernel.precomp_apply]
  unfold pinnedPropagateInterpretation
  dsimp only
  rw [Interpretation.bind_ret_apply]
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  unfold pinnedMove
  rw [Kernel.map_apply, Kernel.attach_apply]
  refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
  refine (Measure.map_congr_function _ _
    (MeasurableMap.comp (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ (Space.discrete (Fin (extent + 1))) marked))
      (tableFin_measurable (extent + 1))) (funext fun table => rfl)).trans ?_
  refine ((Measure.map_comp _ tableFin (fun table => (table, marked))
    (tableFin_measurable (extent + 1)) (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ (Space.discrete (Fin (extent + 1))) marked))).symm).trans ?_
  refine Eq.trans ?_ (Measure.map_congr_function _
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ (Space.discrete (Fin (extent + 1))) marked)) _
    (funext fun table => rfl))
  refine congrArg (fun measure => Measure.map measure _ _) ?_
  refine (vmap_fin_apply extent (laneEntryType currentType) (laneEntries extent)
    (laneEntriesEvidence extent currentType nextType environment).measurable _ _).trans ?_
  refine Kernel.finProduct_congr_at _ _ _ _ _ _ _ fun position => ?_
  rw [Kernel.precomp_apply, Interpretation.rename_apply]
  have read : ∀ entry : (laneEntryTy current).denote base,
      Renaming.eval base (Renaming.lift (Renaming.weaken (markedTy extent current)))
        ((entry, markedChurch extent (draws, marked), value, input) :
          Env base (laneEntryTy current :: markedTy extent current :: next :: context)) =
        (entry, value, input) := by
    intro entry
    apply Env.ext
    intro ty boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar with
    | head => rfl
    | tail inner => cases inner <;> rfl
  refine (congrArg _ (read _)).trans ?_
  refine (pinnedLane_apply currentType nextType environment laneMeaning pinnedMeasurable _ value
    input).trans ?_
  rw [laneEntries_eval extent]
  unfold pinnedFamily
  by_cases same : position = marked
  · subst same
    refine Eq.trans ?_ (Kernel.piecewise_apply_of_mem
      (fun input : next.denote base × ((Fin (extent + 1) → current.denote base × NNReal) ×
        Fin (extent + 1)) => input.2.2 = position) _ _ _ (value, draws, position) rfl).symm
    rw [Kernel.deterministic_apply]
    simp only [markedChurch]
    rw [pinnedLaw]
    rfl
    exact pinnedValue_measurable _ _ incrementMeasurable position
  · have apart : ¬((position, ()) : Shape.Index [extent + 1]) = (marked, ()) :=
      fun equal => same (congrArg Prod.fst equal)
    refine Eq.trans ?_ (Kernel.piecewise_apply_of_not_mem
      (fun input : next.denote base × ((Fin (extent + 1) → current.denote base × NNReal) ×
        Fin (extent + 1)) => input.2.2 = position) _ _ _ (value, draws, marked)
      (fun equal => same equal.symm)).symm
    rw [Kernel.precomp_apply]
    simp only [markedChurch]
    simpa [apart] using laneLaw (draws position)
  all_goals first
    | exact markedFin_measurable extent _
    | exact Space.pair_measurable
        (MeasurableMap.comp (markedChurch_measurable extent _) (Space.second_measurable _ _))
        (Space.pair_measurable (Space.first_measurable _ _)
          (MeasurableMap.constant _ _ input))
    | exact ValueMeasurable.pair (ValueMeasurable.var _ .head)
        (ValueMeasurable.snd (leftType := populationType (extent + 1) currentType)
          (rightType := .index [extent + 1]) (ValueMeasurable.var _ (.tail .head)))

/-! #### Propagation by a proposal and a density -/

/-- The lane program of propagation: draw from the proposal at the lane's value,
and multiply the lane's weight by the density at the draw. This is the lane
body of `extend` at `importanceStepAt`'s sampler. -/
def propagateLane (proposal : Code (current :: context) .prob next)
    (density : Val (next :: context) .nnreal) :
    Code (.product current .nnreal :: context) .prob (.product next .nnreal) :=
  Weighted.reweightCode
    (weightedProgram proposal (density.rename (Renaming.lift (Renaming.weaken current))))

/-- The marked lane's value in a propagation: the new value, at the lane's
weight times the density there. -/
def propagatePinned (density : Val (next :: context) .nnreal) :
    Val (.product current .nnreal :: next :: context) (.product next .nnreal) :=
  .pair (.var (.tail .head))
    (.nnrealMul (.snd (.var .head)) (density.rename (Renaming.weaken _)))

/-- The density read beneath the lane's value. -/
@[implicit_reducible] def densityBeneath (environment : FirstOrderContext context)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal) :
    ChurchValue (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      .nnreal where
  value := density.value.rename (Renaming.lift (Renaming.weaken current))
  evidence := ⟨_, ValueMeasurable.rename density.evidence.measurable _ _⟩

/-- The propagation lane's interpretation. -/
noncomputable def propagateLaneInterpretation (environment : FirstOrderContext context)
    {proposal : Code (current :: context) .prob next}
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal) :
    Interpretation (FirstOrderContext.cons (.product currentType .nnreal) environment)
      (.product nextType .nnreal) (propagateLane proposal density.value) :=
  Weighted.reweightCodeInterpretation environment currentType nextType
    (weightedInterpretation proposalMeaning (densityBeneath currentType nextType environment density))

/-- The pinned value, as a measurable value. -/
noncomputable def propagatePinnedEvidence (environment : FirstOrderContext context)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal) :
    ValueEvidence (FirstOrderContext.cons (.product currentType .nnreal)
        (FirstOrderContext.cons nextType environment)) (.product nextType .nnreal)
      (propagatePinned density.value) :=
  let drawEnvironment := FirstOrderContext.cons (.product currentType .nnreal)
    (FirstOrderContext.cons nextType environment)
  ⟨_, ValueMeasurable.pair (ValueMeasurable.var drawEnvironment (.tail .head))
    (ValueMeasurable.nnrealMul
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var drawEnvironment .head))
      (ValueMeasurable.rename density.evidence.measurable drawEnvironment _))⟩

/-- The density beneath the lane's value reads the density. -/
theorem densityBeneath_eval (environment : FirstOrderContext context)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (value : next.denote base) (point : current.denote base) (input : Env base context) :
    (densityBeneath currentType nextType environment density).eval (value, point, input) =
      density.eval (value, input) := by
  change (density.value.rename _).eval base _ _ = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]
  rfl

/-- The increment of a propagation: the density at the new value. -/
theorem densityIncrement_measurable (environment : FirstOrderContext context)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (input : Env base context) :
    MeasurableMap (Space.product currentType.space nextType.space) weightSpace
      (fun pair => density.eval (pair.2, input)) :=
  MeasurableMap.comp (density_value_measurable environment nextType density input)
    (Space.second_measurable _ _)

/-- The propagation lane's law at one draw is Problib's `laneStep` at the
proposal and the density at the new value. -/
theorem propagateLane_law (environment : FirstOrderContext context)
    {proposal : Code (current :: context) .prob next}
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (input : Env base context) (draw : current.denote base × NNReal) :
    ⟦propagateLaneInterpretation currentType nextType environment proposalMeaning density⟧
        (draw, input) =
      laneStep (sectionAt ⟦proposalMeaning⟧ input)
        (sectionAtFinite proposalMeaning.meaning.sfinite input)
        (fun pair => density.eval (pair.2, input))
        (densityIncrement_measurable currentType nextType environment density input) draw := by
  have reweighted := congrArg (fun kernel => Kernel.toFun kernel draw)
    (Weighted.reweightCode_apply environment currentType nextType
      (weightedInterpretation proposalMeaning
        (densityBeneath currentType nextType environment density)) input)
  rw [sectionAt_apply] at reweighted
  refine reweighted.trans ?_
  unfold laneStep
  rw [reweight_apply, reweight_apply, incrementKernel_apply, sectionAt_apply, weighted_apply,
    sectionAt_apply]
  refine congrArg (fun measure => Measure.map measure _ _) ?_
  exact map_congr_fun _ _ _ _ rfl fun point =>
    congrArg (Prod.mk point) (densityBeneath_eval currentType nextType environment density
      point draw.1 input)

/-- On `Fin` lanes, propagation by a proposal and a density is `pinnedMove` at
the proposal's kernel, with the density at the new value as the increment. -/
theorem propagate_fin (environment : FirstOrderContext context)
    {proposal : Code (current :: context) .prob next}
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (input : Env base context) :
    finMove extent environment
        ⟦pinnedPropagateInterpretation extent currentType nextType environment
          (propagateLaneInterpretation currentType nextType environment proposalMeaning density)
          (propagatePinnedEvidence currentType nextType environment density).measurable⟧
        input =
      pinnedMove extent (sectionAt ⟦proposalMeaning⟧ input)
        (sectionAtFinite proposalMeaning.meaning.sfinite input)
        (fun pair => density.eval (pair.2, input))
        (densityIncrement_measurable currentType nextType environment density input) := by
  refine pinnedPropagate_fin extent currentType nextType environment _ _ input _ _ _ _
    (propagateLane_law currentType nextType environment proposalMeaning density input)
    (fun draw value => ?_)
  change (value, NNReal.mul draw.2 ((density.value.rename _).eval base _ _)) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken]
  rfl

/-- On `Fin` lanes, the unconditional propagation by a proposal and a density is
Problib's `propagate`: every lane moves by `laneStep`, independently. At the
path proposal it is the forward step `conditionalExtendPath` pairs with. -/
theorem propagateLanes_fin (environment : FirstOrderContext context)
    {proposal : Code (current :: context) .prob next}
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (input : Env base context) :
    finStep (sectionAt ⟦laneInterpretation environment currentType nextType (extent + 1)
        (propagateLaneInterpretation currentType nextType environment proposalMeaning
          density)⟧ input) =
      Problib.Inference.propagate extent (sectionAt ⟦proposalMeaning⟧ input)
        (sectionAtFinite proposalMeaning.meaning.sfinite input)
        (fun pair => density.eval (pair.2, input))
        (densityIncrement_measurable currentType nextType environment density input) := by
  apply Kernel.ext
  intro draws
  rw [finStep_apply, sectionAt_apply, finPopulation]
  refine (vmap_fin_apply extent (.product currentType .nnreal) (.var .head)
    (ValueMeasurable.var (FirstOrderContext.cons (populationType (extent + 1) currentType)
      environment) .head) _ (churchTable draws, input)).trans ?_
  refine Kernel.finProduct_congr_at _ _ _ _ _ _ _ fun lane => ?_
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Interpretation.rename_apply,
    Renaming.eval_lift, Renaming.eval_weaken]
  · exact propagateLane_law currentType nextType environment proposalMeaning density input
      (draws lane)
  · exact lane_measurable _ lane

end Pinned

/-! ### The empty conditional -/

section Empty

variable (extent : Nat) {context : Ctx}

/-- Church lanes are `Fin` lanes: the enumeration of `[n]` is `Fin n`'s. -/
theorem enumerate_fin (count : Nat) :
    Shape.enumerate [count] =
      (List.finRange count).map fun lane => ((lane, ()) : Shape.Index [count]) := by
  simp only [Shape.enumerate, List.map_cons, List.map_nil]
  induction List.finRange count with
  | nil => rfl
  | cons _ _ rest =>
      simp only [List.flatMap_cons, List.map_cons, List.singleton_append]
      exact congrArg _ rest

/-- Church lanes take the same share as `Fin` lanes. -/
theorem churchLanes_share (count : Nat) [NeZero count] :
    (churchLanes count).share = (Lanes.fin count).share := by
  have counts := (count_bijection (Lanes.fin count) (churchLanes count) (laneIndex count)).2
  unfold Lanes.share
  simp only [counts]

/-- The literal one is one. -/
theorem nnrealLiteral_one : base.nnrealLiteral 1 = NNReal.one :=
  NNReal.ofRat_one

/-- The empty conditional program: every lane holds `()` at weight one, and the
mark is uniform over the lanes. -/
def emptyConditionalProgram :
    Code (.unit :: context) .prob (markedTy extent .unit) :=
  .bind (.ret (.tabulate (.pair .unit (.nnrat 1))))
    (.bind (uniformLane (extent + 1)) (.ret (.pair (.var (.tail .head)) (.var .head))))

/-- The empty conditional program's interpretation. -/
noncomputable def emptyConditionalInterpretation (environment : FirstOrderContext context) :
    Interpretation (FirstOrderContext.cons .unit
        environment)
      (markedType extent .unit) (emptyConditionalProgram extent) :=
  let unitEnvironment := FirstOrderContext.cons .unit
    environment
  let populationEnvironment := FirstOrderContext.cons (populationType (extent + 1) .unit)
    unitEnvironment
  let emptyPopulation : ValueEvidence unitEnvironment (populationType (extent + 1) .unit)
      (.tabulate (.pair .unit (.nnrat 1))) :=
    ⟨rfl, ValueMeasurable.tabulate (pure := rfl) (ValueMeasurable.pair (leftPure := rfl)
      (rightPure := rfl) (ValueMeasurable.unit (FirstOrderContext.cons (.index [extent + 1]) unitEnvironment))
      (ValueMeasurable.nnrat (FirstOrderContext.cons (.index [extent + 1]) unitEnvironment) 1))⟩
  (Interpretation.ret _ emptyPopulation.measurable).bind
    ((uniformLaneInterpretation (extent + 1) unitEnvironment .unit).bind
      (Interpretation.ret _ (ValueMeasurable.pair
        (ValueMeasurable.var (FirstOrderContext.cons (.index [extent + 1]) populationEnvironment)
          (.tail .head))
        (ValueMeasurable.var (FirstOrderContext.cons (.index [extent + 1]) populationEnvironment)
          .head))))

/-- On `Fin` lanes, the empty conditional program is Problib's empty
conditional law. -/
theorem emptyConditional_fin (environment : FirstOrderContext context)
    (input : Env base context) :
    finConditional extent environment
        ⟦emptyConditionalInterpretation extent environment⟧ input =
      emptyConditional extent := by
  apply Kernel.ext
  intro point
  rw [finConditional, Kernel.map_apply, sectionAt_apply]
  refine (congrArg (fun measure => Measure.map measure _ (markedFin_measurable extent _))
    ((Meaning.ret_bind_apply (context := .unit :: context) _ ?first _ _).trans
      (Interpretation.bind_ret_apply _ _ ?second _))).trans ?_
  case first =>
    exact ValueMeasurable.tabulate (pure := rfl) (ValueMeasurable.pair (leftPure := rfl)
      (rightPure := rfl) (ValueMeasurable.unit _) (ValueMeasurable.nnrat _ 1))
  case second =>
    exact ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  rw [uniformLane_apply]
  refine (map_smul_listSum_dirac (space := Space.discrete (Shape.Index [extent + 1])) _ _ _ _).trans ?_
  rw [emptyConditional, Kernel.const_apply, markedLane_apply, churchLanes_share]
  refine congrArg (Measure.smul _) (congrArg Measure.listSum ?_)
  show (Shape.enumerate [extent + 1]).map _ = (List.finRange (extent + 1)).map _
  rw [enumerate_fin]
  refine List.map_map.trans (List.map_congr_left fun lane _ => ?_)
  show Measure.dirac _ (markedFin extent (fun _ => ((), base.nnrealLiteral 1), (lane, ()))) =
    Measure.smul (ENNReal.finite NNReal.one) (Measure.dirac _ (emptyPopulation extent, lane))
  rw [nnrealLiteral_one]
  exact (Measure.one_smul _).symm

/-- Replicated importance draws, read on `Fin` lanes, are the empty population
propagated by the proposal at the density: every lane draws from the proposal
and carries weight one times the density there. They are the forward
population `conditionalImportance` pairs with. -/
theorem replicate_fin (environment : FirstOrderContext context) {ty : Ty}
    {result : FirstOrder ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : Interpretation environment result proposal)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (input : Env base context) :
    finPopulation (⟦drawsInterpretation (extent + 1)
        (Interpretation.importanceStep environment result proposalMeaning
          density.toCodeInterpretation)⟧ input) =
      (Measure.dirac (populationSpace (Fin (extent + 1)) (Space.discrete Unit))
          (emptyPopulation extent)).bind
        (Problib.Inference.propagate extent
          (sectionAt ⟦proposalMeaning.rename (FirstOrderContext.cons .unit environment)
            (Renaming.weaken .unit)⟧ input)
          (sectionAtFinite (proposalMeaning.rename (FirstOrderContext.cons .unit environment)
            (Renaming.weaken .unit)).meaning.sfinite input)
          (fun pair => density.eval (pair.2, input))
          (densityIncrement_measurable .unit result environment density input)) := by
  rw [Measure.dirac_bind]
  refine (vmap_fin_apply extent (.index [extent + 1]) (.tabulate (.var .head))
    (index_tensor_measurable (extent + 1)) _ input).trans ?_
  refine Kernel.finProduct_congr_at _ _ _ _ _ _ _ fun lane => ?_
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Interpretation.rename_apply,
    Renaming.eval_weaken]
  · refine (Interpretation.importanceStep_law proposalMeaning density.toCodeInterpretation
      (input := input) (weight := fun point => density.eval (point, input))
      (fun point => density.toCode_apply (point, input))
      (density_value_measurable environment result density input)).trans ?_
    show _ = laneStep _ _ _ _ ((), NNReal.one)
    rw [laneStep, reweight_apply, incrementKernel_apply, Measure.map_comp]
    exact map_congr_fun _ _ _ _
      (by rw [sectionAt_apply, Interpretation.rename_apply, Renaming.eval_weaken])
      fun point => Prod.ext rfl (NNReal.one_mul _).symm
  · exact lane_measurable _ lane

end Empty


/-! ### Conditional resampling -/

section Resample

/-- Lane `k` of `Fin count` sits at position `k`. -/
theorem finRange_idxOf : (count : Nat) → [BEq (Fin count)] → [LawfulBEq (Fin count)] →
    (lane : Fin count) → List.idxOf lane (List.finRange count) = lane.val
  | 0, _, _, lane => lane.elim0
  | count + 1, _, _, lane => by
      rw [List.finRange_succ]
      cases lane using Fin.cases with
      | zero => simp
      | succ inner =>
          rw [List.idxOf_cons]
          have rest : List.idxOf inner.succ ((List.finRange count).map Fin.succ) = inner.val := by
            rw [← finRange_idxOf count inner]
            simp only [List.idxOf, List.findIdx_map]
            congr 1
            funext other
            show (other.succ == inner.succ) = (other == inner)
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.succ_inj]
          have apart : ((0 : Fin (count + 1)) == inner.succ) = false :=
            beq_eq_false_iff_ne.mpr (Fin.succ_ne_zero inner).symm
          rw [apart, rest]
          rfl

/-- On `Fin` lanes, a child's parent at zero total weight is the child. -/
theorem zeroParents_fin (count : Nat) [NeZero count] (lane : Fin count) :
    zeroParents (Lanes.fin count) (Lanes.fin count) lane = lane := by
  unfold zeroParents Lanes.position
  simp only [Lanes.fin, Lanes.count, List.getElem_finRange]
  apply Fin.ext
  simp only [Fin.cast, List.length_finRange]
  rw [finRange_idxOf, Nat.mod_eq_of_lt lane.isLt]

/-- Church lanes are `Fin` lanes, listed in the same order. -/
theorem churchList_fin (count : Nat) [NeZero count] :
    (churchLanes count).list =
      (Lanes.fin count).list.map fun lane => ((lane, ()) : Shape.Index [count]) :=
  enumerate_fin count

variable {γ : Type}

/-- The total weight over Church lanes is the total over `Fin` lanes. -/
theorem totalWeight_fin (count : Nat) [NeZero count] (draws : Shape.Index [count] → γ × NNReal) :
    totalWeight (churchLanes count) draws = totalWeight (Lanes.fin count) (tableFin draws) := by
  unfold totalWeight
  rw [churchList_fin]
  exact congrArg _ List.map_map

/-- The mean weight over Church lanes is the mean over `Fin` lanes. -/
theorem meanWeight_fin (count : Nat) [NeZero count] (draws : Shape.Index [count] → γ × NNReal) :
    meanWeight (churchLanes count) draws = meanWeight (Lanes.fin count) (tableFin draws) := by
  rw [meanWeight_eq, meanWeight_eq, churchLanes_share, totalWeight_fin]

/-- The categorical law over Church lanes, read on `Fin` lanes. -/
theorem categorical_fin (count : Nat) [NeZero count] (weights : Shape.Index [count] → NNReal) :
    (categorical (churchLanes count).list weights).map (fun lane => lane.1)
        (discrete_measurable _) =
      categorical (Lanes.fin count).list fun lane => weights (lane, ()) := by
  unfold categorical categoricalShare
  refine (map_listSum _ _ _).trans ?_
  rw [churchList_fin]
  refine congrArg Measure.listSum (List.map_map.trans (List.map_map.trans
    (List.map_congr_left fun lane _ => ?_)))
  show (Measure.smul _ (Measure.dirac _ _)).map _ _ = _
  rw [Measure.map_smul, Measure.map_dirac]
  exact congrArg (fun total => Measure.smul (ENNReal.finite (NNReal.div (weights (lane, ()))
    (NNReal.additiveLaws.listSum total))) (Measure.dirac (Space.discrete (Fin count)) lane))
    List.map_map

/-- Binding a finite sum of measures binds each term. -/
theorem listSum_bind {δ : Type} {space : Space γ} {target : Space δ}
    (kernel : Kernel space target) :
    (measures : List (Measure space)) →
      (Measure.listSum measures).bind kernel =
        Measure.listSum (measures.map fun measure => measure.bind kernel)
  | [] => Measure.zero_bind kernel
  | measure :: measures => by
      show (Measure.add measure (Measure.listSum measures)).bind kernel =
        Measure.add (measure.bind kernel)
          (Measure.listSum (measures.map fun measure => measure.bind kernel))
      rw [Measure.add_bind, listSum_bind kernel measures]

/-- A mixture of kernels at one common weight is that weight times their sum. -/
theorem weightedSum_share_apply {δ ε : Type} {space : Space δ} {target : Space ε}
    (share : NNReal) (family : γ → Kernel space target) (input : δ) :
    (entries : List γ) →
      Kernel.weightedSum (entries.map fun entry => (share, family entry)) input =
        Measure.smul (ENNReal.finite share)
          (Measure.listSum (entries.map fun entry => family entry input))
  | [] => (smul_listSum _ []).symm
  | entry :: entries => by
      show Measure.add (Measure.smul _ (family entry input))
          (Kernel.weightedSum (entries.map fun entry => (share, family entry)) input) =
        Measure.smul (ENNReal.finite share) (Measure.add (family entry input)
          (Measure.listSum (entries.map fun entry => family entry input)))
      rw [weightedSum_share_apply share family input entries, Measure.smul_add]

/-- A product over `[n]`, pushed forward lanewise and read on `Fin` lanes, is
Problib's finite product of the pushed lane laws. -/
theorem product_fin_map_apply {carrier δ ε : Type} {source : Space carrier} {between : Space δ}
    {target : Space ε} {grade : Grade} (n : Nat)
    (family : Shape.Index [n] → GradedKernel source between grade) (function : δ → ε)
    (measurable : MeasurableMap between target function) (input : carrier) :
    ((GradedKernel.product [n] family).kernel input).map
        (fun table lane => function (table (lane, ())))
        (Space.pi_measurable fun lane => MeasurableMap.comp measurable
          (Space.coordinate_measurable (fun _ : Shape.Index [n] => between) (lane, ()))) =
      Kernel.finProduct n (fun lane => (family (lane, ())).kernel.map function measurable)
        (fun lane => (family (lane, ())).sfinite.map _ _) input := by
  change (((GradedKernel.finProduct n _).kernel input).map _ _).map _ _ = _
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (finProduct_map_apply n
    (fun lane => GradedKernel.product [] fun index => family (lane, index)) _ _
    (fun table : Shape.Index [] → δ => function (table ()))
    (MeasurableMap.comp measurable (Space.coordinate_measurable (fun _ : Shape.Index [] => between) ()))
    input fun lane => ?_)
  · exact Measure.map_congr_function _ _ _ rfl
  · change ((((family (lane, ())).kernel input).map _ _).map _ _) = _
    rw [Kernel.map_apply]
    refine (Measure.map_comp _ _ _ _ _).trans ?_
    exact Measure.map_congr_function _ _ _ rfl

/-- A `vmap` over `[n]`, pushed forward lanewise and read on `Fin` lanes, is
Problib's finite product of the pushed lane laws. -/
theorem vmap_fin_map_apply {context : Ctx} {environment : FirstOrderContext context}
    {argument ty : Ty} {grade : Grade} {δ : Type} {target : Space δ} (extent : Nat)
    (argumentType : FirstOrder argument) {result : FirstOrder ty}
    (values : context ⊢ .tensor [extent + 1] argument) {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor [extent + 1] argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade)
    (function : ty.denote base → δ) (functionMeasurable : MeasurableMap result.space target function)
    (input : Env base context) :
    ((Meaning.vmap argumentType values measurable body).kernel input).map
        (fun table lane => function (table (lane, ())))
        (Space.pi_measurable fun lane => MeasurableMap.comp functionMeasurable
          (Space.coordinate_measurable (fun _ : Shape.Index [extent + 1] => result.space)
            (lane, ()))) =
      Kernel.finProduct (extent + 1)
        (fun lane => (body.kernel.precomp
          (fun input => (values.eval base pure input (lane, ()), input))
          (Space.pair_measurable
            (MeasurableMap.comp
              (Space.coordinate_measurable (fun _ : Shape.Index [extent + 1] => argumentType.space)
                (lane, ())) measurable)
            (MeasurableMap.identity environment.space))).map function functionMeasurable)
        (fun _ => (body.sfinite.precomp _ _).map _ _) input :=
  product_fin_map_apply (extent + 1) (fun index =>
    GradedKernel.precomp ⟨body.kernel, body.sfinite, body.probability⟩
      (fun input => (values.eval base pure input index, input))
      (Space.pair_measurable
        (MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : Shape.Index [extent + 1] => argumentType.space)
            index) measurable)
        (MeasurableMap.identity environment.space))) function functionMeasurable input

variable (extent : Nat) {context : Ctx} {current : Ty}

/-- A child's parent entry: the child, and `inl` at the marked child and `inr`
elsewhere. -/
abbrev parentEntryTy : Ty := .product (.index [extent + 1]) (.sum .unit .unit)

/-- Each child's parent entry. The context is the marked child, the population,
then the marked population. -/
def parentEntries :
    Val (.index [extent + 1] :: populationTy (extent + 1) current :: markedTy extent current ::
      context) (.tensor [extent + 1] (parentEntryTy extent)) :=
  .tabulate (.pair (.var .head)
    (.ite (.indexEq (.var .head) (.var (.tail .head)))
      (.inl .unit) (.inr .unit)))

/-- One child's parent: the marked lane for the marked child; elsewhere the
child itself at zero total weight, and a categorical draw otherwise. This is
`ancestorLane` pinned at the marked child. -/
def parentLane :
    Code (parentEntryTy extent :: .index [extent + 1] :: populationTy (extent + 1) current ::
      markedTy extent current :: context) .prob (.index [extent + 1]) :=
  .sumCases (.snd (.var .head))
    (.ret (.snd (.var (.tail (.tail (.tail (.tail .head)))))))
    (.sumCases ((positiveTotalValue (extent + 1)).rename (Renaming.comp
        (Renaming.weaken (.index [extent + 1]))
        (Renaming.comp (Renaming.weaken (parentEntryTy extent)) (Renaming.weaken .unit))))
      (.ret (.fst (.var (.tail (.tail .head)))))
      (.bind (.ret (.fst (.var (.tail (.tail .head)))))
        ((ancestorDraw (extent + 1)).rename (Renaming.lift (Renaming.comp
          (Renaming.weaken (.index [extent + 1]))
          (Renaming.comp (Renaming.weaken (parentEntryTy extent))
            (Renaming.comp (Renaming.weaken .unit) (Renaming.weaken .unit))))))))

/-- Every child's parent. -/
def parentsProgram :
    Code (.index [extent + 1] :: populationTy (extent + 1) current :: markedTy extent current ::
      context) .prob (.tensor [extent + 1] (.index [extent + 1])) :=
  .vmap (parentEntries extent) (parentLane extent)

/-- Conditional multinomial resampling: mark a uniform child, give it the marked
lane as its parent, draw every other child's parent, and gather. -/
def resampleMarked :
    Code (markedTy extent current :: context) .prob (markedTy extent current) :=
  .bind (.ret (.fst (.var .head)))
    (.bind (uniformLane (extent + 1))
      (.bind (parentsProgram extent)
        (.ret (.pair ((gatherValue (extent + 1)).rename
            (Renaming.lift (Renaming.weaken (.index [extent + 1]))))
          (.var (.tail .head))))))

variable (currentType : FirstOrder current) (environment : FirstOrderContext context)

/-- A parent entry is first-order. -/
abbrev parentEntryType : FirstOrder (parentEntryTy extent) :=
  .product (.index [extent + 1]) (.sum .unit .unit)

/-- The environment of conditional resampling: the marked population, then the
parameters. -/
abbrev resampleEnvironment :
    FirstOrderContext (markedTy extent current :: context) :=
  FirstOrderContext.cons (markedType extent currentType)
    environment

/-- The environment of the parents: the marked child, the population, then the
resampling environment. -/
abbrev parentsEnvironment :
    FirstOrderContext (.index [extent + 1] :: populationTy (extent + 1) current ::
      markedTy extent current :: context) :=
  FirstOrderContext.cons (.index [extent + 1])
    (FirstOrderContext.cons (populationType (extent + 1) currentType)
      (resampleEnvironment extent currentType environment))

/-- The parent entries, as a measurable tensor. -/
noncomputable def parentEntriesEvidence :
    ValueEvidence (parentsEnvironment extent currentType environment)
      (.tensor [extent + 1] (parentEntryType extent)) (parentEntries extent) :=
  let laneEnvironment := FirstOrderContext.cons (.index [extent + 1])
    (parentsEnvironment extent currentType environment)
  ⟨rfl, ValueMeasurable.tabulate (pure := rfl) (ValueMeasurable.pair (leftPure := rfl)
    (rightPure := rfl) (ValueMeasurable.var laneEnvironment .head)
    (ValueMeasurable.ite (result := .sum .unit .unit) (thenPure := rfl) (elsePure := rfl)
      (ValueMeasurable.indexEq (leftPure := rfl) (rightPure := rfl)
        (ValueMeasurable.var laneEnvironment .head)
        (ValueMeasurable.var laneEnvironment (.tail .head)))
      (ValueMeasurable.inl (pure := rfl) .unit (ValueMeasurable.unit laneEnvironment))
      (ValueMeasurable.inr (pure := rfl) .unit (ValueMeasurable.unit laneEnvironment))))⟩

/-- One child's parent's interpretation. -/
noncomputable def parentLaneInterpretation :
    Interpretation (FirstOrderContext.cons (parentEntryType extent)
        (parentsEnvironment extent currentType environment))
      (.index [extent + 1]) (parentLane extent) :=
  let entryEnvironment := FirstOrderContext.cons (parentEntryType extent)
    (parentsEnvironment extent currentType environment)
  let branchEnvironment := FirstOrderContext.cons .unit entryEnvironment
  let guardedEnvironment := FirstOrderContext.cons .unit branchEnvironment
  Interpretation.sumCases .unit .unit _
    (ValueMeasurable.snd (leftType := .index [extent + 1]) (rightType := .sum .unit .unit)
      (ValueMeasurable.var entryEnvironment .head))
    (Interpretation.ret _ (ValueMeasurable.snd (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1])
      (ValueMeasurable.var branchEnvironment (.tail (.tail (.tail (.tail .head)))))))
    (Interpretation.sumCases .unit .unit _
      (ValueMeasurable.rename (positiveTotalEvidence (extent + 1)
        (resampleEnvironment extent currentType environment) currentType).measurable
        branchEnvironment _)
      (Interpretation.ret _ (ValueMeasurable.fst (leftType := .index [extent + 1])
        (rightType := .sum .unit .unit) (ValueMeasurable.var guardedEnvironment (.tail (.tail .head)))))
      ((Interpretation.ret _ (ValueMeasurable.fst (leftType := .index [extent + 1])
          (rightType := .sum .unit .unit)
          (ValueMeasurable.var guardedEnvironment (.tail (.tail .head))))).bind
        ((ancestorDrawInterpretation (extent + 1)
          (resampleEnvironment extent currentType environment) currentType).rename
          (FirstOrderContext.cons (.index [extent + 1]) guardedEnvironment) _)))

/-- The parents' interpretation. -/
noncomputable def parentsInterpretation :
    Interpretation (parentsEnvironment extent currentType environment)
      (.tensor [extent + 1] (.index [extent + 1])) (parentsProgram extent) :=
  ⟨Meaning.vmap (parentEntryType extent) (parentEntries extent)
      (parentEntriesEvidence extent currentType environment).measurable
      (parentLaneInterpretation extent currentType environment).meaning,
    Derivation.vmap (parentEntryType extent)
      (parentEntriesEvidence extent currentType environment).measurable
      (parentLaneInterpretation extent currentType environment).derivation⟩

/-- Conditional resampling's interpretation. -/
noncomputable def resampleMarkedInterpretation :
    Interpretation (resampleEnvironment extent currentType environment)
      (markedType extent currentType) (resampleMarked extent) :=
  (Interpretation.ret _ (ValueMeasurable.fst (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1])
      (ValueMeasurable.var (resampleEnvironment extent currentType environment) .head))).bind
    ((uniformLaneInterpretation (extent + 1) (resampleEnvironment extent currentType environment)
        currentType).bind
      ((parentsInterpretation extent currentType environment).bind
        (Interpretation.ret _ (ValueMeasurable.pair
          (ValueMeasurable.rename (gatherEvidence (extent + 1)
            (resampleEnvironment extent currentType environment) currentType).measurable
            (FirstOrderContext.cons (.tensor [extent + 1] (.index [extent + 1]))
              (parentsEnvironment extent currentType environment)) _)
          (ValueMeasurable.var _ (.tail .head))))))

/-- A child's parent entry holds the child, and `inl` exactly at the marked
child. -/
theorem parentEntries_eval {pure : Pure (parentEntries (context := context) (current := current)
      extent)}
    (environmentValue : Env base (.index [extent + 1] :: populationTy (extent + 1) current ::
      markedTy extent current :: context))
    (index : Shape.Index [extent + 1]) :
    (parentEntries extent).eval base pure environmentValue index =
      (index, if index = environmentValue.1 then Sum.inl () else Sum.inr ()) := by
  obtain ⟨child, population, marked, input⟩ := environmentValue
  simp only [parentEntries, Phrase.eval, Var.get]
  by_cases same : index = child
  · (simp [same, (Shape.indexEqual_iff (shape := [extent + 1])).mpr rfl]) <;> rfl
  · have differ : Shape.indexEqual [extent + 1] index child = false :=
      Bool.eq_false_iff.mpr fun equal => same (Shape.indexEqual_iff.mp equal)
    (simp [same, differ]) <;> rfl

variable (index child : Shape.Index [extent + 1])
  (population : (populationTy (extent + 1) current).denote base)
  (marked : (markedTy extent current).denote base) (input : Env base context)

/-- The marked child's parent is the marked lane. -/
theorem parentLane_marked :
    ⟦parentLaneInterpretation extent currentType environment⟧
        ((index, Sum.inl ()), child, population, marked, input) =
      Measure.dirac _ marked.2 :=
  rfl

/-- The guard beneath a child's entry reads the population. -/
theorem parentGuard_read (entry : (parentEntryTy extent).denote base) (mark : Unit) :
    Renaming.eval base (Renaming.comp (Renaming.weaken (.index [extent + 1]))
        (Renaming.comp (Renaming.weaken (parentEntryTy extent)) (Renaming.weaken .unit)))
      ((mark, entry, child, population, marked, input) :
        Env base (.unit :: parentEntryTy extent :: .index [extent + 1] ::
          populationTy (extent + 1) current :: markedTy extent current :: context)) =
      ((population, marked, input) : Env base (populationTy (extent + 1) current ::
        markedTy extent current :: context)) := by
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail inner => cases inner <;> rfl

/-- At zero total weight a child's parent is the child. -/
theorem parentLane_zero (zero : totalWeight (churchLanes (extent + 1)) population = NNReal.zero) :
    ⟦parentLaneInterpretation extent currentType environment⟧
        ((index, Sum.inr ()), child, population, marked, input) =
      Measure.dirac _ index := by
  change Sum.elim _ _ (Sum.elim (fun value => Sum.inl (value, _))
    (fun value => Sum.inr (value, _)) _) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [parentGuard_read, positiveTotal_eval_zero (extent + 1) _ population _ zero]
  rfl

/-- At positive total weight a child's parent is the categorical draw. -/
theorem parentLane_positive
    (positive : totalWeight (churchLanes (extent + 1)) population ≠ NNReal.zero) :
    ⟦parentLaneInterpretation extent currentType environment⟧
        ((index, Sum.inr ()), child, population, marked, input) =
      ⟦ancestorDrawInterpretation (extent + 1) (resampleEnvironment extent currentType environment)
        currentType⟧ (index, population, marked, input) := by
  change Sum.elim _ _ (Sum.elim (fun value => Sum.inl (value, _))
    (fun value => Sum.inr (value, _)) _) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [parentGuard_read, positiveTotal_eval_positive (extent + 1) _ population _ positive]
  refine (Meaning.ret_bind_apply (context := .unit :: .unit :: parentEntryTy extent ::
    .index [extent + 1] :: populationTy (extent + 1) current :: markedTy extent current ::
    context) _ ?_ _ _).trans ?_
  · exact ValueMeasurable.fst (leftType := .index [extent + 1]) (rightType := .sum .unit .unit)
      (ValueMeasurable.var _ (.tail (.tail .head)))
  change ⟦(ancestorDrawInterpretation (extent + 1) _ currentType).rename _ _⟧ _ = _
  rw [Interpretation.rename_apply]
  refine congrArg _ ?_
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail inner => cases inner with
    | head => rfl
    | tail inner => cases inner <;> rfl

/-- The Church parents, read on `Fin` lanes, are Problib's conditional
ancestors of the marked child. -/
theorem parents_fin (draws : Fin (extent + 1) → current.denote base × NNReal)
    (lane mark : Fin (extent + 1)) (input : Env base context) :
    (⟦parentsInterpretation extent currentType environment⟧
        ((mark, ()), (markedChurch extent (draws, lane)).1, markedChurch extent (draws, lane), input)).map
        (fun parents position => (parents (position, ())).1)
        (Space.pi_measurable fun position => MeasurableMap.comp
          (discrete_measurable fun parent : Shape.Index [extent + 1] => parent.1)
          (Space.coordinate_measurable
            (fun _ : Shape.Index [extent + 1] => Space.discrete (Shape.Index [extent + 1]))
            (position, ()))) =
      conditionalAncestors (Lanes.fin (extent + 1)) extent currentType.space mark (draws, lane) := by
  refine (vmap_fin_map_apply extent (parentEntryType extent) (parentEntries extent)
    (parentEntriesEvidence extent currentType environment).measurable
    (parentLaneInterpretation extent currentType environment).meaning
    (fun parent : Shape.Index [extent + 1] => parent.1) (discrete_measurable _) _).trans ?_
  unfold conditionalAncestors
  refine Kernel.finProduct_congr_at _ _ _ _ _ _ _ fun position => ?_
  rw [Kernel.map_apply, Kernel.precomp_apply, parentEntries_eval extent]
  unfold Kernel.pinLane
  by_cases same : position = mark
  · subst same
    rw [ite_eq_left rfl, ite_eq_left rfl, Kernel.deterministic_apply]
    refine (congrArg (fun measure => Measure.map measure _ _)
      (parentLane_marked extent currentType environment _ _ _ _ _)).trans ?_
    rw [Measure.map_dirac]
    rfl
    exact Space.second_measurable _ _
  · have apart : ¬((position, ()) : Shape.Index [extent + 1]) = (mark, ()) :=
      fun equal => same (congrArg Prod.fst equal)
    rw [ite_eq_right same, Kernel.precomp_apply]
    split
    · exact absurd ‹_› apart
    have total : totalWeight (churchLanes (extent + 1)) (markedChurch extent (draws, lane)).1 =
        totalWeight (Lanes.fin (extent + 1)) draws :=
      totalWeight_fin (extent + 1) _
    by_cases zero : totalWeight (Lanes.fin (extent + 1)) draws = NNReal.zero
    · refine (congrArg (fun measure => Measure.map measure _ _)
        (parentLane_zero extent currentType environment _ _ _ _ _ (total.trans zero))).trans ?_
      refine (Measure.map_dirac (source := Space.discrete (Shape.Index [extent + 1])) _ _ _).trans ?_
      unfold ancestorLane
      rw [Kernel.piecewise_apply_of_mem (fun draws : Fin (extent + 1) → current.denote base × NNReal =>
        zeroTotal (Lanes.fin (extent + 1)) draws) _ _ _ draws ((zeroTotal_iff _ _).mpr zero),
        Kernel.const_apply, zeroParents_fin]
    · refine (congrArg (fun measure => Measure.map measure _ _)
        (parentLane_positive extent currentType environment _ _ _ _ _
          (fun equal => zero (total.symm.trans equal)))).trans ?_
      refine (congrArg (fun measure => Measure.map measure _ _)
        (ancestorDraw_apply (extent + 1) (resampleEnvironment extent currentType environment)
          currentType _ _ _ (fun equal => zero (total.symm.trans equal)))).trans ?_
      refine (categorical_fin (extent + 1) _).trans ?_
      rw [ancestorLane_positive _ _ _ _ _ zero]
      rfl
    exact Space.first_measurable _ _

/-- A move of marked populations, read at one environment on `Fin` lanes. -/
noncomputable def finMarked (environment : FirstOrderContext context) {δ ε : Type}
    {space : Space δ} {result : Space ε}
    (kernel : Kernel (Space.product (markedSpace (Shape.Index [extent + 1]) space)
      environment.space) (markedSpace (Shape.Index [extent + 1]) result))
    (input : Env base context) :
    Kernel (markedSpace (Fin (extent + 1)) space) (markedSpace (Fin (extent + 1)) result) :=
  (kernel.precomp (fun marked => (markedChurch extent marked, input))
    (Space.pair_measurable (markedChurch_measurable extent _)
      (MeasurableMap.constant _ _ input))).map (markedFin extent) (markedFin_measurable extent _)

/-- On `Fin` lanes, conditional resampling is Problib's `resampleMove`. -/
theorem resampleMarked_fin (input : Env base context) :
    finMarked extent environment
        ⟦resampleMarkedInterpretation extent currentType environment⟧ input =
      Problib.Inference.resampleMove (Lanes.fin (extent + 1)) extent currentType.space := by
  apply Kernel.ext
  rintro ⟨draws, lane⟩
  rw [finMarked, Kernel.map_apply, Kernel.precomp_apply]
  refine (congrArg (fun measure => Measure.map measure _ (markedFin_measurable extent _))
    ((Meaning.ret_bind_apply (context := markedTy extent current :: context)
      _ ?_ _ _).trans (Meaning.bind_apply (context := populationTy (extent + 1) current ::
        markedTy extent current :: context) _ _ _))).trans ?_
  · exact ValueMeasurable.fst (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head)
  rw [uniformLane_apply]
  refine (congrArg (fun measure => Measure.map measure _ (markedFin_measurable extent _))
    ((Measure.smul_bind _ _ _).trans (congrArg (Measure.smul _) (listSum_bind _ _)))).trans ?_
  unfold Problib.Inference.resampleMove
  rw [weightedSum_share_apply, Measure.map_smul, map_listSum, churchLanes_share, List.map_map]
  refine congrArg (Measure.smul _) (congrArg Measure.listSum ?_)
  rw [churchList_fin]
  refine List.map_map.trans (List.map_map.trans (List.map_congr_left fun child _ => ?_))
  show ((Measure.dirac _ (child, ())).bind _).map _ _ = _
  rw [Measure.dirac_bind, Kernel.precomp_apply, Interpretation.bind_ret_apply]
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  unfold childMove
  rw [Kernel.map_apply, Kernel.attach_apply]
  refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
  rw [← parents_fin extent currentType environment draws lane child input]
  refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
  refine Measure.map_congr_function _ _ _ (funext fun parents => ?_)
  refine Prod.ext (funext fun position => Prod.ext rfl ?_) rfl
  refine (?_ : _ = meanWeight (churchLanes (extent + 1)) (markedChurch extent (draws, lane)).1).trans
    (meanWeight_fin (extent + 1) _)
  simp only [markedFin, tableFin, reindex, laneIndex, Phrase.eval]
  rw [Phrase.eval_rename]
  simp only [JDen.comap, gatherValue, Phrase.eval]
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  refine (congrArg (Phrase.eval base (meanWeightValue (extent + 1)) _) ?_).trans
    (meanWeight_eval (extent + 1) (context := markedTy extent current :: context)
      _ _ (markedChurch extent (draws, lane), input))
  rw [Renaming.eval_lift, Renaming.eval_weaken]
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail inner => cases inner <;> rfl
  all_goals first
    | exact Space.pair_measurable
        (markedChurch_measurable extent (Space.product currentType.space weightSpace))
        (MeasurableMap.constant _ environment.space
          input)
    | exact ValueMeasurable.pair (ValueMeasurable.rename (gatherEvidence (extent + 1)
        (resampleEnvironment extent currentType environment) currentType).measurable _ _)
        (ValueMeasurable.var _ (.tail .head))

/-! #### Unconditional resampling on `Fin` lanes -/

/-- Reading ancestor tables on `Fin` lanes: both the children and their parents
are relabeled. -/
theorem ancestorsFin_measurable :
    MeasurableMap (ancestorSpace (Shape.Index [extent + 1]) (Shape.Index [extent + 1]))
      (ancestorSpace (Fin (extent + 1)) (Fin (extent + 1)))
      (fun parents lane => (parents ((lane, ()) : Shape.Index [extent + 1])).1) :=
  Space.pi_measurable fun lane => MeasurableMap.comp
    (discrete_measurable fun parent : Shape.Index [extent + 1] => parent.1)
    (Space.coordinate_measurable
      (fun _ : Shape.Index [extent + 1] => Space.discrete (Shape.Index [extent + 1])) (lane, ()))

/-- At zero total weight, the Church ancestors and Problib's multinomial
ancestors both keep every child's own lane as its parent. The Church guard
returns the identity table (`ancestors_zero`), and Problib's zero-weight
parents are the identity on `Fin` lanes (`zeroParents_fin`). Only the refresh
of `particleGibbs` draws a uniform lane at zero total weight. -/
theorem resample_zero_keeps (input : Env base context)
    (draws : Fin (extent + 1) → current.denote base × NNReal)
    (zero : totalWeight (Lanes.fin (extent + 1)) draws = NNReal.zero) :
    (ancestorKernel (extent + 1) environment currentType input (churchTable draws)).map
        (fun parents lane => (parents ((lane, ()) : Shape.Index [extent + 1])).1)
        (ancestorsFin_measurable extent) =
      Measure.dirac (ancestorSpace (Fin (extent + 1)) (Fin (extent + 1))) (fun lane => lane) ∧
    multinomialAncestors (Lanes.fin (extent + 1)) (extent + 1) currentType.space draws =
      Measure.dirac (ancestorSpace (Fin (extent + 1)) (Fin (extent + 1))) (fun lane => lane) := by
  refine ⟨?_, ?_⟩
  · rw [ancestors_zero (extent + 1) environment currentType input _
      ((totalWeight_fin (extent + 1) (churchTable draws)).trans zero), Measure.map_dirac]
  · rw [multinomial_zero_weight _ _ draws zero]
    exact congrArg _ (funext fun lane => zeroParents_fin (extent + 1) lane)

/-- The Church ancestors, read on `Fin` lanes, are Problib's multinomial
ancestors. At zero total weight both keep every parent
(`resample_zero_keeps`). At positive total weight every child draws its
parent independently from the categorical law of the weights. -/
theorem ancestors_fin (input : Env base context)
    (draws : Fin (extent + 1) → current.denote base × NNReal) :
    (ancestorKernel (extent + 1) environment currentType input (churchTable draws)).map
        (fun parents lane => (parents ((lane, ()) : Shape.Index [extent + 1])).1)
        (ancestorsFin_measurable extent) =
      multinomialAncestors (Lanes.fin (extent + 1)) (extent + 1) currentType.space draws := by
  by_cases zero : totalWeight (Lanes.fin (extent + 1)) draws = NNReal.zero
  · have keeps := resample_zero_keeps extent currentType environment input draws zero
    exact keeps.1.trans keeps.2.symm
  have positive : totalWeight (churchLanes (extent + 1)) (churchTable draws) ≠ NNReal.zero :=
    fun equal => zero ((totalWeight_fin (extent + 1) (churchTable draws)).symm.trans equal)
  refine (congrArg (fun measure => Measure.map measure _ (ancestorsFin_measurable extent))
    ((sectionAt_apply _ input (churchTable draws)).trans
      (Meaning.sumCases_apply .unit .unit (positiveTotalValue (extent + 1))
        (positiveTotalEvidence (extent + 1) environment currentType).measurable _ _
        (churchTable draws, input)))).trans ?_
  rw [positiveTotal_eval_positive (extent + 1) _ (churchTable draws) input positive]
  refine (vmap_fin_map_apply extent (.index [extent + 1]) (result := FirstOrder.index [extent + 1])
    (.tabulate (.var .head))
    (index_tensor_measurable (environment := FirstOrderContext.cons .unit
      (FirstOrderContext.cons (populationType (extent + 1) currentType) environment))
      (extent + 1))
    _ (fun parent : Shape.Index [extent + 1] => parent.1) (discrete_measurable _) _).trans ?_
  refine Kernel.finProduct_congr_at _ _ _ _ _ _ _ fun lane => ?_
  rw [Kernel.map_apply, Kernel.precomp_apply, ancestorLane_positive _ _ _ _ _ zero]
  refine (congrArg (fun measure => Measure.map measure
      (fun parent : Shape.Index [extent + 1] => parent.1) (discrete_measurable _))
    ((congrArg (fun environmentValue =>
        ⟦ancestorDrawInterpretation (extent + 1) environment currentType⟧ environmentValue)
      ((Renaming.eval_lift base (bound := .index [extent + 1])
        (Renaming.weaken (context := populationTy (extent + 1) current :: context) .unit)
        ((lane, ()) : Shape.Index [extent + 1]) ((), churchTable draws, input)).trans
        (congrArg _ (Renaming.eval_weaken base
          (context := populationTy (extent + 1) current :: context) (bound := .unit) ()
          (churchTable draws, input))))).trans
      (ancestorDraw_apply (extent + 1) environment currentType input (churchTable draws)
        (lane, ()) positive))).trans ?_
  exact categorical_fin (extent + 1) _

/-- On `Fin` lanes, Church resampling is Problib's `resample` at the
multinomial ancestors: the forward step `conditionalResample` pairs with. -/
theorem resample_fin (input : Env base context) :
    finStep (sectionAt ⟦resampleInterpretation (extent + 1) environment currentType⟧ input) =
      Problib.Inference.resample (Lanes.fin (extent + 1))
        (multinomialAncestors (Lanes.fin (extent + 1)) (extent + 1) currentType.space)
        (multinomialFinite (Lanes.fin (extent + 1)) (extent + 1) currentType.space) := by
  apply Kernel.ext
  intro draws
  rw [finStep_apply, resample_apply_church, Problib.Inference.resample_apply,
    Problib.Inference.resample_apply,
    ← ancestors_fin extent currentType environment input draws, finPopulation, Measure.map_comp]
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  refine Measure.map_congr_function _ _ _ (funext fun parents => funext fun lane => ?_)
  exact Prod.ext rfl (meanWeight_fin (extent + 1) (churchTable draws))

end Resample

/-! ### Moves of marked populations -/

section After

variable (extent : Nat) {context : Ctx} {environment : FirstOrderContext context} {current : Ty}
  {currentType : FirstOrder current}

/-- A conditional program read on `Fin` lanes is s-finite. -/
noncomputable def finConditionalFinite (environment : FirstOrderContext context) {γ : Type}
    {space : Space γ}
    {kernel : Kernel (Space.product space environment.space)
      (markedSpace (Shape.Index [extent + 1]) space)}
    (finite : Kernel.IsSFinite kernel) (input : Env base context) :
    Kernel.IsSFinite (finConditional extent environment kernel input) :=
  (sectionAtFinite finite input).map _ (markedFin_measurable extent _)

/-- A conditional probability program read on `Fin` lanes is Markov. -/
theorem finConditional_markov {program : Code (current :: context) .prob (markedTy extent current)}
    (meaning : Interpretation (FirstOrderContext.cons currentType environment)
      (markedType extent currentType) program) (input : Env base context)
    (value : current.denote base) :
    Measure.IsProbability (finConditional extent environment ⟦meaning⟧ input value) := by
  rw [finConditional, Kernel.map_apply, sectionAt_apply]
  exact (meaning.probability (value, input)).map _ _
  exact markedFin_measurable extent _

/-- Move the marked population a conditional program draws. -/
def conditionalAfter
    (move : Code (markedTy extent current :: context) .prob (markedTy extent current))
    (conditional : Code (current :: context) .prob (markedTy extent current)) :
    Code (current :: context) .prob (markedTy extent current) :=
  .bind conditional (move.rename (Renaming.lift (Renaming.weaken current)))

/-- The moved conditional program's interpretation. -/
noncomputable def conditionalAfterInterpretation (environment : FirstOrderContext context)
    (currentType : FirstOrder current)
    {move : Code (markedTy extent current :: context) .prob (markedTy extent current)}
    (moveMeaning : Interpretation (FirstOrderContext.cons (markedType extent currentType)
      environment) (markedType extent currentType) move)
    {conditional : Code (current :: context) .prob (markedTy extent current)}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional) :
    Interpretation (FirstOrderContext.cons currentType
        environment)
      (markedType extent currentType) (conditionalAfter extent move conditional) :=
  meaning.bind (moveMeaning.rename _ (Renaming.lift (Renaming.weaken current)))

/-- On `Fin` lanes, the moved program is the conditional law composed with the
move. -/
theorem conditionalAfter_fin
    {move : Code (markedTy extent current :: context) .prob (markedTy extent current)}
    (moveMeaning : Interpretation (FirstOrderContext.cons (markedType extent currentType)
      environment) (markedType extent currentType) move)
    {conditional : Code (current :: context) .prob (markedTy extent current)}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional)
    (input : Env base (context)) :
    finConditional extent environment
        ⟦conditionalAfterInterpretation extent environment currentType moveMeaning meaning⟧ input =
      (finConditional extent environment ⟦meaning⟧
        input).comp (finMarked extent environment
          ⟦moveMeaning⟧ input) := by
  apply Kernel.ext
  intro value
  rw [finConditional, Kernel.map_apply, sectionAt_apply, Kernel.comp_apply, finConditional,
    Kernel.map_apply, sectionAt_apply]
  refine (congrArg (fun measure => Measure.map measure _ _)
    (Meaning.bind_apply meaning.meaning _ (value, input))).trans ?_
  refine (Measure.map_bind _ _ _ _).trans ?_
  refine Eq.trans ?_ (Measure.bind_map _ _ _ _).symm
  refine congrArg _ (Kernel.ext fun marked => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply, Kernel.precomp_apply, finMarked, Kernel.map_apply,
    Kernel.precomp_apply]
  change Measure.map (⟦moveMeaning.rename _ _⟧ _) _ _ = _
  rw [Interpretation.rename_apply, Renaming.eval_lift, Renaming.eval_weaken]
  rfl
  all_goals first
    | exact markedFin_measurable extent _
    | exact Space.pair_measurable (markedChurch_measurable extent _)
        (MeasurableMap.constant _ _ input)

end After

/-! ### Conditional requests -/

section Requests

variable {α : Type} {context : Ctx} (extent : Nat)

/-- A conditional program: at a value of the current type, a marked population
of that type. -/
abbrev ConditionalProgram (context : Ctx) (current : Ty) : Type :=
  Code (current :: context) .prob (markedTy extent current)

/-- A conditional kernel at every parameter: at a value, a marked population on
`Fin` lanes. -/
abbrev ConditionalFamily (α : Type) {current : Ty} (currentType : FirstOrder current) : Type :=
  α → Kernel currentType.space (markedSpace (Fin (extent + 1)) currentType.space)

/-- A conditional step's lift at every parameter. -/
abbrev LiftFamily (α : Type) {current next : Ty} (currentType : FirstOrder current)
    (nextType : FirstOrder next) : Type :=
  α → (conditional : Kernel currentType.space (markedSpace (Fin (extent + 1)) currentType.space)) →
    Kernel.IsSFinite conditional → Kernel nextType.space (markedSpace (Fin (extent + 1)) nextType.space)

variable (source : Space α) (environment : FirstOrderContext context) {current next : Ty}
  (currentType : FirstOrder current) (nextType : FirstOrder next) (encode : α → Env base context)

/-- Conditional kernels delivered as conditional programs: at every parameter,
the program read on `Fin` lanes, with the lanes named, is the requested kernel. -/
@[implicit_reducible] def churchConditionalFamily : Interface (ConditionalFamily extent α currentType) where
  Exhibit := ConditionalProgram extent context current
  realizes program conditional :=
    ∃ meaning : Interpretation (FirstOrderContext.cons currentType
        environment) (markedType extent currentType)
        program,
      ∀ parameter, finConditional extent environment
        ⟦meaning⟧ (encode parameter) = conditional parameter

/-- Conditional steps delivered as transformers of conditional programs: the
transformed program, read on `Fin` lanes, is the lift of the program's reading,
under every certificate that the reading is s-finite. -/
def churchConditionalMoveFamily : Interface (LiftFamily extent α currentType nextType) where
  Exhibit := ConditionalProgram extent context current → ConditionalProgram extent context next
  realizes transform lift :=
    ∀ (program : ConditionalProgram extent context current)
      (meaning : Interpretation (FirstOrderContext.cons currentType
        environment) (markedType extent currentType)
        program),
      ∃ moved : Interpretation (FirstOrderContext.cons nextType
          environment) (markedType extent nextType)
          (transform program),
        ∀ parameter finite, finConditional extent
            environment ⟦moved⟧
            (encode parameter) =
          lift parameter (finConditional extent
            environment ⟦meaning⟧
            (encode parameter)) finite

/-- A conditional law for the target, paired with a forward population: some
population family that `forward` reads holds, and at every parameter the kernel
disintegrates the extended target of that population, read on `Fin` lanes.
`forward` is the denotation of a forward population program, so the
conditional law is tied to the forward run that reads the same population. -/
@[implicit_reducible] def conditionalRequest
    (forward : Kernel source (populationType (extent + 1) currentType).space → Prop)
    (delivery : Interface (ConditionalFamily extent α currentType)) :
    Request (Kernel source currentType.space) :=
  request delivery fun target conditional => ∃ population, forward population ∧
    ∀ parameter, ConditionalLaw (Lanes.fin (extent + 1)) (finPopulation (population parameter))
      (target parameter) (conditional parameter)

/-- A conditional move from one target to the next, paired with a forward step:
some step family that `forward` reads holds, and at every parameter the lift
carries s-finite kernels to s-finite kernels and is the lift of that step, read
on `Fin` lanes, as a conditional step between the targets. -/
def conditionalMoveRequest
    (forward : (α → Kernel (populationType (extent + 1) currentType).space
      (populationType (extent + 1) nextType).space) → Prop)
    (delivery : Interface (LiftFamily extent α currentType nextType)) :
    Request (Kernel source currentType.space × Kernel source nextType.space) :=
  request delivery fun targets lift => ∃ step, forward step ∧ ∀ parameter,
    Nonempty (∀ conditional finite, Kernel.IsSFinite (lift parameter conditional finite)) ∧
      ConditionalStep (Lanes.fin (extent + 1)) (Lanes.fin (extent + 1))
        (targets.1 parameter) (targets.2 parameter) (finStep (step parameter)) (lift parameter)

variable (measurable : MeasurableMap source environment.space encode)
  {encoding : Encoding source environment}

/-- A conditional law for a target program, paired with the forward population
program `forward`, delivered as a conditional program. -/
abbrev ChurchConditionalAnswer (forward : context ⊢ Prob (populationTy (extent + 1) current))
    (target : context ⊢ Measure current) :=
  Answer (churchLawSubject context .sfin current)
    ((conditionalRequest extent source currentType
      (fun population => ∃ law,
        Sem (churchLawSubject context .prob (populationTy (extent + 1) current)) forward law ∧
          familyView source environment (populationType (extent + 1) currentType) encode
            measurable law = population)
      (churchConditionalFamily extent environment currentType encode)).pullback
      (familyView source environment currentType encode measurable))
    target

/-- A conditional move between two target programs, paired with the forward
population step `forward`, delivered as a transformer of conditional programs. -/
abbrev ConditionalMoveAnswer
    (forward : (context, populationTy (extent + 1) current) ⊢ Prob (populationTy (extent + 1) next))
    (first : context ⊢ Measure current) (second : context ⊢ Measure next) :=
  Answer ((churchLawSubject context .sfin current).product (churchLawSubject context .sfin next))
    ((conditionalMoveRequest extent source currentType nextType
      ((churchPopulationStepFamily environment currentType nextType encode (extent + 1)).realizes
        forward)
      (churchConditionalMoveFamily extent environment currentType nextType encode)).pullback
      fun laws => (familyView source environment currentType encode measurable laws.1,
        familyView source environment nextType encode measurable laws.2))
    (first, second)

/-- The class form of `ChurchConditionalAnswer`. -/
abbrev Encoded.ChurchConditionalAnswer
    (forward : context ⊢ Prob (populationTy (extent + 1) current))
    (target : context ⊢ Measure current)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ChurchConditionalAnswer extent source environment currentType encoding.encode
    encoding.measurable forward target

/-- The class form of `ConditionalMoveAnswer`. -/
abbrev Encoded.ConditionalMoveAnswer
    (forward : (context, populationTy (extent + 1) current) ⊢ Prob (populationTy (extent + 1) next))
    (first : context ⊢ Measure current) (second : context ⊢ Measure next)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ConditionalMoveAnswer extent source environment currentType nextType
    encoding.encode encoding.measurable forward first second

end Requests

section Compose

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {extent : Nat} {current middle next : Ty} {currentType : FirstOrder current}
  {middleType : FirstOrder middle} {nextType : FirstOrder next}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- Conditional moves compose: transform by the first move, then by the second.
The forward steps compose as `thenProgram`, as `MoveAnswer.andThen` composes
them, and their readings on `Fin` lanes compose (`finStep_comp`).
`conditional_step_comp` is the whole contract. -/
@[macro_inline] def ConditionalMoveAnswer.andThen {first : context ⊢ Measure current}
    {between : context ⊢ Measure middle} {last : context ⊢ Measure next}
    {step : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) middle)}
    {restStep : (context, populationTy (extent + 1) middle) ⊢
      Prob (populationTy (extent + 1) next)}
    (move : Encoded.ConditionalMoveAnswer extent source environment currentType middleType step
      first between encoding)
    (rest : Encoded.ConditionalMoveAnswer extent source environment middleType nextType restStep
      between last encoding) :
    Encoded.ConditionalMoveAnswer extent source environment currentType nextType
      (thenProgram step restStep) first last encoding where
  exhibit := fun program => rest.exhibit (move.exhibit program)
  ledger := move.ledger.append rest.ledger
  holds := by
    obtain ⟨⟨firstLaw, betweenLaw⟩, lift, ⟨firstDenotes, betweenDenotes⟩,
      ⟨stepKernel, ⟨stepMeaning, stepLaw⟩, steps⟩, realizes⟩ := move.holds
    obtain ⟨⟨betweenLaw', lastLaw⟩, restLift, ⟨betweenDenotes', lastDenotes⟩,
      ⟨restKernel, ⟨restMeaning, restLaw⟩, restSteps⟩, restRealizes⟩ := rest.holds
    have same : betweenLaw = betweenLaw' :=
      (churchLawSubject context .sfin middle).functional betweenDenotes betweenDenotes'
    subst same
    have liftFinite : ∀ parameter conditional finite,
        Kernel.IsSFinite (lift parameter conditional finite) :=
      fun parameter => Classical.choice (steps parameter).1
    let composed := thenInterpretation environment (populationType (extent + 1) currentType)
      stepMeaning restMeaning
    refine ⟨(firstLaw, lastLaw), fun parameter conditional finite =>
        restLift parameter (lift parameter conditional finite) (liftFinite parameter conditional finite),
      ⟨firstDenotes, lastDenotes⟩,
      ⟨fun parameter => sectionAt ⟦composed⟧ (encoding.encode parameter), ⟨composed, fun _ => rfl⟩,
        fun parameter => ⟨?_, ?_⟩⟩, ?_⟩
    · exact ⟨fun conditional finite => Classical.choice (restSteps parameter).1 _ _⟩
    · dsimp only [composed]
      rw [then_apply, stepLaw, restLaw, finStep_comp]
      exact conditional_step_comp (steps parameter).2 (liftFinite parameter)
        (restSteps parameter).2
    · intro program meaning
      obtain ⟨moved, movedLaw⟩ := realizes program meaning
      obtain ⟨last, lastLaw⟩ := restRealizes _ moved
      refine ⟨last, fun parameter finite => ?_⟩
      have carried := lastLaw parameter
      rw [movedLaw parameter finite] at carried
      exact carried _

/-- `csmc`: the initial conditional program, transformed by the composed
conditional move. Its reading on `Fin` lanes is a conditional law for the model
because the move's lift carries the initial law there. Its forward program is
the initial forward population, then the composed forward step:
`.bind (replicateProgram (extent + 1) sampler) moves` when the seed is
`conditionalImportance` and the moves pair `smc`'s, which is `smc`'s exhibit. -/
@[macro_inline] def csmc {first : context ⊢ Measure current} {model : context ⊢ Measure next}
    {initialForward : context ⊢ Prob (populationTy (extent + 1) current)}
    {movesForward : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) next)}
    (forwardMeaning : Nonempty (Interpretation environment
      (populationType (extent + 1) currentType) initialForward))
    (initial : Encoded.ChurchConditionalAnswer extent source environment currentType
      initialForward first encoding)
    (moves : Encoded.ConditionalMoveAnswer extent source environment currentType nextType
      movesForward first model encoding) :
    Encoded.ChurchConditionalAnswer extent source environment nextType
      (.bind initialForward movesForward) model encoding where
  exhibit := moves.exhibit initial.exhibit
  ledger := initial.ledger.append moves.ledger
  holds := by
    obtain ⟨forwardMeaning⟩ := forwardMeaning
    obtain ⟨firstLaw, conditional, firstDenotes,
      ⟨population, ⟨forwardFamily, forwardDenotes, forwardView⟩, laws⟩, ⟨meaning, realized⟩⟩ :=
      initial.holds
    obtain ⟨⟨firstLaw', modelLaw⟩, lift, ⟨firstDenotes', modelDenotes⟩,
      ⟨step, ⟨stepMeaning, stepLaw⟩, steps⟩, realizes⟩ := moves.holds
    have same : firstLaw = firstLaw' :=
      (churchLawSubject context .sfin current).functional firstDenotes firstDenotes'
    have forwardLaw : ⟦forwardMeaning⟧.precomp encoding.encode encoding.measurable = population :=
      (sem_familyView forwardDenotes forwardMeaning).symm.trans forwardView
    subst same
    have read : conditional = fun parameter => finConditional extent
        environment ⟦meaning⟧
        (encoding.encode parameter) :=
      funext fun parameter => (realized parameter).symm
    subst read
    subst forwardLaw
    obtain ⟨moved, movedLaw⟩ := realizes initial.exhibit meaning
    refine ⟨modelLaw, fun parameter => finConditional extent
        environment ⟦moved⟧
        (encoding.encode parameter),
      modelDenotes,
      ⟨⟦forwardMeaning.bind stepMeaning⟧.precomp encoding.encode encoding.measurable,
        lawFamilyDenotation source environment (populationType (extent + 1) nextType)
          encoding.encode encoding.measurable (forwardMeaning.bind stepMeaning),
        fun parameter => ?_⟩, ⟨moved, fun _ => rfl⟩⟩
    have finite := finConditionalFinite extent
      environment meaning.meaning.sfinite
      (encoding.encode parameter)
    have bound : (⟦forwardMeaning.bind stepMeaning⟧.precomp encoding.encode
        encoding.measurable) parameter =
        (⟦forwardMeaning⟧ (encoding.encode parameter)).bind
          (sectionAt ⟦stepMeaning⟧ (encoding.encode parameter)) :=
      Meaning.bind_apply forwardMeaning.meaning stepMeaning.meaning (encoding.encode parameter)
    dsimp only
    rw [movedLaw parameter finite, bound, finPopulation_bind, stepLaw]
    exact (steps parameter).2 _ _ finite (laws parameter)

end Compose

/-! ### Paths -/

/-- The purity a measurability derivation is indexed by. -/
theorem measurable_pure {context : Ctx} {environment : FirstOrderContext context} {ty : Ty}
    {valueType : FirstOrder ty} {value : Val context ty} {pure : Pure value}
    (_ : ValueMeasurable environment valueType value pure) : Pure value :=
  pure

section Paths

variable {context : Ctx} {current next : Ty}

/-- Read a step's density, whose context is the new value then the current one,
at a path: the new value is the path's second component and the current value
its first. -/
def pathSubstitution :
    Ch.Substitution (next :: current :: context) (.product current next :: context)
  | _, .head => .snd (.var .head)
  | _, .tail .head => .fst (.var .head)
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

variable (environment : FirstOrderContext context) (currentType : FirstOrder current)
  (nextType : FirstOrder next)

theorem pathSubstitution_pure (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next) :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      Pure (pathSubstitution (context := context) boundVar)
  | _, .head => (⟨_, ValueMeasurable.snd (leftType := currentType) (rightType := nextType)
      (ValueMeasurable.var (FirstOrderContext.cons (.product currentType nextType) environment)
        .head)⟩ : ValueEvidence (FirstOrderContext.cons (.product currentType nextType) environment)
      nextType (.snd (.var .head))).pure
  | _, .tail .head => (⟨_, ValueMeasurable.fst (leftType := currentType) (rightType := nextType)
      (ValueMeasurable.var (FirstOrderContext.cons (.product currentType nextType) environment)
        .head)⟩ : ValueEvidence (FirstOrderContext.cons (.product currentType nextType) environment)
      currentType (.fst (.var .head))).pure
  | _, .tail (.tail boundVar) => (environment.lookup boundVar).total

theorem pathSubstitution_measurable :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      ValueMeasurable (FirstOrderContext.cons (.product currentType nextType) environment)
        ((FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)).lookup
          boundVar)
        (pathSubstitution boundVar)
        (pathSubstitution_pure environment currentType nextType boundVar)
  | _, .head => ValueMeasurable.snd (leftType := currentType) (rightType := nextType)
      (ValueMeasurable.var _ .head)
  | _, .tail .head => ValueMeasurable.fst (leftType := currentType) (rightType := nextType)
      (ValueMeasurable.var _ .head)
  | _, .tail (.tail boundVar) => ValueMeasurable.var _ (.tail boundVar)

/-- A step's density read at a path. -/
def pathDensity
    (density : ChurchValue (FirstOrderContext.cons nextType
      (FirstOrderContext.cons currentType environment)) .nnreal) :
    ChurchValue (FirstOrderContext.cons (.product currentType nextType) environment) .nnreal where
  value := density.value.subst pathSubstitution
  evidence := ⟨_, ValueMeasurable.subst density.evidence.measurable pathSubstitution
    (pathSubstitution_pure environment currentType nextType) (pathSubstitution_measurable environment currentType nextType)⟩

/-- The density at a path is the step's density at its components. -/
theorem pathDensity_eval
    (density : ChurchValue (FirstOrderContext.cons nextType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (path : current.denote base × next.denote base) (input : Env base context) :
    (pathDensity environment currentType nextType density).eval (path, input) =
      density.eval (path.2, path.1, input) := by
  refine (eval_subst_pure density.evidence.pure pathSubstitution (pathSubstitution_pure environment currentType nextType) _
    (path, input)).trans ?_
  refine congrArg _ ?_
  apply Env.ext
  intro ty boundVar
  simp only [Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail inner => cases inner <;> rfl

/-- Extend the path: draw the new value from the step and keep the current one.
At grade `prob` this is the path proposal; at grade `sfin` the path target's
step. -/
def pathStep {grade : Grade} (step : Code (current :: context) grade next) :
    Code (current :: context) (grade.join .prob) (.product current next) :=
  .bind step (.ret (.pair (.var (.tail .head)) (.var .head)))

/-- The path step's interpretation. -/
noncomputable def pathStepInterpretation {grade : Grade} {step : Code (current :: context) grade next}
    (stepMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType step) :
    Interpretation (FirstOrderContext.cons currentType environment)
      (.product currentType nextType) (pathStep step) :=
  stepMeaning.bind (Interpretation.ret _ (ValueMeasurable.pair
    (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)))

/-- The path step pairs the current value with the step's draw. -/
theorem pathStep_apply {grade : Grade} {step : Code (current :: context) grade next}
    (stepMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType step)
    (value : current.denote base) (input : Env base context) :
    ⟦pathStepInterpretation environment currentType nextType stepMeaning⟧ (value, input) =
      (⟦stepMeaning⟧ (value, input)).map (fun draw => (value, draw))
        (Kernel.pair_left_measurable (source := currentType.space) value) :=
  Interpretation.bind_ret_apply _ _ (ValueMeasurable.pair
    (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)) _

/-- A path program: draw from the target, then from the step, and keep both. -/
def pathProgram (target : context ⊢ Measure current)
    (step : (context, current) ⊢ Measure next) : context ⊢ Measure (current × next) :=
  .bind target (pathStep step)

/-- The path program's interpretation. -/
noncomputable def pathProgramInterpretation {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next}
    (targetMeaning : Interpretation environment currentType target)
    (stepMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType step) :
    Interpretation environment (.product currentType nextType) (pathProgram target step) :=
  targetMeaning.bind (pathStepInterpretation environment currentType nextType stepMeaning)

/-- The path program binds the target through the path step. -/
theorem pathProgram_apply {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next}
    (targetMeaning : Interpretation environment currentType target)
    (stepMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType step)
    (input : Env base context) :
    ⟦pathProgramInterpretation environment currentType nextType targetMeaning stepMeaning⟧ input =
      (⟦targetMeaning⟧ input).bind
        (sectionAt ⟦pathStepInterpretation environment currentType nextType stepMeaning⟧ input) :=
  Meaning.bind_apply _ _ input

/-- Pairing with a fixed value commutes with reweighting. -/
theorem map_pair_withDensity {γ δ : Type} {left : Space γ} {right : Space δ}
    (measure : Measure right) (value : γ) {weight : γ × δ → NNReal}
    (weightMeasurable : MeasurableMap (Space.product left right) weightSpace weight) :
    (measure.map (fun draw => (value, draw)) (Kernel.pair_left_measurable (source := left) value)).withDensity
        (fun pair => ENNReal.finite (weight pair)) =
      (measure.withDensity fun draw => ENNReal.finite (weight (value, draw))).map
        (fun draw => (value, draw)) (Kernel.pair_left_measurable (source := left) value) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  have paired : MeasurableMap right (Space.product left right) (fun draw => (value, draw)) :=
    Kernel.pair_left_measurable (source := left) value
  have weighed : ENNRealMeasurable (Space.product left right)
      (fun pair => ENNReal.finite (weight pair)) := finite_weight_measurable weightMeasurable
  rw [lintegral_withDensity _ weighed measurable, lintegral_map _ _ paired
      (ENNRealMeasurable.mul weighed measurable),
    lintegral_map _ _ paired measurable,
    lintegral_withDensity _ (fun threshold => paired (weighed threshold))
      (fun threshold => paired (measurable threshold))]

/-- A path proposal retains the current value. -/
theorem pathStep_retains {step : Code (current :: context) .prob next}
    (stepMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType step)
    (input : Env base context) :
    ProposalRetains (sectionAt ⟦pathStepInterpretation environment currentType nextType
        stepMeaning⟧ input) Prod.fst (Space.first_measurable currentType.space nextType.space) := by
  intro value
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  have paired : MeasurableMap nextType.space (Space.product currentType.space nextType.space)
      (fun draw => (value, draw)) :=
    Kernel.pair_left_measurable (source := currentType.space) value
  have kept : MeasurableMap (Space.product currentType.space nextType.space)
      (Space.product currentType.space (Space.product currentType.space nextType.space))
      (fun path => (path.1, path)) :=
    Space.pair_measurable (Space.first_measurable _ _) (MeasurableMap.identity _)
  have fixed : MeasurableMap (Space.product currentType.space nextType.space)
      (Space.product currentType.space (Space.product currentType.space nextType.space))
      (fun path => (value, path)) :=
    Kernel.pair_left_measurable (source := currentType.space) value
  refine (lintegral_map _ _ kept measurable).trans
    (Eq.trans ?_ (lintegral_map _ _ fixed measurable).symm)
  have law := pathStep_apply environment currentType nextType stepMeaning value input
  show lintegral (⟦pathStepInterpretation environment currentType nextType stepMeaning⟧
      (value, input)) _ = lintegral (⟦pathStepInterpretation environment currentType nextType
      stepMeaning⟧ (value, input)) _
  rw [law]
  exact (lintegral_map _ _ paired (integrand := fun path => function (path.1, path))
    (fun threshold => kept (measurable threshold))).trans
    (lintegral_map _ _ paired (integrand := fun path => function (value, path))
      (fun threshold => fixed (measurable threshold))).symm

/-- Path extension is SeqRN: when the step reweighs the proposal by the
density, the target, extended along the path proposal and weighed by the
density at the path, is the path program. -/
theorem path_seq_rn {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next} {proposal : (context, current) ⊢ Prob next}
    (targetMeaning : Interpretation environment currentType target)
    (stepMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType step)
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context)
    (reweighs : ∀ value, ⟦stepMeaning⟧ (value, input) =
      (⟦proposalMeaning⟧ (value, input)).withDensity
        fun draw => ENNReal.finite (density.eval (draw, value, input))) :
    SeqRN (⟦targetMeaning⟧ input)
      (⟦pathProgramInterpretation environment currentType nextType targetMeaning stepMeaning⟧
        input)
      (sectionAt ⟦pathStepInterpretation environment currentType nextType proposalMeaning⟧ input)
      (fun pair => (pathDensity environment currentType nextType density).eval (pair.2, input)) := by
  refine (seq_rn_iff_bind
    (sectionAtFinite (pathStepInterpretation environment currentType nextType
      proposalMeaning).meaning.sfinite input)
    (densityIncrement_measurable currentType (.product currentType nextType) environment
      (pathDensity environment currentType nextType density) input)).mpr ?_
  refine Eq.trans ?_ (pathProgram_apply environment currentType nextType targetMeaning
    stepMeaning input).symm
  refine congrArg _ (Kernel.ext fun value => ?_)
  refine (barycenterKernel_increment _ _ _ _ value).trans ?_
  show (⟦pathStepInterpretation environment currentType nextType proposalMeaning⟧
      (value, input)).withDensity _ =
    ⟦pathStepInterpretation environment currentType nextType stepMeaning⟧ (value, input)
  rw [pathStep_apply, pathStep_apply, reweighs value]
  refine (map_pair_withDensity _ value
    (weight := fun path => (pathDensity environment currentType nextType density).eval (path, input))
    (density_value_measurable environment (.product currentType nextType)
      (pathDensity environment currentType nextType density) input)).trans ?_
  congr 2
  funext draw
  rw [pathDensity_eval]

/-- The forward step of path extension: every lane draws the next value from
the proposal, keeps its path, and multiplies its weight by the density at the
path. `extendPath` delivers it as a move, and `conditionalExtendPath` pairs
with it. -/
def extendPathProgram (count : Nat) (proposal : (context, current) ⊢ Prob next)
    (density : Val (.product current next :: context) .nnreal) :
    (context, populationTy count current) ⊢ Prob (populationTy count (.product current next)) :=
  laneProgram count (propagateLane (pathStep proposal) density)

end Paths

/-! ### Conditional move templates -/

section Templates

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {extent : Nat} {current next : Ty} {currentType : FirstOrder current} {nextType : FirstOrder next}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- The conditional form of propagation: draw the marked population at the new
value's parent, run the propagation lane at every other lane, and pin the new
value at the marked lane. The lane program is `propagateLane`, which is
`extend`'s lane body at `importanceStepAt`'s sampler. -/
def propagateConditionalProgram (extent : Nat)
    (parent : Val (next :: context) current)
    (proposal : Code (current :: context) .prob next) (density : Val (next :: context) .nnreal)
    (conditional : ConditionalProgram extent context current) :
    ConditionalProgram extent context next :=
  conditionalThen extent parent
    (pinnedPropagate extent (propagateLane proposal density) (propagatePinned density)) conditional

/-- The conditional propagation's interpretation. -/
noncomputable def propagateConditionalInterpretation (extent : Nat)
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (nextType : FirstOrder next) {parent : Val (next :: context) current}
    {pure : Pure parent}
    (parentMeasurable : ValueMeasurable (FirstOrderContext.cons nextType
      environment) currentType parent pure)
    {proposal : Code (current :: context) .prob next}
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    {conditional : ConditionalProgram extent context current}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional) :
    Interpretation (FirstOrderContext.cons nextType
        environment) (markedType extent nextType)
      (propagateConditionalProgram extent parent proposal density.value conditional) :=
  conditionalThenInterpretation extent environment currentType nextType parentMeasurable
    (pinnedPropagateInterpretation extent currentType nextType environment
      (propagateLaneInterpretation currentType nextType environment proposalMeaning density)
      (propagatePinnedEvidence currentType nextType environment density).measurable)
    meaning

/-- On `Fin` lanes, the conditional propagation is Problib's
`propagateConditional` at the proposal's kernel and the density. -/
theorem propagateConditional_fin (extent : Nat) (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {parent : Val (next :: context) current} {pure : Pure parent}
    (parentMeasurable : ValueMeasurable (FirstOrderContext.cons nextType
      environment) currentType parent pure)
    {proposal : Code (current :: context) .prob next}
    (proposalMeaning : Interpretation (FirstOrderContext.cons currentType environment) nextType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    {conditional : ConditionalProgram extent context current}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional)
    (input : Env base context)
    (finite : Kernel.IsSFinite (finConditional extent
      environment ⟦meaning⟧ input)) :
    finConditional extent environment
        ⟦propagateConditionalInterpretation extent environment currentType nextType
          parentMeasurable proposalMeaning density meaning⟧ input =
      propagateConditional extent (sectionAt ⟦proposalMeaning⟧ input)
        (sectionAtFinite proposalMeaning.meaning.sfinite input)
        (fun pair => density.eval (pair.2, input))
        (densityIncrement_measurable currentType nextType environment density input)
        (finConditional extent environment ⟦meaning⟧
          input) finite
        (fun value => parent.eval base pure (value, input))
        (MeasurableMap.comp parentMeasurable
          (section_pair_measurable (environment := environment) nextType.space input)) := by
  refine (conditionalThen_fin extent parentMeasurable _ meaning input
    finite).trans ?_
  rw [propagate_fin]
  rfl

/-- `conditionalResample`: multinomial resampling answers `ConditionalMove`
with `resampleMarked`, a uniform child that keeps the marked lane as its parent.
The unconditional `resample` answers `Move` with `resampleProgram`. The two
are different programs: the conditional one pins a parent. The contract is
`conditional_resample`, at the forward step `resampleProgram`, which reads on
`Fin` lanes as Problib's multinomial `resample` (`resample_fin`). -/
@[macro_inline] def conditionalResample {target : context ⊢ Measure current}
    (targetMeaning : Nonempty (Interpretation environment currentType target)) :
    Encoded.ConditionalMoveAnswer extent source environment currentType currentType
      (resampleProgram (extent + 1)) target target encoding where
  exhibit := conditionalAfter extent (resampleMarked extent)
  ledger := .nil
  holds := by
    obtain ⟨meaning⟩ := targetMeaning
    refine lawPair_holds_of (HigherOrder.FirstOrderInterpretation.ofInterpretation meaning)
      (HigherOrder.FirstOrderInterpretation.ofInterpretation meaning) ?_
    rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation meaning]
    refine
      ⟨fun _ conditional _ => conditional.comp
        (Problib.Inference.resampleMove (Lanes.fin (extent + 1)) extent currentType.space),
      ⟨fun parameter => sectionAt ⟦resampleInterpretation (extent + 1) environment currentType⟧
          (encoding.encode parameter),
        ⟨resampleInterpretation (extent + 1) environment currentType, fun _ => rfl⟩,
        fun parameter => ⟨⟨fun _ finite => Kernel.IsSFinite.comp finite
          (resampleMoveFinite (Lanes.fin (extent + 1)) extent currentType.space)⟩, ?_⟩⟩, ?_⟩
    · rw [resample_fin]
      exact conditional_resample (Lanes.fin (extent + 1)) extent currentType.space _
    intro program programMeaning
    refine ⟨conditionalAfterInterpretation extent environment currentType
      (resampleMarkedInterpretation extent currentType environment) programMeaning,
      fun parameter _ => ?_⟩
    rw [conditionalAfter_fin, resampleMarked_fin]

/-- A proposal from the one point, weighed by a weight of the drawn value, is
SeqRN onto the draw weighed by the weight. -/
theorem point_seq_rn {γ : Type} {result : Space γ} (proposal : Kernel (Space.discrete Unit) result)
    {weight : γ → NNReal} (weightMeasurable : MeasurableMap result weightSpace weight) :
    SeqRN (Measure.dirac (Space.discrete Unit) ())
      ((proposal ()).withDensity fun value => ENNReal.finite (weight value)) proposal
      (fun pair => weight pair.2) := by
  intro function measurable
  rw [lintegral_withDensity _ (finite_weight_measurable weightMeasurable) measurable]
  exact lintegral_dirac (Space.discrete Unit) ()
    (Kernel.lintegral_measurable proposal
      (ENNRealMeasurable.mul (finite_weight_measurable weightMeasurable) measurable))

/-- `conditionalImportance`: the conditional form of replicated importance
draws. It propagates the empty population from the one point by the proposal,
weighing by the density, and answers the conditional request for the scored
program; the contract is `conditional_propagate` from `emptyConditional_law`.
Its lane body is `propagateLane`, which `importanceStep` replicates for the
unconditional population. Its forward program is that replication, the initial
population of `smc` at `importanceStep`, which reads on `Fin` lanes as the empty
population propagated by the proposal (`replicate_fin`). -/
@[macro_inline] def conditionalImportance {ty : Ty} {result : FirstOrder ty}
    {program : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : Nonempty (Interpretation environment result proposal))
    (programMeaning : Nonempty (Interpretation environment result program))
    (density : Encoded.ChurchDensityAnswer source environment result .sfin program
      (⟦chosen proposalMeaning⟧.precomp encoding.encode encoding.measurable) encoding) :
    Encoded.ChurchConditionalAnswer extent source environment result
      (replicateProgram (extent + 1) (importanceStep proposalMeaning programMeaning density).exhibit)
      program
      encoding where
  exhibit := propagateConditionalProgram extent .unit (proposal.rename (Renaming.weaken .unit))
    density.exhibit.value (emptyConditionalProgram extent)
  ledger := density.ledger
  holds := by
    obtain ⟨programMeaning⟩ := programMeaning
    obtain ⟨witness, ⟨_, reconstruct⟩, realizes⟩ := law_holds density programMeaning
    refine law_holds_of programMeaning ⟨fun parameter => finConditional extent
        environment
        ⟦propagateConditionalInterpretation extent environment .unit result
          (ValueMeasurable.unit _)
          ((chosen proposalMeaning).rename (FirstOrderContext.cons .unit environment)
            (Renaming.weaken .unit))
          density.exhibit (emptyConditionalInterpretation extent environment)⟧
        (encoding.encode parameter),
      ⟨⟦drawsInterpretation (extent + 1) (Interpretation.importanceStep environment result
          (chosen proposalMeaning) density.exhibit.toCodeInterpretation)⟧.precomp
          encoding.encode encoding.measurable,
        lawFamilyDenotation source environment (populationType (extent + 1) result)
          encoding.encode encoding.measurable
          (drawsInterpretation (extent + 1) (Interpretation.importanceStep environment result
            (chosen proposalMeaning) density.exhibit.toCodeInterpretation)),
        fun parameter => ?_⟩, ⟨_, fun _ => rfl⟩⟩
    have finite := finConditionalFinite extent
      environment
      (emptyConditionalInterpretation extent environment).meaning.sfinite
      (encoding.encode parameter)
    dsimp only
    rw [propagateConditional_fin (finite := finite), Kernel.precomp_apply,
      replicate_fin extent environment (chosen proposalMeaning) density.exhibit]
    have proposed : sectionAt ⟦(chosen proposalMeaning).rename (FirstOrderContext.cons .unit
        environment) (Renaming.weaken .unit)⟧ (encoding.encode parameter) () =
        ⟦chosen proposalMeaning⟧ (encoding.encode parameter) := by
      rw [sectionAt_apply, Interpretation.rename_apply, Renaming.eval_weaken]
    have target : (⟦programMeaning⟧.precomp encoding.encode encoding.measurable) parameter =
        (sectionAt ⟦(chosen proposalMeaning).rename (FirstOrderContext.cons .unit environment)
          (Renaming.weaken .unit)⟧ (encoding.encode parameter) ()).withDensity fun value =>
          ENNReal.finite (density.exhibit.eval (value, encoding.encode parameter)) := by
      rw [proposed, reconstruct parameter, Kernel.precomp_apply]
      exact congrArg _ (funext fun value => (realizes parameter value).symm)
    rw [target]
    exact (conditional_propagate extent _ _ _ _ _ _ _ _ (fun _ => rfl)
      (point_seq_rn _ (density_value_measurable environment result density.exhibit
        (encoding.encode parameter))) _ _ finite
      (by rw [emptyConditional_fin]; exact emptyConditional_law extent))

/-- `conditionalExtendPath`: the conditional form of path-retaining extension.
It propagates the marked population by the path proposal, which keeps the
current value and draws the next from the proposal, weighs by the step's
density at the path, and pins the marked lane's new value at its prefix. The
target moves from `π` to `pathProgram π step`. The lane body is
`propagateLane` at the path proposal, the same body `importanceStepAt` and
`extend` replicate for `Move`; the contract is `conditional_propagate`
with `Prod.fst` as the parent. The forward step is `extendPathProgram`, which
reads on `Fin` lanes as Problib's `propagate` (`propagateLanes_fin`). -/
@[macro_inline] def conditionalExtendPath {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next} {proposal : (context, current) ⊢ Prob next}
    (targetMeaning : Nonempty (Interpretation environment currentType target))
    (proposalMeaning : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) nextType proposal))
    (stepMeaning : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) nextType step))
    (density : Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin step
      (⟦chosen proposalMeaning⟧.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable) (Encoding.extend currentType
          (inner := encoding))) :
    Encoded.ConditionalMoveAnswer extent source environment currentType
      (.product currentType nextType)
      (extendPathProgram (extent + 1) proposal
        (pathDensity environment currentType nextType density.exhibit).value)
      target (pathProgram target step) encoding where
  exhibit := propagateConditionalProgram extent (.fst (.var .head)) (pathStep proposal)
    (pathDensity environment currentType nextType density.exhibit).value
  ledger := density.ledger
  holds := by
    obtain ⟨meaning⟩ := targetMeaning
    obtain ⟨stepMeaning⟩ := stepMeaning
    obtain ⟨witness, ⟨_, reconstruct⟩, realizes⟩ := law_holds density stepMeaning
    have parentMeasurable : ValueMeasurable (FirstOrderContext.cons
        (.product currentType nextType) environment)
        currentType (.fst (.var .head)) _ :=
      ValueMeasurable.fst (leftType := currentType) (rightType := nextType)
        (ValueMeasurable.var _ .head)
    refine lawPair_holds_of (HigherOrder.FirstOrderInterpretation.ofInterpretation meaning)
      (HigherOrder.FirstOrderInterpretation.ofInterpretation
        (pathProgramInterpretation environment currentType nextType meaning stepMeaning)) ?_
    rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation meaning,
      HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
        (pathProgramInterpretation environment currentType nextType meaning stepMeaning)]
    refine
      ⟨fun parameter conditional finite => propagateConditional extent
        (sectionAt ⟦pathStepInterpretation environment currentType nextType
          (chosen proposalMeaning)⟧ (encoding.encode parameter))
        (sectionAtFinite (pathStepInterpretation environment currentType nextType
          (chosen proposalMeaning)).meaning.sfinite (encoding.encode parameter))
        (fun pair => (pathDensity environment currentType nextType density.exhibit).eval
          (pair.2, encoding.encode parameter))
        (densityIncrement_measurable currentType (.product currentType nextType) environment
          (pathDensity environment currentType nextType density.exhibit)
          (encoding.encode parameter))
        conditional finite
        (fun value => (Val.fst (Val.var .head) : Val (.product current next :: context) current).eval base (measurable_pure parentMeasurable)
          (value, encoding.encode parameter))
        (MeasurableMap.comp parentMeasurable
          (section_pair_measurable (environment := environment) (FirstOrder.product currentType nextType).space
            (encoding.encode parameter))),
      ⟨fun parameter => sectionAt ⟦laneInterpretation environment currentType
          (.product currentType nextType) (extent + 1)
          (propagateLaneInterpretation currentType (.product currentType nextType) environment
            (pathStepInterpretation environment currentType nextType (chosen proposalMeaning))
            (pathDensity environment currentType nextType density.exhibit))⟧
          (encoding.encode parameter),
        ⟨laneInterpretation environment currentType (.product currentType nextType) (extent + 1)
          (propagateLaneInterpretation currentType (.product currentType nextType) environment
            (pathStepInterpretation environment currentType nextType (chosen proposalMeaning))
            (pathDensity environment currentType nextType density.exhibit)), fun _ => rfl⟩,
        fun parameter => ⟨⟨fun _ finite => propagateConditionalFinite extent _ _ finite _⟩, ?_⟩⟩,
      ?_⟩
    · rw [propagateLanes_fin]
      refine conditional_propagate extent _ _ _ _ _ _ _ _
        (pathStep_retains environment currentType nextType (chosen proposalMeaning)
          (encoding.encode parameter))
        (path_seq_rn environment currentType nextType meaning stepMeaning
          (chosen proposalMeaning) density.exhibit (encoding.encode parameter)
          fun value => ?_)
      have law := reconstruct (parameter, value)
      rw [Kernel.precomp_apply, Kernel.precomp_apply] at law
      exact law.trans (congrArg _ (funext fun draw => (realizes (parameter, value) draw).symm))
    · intro program programMeaning
      exact ⟨propagateConditionalInterpretation extent environment currentType
        (.product currentType nextType) parentMeasurable
        (pathStepInterpretation environment currentType nextType (chosen proposalMeaning))
        (pathDensity environment currentType nextType density.exhibit) programMeaning,
        fun parameter finite => propagateConditional_fin extent environment currentType
          (.product currentType nextType) parentMeasurable _ _ programMeaning _ finite⟩

/-- `extendPath`: extend every path by the proposal, keep the path, and
multiply the weight by the step's density at the path. The population moves
from `π` to `pathProgram π step`. It is `propagate` at the path proposal's
weighted sampler, and its exhibit is `extendPathProgram`, the forward step
`conditionalExtendPath` pairs with. The contract is `path_seq_rn` in bind form
(`seq_rn_iff_bind`). -/
@[macro_inline] def extendPath {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next} {proposal : (context, current) ⊢ Prob next}
    (targetMeaning : Nonempty (Interpretation environment currentType target))
    (proposalMeaning : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) nextType proposal))
    (stepMeaning : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) nextType step))
    (density : Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin step
      (⟦chosen proposalMeaning⟧.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable) (Encoding.extend currentType
          (inner := encoding))) :
    Encoded.MoveAnswer source environment currentType (.product currentType nextType)
      (extent + 1) target (pathProgram target step) encoding :=
  Templates.propagate (ledger := density.ledger)
    (weightedProgram (pathStep proposal)
      ((pathDensity environment currentType nextType density.exhibit).value.rename
        (Renaming.lift (Renaming.weaken current))))
    (targetMeaning.elim HigherOrder.FirstOrderInterpretation.ofInterpretation)
    (targetMeaning.elim fun meaning => stepMeaning.elim fun stepMeaning =>
      HigherOrder.FirstOrderInterpretation.ofInterpretation
        (pathProgramInterpretation environment currentType nextType meaning stepMeaning)) (by
    obtain ⟨meaning⟩ := targetMeaning
    obtain ⟨stepMeaning⟩ := stepMeaning
    obtain ⟨witness, ⟨_, reconstruct⟩, realizes⟩ := law_holds density stepMeaning
    refine ⟨weightedInterpretation
        (pathStepInterpretation environment currentType nextType (chosen proposalMeaning))
        (densityBeneath currentType (.product currentType nextType) environment
          (pathDensity environment currentType nextType density.exhibit)),
      fun parameter => ?_⟩
    show ((HigherOrder.FirstOrderInterpretation.ofInterpretation meaning).kernel _).bind _ =
      (HigherOrder.FirstOrderInterpretation.ofInterpretation
        (pathProgramInterpretation environment currentType nextType meaning stepMeaning)).kernel _
    rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation meaning,
      HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
        (pathProgramInterpretation environment currentType nextType meaning stepMeaning)]
    have reweighs : ∀ value, ⟦stepMeaning⟧ (value, encoding.encode parameter) =
        (⟦chosen proposalMeaning⟧ (value, encoding.encode parameter)).withDensity
          fun draw => ENNReal.finite (density.exhibit.eval (draw, value, encoding.encode parameter)) := by
      intro value
      have law := reconstruct (parameter, value)
      rw [Kernel.precomp_apply, Kernel.precomp_apply] at law
      exact law.trans (congrArg _ (funext fun draw => (realizes (parameter, value) draw).symm))
    have bound := (seq_rn_iff_bind
      (sectionAtFinite (pathStepInterpretation environment currentType nextType
        (chosen proposalMeaning)).meaning.sfinite (encoding.encode parameter))
      (densityIncrement_measurable currentType (.product currentType nextType) environment
        (pathDensity environment currentType nextType density.exhibit)
        (encoding.encode parameter))).mp
      (path_seq_rn environment currentType nextType meaning stepMeaning (chosen proposalMeaning)
        density.exhibit (encoding.encode parameter) reweighs)
    refine Eq.trans ?_ bound
    refine congrArg _ (congrArg barycenterKernel (Kernel.ext fun value => ?_))
    rw [sectionAt_apply, weighted_apply, incrementKernel_apply, sectionAt_apply]
    exact map_congr_fun _ _ _ _ rfl fun point =>
      congrArg (Prod.mk point) (densityBeneath_eval currentType (.product currentType nextType)
        environment _ point value (encoding.encode parameter)))

end Templates

/-! ### Particle Gibbs -/

section Fallback

variable {α ι : Type} {space : Space α}

/-- Particle Gibbs with `fallback` as the marked lane's law at total weight
zero. Problib's `particleGibbs` is this at `ancestorLane`'s lane 0. -/
noncomputable def particleGibbsAt (lanes : Lanes ι) (space : Space α)
    (fallback : Kernel (populationSpace ι space) (Space.discrete ι))
    (fallbackMarkov : ∀ draws, Measure.IsProbability (fallback draws))
    (conditional : Kernel space (markedSpace ι space)) : Kernel space space :=
  referenceChain reference (reference_measurable lanes space) conditional
    (laneRefresh lanes space fallback fallbackMarkov)

variable (extent : Nat)

/-- The uniform lane: the Church refresh's law at total weight zero. -/
noncomputable def uniformFallback (space : Space α) :
    Kernel (populationSpace (Fin (extent + 1)) space) (Space.discrete (Fin (extent + 1))) :=
  Kernel.const _ (categorical (Lanes.fin (extent + 1)).list fun _ => NNReal.one)

theorem uniformFallback_markov (space : Space α) (draws : Fin (extent + 1) → α × NNReal) :
    Measure.IsProbability (uniformFallback extent space draws) := by
  rw [uniformFallback, Kernel.const_apply]
  refine categorical_isProbability _ ?_
  cases listed : (Lanes.fin (extent + 1)).list with
  | nil => exact absurd listed (Lanes.fin (extent + 1)).nonempty
  | cons _ _ =>
      intro total
      exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp total).1

end Fallback

section Gibbs

variable (extent : Nat) {context : Ctx} {current : Ty}

/-- The refresh: redraw the marked lane from the categorical law of the weights,
uniform at total weight zero, and read its value. The context is the marked
population, the current value, then the parameters. -/
def refreshProgram :
    Code (markedTy extent current :: current :: context) .prob current :=
  .bind (.ret (.fst (.var .head)))
    (.bind (.ret (.snd (.var (.tail .head))))
      (.bind (ancestorDraw (extent + 1))
        (.ret (.fst (.tensorIndex (.var (.tail (.tail .head))) (.var .head))))))

/-- A particle Gibbs step: draw a marked population around the current value
from the conditional program, and read a lane refreshed from its weights. -/
def particleGibbsProgram (conditional : ConditionalProgram extent context current) :
    Code (current :: context) .prob current :=
  .bind conditional (refreshProgram extent)

variable (currentType : FirstOrder current) (environment : FirstOrderContext context)

/-- The refresh's environment: the marked population, the current value, then
the parameters. -/
abbrev refreshEnvironment :
    FirstOrderContext (markedTy extent current :: current :: context) :=
  FirstOrderContext.cons (markedType extent currentType)
    (FirstOrderContext.cons currentType environment)

/-- The refresh's interpretation. -/
noncomputable def refreshInterpretation :
    Interpretation (refreshEnvironment extent currentType environment) currentType
      (refreshProgram extent) :=
  (Interpretation.ret _ (ValueMeasurable.fst (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head))).bind
    ((Interpretation.ret _ (ValueMeasurable.snd
        (leftType := populationType (extent + 1) currentType) (rightType := .index [extent + 1])
        (ValueMeasurable.var _ (.tail .head)))).bind
      ((ancestorDrawInterpretation (extent + 1) (refreshEnvironment extent currentType environment)
          currentType).bind
        (Interpretation.ret _ (ValueMeasurable.fst (leftType := currentType) (rightType := .nnreal)
          (ValueMeasurable.tensorIndex (elementType := .product currentType .nnreal)
            (ValueMeasurable.var _ (.tail (.tail .head))) (ValueMeasurable.var _ .head))))))

/-- The particle Gibbs step's interpretation. -/
noncomputable def particleGibbsInterpretation
    {conditional : ConditionalProgram extent context current}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional) :
    Interpretation (FirstOrderContext.cons currentType
      environment) currentType
      (particleGibbsProgram extent conditional) :=
  meaning.bind (refreshInterpretation extent currentType environment)

/-- The refresh reads a lane drawn by the categorical primitive at the weights. -/
theorem refresh_apply (marked : (markedTy extent current).denote base)
    (value : current.denote base) (input : Env base context) :
    ⟦refreshInterpretation extent currentType environment⟧ (marked, value, input) =
      (laneDraw (extent + 1) fun lane => (marked.1 lane).2).map
        (fun lane => (marked.1 lane).1) (fun _ => Space.discrete_measurable _) := by
  refine (Meaning.ret_bind_apply (context := markedTy extent current :: current ::
    context) _ ?_ _ _).trans ?_
  · exact ValueMeasurable.fst (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head)
  refine (Meaning.ret_bind_apply (context := populationTy (extent + 1) current ::
    markedTy extent current :: current :: context) _ ?_ _ _).trans ?_
  · exact ValueMeasurable.snd (leftType := populationType (extent + 1) currentType)
      (rightType := .index [extent + 1]) (ValueMeasurable.var _ (.tail .head))
  refine (Interpretation.bind_ret_apply _ _ (ValueMeasurable.fst (leftType := currentType)
    (rightType := .nnreal) (ValueMeasurable.tensorIndex (elementType := .product currentType .nnreal)
      (ValueMeasurable.var _ (.tail (.tail .head))) (ValueMeasurable.var _ .head))) _).trans ?_
  rw [ancestorDraw_law]
  rfl

/-- The marked lane's law on `Fin` lanes, at the uniform fallback, is the
Church lane draw at the weights. -/
theorem laneLaw_church (population : Shape.Index [extent + 1] → current.denote base × NNReal) :
    laneLaw (Lanes.fin (extent + 1)) currentType.space (uniformFallback extent currentType.space)
        (tableFin population) =
      (laneDraw (extent + 1) fun lane => (population lane).2).map
        (fun lane => lane.1) (discrete_measurable _) := by
  have total := totalWeight_fin (extent + 1) population
  by_cases zero : totalWeight (Lanes.fin (extent + 1)) (tableFin population) = NNReal.zero
  · rw [laneDraw_zero (extent + 1) _ (total.trans zero)]
    refine Eq.trans ?_ (categorical_fin (extent + 1) fun _ => NNReal.one).symm
    unfold laneLaw
    rw [Kernel.piecewise_apply_of_mem _ _ _ _ (tableFin population)
      ((zeroTotal_iff _ _).mpr zero), uniformFallback, Kernel.const_apply]
  · rw [laneDraw_positive (extent + 1) _ (fun equal => zero (total.symm.trans equal))]
    refine Eq.trans ?_ (categorical_fin (extent + 1) fun lane => (population lane).2).symm
    rw [laneLaw_positive _ _ _ _ zero]
    rfl

/-- Redrawing the marked lane at the uniform fallback keeps the marked extended
target on `Fin` lanes. No finiteness or normalization is required of the
population measure. -/
theorem particleLane_extended_invariant
    (population : Measure (populationSpace (Fin (extent + 1)) currentType.space)) :
    KernelInvariant (extended (Lanes.fin (extent + 1)) population)
      (laneRefresh (Lanes.fin (extent + 1)) currentType.space
        (uniformFallback extent currentType.space) (uniformFallback_markov extent _)) :=
  laneRefresh_invariant (Lanes.fin (extent + 1)) population _ _

/-- Project the lane refresh's extended invariant through the supplied
conditional disintegration. Its existential population remains opaque. -/
theorem particleGibbsShared_invariant
    {population : Measure (populationSpace (Fin (extent + 1)) currentType.space)}
    {target : Measure currentType.space}
    {conditional : Kernel currentType.space (markedSpace (Fin (extent + 1)) currentType.space)}
    (law : ConditionalLaw (Lanes.fin (extent + 1)) population target conditional)
    (markov : ∀ point, Measure.IsProbability (conditional point)) :
    KernelInvariant target
      (particleGibbsAt (Lanes.fin (extent + 1)) currentType.space
        (uniformFallback extent currentType.space) (uniformFallback_markov extent _)
        conditional) := by
  have invariant := referenceChain_invariant (extended (Lanes.fin (extent + 1)) population)
    reference (reference_measurable (Lanes.fin (extent + 1)) currentType.space) conditional
    (conditional_disintegrates law markov)
    (laneRefresh (Lanes.fin (extent + 1)) currentType.space
      (uniformFallback extent currentType.space) (uniformFallback_markov extent _))
    (particleLane_extended_invariant extent currentType population)
  rw [conditional_reference law markov] at invariant
  exact invariant

/-- On `Fin` lanes, the particle Gibbs program is particle Gibbs at the uniform
fallback, from the conditional program's reading. -/
theorem particleGibbs_fin {conditional : ConditionalProgram extent context current}
    (meaning : Interpretation (FirstOrderContext.cons currentType
      environment) (markedType extent currentType)
      conditional) (input : Env base (context)) :
    sectionAt ⟦particleGibbsInterpretation extent currentType environment meaning⟧ input =
      particleGibbsAt (Lanes.fin (extent + 1)) currentType.space
        (uniformFallback extent currentType.space) (uniformFallback_markov extent _)
        (finConditional extent environment ⟦meaning⟧
          input) := by
  apply Kernel.ext
  intro value
  rw [sectionAt_apply]
  refine (Meaning.bind_apply _ _ _).trans ?_
  rw [particleGibbsAt, referenceChain, Kernel.map_apply, Kernel.comp_apply, finConditional,
    Kernel.map_apply, sectionAt_apply, Measure.bind_map, Measure.map_bind]
  refine congrArg _ (Kernel.ext fun marked => ?_)
  obtain ⟨population, mark⟩ := marked
  rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.precomp_apply, refresh_apply]
  unfold laneRefresh gibbsKernel
  rw [Kernel.comp_apply, Kernel.deterministic_apply, Measure.dirac_bind, Kernel.attach_apply,
    Measure.map_comp]
  refine Eq.trans ?_ (congrArg (fun law => Measure.map law _ _)
    (laneLaw_church extent currentType population)).symm
  rw [Measure.map_comp]
  rfl
  exact markedFin_measurable extent _

end Gibbs

section Template

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  (extent : Nat) {current : Ty} {currentType : FirstOrder current}

variable {extent} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- `particleGibbs`: a conditional law for the model answers the invariant
request with the particle Gibbs step, which draws a marked population from the
conditional program and reads a refreshed lane. The lane refresh keeps the
marked extended target, and the conditional disintegration projects it back to
the model. -/
@[macro_inline] def particleGibbs {model : context ⊢ Measure current}
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    (conditional : Encoded.ChurchConditionalAnswer extent source environment currentType forward
      model encoding) :
    Encoded.ChurchInvariantAnswer source environment currentType model encoding where
  exhibit := particleGibbsProgram extent conditional.exhibit
  ledger := conditional.ledger
  holds := by
    obtain ⟨modelLaw, conditionalKernel, modelDenotes, laws, ⟨meaning, realized⟩⟩ :=
      conditional.holds
    refine ⟨modelLaw,
      fun parameter => sectionAt ⟦particleGibbsInterpretation extent currentType environment
        meaning⟧ (encoding.encode parameter),
      modelDenotes, ⟨fun parameter point => ?_, fun parameter => ?_⟩,
      ⟨particleGibbsInterpretation extent currentType environment meaning, fun _ => rfl⟩⟩
    · rw [sectionAt_apply]
      exact (particleGibbsInterpretation extent currentType environment meaning).probability _
    obtain ⟨population, _, populationLaws⟩ := laws
    have law := populationLaws parameter
    have markov := finConditional_markov extent (environment := environment)
      (currentType := currentType) meaning (encoding.encode parameter)
    rw [realized parameter] at markov
    dsimp only
    rw [particleGibbs_fin, realized parameter]
    exact particleGibbsShared_invariant extent currentType law markov

end Template

end RePPL.Ag.Templates
