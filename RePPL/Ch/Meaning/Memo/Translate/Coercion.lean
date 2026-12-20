module

public import RePPL.Ch.Meaning.Memo.Translate.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Coercion

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

private theorem bind_toBool (first second : Except String Unit) :
    (first.bind fun _ => second).toBool = true ↔ first.toBool = true ∧ second.toBool = true := by
  cases first with
  | error message =>
      constructor
      · intro impossible; cases impossible
      · intro impossible; cases impossible.1
  | ok value => exact ⟨fun holds => ⟨rfl, holds⟩, fun holds => holds.2⟩

theorem product_le {left right : Ty} (lowerFirst upperFirst : Latent Effect left)
    (lowerSecond upperSecond : Latent Effect right) :
    Latent.le (ty := .product left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) = true ↔
      lowerFirst.le upperFirst = true ∧ lowerSecond.le upperSecond = true :=
  bind_toBool _ _

theorem sum_le {left right : Ty} (lowerFirst upperFirst : Latent Effect left)
    (lowerSecond upperSecond : Latent Effect right) :
    Latent.le (ty := .sum left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) = true ↔
      lowerFirst.le upperFirst = true ∧ lowerSecond.le upperSecond = true :=
  bind_toBool _ _

private theorem effect_le (lower upper : Effect) :
    (Effect.discipline.below "" lower upper).toBool = true ↔ lower.join upper = upper := by
  cases lower <;> cases upper <;> decide

theorem arrow_le {argument answer : Ty} (lowerEffect upperEffect : Effect)
    (lowerGiven upperGiven : Latent Effect argument) (lowerReturned upperReturned : Latent Effect answer) :
    Latent.le (ty := .arrow argument answer)
        (lowerEffect, lowerGiven, lowerReturned) (upperEffect, upperGiven, upperReturned) = true ↔
      lowerEffect.join upperEffect = upperEffect ∧ upperGiven.le lowerGiven = true ∧
        lowerReturned.le upperReturned = true := by
  exact (bind_toBool _ _).trans (and_congr (effect_le _ _) (bind_toBool _ _))

theorem thunk_le {grade : Grade} {answer : Ty} (lowerEffect upperEffect : Effect)
    (lowerReturned upperReturned : Latent Effect answer) :
    Latent.le (ty := .thunk grade answer) (lowerEffect, lowerReturned) (upperEffect, upperReturned) = true ↔
      lowerEffect.join upperEffect = upperEffect ∧ lowerReturned.le upperReturned = true :=
  (bind_toBool _ _).trans (and_congr (effect_le _ _) Iff.rfl)

theorem tensor_le {shape : Shape} {element : Ty} (lower upper : Latent Effect element) :
    Latent.le (ty := .tensor shape element) lower upper = true ↔
      lower.le upper = true ∧ upper.le lower = true :=
  bind_toBool _ _

theorem le_antisymm : (ty : Ty) → (lower upper : Latent Effect ty) →
    lower.le upper = true → upper.le lower = true → lower = upper
  | .unit, (), (), _, _ | .bool, (), (), _, _ | .atom, (), (), _, _ | .nat, (), (), _, _
  | .real _, (), (), _, _ | .index _, (), (), _, _ | .data .., (), (), _, _ => rfl
  | .product left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below, above => by
      obtain ⟨firstBelow, secondBelow⟩ := (product_le _ _ _ _).mp below
      obtain ⟨firstAbove, secondAbove⟩ := (product_le _ _ _ _).mp above
      exact Prod.ext (le_antisymm left _ _ firstBelow firstAbove)
        (le_antisymm right _ _ secondBelow secondAbove)
  | .sum left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below, above => by
      obtain ⟨firstBelow, secondBelow⟩ := (sum_le _ _ _ _).mp below
      obtain ⟨firstAbove, secondAbove⟩ := (sum_le _ _ _ _).mp above
      exact Prod.ext (le_antisymm left _ _ firstBelow firstAbove)
        (le_antisymm right _ _ secondBelow secondAbove)
  | .arrow argument answer, (lowerEffect, lowerGiven, lowerReturned),
      (upperEffect, upperGiven, upperReturned), below, above => by
      obtain ⟨effectBelow, givenBelow, returnedBelow⟩ := (arrow_le _ _ _ _ _ _).mp below
      obtain ⟨effectAbove, givenAbove, returnedAbove⟩ := (arrow_le _ _ _ _ _ _).mp above
      have effectSame : lowerEffect = upperEffect := by
        cases lowerEffect <;> cases upperEffect <;> simp_all [Effect.join]
      exact Prod.ext effectSame (Prod.ext (le_antisymm argument _ _ givenAbove givenBelow)
        (le_antisymm answer _ _ returnedBelow returnedAbove))
  | .thunk grade answer, (lowerEffect, lowerReturned), (upperEffect, upperReturned), below, above => by
      obtain ⟨effectBelow, returnedBelow⟩ := (thunk_le _ _ _ _).mp below
      obtain ⟨effectAbove, returnedAbove⟩ := (thunk_le _ _ _ _).mp above
      have effectSame : lowerEffect = upperEffect := by
        cases lowerEffect <;> cases upperEffect <;> simp_all [Effect.join]
      exact Prod.ext effectSame (le_antisymm answer _ _ returnedBelow returnedAbove)
  | .tensor shape element, lower, upper, below, _ => by
      obtain ⟨below, above⟩ := (tensor_le (shape := shape) (element := element) _ _).mp below
      exact le_antisymm element lower upper below above
termination_by structural ty _ _ _ _ => ty

def mapCode {context : Ctx} {bound answer : Ty} (grade : Grade)
    (source : Code context grade bound) (body : Val (bound :: context) answer) : Code context grade answer :=
  match grade with
  | .prob => .bind source (.ret body)
  | .sfin => .bind source (.lift (.ret body))

theorem mapCode_safe {context : Ctx} {bound answer : Ty} (grade : Grade)
    {source : Code context grade bound} {body : Val (bound :: context) answer}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Safe (mapCode grade source body) Measure.Set.univ := by
  cases grade
  · exact Safe.bind sourceSafe (Safe.ret bodySafe)
  · exact Safe.bind sourceSafe (Safe.lift (Safe.ret bodySafe))

theorem mapCode_embed {context : Ctx} {bound answer : Ty} (grade : Grade)
    (source : Code context grade bound) (body : Val (bound :: context) answer)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    (Space.Monad.Laws.embed grade (Space.Types.space answer)).toFun
        (Safe.Meaning.meaning (mapCode grade source body) (mapCode_safe grade sourceSafe bodySafe) input) =
      SFinite.map
        (Hom.comp (Safe.Meaning.meaning body bodySafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input)))
        ((Space.Monad.Laws.embed grade (Space.Types.space bound)).toFun
          (Safe.Meaning.meaning source sourceSafe input)) := by
  cases grade
  all_goals
    refine (Fold.Rule.Fold.seq_embed source (Surface.Derived.Fold.unit body) _ sourceSafe
      (Fold.Rule.Fold.unit_safe bodySafe) input).trans ?_
    change SFinite.bind _ _ = SFinite.bind _ _
    refine SFinite.bind_congr rfl fun bound => ?_
  · exact Fold.Rule.Fold.unit_embed (grade := .prob) body _ bodySafe (bound, input)
  · exact Fold.Rule.Fold.unit_embed (grade := .sfin) body _ bodySafe (bound, input)

def value (storeTy : Ty) : (ty : Ty) → (lower upper : Latent Effect ty) → lower.le upper = true →
    {context : Ctx} → Val context (Latent.passing storeTy lower) →
      Val context (Latent.passing storeTy upper)
  | .unit, _, _, _, _, source | .bool, _, _, _, _, source | .atom, _, _, _, _, source
  | .nat, _, _, _, _, source | .real _, _, _, _, _, source | .index _, _, _, _, _, source
  | .data .., _, _, _, _, source => source
  | .product left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below, _, source =>
      let parts := (product_le _ _ _ _).mp below
      .pair (value storeTy left lowerFirst upperFirst parts.1 (.projectFirst source))
        (value storeTy right lowerSecond upperSecond parts.2 (.projectSecond source))
  | .sum left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below, _, source =>
      let parts := (sum_le _ _ _ _).mp below
      .valueSumCases source
        (.inl (value storeTy left lowerFirst upperFirst parts.1 (.var .head)))
        (.inr (value storeTy right lowerSecond upperSecond parts.2 (.var .head)))
  | .tensor shape element, lower, upper, below, _, source => by
      have same := (tensor_le (shape := shape) (element := element) lower upper).mp below
      have equal := le_antisymm element lower upper same.1 same.2
      cases equal
      exact source
  | .arrow argument answer, (.pure, lowerGiven, lowerReturned),
      (.pure, upperGiven, upperReturned), below, _, source =>
      let parts := (arrow_le _ _ _ _ _ _).mp below
      .lam (value storeTy answer lowerReturned upperReturned parts.2.2
        (.app (source.weaken (Latent.passing storeTy upperGiven))
          (value storeTy argument upperGiven lowerGiven parts.2.1 (.var .head))))
  | .arrow argument answer, (.pure, lowerGiven, lowerReturned),
      (.reads, upperGiven, upperReturned), below, _, source =>
      let parts := (arrow_le _ _ _ _ _ _).mp below
      .lam (.thunk (.ret (.pair
        (value storeTy answer lowerReturned upperReturned parts.2.2
          (.app (source.weaken (.product (Latent.passing storeTy upperGiven) storeTy))
            (value storeTy argument upperGiven lowerGiven parts.2.1 (.projectFirst (.var .head)))))
        (.projectSecond (.var .head)))))
  | .arrow argument answer, (.reads, lowerGiven, lowerReturned),
      (.pure, upperGiven, upperReturned), below, _, _ => by
      have impossible := ((arrow_le _ _ _ _ _ _).mp below).1
      cases impossible
  | .arrow argument answer, (.reads, lowerGiven, lowerReturned),
      (.reads, upperGiven, upperReturned), below, _, source =>
      let parts := (arrow_le _ _ _ _ _ _).mp below
      .lam (.thunk (mapCode .prob
        (.force (.app (source.weaken (.product (Latent.passing storeTy upperGiven) storeTy))
          (.pair (value storeTy argument upperGiven lowerGiven parts.2.1 (.projectFirst (.var .head)))
            (.projectSecond (.var .head)))))
        (.pair (value storeTy answer lowerReturned upperReturned parts.2.2 (.projectFirst (.var .head)))
          (.projectSecond (.var .head)))))
  | .thunk grade answer, (.pure, lowerReturned), (.pure, upperReturned), below, _, source =>
      .thunk (mapCode grade (.force source)
        (value storeTy answer lowerReturned upperReturned ((thunk_le _ _ _ _).mp below).2 (.var .head)))
  | .thunk grade answer, (.pure, lowerReturned), (.reads, upperReturned), below, _, source =>
      .lam (.thunk (mapCode grade (.force (source.weaken storeTy))
        (.pair (value storeTy answer lowerReturned upperReturned ((thunk_le _ _ _ _).mp below).2 (.var .head))
          (.var (.tail .head)))))
  | .thunk grade answer, (.reads, lowerReturned), (.pure, upperReturned), below, _, _ => by
      have impossible := ((thunk_le _ _ _ _).mp below).1
      cases impossible
  | .thunk grade answer, (.reads, lowerReturned), (.reads, upperReturned), below, _, source =>
      .lam (.thunk (mapCode grade (.force (.app (source.weaken storeTy) (.var .head)))
        (.pair (value storeTy answer lowerReturned upperReturned ((thunk_le _ _ _ _).mp below).2
            (.projectFirst (.var .head)))
          (.projectSecond (.var .head)))))
termination_by structural ty _ _ _ _ _ => ty

theorem safe (storeTy : Ty) : (ty : Ty) → (lower upper : Latent Effect ty) →
    (below : lower.le upper = true) → {context : Ctx} →
    {source : Val context (Latent.passing storeTy lower)} → Safe source Measure.Set.univ →
      Safe (value storeTy ty lower upper below source) Measure.Set.univ
  | .unit, _, _, _, _, _, sourceSafe | .bool, _, _, _, _, _, sourceSafe
  | .atom, _, _, _, _, _, sourceSafe | .nat, _, _, _, _, _, sourceSafe
  | .real _, _, _, _, _, _, sourceSafe | .index _, _, _, _, _, _, sourceSafe
  | .data .., _, _, _, _, _, sourceSafe => sourceSafe
  | .product left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below, _, _, sourceSafe =>
      let parts := (product_le _ _ _ _).mp below
      Safe.pair (safe storeTy left lowerFirst upperFirst parts.1 (Safe.projectFirst sourceSafe))
        (safe storeTy right lowerSecond upperSecond parts.2 (Safe.projectSecond sourceSafe))
  | .sum left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below, _, _, sourceSafe =>
      let parts := (sum_le _ _ _ _).mp below
      Safe.valueSumCasesOn sourceSafe
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (Safe.inl (safe storeTy left lowerFirst upperFirst parts.1 (Safe.var _))))
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (Safe.inr (safe storeTy right lowerSecond upperSecond parts.2 (Safe.var _))))
  | .tensor shape element, lower, upper, below, _, _, sourceSafe => by
      have same := (tensor_le (shape := shape) (element := element) lower upper).mp below
      have equal := le_antisymm element lower upper same.1 same.2
      cases equal
      exact sourceSafe
  | .arrow argument answer, (.pure, lowerGiven, lowerReturned),
      (.pure, upperGiven, upperReturned), below, _, _, sourceSafe =>
      let parts := (arrow_le _ _ _ _ _ _).mp below
      Safe.lam (safe storeTy answer lowerReturned upperReturned parts.2.2
        (Safe.app (Safe.rename _ _ sourceSafe)
          (safe storeTy argument upperGiven lowerGiven parts.2.1 (Safe.var _))))
  | .arrow argument answer, (.pure, lowerGiven, lowerReturned),
      (.reads, upperGiven, upperReturned), below, _, _, sourceSafe =>
      let parts := (arrow_le _ _ _ _ _ _).mp below
      Safe.lam (Safe.thunk (Safe.ret (Safe.pair
        (safe storeTy answer lowerReturned upperReturned parts.2.2
          (Safe.app (Safe.rename _ _ sourceSafe)
            (safe storeTy argument upperGiven lowerGiven parts.2.1 (Safe.projectFirst (Safe.var _)))))
        (Safe.projectSecond (Safe.var _)))))
  | .arrow argument answer, (.reads, lowerGiven, lowerReturned),
      (.pure, upperGiven, upperReturned), below, _, _, _ => by
      have impossible := ((arrow_le _ _ _ _ _ _).mp below).1
      cases impossible
  | .arrow argument answer, (.reads, lowerGiven, lowerReturned),
      (.reads, upperGiven, upperReturned), below, _, _, sourceSafe =>
      let parts := (arrow_le _ _ _ _ _ _).mp below
      Safe.lam (Safe.thunk (mapCode_safe .prob
        (Safe.force (Safe.app (Safe.rename _ _ sourceSafe)
          (Safe.pair (safe storeTy argument upperGiven lowerGiven parts.2.1 (Safe.projectFirst (Safe.var _)))
            (Safe.projectSecond (Safe.var _)))))
        (Safe.pair (safe storeTy answer lowerReturned upperReturned parts.2.2 (Safe.projectFirst (Safe.var _)))
          (Safe.projectSecond (Safe.var _)))))
  | .thunk grade answer, (.pure, lowerReturned), (.pure, upperReturned), below, _, _, sourceSafe =>
      Safe.thunk (mapCode_safe grade (Safe.force sourceSafe)
        (safe storeTy answer lowerReturned upperReturned ((thunk_le _ _ _ _).mp below).2 (Safe.var _)))
  | .thunk grade answer, (.pure, lowerReturned), (.reads, upperReturned), below, _, _, sourceSafe =>
      Safe.lam (Safe.thunk (mapCode_safe grade (Safe.force (Safe.rename _ _ sourceSafe))
        (Safe.pair (safe storeTy answer lowerReturned upperReturned ((thunk_le _ _ _ _).mp below).2 (Safe.var _))
          (Safe.var _))))
  | .thunk grade answer, (.reads, lowerReturned), (.pure, upperReturned), below, _, _, _ => by
      have impossible := ((thunk_le _ _ _ _).mp below).1
      cases impossible
  | .thunk grade answer, (.reads, lowerReturned), (.reads, upperReturned), below, _, _, sourceSafe =>
      Safe.lam (Safe.thunk (mapCode_safe grade (Safe.force (Safe.app (Safe.rename _ _ sourceSafe) (Safe.var _)))
        (Safe.pair (safe storeTy answer lowerReturned upperReturned ((thunk_le _ _ _ _).mp below).2
            (Safe.projectFirst (Safe.var _)))
          (Safe.projectSecond (Safe.var _)))))
termination_by structural ty _ _ _ _ _ _ => ty

private theorem cast_forward {first second : Ty} (same : first = second)
    (value : (Space.Types.space second).Carrier) :
    castValue same (castValue same.symm value) = value := by
  cases same
  rfl

private theorem cast_arrow_apply {argument argument' answer answer' : Ty}
    (given : argument = argument') (returned : answer = answer')
    (same : Ty.arrow argument answer = Ty.arrow argument' answer')
    (function : Hom (Space.Types.space argument) (Space.Types.space answer))
    (value : (Space.Types.space argument).Carrier) :
    (show Hom (Space.Types.space argument') (Space.Types.space answer') from castValue same function)
        (castValue given value) = castValue returned (function value) := by
  cases given
  cases returned
  have proof : same = rfl := Subsingleton.elim _ _
  rw [proof]
  rfl

theorem values_pureArrow_iff {carried : Carried} {argument answer : Ty}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (given : Latent Effect argument) (returned : Latent Effect answer)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow argument answer)))
    (target : Hom (Space.Types.space (Latent.passing carried.store given))
      (Space.Types.space (Latent.passing carried.store returned)))
    (store : (Sound.StoreSpace carried.store).Carrier) :
    Values carried realize world (.arrow argument answer) (.pure, given, returned) source target store ↔
      ∀ later, world.le store later → ∀ family value,
        Values carried realize world argument given family value later →
          Values carried realize world answer returned (Values.applyFamily source family) (target value) later := by
  by_cases stable : Latent.stable (ty := .arrow argument answer) (.pure, given, returned) = true
  · have parts : given.stable = true ∧ returned.stable = true := by
      simpa only [Latent.stable, Bool.and_eq_true, beq_self_eq_true, true_and] using stable
    let givenEq := Latent.passing_of_stable carried.store given parts.1
    let returnedEq := Latent.passing_of_stable carried.store returned parts.2
    let arrowEq := Latent.passing_of_stable carried.store
      (ty := .arrow argument answer) (.pure, given, returned) stable
    constructor
    · intro related later above family value familyRelated
      have sourceSame := (Values.stable carried realize world _ _ stable source target store).mp related
      have familySame := (Values.stable carried realize world _ _ parts.1 family value later).mp familyRelated
      apply (Values.stable carried realize world _ _ parts.2 _ _ later).mpr
      refine Hom.ext fun table => ?_
      change source table (family table) = castValue returnedEq (target value)
      rw [sourceSame, familySame]
      exact cast_arrow_apply givenEq returnedEq arrowEq target value
    · intro applies
      apply (Values.stable carried realize world _ _ stable source target store).mpr
      refine Hom.ext fun table => Hom.ext fun argumentValue => ?_
      let argument' := castValue givenEq.symm argumentValue
      have argumentSame : castValue givenEq argument' = argumentValue := cast_forward givenEq _
      have argumentRelated : Values carried realize world argument given
          (Hom.constant _ _ (castValue givenEq argument')) argument' store :=
        (Values.stable carried realize world _ _ parts.1 _ _ store).mpr rfl
      have returnedRelated := applies store (world.refl store) _ argument' argumentRelated
      have returnedSame := (Values.stable carried realize world _ _ parts.2 _ _ store).mp returnedRelated
      have atTable := congrArg (fun family => family table) returnedSame
      change source table (castValue givenEq argument') = castValue returnedEq (target argument') at atTable
      change source table argumentValue =
        (show Hom (Space.Types.space argument) (Space.Types.space answer) from castValue arrowEq target) argumentValue
      calc
        _ = source table (castValue givenEq argument') := by rw [argumentSame]
        _ = castValue returnedEq (target argument') := atTable
        _ = (show Hom (Space.Types.space argument) (Space.Types.space answer) from castValue arrowEq target)
            (castValue givenEq argument') := (cast_arrow_apply givenEq returnedEq arrowEq target argument').symm
        _ = _ := by rw [argumentSame]
  · simp only [Values, Values.stableOr, dite_eq_right stable]

section Squares

variable {carried : Carried} {Value Value' Value'' : Space.{0, 0} SFinite.realSource}
  {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
  {start : (Sound.StoreSpace carried.store).Carrier}

theorem square_mapTarget
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    {wider : Hom (Sound.TableSpace carried) Value → Value''.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    (convert : Hom Value' Value'')
    (preserves : ∀ family value store, values family value store → wider family (convert value) store)
    {source : Hom (Sound.TableSpace carried) (SFinite.object Value)}
    {target : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store)))}
    (square : Simulate.Square Simulate.Observation.equal realize world values source target start) :
    Simulate.Square Simulate.Observation.equal realize world wider source
      (Hom.comp (SFinite.map (Space.productMap convert (Hom.identity _))) target) start := by
  intro observed continuation continuation' related
  let before := Hom.comp continuation' (Space.productMap convert (Hom.identity _))
  have resumes : Simulate.Related Simulate.Observation.equal realize world values start
      continuation before := by
    intro family value later above held
    exact related family (convert value) later above (preserves family value later held)
  have compared := square continuation before resumes
  change Simulate.sourceRun realize source continuation start =
    SFinite.bind (SFinite.map (Space.productMap convert (Hom.identity _)) (target start)) continuation'
  rw [SFinite.bind_map]
  exact compared

theorem square_mapSource
    (convert : Hom Value' Value)
    {values : Hom (Sound.TableSpace carried) Value → Value''.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    {source : Hom (Sound.TableSpace carried) (SFinite.object Value')}
    {target : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Value'' (Sound.StoreSpace carried.store)))}
    (square : Simulate.Square Simulate.Observation.equal realize world
      (fun family value store => values (Hom.comp convert family) value store) source target start) :
    Simulate.Square Simulate.Observation.equal realize world values
      (Hom.comp (SFinite.map convert) source) target start := by
  intro observed continuation continuation' related
  let before := Hom.comp continuation (Space.productMap convert (Hom.identity _))
  have resumes : Simulate.Related Simulate.Observation.equal realize world
      (fun family value store => values (Hom.comp convert family) value store) start before continuation' := by
    intro family value later above held
    exact related (Hom.comp convert family) value later above held
  have compared := square before continuation' resumes
  refine Eq.trans ?_ compared
  unfold Simulate.sourceRun
  refine SFinite.bind_congr rfl fun table => ?_
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
  change SFinite.bind (SFinite.map convert (source table)) _ = _
  rw [SFinite.bind_map]
  rfl

theorem square_drawMap
    (convert : Hom Value' Value)
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    (constant : ∀ value, values (Hom.constant _ _ (convert value)) value start)
    (law : SFinite.Law Value') :
    Simulate.Square Simulate.Observation.equal realize world values
      (Hom.constant _ _ (SFinite.map convert law)) (PureSquare.keepLaw (storeTy := carried.store) law) start :=
  square_mapSource convert (Simulate.Square.draw constant law)

theorem pureSquare_constantMap
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    (convert : Hom Value' Value)
    (reads : ∀ family value store, values family value store → family = Hom.constant _ _ (convert value))
    {source : Hom (Sound.TableSpace carried) (SFinite.object Value)} {law : SFinite.Law Value'}
    (square : PureSquare world values source (PureSquare.keepLaw (storeTy := carried.store) law) start) :
    source = Hom.constant _ _ (SFinite.map convert law) := by
  refine Hom.ext fun table => ?_
  have widened : Simulate.Square Simulate.Observation.equal
      (Hom.constant _ _ (SFinite.pure _ table)) world
      (Simulate.Realizes (Space.first Value (Sound.TableSpace carried))) source
      (Hom.comp (SFinite.map (Space.productMap convert (Hom.identity _))) (PureSquare.keepLaw law)) start :=
    square_mapTarget convert (fun family value store held => reads family value store held)
      (square (Hom.constant _ _ (SFinite.pure _ table)))
  have projected := Simulate.Square.law (fun _ => SFinite.pure_probability _ table) widened
  change SFinite.bind (SFinite.pure _ table) source = _ at projected
  rw [SFinite.pure_bind] at projected
  refine projected.trans ?_
  change SFinite.map (Space.first Value (Sound.StoreSpace carried.store))
      (SFinite.map (Space.productMap convert (Hom.identity _)) (PureSquare.keepLaw (storeTy := carried.store) law start)) = _
  have compose : Hom.comp (Space.first Value (Sound.StoreSpace carried.store))
      (Space.productMap convert (Hom.identity (Sound.StoreSpace carried.store))) =
      Hom.comp convert (Space.first Value' (Sound.StoreSpace carried.store)) := Hom.ext fun _ => rfl
  calc
    _ = SFinite.map (Hom.comp (Space.first Value (Sound.StoreSpace carried.store))
        (Space.productMap convert (Hom.identity _))) (PureSquare.keepLaw (storeTy := carried.store) law start) :=
      (congrArg (fun function => function (PureSquare.keepLaw (storeTy := carried.store) law start))
        (SFinite.map_comp (Space.first Value (Sound.StoreSpace carried.store))
          (Space.productMap convert (Hom.identity _)))).symm
    _ = SFinite.map (Hom.comp convert (Space.first Value' (Sound.StoreSpace carried.store)))
        (PureSquare.keepLaw (storeTy := carried.store) law start) := by rw [compose]
    _ = SFinite.map convert (SFinite.map (Space.first Value' (Sound.StoreSpace carried.store))
        (PureSquare.keepLaw (storeTy := carried.store) law start)) :=
      congrArg (fun function => function (PureSquare.keepLaw (storeTy := carried.store) law start))
        (SFinite.map_comp convert (Space.first Value' (Sound.StoreSpace carried.store)))
    _ = _ := congrArg (fun value => SFinite.map convert value) (PureSquare.keepLaw_project law start)

end Squares

private noncomputable def castHom {first second : Ty} (same : first = second) :
    Hom (Space.Types.space first) (Space.Types.space second) :=
  same ▸ Hom.identity _

private theorem castHom_apply {first second : Ty} (same : first = second)
    (value : (Space.Types.space first).Carrier) : castHom same value = castValue same value := by
  cases same
  rfl

private theorem cast_thunk_embed {grade : Grade} {answer answer' : Ty}
    (same : answer = answer') (thunkSame : Ty.thunk grade answer = Ty.thunk grade answer')
    (law : (Space.Monad.laws grade (Space.Types.space answer)).Carrier) :
    (Space.Monad.Laws.embed grade (Space.Types.space answer')).toFun (castValue thunkSame law) =
      SFinite.map (castHom same) ((Space.Monad.Laws.embed grade (Space.Types.space answer)).toFun law) := by
  cases same
  have proof : thunkSame = rfl := Subsingleton.elim _ _
  rw [proof]
  exact (congrArg (fun function => function ((Space.Monad.Laws.embed grade (Space.Types.space answer)).toFun law)) (SFinite.map_id _)).symm

theorem values_pureThunk_iff {carried : Carried} {answer : Ty} {grade : Grade}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (latent : Latent Effect answer)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.thunk grade answer)))
    (target : (Space.Monad.laws grade (Space.Types.space (Latent.passing carried.store latent))).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) :
    Values carried realize world (.thunk grade answer) (.pure, latent) source target store ↔
      ∀ later, world.le store later →
        PureSquare world (Values carried realize world answer latent)
          (Hom.comp (Space.Monad.Laws.embed grade _) source)
          (PureSquare.keepLaw (storeTy := carried.store) ((Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store latent))).toFun target)) later := by
  by_cases stable : Latent.stable (ty := .thunk grade answer) (.pure, latent) = true
  · have latentStable : latent.stable = true := by simpa only [Latent.stable, beq_self_eq_true, Bool.true_and] using stable
    let same := Latent.passing_of_stable carried.store latent latentStable
    let thunkSame := Latent.passing_of_stable carried.store (ty := .thunk grade answer) (.pure, latent) stable
    constructor
    · intro related later above
      have sourceSame := (Values.stable carried realize world _ _ stable source target store).mp related
      have sourceLaw : Hom.comp (Space.Monad.Laws.embed grade _) source =
          Hom.constant _ _ (SFinite.map (castHom same) ((Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store latent))).toFun target)) := by
        refine Hom.ext fun _ => ?_
        rw [sourceSame]
        exact cast_thunk_embed same thunkSame target
      rw [sourceLaw]
      intro observation
      exact square_drawMap (castHom same)
        (fun value => (Values.stable carried realize world _ _ latentStable _ value later).mpr
          (Hom.ext fun _ => castHom_apply same value)) _
    · intro squares
      apply (Values.stable carried realize world _ _ stable source target store).mpr
      have embedded := pureSquare_constantMap (castHom same)
        (fun family value later held => by
          have equal := (Values.stable carried realize world _ _ latentStable family value later).mp held
          exact equal.trans (Hom.ext fun _ => (castHom_apply same value).symm))
        (squares store (world.refl store))
      refine Hom.ext fun table => ?_
      apply Space.Monad.Laws.embed_injective grade _
      have atTable := congrArg (fun family => family table) embedded
      exact atTable.trans (cast_thunk_embed same thunkSame target).symm
  · simp only [Values, Values.stableOr, dite_eq_right stable]

private def Preserves (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (ty : Ty) (lower upper : Latent Effect ty) (below : lower.le upper = true) : Prop :=
  ∀ {context : Ctx} (target : Val context (Latent.passing carried.store lower))
    (targetSafe : Safe target Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) (store : (Sound.StoreSpace carried.store).Carrier),
    Values carried realize world ty lower source (Safe.Meaning.meaning target targetSafe input) store →
      Values carried realize world ty upper source
        (Safe.Meaning.meaning (value carried.store ty lower upper below target)
          (safe carried.store ty lower upper below targetSafe) input) store

private theorem product_values {carried : Carried} {left right : Ty}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lowerFirst upperFirst : Latent Effect left} {lowerSecond upperSecond : Latent Effect right}
    (below : Latent.le (ty := .product left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) = true)
    (first : Preserves carried realize world left lowerFirst upperFirst ((product_le _ _ _ _).mp below).1)
    (second : Preserves carried realize world right lowerSecond upperSecond ((product_le _ _ _ _).mp below).2) :
    Preserves carried realize world (.product left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) below := by
  intro context target targetSafe input source store related
  let parts := (product_le _ _ _ _).mp below
  let one := value carried.store left lowerFirst upperFirst parts.1 (.projectFirst target)
  let two := value carried.store right lowerSecond upperSecond parts.2 (.projectSecond target)
  have oneSafe : Safe one Measure.Set.univ := safe carried.store left _ _ _ (Safe.projectFirst targetSafe)
  have twoSafe : Safe two Measure.Set.univ := safe carried.store right _ _ _ (Safe.projectSecond targetSafe)
  change Values carried realize world (.product left right) (upperFirst, upperSecond) source
    (Safe.Meaning.meaning (.pair one two) _ input) store
  rw [Safe.Rules.pair_apply one two
    (safe carried.store (.product left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) below targetSafe)
    oneSafe twoSafe input]
  constructor
  · apply first (.projectFirst target) (Safe.projectFirst targetSafe) input _ store
    rw [Safe.Rules.projectFirst_apply target _ targetSafe input]
    exact related.1
  · apply second (.projectSecond target) (Safe.projectSecond targetSafe) input _ store
    rw [Safe.Rules.projectSecond_apply target _ targetSafe input]
    exact related.2

private theorem sum_values {carried : Carried} {left right : Ty}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lowerFirst upperFirst : Latent Effect left} {lowerSecond upperSecond : Latent Effect right}
    (below : Latent.le (ty := .sum left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) = true)
    (first : Preserves carried realize world left lowerFirst upperFirst ((sum_le _ _ _ _).mp below).1)
    (second : Preserves carried realize world right lowerSecond upperSecond ((sum_le _ _ _ _).mp below).2) :
    Preserves carried realize world (.sum left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) below := by
  intro context target targetSafe input source store related
  let parts := (sum_le _ _ _ _).mp below
  let one : Val (Latent.passing carried.store lowerFirst :: context)
      (Latent.passing carried.store upperFirst) := value carried.store left _ _ parts.1 (.var .head)
  let two : Val (Latent.passing carried.store lowerSecond :: context)
      (Latent.passing carried.store upperSecond) := value carried.store right _ _ parts.2 (.var .head)
  have oneSafe : Safe one Measure.Set.univ := safe carried.store left _ _ _ (Safe.var _)
  have twoSafe : Safe two Measure.Set.univ := safe carried.store right _ _ _ (Safe.var _)
  change Values carried realize world (.sum left right) (upperFirst, upperSecond) source
    (Safe.Meaning.meaning (.valueSumCases target (.inl one) (.inr two)) _ input) store
  rw [Safe.Values.valueSumCases_apply target (.inl one) (.inr two)
    (safe carried.store (.sum left right) (lowerFirst, lowerSecond) (upperFirst, upperSecond) below targetSafe) targetSafe
    (Safe.inl oneSafe) (Safe.inr twoSafe) input, Space.Operations.sumCases_apply]
  cases selected : Safe.Meaning.meaning target targetSafe input with
  | inl payload =>
      rw [selected] at related
      obtain ⟨family, same, held⟩ := related
      change Values carried realize world (.sum left right) (upperFirst, upperSecond) source
        (Safe.Meaning.meaning (.inl one) (Safe.inl oneSafe) (payload, input)) store
      rw [Safe.Rules.inl_apply one (Safe.inl oneSafe) oneSafe (payload, input)]
      refine ⟨family, same, ?_⟩
      apply first (.var .head) (Safe.var _) (payload, input) family store
      rw [Safe.Values.var_apply]
      exact held
  | inr payload =>
      rw [selected] at related
      obtain ⟨family, same, held⟩ := related
      change Values carried realize world (.sum left right) (upperFirst, upperSecond) source
        (Safe.Meaning.meaning (.inr two) (Safe.inr twoSafe) (payload, input)) store
      rw [Safe.Rules.inr_apply two (Safe.inr twoSafe) twoSafe (payload, input)]
      refine ⟨family, same, ?_⟩
      apply second (.var .head) (Safe.var _) (payload, input) family store
      rw [Safe.Values.var_apply]
      exact held

private theorem weaken_at {context : Ctx} {ty extra : Ty}
    (target : Val context ty) (targetSafe : Safe target Measure.Set.univ)
    (bound : (Space.Types.space extra).Carrier) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (target.weaken extra) (Safe.rename _ _ targetSafe) (bound, input) =
      Safe.Meaning.meaning target targetSafe input :=
  Safe.Meaning.rename_at target targetSafe _ _ _ _ (fun _ => rfl)

theorem square_targetAt {carried : Carried} {Value Value' : Space.{0, 0} SFinite.realSource}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    {source : Hom (Sound.TableSpace carried) (SFinite.object Value)}
    {first second : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store)))}
    {start : (Sound.StoreSpace carried.store).Carrier} (same : first start = second start)
    (square : Simulate.Square Simulate.Observation.equal realize world values source first start) :
    Simulate.Square Simulate.Observation.equal realize world values source second start := by
  intro observed continuation continuation' related
  have compared := square continuation continuation' related
  change Simulate.sourceRun realize source continuation start = SFinite.bind (second start) continuation'
  rw [← same]
  exact compared

theorem square_mapTargetAt {carried : Carried} {Value Value' Value'' : Space.{0, 0} SFinite.realSource}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    {wider : Hom (Sound.TableSpace carried) Value → Value''.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    (convert : Hom (Space.product Value' (Sound.StoreSpace carried.store)) Value'')
    (preserves : ∀ family value store, values family value store → wider family (convert (value, store)) store)
    {source : Hom (Sound.TableSpace carried) (SFinite.object Value)}
    {target : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store)))}
    {start : (Sound.StoreSpace carried.store).Carrier}
    (square : Simulate.Square Simulate.Observation.equal realize world values source target start) :
    Simulate.Square Simulate.Observation.equal realize world wider source
      (Hom.comp (SFinite.map (Space.pair convert (Space.second _ _))) target) start := by
  intro observed continuation continuation' related
  let before := Hom.comp continuation' (Space.pair convert (Space.second _ _))
  have resumes : Simulate.Related Simulate.Observation.equal realize world values start
      continuation before := by
    intro family value later above held
    exact related family (convert (value, later)) later above (preserves family value later held)
  have compared := square continuation before resumes
  change Simulate.sourceRun realize source continuation start =
    SFinite.bind (SFinite.map (Space.pair convert (Space.second _ _)) (target start)) continuation'
  rw [SFinite.bind_map]
  exact compared

private theorem pureArrow_values {carried : Carried} {argument answer : Ty}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lowerGiven upperGiven : Latent Effect argument} {lowerReturned upperReturned : Latent Effect answer}
    (below : Latent.le (ty := .arrow argument answer)
      (.pure, lowerGiven, lowerReturned) (.pure, upperGiven, upperReturned) = true)
    (given : Preserves carried realize world argument upperGiven lowerGiven ((arrow_le _ _ _ _ _ _).mp below).2.1)
    (returned : Preserves carried realize world answer lowerReturned upperReturned ((arrow_le _ _ _ _ _ _).mp below).2.2) :
    Preserves carried realize world (.arrow argument answer)
      (.pure, lowerGiven, lowerReturned) (.pure, upperGiven, upperReturned) below := by
  intro context target targetSafe input source store related
  let parts := (arrow_le _ _ _ _ _ _).mp below
  let argumentCode : Val (Latent.passing carried.store upperGiven :: context)
      (Latent.passing carried.store lowerGiven) := value carried.store argument _ _ parts.2.1 (.var .head)
  have argumentSafe : Safe argumentCode Measure.Set.univ := safe carried.store argument _ _ _ (Safe.var _)
  let body : Val (Latent.passing carried.store upperGiven :: context)
      (Latent.passing carried.store lowerReturned) :=
    .app (target.weaken (Latent.passing carried.store upperGiven)) argumentCode
  have bodySafe : Safe body Measure.Set.univ := Safe.app (Safe.rename _ _ targetSafe) argumentSafe
  let output := value carried.store answer lowerReturned upperReturned parts.2.2 body
  have outputSafe : Safe output Measure.Set.univ := safe carried.store answer _ _ _ bodySafe
  apply (values_pureArrow_iff realize world upperGiven upperReturned source _ store).mpr
  intro later above family argument' argumentRelated
  change Values carried realize world answer upperReturned (Values.applyFamily source family)
    ((Safe.Meaning.meaning (.lam output) _ input) argument') later
  rw [Safe.Values.lam_apply output
    (safe carried.store (.arrow argument answer) (.pure, lowerGiven, lowerReturned)
      (.pure, upperGiven, upperReturned) below targetSafe) outputSafe input argument']
  apply returned body bodySafe (argument', input) _ later
  rw [Safe.Values.app_apply (target.weaken (Latent.passing carried.store upperGiven)) argumentCode bodySafe
    (Safe.rename _ _ targetSafe) argumentSafe (argument', input),
    weaken_at (extra := Latent.passing carried.store upperGiven) target targetSafe argument' input]
  apply (values_pureArrow_iff realize world lowerGiven lowerReturned source
      (Safe.Meaning.meaning target targetSafe input) store).mp related later above family
  apply given (.var .head) (Safe.var _) (argument', input) family later
  rw [Safe.Values.var_apply]
  exact argumentRelated

private theorem raisedArrow_values {carried : Carried} {argument answer : Ty}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lowerGiven upperGiven : Latent Effect argument} {lowerReturned upperReturned : Latent Effect answer}
    (below : Latent.le (ty := .arrow argument answer)
      (.pure, lowerGiven, lowerReturned) (.reads, upperGiven, upperReturned) = true)
    (given : Preserves carried realize world argument upperGiven lowerGiven ((arrow_le _ _ _ _ _ _).mp below).2.1)
    (returned : Preserves carried realize world answer lowerReturned upperReturned ((arrow_le _ _ _ _ _ _).mp below).2.2) :
    Preserves carried realize world (.arrow argument answer)
      (.pure, lowerGiven, lowerReturned) (.reads, upperGiven, upperReturned) below := by
  intro context target targetSafe input source store related
  let parts := (arrow_le _ _ _ _ _ _).mp below
  let domain := Ty.product (Latent.passing carried.store upperGiven) carried.store
  let givenCode : Val (domain :: context) (Latent.passing carried.store upperGiven) :=
    .projectFirst (.var .head)
  have givenSafe : Safe givenCode Measure.Set.univ := Safe.projectFirst (Safe.var _)
  let argumentCode : Val (domain :: context) (Latent.passing carried.store lowerGiven) :=
    value carried.store argument _ _ parts.2.1 givenCode
  have argumentSafe : Safe argumentCode Measure.Set.univ :=
    safe carried.store argument _ _ _ givenSafe
  let body : Val (domain :: context) (Latent.passing carried.store lowerReturned) :=
    .app (target.weaken domain) argumentCode
  have bodySafe : Safe body Measure.Set.univ := Safe.app (Safe.rename _ _ targetSafe) argumentSafe
  let output := value carried.store answer lowerReturned upperReturned parts.2.2 body
  have outputSafe : Safe output Measure.Set.univ := safe carried.store answer _ _ _ bodySafe
  let pairCode : Val (domain :: context) (.product (Latent.passing carried.store upperReturned) carried.store) :=
    .pair output (.projectSecond (.var .head))
  have pairSafe : Safe pairCode Measure.Set.univ := Safe.pair outputSafe (Safe.projectSecond (Safe.var _))
  change ∀ later, world.le store later → ∀ family argument',
    Values carried realize world argument upperGiven family argument' later →
      Simulate.Square Simulate.Observation.equal realize world (Values carried realize world answer upperReturned)
        (Hom.comp (SFinite.unit _) (Values.applyFamily source family))
        (Hom.comp (Space.Monad.Laws.embed .prob _)
          (Hom.comp (Safe.Meaning.meaning (.lam (.thunk (.ret pairCode))) _ input)
            (Space.pairLeft _ _ argument'))) later
  intro later above family argument' argumentRelated
  have initialArgument : Values carried realize world argument upperGiven family
      (Safe.Meaning.meaning givenCode givenSafe ((argument', later), input)) later := by
    rw [Safe.Rules.projectFirst_apply (.var .head : Val (domain :: context) domain) givenSafe
      (Safe.var _) ((argument', later), input), Safe.Values.var_apply]
    exact argumentRelated
  have convertedArgument := given givenCode givenSafe ((argument', later), input) family later initialArgument
  have returnedRelated := (values_pureArrow_iff realize world lowerGiven lowerReturned source
      (Safe.Meaning.meaning target targetSafe input) store).mp related
    later above family _ convertedArgument
  have bodyAt : Safe.Meaning.meaning body bodySafe ((argument', later), input) =
      (show Hom (Space.Types.space (Latent.passing carried.store lowerGiven))
        (Space.Types.space (Latent.passing carried.store lowerReturned)) from
        Safe.Meaning.meaning target targetSafe input)
        (Safe.Meaning.meaning argumentCode argumentSafe ((argument', later), input)) := by
    rw [Safe.Values.app_apply (target.weaken domain) argumentCode bodySafe (Safe.rename _ _ targetSafe) argumentSafe,
      weaken_at (extra := domain) target targetSafe (argument', later) input]
  have outputRelated : Values carried realize world answer upperReturned (Values.applyFamily source family)
      (Safe.Meaning.meaning output outputSafe ((argument', later), input)) later := by
    apply returned body bodySafe ((argument', later), input) _ later
    rw [bodyAt]
    exact returnedRelated
  have actualAt : (Space.Monad.Laws.embed .prob
      (Space.Types.space (.product (Latent.passing carried.store upperReturned) carried.store))).apply
      ((Safe.Meaning.meaning (.lam (.thunk (.ret pairCode)))
        (safe carried.store (.arrow argument answer) (.pure, lowerGiven, lowerReturned)
          (.reads, upperGiven, upperReturned) below targetSafe) input) (argument', later)) =
      SFinite.pure _ (Safe.Meaning.meaning output outputSafe ((argument', later), input), later) := by
    rw [Safe.Values.lam_apply (.thunk (.ret pairCode))
      (safe carried.store (.arrow argument answer) (.pure, lowerGiven, lowerReturned)
        (.reads, upperGiven, upperReturned) below targetSafe)
      (Safe.thunk (Safe.ret pairSafe)),
      Safe.Values.thunk_apply (.ret pairCode) (Safe.thunk (Safe.ret pairSafe)) (Safe.ret pairSafe)]
    rw [Sound.ret_embed pairCode (Safe.ret pairSafe) pairSafe]
    apply congrArg (SFinite.pure _)
    rw [Safe.Rules.pair_apply output (.projectSecond (.var .head)) pairSafe outputSafe
      (Safe.projectSecond (Safe.var _)), Safe.Rules.projectSecond_apply _ (Safe.projectSecond (Safe.var _)) (Safe.var _),
      Safe.Values.var_apply]
    rfl
  intro observed continuation continuation' resumes
  have compared := (Simulate.Square.ret (observation := Simulate.Observation.equal)
    (realize := realize) (world := world) outputRelated) continuation continuation' resumes
  change Simulate.sourceRun realize (Hom.comp (SFinite.unit _) (Values.applyFamily source family))
    continuation later = SFinite.bind _ continuation'
  rw [show (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Safe.Meaning.meaning (.lam (.thunk (.ret pairCode)))
        (safe carried.store (.arrow argument answer) (.pure, lowerGiven, lowerReturned)
          (.reads, upperGiven, upperReturned) below targetSafe) input)
        (Space.pairLeft _ _ argument'))) later = _ from actualAt]
  exact compared

theorem keepLaw_at {carried : Carried} {Value : Space.{0, 0} SFinite.realSource}
    (law : SFinite.Law Value) (store : (Sound.StoreSpace carried.store).Carrier) :
    PureSquare.keepLaw (storeTy := carried.store) law store =
      SFinite.map (Space.pair (Hom.identity Value) (Hom.constant _ _ store)) law := by
  unfold PureSquare.keepLaw
  rw [SFinite.bindContext_apply]
  rfl

theorem keepLaw_map {carried : Carried} {Value Value' : Space.{0, 0} SFinite.realSource}
    (convert : Hom Value Value') (law : SFinite.Law Value) (store : (Sound.StoreSpace carried.store).Carrier) :
    SFinite.map (Space.productMap convert (Hom.identity (Sound.StoreSpace carried.store)))
        (PureSquare.keepLaw (storeTy := carried.store) law store) =
      PureSquare.keepLaw (storeTy := carried.store) (SFinite.map convert law) store := by
  rw [keepLaw_at, keepLaw_at]
  refine (congrArg (fun function => function law)
    (SFinite.map_comp (Space.productMap convert (Hom.identity (Sound.StoreSpace carried.store)))
      (Space.pair (Hom.identity _) (Hom.constant _ _ store)))).symm.trans ?_
  have same : Hom.comp (Space.productMap convert (Hom.identity (Sound.StoreSpace carried.store)))
      (Space.pair (Hom.identity _) (Hom.constant _ _ store)) =
      Hom.comp (Space.pair (Hom.identity Value') (Hom.constant _ _ store)) convert := Hom.ext fun _ => rfl
  rw [same]
  exact congrArg (fun function => function law)
    (SFinite.map_comp (Space.pair (Hom.identity Value') (Hom.constant _ _ store)) convert)

theorem values_readingArrow_iff {carried : Carried} {argument answer : Ty}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (given : Latent Effect argument) (returned : Latent Effect answer)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow argument answer)))
    (target : Hom (Space.Types.space (.product (Latent.passing carried.store given) carried.store))
      (Space.Monad.laws .prob (Space.Types.space (.product (Latent.passing carried.store returned) carried.store))))
    (store : (Sound.StoreSpace carried.store).Carrier) :
    Values carried realize world (.arrow argument answer) (.reads, given, returned) source target store ↔
      ∀ later, world.le store later → ∀ family value,
        Values carried realize world argument given family value later →
          Simulate.Square Simulate.Observation.equal realize world
            (Values carried realize world answer returned)
            (Hom.comp (SFinite.unit _) (Values.applyFamily source family))
            (Hom.comp (Space.Monad.Laws.embed .prob _)
              (Hom.comp target (Space.pairLeft _ _ value))) later := Iff.rfl

theorem values_readingThunk_iff {carried : Carried} {answer : Ty} {grade : Grade}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (latent : Latent Effect answer)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (.thunk grade answer)))
    (target : Hom (Sound.StoreSpace carried.store)
      (Space.Monad.laws grade (Space.Types.space (.product (Latent.passing carried.store latent) carried.store))))
    (store : (Sound.StoreSpace carried.store).Carrier) :
    Values carried realize world (.thunk grade answer) (.reads, latent) source target store ↔
      ∀ later, world.le store later →
        Simulate.Square Simulate.Observation.equal realize world (Values carried realize world answer latent)
          (Hom.comp (Space.Monad.Laws.embed grade _) source)
          (Hom.comp (Space.Monad.Laws.embed grade _) target) later := Iff.rfl

private theorem pureThunk_values {carried : Carried} {answer : Ty} {grade : Grade}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lower upper : Latent Effect answer}
    (below : Latent.le (ty := .thunk grade answer) (.pure, lower) (.pure, upper) = true)
    (returned : Preserves carried realize world answer lower upper ((thunk_le _ _ _ _).mp below).2) :
    Preserves carried realize world (.thunk grade answer) (.pure, lower) (.pure, upper) below := by
  intro context target targetSafe input source store related
  let part := ((thunk_le _ _ _ _).mp below).2
  let output : Val (Latent.passing carried.store lower :: context) (Latent.passing carried.store upper) :=
    value carried.store answer lower upper part (.var .head)
  have outputSafe : Safe output Measure.Set.univ := safe carried.store answer _ _ _ (Safe.var _)
  let convert : Hom (Space.Types.space (Latent.passing carried.store lower))
      (Space.Types.space (Latent.passing carried.store upper)) :=
    Hom.comp (Safe.Meaning.meaning output outputSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ input))
  have converts : ∀ family value later, Values carried realize world answer lower family value later →
      Values carried realize world answer upper family (convert value) later := by
    intro family value later held
    apply returned (.var .head) (Safe.var _) (value, input) family later
    rw [Safe.Values.var_apply]
    exact held
  let law := (Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store lower))).toFun
    (Safe.Meaning.meaning target targetSafe input)
  have newLaw : (Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store upper))).toFun
      (Safe.Meaning.meaning (value carried.store (.thunk grade answer) (.pure, lower) (.pure, upper) below target)
        (safe carried.store (.thunk grade answer) (.pure, lower) (.pure, upper) below targetSafe) input) =
      SFinite.map convert law := by
    change (Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store upper))).toFun
      (Safe.Meaning.meaning (.thunk (mapCode grade (.force target) output))
        (Safe.thunk (mapCode_safe grade (Safe.force targetSafe) outputSafe)) input) = _
    rw [Safe.Values.thunk_apply (mapCode grade (.force target) output)
      (Safe.thunk (mapCode_safe grade (Safe.force targetSafe) outputSafe))
      (mapCode_safe grade (Safe.force targetSafe) outputSafe)]
    rw [mapCode_embed grade (.force target) output (Safe.force targetSafe) outputSafe input,
      Safe.Values.force_apply target (Safe.force targetSafe) targetSafe input]
  apply (values_pureThunk_iff realize world upper source _ store).mpr
  intro later above observation
  have first : Simulate.Square Simulate.Observation.equal observation world
      (Values carried realize world answer lower) (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space answer)) source)
      (PureSquare.keepLaw law) later :=
    (values_pureThunk_iff realize world lower source (Safe.Meaning.meaning target targetSafe input) store).mp
      related later above observation
  have mapped : Simulate.Square Simulate.Observation.equal observation world
      (Values carried realize world answer upper) (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space answer)) source)
      (Hom.comp (SFinite.map (Space.productMap convert (Hom.identity _))) (PureSquare.keepLaw law)) later :=
    square_mapTarget convert converts first
  intro observed
  refine square_targetAt (carried := carried) (realize := observation)
    (first := Hom.comp (SFinite.map (Space.productMap convert (Hom.identity _))) (PureSquare.keepLaw law))
    (second := PureSquare.keepLaw
      ((Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store upper))).toFun
        (Safe.Meaning.meaning (value carried.store (.thunk grade answer) (.pure, lower) (.pure, upper) below target)
          (safe carried.store (.thunk grade answer) (.pure, lower) (.pure, upper) below targetSafe) input))) ?_ mapped
  change SFinite.map (Space.productMap convert (Hom.identity _)) (PureSquare.keepLaw (storeTy := carried.store) law later) = _
  rw [keepLaw_map, newLaw]

private theorem readingThunk_values {carried : Carried} {answer : Ty} {grade : Grade}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lower upper : Latent Effect answer}
    (below : Latent.le (ty := .thunk grade answer) (.reads, lower) (.reads, upper) = true)
    (returned : Preserves carried realize world answer lower upper ((thunk_le _ _ _ _).mp below).2) :
    Preserves carried realize world (.thunk grade answer) (.reads, lower) (.reads, upper) below := by
  intro context target targetSafe input source store related
  let part := ((thunk_le _ _ _ _).mp below).2
  let lowerOutput := Ty.product (Latent.passing carried.store lower) carried.store
  let upperOutput := Ty.product (Latent.passing carried.store upper) carried.store
  let original : Hom (Sound.StoreSpace carried.store) (Space.Monad.laws grade (Space.Types.space lowerOutput)) :=
    Safe.Meaning.meaning target targetSafe input
  let called : Code (carried.store :: context) grade lowerOutput :=
    .force (.app (target.weaken carried.store) (.var .head))
  have calledSafe : Safe called Measure.Set.univ :=
    Safe.force (Safe.app (Safe.rename _ _ targetSafe) (Safe.var _))
  let output : Val (lowerOutput :: carried.store :: context) (Latent.passing carried.store upper) :=
    value carried.store answer lower upper part (.projectFirst (.var .head))
  have outputSafe : Safe output Measure.Set.univ :=
    safe carried.store answer _ _ _ (Safe.projectFirst (Safe.var _))
  let body : Val (lowerOutput :: carried.store :: context) upperOutput :=
    .pair output (.projectSecond (.var .head))
  have bodySafe : Safe body Measure.Set.univ := Safe.pair outputSafe (Safe.projectSecond (Safe.var _))
  apply (values_readingThunk_iff realize world upper source _ store).mpr
  intro later above
  let convert : Hom (Space.Types.space lowerOutput) (Space.Types.space (Latent.passing carried.store upper)) :=
    Hom.comp (Safe.Meaning.meaning output outputSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (later, input)))
  have converts : ∀ family value next, Values carried realize world answer lower family value next →
      Values carried realize world answer upper family (convert (value, next)) next := by
    intro family value next held
    apply returned (context := lowerOutput :: carried.store :: context)
      (.projectFirst (.var .head)) (Safe.projectFirst (Safe.var _)) ((value, next), later, input) family next
    rw [Safe.Rules.projectFirst_apply (.var .head : Val (lowerOutput :: carried.store :: context) lowerOutput)
      (Safe.projectFirst (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
    exact held
  have first : Simulate.Square Simulate.Observation.equal realize world
      (Values carried realize world answer lower) (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space answer)) source)
      (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space lowerOutput)) original) later :=
    (values_readingThunk_iff realize world lower source original store).mp related later above
  have mapped : Simulate.Square Simulate.Observation.equal realize world
      (Values carried realize world answer upper) (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space answer)) source)
      (Hom.comp (SFinite.map (Space.pair convert (Space.second _ _)))
        (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space lowerOutput)) original)) later :=
    square_mapTargetAt convert converts first
  have callAt : Safe.Meaning.meaning called calledSafe (later, input) = original later := by
    rw [Safe.Values.force_apply (.app (target.weaken carried.store) (.var .head)) calledSafe
      (Safe.app (Safe.rename _ _ targetSafe) (Safe.var _)),
      Safe.Values.app_apply (target.weaken carried.store) (.var .head)
        (Safe.app (Safe.rename _ _ targetSafe) (Safe.var _)) (Safe.rename _ _ targetSafe) (Safe.var _),
      weaken_at (extra := carried.store) target targetSafe later input, Safe.Values.var_apply]
    rfl
  have mapAt : Hom.comp (Safe.Meaning.meaning body bodySafe)
        (Space.pair (Hom.identity _) (Hom.constant _ _ (later, input))) =
      Space.pair convert (Space.second _ _) := by
    refine Hom.ext fun pair => ?_
    change Safe.Meaning.meaning body bodySafe (pair, later, input) = (convert pair, pair.2)
    rw [Safe.Rules.pair_apply output (.projectSecond (.var .head)) bodySafe outputSafe
      (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply (.var .head : Val (lowerOutput :: carried.store :: context) lowerOutput)
        (Safe.projectSecond (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
    rfl
  have actualAt : (Space.Monad.Laws.embed grade (Space.Types.space upperOutput)).toFun
      ((Safe.Meaning.meaning (value carried.store (.thunk grade answer) (.reads, lower) (.reads, upper) below target)
        (safe carried.store (.thunk grade answer) (.reads, lower) (.reads, upper) below targetSafe) input).apply later) =
      SFinite.map (Space.pair convert (Space.second _ _))
        ((Space.Monad.Laws.embed grade (Space.Types.space lowerOutput)).toFun (original later)) := by
    change (Space.Monad.Laws.embed grade (Space.Types.space upperOutput)).toFun
      ((Safe.Meaning.meaning (.lam (.thunk (mapCode grade called body)))
        (Safe.lam (Safe.thunk (mapCode_safe grade calledSafe bodySafe))) input).apply later) = _
    rw [Safe.Values.lam_apply (.thunk (mapCode grade called body))
      (Safe.lam (Safe.thunk (mapCode_safe grade calledSafe bodySafe)))
      (Safe.thunk (mapCode_safe grade calledSafe bodySafe)),
      Safe.Values.thunk_apply (mapCode grade called body) (Safe.thunk (mapCode_safe grade calledSafe bodySafe))
        (mapCode_safe grade calledSafe bodySafe),
      mapCode_embed grade called body calledSafe bodySafe (later, input), callAt, mapAt]
  intro observed
  refine square_targetAt (carried := carried) (realize := realize)
    (second := Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space upperOutput))
      (Safe.Meaning.meaning (value carried.store (.thunk grade answer) (.reads, lower) (.reads, upper) below target)
        (safe carried.store (.thunk grade answer) (.reads, lower) (.reads, upper) below targetSafe) input)) ?_ mapped
  exact actualAt.symm

theorem keepLaw_mapAt {carried : Carried} {Value Value' : Space.{0, 0} SFinite.realSource}
    (convert : Hom Value Value') (law : SFinite.Law Value) (store : (Sound.StoreSpace carried.store).Carrier) :
    SFinite.map (Space.productMap convert (Hom.identity (Sound.StoreSpace carried.store)))
        (PureSquare.keepLaw (storeTy := carried.store) law store) =
      SFinite.map (Space.pair convert (Hom.constant _ _ store)) law := by
  rw [keepLaw_map, keepLaw_at]
  refine (congrArg (fun function => function law)
    (SFinite.map_comp (Space.pair (Hom.identity Value') (Hom.constant _ _ store)) convert)).symm.trans ?_
  exact congrArg (fun function => SFinite.map function law) (Hom.ext fun _ => rfl)

private theorem raisedThunk_values {carried : Carried} {answer : Ty} {grade : Grade}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lower upper : Latent Effect answer}
    (below : Latent.le (ty := .thunk grade answer) (.pure, lower) (.reads, upper) = true)
    (returned : Preserves carried realize world answer lower upper ((thunk_le _ _ _ _).mp below).2) :
    Preserves carried realize world (.thunk grade answer) (.pure, lower) (.reads, upper) below := by
  intro context target targetSafe input source store related
  let part := ((thunk_le _ _ _ _).mp below).2
  let passed := Latent.passing carried.store lower
  let output : Val (passed :: carried.store :: context) (Latent.passing carried.store upper) :=
    value carried.store answer lower upper part (.var .head)
  have outputSafe : Safe output Measure.Set.univ := safe carried.store answer _ _ _ (Safe.var _)
  let body : Val (passed :: carried.store :: context)
      (.product (Latent.passing carried.store upper) carried.store) :=
    .pair output (.var (.tail .head))
  have bodySafe : Safe body Measure.Set.univ := Safe.pair outputSafe (Safe.var _)
  let called : Code (carried.store :: context) grade passed := .force (target.weaken carried.store)
  have calledSafe : Safe called Measure.Set.univ := Safe.force (Safe.rename _ _ targetSafe)
  let law := (Space.Monad.Laws.embed grade (Space.Types.space passed)).toFun
    (Safe.Meaning.meaning target targetSafe input)
  apply (values_readingThunk_iff realize world upper source _ store).mpr
  intro later above
  let convert : Hom (Space.Types.space passed) (Space.Types.space (Latent.passing carried.store upper)) :=
    Hom.comp (Safe.Meaning.meaning output outputSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (later, input)))
  have converts : ∀ family value next, Values carried realize world answer lower family value next →
      Values carried realize world answer upper family (convert value) next := by
    intro family value next held
    apply returned (context := passed :: carried.store :: context) (.var .head) (Safe.var _) (value, later, input) family next
    rw [Safe.Values.var_apply]
    exact held
  have first : Simulate.Square Simulate.Observation.equal realize world
      (Values carried realize world answer lower) (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space answer)) source)
      (PureSquare.keepLaw law) later :=
    (values_pureThunk_iff realize world lower source (Safe.Meaning.meaning target targetSafe input) store).mp
      related later above realize
  have mapped : Simulate.Square Simulate.Observation.equal realize world
      (Values carried realize world answer upper) (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space answer)) source)
      (Hom.comp (SFinite.map (Space.productMap convert (Hom.identity _))) (PureSquare.keepLaw law)) later :=
    square_mapTarget convert converts first
  have callAt : (Space.Monad.Laws.embed grade (Space.Types.space passed)).toFun
      (Safe.Meaning.meaning called calledSafe (later, input)) = law := by
    rw [Safe.Values.force_apply (target.weaken carried.store) calledSafe (Safe.rename _ _ targetSafe),
      weaken_at (extra := carried.store) target targetSafe later input]
  have mapAt : Hom.comp (Safe.Meaning.meaning body bodySafe)
        (Space.pair (Hom.identity _) (Hom.constant _ _ (later, input))) =
      Space.pair convert (Hom.constant _ _ later) := by
    refine Hom.ext fun value => ?_
    change Safe.Meaning.meaning body bodySafe (value, later, input) = (convert value, later)
    rw [Safe.Rules.pair_apply output (.var (.tail .head)) bodySafe outputSafe (Safe.var _), Safe.Values.var_apply]
    rfl
  have actualAt : (Space.Monad.Laws.embed grade
      (Space.Types.space (.product (Latent.passing carried.store upper) carried.store))).toFun
      ((Safe.Meaning.meaning (value carried.store (.thunk grade answer) (.pure, lower) (.reads, upper) below target)
        (safe carried.store (.thunk grade answer) (.pure, lower) (.reads, upper) below targetSafe) input).apply later) =
      SFinite.map (Space.pair convert (Hom.constant _ _ later)) law := by
    change (Space.Monad.Laws.embed grade
      (Space.Types.space (.product (Latent.passing carried.store upper) carried.store))).toFun
      ((Safe.Meaning.meaning (.lam (.thunk (mapCode grade called body)))
        (Safe.lam (Safe.thunk (mapCode_safe grade calledSafe bodySafe))) input).apply later) = _
    rw [Safe.Values.lam_apply (.thunk (mapCode grade called body))
      (Safe.lam (Safe.thunk (mapCode_safe grade calledSafe bodySafe)))
      (Safe.thunk (mapCode_safe grade calledSafe bodySafe)),
      Safe.Values.thunk_apply (mapCode grade called body) (Safe.thunk (mapCode_safe grade calledSafe bodySafe))
        (mapCode_safe grade calledSafe bodySafe),
      mapCode_embed grade called body calledSafe bodySafe (later, input), callAt, mapAt]
  intro observed
  refine square_targetAt (carried := carried) (realize := realize)
    (second := Hom.comp (Space.Monad.Laws.embed grade
      (Space.Types.space (.product (Latent.passing carried.store upper) carried.store)))
      (Safe.Meaning.meaning (value carried.store (.thunk grade answer) (.pure, lower) (.reads, upper) below target)
        (safe carried.store (.thunk grade answer) (.pure, lower) (.reads, upper) below targetSafe) input)) ?_ mapped
  exact (keepLaw_mapAt convert law later).trans actualAt.symm

private theorem readingArrow_values {carried : Carried} {argument answer : Ty}
    {realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))}
  {world : Simulate.World (Sound.StoreSpace carried.store)}
    {lowerGiven upperGiven : Latent Effect argument} {lowerReturned upperReturned : Latent Effect answer}
    (below : Latent.le (ty := .arrow argument answer)
      (.reads, lowerGiven, lowerReturned) (.reads, upperGiven, upperReturned) = true)
    (given : Preserves carried realize world argument upperGiven lowerGiven ((arrow_le _ _ _ _ _ _).mp below).2.1)
    (returned : Preserves carried realize world answer lowerReturned upperReturned ((arrow_le _ _ _ _ _ _).mp below).2.2) :
    Preserves carried realize world (.arrow argument answer)
      (.reads, lowerGiven, lowerReturned) (.reads, upperGiven, upperReturned) below := by
  intro context target targetSafe input source store related
  let parts := (arrow_le _ _ _ _ _ _).mp below
  let domain := Ty.product (Latent.passing carried.store upperGiven) carried.store
  let lowerOutput := Ty.product (Latent.passing carried.store lowerReturned) carried.store
  let upperOutput := Ty.product (Latent.passing carried.store upperReturned) carried.store
  let original : Hom (Space.Types.space (.product (Latent.passing carried.store lowerGiven) carried.store))
      (Space.Monad.laws .prob (Space.Types.space lowerOutput)) := Safe.Meaning.meaning target targetSafe input
  let givenCode : Val (domain :: context) (Latent.passing carried.store upperGiven) := .projectFirst (.var .head)
  have givenSafe : Safe givenCode Measure.Set.univ := Safe.projectFirst (Safe.var _)
  let argumentCode : Val (domain :: context) (Latent.passing carried.store lowerGiven) :=
    value carried.store argument _ _ parts.2.1 givenCode
  have argumentSafe : Safe argumentCode Measure.Set.univ := safe carried.store argument _ _ _ givenSafe
  let called : Code (domain :: context) .prob lowerOutput :=
    .force (.app (target.weaken domain) (.pair argumentCode (.projectSecond (.var .head))))
  have calledSafe : Safe called Measure.Set.univ :=
    Safe.force (Safe.app (Safe.rename _ _ targetSafe) (Safe.pair argumentSafe (Safe.projectSecond (Safe.var _))))
  let output : Val (lowerOutput :: domain :: context) (Latent.passing carried.store upperReturned) :=
    value carried.store answer _ _ parts.2.2 (.projectFirst (.var .head))
  have outputSafe : Safe output Measure.Set.univ := safe carried.store answer _ _ _ (Safe.projectFirst (Safe.var _))
  let body : Val (lowerOutput :: domain :: context) upperOutput := .pair output (.projectSecond (.var .head))
  have bodySafe : Safe body Measure.Set.univ := Safe.pair outputSafe (Safe.projectSecond (Safe.var _))
  apply (values_readingArrow_iff realize world upperGiven upperReturned source _ store).mpr
  intro later above family argument' argumentRelated
  have initialArgument : Values carried realize world argument upperGiven family
      (Safe.Meaning.meaning givenCode givenSafe ((argument', later), input)) later := by
    rw [Safe.Rules.projectFirst_apply (.var .head : Val (domain :: context) domain) givenSafe
      (Safe.var _), Safe.Values.var_apply]
    exact argumentRelated
  have convertedArgument := given givenCode givenSafe ((argument', later), input) family later initialArgument
  let argumentValue := Safe.Meaning.meaning argumentCode argumentSafe ((argument', later), input)
  let convert : Hom (Space.Types.space lowerOutput) (Space.Types.space (Latent.passing carried.store upperReturned)) :=
    Hom.comp (Safe.Meaning.meaning output outputSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ ((argument', later), input)))
  have converts : ∀ family value next, Values carried realize world answer lowerReturned family value next →
      Values carried realize world answer upperReturned family (convert (value, next)) next := by
    intro family value next held
    apply returned (context := lowerOutput :: domain :: context)
      (.projectFirst (.var .head)) (Safe.projectFirst (Safe.var _))
      ((value, next), (argument', later), input) family next
    rw [Safe.Rules.projectFirst_apply (.var .head : Val (lowerOutput :: domain :: context) lowerOutput)
      (Safe.projectFirst (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
    exact held
  have first : Simulate.Square Simulate.Observation.equal realize world
      (Values carried realize world answer lowerReturned) (Hom.comp (SFinite.unit _) (Values.applyFamily source family))
      (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space lowerOutput))
        (Hom.comp original (Space.pairLeft _ _ argumentValue))) later :=
    (values_readingArrow_iff realize world lowerGiven lowerReturned source original store).mp related
      later above family argumentValue convertedArgument
  have mapped : Simulate.Square Simulate.Observation.equal realize world
      (Values carried realize world answer upperReturned) (Hom.comp (SFinite.unit _) (Values.applyFamily source family))
      (Hom.comp (SFinite.map (Space.pair convert (Space.second _ _)))
        (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space lowerOutput))
          (Hom.comp original (Space.pairLeft _ _ argumentValue)))) later :=
    square_mapTargetAt convert converts first
  have callAt : Safe.Meaning.meaning called calledSafe ((argument', later), input) =
      original (argumentValue, later) := by
    rw [Safe.Values.force_apply (.app (target.weaken domain) (.pair argumentCode (.projectSecond (.var .head))))
      calledSafe (Safe.app (Safe.rename _ _ targetSafe) (Safe.pair argumentSafe (Safe.projectSecond (Safe.var _)))),
      Safe.Values.app_apply (target.weaken domain) (.pair argumentCode (.projectSecond (.var .head)))
        (Safe.app (Safe.rename _ _ targetSafe) (Safe.pair argumentSafe (Safe.projectSecond (Safe.var _))))
        (Safe.rename _ _ targetSafe) (Safe.pair argumentSafe (Safe.projectSecond (Safe.var _))),
      weaken_at (extra := domain) target targetSafe (argument', later) input,
      Safe.Rules.pair_apply argumentCode (.projectSecond (.var .head))
        (Safe.pair argumentSafe (Safe.projectSecond (Safe.var _))) argumentSafe (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply (.var .head : Val (domain :: context) domain)
        (Safe.projectSecond (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
    rfl
  have mapAt : Hom.comp (Safe.Meaning.meaning body bodySafe)
        (Space.pair (Hom.identity _) (Hom.constant _ _ ((argument', later), input))) =
      Space.pair convert (Space.second _ _) := by
    refine Hom.ext fun pair => ?_
    change Safe.Meaning.meaning body bodySafe (pair, (argument', later), input) = (convert pair, pair.2)
    rw [Safe.Rules.pair_apply output (.projectSecond (.var .head)) bodySafe outputSafe
      (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply (.var .head : Val (lowerOutput :: domain :: context) lowerOutput)
        (Safe.projectSecond (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
    rfl
  have actualAt : (Space.Monad.Laws.embed .prob (Space.Types.space upperOutput)).toFun
      ((Safe.Meaning.meaning (value carried.store (.arrow argument answer)
        (.reads, lowerGiven, lowerReturned) (.reads, upperGiven, upperReturned) below target)
        (safe carried.store (.arrow argument answer) (.reads, lowerGiven, lowerReturned)
          (.reads, upperGiven, upperReturned) below targetSafe) input).apply (argument', later)) =
      SFinite.map (Space.pair convert (Space.second _ _))
        ((Space.Monad.Laws.embed .prob (Space.Types.space lowerOutput)).toFun (original (argumentValue, later))) := by
    change (Space.Monad.Laws.embed .prob (Space.Types.space upperOutput)).toFun
      ((Safe.Meaning.meaning (.lam (.thunk (mapCode .prob called body)))
        (Safe.lam (Safe.thunk (mapCode_safe .prob calledSafe bodySafe))) input).apply (argument', later)) = _
    rw [Safe.Values.lam_apply (.thunk (mapCode .prob called body))
      (Safe.lam (Safe.thunk (mapCode_safe .prob calledSafe bodySafe)))
      (Safe.thunk (mapCode_safe .prob calledSafe bodySafe)),
      Safe.Values.thunk_apply (mapCode .prob called body) (Safe.thunk (mapCode_safe .prob calledSafe bodySafe))
        (mapCode_safe .prob calledSafe bodySafe),
      mapCode_embed .prob called body calledSafe bodySafe ((argument', later), input), callAt, mapAt]
  intro observed
  refine square_targetAt (carried := carried) (realize := realize)
    (second := Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space upperOutput))
      (Hom.comp (Safe.Meaning.meaning (value carried.store (.arrow argument answer)
        (.reads, lowerGiven, lowerReturned) (.reads, upperGiven, upperReturned) below target)
        (safe carried.store (.arrow argument answer) (.reads, lowerGiven, lowerReturned)
          (.reads, upperGiven, upperReturned) below targetSafe) input) (Space.pairLeft _ _ argument'))) ?_ mapped
  exact actualAt.symm

private theorem preserves (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store)) :
    (ty : Ty) → (lower upper : Latent Effect ty) → (below : lower.le upper = true) →
      Preserves carried realize world ty lower upper below
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .real _, _, _, _ | .index _, _, _, _ | .data .., _, _, _ => by
      intro target targetSafe input source store related
      exact related
  | .product left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below =>
      product_values below
        (preserves carried realize world left lowerFirst upperFirst ((product_le _ _ _ _).mp below).1)
        (preserves carried realize world right lowerSecond upperSecond ((product_le _ _ _ _).mp below).2)
  | .sum left right, (lowerFirst, lowerSecond), (upperFirst, upperSecond), below =>
      sum_values below
        (preserves carried realize world left lowerFirst upperFirst ((sum_le _ _ _ _).mp below).1)
        (preserves carried realize world right lowerSecond upperSecond ((sum_le _ _ _ _).mp below).2)
  | .tensor shape element, lower, upper, below => by
      have parts := (tensor_le (shape := shape) (element := element) lower upper).mp below
      have same := le_antisymm element lower upper parts.1 parts.2
      cases same
      intro target targetSafe input source store related
      exact related
  | .arrow argument answer, (.pure, lowerGiven, lowerReturned), (.pure, upperGiven, upperReturned), below =>
      pureArrow_values below
        (preserves carried realize world argument upperGiven lowerGiven ((arrow_le _ _ _ _ _ _).mp below).2.1)
        (preserves carried realize world answer lowerReturned upperReturned ((arrow_le _ _ _ _ _ _).mp below).2.2)
  | .arrow argument answer, (.pure, lowerGiven, lowerReturned), (.reads, upperGiven, upperReturned), below =>
      raisedArrow_values below
        (preserves carried realize world argument upperGiven lowerGiven ((arrow_le _ _ _ _ _ _).mp below).2.1)
        (preserves carried realize world answer lowerReturned upperReturned ((arrow_le _ _ _ _ _ _).mp below).2.2)
  | .arrow argument answer, (.reads, lowerGiven, lowerReturned), (.reads, upperGiven, upperReturned), below =>
      readingArrow_values below
        (preserves carried realize world argument upperGiven lowerGiven ((arrow_le _ _ _ _ _ _).mp below).2.1)
        (preserves carried realize world answer lowerReturned upperReturned ((arrow_le _ _ _ _ _ _).mp below).2.2)
  | .arrow argument answer, (.reads, lowerGiven, lowerReturned), (.pure, upperGiven, upperReturned), below => by
      have impossible := ((arrow_le _ _ _ _ _ _).mp below).1
      cases impossible
  | .thunk grade answer, (.pure, lower), (.pure, upper), below =>
      pureThunk_values below (preserves carried realize world answer lower upper ((thunk_le _ _ _ _).mp below).2)
  | .thunk grade answer, (.pure, lower), (.reads, upper), below =>
      raisedThunk_values below (preserves carried realize world answer lower upper ((thunk_le _ _ _ _).mp below).2)
  | .thunk grade answer, (.reads, lower), (.reads, upper), below =>
      readingThunk_values below (preserves carried realize world answer lower upper ((thunk_le _ _ _ _).mp below).2)
  | .thunk grade answer, (.reads, lower), (.pure, upper), below => by
      have impossible := ((thunk_le _ _ _ _).mp below).1
      cases impossible
termination_by structural ty _ _ _ => ty

theorem values (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (ty : Ty) (lower upper : Latent Effect ty) (below : lower.le upper = true)
    {context : Ctx} (target : Val context (Latent.passing carried.store lower))
    (targetSafe : Safe target Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) (store : (Sound.StoreSpace carried.store).Carrier)
    (related : Values carried realize world ty lower source (Safe.Meaning.meaning target targetSafe input) store) :
    Values carried realize world ty upper source
      (Safe.Meaning.meaning (value carried.store ty lower upper below target)
        (safe carried.store ty lower upper below targetSafe) input) store :=
  preserves carried realize world ty lower upper below target targetSafe input source store related

theorem preservesV (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (ty : Ty) (lower upper : Latent Effect ty) (below : lower.le upper = true)
    {context : Ctx} (target : Val context (Latent.passing carried.store lower))
    (targetSafe : Safe target Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) (store : (Sound.StoreSpace carried.store).Carrier)
    (related : V carried realize world lower rfl source (Safe.Meaning.meaning target targetSafe input) store) :
    V carried realize world upper rfl source
      (Safe.Meaning.meaning (value carried.store ty lower upper below target)
        (safe carried.store ty lower upper below targetSafe) input) store :=
  values carried realize world ty lower upper below target targetSafe input source store related

end RePPL.Ch.Meaning.Memo.Translate.Coercion
