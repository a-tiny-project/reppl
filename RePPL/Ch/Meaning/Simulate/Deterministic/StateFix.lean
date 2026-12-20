module

public import RePPL.Ch.Meaning.Simulate.Deterministic.Least

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Simulate.Deterministic

open Probability Probability.QuasiBorel

variable {Loop Loop' Answer Answer' : Space.{0, 0} SFinite.realSource}

noncomputable def beside (space : Space.{0, 0} SFinite.realSource) : Hom space (Space.product space Hidden) :=
  Space.pair (Hom.identity space) (Hom.constant space Hidden ())

theorem reconstruct (law : SFinite.Law (Space.product Answer Hidden)) :
    SFinite.map (beside Answer) (SFinite.map (Space.first Answer Hidden) law) = law := by
  rw [← Hom.comp_apply, ← SFinite.map_comp]
  have identity : Hom.comp (beside Answer) (Space.first Answer Hidden) = Hom.identity _ :=
    Hom.ext fun point => by cases point.2; rfl
  rw [identity, SFinite.map_id]
  rfl

theorem loopStep_familyTarget (step : SFinite.FamilyHom Loop (Space.sum Loop Answer)) :
    loopStep (familyTarget step) =
      Hom.comp (SFinite.map (Space.sumMap (beside Loop) (beside Answer))) (familySource step) := by
  apply Hom.ext
  intro point
  change SFinite.bind (SFinite.map (beside (Space.sum Loop Answer)) (step point.1))
      (Hom.comp (SFinite.unit _) distribute) =
    SFinite.map (Space.sumMap (beside Loop) (beside Answer)) (step point.1)
  rw [SFinite.bind_map]
  apply congrArg (fun continuation => SFinite.bind (step point.1) continuation)
  apply Hom.ext
  intro outcome
  cases outcome <;> rfl

theorem target_loop (step : SFinite.FamilyHom Loop (Space.sum Loop Answer)) (initial : Loop.Carrier) :
    SFinite.least (SFinite.stateLoop (loopStep (familyTarget step))) (initial, ()) =
      SFinite.map (beside Answer) (SFinite.least (SFinite.stateLoop step) initial) := by
  have square := FamilySquare.least (decode := Space.first Answer Hidden)
    (states := fun (current : Loop.Carrier) (current' : (Space.product Loop Hidden).Carrier) => current = current'.1)
    (SFinite.stateLoop step) (SFinite.stateLoop (loopStep (familyTarget step))) (fun n squares => by
      apply FamilySquare.of_at
      intro current current' related
      subst current
      apply of_map
      change SFinite.map (Space.first Answer Hidden)
          (SFinite.bind ((loopStep (familyTarget step)) current')
            (Space.copair (SFinite.unroll (SFinite.stateLoop (loopStep (familyTarget step))) n)
              (SFinite.unit _))) =
        SFinite.bind (step current'.1)
          (Space.copair (SFinite.unroll (SFinite.stateLoop step) n) (SFinite.unit _))
      rw [congrArg (fun family : SFinite.FamilyHom (Space.product Loop Hidden)
          (Space.sum (Space.product Loop Hidden) (Space.product Answer Hidden)) => family current')
        (loopStep_familyTarget step), Hom.comp_apply, SFinite.map_bind, SFinite.bind_map]
      apply SFinite.bind_congr rfl
      intro outcome
      cases outcome with
      | inl moved => exact map_of (squares.at moved (moved, ()) rfl)
      | inr done => exact SFinite.map_pure (Space.first Answer Hidden) (done, ()))
  have projected := map_of (square.at initial (initial, ()) rfl)
  exact (reconstruct _).symm.trans (congrArg (SFinite.map (beside Answer)) projected)

theorem realizes_sum {decodeState : Hom Loop' Loop} {decodeAnswer : Hom Answer' Answer}
    {source : Hom Hidden (Space.sum Loop Answer)} {target : (Space.sum Loop' Answer').Carrier}
    {hidden : Hidden.Carrier}
    (relates : Realizes (State := Hidden) (value (Space.sumMap decodeState decodeAnswer)) source target hidden) :
    sumRelation (Realizes (State := Hidden) (value decodeState)) (Realizes (State := Hidden) (value decodeAnswer)) source target hidden := by
  cases target with
  | inl moved =>
      left
      refine ⟨Hom.constant Hidden Loop (decodeState moved), moved, rfl, ?_, ?_⟩
      · exact relates.trans (Hom.ext fun _ => rfl)
      · exact Hom.ext fun _ => rfl
  | inr done =>
      right
      refine ⟨Hom.constant Hidden Answer (decodeAnswer done), done, rfl, ?_, ?_⟩
      · exact relates.trans (Hom.ext fun _ => rfl)
      · exact Hom.ext fun _ => rfl

theorem stateFix (decodeState : Hom Loop' Loop) (decodeAnswer : Hom Answer' Answer)
    (step : SFinite.FamilyHom Loop (Space.sum Loop Answer))
    (step' : SFinite.FamilyHom Loop' (Space.sum Loop' Answer'))
    (steps : ∀ current current', current = decodeState current' →
      Square (Space.sumMap decodeState decodeAnswer) (step current) (step' current'))
    {initial : Loop.Carrier} {initial' : Loop'.Carrier} (relates : initial = decodeState initial') :
    Square decodeAnswer (SFinite.least (SFinite.stateLoop step) initial)
      (SFinite.least (SFinite.stateLoop step') initial') := by
  have stepSquare : ∀ current current' hidden,
      (World.trivial Hidden).le () hidden → Realizes (State := Hidden) (value decodeState) current current' hidden →
      Simulate.Square Observation.equal (SFinite.unit Hidden) (World.trivial Hidden)
        (sumRelation (Realizes (State := Hidden) (value decodeState)) (Realizes (State := Hidden) (value decodeAnswer)))
        (Hom.comp (familySource step) (Space.pair current (Hom.identity Hidden)))
        (Hom.comp (familyTarget step') (Space.pairLeft Loop' Hidden current')) hidden := by
    intro current current' hidden _ related
    subst current
    cases hidden
    apply Simulate.Square.mono
      (values := Realizes (State := Hidden) (value (Space.sumMap decodeState decodeAnswer)))
      (fun _ _ _ related => realizes_sum related)
    intro Observed continuation continuation' paired
    exact steps (decodeState current') current' rfl continuation continuation' paired
  have initialRelated : Realizes (State := Hidden) (value decodeState) (Hom.constant Hidden Loop initial) initial' () := by
    subst initial
    exact Hom.ext fun _ => rfl
  have sourceEqual :
      Hom.comp (SFinite.least (SFinite.stateLoop (SFinite.carried (familySource step))))
        (Space.pair (Hom.constant Hidden Loop initial) (Hom.identity Hidden)) =
      Deterministic.source (SFinite.least (SFinite.stateLoop step) initial) := by
    apply Hom.ext
    intro hidden
    cases hidden
    exact (congrArg (fun family : SFinite.FamilyHom Loop Answer => family initial)
      (SFinite.least_carried (familySource step) ())).symm
  have targetEqual :
      Hom.comp (SFinite.least (SFinite.stateLoop (loopStep (familyTarget step'))))
        (Space.pairLeft Loop' Hidden initial') =
      Deterministic.target (SFinite.least (SFinite.stateLoop step') initial') := by
    apply Hom.ext
    intro hidden
    cases hidden
    exact target_loop step' initial'
  unfold Square
  rw [← sourceEqual, ← targetEqual]
  intro Observed continuation continuation' paired
  exact Simulate.Square.stateFix stepSquare initialRelated continuation continuation' paired

end RePPL.Ch.Meaning.Simulate.Deterministic
