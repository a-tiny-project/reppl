module

public import RePPL.Ch.Meaning.Simulate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Simulate.Deterministic

open Probability Probability.QuasiBorel

abbrev Hidden : Space.{0, 0} SFinite.realSource := Space.terminal SFinite.realSource

variable {Value Value' : Space.{0, 0} SFinite.realSource}

noncomputable def source (law : SFinite.Law Value) : Hom Hidden (SFinite.object Value) :=
  Hom.constant _ _ law

noncomputable def target (law : SFinite.Law Value') :
    Hom Hidden (SFinite.object (Space.product Value' Hidden)) :=
  Hom.constant _ _
    (SFinite.map (Space.pair (Hom.identity Value') (Hom.constant Value' Hidden ())) law)

noncomputable def value (realize : Hom Value' Value) : Hom (Space.product Value' Hidden) Value :=
  Hom.comp realize (Space.first Value' Hidden)

def Square (realize : Hom Value' Value) (law : SFinite.Law Value) (law' : SFinite.Law Value') : Prop :=
  Simulate.Square Observation.equal (SFinite.unit Hidden) (World.trivial Hidden)
    (Realizes (value realize)) (source law) (target law') ()

theorem of_map {realize : Hom Value' Value} {law : SFinite.Law Value}
    {law' : SFinite.Law Value'} (agrees : SFinite.map realize law' = law) :
    Square realize law law' := by
  intro Observed continuation continuation' related
  unfold sourceRun targetRun
  change SFinite.bind (SFinite.pure Hidden ()) _ = SFinite.bind _ _
  rw [SFinite.pure_bind, SFinite.bindContext_apply]
  change SFinite.bind law (Space.curry (Hom.comp continuation (Space.swap Hidden Value)) ()) =
    SFinite.bind (SFinite.map (Space.pair (Hom.identity Value') (Hom.constant Value' Hidden ())) law')
      continuation'
  rw [← agrees, SFinite.bind_map, SFinite.bind_map]
  apply SFinite.bind_congr rfl
  intro point
  have atPoint := related (Hom.constant Hidden Value (realize point)) point () True.intro
    (Hom.ext fun _ => rfl)
  change SFinite.bind (SFinite.pure Hidden ()) _ = _ at atPoint
  rw [SFinite.pure_bind] at atPoint
  exact atPoint

theorem map_of {realize : Hom Value' Value} {law : SFinite.Law Value}
    {law' : SFinite.Law Value'} (square : Square realize law law') :
    SFinite.map realize law' = law := by
  let continuation : Hom (Space.product Value Hidden) (SFinite.object Value) :=
    Hom.comp (SFinite.unit Value) (Space.first Value Hidden)
  let continuation' : Hom (Space.product Value' Hidden) (SFinite.object Value) :=
    Hom.comp (SFinite.unit Value) (value realize)
  have related : Related Observation.equal (SFinite.unit Hidden) (World.trivial Hidden)
      (Realizes (value realize)) () continuation continuation' := by
    intro sourceValue targetValue state _ relates
    subst relates
    change SFinite.bind (SFinite.pure Hidden state) _ = SFinite.pure Value (realize targetValue)
    exact SFinite.pure_bind state _
  have sourceRunEq : sourceRun (SFinite.unit Hidden) (source law) continuation () = law := by
    unfold sourceRun
    change SFinite.bind (SFinite.pure Hidden ()) _ = law
    rw [SFinite.pure_bind, SFinite.bindContext_apply]
    exact SFinite.bind_unit law
  have targetRunEq : targetRun (target law') continuation' () = SFinite.map realize law' := by
    unfold targetRun
    change SFinite.bind (SFinite.map
      (Space.pair (Hom.identity Value') (Hom.constant Value' Hidden ())) law') continuation' = _
    rw [SFinite.bind_map]
    rfl
  exact (sourceRunEq.symm.trans ((square continuation continuation' related).trans targetRunEq)).symm

theorem bind {Bound Bound' : Space.{0, 0} SFinite.realSource}
    {realizeBound : Hom Bound' Bound} {realizeValue : Hom Value' Value}
    {first : SFinite.Law Bound} {first' : SFinite.Law Bound'}
    {rest : Hom Bound (SFinite.object Value)} {rest' : Hom Bound' (SFinite.object Value')}
    (firstSquare : Square realizeBound first first')
    (restSquare : ∀ point, Square realizeValue (rest (realizeBound point)) (rest' point)) :
    Square realizeValue (SFinite.bind first rest) (SFinite.bind first' rest') := by
  let decorate : Hom Value' (Space.product Value' Hidden) :=
    Space.pair (Hom.identity Value') (Hom.constant Value' Hidden ())
  let after : Hom (Space.product Bound' Hidden) (SFinite.object (Space.product Value' Hidden)) :=
    Hom.comp (SFinite.map decorate) (Hom.comp rest' (Space.first Bound' Hidden))
  have composed : Simulate.Square Observation.equal (SFinite.unit Hidden) (World.trivial Hidden)
      (Realizes (value realizeValue))
      (SFinite.bindContext (source first) (Hom.comp rest (Space.second Hidden Bound)))
      (Hom.comp (SFinite.extend after) (target first')) () := Simulate.Square.bind firstSquare
    (rest := Hom.comp rest (Space.second Hidden Bound)) (rest' := after)
    (fun point point' state _ relates => by
      subst relates
      cases state
      exact restSquare point')
  have sourceEq : SFinite.bindContext (source first)
      (Hom.comp rest (Space.second Hidden Bound)) = source (SFinite.bind first rest) := by
    apply Hom.ext
    intro state
    rw [SFinite.bindContext_apply]
    rfl
  have targetEq : Hom.comp (SFinite.extend after) (target first') =
      target (SFinite.bind first' rest') := by
    apply Hom.ext
    intro state
    change SFinite.bind (SFinite.map _ first') after = SFinite.map decorate (SFinite.bind first' rest')
    rw [SFinite.bind_map, SFinite.map_bind]
    rfl
  intro Observed continuation continuation' related
  change Observation.equal.holds
    (sourceRun (SFinite.unit Hidden) (source (SFinite.bind first rest)) continuation ())
    (targetRun (target (SFinite.bind first' rest')) continuation' ())
  rw [← sourceEq, ← targetEq]
  exact composed continuation continuation' related

end RePPL.Ch.Meaning.Simulate.Deterministic
