module

public import RePPL.Ch.Meaning.Space.Monad
public import RePPL.Ch.Meaning.FirstOrder.List
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The meaning of `foldM`

`foldM initial step rows` means the initial law bound against the rest of the
fold. The rest is a kernel from states to laws, folded over the decoded list:
the empty rest returns its state, and an element's rest runs the step at that
element and state, then the rest of the list. It is `FirstOrder.List.foldHom`
into the exponential, so the whole fold is a morphism of its parameter.
-/

namespace RePPL.Ch.Meaning.Space.Fold

open Probability Probability.QuasiBorel

variable {parameter state : QuasiBorel.Space Types.randomSource} {element : Syntax.Type.Ty}

/-- The rest of a fold: a kernel from states to laws of a grade. -/
noncomputable abbrev Rest (grade : Syntax.Type.Grade) (state : QuasiBorel.Space Types.randomSource) :
    QuasiBorel.Space Types.randomSource :=
  QuasiBorel.Space.exponential state (Monad.laws grade state)

/-- The rest at the end of the list: the Dirac law at the state. -/
@[trust_claim] noncomputable def done (grade : Syntax.Type.Grade) :
    Hom parameter (Rest grade state) :=
  QuasiBorel.Space.curry
    (Hom.comp (Monad.Laws.unit grade state) (QuasiBorel.Space.second parameter state))

/-- An element's rest: the step at the element and the state, then the rest of
the list. -/
@[trust_claim] noncomputable def cons (grade : Syntax.Type.Grade)
    (step : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state)) :
    Hom (QuasiBorel.Space.product (Types.space element)
        (QuasiBorel.Space.product (Rest grade state) parameter))
      (Rest grade state) :=
  QuasiBorel.Space.curry
    (Monad.Laws.bindContext grade
      (Hom.comp step
        (QuasiBorel.Space.pair
          (Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))
          (QuasiBorel.Space.pair (QuasiBorel.Space.second _ _)
            (Hom.comp (QuasiBorel.Space.second _ _)
              (Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.first _ _))))))
      (Hom.comp (QuasiBorel.Space.evaluate state (Monad.laws grade state))
        (QuasiBorel.Space.pair
          (Hom.comp (QuasiBorel.Space.first _ _)
            (Hom.comp (QuasiBorel.Space.second _ _)
              (Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))))
          (QuasiBorel.Space.second _ _))))

/-- The rest of the fold over a list, at a parameter. -/
@[trust_claim] noncomputable def rest (grade : Syntax.Type.Grade)
    (step : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state)) :
    Hom (QuasiBorel.Space.product (Types.space (.list element)) parameter) (Rest grade state) :=
  FirstOrder.List.foldHom (done grade) (cons grade step)

/-- The fold: the initial law, then the rest of the fold over the rows. -/
@[trust_claim] noncomputable def foldM (grade : Syntax.Type.Grade)
    (initial : Hom parameter (Monad.laws grade state))
    (rows : Hom parameter (Types.space (.list element)))
    (step : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state)) :
    Hom parameter (Monad.laws grade state) :=
  Monad.Laws.bindContext grade initial
    (Hom.comp (QuasiBorel.Space.evaluate state (Monad.laws grade state))
      (QuasiBorel.Space.pair
        (Hom.comp (rest grade step)
          (QuasiBorel.Space.pair (Hom.comp rows (QuasiBorel.Space.first _ _))
            (QuasiBorel.Space.first _ _)))
        (QuasiBorel.Space.second _ _)))

@[trust_claim] theorem done_apply (grade : Syntax.Type.Grade) (point : parameter.Carrier)
    (current : state.Carrier) :
    done (parameter := parameter) (state := state) grade point current =
      Monad.Laws.unit grade state current :=
  rfl

@[trust_claim] theorem cons_apply (grade : Syntax.Type.Grade)
    (step : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state))
    (head : (Types.space element).Carrier) (tail : (Rest grade state).Carrier)
    (point : parameter.Carrier) (current : state.Carrier) :
    cons grade step (head, (tail, point)) current =
      Monad.Laws.bind grade (step (head, (current, point))) tail := by
  rw [cons, QuasiBorel.Space.curry_apply, Monad.Laws.bindContext_apply]
  rfl

/-- The rest at a list is the right fold of the elements' rests over the
decoded list. -/
@[trust_claim] theorem rest_apply (grade : Syntax.Type.Grade)
    (step : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state))
    (values : (Types.space (.list element)).Carrier) (point : parameter.Carrier) :
    rest grade step (values, point) =
      (FirstOrder.List.decode values).foldr
        (fun head tail => cons grade step (head, (tail, point))) (done grade point) :=
  FirstOrder.List.foldHom_apply _ _ values point

/-- The fold at a parameter binds the initial law against the rest at the
rows. -/
@[trust_claim] theorem foldM_apply (grade : Syntax.Type.Grade)
    (initial : Hom parameter (Monad.laws grade state))
    (rows : Hom parameter (Types.space (.list element)))
    (step : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state))
    (point : parameter.Carrier) :
    foldM grade initial rows step point =
      Monad.Laws.bind grade (initial point) (rest grade step (rows point, point)) := by
  rw [foldM, Monad.Laws.bindContext_apply]
  rfl

/-- Folds whose parts agree at a parameter agree there. -/
@[trust_claim] theorem foldM_congr_at (grade : Syntax.Type.Grade)
    {other : QuasiBorel.Space Types.randomSource}
    {firstInitial : Hom parameter (Monad.laws grade state)}
    {secondInitial : Hom other (Monad.laws grade state)}
    {firstRows : Hom parameter (Types.space (.list element))}
    {secondRows : Hom other (Types.space (.list element))}
    {firstStep : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state parameter)) (Monad.laws grade state)}
    {secondStep : Hom (QuasiBorel.Space.product (Types.space element)
      (QuasiBorel.Space.product state other)) (Monad.laws grade state)}
    {firstPoint : parameter.Carrier} {secondPoint : other.Carrier}
    (initials : firstInitial firstPoint = secondInitial secondPoint)
    (rowsAgree : firstRows firstPoint = secondRows secondPoint)
    (steps : ∀ head current,
      firstStep (head, (current, firstPoint)) = secondStep (head, (current, secondPoint))) :
    foldM grade firstInitial firstRows firstStep firstPoint =
      foldM grade secondInitial secondRows secondStep secondPoint := by
  rw [foldM_apply, foldM_apply, initials, rowsAgree, rest_apply, rest_apply]
  congr 1
  generalize FirstOrder.List.decode (secondRows secondPoint) = values
  induction values with
  | nil => rfl
  | cons head values holds =>
      refine Hom.ext fun current => ?_
      rw [List.foldr_cons, List.foldr_cons, cons_apply, cons_apply, steps, holds]

end RePPL.Ch.Meaning.Space.Fold
