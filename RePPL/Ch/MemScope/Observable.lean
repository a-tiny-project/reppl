module

public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Fold.Laws
public import Probability.QuasiBorel.SFinite.Scale
public import Probability.Measure.Kernel.ObservablePrefix

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Observable.Fold
open Probability Probability.QuasiBorel
variable {context : Syntax.Core.Ctx} {state item : Syntax.Type.Ty} {grade : Syntax.Type.Grade}

theorem rest_val_prefixFold (step : Syntax.Core.Code (item :: state :: context) grade state)
    (stepSafe : Meaning.Safe step Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier)
    (values visited : List (Meaning.Space.Types.space item).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier) :
    (Meaning.Fold.Rule.Fold.rest step stepSafe input values point).val =
      Measure.Kernel.prefixFold
        (fun _ y => SFinite.toKernel (Meaning.Fold.Rule.Fold.stepKernel step stepSafe input y))
        visited values point := by
  induction values generalizing visited point with
  | nil => rfl
  | cons y values induction =>
      rw [Meaning.Fold.Rule.Fold.rest_cons, SFinite.bind_val, Measure.Kernel.prefixFold_cons,
        Measure.Kernel.comp_apply]
      apply congrArg (Measure.Measure.bind _)
      apply Measure.Kernel.ext
      intro next
      exact induction (visited ++ [y]) next

theorem foldM_val_prefixFold (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (item :: state :: context) grade state)
    (ys : Syntax.Core.Val context (.list item))
    (sourceSafe : Meaning.Safe (Syntax.Core.Code.foldM initial step ys) Measure.Set.univ)
    (initialSafe : Meaning.Safe initial Measure.Set.univ)
    (stepSafe : Meaning.Safe step Measure.Set.univ) (ysSafe : Meaning.Safe ys Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space state)
        (Meaning.Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step ys) sourceSafe
          input)).val =
      (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space state)
          (Meaning.Safe.Meaning.meaning initial initialSafe input)).val.bind
        (Measure.Kernel.prefixFold
          (fun _ y => SFinite.toKernel (Meaning.Fold.Rule.Fold.stepKernel step stepSafe input y)) []
          (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input))) := by
  rw [Meaning.Fold.Rule.foldM_embed initial step ys sourceSafe initialSafe stepSafe ysSafe input,
    SFinite.bind_val]
  apply congrArg (Measure.Measure.bind _)
  apply Measure.Kernel.ext
  intro point
  exact rest_val_prefixFold step stepSafe input _ [] point

end RePPL.Ch.MemScope.Observable.Fold

namespace RePPL.Ch.MemScope.Observable.MemScope
open Probability Probability.QuasiBorel
variable {context : Syntax.Core.Ctx} {state : Syntax.Type.Ty}

theorem effect_return_apply (effect : Syntax.Core.Code context .sfin .unit)
    (value : Syntax.Core.Val context state) (effectSafe : Meaning.Safe effect Measure.Set.univ)
    (valueSafe : Meaning.Safe value Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (.bind effect (.lift (.ret (value.weaken .unit))))
        (Meaning.Safe.bind effectSafe
          (Meaning.Safe.lift (Meaning.Safe.ret
            (Meaning.Safe.rename value (Syntax.Binding.Renaming.weaken .unit) valueSafe))))
        input =
      SFinite.scale (Meaning.Space.Types.space state)
        (SFinite.mass (Meaning.Space.Types.space .unit)
            (Meaning.Safe.Meaning.meaning effect effectSafe input),
          SFinite.pure (Meaning.Space.Types.space state)
            (Meaning.Safe.Meaning.meaning value valueSafe input)) := by
  refine (Meaning.Fold.Laws.bind_sfin_everywhere effect _ _ effectSafe
      (Meaning.Safe.lift (Meaning.Safe.ret
        (Meaning.Safe.rename value (Syntax.Binding.Renaming.weaken .unit) valueSafe)))
      input).trans
    ?_
  have after : Hom.comp
        (Meaning.Safe.Meaning.meaning (.lift (.ret (value.weaken .unit)))
          (Meaning.Safe.lift (Meaning.Safe.ret
            (Meaning.Safe.rename value (Syntax.Binding.Renaming.weaken .unit) valueSafe))))
        (Space.pair (Hom.identity _) (Hom.constant _ _ input)) =
      Hom.constant (Meaning.Space.Types.space .unit)
        (SFinite.object (Meaning.Space.Types.space state))
        (SFinite.pure (Meaning.Space.Types.space state)
          (Meaning.Safe.Meaning.meaning value valueSafe input)) := by
    apply Hom.ext
    intro unitValue
    refine (Meaning.Safe.Rules.lift_ret_apply (value.weaken .unit)
        (Meaning.Safe.lift (Meaning.Safe.ret
          (Meaning.Safe.rename value (Syntax.Binding.Renaming.weaken .unit) valueSafe)))
        (Meaning.Safe.rename value (Syntax.Binding.Renaming.weaken .unit) valueSafe)
        (unitValue, input)).trans
      ?_
    exact congrArg (SFinite.pure (Meaning.Space.Types.space state))
      (Meaning.Safe.Meaning.rename_at value valueSafe (Syntax.Binding.Renaming.weaken .unit)
        (Meaning.Safe.rename value (Syntax.Binding.Renaming.weaken .unit) valueSafe)
        (unitValue, input) input (fun _ => rfl))
  refine (congrArg (SFinite.bind (Meaning.Safe.Meaning.meaning effect effectSafe input))
      after).trans
    ?_
  rw [SFinite.bind_const]

theorem bind_effect_return_measure (draw : Syntax.Core.Code context .sfin state)
    (effect : Syntax.Core.Code (state :: context) .sfin .unit)
    (drawSafe : Meaning.Safe draw Measure.Set.univ)
    (effectSafe : Meaning.Safe effect Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier)
    (weight : (Meaning.Space.Types.space state).Carrier → Real.ENNReal)
    (weightMeasurable : Measure.ENNRealMeasurable (Meaning.Space.Types.space state).toMeasurable
      weight)
    (weightReads : ∀ next,
      SFinite.mass (Meaning.Space.Types.space .unit)
          (Meaning.Safe.Meaning.meaning effect effectSafe (next, input)) = weight next) :
    (Meaning.Safe.Meaning.meaning (.bind draw (.bind effect (.lift (.ret (.var (.tail .head))))))
        (Meaning.Safe.bind drawSafe
          (Meaning.Safe.bind effectSafe
            (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.var _)))))
        input).val =
      (Meaning.Safe.Meaning.meaning draw drawSafe input).val.bind
        (Measure.Kernel.score weight weightMeasurable) := by
  have innerSafe : Meaning.Safe (.bind effect (.lift (.ret (.var (.tail .head)))))
      Measure.Set.univ :=
    Meaning.Safe.bind effectSafe (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.var _)))
  rw [Meaning.Fold.Laws.bind_sfin_everywhere draw _ _ drawSafe innerSafe input, SFinite.bind_val]
  apply congrArg (Measure.Measure.bind _)
  apply Measure.Kernel.ext
  intro next
  change (Meaning.Safe.Meaning.meaning (.bind effect (.lift (.ret ((.var .head : Syntax.Core.Val (state :: context) state).weaken .unit))))
    innerSafe (next, input)).val = _
  rw [effect_return_apply effect (.var .head) effectSafe (Meaning.Safe.var _) (next, input),
    weightReads, Meaning.Safe.Values.var_apply, SFinite.scale_val, SFinite.pure_val]
  rfl

end RePPL.Ch.MemScope.Observable.MemScope

namespace RePPL.Ch.MemScope.Observable.MemScope
open Probability Probability.QuasiBorel
variable {context : Syntax.Core.Ctx} {state item : Syntax.Type.Ty} {α : Type}
  {visible : Measure.Space α}

theorem foldM_visible_evidence (initial : Syntax.Core.Code context .sfin state)
    (draw : Syntax.Core.Code (item :: state :: context) .sfin state)
    (effect : Syntax.Core.Code (state :: item :: state :: context) .sfin .unit)
    (ys : Syntax.Core.Val context (.list item))
    (initialSafe : Meaning.Safe initial Measure.Set.univ)
    (drawSafe : Meaning.Safe draw Measure.Set.univ)
    (effectSafe : Meaning.Safe effect Measure.Set.univ) (ysSafe : Meaning.Safe ys Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier)
    (certificate : Measure.Kernel.ObservablePrefix (Meaning.Space.Types.space state).toMeasurable
      visible (Meaning.Space.Types.space item).Carrier)
    (modelReads : ∀ visited y,
      certificate.model visited y =
        SFinite.toKernel (Meaning.Fold.Rule.Fold.stepKernel draw drawSafe input y))
    (increment : (Meaning.Space.Types.space item).Carrier → α → Real.ENNReal)
    (incrementMeasurable : ∀ y, Measure.ENNRealMeasurable visible (increment y))
    (effectReads : ∀ y point next,
      SFinite.mass (Meaning.Space.Types.space .unit)
          (Meaning.Safe.Meaning.meaning effect effectSafe (next, y, point, input)) =
        increment y (certificate.view next))
    (evidence : List (Meaning.Space.Types.space item).Carrier → α → Real.ENNReal)
    (evidenceMeasurable : ∀ visited, Measure.ENNRealMeasurable visible (evidence visited))
    (empty : evidence [] = fun _ => Real.ENNReal.one)
    (frame : ∀ visited y remaining,
      Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input) =
          visited ++ y :: remaining →
        ∀ point,
          (certificate.delivered visited y point).AEEq (evidence visited)
            (fun _ => evidence visited point))
    (recurrence : ∀ visited y remaining,
      Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input) =
          visited ++ y :: remaining →
        ∀ point,
          (certificate.delivered visited y point).AEEq (evidence (visited ++ [y]))
            (fun output => Real.ENNReal.mul (evidence visited output) (increment y output)))
    (deliveredStart : Measure.Measure visible)
    (initialReads : (Meaning.Safe.Meaning.meaning initial initialSafe input).val =
      deliveredStart.bind (certificate.residual [])) :
    let scoredStep : Syntax.Core.Code (item :: state :: context) .sfin state :=
      .bind draw (.bind effect (.lift (.ret (.var (.tail .head)))))
    ∀ sourceSafe : Meaning.Safe (Syntax.Core.Code.foldM initial scoredStep ys) Measure.Set.univ,
      (Meaning.Safe.Meaning.meaning (Syntax.Core.Code.foldM initial scoredStep ys) sourceSafe
            input).val.map
          certificate.view certificate.viewMeasurable =
        (deliveredStart.bind (Measure.Kernel.prefixFold certificate.delivered []
            (Meaning.FirstOrder.List.decode
              (Meaning.Safe.Meaning.meaning ys ysSafe input)))).withDensity
          (evidence
            (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input))) := by
  intro scoredStep sourceSafe
  have stepSafe : Meaning.Safe scoredStep Measure.Set.univ := Meaning.Safe.bind drawSafe
    (Meaning.Safe.bind effectSafe (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.var _))))
  have read : (Meaning.Safe.Meaning.meaning (Syntax.Core.Code.foldM initial scoredStep ys)
        sourceSafe input).val =
      (Meaning.Safe.Meaning.meaning initial initialSafe input).val.bind (Measure.Kernel.prefixFold
        (fun _ y =>
          SFinite.toKernel (Meaning.Fold.Rule.Fold.stepKernel scoredStep stepSafe input y))
        [] (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input))) :=
    Fold.foldM_val_prefixFold initial scoredStep ys sourceSafe initialSafe stepSafe ysSafe input
  have mappedRead := congrArg
    (fun law : Measure.Measure (Meaning.Space.Types.space state).toMeasurable =>
      law.map certificate.view certificate.viewMeasurable)
    read
  refine Eq.trans mappedRead ?_
  have rows : (fun (_ : List (Meaning.Space.Types.space item).Carrier) y =>
        SFinite.toKernel (Meaning.Fold.Rule.Fold.stepKernel scoredStep stepSafe input y)) =
      (fun visited y =>
        (certificate.model visited y).comp (Measure.Kernel.score
          (fun output => increment y (certificate.view output))
          ((incrementMeasurable y).comp certificate.viewMeasurable))) := by
    funext visited y
    apply Measure.Kernel.ext
    intro point
    rw [modelReads]
    exact bind_effect_return_measure draw effect drawSafe effectSafe (y, point, input)
      (fun output => increment y (certificate.view output))
      ((incrementMeasurable y).comp certificate.viewMeasurable) (effectReads y point)
  rw [rows]
  exact certificate.visible_evidence _ (fun _ y => increment y) (fun _ y => incrementMeasurable y)
    evidence evidenceMeasurable empty frame recurrence _ deliveredStart initialReads

end RePPL.Ch.MemScope.Observable.MemScope
