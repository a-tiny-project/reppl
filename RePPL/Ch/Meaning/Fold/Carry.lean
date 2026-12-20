module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Laws

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Carry

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Ch.Meaning.FirstOrder.Fold (kernel kernel_cons_apply)
open Ch.Surface.Derived.Fold (seq unit)

universe a

theorem kernel_fusion_on {space other : Space.{0, 0} SFinite.realSource} {α : Type a}
    (relate : Hom other (SFinite.object space)) (k : α → Hom space (SFinite.object space))
    (k' : α → Hom other (SFinite.object other)) (holds : other.Carrier → Prop) :
    (xs : List α) →
      (∀ y ∈ xs, ∀ point, holds point → SFinite.Concentrated (k' y point) holds) →
      (∀ y ∈ xs, ∀ point, holds point →
        SFinite.bind (k' y point) relate = SFinite.bind (relate point) (k y)) →
      ∀ point, holds point →
        SFinite.bind (kernel k' xs point) relate = SFinite.bind (relate point) (kernel k xs)
  | [], _, _, point, _ =>
      (SFinite.pure_bind point relate).trans (SFinite.bind_unit (relate point)).symm
  | y :: xs, kept, commute, point, here => by
      have later := kernel_fusion_on relate k k' holds xs
        (fun z member => kept z (List.mem_cons_of_mem _ member))
        (fun z member => commute z (List.mem_cons_of_mem _ member))
      rw [kernel_cons_apply, SFinite.bind_assoc]
      refine (kept y (List.mem_cons_self ..) point here
        (Hom.comp (SFinite.extend relate) (kernel k' xs))
        (Hom.comp (SFinite.extend (kernel k xs)) relate) later).trans ?_
      rw [← SFinite.bind_assoc, commute y (List.mem_cons_self ..) point here, SFinite.bind_assoc]
      rfl

variable {context : Ctx} {grade : Grade} {element state other : Ty}

def kept : Code (.product state other :: context) grade state :=
  ch% pair ⊢ unit (grade := grade) pair.1

def carried (initial : Code context grade (.product state other))
    (step : Code (element :: .product state other :: context) grade (.product state other))
    (ys : Val context (.list element)) : Code context grade state :=
  ch% do
    let pair ← Code.foldM initial step ys
    kept pair

variable {initial : Code context grade state}
  {step : Code (element :: state :: context) grade state}
  {extendedInitial : Code context grade (.product state other)}
  {extended : Code (element :: .product state other :: context) grade (.product state other)}
  {ys : Val context (.list element)}

theorem kept_safe :
    Safe (kept (context := context) (grade := grade) (state := state) (other := other))
      Measure.Set.univ :=
  Rule.Fold.unit_safe (Safe.projectFirst (Safe.var _))

theorem carried_safe (initialSafe : Safe extendedInitial Measure.Set.univ)
    (extendedSafe : Safe extended Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ) :
    Safe (carried extendedInitial extended ys) Measure.Set.univ :=
  Rule.Fold.seq_safe (Rule.Fold.foldM_safe initialSafe extendedSafe ysSafe) kept_safe

theorem kept_apply (input : (environment context).Carrier)
    (point : (space (.product state other)).Carrier) :
    Laws.Fold.afterKernel (kept (grade := grade) (state := state) (other := other)) kept_safe input
        point =
      SFinite.pure (space state) point.1 := by
  refine (Rule.Fold.unit_embed _ kept_safe (Safe.projectFirst (Safe.var _))
    ((point, input) : (environment (.product state other :: context)).Carrier)).trans ?_
  rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
  rfl

theorem foldM_carried (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ)
    (extendedInitialSafe : Safe extendedInitial Measure.Set.univ)
    (extendedSafe : Safe extended Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ)
    (input : (environment context).Carrier)
    (related : (space (.product state other)).Carrier → Prop)
    (starts : SFinite.Concentrated
      (Laws.embed grade (space (.product state other))
        (meaning extendedInitial extendedInitialSafe input))
      related)
    (opens : SFinite.bind
        (Laws.embed grade (space (.product state other))
          (meaning extendedInitial extendedInitialSafe input))
        (Laws.Fold.afterKernel (kept (grade := grade)) kept_safe input) =
      Laws.embed grade (space state) (meaning initial initialSafe input))
    (stays : ∀ y, List.Mem y (FirstOrder.List.decode (meaning ys ysSafe input)) →
      ∀ pair, related pair →
        SFinite.Concentrated
          (Laws.embed grade (space (.product state other))
            (meaning extended extendedSafe (y, pair, input)))
          related)
    (projects : ∀ y, List.Mem y (FirstOrder.List.decode (meaning ys ysSafe input)) →
      ∀ pair, related pair →
        SFinite.bind
            (Laws.embed grade (space (.product state other))
              (meaning extended extendedSafe (y, pair, input)))
            (Laws.Fold.afterKernel (kept (grade := grade)) kept_safe input) =
          Laws.embed grade (space state) (meaning step stepSafe (y, pair.1, input))) :
    meaning (Code.foldM initial step ys) (Rule.Fold.foldM_safe initialSafe stepSafe ysSafe) input =
      meaning (carried extendedInitial extended ys)
        (carried_safe extendedInitialSafe extendedSafe ysSafe) input := by
  refine Laws.embed_injective grade (space state) ?_
  have keptSafe := kept_safe (context := context) (grade := grade) (state := state)
    (other := other)
  rw [Rule.foldM_embed initial step ys _ initialSafe stepSafe ysSafe input]
  show _ = Laws.embed grade (space state)
    (meaning (seq (Code.foldM extendedInitial extended ys) kept)
      (Rule.Fold.seq_safe (Rule.Fold.foldM_safe extendedInitialSafe extendedSafe ysSafe) keptSafe)
      input)
  rw [Rule.Fold.seq_embed (Code.foldM extendedInitial extended ys) kept _
      (Rule.Fold.foldM_safe extendedInitialSafe extendedSafe ysSafe) keptSafe input,
    Rule.foldM_embed extendedInitial extended ys _ extendedInitialSafe extendedSafe ysSafe input,
    SFinite.bind_assoc, ← opens, SFinite.bind_assoc]
  refine starts _ _ fun pair here => ?_
  have fused := kernel_fusion_on (Laws.Fold.afterKernel kept keptSafe input)
    (Rule.Fold.stepKernel step stepSafe input) (Rule.Fold.stepKernel extended extendedSafe input)
    related (FirstOrder.List.decode (meaning ys ysSafe input))
    (fun y member pair here => stays y member pair here)
    (fun y member pair here =>
      (projects y member pair here).trans
        ((congrArg (fun law => SFinite.bind law (Rule.Fold.stepKernel step stepSafe input y))
          (kept_apply input pair)).trans (SFinite.pure_bind _ _)).symm)
    pair here
  show SFinite.bind (Laws.Fold.afterKernel kept keptSafe input pair)
      (kernel (Rule.Fold.stepKernel step stepSafe input)
        (FirstOrder.List.decode (meaning ys ysSafe input))) =
    SFinite.bind
      (kernel (Rule.Fold.stepKernel extended extendedSafe input)
        (FirstOrder.List.decode (meaning ys ysSafe input)) pair)
      (Laws.Fold.afterKernel kept keptSafe input)
  exact fused.symm

end RePPL.Ch.Meaning.Fold.Carry
