module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Collect

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Split

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append kernel)
open RePPL.Ch.Meaning.Fold.Collect (Log)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)

variable {context : Ctx} {grade : Grade} {element item : Ty}

def joined : Val [.list item, .list item] (.list item) := ch% later, front ⊢ append front later

def written : Val [item, .list item] (.list item) := ch% rows, row ⊢ append rows [row]

theorem joined_safe : Safe (joined (item := item)) Measure.Set.univ :=
  append_safe (Safe.var _) (Safe.var _)

theorem written_safe : Safe (written (item := item)) Measure.Set.univ :=
  append_safe (Safe.var _) (Safe.listCons (Safe.var _) Safe.listNil)

noncomputable def join :
    Hom (Space.product (space (.list item)) (space (.list item))) (space (.list item)) :=
  Hom.comp (meaning joined joined_safe)
    (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Space.terminate _)))

noncomputable def write :
    Hom (Space.product (space (.list item)) (space item)) (space (.list item)) :=
  Hom.comp (meaning written written_safe)
    (Space.pair (Space.second _ _) (Space.pair (Space.first _ _) (Space.terminate _)))

theorem join_apply (before behind : (space (.list item)).Carrier) :
    join (before, behind) =
      FirstOrder.List.encode (FirstOrder.List.decode before ++ FirstOrder.List.decode behind) := by
  refine (append_apply joined_safe (Safe.var _) (Safe.var _) _).trans ?_
  rw [Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

theorem write_apply (log : (space (.list item)).Carrier) (value : (space item).Carrier) :
    write (log, value) = FirstOrder.List.encode (FirstOrder.List.decode log ++ [value]) := by
  refine (append_apply written_safe (Safe.var _) (Safe.listCons (Safe.var _) Safe.listNil) _).trans
    ?_
  rw [Safe.Rules.listCons_apply _ _ _ (Safe.var _) Safe.listNil, FirstOrder.List.decode_encode,
    Safe.Rules.listNil_apply, FirstOrder.List.decode_encode, Safe.Values.var_apply,
    Safe.Values.var_apply]
  rfl

noncomputable def listLog (item : Ty) : Log (space (.list item)) (space item) where
  empty := FirstOrder.List.encode []
  write := write
  join := join
  join_empty := fun log => by
    rw [join_apply, FirstOrder.List.decode_encode, List.append_nil, FirstOrder.List.encode_decode]
  join_write := fun before after value => by
    rw [join_apply, write_apply, write_apply, join_apply, FirstOrder.List.decode_encode,
      FirstOrder.List.decode_encode, List.append_assoc]

def Collects (step : Code (element :: .list item :: context) grade (.list item))
    (stepSafe : Safe step Measure.Set.univ) (input : (environment context).Carrier) : Prop :=
  ∃ block : (space element).Carrier → SFinite.Law (space item),
    ∀ row, Rule.Fold.stepKernel step stepSafe input row = (listLog item).step (block row)

def plate (step : Code (element :: .list item :: context) grade (.list item))
    (rows : Val context (.list element)) : Code context grade (.list item) :=
  Code.foldM (unit (ch% [])) step rows

variable {step : Code (element :: .list item :: context) grade (.list item)}
  {rows front middle later : Val context (.list element)}

theorem plate_safe (stepSafe : Safe step Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ) :
    Safe (plate step rows) Measure.Set.univ :=
  Rule.Fold.foldM_safe (Rule.Fold.unit_safe Safe.listNil) stepSafe rowsSafe

theorem plate_embed (stepSafe : Safe step Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ)
    (safe : Safe (plate step rows) Measure.Set.univ) (input : (environment context).Carrier) :
    Space.Monad.Laws.embed grade (space (.list item)) (meaning (plate step rows) safe input) =
      kernel (Rule.Fold.stepKernel step stepSafe input)
        (FirstOrder.List.decode (meaning rows rowsSafe input)) (FirstOrder.List.encode []) := by
  refine (Rule.foldM_embed (unit .listNil) step rows safe (Rule.Fold.unit_safe Safe.listNil) stepSafe
    rowsSafe input).trans ?_
  rw [Rule.Fold.unit_embed _ _ Safe.listNil, Safe.Rules.listNil_apply]
  exact SFinite.pure_bind _ _

theorem plate_weaken_embed (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) (bound : Ty)
    (safe : Safe ((plate step rows).weaken bound) Measure.Set.univ)
    (value : (space bound).Carrier) (input : (environment context).Carrier) :
    Space.Monad.Laws.embed grade (space (.list item))
        (meaning ((plate step rows).weaken bound) safe (value, input)) =
      kernel (Rule.Fold.stepKernel step stepSafe input)
        (FirstOrder.List.decode (meaning rows rowsSafe input)) (FirstOrder.List.encode []) :=
  (congrArg (Space.Monad.Laws.embed grade (space (.list item)))
    (rename_at (plate step rows) (plate_safe stepSafe rowsSafe) _ safe (value, input) input
      fun _ => rfl)).trans
    (plate_embed stepSafe rowsSafe _ input)

def gathered : Val (.list item :: .list item :: .list item :: context) (.list item) :=
  ch% front, later, middle ⊢ append (append front middle) later

theorem gathered_safe :
    Safe (gathered (context := context) (item := item)) Measure.Set.univ :=
  append_safe (append_safe (Safe.var _) (Safe.var _)) (Safe.var _)

theorem gathered_apply (input : (environment context).Carrier)
    (before behind between : (space (.list item)).Carrier) :
    meaning (gathered (context := context) (item := item)) gathered_safe
        (between, behind, before, input) =
      (listLog item).gather ((before, behind), between) := by
  refine (append_apply gathered_safe (append_safe (Safe.var _) (Safe.var _)) (Safe.var _) _).trans ?_
  rw [append_apply _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply,
    Safe.Values.var_apply]
  refine Eq.trans ?_ (show join (join (before, between), behind) =
    (listLog item).gather ((before, behind), between) from rfl)
  rw [join_apply, join_apply]
  rfl

def split (step : Code (element :: .list item :: context) grade (.list item))
    (front middle later : Val context (.list element)) : Code context grade (.list item) :=
  let drawFront := plate step front
  let drawMiddle := plate step middle
  let drawLater := plate step later
  ch% do
    let before ← drawFront
    let after ← drawLater
    let between ← drawMiddle
    unit (grade := grade) (gathered before after between)

theorem split_safe (stepSafe : Safe step Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) :
    Safe (split step front middle later) Measure.Set.univ :=
  Rule.Fold.seq_safe (plate_safe stepSafe frontSafe)
    (Rule.Fold.seq_safe (Safe.rename _ _ (plate_safe stepSafe laterSafe))
      (Rule.Fold.seq_safe (Safe.rename _ _ (plate_safe stepSafe middleSafe))
        (Rule.Fold.unit_safe gathered_safe)))

theorem split_embed (stepSafe : Safe step Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) (input : (environment context).Carrier)
    (safe : Safe (split step front middle later) Measure.Set.univ) :
    Space.Monad.Laws.embed grade (space (.list item))
        (meaning (split step front middle later) safe input) =
      SFinite.bind
        (kernel (Rule.Fold.stepKernel step stepSafe input)
          (FirstOrder.List.decode (meaning front frontSafe input)) (FirstOrder.List.encode []))
        ((listLog item).gatherAfter
          (kernel (Rule.Fold.stepKernel step stepSafe input)
            (FirstOrder.List.decode (meaning later laterSafe input)) (FirstOrder.List.encode []))
          (kernel (Rule.Fold.stepKernel step stepSafe input)
            (FirstOrder.List.decode (meaning middle middleSafe input))
            (FirstOrder.List.encode []))) := by
  let behindBoth : Syntax.Binding.Renaming context (.list item :: .list item :: context) :=
    fun v => .tail (.tail v)
  have middleRenamed := Safe.rename _ behindBoth (plate_safe stepSafe middleSafe)
  have lastSafe : Safe (seq ((plate step middle).rename behindBoth)
      (unit (grade := grade) gathered)) Measure.Set.univ :=
    Rule.Fold.seq_safe middleRenamed (Rule.Fold.unit_safe gathered_safe)
  have restSafe : Safe (seq ((plate step later).weaken (.list item))
      (seq ((plate step middle).rename behindBoth)
        (unit (grade := grade) gathered))) Measure.Set.univ :=
    Rule.Fold.seq_safe (Safe.rename _ _ (plate_safe stepSafe laterSafe)) lastSafe
  refine (Rule.Fold.seq_embed (plate step front) _ safe (plate_safe stepSafe frontSafe) restSafe
    input).trans ?_
  rw [plate_embed stepSafe frontSafe]
  refine SFinite.bind_congr rfl fun before => ?_
  refine Eq.trans ?_ ((listLog item).gatherAfter_apply _ _ before).symm
  refine (Rule.Fold.seq_embed ((plate step later).weaken (.list item)) _ restSafe
    (Safe.rename _ _ (plate_safe stepSafe laterSafe)) lastSafe (before, input)).trans ?_
  rw [plate_weaken_embed stepSafe laterSafe]
  refine SFinite.bind_congr rfl fun behind => ?_
  refine Eq.trans ?_ ((listLog item).gatherMiddle_apply _ before behind).symm
  refine (Rule.Fold.seq_embed ((plate step middle).rename behindBoth)
    _ lastSafe middleRenamed (Rule.Fold.unit_safe gathered_safe)
    (behind, before, input)).trans ?_
  have middleLaw : Space.Monad.Laws.embed grade (space (.list item))
      (meaning ((plate step middle).rename behindBoth)
        middleRenamed (behind, before, input)) =
      kernel (Rule.Fold.stepKernel step stepSafe input)
        (FirstOrder.List.decode (meaning middle middleSafe input)) (FirstOrder.List.encode []) :=
    (congrArg (Space.Monad.Laws.embed grade (space (.list item)))
      (rename_at (plate step middle) (plate_safe stepSafe middleSafe) behindBoth middleRenamed
        (behind, before, input) input fun _ => rfl)).trans
      (plate_embed stepSafe middleSafe _ input)
  rw [middleLaw]
  refine SFinite.bind_congr rfl fun between => ?_
  refine Eq.trans ?_ ((listLog item).gatherLast_apply before behind between).symm
  refine (Rule.Fold.unit_embed gathered (Rule.Fold.unit_safe gathered_safe)
    gathered_safe (between, behind, before, input)).trans ?_
  exact congrArg (SFinite.pure _) (gathered_apply input before behind between)

theorem foldM_split (stepSafe : Safe step Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) (input : (environment context).Carrier)
    (collects : Collects step stepSafe input) :
    meaning (plate step (append front (append middle later)))
        (plate_safe stepSafe (append_safe frontSafe (append_safe middleSafe laterSafe))) input =
      meaning (split step front middle later)
        (split_safe stepSafe frontSafe middleSafe laterSafe) input := by
  refine Space.Monad.Laws.embed_injective grade (space (.list item)) ?_
  obtain ⟨block, collects⟩ := collects
  have steps : Rule.Fold.stepKernel step stepSafe input = fun row => (listLog item).step (block row) :=
    funext collects
  rw [plate_embed stepSafe (append_safe frontSafe (append_safe middleSafe laterSafe)),
    append_apply _ frontSafe (append_safe middleSafe laterSafe), FirstOrder.List.decode_encode,
    append_apply _ middleSafe laterSafe, FirstOrder.List.decode_encode,
    split_embed stepSafe frontSafe middleSafe laterSafe input, steps]
  exact (listLog item).plate_split block _ _ _

end RePPL.Ch.Meaning.Fold.Split
