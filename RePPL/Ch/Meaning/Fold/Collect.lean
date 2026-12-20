module

public import RePPL.Ch.Meaning.Fold.Laws
public import Probability.QuasiBorel.SFinite.Commutative

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Collect

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.FirstOrder.Fold (kernel kernel_append kernel_cons_apply kernel_fusion)

universe a

variable {S C : Space.{0, 0} SFinite.realSource} {α : Type a}

theorem curry_unit {A B : Space.{0, 0} SFinite.realSource} (first : A.Carrier)
    (second : B.Carrier) :
    Space.curry (SFinite.unit (Space.product A B)) first second =
      SFinite.pure (Space.product A B) (first, second) :=
  rfl

theorem bindContext_constant {A B T : Space.{0, 0} SFinite.realSource} (law : SFinite.Law A)
    (family : Hom (Space.product B A) (SFinite.object T)) (point : B.Carrier) :
    SFinite.bindContext (Hom.constant B (SFinite.object A) law) family point =
      SFinite.bind law (Space.curry family point) :=
  SFinite.bindContext_apply _ _ point

structure Log (S C : Space.{0, 0} SFinite.realSource) where
  empty : S.Carrier
  write : Hom (Space.product S C) S
  join : Hom (Space.product S S) S
  join_empty : ∀ log, join (log, empty) = log
  join_write : ∀ before after value,
    join (before, write (after, value)) = write (join (before, after), value)

namespace Log

variable (log : Log S C)

noncomputable def step (block : SFinite.Law C) : Hom S (SFinite.object S) :=
  SFinite.bindContext (Hom.constant S (SFinite.object C) block)
    (Hom.comp (SFinite.unit S) log.write)

noncomputable def writeAt (point : S.Carrier) : Hom C (SFinite.object S) :=
  Hom.comp (SFinite.unit S) (Hom.comp log.write (Space.pair (Hom.constant C S point) (Hom.identity C)))

noncomputable def after (point : S.Carrier) : Hom S (SFinite.object S) :=
  Hom.comp (SFinite.unit S) (Hom.comp log.join (Space.pair (Hom.constant S S point) (Hom.identity S)))

noncomputable def gather : Hom (Space.product (Space.product S S) S) S :=
  Hom.comp log.join
    (Space.pair
      (Hom.comp log.join
        (Space.pair (Hom.comp (Space.first S S) (Space.first (Space.product S S) S))
          (Space.second (Space.product S S) S)))
      (Hom.comp (Space.second S S) (Space.first (Space.product S S) S)))

noncomputable def around (before : S.Carrier) : Hom (Space.product S S) (SFinite.object S) :=
  Hom.comp (SFinite.unit S)
    (Hom.comp log.join
      (Space.pair
        (Hom.comp log.join (Space.pair (Hom.constant (Space.product S S) S before) (Space.first S S)))
        (Space.second S S)))

noncomputable def gatherLast (before behind : S.Carrier) : Hom S (SFinite.object S) :=
  Space.curry (Hom.comp (SFinite.unit S) log.gather) (before, behind)

noncomputable def gatherMiddle (middle : SFinite.Law S) (before : S.Carrier) :
    Hom S (SFinite.object S) :=
  Space.curry
    (SFinite.bindContext (Hom.constant (Space.product S S) (SFinite.object S) middle)
      (Hom.comp (SFinite.unit S) log.gather)) before

noncomputable def gatherAfter (later middle : SFinite.Law S) : Hom S (SFinite.object S) :=
  SFinite.bindContext (Hom.constant S (SFinite.object S) later)
    (SFinite.bindContext (Hom.constant (Space.product S S) (SFinite.object S) middle)
      (Hom.comp (SFinite.unit S) log.gather))

theorem gatherLast_apply (before behind between : S.Carrier) :
    log.gatherLast before behind between =
      SFinite.pure S (log.gather ((before, behind), between)) :=
  rfl

theorem gatherMiddle_apply (middle : SFinite.Law S) (before behind : S.Carrier) :
    log.gatherMiddle middle before behind = SFinite.bind middle (log.gatherLast before behind) :=
  SFinite.bindContext_apply
    (Hom.constant (Space.product S S) (SFinite.object S) middle)
    (Hom.comp (SFinite.unit S) log.gather) (before, behind)

theorem gatherAfter_apply (later middle : SFinite.Law S) (before : S.Carrier) :
    log.gatherAfter later middle before =
      SFinite.bind later (log.gatherMiddle middle before) :=
  SFinite.bindContext_apply (Hom.constant S (SFinite.object S) later)
    (SFinite.bindContext (Hom.constant (Space.product S S) (SFinite.object S) middle)
      (Hom.comp (SFinite.unit S) log.gather)) before

theorem step_apply (block : SFinite.Law C) (point : S.Carrier) :
    log.step block point = SFinite.bind block (log.writeAt point) :=
  (SFinite.bindContext_apply _ _ point).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem step_after (block : SFinite.Law C) (before point : S.Carrier) :
    SFinite.bind (log.step block point) (log.after before) =
      SFinite.bind (log.after before point) (log.step block) := by
  rw [step_apply, SFinite.bind_assoc]
  refine Eq.trans ?_ (SFinite.pure_bind (log.join (before, point)) (log.step block)).symm
  rw [step_apply]
  refine SFinite.bind_congr rfl fun value => ?_
  show SFinite.bind (SFinite.pure S (log.write (point, value))) (log.after before) =
    SFinite.pure S (log.write (log.join (before, point), value))
  rw [SFinite.pure_bind]
  exact congrArg (SFinite.pure S) (log.join_write before point value)

variable (block : α → SFinite.Law C)

theorem plate_from (items : List α) (point : S.Carrier) :
    kernel (fun item => log.step (block item)) items point =
      SFinite.bind (kernel (fun item => log.step (block item)) items log.empty)
        (log.after point) := by
  have fused := kernel_fusion (log.after point) (fun item => log.step (block item))
    (fun item => log.step (block item)) items
    (fun item _ start => log.step_after (block item) point start) log.empty
  refine Eq.trans ?_ fused.symm
  refine Eq.trans ?_ (SFinite.pure_bind (log.join (point, log.empty)) _).symm
  rw [log.join_empty]

noncomputable def rest (middle later : List α) : Hom S (SFinite.object S) :=
  log.gatherAfter (kernel (fun item => log.step (block item)) later log.empty)
    (kernel (fun item => log.step (block item)) middle log.empty)

theorem around_curry (before middle : S.Carrier) :
    Space.curry (log.around before) middle = log.after (log.join (before, middle)) :=
  Hom.ext fun _ => rfl

theorem around_swap (before behind : S.Carrier) :
    Space.curry (Hom.comp (log.around before) (Space.swap S S)) behind =
      Space.curry (Hom.comp (SFinite.unit S) log.gather) (before, behind) :=
  Hom.ext fun _ => rfl

theorem middle_later (middle later : List α) (before : S.Carrier) :
    kernel (fun item => log.step (block item)) (middle ++ later) before =
      SFinite.bind (kernel (fun item => log.step (block item)) middle log.empty)
        (SFinite.bindContext
          (Hom.constant S (SFinite.object S)
            (kernel (fun item => log.step (block item)) later log.empty))
          (log.around before)) := by
  rw [kernel_append, plate_from log block middle before, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  rw [SFinite.bindContext_apply, around_curry]
  refine Eq.trans ?_ (plate_from log block later (log.join (before, value)))
  exact SFinite.pure_bind (log.join (before, value)) _

theorem rest_apply (middle later : List α) (before : S.Carrier) :
    log.rest block middle later before =
      SFinite.bind (kernel (fun item => log.step (block item)) later log.empty)
        (SFinite.bindContext
          (Hom.constant S (SFinite.object S) (kernel (fun item => log.step (block item)) middle log.empty))
          (Hom.comp (log.around before) (Space.swap S S))) := by
  refine (SFinite.bindContext_apply _ _ before).trans ?_
  show SFinite.bind (kernel (fun item => log.step (block item)) later log.empty)
      (Space.curry
        (SFinite.bindContext
          (Hom.constant (Space.product S S) (SFinite.object S)
            (kernel (fun item => log.step (block item)) middle log.empty))
          (Hom.comp (SFinite.unit S) log.gather)) before) = _
  refine SFinite.bind_congr rfl fun behind => ?_
  show SFinite.bindContext
      (Hom.constant (Space.product S S) (SFinite.object S)
        (kernel (fun item => log.step (block item)) middle log.empty))
      (Hom.comp (SFinite.unit S) log.gather) (before, behind) = _
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, around_swap]
  show SFinite.bind (kernel (fun item => log.step (block item)) middle log.empty) _ =
    SFinite.bind (kernel (fun item => log.step (block item)) middle log.empty) _
  rfl

theorem plate_split (front middle later : List α) :
    kernel (fun item => log.step (block item)) (front ++ (middle ++ later)) log.empty =
      SFinite.bind (kernel (fun item => log.step (block item)) front log.empty)
        (log.rest block middle later) := by
  rw [kernel_append]
  refine SFinite.bind_congr rfl fun before => ?_
  rw [middle_later, rest_apply]
  exact SFinite.bind_comm (kernel (fun item => log.step (block item)) middle log.empty)
    (kernel (fun item => log.step (block item)) later log.empty) (log.around before)

end Log

end RePPL.Ch.Meaning.Fold.Collect
