module

public import RePPL.Ch.Defun.Law
public import RePPL.Ch.Meaning.Fix.Induction
public import RePPL.Ch.Meaning.Simulate.Deterministic.Least

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Defun.NativeFix

open Probability Probability.QuasiBorel
open Meaning Meaning.Space

variable {Γ Δ : Syntax.Core.Ctx} {records : Records} {sites : Translate.Sites Γ records}
  {state result : Syntax.Type.Ty}
  {init : Syntax.Core.Val (Δ ++ Γ) state}
  {body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: (Δ ++ Γ)) .sfin result}
  {init' : Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty state)}
  {body' : Syntax.Core.Code
    (records.ty state :: .arrow (records.ty state) (.thunk .sfin (records.ty result)) ::
      records.ctx (Δ ++ Γ)) .sfin (records.ty result)}

structure Frame (init : Syntax.Core.Val (Δ ++ Γ) state)
    (body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: (Δ ++ Γ)) .sfin result)
    (init' : Syntax.Core.Val (records.ctx (Δ ++ Γ)) (records.ty state))
    (body' : Syntax.Core.Code
      (records.ty state :: .arrow (records.ty state) (.thunk .sfin (records.ty result)) ::
        records.ctx (Δ ++ Γ)) .sfin (records.ty result))
    (region : Safe.Region (Δ ++ Γ)) (region' : Safe.Region (records.ctx (Δ ++ Γ)))
    (included : ∀ input, region' input → region (records.realizeEnv sites Δ input)) where
  sourceInitSafe : Safe init region
  sourceInvariant : Safe.Invariant state (Δ ++ Γ)
  sourceRoots : ∀ point, sourceInvariant
    ((Safe.denoteOn init region).get sourceInitSafe point, point.val)
  sourceReads : Fix.Law.FixReads body sourceInvariant
  targetInitSafe : Safe init' region'
  targetInvariant : Safe.Invariant (records.ty state) (records.ctx (Δ ++ Γ))
  targetMeasurable : targetInvariant.MeasurableOver region'
  targetRoots : ∀ point, targetInvariant
    ((Safe.denoteOn init' region').get targetInitSafe point, point.val)
  targetReads : Fix.Law.FixReads body' targetInvariant
  related : region'.space.Carrier → sourceInvariant.space.Carrier → targetInvariant.space.Carrier → Prop
  keeps : ∀ point,
    SFinite.Keeps (related point)
      (SFinite.decoded (records.realize sites (records.globalsOf sites Δ point.val) result))
      (related point)
      (SFinite.decoded (records.realize sites (records.globalsOf sites Δ point.val) result))
      (Fix.Law.fixOperator body sourceInvariant sourceReads)
      (Fix.Law.fixOperator body' targetInvariant targetReads)
  starts : ∀ point, related point
    (Fix.Law.fixStart sourceInitSafe sourceRoots
      ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩)
    (Fix.Law.fixStart targetInitSafe targetRoots point)

variable {region : Safe.Region (Δ ++ Γ)} {region' : Safe.Region (records.ctx (Δ ++ Γ))}
  {included : ∀ input, region' input → region (records.realizeEnv sites Δ input)}

theorem Frame.target_safe (frame : Frame init body init' body' region region' included) :
    Safe (.fix init' body') region' :=
  Fix.Law.fix_safe frame.targetInitSafe frame.targetInvariant frame.targetMeasurable
    frame.targetRoots frame.targetReads

theorem Frame.square (frame : Frame init body init' body' region region' included)
    (safe : Safe (.fix init body) region) (point : region'.space.Carrier) :
    Simulate.Deterministic.Square
      (records.realize sites (records.globalsOf sites Δ point.val) result)
      (Safe.meaningOn (.fix init body) region safe
        ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩)
      (Safe.meaningOn (.fix init' body') region' frame.target_safe point) := by
  let decode := records.realize sites (records.globalsOf sites Δ point.val) result
  have leastSquare := Simulate.Deterministic.FamilySquare.least
    (decode := decode) (states := frame.related point)
    (Fix.Law.fixOperator body frame.sourceInvariant frame.sourceReads)
    (Fix.Law.fixOperator body' frame.targetInvariant frame.targetReads) (fun n squares => by
      apply Simulate.Deterministic.FamilySquare.of_at
      intro sourcePoint targetPoint relates
      apply Simulate.Deterministic.of_map
      apply Eq.symm
      apply SFinite.eq_of_agree_decoded decode
        (frame.keeps point _ _ (SFinite.agree_decoded_of_eq decode ?_)) relates
      intro previous previous' related
      exact (Simulate.Deterministic.map_of (squares.at previous previous' related)).symm)
  rw [Fix.Law.fix_get safe frame.sourceInvariant frame.sourceInitSafe frame.sourceRoots frame.sourceReads
      ⟨records.realizeEnv sites Δ point.val, included _ point.property⟩,
    Fix.Law.fix_get frame.target_safe frame.targetInvariant frame.targetInitSafe frame.targetRoots frame.targetReads point]
  intro Observed continuation continuation' paired
  exact leastSquare.at _ _ (frame.starts point) continuation continuation' paired

theorem codeSquare
    (frames : ∀ (region : Safe.Region (Δ ++ Γ)) (region' : Safe.Region (records.ctx (Δ ++ Γ)))
      (included : ∀ input, region' input → region (records.realizeEnv sites Δ input)),
      Safe (.fix init body) region → Frame init body init' body' region region' included) :
    records.CodeSquare sites (.fix init body) (.fix init' body') := by
  intro region region' included safe
  let frame := frames region region' included safe
  exact ⟨frame.target_safe, frame.square safe⟩

end RePPL.Ch.Defun.NativeFix
