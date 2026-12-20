module

import RePPL.Ch.Surface
public import RePPL.Ch.Data.Codec
public import RePPL.Ch.Meaning.Fold.Representation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Syntax.Binding
open Data Space.Types Safe.Meaning Safe.ClosedCall Surface.Derived.Fold

variable {context : Ctx} {element result logical physical : Ty} {grade finalGrade : Grade}

namespace State

variable (decode : Val [physical] logical)

def atStep : Substitution (element :: logical :: context) (element :: physical :: context)
  | _, .head => .var .head
  | _, .tail .head => one decode (.var (.tail .head))
  | _, .tail (.tail x) => .var (.tail (.tail x))

def atFinish : Substitution (logical :: context) (physical :: context)
  | _, .head => one decode (.var .head)
  | _, .tail x => .var (.tail x)

variable {decode}

theorem atStep_safe (safe : Safe decode Measure.Set.univ) : ∀ {ty : Ty} (x : Var (element :: logical :: context) ty),
    Safe (atStep decode x) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => one_safe safe (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

theorem atFinish_safe (safe : Safe decode Measure.Set.univ) : ∀ {ty : Ty} (x : Var (logical :: context) ty),
    Safe (atFinish decode x) Measure.Set.univ
  | _, .head => one_safe safe (Safe.var _)
  | _, .tail _ => Safe.var _

variable (safe : Safe decode Measure.Set.univ)

theorem step_apply {step : Code (element :: logical :: context) grade result}
    (stepSafe : Safe step Measure.Set.univ) (input : (environment context).Carrier)
    (row : (space element).Carrier) (state : (space physical).Carrier) :
    meaning (step.subst (atStep decode)) (Safe.subst _ _ (atStep_safe safe) stepSafe) (row, state, input) =
      meaning step stepSafe (row, meaning decode safe (state, ()), input) := by
  apply Safe.Meaning.subst_at _ stepSafe _ (atStep_safe safe)
  intro ty x
  match x with
  | .head => exact Safe.Values.var_apply _ _ _
  | .tail .head =>
    erw [one_apply safe (Safe.var _), Safe.Values.var_apply]
    rfl
  | .tail (.tail _) => exact Safe.Values.var_apply _ _ _

theorem finish_apply {finish : Code (logical :: context) grade result}
    (finishSafe : Safe finish Measure.Set.univ) (input : (environment context).Carrier)
    (state : (space physical).Carrier) :
    meaning (finish.subst (atFinish decode)) (Safe.subst _ _ (atFinish_safe safe) finishSafe) (state, input) =
      meaning finish finishSafe (meaning decode safe (state, ()), input) := by
  apply Safe.Meaning.subst_at _ finishSafe _ (atFinish_safe safe)
  intro ty x
  match x with
  | .head =>
    erw [one_apply safe (Safe.var _), Safe.Values.var_apply]
    rfl
  | .tail _ => exact Safe.Values.var_apply _ _ _

variable (codec : Codec logical physical)

noncomputable def view : Hom (space physical) (SFinite.object (space logical)) :=
  Hom.comp (SFinite.unit _) (Hom.comp (meaning codec.decode codec.decodeSafe)
    (Space.pair (Hom.identity _) (Space.terminate _)))

theorem view_apply (s : (space physical).Carrier) :
    view codec s = SFinite.pure (space logical) (meaning codec.decode codec.decodeSafe (s, ())) := rfl

def store (source : Code context grade logical) : Code context grade physical :=
  ch% do
    let value ← source
    unit (grade := grade) (codec.encode value)

variable {source : Code context grade logical}

theorem store_safe (sourceSafe : Safe source Measure.Set.univ) :
    Safe (store codec source) Measure.Set.univ :=
  Rule.Fold.seq_safe sourceSafe (Rule.Fold.unit_safe (one_safe codec.encodeSafe (Safe.var _)))

theorem store_view (sourceSafe : Safe source Measure.Set.univ)
    (input : (environment context).Carrier) :
    SFinite.bind (Space.Monad.Laws.embed grade (space physical)
      (meaning (store codec source) (store_safe codec sourceSafe) input)) (view codec) =
      Space.Monad.Laws.embed grade (space logical) (meaning source sourceSafe input) := by
  let encoded := one (context := logical :: context) codec.encode (.var .head)
  have safe : Safe encoded Measure.Set.univ := one_safe codec.encodeSafe (Safe.var _)
  unfold store
  erw [Rule.Fold.seq_embed _ _ _ sourceSafe (Rule.Fold.unit_safe safe), SFinite.bind_assoc]
  refine Eq.trans ?_ (SFinite.bind_unit _)
  refine SFinite.bind_congr rfl fun x => ?_
  change SFinite.bind (Space.Monad.Laws.embed grade (space physical)
    (meaning (unit (grade := grade) encoded) (Rule.Fold.unit_safe safe) (x, input))) (view codec) = _
  rw [Rule.Fold.unit_embed _ _ safe, SFinite.pure_bind, view_apply]
  erw [one_apply codec.encodeSafe (Safe.var _), Safe.Values.var_apply]
  exact congrArg (SFinite.pure (space logical)) (codec.roundtrip x)

end State

namespace Program

variable (p : Program context element result grade finalGrade) (codec : Codec p.State physical)

def encodeState : Program context element result grade finalGrade where
  State := physical
  initial := State.store codec p.initial
  step := State.store codec (p.step.subst (State.atStep codec.decode))
  finish := p.finish.subst (State.atFinish codec.decode)
  initialSafe := State.store_safe codec p.initialSafe
  stepSafe := State.store_safe codec (Safe.subst _ _ (State.atStep_safe codec.decodeSafe) p.stepSafe)
  finishSafe := Safe.subst _ _ (State.atFinish_safe codec.decodeSafe) p.finishSafe

@[trust_claim] theorem encodeState_implements : (p.encodeState codec).Implements p.model := by
  intro input
  refine ⟨State.view codec, _, Model.Represents.total (State.store_view codec p.initialSafe input) ?_ ?_⟩
  · intro row s
    unfold Square.Commutes
    erw [State.view_apply codec s, SFinite.pure_bind]
    refine Eq.trans ?_ (State.store_view codec
      (Safe.subst _ _ (State.atStep_safe codec.decodeSafe) p.stepSafe) (row, s, input)).symm
    exact congrArg (Space.Monad.Laws.embed grade (space p.State))
      (State.step_apply codec.decodeSafe p.stepSafe input row s).symm
  · intro s
    erw [State.view_apply codec s, SFinite.pure_bind]
    exact congrArg (Space.Monad.Laws.embed finalGrade (space result))
      (State.finish_apply codec.decodeSafe p.finishSafe input s).symm

@[trust_claim] theorem encodeState_refines {rows : Val context (.list element)} (safe : Safe rows Measure.Set.univ) :
    Rewrite.LawRefines (p.run rows) ((p.encodeState codec).run rows) :=
  p.implements_self.refines (p.encodeState_implements codec) safe

end Program
end RePPL.Ch.Meaning.Fold
