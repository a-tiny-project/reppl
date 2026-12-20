module

public import RePPL.Ch.Data.IndexedStore
public import RePPL.Ch.Meaning.Fold.Representation
public import RePPL.Ch.Meaning.Safe.ClosedCall
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Syntax.Binding
open Meaning Meaning.Space.Types Meaning.Safe.Meaning Meaning.Safe.ClosedCall

abbrev Update (shape : Shape) (value : Ty) := Ty.product (.index shape) value

namespace Projection

variable {shape : Shape} {value : Ty} {context : Ctx} (ops : IndexedStore shape value)

def update : Val (Update shape value :: ops.Store :: context) ops.Store :=
  ch% store, entry ⊢ ops.put store entry.1 entry.2

theorem update_safe : Safe (update ops (context := context)) Measure.Set.univ :=
  three_safe ops.putSafe (Safe.projectSecond (Safe.var _)) (Safe.projectFirst (Safe.var _)) (Safe.var _)

theorem apply_update (input : (environment context).Carrier) (s : (space ops.Store).Carrier)
    (row : (space (Update shape value)).Carrier) :
    meaning (update ops) (update_safe ops) (row, s, input) =
      meaning ops.put ops.putSafe (row.2, row.1, s, ()) := by
  unfold update
  erw [three_apply ops.putSafe (Safe.projectSecond (Safe.var _)) (Safe.projectFirst (Safe.var _)) (Safe.var _),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Rules.projectFirst_apply _ _ (Safe.var _)]
  simp only [Safe.Values.var_apply, lookup]
  rfl

def query : Renaming [.index shape, ops.Store] (ops.Store :: .index shape :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head

theorem query_safe : Safe (ops.read.rename (query ops (context := context))) Measure.Set.univ :=
  Safe.rename _ _ ops.readSafe

def full : Fold.Program (.index shape :: context) (Update shape value) (.sum .unit value) .prob .prob :=
  .values ops.initial_safe (update_safe ops) (query_safe ops)

def keep : Val (Update shape value :: .sum .unit value :: .index shape :: context) (.sum .unit value) :=
  ch% key, prior, entry ⊢ if key == entry.1 then some entry.2 else prior

theorem keep_safe : Safe (keep (shape := shape) (value := value) (context := context)) Measure.Set.univ :=
  Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.projectFirst (Safe.var _)))
    (Safe.inr (Safe.projectSecond (Safe.var _))) (Safe.var _)

theorem keep_apply (input : (environment (.index shape :: context)).Carrier)
    (s : (space (.sum .unit value)).Carrier) (row : (space (Update shape value)).Carrier) :
    meaning keep keep_safe (row, s, input) =
      cond (Shape.indexEqual shape input.1 row.1) (.inr row.2) s := by
  unfold keep
  erw [Safe.Values.ite_apply _ _ _ _ (Safe.indexEq (Safe.var _) (Safe.projectFirst (Safe.var _)))
         (Safe.inr (Safe.projectSecond (Safe.var _))) (Safe.var _),
       Safe.Rules.indexEq_apply _ _ _ (Safe.var _) (Safe.projectFirst (Safe.var _)),
       Safe.Rules.inr_apply _ _ (Safe.projectSecond (Safe.var _)),
       Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _)]
  simp only [Safe.Values.var_apply]
  rfl

def single : Fold.Program (.index shape :: context) (Update shape value) (.sum .unit value) .prob .prob :=
  .values (Safe.inl Safe.unit) keep_safe (Safe.var .head)

noncomputable def readAt (i : Shape.Index shape) : Hom (space ops.Store) (space (.sum .unit value)) :=
  Hom.comp (meaning ops.read ops.readSafe)
    (Space.pair (Hom.constant _ _ i) (Space.pair (Hom.identity _) (Space.terminate _)))

@[trust_claim] theorem implements : (full ops (context := context)).Implements single.model := by
  intro input
  let view := Hom.comp (SFinite.unit (space (.sum .unit value))) (readAt ops input.1)
  refine ⟨view, _, Fold.Model.Represents.total ?_ ?_ ?_⟩
  · unfold full single
    erw [Fold.Program.values_initial, Fold.Program.values_initial, SFinite.pure_bind,
      ops.initial_apply, Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]
    exact congrArg (SFinite.pure _) (ops.readEmpty input.1)
  · intro row s
    unfold Square.Commutes full single
    erw [Fold.Program.values_step, SFinite.pure_bind, apply_update,
      SFinite.pure_bind, Fold.Program.values_step, keep_apply]
    exact congrArg (SFinite.pure _) (ops.readPut s row.1 row.2 input.1).symm
  · intro s
    unfold full single
    erw [SFinite.pure_bind, Fold.Program.values_finish, Fold.Program.values_finish, Safe.Values.var_apply]
    refine congrArg (SFinite.pure _) (Safe.Meaning.rename_at _ ops.readSafe (query ops) _ (s, input)
      (input.1, s, ()) ?_).symm
    intro ty bound
    match bound with
    | .head => rfl
    | .tail .head => rfl

@[trust_claim] theorem refines {rows : Val (.index shape :: context) (.list (Update shape value))}
    (safe : Safe rows Measure.Set.univ) :
    Rewrite.LawRefines ((full ops).run rows) (single.run rows) :=
  (implements ops).refines single.implements_self safe

end Projection
end RePPL.Ch.Data.IndexedStore
