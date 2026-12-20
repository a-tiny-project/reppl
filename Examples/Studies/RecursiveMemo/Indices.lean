module

public import RePPL.Distributions.Functions.List
import RePPL.Ch.Syntax.EvalSimp

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Base
open RePPL.Ch.Surface.Derived.ListLaw

universe u

theorem indices_fold {α : Type u} (values : List α) (start : Nat) :
    denoteDecode base .nat
        (values.foldr
          (fun _ (rest : Nat → (Ty.list .nat).denote base) (position : Nat) => denoteEncode base .nat
            (position :: denoteDecode base .nat (rest (position + 1))))
          (fun _ => denoteEncode base .nat []) start) =
      List.range' start values.length := by
  induction values generalizing start with
  | nil => exact denoteDecode_encode base .nat []
  | cons value values induction =>
      simp only [List.foldr_cons, denoteDecode_encode, List.length_cons, List.range'_succ]
      rw [induction]

theorem indicesFn_eval {c : Ctx} {α : Ty}
    (pure : Pure (indicesFn (c := c) (α := α))) (env : Env base c)
    (values : (Ty.list α).denote base) :
    denoteDecode base .nat ((indicesFn (c := c) (α := α)).eval base pure env values) =
      List.range (denoteDecode base α values).length := by
  revert pure
  unfold indicesFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, BinaryOp.eval, LiteralForm.denote]
  rw [List.range_eq_range']
  exact indices_fold (denoteDecode base α values) 0

end RePPL.Distributions.Functions.List
