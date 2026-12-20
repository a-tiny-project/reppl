module

public import RePPL.Ch.Surface.Derived.IndexFold
import RePPL.Ch.Surface.Derived.ListLaw
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.IndexFold

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

variable {count : Nat} [NeZero count] {context : Ctx} {state : Ty}

def indices (length : Nat) (within : length ≤ count) : List (Shape.Index [count]) :=
  (List.finRange length).map fun i => (i.castLE within, ())

private theorem indices_reverse (length : Nat) (within : length ≤ count) :
    (indices length within).reverse =
      (Shape.enumerate [length]).map fun i =>
        Checked.wrap (IndexArith.sub.eval (top length within) i) := by
  have order : Shape.enumerate [length] = (List.finRange length).map fun i => (i, ()) := by
    exact List.map_eq_flatMap.symm
  rw [order, indices, ← List.map_reverse, List.finRange_reverse, List.map_map, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [IndexArith.sub_inside _ _ (by change i.val ≤ length - 1; omega)]
  exact Prod.ext (Fin.ext (by change length - (i.val + 1) = length - 1 - i.val; omega)) rfl

private theorem algebra_eval (base : Base) (length : Nat) (within : length ≤ count)
    {step : Val (.index [count] :: state :: context) state}
    {initial : Val context state} (stepPure : Pure step) (initialPure : Pure initial)
    (input : Env base context) (layer : (Layer length state).denote base) :
    (algebra length within step initial).eval base (algebra_pure length within stepPure initialPure)
        input layer =
      match layer with
      | .inl _ => initial.eval base initialPure input
      | .inr pair => step.eval base stepPure
          (Checked.wrap (IndexArith.sub.eval (top length within) pair.1), pair.2, input) := by
  cases layer <;> simp only [algebra, phrase_eval, Ty.share, Var.get, Phrase.eval_rename, JDen.comap,
    Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_weaken]
  rename_i pair
  refine congrArg (fun i => step.eval base stepPure (i, pair.2, input)) ?_
  simp only [Val.wrap, phrase_eval, LiteralForm.denote, Var.get]
  rw [IndexArith.sub_inside _ _ (by change pair.1.1.val ≤ length - 1; omega)]
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.eval_foldlPrefix
    (base : Base) (length : Nat) (within : length ≤ count)
    {step : Val (.index [count] :: state :: context) state}
    {initial : Val context state} (stepPure : Pure step) (initialPure : Pure initial)
    (input : Env base context) :
    (Val.foldlPrefix length within step initial).eval base
      (Val.foldlPrefix_pure length within stepPure initialPure) input =
      (indices length within).foldl (fun acc i => step.eval base stepPure (i, acc, input))
        (initial.eval base initialPure input) := by
  have folded := ListLaw.denoteFold_encode base (.index [length]) state
    (fun i acc => step.eval base stepPure
      (Checked.wrap (IndexArith.sub.eval (top length within) i), acc, input))
    (initial.eval base initialPure input) (Shape.enumerate [length])
  refine Eq.trans ?_ (folded.trans ?_)
  · simp only [Val.foldlPrefix, phrase_eval, NullaryOp.eval]
    unfold ListLaw.denoteFold ListLaw.denoteEncode
    congr 1
    funext sort layer
    congr 1
    funext arg
    refine (algebra_eval base length within stepPure initialPure input arg).trans ?_
    cases arg <;> rfl
  · rw [← List.foldr_reverse, indices_reverse, List.foldr_map]
    rfl

end RePPL.Ch.Surface.Derived.IndexFold
