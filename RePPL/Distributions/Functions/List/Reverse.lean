module
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Surface.Derived.Collect
public import RePPL.Ch.Carrier.Base
import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode)

variable {c : Ctx}

export RePPL.Ch.Surface.Derived.List (reverseFn)

variable (env : Env base c)

theorem reverseFn_eval {α : Ty} (pure : Pure (reverseFn (c := c) (α := α)))
    (values : List (α.denote base)) :
    (reverseFn (c := c) (α := α)).eval base pure env (denoteEncode base α values) =
      denoteEncode base α values.reverse := by
  revert pure
  unfold reverseFn
  intro pure
  have foldPure := Pure.left (Pure.right (Pure.right pure))
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp foldPure
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    denoteDecode_encode]
  rw [Surface.Derived.ListLaw.eval_nilValue]
  have reversed : ∀ (rows after : List (α.denote base)),
      rows.foldr
          (fun value rest after => rest (denoteEncode base α (value :: denoteDecode base α after)))
          (fun after => after) (denoteEncode base α after) =
        denoteEncode base α (rows.reverse ++ after) := by
    intro rows
    induction rows with
    | nil => intro after; rfl
    | cons row rows held =>
        intro after
        rw [List.foldr_cons, denoteDecode_encode, held, List.reverse_cons, List.append_assoc]
        rfl
  exact (reversed values []).trans (congrArg (denoteEncode base α) (List.append_nil _))

end RePPL.Distributions.Functions.List
