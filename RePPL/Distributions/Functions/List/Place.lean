module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Functions.List
public import RePPL.Ch.Surface.Derived.ListCases
import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# A fixed place of a list of reals

`placeFn index values` is the entry of `values` at `index`, zero past its end.
It is `index + 1` nested matches on the list, the form a reader of affine
functions of a list reads an entry in.
-/

namespace RePPL.Distributions.Functions.List

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode
  eval_listCases)
open Surface.Derived
open Probability.Analysis.Gaussian (entry)

def placeFirst {c : Ctx} : Val c (.arrow (.list (.real .all)) (.real .all)) :=
  ch% fun (values : List ℝ) =>
    match values with
    | [] => 0
    | value :: rest => value

def placeLater {c : Ctx} (later : Val c (.arrow (.list (.real .all)) (.real .all))) :
    Val c (.arrow (.list (.real .all)) (.real .all)) :=
  ch% fun (values : List ℝ) =>
    match values with
    | [] => 0
    | value :: rest => later rest

/-- Reads the real entry at static position `index` from a runtime list of reals
(such as extracting one latent state coordinate from a Gaussian belief vector),
returning `0` if the list is shorter than `index + 1`.

Expanded as `index + 1` nested pattern matches on the list so affine-expression
analyzers can inspect the coordinate projection statically. -/
def placeFn {c : Ctx} : Nat → Val c (.arrow (.list (.real .all)) (.real .all))
  | 0 => placeFirst
  | index + 1 => placeLater (placeFn index)

theorem placeFirst_reals {c : Ctx} (env : Env base c) (pure : Pure (placeFirst (c := c)))
    (values : (Ty.list (.real .all)).denote base) :
    ((placeFirst (c := c)).eval base pure env values).val = entry (reals values) 0 := by
  revert pure
  unfold placeFirst
  intro pure
  simp only [phrase_eval, eval_listCases, Declared.Term.Arms.denote, Ty.share, Var.get,
    LiteralForm.denote]
  unfold reals
  cases denoteDecode base (.real .all) values with
  | nil => exact rat_zero
  | cons head tail => rfl

theorem placeLater_pure {c : Ctx} {later : Val c (.arrow (.list (.real .all)) (.real .all))}
    (pure : Pure (placeLater later)) : Pure later := by
  revert pure
  unfold placeLater
  intro pure
  have arms := (Declared.Law.cases_pure (show Pure (Declared.Term.cases _ _) from pure)).1
  exact (later.admitted_rename _).symm.trans
    (Pure.left (Pure.left (Pure.left (Bool.and_eq_true_iff.mp arms).2)))

theorem placeLater_reals {c : Ctx} (later : Val c (.arrow (.list (.real .all)) (.real .all)))
    (env : Env base c) (pure : Pure (placeLater later))
    (values : (Ty.list (.real .all)).denote base) :
    ((placeLater later).eval base pure env values).val =
      match denoteDecode base (.real .all) values with
      | [] => Probability.Real.Construction.Dedekind.zero
      | _ :: tail =>
          (later.eval base (placeLater_pure pure) env (denoteEncode base (.real .all) tail)).val := by
  revert pure
  unfold placeLater
  intro pure
  simp only [phrase_eval, eval_listCases, Declared.Term.Arms.denote, Ty.share, Var.get,
    Phrase.eval_rename, JDen.comap, Syntax.Binding.Renaming.eval_skip,
    Syntax.Binding.Renaming.eval_weaken, LiteralForm.denote]
  cases denoteDecode base (.real .all) values with
  | nil => exact rat_zero
  | cons head tail => rfl

theorem placeLater_pure_of {c : Ctx} {later : Val c (.arrow (.list (.real .all)) (.real .all))}
    (laterPure : Pure later) : Pure (placeLater later) := by
  unfold placeLater
  simp only [Syntax.Core.Pure, phrase_walk, Declared.Term.cases, Declared.Term.Arms.select,
    Phrase.admitted, Bool.true_and]
  rw [Phrase.admitted_rename, laterPure]
  rfl

theorem placeFn_pure {c : Ctx} : (index : Nat) → Pure (placeFn (c := c) index)
  | 0 => rfl
  | index + 1 => placeLater_pure_of (placeFn_pure index)

theorem placeFn_reals {c : Ctx} : (index : Nat) → (env : Env base c) →
    (pure : Pure (placeFn (c := c) index)) → (values : (Ty.list (.real .all)).denote base) →
    ((placeFn (c := c) index).eval base pure env values).val = entry (reals values) index
  | 0, env, pure, values => placeFirst_reals env pure values
  | index + 1, env, pure, values => by
      refine (placeLater_reals (placeFn index) env pure values).trans ?_
      obtain ⟨list, rfl⟩ : ∃ list, values = realList list := ⟨_, (realList_reals values).symm⟩
      rw [reals_realList, decode_realList]
      cases list with
      | nil => rfl
      | cons head tail =>
          refine (placeFn_reals index env _ (realList tail)).trans ?_
          rw [reals_realList]
          rfl

end RePPL.Distributions.Functions.List

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
