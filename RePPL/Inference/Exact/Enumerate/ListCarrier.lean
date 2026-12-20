module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Carrier.Base
public import RePPL.Inference.Exact.Enumerate.ListOps
public import RePPL.Inference.Exact.Enumerate.Compact

@[expose] public section

/-! # The list carriers

A row carrier says how a table is held and what `tidy` does to it after each
step of a fold. The two carriers here hold a table as a list of rows and read
it the same way. A program's writer picks one.

`listCarrier` merges the rows of equal value, so a table is bounded by the
states a loop can be in. `pathCarrier` does nothing, so a table has a row for
every path through the loop. The merge is code the program then carries: about
140 operations, and 43 relocations in its native image, however many folds
call it.

Two rows of Pluck's Table 1 show the trade. Sorted List's table is 38 rows
over its paths and 3 merged; its sampler is 1,888 operations and 503
relocations with `pathCarrier` and 2,028 and 546 with `listCarrier`, past the
default 512 relocations, so its row names `pathCarrier`. PCFG's table over its
paths grows by three rows at each of 23 terminals and is 2 rows merged; its
sampler is 1,657 operations with `listCarrier`, which its row names. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.ListOps

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Probability.Real

/-- The carrier that holds a table as a list of rows and tidies it by key:
where the row type has a key, the rows of equal value are merged after each
fold step, so the table holds at most one row for each value. -/
def listCarrier : Carrier where
  Rows := fun ty => .list (.product ty (.real .nonneg))
  total total := by
    exact (Surface.Derived.List.Denote.total_eq (.product _ (.real .nonneg))).trans
      (Bool.and_eq_true_iff.mpr ⟨total, rfl⟩)
  nil := fun {context ty} => (ch% [] : Val context (.list (.product ty (.real .nonneg))))
  cons := fun {context ty} row rest =>
    (ch% row :: rest : Val context (.list (.product ty (.real .nonneg))))
  fold := fun {context ty result} step start rows =>
    (ch% foldr step start rows : Val context result)
  read rows := listRead rows
  nil_pure total := Surface.Derived.List.nilValue_pure (Bool.and_eq_true_iff.mpr ⟨total, rfl⟩)
  cons_pure _ rowPure restPure := Surface.Derived.List.consValue_pure rowPure restPure
  fold_pure _ _ stepPure startPure rowsPure := Surface.Derived.List.foldValue_pure stepPure
    startPure rowsPure
  exists_empty :=
    ⟨Surface.Derived.ListLaw.denoteEncode base (.product _ (.real .nonneg)) [],
      (listRead_eq _).trans
        (Surface.Derived.ListLaw.denoteDecode_encode base (.product _ (.real .nonneg)) []),
      fun _ input => eval_listNil _ input⟩
  read_cons _ rowPure restPure input := (listRead_eq _).trans
    ((eval_listCons _ rowPure restPure input).trans (congrArg _ (listRead_eq _).symm))
  eval_fold _ _ stepPure startPure rowsPure input :=
    (eval_listFold _ stepPure startPure rowsPure input).trans
      (congrArg (fun rows => List.foldr _ _ rows) (listRead_eq _).symm)
  tidy := fun {context ty} rows => Compact.tidyCode rows
  tidy_pure total rowsPure := Compact.tidyCode_pure total rowsPure
  exists_tidied := Compact.tidyCode_law

/-- The carrier that holds a table as a list of rows and leaves it as it is
after each fold step: one row for every path. It reads a table as
`listCarrier` does. -/
def pathCarrier : Carrier :=
  { listCarrier with
    tidy := fun rows => rows
    tidy_pure := fun _ rowsPure => rowsPure
    exists_tidied := ⟨id, fun _ _ => rfl, fun _ _ _ => rfl⟩ }

end RePPL.Inference.Exact.Enumerate.ListOps
