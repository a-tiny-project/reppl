module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Carrier.Base
public import RePPL.Inference.Exact.RuntimeTable

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.ListOps

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Space Probability.Measure Probability.Real

structure Carrier where
  Rows : Ty → Ty
  total : ∀ {ty : Ty}, ty.total = true → (Rows ty).total = true
  nil : ∀ {context : Ctx} {ty : Ty}, Val context (Rows ty)
  cons : ∀ {context : Ctx} {ty : Ty}, Val context (.product ty (.real .nonneg)) →
    Val context (Rows ty) → Val context (Rows ty)
  fold : ∀ {context : Ctx} {ty result : Ty},
    Val context (.arrow (.product ty (.real .nonneg)) (.arrow result result)) → Val context result →
      Val context (Rows ty) → Val context result
  read : ∀ {ty : Ty}, (Rows ty).denote base → List (ty.denote base × NNReal)
  nil_pure : ∀ {context : Ctx} {ty : Ty}, ty.total = true →
    Syntax.Core.Pure (nil : Val context (Rows ty))
  cons_pure : ∀ {context : Ctx} {ty : Ty} {row : Val context (.product ty (.real .nonneg))}
    {rest : Val context (Rows ty)}, ty.total = true → Syntax.Core.Pure row → Syntax.Core.Pure rest →
      Syntax.Core.Pure (cons row rest)
  fold_pure : ∀ {context : Ctx} {ty result : Ty}
    {step : Val context (.arrow (.product ty (.real .nonneg)) (.arrow result result))}
    {start : Val context result} {rows : Val context (Rows ty)}, ty.total = true →
      result.total = true → Syntax.Core.Pure step → Syntax.Core.Pure start → Syntax.Core.Pure rows →
        Syntax.Core.Pure (fold step start rows)
  exists_empty : ∀ {ty : Ty}, ∃ empty : (Rows ty).denote base, read empty = [] ∧
    ∀ {context : Ctx} (total : ty.total = true) (input : Env base context),
      (nil : Val context (Rows ty)).eval base (nil_pure total) input = empty
  read_cons : ∀ {context : Ctx} {ty : Ty} {row : Val context (.product ty (.real .nonneg))}
    {rest : Val context (Rows ty)} (total : ty.total = true) (rowPure : Syntax.Core.Pure row)
    (restPure : Syntax.Core.Pure rest) (input : Env base context),
    read ((cons row rest).eval base (cons_pure total rowPure restPure) input) =
      row.eval base rowPure input :: read (rest.eval base restPure input)
  eval_fold : ∀ {context : Ctx} {ty result : Ty}
    {step : Val context (.arrow (.product ty (.real .nonneg)) (.arrow result result))}
    {start : Val context result} {rows : Val context (Rows ty)} (total : ty.total = true)
    (resultTotal : result.total = true) (stepPure : Syntax.Core.Pure step) (startPure : Syntax.Core.Pure start)
    (rowsPure : Syntax.Core.Pure rows) (input : Env base context),
    (fold step start rows).eval base (fold_pure total resultTotal stepPure startPure rowsPure) input =
      (read (rows.eval base rowsPure input)).foldr (step.eval base stepPure input)
        (start.eval base startPure input)
  tidy : ∀ {context : Ctx} {ty : Ty}, Val context (Rows ty) → Val context (Rows ty)
  tidy_pure : ∀ {context : Ctx} {ty : Ty} {rows : Val context (Rows ty)}, ty.total = true →
    Syntax.Core.Pure rows → Syntax.Core.Pure (tidy rows)
  exists_tidied : ∀ {ty : Ty}, ∃ tidied : (Rows ty).denote base → (Rows ty).denote base,
    (∀ (space : Space (ty.denote base)) (rows : (Rows ty).denote base),
      RuntimeTable.measure space (read (tidied rows)) = RuntimeTable.measure space (read rows)) ∧
    ∀ {context : Ctx} {rows : Val context (Rows ty)} (total : ty.total = true)
      (rowsPure : Syntax.Core.Pure rows) (input : Env base context),
      (tidy rows).eval base (tidy_pure total rowsPure) input = tidied (rows.eval base rowsPure input)

theorem eval_listNil {context : Ctx} {ty : Ty} (pure) (input : Env base context) :
    (.listNil : Val context (.list (.product ty (.real .nonneg)))).eval base pure input =
      Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg)) [] :=
  Surface.Derived.ListLaw.eval_nilValue base pure input

theorem eval_listCons {context : Ctx} {ty : Ty} {row : Val context (.product ty (.real .nonneg))}
    {rest : Val context (.list (.product ty (.real .nonneg)))} (pure)
    (rowPure : Syntax.Core.Pure row) (restPure : Syntax.Core.Pure rest) (input : Env base context) :
    Surface.Derived.ListLaw.denoteDecode base (.product ty (.real .nonneg))
        ((.listCons row rest : Val context (.list (.product ty (.real .nonneg)))).eval base pure
          input) =
      row.eval base rowPure input ::
        Surface.Derived.ListLaw.denoteDecode base (.product ty (.real .nonneg))
          (rest.eval base restPure input) := by
  rw [Surface.Derived.ListLaw.eval_consValue base pure input,
    Surface.Derived.ListLaw.denoteDecode_encode]

theorem eval_listFold {context : Ctx} {ty result : Ty}
    {step : Val context (.arrow (.product ty (.real .nonneg)) (.arrow result result))}
    {start : Val context result} {rows : Val context (.list (.product ty (.real .nonneg)))} (pure)
    (stepPure : Syntax.Core.Pure step) (startPure : Syntax.Core.Pure start)
    (rowsPure : Syntax.Core.Pure rows) (input : Env base context) :
    (.listFold step start rows : Val context result).eval base pure input =
      (Surface.Derived.ListLaw.denoteDecode base (.product ty (.real .nonneg))
          (rows.eval base rowsPure input)).foldr
        (step.eval base stepPure input) (start.eval base startPure input) :=
  Surface.Derived.ListLaw.eval_foldValue base stepPure startPure rowsPure input

def listRead {ty : Ty}
    (rows : (Syntax.List.Declaration.ty (.product ty (.real .nonneg))).denote base) :
    List (ty.denote base × NNReal) :=
  Syntax.List.Schema.decode
    (cast (Surface.Derived.List.Denote.denote_eq base (.product ty (.real .nonneg))) rows)

theorem listRead_eq {ty : Ty}
    (rows : (Syntax.List.Declaration.ty (.product ty (.real .nonneg))).denote base) :
    listRead rows = Surface.Derived.ListLaw.denoteDecode base (.product ty (.real .nonneg)) rows :=
  (congrFun (Surface.Derived.ListLaw.denoteDecode_eq_cast base (.product ty (.real .nonneg)))
    rows).symm

noncomputable def Carrier.empty (ops : Carrier) {ty : Ty} : (ops.Rows ty).denote base :=
  Classical.choose ops.exists_empty

theorem Carrier.read_empty (ops : Carrier) {ty : Ty} :
    ops.read (ops.empty : (ops.Rows ty).denote base) = [] :=
  (Classical.choose_spec ops.exists_empty).1

theorem Carrier.eval_nil (ops : Carrier) {context : Ctx} {ty : Ty} (total : ty.total = true)
    (input : Env base context) :
    (ops.nil : Val context (ops.Rows ty)).eval base (ops.nil_pure total) input = ops.empty :=
  (Classical.choose_spec ops.exists_empty).2 total input

noncomputable def Carrier.tidied (ops : Carrier) {ty : Ty} :
    (ops.Rows ty).denote base → (ops.Rows ty).denote base :=
  Classical.choose ops.exists_tidied

theorem Carrier.measure_tidied (ops : Carrier) {ty : Ty} (space : Space (ty.denote base))
    (rows : (ops.Rows ty).denote base) :
    RuntimeTable.measure space (ops.read (ops.tidied rows)) =
      RuntimeTable.measure space (ops.read rows) :=
  (Classical.choose_spec ops.exists_tidied).1 space rows

theorem Carrier.eval_tidy (ops : Carrier) {context : Ctx} {ty : Ty}
    {rows : Val context (ops.Rows ty)} (total : ty.total = true)
    (rowsPure : Syntax.Core.Pure rows) (input : Env base context) :
    (ops.tidy rows).eval base (ops.tidy_pure total rowsPure) input =
      ops.tidied (rows.eval base rowsPure input) :=
  (Classical.choose_spec ops.exists_tidied).2 total rowsPure input

end RePPL.Inference.Exact.Enumerate.ListOps
