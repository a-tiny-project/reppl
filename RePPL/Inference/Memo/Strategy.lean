module

public import RePPL.Inference.Core.ProgramRewrite
public meta import RePPL.Inference.Core.Answer.Producer
public meta import RePPL.Inference.Core.Decompose.Select
import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Memo.Allocation
public import RePPL.Inference.Memo.Compile
public import RePPL.Inference.Memo.Eager
public import RePPL.Inference.Memo.Indexed
public import RePPL.Ch.Data.IndexedStore.Dense
public import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Memo

variable {Γ : Ctx} {g : Grade} {A : Ty}

structure Realization (source : Code Γ g A) (build : Code Γ g A → Prop) where
  program : Code Γ g A
  certificate : build program
  present : allocates source = true
  complete : allocates program = false

/-- Compile memo reads to lookups in an explicit store, drawing on the first
read of a key. The source must allocate a table and the compiler must prove
that the result contains no `mem` or `memRec`. -/
@[api marginalization, reducible, macro_inline] def memoOnDemand (source : Code Γ g A)
    (realization : Realization source (Ch.Meaning.Memo.Translate.Compiled source) := by
      constructor
      case present => first | memo_check | fail "memoOnDemand expects a program that allocates a memo table"
      case certificate => memo_compile_ready
      case complete => first | memo_check | fail "memoOnDemand could not prove that it translated every table") :
    Core.ProgramRewrite source :=
  ⟨realization.program, realization.certificate.lawRefines⟩

/-- Tabulate all keys of each memo table before reading it. This requires
at least one table and an eager translation of every allocation. For a
program with both finite and countable keys, we can choose strategies for
the two parts separately with `ProgramRewrite.bind`. -/
@[api marginalization, reducible, macro_inline] def memoEager (source : Code Γ g A)
    (realization : Realization source (Ch.Meaning.Memo.Eager.Compiled source) := by
      constructor
      case present => first | memo_check | fail "memoEager expects a program that allocates a memo table"
      case certificate => memo_eager
      case complete => first | memo_check | fail "memoEager requires every memo table to be tabulated at finite keys") :
    Core.ProgramRewrite source :=
  ⟨realization.program, realization.certificate.lawRefines⟩

variable {shape : Shape} {value : Ty}

/-- Compile the leading memo table using a supplied store. For example,
`memoIndexed (.packed 16) model` packs a Boolean table with sixteen keys.
The table must have index keys and first-order entries. The translation
must leave no memo allocations. -/
@[api marginalization, reducible, macro_inline] def memoIndexed (store : Ch.Data.IndexedStore shape value)
    (source : Code Γ g A)
    (realization : Realization source (Ch.Meaning.Memo.Translate.Typed.Indexed.Compiled store source) := by
      constructor
      case present => first | memo_check | fail "indexed memo compilation expects a memo table"
      case certificate => memo_store
      case complete => first | memo_check | fail "could not prove that indexed memo compilation removed every table") :
    Core.ProgramRewrite source :=
  ⟨realization.program, realization.certificate.lawRefines⟩

/-- Compile a leading memo table indexed by `Fin shape` to a tensor of
optional entries. A missing entry triggers a draw. This is `memoIndexed`
with the dense store inferred from the table. -/
@[api marginalization] abbrev memoDense {Γ : Ctx} {g : Grade} {A : Ty} {shape : Shape} {value : Ty} :=
  @memoIndexed Γ g A shape value (Ch.Data.IndexedStore.dense shape value)

open RePPL.Inference.Core.Answer.Producer in
meta initialize register ``Exact.Sampler.Law.exactSamplerAt fun context => do
  let tables ← Core.Decompose.Select.mentionedConstructs #[``Phrase.mem, ``Phrase.memRec] context.source
  if tables.isEmpty then return {}
  let choices ← #[``memoEager, ``memoOnDemand, ``memoDense].mapM fun strategy => do
    let producer ← spelling strategy
    `(($producer _).exactSampler)
  return { fallback := choices }

end RePPL.Inference.Memo
