module

public import RePPL.Ch.Data.IndexedStore.Association
public import RePPL.Ch.Data.IndexedStore.Dense
public import RePPL.Ch.Data.IndexedStore.Radix
public import RePPL.Ch.Data.IndexedStore.Words
public import RePPL.Inference.Memo.Gather
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Derive.Command
public import RePPL.Choir.Law.Selection
public import RePPL.Choir.Dialect.Signature
public import RePPL.Choir.Law.Fusion.Default
import RePPL.Choir.Deliver
meta import Trust.Claim
meta import RePPL.Ch.Data.IndexedStore.Association
meta import RePPL.Ch.Data.IndexedStore.Dense
meta import RePPL.Ch.Data.IndexedStore.Radix
meta import RePPL.Ch.Data.IndexedStore.Words
meta import RePPL.Inference.Memo.Gather
meta import RePPL.Inference.Derive.Command
meta import RePPL.Choir.Law.Selection
meta import RePPL.Choir.Dialect.Signature
meta import RePPL.Choir.Lower.Fusion.Default

@[expose] public section

set_option autoImplicit false

namespace Examples.Representations

open RePPL Ch Ch.Data
open Inference.Exact.Plan (ExactSampler)

ch def repeated {n k : Nat} (keys : (Fin [n])^[k + 1]) ⊢ Prob (𝔹^[k + 1]) := do
  mem coin (key : Fin [n]) ← do
    let u ← uniform
    return u < (1/2)
  return ⟨(i : Fin [k + 1]) ↦ coin keys[i]⟩

abbrev Implementation (n k : Nat) := Inference.Core.ProgramRewrite (@repeated n k)

def implement (n k : Nat) (store : IndexedStore [n] .bool) : Implementation n k := by
  refine Inference.Memo.Gather.indexed (lanes := [k + 1]) (⟨0, Nat.zero_lt_succ _⟩, ()) .bool ?_ store
  safe

request sharing (n k : Nat) (store : IndexedStore [n] .bool) : ExactSampler (repeated (n) (k)) :=
  derive using (implement n k store).exactSampler

#deliver dense := sharing 16 3 (IndexedStore.dense [16] .bool)
#deliver compact := sharing 16 3 (IndexedStore.denseWith [16] Codec.optionalBool)
#deliver packed := sharing 16 3 (IndexedStore.packed 16)
#deliver words := sharing 256 3 (IndexedStore.packed 256)
#deliver association := sharing 16 3 (IndexedStore.association [16] .bool)
#deliver radix := sharing 16 3 (IndexedStore.radix 16 .bool)

open Choir.Dialect Choir.Lower

def score (limit : Nat) (allowExhaustion : Bool) (m : Module) : Except String Nat := do
  if !allowExhaustion && Signature.regionLoops m.entry then throw "requires an exhaustion result"
  let lanes := m.foldOps (fun width op =>
    if op.mnemonic == .shapeChain then max width op.result.lanes else width) 0
  if lanes > limit then throw s!"shape loop carries {lanes} lanes, limit is {limit}"
  return m.operations

def stores (n : Nat) : List (IndexedStore [n] .bool) :=
  [IndexedStore.dense [n] .bool, IndexedStore.denseWith [n] Codec.optionalBool,
    IndexedStore.packed n, IndexedStore.association [n] .bool, IndexedStore.radix n .bool]

def assess (n k : Nat) {α : Type} (candidates : List α) (store : α → IndexedStore [n] .bool)
    (rank : α → Module → Except String Nat) : List (Selection.Assessment α) :=
  Choir.Law.Open.assessPlain candidates (fun a => implement n k (store a)) Limits.executing rank

def choices (n k limit : Nat) (allowExhaustion := true) : List (Selection.Assessment (IndexedStore [n] .bool)) :=
  assess n k (stores n) id (fun _ => score limit allowExhaustion)

def choose (n k limit : Nat) (allowExhaustion := true) : Option (Selection.Choice (IndexedStore [n] .bool)) :=
  Selection.best? (choices n k limit allowExhaustion)

theorem repeated_safe (n k : Nat) : Meaning.Safe (@repeated n k) Probability.Measure.Set.univ := by
  unfold repeated
  safe
  exact Meaning.Space.Memo.MemoResult.firstOrder _ .bool

@[trust_claim] theorem selectedLaw {n k : Nat} {α : Type} {candidates : List α}
    {store : α → IndexedStore [n] .bool} {rank : α → Module → Except String Nat}
    {winner : Selection.Choice α}
    (chosen : Selection.best? (assess n k candidates store rank) = some winner) :
    lowerWithinAtResult .exact (sharing n k (store winner.candidate)).exhibit = .ok winner.output ∧
      winner.output.admit Limits.executing = .ok () ∧
      Module.lawAt (.tensor [k + 1] (.index [n])) (.tensor [k + 1] .bool) winner.output =
        some (Probability.QuasiBorel.Hom.comp
          (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.tensor [k + 1] .bool)))
          (Meaning.Safe.Meaning.meaning (@repeated n k) (repeated_safe n k))) :=
  Choir.Law.Open.selectedPlain_refines (implement := fun a => implement n k (store a))
    (candidates := candidates) (limits := Limits.executing) (score := rank) chosen (repeated_safe n k)

end Examples.Representations
