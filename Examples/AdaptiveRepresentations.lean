module

public import Examples.Representations
meta import Trust.Claim
meta import Examples.Representations
meta import RePPL.Inference.Memo.Gather
meta import RePPL.Choir.Law.Selection
meta import RePPL.Choir.Lower.Fusion.Default

@[expose] public section

set_option autoImplicit false

namespace Examples.Representations

open Probability RePPL RePPL.Ch Ch.Data Ch.Syntax.Type Ch.Syntax.Core Ch.Meaning

def sameEnds (n k : Nat) : [(Fin [n])^[k + 1]] ⊢ 𝔹 :=
  ch% keys ⊢ keys[0] == keys[Fin.last k]

theorem sameEnds_safe (n k : Nat) : Safe (sameEnds n k) Measure.Set.univ :=
  Safe.indexEq (IndexTensor.get_safe _ (Safe.var _)) (IndexTensor.get_safe _ (Safe.var _))

def adaptive (n k : Nat) : Implementation n k :=
  let sparse := implement n k (IndexedStore.association [n] .bool)
  let packed := implement n k (IndexedStore.packed n)
  ⟨Code.ite (sameEnds n k) sparse.val packed.val,
    sparse.property.branch packed.property (repeated_safe n k) (sameEnds_safe n k)⟩

def broadcast (n k : Nat) (fallback : Implementation n k := implement n k (IndexedStore.packed n)) :
    Implementation n k := by
  refine Inference.Memo.Gather.broadcast (keys := [n]) (lanes := [k + 1])
    (⟨0, Nat.zero_lt_succ _⟩, ()) .bool ?_ fallback
  safe

open Choir.Dialect Choir.Lower

def dispatch {n k : Nat} (plan : Implementation n k) (allowExhaustion := true) :=
  Selection.best? (Choir.Law.Open.assessPlain [plan] id Limits.executing
    (fun _ => score (k + 1 + IndexedStore.wordCount n) allowExhaustion))

@[trust_claim] theorem dispatchLaw {n k : Nat} {plan : Implementation n k} {allowExhaustion : Bool}
    {winner : Selection.Choice (Implementation n k)}
    (chosen : dispatch plan allowExhaustion = some winner) :
    Module.lawAt (.tensor [k + 1] (.index [n])) (.tensor [k + 1] .bool) winner.output =
      some (QuasiBorel.Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space (.tensor [k + 1] .bool)))
        (Safe.Meaning.meaning (@repeated n k) (repeated_safe n k))) :=
  (Choir.Law.Open.selectedPlain_refines (implement := id) (candidates := [plan])
    (limits := Limits.executing) (score := fun _ => score (k + 1 + IndexedStore.wordCount n) allowExhaustion)
    chosen (repeated_safe n k)).2.2

end Examples.Representations
