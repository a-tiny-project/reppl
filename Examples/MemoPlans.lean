module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.MemoPlans

open RePPL RePPL.Ch
open RePPL.Distributions.Prelude.Bernoulli

ch def sharedCoins {n k : Nat} (keys : (Fin [n])^[k + 1]) ⊢ Prob (𝔹^[k + 1]) := do
  mem coin (key : Fin [n]) ← bernoulli (1/2)
  return ⟨(i : Fin [k + 1]) ↦ coin keys[i]⟩

request automatic (n k : Nat) : ExactSampler (sharedCoins (n) (k)) := derive

request onDemand (n k : Nat) : ExactSampler (sharedCoins (n) (k)) :=
  derive using (memoOnDemand _).exactSampler

request indexed (n k : Nat) : ExactSampler (sharedCoins (n) (k)) :=
  derive using (memoDense _).exactSampler

request packed (n k : Nat) : ExactSampler (sharedCoins (n) (k)) :=
  derive using (memoIndexed (.packed n) _).exactSampler

request tabulateFirst (n k : Nat) : ExactSampler (sharedCoins (n) (k)) :=
  derive using (memoEager _).exactSampler

#deliver byNeed := onDemand 16 3
#deliver byIndex := indexed 16 3
#deliver allAtOnce := tabulateFirst 16 3

request weighted : WeightedSampler byNeed := derive

#deliver withWeight := weighted

ch def separate (keys : ℕ^[5]) ⊢ Prob ((𝔹 × 𝔹)^[5]) := do
  mem coin (key : ℕ) ← do
    let draw ← uniform
    return draw < (1/2)
  vmap keys fun (k : ℕ) => do
    let draw ← uniform
    return (coin (if draw < (1/2) then k else 0), draw < (1/2))

def orderReads : ProgramRewrite separate :=
  rewrite_at% separate (after coin := .unroll)

request serial : ExactSampler separate :=
  derive using (orderReads.andThen (memoOnDemand _)).exactSampler

ch def repeatKey (keys : ℕ^[5]) ⊢ Prob (((𝔹 × 𝔹 × ℕ)^[5]) × 𝔹) := do
  mem coin (key : ℕ) ← do
    let draw ← uniform
    return draw < (1/2)
  let facts ← vmap keys fun (key : ℕ) => do
    let bit ← pure (coin key)
    let draw ← uniform
    return (bit, draw < (1/2), key)
  return (facts, coin keys[0])

def prepareReads : ProgramRewrite repeatKey :=
  rewrite_at% repeatKey (draw facts := .prepareLanes)

request independent : ExactSampler repeatKey :=
  derive using (prepareReads.andThen (memoOnDemand _)).exactSampler

#deliver ordered := serial
#deliver prepared := independent

ch def coupled : Prob (𝔹 × 𝔹) := do
  mem source (i : ℕ) ← bernoulli (1/3)
  mem pair (b : 𝔹) ← pure (source 0)
  return (pair true, pair false)

def mixed : ProgramRewrite coupled :=
  rewrite_at% coupled (source := memoOnDemand _) (pair := memoEager _)

request together : ExactSampler coupled := derive using mixed.exactSampler

#deliver paired := together

end Examples.MemoPlans
