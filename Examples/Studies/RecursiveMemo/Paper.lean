module

public import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Meaning.RecursiveMemo
public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Substituted
public import RePPL.Ch.Meaning.Declared.Combinators
public import RePPL.Ch.Meaning.Measurable.CanonicalLaws
public import RePPL.Inference.Density.Distributions.NormalPolarFamily
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Surface.Notation

@[expose] public noncomputable section
set_option autoImplicit false
open RePPL Ch Ch.Syntax.Core
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)
namespace Examples.Studies.RecursiveMemo.Paper

abbrev RowId : Ch.Syntax.Type.Ty := .nat
abbrev Word : Ch.Syntax.Type.Ty := .nat

ch def urn (α : ℝ>0) ⊢ Prob (ℕ → ℝ) :=
  mem rec draw (i : ℕ) ↦ do
    let u ← uniform
    let j := natFloor
      (toReal u * (toReal i + toReal α))
    if j < i then
      return draw j
    else
      gaussian (0, 1)

ch def client (α : ℝ>0) ⊢ Prob (ℝ × ℝ) := do
  let draw ← urn α
  return (draw 9, draw 4)

ch data Query where
  | base : Query
  | noisy : RowId → Query
  | scale : ℝ → RowId → Query
  | max : RowId → RowId → Query
  | countMax : List RowId → Query

open Examples.Studies.RecursiveMemo.Paper.Query

abbrev Row : Ch.Syntax.Type.Ty := ty% Query × ℝ

ch def isMax (q : Query) ⊢ ℝ :=
  match q with
  | base => 0
  | noisy a => 0
  | scale c a => 0
  | max a b => 1
  | countMax rows => 0

ch def query ⊢ Prob Query := do
  let kind ← uniform
  let first ← uniform
  let second ← uniform
  let a := natFloor (toReal first * 3)
  let b := natFloor (toReal second * 3)
  return if toReal kind < 1 / 4 then noisy a
    else if toReal kind < 1 / 2 then scale 2 a
    else if toReal kind < 3 / 4 then Query.max a b
    else countMax [a, b]

ch def run (q : Query) (below : RowId → Row) ⊢ Prob ℝ :=
  match q with
  | base => pure 0
  | noisy a => gaussian ((below a).2, 1)
  | scale c a => pure (c * (below a).2)
  | max a b => pure (if (below a).2 < (below b).2 then (below b).2 else (below a).2)
  | countMax rows => pure (∑ a ∈ rows, isMax (below a).1)

@[safe_rule] theorem run_safe : Ch.Meaning.Safe run Probability.Measure.Set.univ := by safe

ch def tower ⊢ Prob ((ℕ × RowId) → Row) :=
  mem rec row (key : ℕ × RowId) by key.1 ↦
    match key.1 with
    | 0 => do
      let v ← gaussian (0, 1)
      return (base, v)
    | m + 1 => do
      let q ← query
      let v ← run q (fun (s : RowId) => row (m, s))
      return (q, v)

ch def vocabulary ⊢ Prob Word := do
  let w ← uniform
  return natFloor (toReal w * 1000)

ch def slot (context : List Word) (i : ℕ) ⊢ ℕ :=
  match context with
  | [] => i
  | head :: shorter => natFloor (toReal i * 1000) + head

ch def backoff (α : ℝ>0) ⊢ Prob ((List Word × ℕ) → Word) :=
  mem rec dish (key : List Word × ℕ) by (key.1.length, key.2) ↦ do
    let u ← uniform
    let j := natFloor (toReal u * (toReal key.2 + toReal α))
    if j < key.2 then
      return dish (key.1, j)
    else match key.1 with
      | [] => vocabulary
      | head :: shorter => return dish (shorter, slot key.1 key.2)

open RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Carrier.Space

theorem urnMeaning : FirstOrderInterpretation (FirstOrderContext.cons (.real .positive) .nil)
    (.memo .nat (.real .all)) urn := by
  refine ⟨Ch.Meaning.Safe.memRecOn _ _ rfl (.real .all) ?_⟩
  safe

theorem urn_layered (α : (Ch.Syntax.Type.Ty.real .positive).denote Ch.Carrier.Base.base) :
    urnMeaning.Layered (α, ()) := urnMeaning.layered (α, ())

def wordsKey : Key (.list Word) :=
  .data 0 (.cons (.cons .unit (.cons .nat .nil)) .nil)

theorem backoffMeaning : FirstOrderInterpretation (FirstOrderContext.cons (.real .positive) .nil)
    (.memo (.product wordsKey .nat) .nat) backoff := by
  refine ⟨Ch.Meaning.Safe.memRecOn _ _ rfl .nat ?_⟩
  safe

abbrev rowFirstOrder : Ch.Syntax.FirstOrder Row := by first_order

theorem towerMeaning : FirstOrderInterpretation FirstOrderContext.nil
    (.memo (.product .nat .nat) rowFirstOrder) tower := by
  refine ⟨Ch.Meaning.Safe.memRecOn _ _ rfl rowFirstOrder ?_⟩
  safe

theorem tower_layered : towerMeaning.Layered () := towerMeaning.layered ()

abbrev backoffKey : Ch.Syntax.Type.Ty := .product (.list Word) .nat

abbrev backoffBody :
    Code [backoffKey, .arrow backoffKey (.sum .unit Word), .real .positive] .prob Word :=
  match backoff with
  | .memRec _ _ _ body => body
  | _ => ch% pure 0

abbrev backoffRank : Val [backoffKey] (.product .nat .nat) :=
  ch% key ⊢ (key.1.length, key.2)

def backoffBodyKernel (α : (Ch.Syntax.Type.Ty.real .positive).denote Ch.Carrier.Base.base) :=
  FirstOrderInterpretation.recursiveBody (.cons (.real .positive) .nil)
    (.product wordsKey .nat) .nat (.product .nat .nat) backoffRank backoffBody backoffMeaning (α, ())

theorem backoff_layered (α : (Ch.Syntax.Type.Ty.real .positive).denote Ch.Carrier.Base.base) :
    Probability.Measure.Kernel.IsLayered
      (Probability.Measure.Kernel.WellOrder.lex .nat .nat)
      (fun key => backoffRank.evalV Ch.Carrier.Base.base (key, ()))
      (backoffBodyKernel α) () (backoffMeaning.kernel (α, ())) :=
  FirstOrderInterpretation.kernel_memRec_isLayered (.cons (.real .positive) .nil)
    (.product wordsKey .nat) .nat (.product .nat .nat) backoffRank backoffBody backoffMeaning (α, ())

end Examples.Studies.RecursiveMemo.Paper
