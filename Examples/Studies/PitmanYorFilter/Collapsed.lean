module

public import Examples.Studies.PitmanYorFilter.Model
public import RePPL.Inference.Marginal.Normal
public import RePPL.Inference.Marginal.Population
public import RePPL.Inference.Memo.Strategy
public import RePPL.Inference.Marginal.Frame.Table.Script
public import RePPL.Inference.Marginal.Frame.State
public import RePPL.Inference.SMC.Loop
public import RePPL.Inference.Weighted.Cells.Bind
public import RePPL.Inference.Weighted.Combinators
public import RePPL.Inference.Derive.Command
meta import RePPL.Inference.Derive.Command

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.PitmanYorFilter.Collapsed

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Leaves RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.CallFacts RePPL.Inference.Marginal.Frame.Loop
open RePPL.Inference.Marginal.Frame.Table
open RePPL.Inference.Marginal.Frame.State
open RePPL.Inference.Marginal.Distributions.Normal
open RePPL.Inference.Marginal.Normal (itemWeight_scores)
open RePPL.Inference.Marginal.Linear (LinearAt)
open Inference.Weighted.Request Inference.SMC.Forms.Population
open Inference.Exact.Blocks.ExactBlock Inference.SMC.Prefixes Inference.SMC.Loop
open Inference.Weighted.Estimators.Importance
open Inference.Weighted.Combinators
open Inference.SMC.Population
open Examples.Studies.PitmanYorFilter.Model (model)

local instance : DecidableEq (space .nat).Carrier := inferInstanceAs (DecidableEq Nat)

/-- The table of means as a cell family: a Normal mean of known variance at
every key. -/
noncomputable abbrev means := varianceCell.table Key.nat (.real .all)

noncomputable def collapsed : Collapsed model := by
  apply Collapsed.mk
  defer_mem varianceCell
  fold_state by
    pass
    absorb_entry varianceCell using varianceCell_absorbs
      scoring itemWeight_scores rfl rfl LinearAt.one
  readback

theorem model_law (input : (environment _).Carrier) :
    RePPL.Inference.Marginal.law model collapsed.sourceSafe input =
      RePPL.Inference.Marginal.law collapsed.program collapsed.programSafe input :=
  collapsed.law input

request population (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler collapsed.residual (count := count) :=
  derive using (foldMPopulation (between := between))

noncomputable def readback := collapsed.withReadback (Inference.Memo.memoOnDemand _)

theorem readback_refines : LawRefines collapsed.readback readback.program := readback.refines

request sampler : WeightedSampler model := derive using readback.weighted

request filter (count : Nat) [NeZero count]
    (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler model (count := count) :=
  derive using (readback.population (residual := population (count := count) (between := between)))

end Examples.Studies.PitmanYorFilter.Collapsed
