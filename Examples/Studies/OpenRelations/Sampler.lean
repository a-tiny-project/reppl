module

public import Examples.Studies.OpenRelations.Text
public import RePPL.Ch.Meaning.Declared.Combinators
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.Weighted.Unit
import RePPL.Inference.Weighted.Combinators
public import RePPL.Ch.Meaning.Fix.Drift
public import RePPL.Choir.Deliver
meta import RePPL.Inference.Derive.Command
meta import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations.Model

open RePPL RePPL.Ch RePPL.Inference.Derive RePPL.Inference.Weighted.Request

@[local safe_rule] theorem utf8_safe {Γ : RePPL.Ch.Syntax.Core.Ctx} (s : String) :
    Meaning.Safe (utf8 (Γ := Γ) s) Probability.Measure.Set.univ := by
  unfold utf8
  induction s.toUTF8.data.toList with
  | nil => exact Meaning.Safe.listNil
  | cons b rest ih => exact Meaning.Safe.listCons (Meaning.Safe.literal _ _) ih

open RePPL.Ch.Meaning.Fix.Drift

abbrev stopPotential : Ch.Syntax.Core.Val [.list .unit] .nat := ch% state ⊢ 2

@[local safe_rule] theorem length_safe : Meaning.Safe openLength Probability.Measure.Set.univ := by
  unfold openLength
  refine stateLoop_safe _ (by safe) _ (Potential.ofVal stopPotential (by safe)) (scale := ?s)
    (bound := ?b) ?expects 1 ?scale (by decide) ?decrease
  case expects => drift_spine; drift_expects
  case scale => decide
  case decrease => drift_decrease

theorem document_safe : Meaning.Safe document Probability.Measure.Set.univ := by
  unfold document
  safe

request posterior : WeightedSampler nextByte := by likelihood_weighting

request scored : WeightedSampler forecast := by likelihood_weighting

end Examples.Studies.OpenRelations.Model
