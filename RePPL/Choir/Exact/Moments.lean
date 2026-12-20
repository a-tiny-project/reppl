module

public import RePPL.Ch.Carrier.Points
public import RePPL.Ch.Exact.Table.Moments
public import RePPL.Ch.Meaning.Law
public import RePPL.Choir.Exact.Law
public import RePPL.Choir.Law.Refinement
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Exact.Law

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Safe
open Choir.Law.Table.Relation (ground_firstOrder)
open Ch.Meaning.Space.Comparison (ofAtomic ofAtomic_toAtomic)
open Probability Probability.Measure Probability.Real

variable [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {result : Ty}
  {source target : ⊢ Prob result} {table : Ch.Exact.Table (result.denote Ch.Exact.Core.base)}

@[trust_claim] theorem checkedClosed_refines
    (rewrite : Rewrite.LawRefines source target) (safe : Safe source Set.univ)
    (exactLaw : Choir.Law.Loop.ExactLaw target) (ground : Semantics.Ground result = true)
    (found : checkedClosed target = .ok table) :
    FirstOrder.Values.lawMeasure .prob (ground_firstOrder result ground)
      (Meaning.meaning source safe ()) =
        Ch.Exact.Representation.embedTable (ground_firstOrder result ground)
          table := by
  obtain ⟨lowered, lawful⟩ := Choir.Law.Loop.lowerWithin_refines rewrite safe exactLaw
  rw [← FirstOrder.Values.lawMeasure_embed]
  exact checkedClosed_law ground lowered lawful found

@[trust_claim] theorem moments_of_refinement
    {read : result.denote Ch.Exact.Core.base → Ch.Exact.Term.NNTerm}
    {moments : Ch.Exact.Moments}
    (rewrite : Rewrite.LawRefines source target) (safe : Safe source Set.univ)
    (exactLaw : Choir.Law.Loop.ExactLaw target) (ground : Semantics.Ground result = true)
    (found : checkedClosed target = .ok table) (measured : table.moments? read = some moments)
    (test : result.denote Carrier.Base.base → ENNReal)
    (agree : ∀ row ∈ table.weights, test (Ch.Exact.Representation.embed
      (ground_firstOrder result ground) row.1) =
        ENNReal.finite (read row.1).denote) :
    let law := FirstOrder.Values.lawMeasure .prob
      (ground_firstOrder result ground) (Meaning.meaning source safe ())
    law.IsProbability ∧
    lintegral law test = moments.mean.toENNReal ∧
    lintegral law (fun x => ENNReal.mul (test x) (test x)) = moments.second.toENNReal := by
  let evidence := ground_firstOrder result ground
  rw [checkedClosed_refines rewrite safe exactLaw ground found]
  exact Ch.Exact.Table.moments?_integrals measured evidence.space
    (Ch.Exact.Representation.embed evidence) test (fun _ _ => evidence.singleton_measurable _) agree

@[trust_claim] theorem law_moments
    {read : result.denote Ch.Exact.Core.base → Ch.Exact.Term.NNTerm}
    {moments : Ch.Exact.Moments}
    (rewrite : Rewrite.LawRefines source target) (safe : Safe source Set.univ)
    (exactLaw : Choir.Law.Loop.ExactLaw target) (ground : Semantics.Ground result = true)
    (found : ((checkedClosed target).toOption.bind fun t => t.moments? read) = some moments)
    (test : QuasiBorel.Hom (Ch.Meaning.Space.Types.space result) QuasiBorel.SFinite.weightSpace)
    (agree : let evidence := ground_firstOrder result ground
      ∀ value, test (ofAtomic evidence (Ch.Exact.Representation.embed evidence value)) =
        ENNReal.finite (read value).denote) :
    let law := (Ch.Meaning.Law.law source safe ()).val
    lintegral law test = moments.mean.toENNReal ∧
    lintegral law (fun x => ENNReal.mul (test x) (test x)) = moments.second.toENNReal := by
  obtain ⟨table, ran, measured⟩ := Option.bind_eq_some_iff.mp found
  have ok : checkedClosed target = .ok table := by
    cases h : checkedClosed target <;> simp_all only [Except.toOption, Option.some.injEq, reduceCtorEq]
  let evidence := ground_firstOrder result ground
  let observe := fun point => test (ofAtomic evidence point)
  have measurable : ENNRealMeasurable evidence.space observe :=
    ENNRealMeasurable.comp (QuasiBorel.SFinite.weight_measurable test)
      (FirstOrder.Values.ofAtomic_measurable evidence)
  obtain ⟨_, first, second⟩ := moments_of_refinement rewrite safe exactLaw ground ok measured
    observe fun row _ => agree row.1
  rw [FirstOrder.Values.lawMeasure_eq, lintegral_map _ _ (FirstOrder.Values.toAtomic_measurable evidence)
    measurable] at first
  rw [FirstOrder.Values.lawMeasure_eq, lintegral_map _ _ (FirstOrder.Values.toAtomic_measurable evidence)
    (measurable.mul measurable)] at second
  simp only [observe, ofAtomic_toAtomic] at first second
  exact ⟨first, second⟩

end RePPL.Choir.Exact.Law
