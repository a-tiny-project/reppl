module

public import RePPL.Ch.Cps.AppliedFold.TreeRank
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section FixBridge

/-- Universal semantic bridge: if a readable `.sfin` `fix` body agrees with
`SFinite.ofProbability (evalTree point t a)` whenever its handle agrees with
`SFinite.ofProbability (evalTree point c a')` on all strictly smaller trees
`c`, then `Code.promote (Code.fix (.pair tree arg) body)` is safe on `region`
and denotes `evalTree` everywhere. -/
theorem promoteFix_eq_of_oneStep {ctors : List (List Nat)} (list : FieldList ctors)
    {context : Ctx} {argTy resTy : Ty}
    {region : Region context}
    {tree : Val context (.data [ctors] (.cons list .nil) 0)}
    {arg : Val context argTy}
    (treeSafe : Safe tree region) (argSafe : Safe arg region)
    (body : Code (.product (.data [ctors] (.cons list .nil) 0) argTy ::
      again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy :: context) .sfin resTy)
    (readable : Fix.Congr.Readable Fix.Congr.Opened.root body)
    (bodySafe : Safe body Measure.Set.univ)
    (evalTree : region.space.Carrier →
      (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space argTy).Carrier →
      (Space.Monad.laws .prob (Space.Types.space resTy)).Carrier)
    (oneStep : ∀ (point : region.space.Carrier)
      (t : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
      (a : (Space.Types.space argTy).Carrier)
      (handle : (Space.Types.space (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)).Carrier),
      (∀ (c : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (a' : (Space.Types.space argTy).Carrier),
        Probability.Tree.rank c < Probability.Tree.rank t →
        handle (c, a') = SFinite.ofProbability (evalTree point c a')) →
      Safe.Meaning.meaning body bodySafe ((t, a), (handle, point.val)) =
        SFinite.ofProbability (evalTree point t a)) :
    ∃ (outSafe : Safe (.promote (.fix (.pair tree arg) body)) region),
      ∀ point : region.space.Carrier,
        Safe.meaningOn (.promote (.fix (.pair tree arg) body)) region outSafe point =
          evalTree point (Safe.meaningOn tree region treeSafe point)
            (Safe.meaningOn arg region argSafe point) := by
  let state := Ty.product (.data [ctors] (.cons list .nil) 0) argTy
  obtain ⟨readSafe, reads, specializes⟩ := readable.operator_specializes
  let leastFamily := SFinite.least (Fix.Law.fixOperator body Measure.Set.univ reads)
  have statesEq : ∀ (point : region.space.Carrier) level
      (t : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
      (a : (Space.Types.space argTy).Carrier),
      Probability.Tree.rank t = level →
      SFinite.ofProbability (evalTree point t a) =
        leastFamily ⟨((t, a), point.val), trivial⟩ := by
    intro point level
    induction level using Nat.strongRecOn with
    | ind level ih =>
      intro t a hRank
      have unfoldLeast : leastFamily ⟨((t, a), point.val), trivial⟩ =
          Safe.Meaning.meaning body readSafe
            ((t, a), (Fix.Instantiation.againAt leastFamily point.val, point.val)) := by
        refine (congrArg (fun f : Fix.Congr.Family state resTy context =>
            f ⟨((t, a), point.val), trivial⟩)
          (SFinite.least_unfold (Fix.Law.fixOperator body Measure.Set.univ reads)).symm).trans ?_
        exact specializes leastFamily ⟨((t, a), point.val), trivial⟩
      rw [unfoldLeast, Safe.Meaning.meaning_congr readSafe bodySafe rfl]
      exact (oneStep point t a (Fix.Instantiation.againAt leastFamily point.val)
        fun c a' hLt => (ih _ (hRank ▸ hLt) c a' rfl).symm).symm
  have initSafe : Safe (.pair tree arg) region := Safe.pair treeSafe argSafe
  have fixSafe : Safe (.fix (.pair tree arg) body) region :=
    Fix.Law.fix_safe initSafe (Measure.Set.univ : Safe.Invariant state context)
      (Safe.measurable_of_forall fun _ => trivial) (fun _ => trivial) reads
  have pointEq : ∀ point : region.space.Carrier,
      SFinite.ofProbability
          (evalTree point (Safe.meaningOn tree region treeSafe point)
            (Safe.meaningOn arg region argSafe point)) =
        Safe.meaningOn (.fix (.pair tree arg) body) region fixSafe point := by
    intro point
    rw [Fix.Law.fix_get fixSafe (Measure.Set.univ : Safe.Invariant state context) initSafe
      (fun _ => trivial) reads point]
    have initValEq : (Safe.denoteOn (.pair tree arg) region).get initSafe point =
        (Safe.meaningOn tree region treeSafe point, Safe.meaningOn arg region argSafe point) :=
      (congrArg (fun f => f point) (Safe.meaningOn_eq_get (.pair tree arg) region initSafe)).symm.trans
        (Safe.pairOn_apply tree arg initSafe treeSafe argSafe point)
    exact (statesEq point _ _ _ rfl).trans
      (congrArg leastFamily (Subtype.ext (Prod.ext initValEq.symm rfl)))
  have promoteSafe : Safe (.promote (.fix (.pair tree arg) body)) region :=
    Safe.promoteOn fixSafe fun point => by
      rw [← pointEq point]
      exact SFinite.ofProbability_probability _
  refine ⟨promoteSafe, fun point => ?_⟩
  exact SFinite.ofProbability_injective
    ((Safe.promoteOn_apply _ promoteSafe fixSafe point).trans (pointEq point).symm)

end FixBridge

end RePPL.Ch.Cps.AppliedFold
