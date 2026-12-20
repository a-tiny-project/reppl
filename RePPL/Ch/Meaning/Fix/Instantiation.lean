module

public import RePPL.Ch.Meaning.Fix.Kernel
public import RePPL.Ch.Meaning.Fold.Laws
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Instantiation

open Probability Probability.QuasiBorel

namespace FixScope

variable {context current : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}

def _root_.RePPL.Ch.Meaning.Safe.FixScope.Realizes
    (scope : Safe.FixScope state result context current)
    (family : SFinite.FamilyHom
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result))
    (input : (Space.Types.environment current).Carrier) : Prop :=
  ∀ initial,
    Space.Types.lookup scope.again input initial = family ⟨(initial, scope.outer input), trivial⟩

theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.Realizes.cons
    {scope : Safe.FixScope state result context current}
    {family : SFinite.FamilyHom
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result)}
    {input : (Space.Types.environment current).Carrier} (realizes : scope.Realizes family input)
    {bound : Syntax.Type.Ty} (value : (Space.Types.space bound).Carrier) :
    (scope.cons bound).Realizes family (value, input) :=
  realizes

end FixScope

noncomputable def againAt {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    (family : SFinite.FamilyHom
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result))
    (input : (Space.Types.environment context).Carrier) :
    Hom (Space.Types.space state) (SFinite.object (Space.Types.space result)) :=
  Hom.comp family
    (Hom.subtypeLift (Space.pair (Hom.identity _) (Hom.constant _ _ input)) Measure.Set.univ
      (fun _ => trivial))

namespace Fix.KernelRead

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
  {stateOut : Syntax.FirstOrder state} {evidence : Carrier.Space.FirstOrderContext context}
  {o : Syntax.FirstOrder result}

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Fix.Kernel.KernelRead.specializes
    {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
    {inner : Carrier.Space.FirstOrderContext scope.erased}
    {built : Kernel.Built stateOut evidence scope inner} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {code : Syntax.Core.Code current grade ty} {out : Syntax.FirstOrder ty}
    (reading : Kernel.KernelRead stateOut evidence o built code out) :
    ∃ safe : Safe code Measure.Set.univ,
      ∀ region : Safe.Region current,
        ∃ reads : Kernel.KernelRead.Reads scope code region,
          ∀ family point,
            scope.Realizes family point.val →
              ((Safe.fixChild scope code (Safe.denoteOn code region)
                      (Safe.fixRead code scope Measure.Set.univ region)).get
                    reads).operator
                  family point =
                Space.Monad.Laws.embed grade (Space.Types.space ty)
                  (Safe.Meaning.meaning code safe point.val) := by
  induction reading with
  | @independent current scope inner built grade ty code out dropped found safe =>
      obtain ⟨codeSafe, _⟩ := built.dropped_safe found safe Measure.Set.univ
      refine ⟨codeSafe, fun region => ?_⟩
      have regional := Safe.safe_restrict code (fun _ _ => trivial) codeSafe (smaller := region)
      obtain ⟨reads, equal⟩ := Induction.fixChild_own_operator scope Measure.Set.univ code
        (congrArg Option.isSome found) regional
      refine ⟨reads, fun family point _ => (equal family point).trans ?_⟩
      exact congrArg (Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun
        (Safe.Meaning.meaningOn_eq_meaning code codeSafe regional point)
  | @call current scope inner built argument dropped found safe =>
      obtain ⟨argumentSafe, _⟩ := built.dropped_safe found safe Measure.Set.univ
      have codeSafe := Safe.force (Safe.app (Safe.var scope.again) argumentSafe)
      refine ⟨codeSafe, fun region => ?_⟩
      have regional :=
        Safe.safe_restrict argument (fun _ _ => trivial) argumentSafe (smaller := region)
      obtain ⟨reads, equal⟩ := Induction.fixChild_call_operator scope Measure.Set.univ argument
        (congrArg Option.isSome found) regional (fun _ => trivial)
      refine ⟨reads, fun family point realizes => (equal family point).trans ?_⟩
      have argumentEqual := Safe.Meaning.meaningOn_eq_meaning argument argumentSafe regional point
      rw [Safe.Values.force_apply _ _ (Safe.app (Safe.var scope.again) argumentSafe),
        Safe.Values.app_apply _ _ _ (Safe.var scope.again) argumentSafe, Safe.Values.var_apply]
      change family ⟨(Safe.meaningOn argument region regional point, scope.outer point.val), trivial⟩ =
        Space.Types.lookup scope.again point.val (Safe.Meaning.meaning argument argumentSafe point.val)
      rw [argumentEqual]
      exact (realizes _).symm
  | @bind current scope inner built first ty left right source body firstOut out named
      sourceRead bodyRead sourceIH bodyIH =>
      obtain ⟨sourceSafe, sourceSpecializes⟩ := sourceIH
      obtain ⟨bodySafe, bodySpecializes⟩ := bodyIH
      have codeSafe := Safe.bind sourceSafe bodySafe
      refine ⟨codeSafe, fun region => ?_⟩
      obtain ⟨sourceReads, sourceEqual⟩ := sourceSpecializes region
      obtain ⟨bodyReads, bodyEqual⟩ := bodySpecializes (region.extend first)
      obtain ⟨reads, equal⟩ := Induction.fixChild_bind_operator scope Measure.Set.univ source body named
        sourceReads bodyReads
      refine ⟨reads, fun family point realizes => (equal family point).trans ?_⟩
      rw [Safe.Meaning.bind_embed_everywhere source body codeSafe sourceSafe bodySafe point.val]
      apply SFinite.bind_congr (sourceEqual family point realizes)
      intro value
      exact bodyEqual family (region.extendMap first (value, point)) (realizes.cons value)
  | @cases current scope inner built left right ty grade scrutinee first second sumOut out
      named dropped found safe firstRead secondRead firstIH secondIH =>
      obtain ⟨scrutineeSafe, _⟩ := built.dropped_safe found safe Measure.Set.univ
      obtain ⟨firstSafe, firstSpecializes⟩ := firstIH
      obtain ⟨secondSafe, secondSpecializes⟩ := secondIH
      have codeSafe := Fold.Laws.sumCases_safe_everywhere scrutineeSafe firstSafe secondSafe
      refine ⟨codeSafe, fun region => ?_⟩
      have regional :=
        Safe.safe_restrict scrutinee (fun _ _ => trivial) scrutineeSafe (smaller := region)
      obtain ⟨firstReads, firstEqual⟩ :=
        firstSpecializes (region.leftCases (Safe.meaningOn scrutinee region regional))
      obtain ⟨secondReads, secondEqual⟩ :=
        secondSpecializes (region.rightCases (Safe.meaningOn scrutinee region regional))
      obtain ⟨reads, equal⟩ := Induction.fixChild_cases_operator scope Measure.Set.univ scrutinee first second
        named (congrArg Option.isSome found) regional firstReads secondReads
      refine ⟨reads, fun family point realizes => ?_⟩
      have tags := Safe.Meaning.meaningOn_eq_meaning scrutinee scrutineeSafe regional point
      rw [Safe.Meaning.sumCases_everywhere scrutinee first second codeSafe scrutineeSafe firstSafe
          secondSafe,
        Space.Operations.sumCases_apply]
      cases tagged : Safe.meaningOn scrutinee region regional point with
      | inl value =>
          rw [← tags, tagged]
          exact ((equal family point).1 value tagged).trans
            (firstEqual family ⟨(value, point.val), point.property, tagged⟩ (realizes.cons value))
      | inr value =>
          rw [← tags, tagged]
          exact ((equal family point).2 value tagged).trans
            (secondEqual family ⟨(value, point.val), point.property, tagged⟩ (realizes.cons value))

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Fix.Kernel.KernelRead.operator_eq_of_erase
    {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
    {inner : Carrier.Space.FirstOrderContext scope.erased}
    {built : Kernel.Built stateOut evidence scope inner} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {code : Syntax.Core.Code current grade ty} {out : Syntax.FirstOrder ty}
    (reading : Kernel.KernelRead stateOut evidence o built code out)
    {first second : Safe.Region current} (firstReads : Kernel.KernelRead.Reads scope code first)
    (secondReads : Kernel.KernelRead.Reads scope code second)
    (family : SFinite.FamilyHom
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result))
    (firstPoint : first.space.Carrier) (secondPoint : second.space.Carrier)
    (erased : built.erase firstPoint.val = built.erase secondPoint.val) :
    ((Safe.fixChild scope code (Safe.denoteOn code first)
            (Safe.fixRead code scope Measure.Set.univ first)).get
          firstReads).operator
        family firstPoint =
      ((Safe.fixChild scope code (Safe.denoteOn code second)
            (Safe.fixRead code scope Measure.Set.univ second)).get
          secondReads).operator
        family secondPoint := by
  obtain ⟨_, firstCommutes⟩ := reading.commutes first
  obtain ⟨_, secondCommutes⟩ := reading.commutes second
  apply FirstOrder.Values.lawMeasure_injective .sfin out
  rw [FirstOrder.Values.lawMeasure_eq, FirstOrder.Values.lawMeasure_eq]
  exact (firstCommutes.2 family firstPoint).trans
    ((congrArg
        (fun input =>
          (reading.op ((Kernel.rootView stateOut evidence o).certified family)).kernel input)
        erased).trans
      (secondCommutes.2 family secondPoint).symm)

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Fix.Kernel.KernelRead.operator_specializes
    {body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    (reading : Kernel.KernelRead stateOut evidence o Kernel.Built.root body o) :
    ∃ safe : Safe body Measure.Set.univ,
      ∀ family initial input,
        (Law.fixOperator body Measure.Set.univ reading.fixReads).operator family
            ⟨(initial, input), trivial⟩ =
          Safe.Meaning.meaning body safe (initial, (againAt family input, input)) := by
  obtain ⟨safe, specializes⟩ := reading.specializes
  obtain ⟨reads, equal⟩ := specializes Measure.Set.univ
  refine ⟨safe, fun family initial input => ?_⟩
  have entry := Safe.Invariant.entry_val (result := result)
    (Measure.Set.univ : Safe.Invariant state context) ⟨(initial, input), trivial⟩
  have erasedEntry := congrArg (fun point : (Space.Types.environment
    (state :: .arrow state (.thunk .sfin result) :: context)).Carrier =>
      (Space.Comparison.toAtomic stateOut point.1,
        FirstOrder.Values.toAtomicEnvironment evidence point.2.2)) entry
  have erased : Kernel.Built.erase
        (Kernel.Built.root (stateOut := stateOut) (evidence := evidence) (result := result))
        ((Safe.Invariant.entry (Measure.Set.univ : Safe.Invariant state context))
          ⟨(initial, input), trivial⟩).val =
      Kernel.Built.erase
        (Kernel.Built.root (stateOut := stateOut) (evidence := evidence) (result := result))
        (initial, (againAt family input, input)) := erasedEntry
  exact (reading.operator_eq_of_erase reading.fixReads reads family
      ((Safe.Invariant.entry Measure.Set.univ) ⟨(initial, input), trivial⟩)
      ⟨(initial, (againAt family input, input)), trivial⟩ erased).trans
    (equal family _ (fun _ => rfl))

end Fix.KernelRead

end RePPL.Ch.Meaning.Fix.Instantiation
