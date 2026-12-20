module

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Meaning.Space.ValueMeasurable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Semantics.ValueMeasurable

open Probability.Measure

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.of_pure
    {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (value : Syntax.Core.Val context ty) (pure : Syntax.Core.Pure value) :
    Meaning.Space.ValueMeasurable environment result value pure := by
  let safe : Meaning.Safe value Set.univ := Meaning.Safe.of_pure pure Set.univ
  have measurable : MeasurableMap environment.space result.space (fun raw =>
    Meaning.Space.Comparison.toAtomic result
      (Meaning.Safe.Meaning.meaning value safe
        (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment raw))) :=
    MeasurableMap.comp (Meaning.FirstOrder.Values.toAtomic_measurable result)
      (MeasurableMap.comp (Meaning.Safe.Meaning.meaning value safe).toMeasurable
        (Meaning.FirstOrder.Values.ofAtomicEnvironment_measurable environment))
  have reading : (fun raw =>
        Meaning.Space.Comparison.toAtomic result
          (Meaning.Safe.Meaning.meaning value safe
            (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment raw))) =
      value.eval Carrier.Base.base pure := by
    funext raw
    apply (Meaning.FirstOrder.Values.related_iff_toAtomic result _ _).mp
    exact Meaning.Safe.Relation.meaning_related value pure safe
      (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment raw) raw
      ((Meaning.FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment environment _ raw).mpr
        (Meaning.FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment environment raw))
  intro set measured
  have equal := congrArg
    (fun evaluator : Syntax.Core.Env Carrier.Base.base context → ty.denote Carrier.Base.base =>
      Set.preimage evaluator set)
    reading
  exact (congrArg environment.space.Measurable equal).mp (@measurable set measured)

end RePPL.Ch.Semantics.ValueMeasurable
