module

public import RePPL.Inference.Exact.Rows.Threshold
public import RePPL.Ch.Exact.Representation.View

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Rows

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space Probability.Measure Probability.Real

structure Certificate {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) where
  table : Table context ty
  law : Table.LawRows source table

namespace Certificate

variable {context : Ctx} {ty : Ty}

def ret (value : Val context ty) (pure : Pure value) : Certificate (Code.ret value) :=
  ⟨_, Law.ret_law value pure (Meaning.Safe.of_pure pure _)⟩

def score (weight : Val context (.real .nonneg)) (pure : Pure weight) :
    Certificate (Code.score weight) :=
  ⟨_, Law.score_law weight pure (Meaning.Safe.of_pure pure _)⟩

def bind {first : Ty} {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right ty} (first : Certificate source)
    (next : Certificate continuation) : Certificate (Code.bind source continuation) :=
  ⟨_, Law.bind_law first.law next.law⟩

def lift {source : Code context .prob ty} (first : Certificate source) :
    Certificate (Code.lift source) :=
  ⟨_, Law.lift_law first.law⟩

def flip (probability : RatIn .unitInterval) :
    Certificate (Code.flip (context := context) probability) :=
  ⟨_, Threshold.threshold_law (.literal probability)⟩

def exactRows {context : Ctx} {ty : Ty} (table : Table context ty)
    (input : Env Exact.Core.base context) : Ch.Exact.Table (ty.denote Exact.Core.base) :=
  ⟨table.rows.map fun row =>
    (row.outcome.eval Exact.Core.base row.outcomePure input,
      row.weight.eval Exact.Core.base row.weightPure input)⟩

def acceptsRows {context : Ctx} {ty : Ty} (table : Table context ty)
    (input : Env Exact.Core.base context) : Bool :=
  table.rows.all fun row =>
    Exact.Check.accepts row.outcome row.outcomePure input &&
      Exact.Check.accepts row.weight row.weightPure input

theorem measure_eq {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (table : Table context ty) (input : Env Exact.Core.base context)
    (accepted : acceptsRows table input = true) :
    table.measure result (Exact.Representation.embedEnv environment input) =
      Exact.Representation.embedTable result (exactRows table input) := by
  have toSum (weights : List (ty.denote base × Exact.Term.NNTerm)) :
      (Exact.Table.mk weights).toMeasure result.space =
          Measure.listSum (weights.map fun row =>
            Measure.smul (ENNReal.finite row.2.denote) (Measure.dirac result.space row.1)) := by
    induction weights with
    | nil => rfl
    | cons row rest induction =>
        change Measure.add _ _ = Measure.add _ _
        exact congrArg (Measure.add _) induction
  unfold Table.measure Exact.Representation.embedTable exactRows Ch.Exact.Table.map
  rw [toSum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro row member
  have checked := List.all_eq_true.mp accepted row member
  obtain ⟨outcome, weight⟩ := Bool.and_eq_true_iff.mp checked
  unfold Table.Row.measure
  rw [Exact.Representation.Trust.eval_embed environment result row.outcome row.outcomePure input
      outcome,
    Exact.Representation.Trust.eval_embed environment (.real .nonneg) row.weight row.weightPure
      input weight]
  rfl

theorem kernel_eq {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    (certificate : Certificate source) {environment : FirstOrderContext context}
    {result : FirstOrder ty}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    (input : Env Exact.Core.base context) (accepted : acceptsRows certificate.table input = true) :
    reading.kernel (Exact.Representation.embedEnv environment input) =
      Exact.Representation.embedTable result (exactRows certificate.table input) :=
  (certificate.law.kernel_eq reading _).trans
    (measure_eq environment result certificate.table input accepted)

end Certificate
end RePPL.Inference.Exact.Rows
