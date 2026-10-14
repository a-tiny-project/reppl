import RePPL.Ch.Finite.Sound.Uniform
import RePPL.Ch.Finite.Sound.Categorical
import Trust.Claim

/-! # The evaluator's tables represent the higher-order law

Wherever `Finite.table?` returns a table, the table represents the code's
higher-order law at every input related to the evaluator's environment
(`table_represents`). The relation holds at arbitrary intermediate types: a row
may hold a function or a thunk list, and it shares only its raw value with the
exact one. The statement names no kernel interpretation. At first-order
endpoints it reads as the measure the table represents (`sound_law`).

The proof is one induction over `Phrase`, with one arm per clause of `table?`.
Constructors the evaluator refuses give no table and close vacuously, and so
does a value the checker refuses. A bind reads its continuation only at the
rows its source table lists, because those are the rows the evaluator ran it
at.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real.Construction

/-- The evaluator represents the law at a judgment: wherever it returns a table
for code, the table represents the code's law at every related input. Values
and argument tuples carry no obligation here, because `eval_value_related` is
theirs. -/
def CodeRepresents {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .code grade ty, code =>
      ∀ (interpretable : HigherOrder.Interpretable code) (exact : Env base context)
        (semantic : (HigherOrder.environment context).Carrier),
        InputsRelated context exact semantic → ∀ {table : Table (ty.denote base)},
          Out code exact table →
          TableRepresents ty table (HigherOrder.Laws.embed grade (HigherOrder.space ty)
            (HigherOrder.interpret code interpretable semantic))
  | .val _, _ => True
  | .args _, _ => True

/-- The evaluator represents the law at every judgment. -/
@[trust_claim] theorem codeRepresents {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : CodeRepresents phrase := by
  induction phrase with
  | ret value =>
      intro interpretable exact semantic inputs table out
      by_cases pure : Pure value
      · cases accepted : accepts value pure exact
        · rw [Out, table?_ret_of_refused value pure exact accepted] at out
          cases out
        rw [Out, table?_ret value pure exact accepted] at out
        cases out
        rw [HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit]
        exact TableRepresents.pure (eval_value_related value pure exact semantic inputs accepted)
      · simp [Out, table?, pure] at out
  | realFn function argument =>
      intro interpretable exact semantic inputs table out
      by_cases pure : Pure argument
      · cases accepted : accepts argument pure exact
        · rw [Out, table?_realFn_of_refused function argument pure exact accepted] at out
          cases out
        rw [Out, table?_realFn function argument pure exact accepted] at out
        cases out
        change TableRepresents _ _ (HigherOrder.Laws.embed .prob _ (HigherOrder.Laws.unit .prob _
          (HigherOrder.realFunctionValue function (HigherOrder.meaning argument pure semantic))))
        rw [HigherOrder.Laws.embed_unit]
        exact TableRepresents.pure
          ((eval_value_related argument pure exact semantic inputs accepted).realFunction function)
      · simp [Out, table?, pure] at out
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ _ _ _ _ out
          cases out
      | categorical count nonzero =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              intro interpretable exact semantic inputs table out
              exact categorical_represents weights interpretable.1 exact semantic inputs out
  | mem | force | recur =>
      intro _ _ _ _ _ out
      cases out
  | lift source sourceRepresents =>
      intro interpretable exact semantic inputs table out
      exact sourceRepresents interpretable exact semantic inputs out
  | bind source continuation sourceRepresents continuationRepresents =>
      intro interpretable exact semantic inputs table out
      cases sourceFound : (table? source exact : Option _) with
      | none =>
          rw [Out, table?_bind_of_uniform source continuation exact sourceFound] at out
          exact uniformBind_represents source continuation interpretable exact semantic inputs out
      | some sourceTable =>
          rw [Out, table?_bind, composedTable?_of_source source continuation exact sourceFound] at out
          rcases Option.or_eq_some_iff.mp out with out | ⟨_, called⟩
          rotate_left
          · exact call_represents source continuation interpretable exact semantic inputs called
          obtain ⟨kernel, rows, rfl⟩ := bindTable?_rows _ _ out
          obtain ⟨sourceSemantic, sourceRows, sourceEqual⟩ :=
            sourceRepresents interpretable.1 exact semantic inputs sourceFound
          obtain ⟨target, targetRows, targetEqual⟩ := RowsRelated.bind sourceRows kernel
            (Problib.QuasiBorel.Hom.comp (HigherOrder.Laws.embed _ (HigherOrder.space _))
              (Problib.QuasiBorel.Hom.comp (HigherOrder.interpret continuation interpretable.2)
                (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
                  (Problib.QuasiBorel.Hom.constant _ _ semantic))))
            fun row member point related => continuationRepresents interpretable.2 (row.1, exact)
              (point, semantic) (InputsRelated.cons related inputs) (rows row member)
          refine ⟨target, targetRows, ?_⟩
          rw [HigherOrder.interpret_bind_embed, Problib.QuasiBorel.SFinite.bind_val, sourceEqual]
          exact targetEqual
  | score weight =>
      intro interpretable exact semantic inputs table out
      by_cases pure : Pure weight
      · cases accepted : accepts weight pure exact
        · rw [Out, table?_score_of_refused weight pure exact accepted] at out
          cases out
        rw [Out, table?_score weight pure exact accepted] at out
        cases out
        exact score_represents (eval_value_related weight pure exact semantic inputs accepted)
      · simp [Out, table?, pure] at out
  | normalize source sourceRepresents =>
      intro interpretable exact semantic inputs table out
      simp only [Out, table?] at out
      dsimp only [bind, Option.bind] at out
      split at out
      · cases out
      rename_i sourceTable sourceFound
      exact TableRepresents.normalize (sourceRepresents interpretable.1 exact semantic inputs sourceFound)
        out (interpretable.2 interpretable.1 semantic)
        (HigherOrder.interpret_normalize_val source interpretable semantic)
  | @sumCases _ _ _ result grade scrutinee first second _ firstRepresents secondRepresents =>
      intro interpretable exact semantic inputs table out
      by_cases pure : Pure scrutinee
      · cases accepted : accepts scrutinee pure exact
        · rw [Out, table?_sumCases_of_refused scrutinee first second pure exact accepted] at out
          cases out
        have related := eval_value_related scrutinee pure exact semantic inputs accepted
        simp only [Out, table?, dite_eq_left pure, accepted, ite_true] at out
        change TableRepresents _ table (HigherOrder.Laws.embed grade (HigherOrder.space result)
          (HigherOrder.sumCases (HigherOrder.meaning scrutinee pure)
            (HigherOrder.interpret first interpretable.2.1)
            (HigherOrder.interpret second interpretable.2.2) semantic))
        rw [HigherOrder.sumCases_apply]
        split at out
        · rename_i value found
          rw [found] at related
          obtain ⟨point, equal, pointRelated⟩ := ValueRelated.inl related
          rw [equal]
          exact firstRepresents interpretable.2.1 (value, exact) (point, semantic)
            (InputsRelated.cons pointRelated inputs) out
        · rename_i value found
          rw [found] at related
          obtain ⟨point, equal, pointRelated⟩ := ValueRelated.inr related
          rw [equal]
          exact secondRepresents interpretable.2.2 (value, exact) (point, semantic)
            (InputsRelated.cons pointRelated inputs) out
      · simp [Out, table?, pure] at out
  | superpose countable body bodyRepresents =>
      intro interpretable exact semantic inputs table out
      rw [Out, table?] at out
      obtain ⟨values, listed, defined⟩ := Option.bind_eq_some_iff.mp out
      obtain ⟨kernel, rows, rfl⟩ := superposeTable?_rows _ values defined
      exact superpose_represents countable listed (HigherOrder.interpret body interpretable) semantic
        kernel fun value member => bodyRepresents interpretable (value, exact) _
          (InputsRelated.cons (valueRelated_ofAtomic countable.firstOrder value) inputs)
          (rows value member)
  | vmap values body _ bodyRepresents =>
      intro interpretable exact semantic inputs table out
      by_cases pure : Pure values
      · cases accepted : accepts values pure exact
        · rw [Out, table?_vmap_of_refused values pure body exact accepted] at out
          cases out
        rw [Out, table?_vmap values pure body exact accepted] at out
        have related := valueRelated_tensor.mp
          (eval_value_related values pure exact semantic inputs accepted)
        exact product_represents _
          (HigherOrder.vmapFactor (HigherOrder.meaning values pure)
            (HigherOrder.interpret body interpretable.2)) semantic
          (fun index _ found => bodyRepresents interpretable.2 _ _
            (InputsRelated.cons (related index) inputs) found) out
      · simp [Out, table?, pure] at out
  | _ => trivial

/-- Wherever the evaluator returns a table, the table represents the code's
law at every related input. -/
@[trust_claim] theorem table_represents {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) (interpretable : HigherOrder.Interpretable code)
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) {table : Table (ty.denote base)}
    (out : Out code exact table) :
    TableRepresents ty table (HigherOrder.Laws.embed grade (HigherOrder.space ty)
      (HigherOrder.interpret code interpretable semantic)) :=
  codeRepresents code interpretable exact semantic inputs out

/-- At first-order endpoints the law reads as the measure the table represents. -/
@[trust_claim] theorem sound_law {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (code : Code context grade ty) (interpretable : HigherOrder.Interpretable code)
    {exact : Env base context} {table : Table (ty.denote base)} (out : Out code exact table) :
    HigherOrder.lawMeasure grade result (HigherOrder.interpret code interpretable
      (HigherOrder.ofAtomicEnvironmentHom environment (embedEnv environment exact))) =
      embedTable result table := by
  obtain ⟨semantic, rows, equal⟩ :=
    table_represents code interpretable exact _ (InputsRelated.embed environment exact) out
  rw [HigherOrder.lawMeasure_eq, equal,
    ← Table.toMeasure_map _ _ (HigherOrder.toAtomic_measurable result), rows.read result]
  rfl

/-- A law whose evaluated table has a positive total is normalizable. -/
@[trust_claim] theorem normalizable_law {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (code : Code context grade ty) (interpretable : HigherOrder.Interpretable code)
    {exact : Env base context} {table : Table (ty.denote base)} (out : Out code exact table)
    (positive : Dedekind.lt Dedekind.zero table.total.val.denote) :
    Measure.IsNormalizable (HigherOrder.lawMeasure grade result (HigherOrder.interpret code
      interpretable (HigherOrder.ofAtomicEnvironmentHom environment (embedEnv environment exact)))) := by
  rw [sound_law environment result code interpretable out]
  exact (table.map (embed result)).toMeasure_isNormalizable result.space
    (by rw [Table.total_map]; exact positive)

end RePPL.Ch.Finite
