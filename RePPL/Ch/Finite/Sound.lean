import RePPL.Ch.Finite.Sound.Uniform
import RePPL.Ch.Finite.Sound.Categorical
import RePPL.Ch.Finite.Sound.Enumerate
import RePPL.Ch.Finite.Sound.Represent
import RePPL.Ch.Semantics.Build
import Trust.Claim

/-! # The evaluator is sound

`Finite.table?` evaluates a program to a table whose weights are exact real
terms. It is sound for the one semantics: wherever it returns a table, the
table represents the program's kernel, `⟦·⟧`, at the environment it was run at.

`sound` reads this off the higher-order law. The table represents the law
(`table_represents`), and conservativity reads the law as the kernel
(`interpret_firstOrderKernel`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction Problib.Probability

/-! ### Represented measures -/

/-- A normalization the evaluator answers represents the normalization of the
measure the table represents. -/
theorem embedTable_normalize? {ty : Ty} (evidence : FirstOrder ty)
    {table normalized : Table (ty.denote base)} (found : table.normalize? = some normalized) :
    embedTable evidence normalized =
      Measure.normalize (embedTable evidence table)
        ((table.map (embed evidence)).toMeasure_isNormalizable evidence.space
          (by rw [Table.total_map]; exact (Table.normalize?_spec found).1)) := by
  have mapped : (table.map (embed evidence)).normalize? =
      some (normalized.map (embed evidence)) := by
    rw [Table.normalize?_map, found]
    rfl
  exact Table.toMeasure_normalize? evidence.space mapped

/-! ### Soundness -/

/-- The evaluator is sound: wherever it returns a table, every interpretation
of the program is the measure the table represents. -/
@[trust_claim] theorem sound {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    {exact : Env base context} {table : Table (ty.denote base)}
    (out : Out code exact table) :
    ⟦interpretation⟧ (embedEnv environment exact) = embedTable result table := by
  obtain ⟨interpretable, kernel⟩ := HigherOrder.interpret_firstOrderKernel interpretation
  show interpretation.meaning.kernel _ = _
  rw [← kernel, HigherOrder.firstOrderKernel_apply, Problib.QuasiBorel.Hom.comp_apply,
    HigherOrder.lawMeasure_embed]
  exact sound_law environment result code interpretable out

/-- A program whose evaluated table has a positive total has a normalizable
kernel at that environment. At a closed program this discharges the
normalization premise the semantics asks of every input. -/
@[trust_claim] theorem normalizable {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    {exact : Env base context} {table : Table (ty.denote base)}
    (out : Out code exact table)
    (positive : Dedekind.lt Dedekind.zero table.total.val.denote) :
    Measure.IsNormalizable (⟦interpretation⟧ (embedEnv environment exact)) := by
  rw [sound interpretation out]
  exact (table.map (embed result)).toMeasure_isNormalizable result.space
    (by rw [Table.total_map]; exact positive)

end RePPL.Ch.Finite
