module

public import RePPL.Inference.Core.ProgramRewrite
public import RePPL.Ch.Meaning.Measurable.CanonicalLaws
public import RePPL.Ch.Meaning.Rewrite.Value
public import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.ProgramRewrite

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning

variable {Γ : Ctx} {g : Grade} {shape : Shape} {A B : Ty} {values : Val Γ (.tensor shape A)}

/-- Run a map in index order so a subsequent store translation can visit
each lane. The loop overwrites every entry of the initial tensor. Supply
`.unroll seed` when the result type has no canonical value. -/
@[api extending, reducible, macro_inline] def unroll {body : Code (A :: Γ) g B}
    (seed : Val Γ (.tensor shape B) := by
      first
      | exact ((RePPL.Ch.Meaning.Measurable.Canonical.synthesize? _).get (by rfl)).inContext _
      | fail "unroll needs an initial tensor here. Supply it with `.unroll seed`")
    (inputs : Safe values Probability.Measure.Set.univ := by safe)
    (lane : Safe body Probability.Measure.Set.univ := by safe)
    (start : Safe seed Probability.Measure.Set.univ := by safe) :
    ProgramRewrite (.vmap values body) :=
  ⟨_, Fold.TabulateM.unroll_lawRefines inputs lane start⟩

/-- Tabulate the first pure binding of each lane together with its input.
The rest of the lane can still run as a map. -/
@[api extending, reducible, macro_inline] def prepareLanes {mid : Ty} {prepare : Val (A :: Γ) mid}
    {body : Code (mid :: A :: Γ) g B}
    (inputs : Safe values Probability.Measure.Set.univ := by safe)
    (ready : Safe prepare Probability.Measure.Set.univ := by safe)
    (lane : Safe body Probability.Measure.Set.univ := by safe) :
    ProgramRewrite (.vmap values (.bind (.ret prepare) body)) :=
  ⟨_, Rewrite.Value.vmap_prepare_lawRefines inputs ready lane⟩

end RePPL.Inference.Core.ProgramRewrite
