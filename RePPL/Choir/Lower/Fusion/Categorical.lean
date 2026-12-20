module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower.Fusion
public import RePPL.Choir.Lower.Fragment
public import RePPL.Distributions.Categorical.Code
meta import Trust.Claim

@[expose] public section

/-! # The categorical code's fusion

`emitUnchecked` would lower the categorical code node by node: the Uniform draw, then the
decoder's scan over the lanes. The backend runs the whole draw as one native
operation, `church.categorical`, on the weights. The code exports a fusion for
it (`fusion`), and that fusion alone (`fusions`): a bind of returned weights into
the code beneath them lowers to that operation (`fusions_beneath`). It installs no
instance; a client selects it. The fusion reads the body through the call view's tail
(`tail?`), so it reads a renamed body as it reads the body (`fused?_rename`). The
code lowers wherever its weights do (`code_lowered`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Lower.Fusion.Categorical

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Choir.Lower.Fusion RePPL.Choir.Lower

variable {count : Nat}

/-- The native categorical draw, where the body is the code beneath the weights. -/
def fused? {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Code (bound :: context) grade result) : Option (Fused result) :=
  (Distributions.Categorical.Code.tail? body).map fun _ => ⟨.categorical, []⟩

theorem fused?_rename {source target : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (rename : Renaming source target) (body : Code (bound :: source) grade result) :
    fused? (body.rename (Renaming.lift rename)) = fused? body := by
  have same := Distributions.Categorical.Code.tail?_rename rename body
  unfold fused?
  cases renamed : Distributions.Categorical.Code.tail? (body.rename (Renaming.lift rename)) <;>
    cases original : Distributions.Categorical.Code.tail? body <;>
    simp_all

/-- The categorical fusion, registered with the lowering: a bind of returned
weights into the code beneath them lowers to one native categorical draw. -/
def fusion : Fusion where
  fused? body := fused? body
  rename rename body := fused?_rename rename body

/-- The categorical fusion alone, for a client that selects its fusions. -/
@[instance_reducible] def fusions : Fusions := Fusions.singleton fusion

theorem fusion_beneath [NeZero count] {context : Ctx} :
    fusion.fused? (Distributions.Categorical.Code.beneath (count := count) (context := context)) =
      some ⟨.categorical, []⟩ := by
  obtain ⟨tail, found⟩ := Option.isSome_iff_exists.mp
    (Distributions.Categorical.Code.tail?_beneath (count := count) (context := context))
  show Option.map _ (Distributions.Categorical.Code.tail? Distributions.Categorical.Code.beneath) =
    _
  rw [found]
  rfl

theorem fusions_beneath [NeZero count] {context : Ctx} :
    @Fusions.fused? fusions _ _ _ _
        (Distributions.Categorical.Code.beneath (count := count) (context := context)) =
      some ⟨.categorical, []⟩ :=
  (Fusions.fused?_singleton fusion Distributions.Categorical.Code.beneath).trans fusion_beneath

theorem turns_lowered {context : Ctx} (last : Shape.Index [count])
    (tested : List (Shape.Index [count])) :
    (Distributions.Categorical.Code.turns (context := context) last tested).lowered = true := by
  induction tested with
  | nil => rfl
  | cons lane earlier ih =>
      simp [Distributions.Categorical.Code.turns, Distributions.Categorical.Code.turn,
        Distributions.Categorical.Code.turnWith, Distributions.Categorical.Code.State,
        Distributions.Categorical.Code.Scan, phrase_walk, LiteralForm.lowered, Ty.total, ih]

theorem scan_lowered {context : Ctx} (lanes : List (Shape.Index [count]))
    (fallback : Shape.Index [count]) :
    (Distributions.Categorical.Code.scan (context := context) lanes fallback).lowered = true := by
  cases lanes with
  | nil => rfl
  | cons lane rest =>
      simp [Distributions.Categorical.Code.scan, Distributions.Categorical.Code.State, phrase_walk,
        Ty.total, turns_lowered]

theorem counted_lowered {context : Ctx} [NeZero count] :
    (Distributions.Categorical.Code.counted (count := count) (context := context)).lowered = true :=
  rfl

/-- The code lowers exactly where its weights do. -/
@[trust_claim] theorem code_lowered {context : Ctx} [NeZero count]
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    (Distributions.Categorical.Code.code count weights).lowered = weights.lowered := by
  simp [Distributions.Categorical.Code.code, Distributions.Categorical.Code.decoder,
    Distributions.Categorical.Code.effective, Distributions.Categorical.Code.positiveTotal,
    Distributions.Categorical.Code.start,
    Distributions.Categorical.Code.State, Uniform, phrase_walk, LiteralForm.lowered, Ty.total,
    counted_lowered]

/-- The code beneath the weights lowers. -/
theorem beneath_lowered {context : Ctx} [NeZero count] :
    (Distributions.Categorical.Code.beneath (count := count) (context := context)).lowered =
      true := by
  simp [Distributions.Categorical.Code.beneath, Distributions.Categorical.Code.decoder,
    Distributions.Categorical.Code.effective, Distributions.Categorical.Code.positiveTotal,
    Distributions.Categorical.Code.start,
    Distributions.Categorical.Code.State, Uniform, phrase_walk, LiteralForm.lowered, Ty.total,
    counted_lowered]

end RePPL.Choir.Lower.Fusion.Categorical
