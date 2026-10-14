import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.HigherOrder.Fold
import Problib.Measure.Exchangeable.Sampled
import Trust.Claim

/-!
# Programs that realize an urn

`Realizes` ties a draw program and a pure incorporation to a sampled urn at
each environment. A representation `rep` reads the program's state as the
urn's statistic. At a valid statistic the draw's first-order kernel is the
urn's sampling kernel (`draw_law`), and incorporating a value into the state
incorporates it into the statistic (`inc_rep`). `simStep` is the fold step that
draws a value and incorporates it, reading the state beneath the element it
ignores.
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib Problib.Measure

universe v

/-- A draw and an incorporation that realize a sampled urn through `rep`. -/
@[trust_claim] structure Realizes {Γ : Ctx} (e : Semantics.FirstOrderContext Γ) {state value : Ty}
    (os : Semantics.FirstOrder state) (ov : Semantics.FirstOrder value)
    (draw : Code (state :: Γ) .prob value) (inc : Val (value :: state :: Γ) state)
    (U : Env Semantics.base Γ → Exchangeable.Urn.{0, v} ov.space)
    (S : ∀ ρ, (U ρ).Sampled)
    (rep : (ρ : Env Semantics.base Γ) → state.denote Semantics.base → (U ρ).Stat) where
  drawI : FirstOrderInterpretation (Semantics.FirstOrderContext.cons os e) ov draw
  incPure : Pure inc
  rep_measurable : ∀ ρ, MeasurableMap os.space (U ρ).statSpace (rep ρ)
  draw_law : ∀ ρ s, (S ρ).Valid (rep ρ s) → drawI.kernel (s, ρ) = (S ρ).kernel (rep ρ s)
  inc_rep : ∀ ρ s y,
    rep ρ (inc.eval Semantics.base incPure (y, s, ρ)) = (U ρ).incorporate (rep ρ s) y

/-- One fold step: draw a value from the state, then incorporate it. The
element at the head of the step's context is ignored. -/
@[trust_claim] abbrev simStep {Γ : Ctx} {state value : Ty} (draw : Code (state :: Γ) .prob value)
    (inc : Val (value :: state :: Γ) state) {element : Ty} :
    Code (element :: state :: Γ) .prob state :=
  .bind (draw.rename (Renaming.weaken element))
    (.ret (inc.rename (Renaming.lift (Renaming.weaken element))))

end RePPL.Ch.HigherOrder
