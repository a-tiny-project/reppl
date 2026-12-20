module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Swap

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {A B V W : Ty} {g h : Grade}

def beside (W : Ty) (cell : Cell Δ L V) : Cell Δ (W :: L) V :=
  { cell with statistic := cell.statistic.rename (insertSecond W) }

theorem beside_kernel (W : Ty) (cell : Cell Δ L V) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (weakened : Safe (beside W cell).statistic Measure.Set.univ) (residual : (environment Δ).Carrier)
    (value : (space W).Carrier) (latent : (environment L).Carrier) :
    (beside W cell).kernel placeSafe weakened (residual, (value, latent)) =
      cell.kernel placeSafe statisticSafe (residual, latent) :=
  congrArg (fun point => Marginal.law cell.family.draw cell.family.drawSafe (point, ()))
    (Safe.Meaning.rename_at cell.statistic statisticSafe (insertSecond W) weakened _
      (Safe.Meaning.meaning cell.place placeSafe residual, latent) fun | .head => rfl | .tail _ => rfl)

def swapFront : Renaming ((V :: W :: L) ++ Δ) ((W :: V :: L) ++ Δ)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail boundVar)

end RePPL.Inference.Marginal.Frame.Swap
