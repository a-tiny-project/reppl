module
import RePPL.Ch.Meaning.Safe.Reading
public meta import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.Network
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Fit
public import RePPL.Inference.Marginal.Frame.CallFacts

@[expose] public section

set_option autoImplicit false

/-!
# A Normal draw at a row grows a network of a fixed number of nodes

`restates_row` restates a Normal draw as growing the nodes by a block of one
row. `chains_fit` reads that growth as the kernel of `growFit count`, whose
root is the network of `count + 1` nodes: the block has one row, so fitting it
to one row leaves it as it is.
-/

namespace RePPL.Inference.Marginal.Network

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Frame.CallFacts
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Linear (ReadRow)
open RePPL.Inference.Marginal.Distributions.GaussianVector (Nodes Rows rowsOf growDraw growDraw_safe growChain
  growFit growFit_kernelAt fitAt fitAt_fixed)
open RePPL.Inference.Marginal.Frame.Call (call₂)
open RePPL.Distributions.GaussianVector.Network (RowTy)
open RePPL.Distributions.GaussianVector.NetworkLaw (rowCarrier)

variable {Γ Δ : Ctx}

theorem rowsOf_one (block : (space Rows).Carrier) (row : (space RowTy).Carrier)
    (one : Meaning.FirstOrder.List.decode block = [row]) : (rowsOf block).length = 1 := by
  unfold rowsOf
  rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode rowCarrier, one]
  rfl

theorem rowsOf_single {c : Ctx} (head : Val c RowTy)
    (safe : Safe (Phrase.listCons head .listNil) Measure.Set.univ)
    (input : (environment c).Carrier) :
    (rowsOf (Safe.Meaning.meaning (Phrase.listCons head .listNil) safe input)).length = 1 := by
  refine rowsOf_one _ (Safe.Meaning.meaning head safe.listCons_head input) ?_
  rw [Safe.Rules.listCons_apply head .listNil safe safe.listCons_head safe.listCons_tail,
    Safe.Rules.listNil_apply, Meaning.FirstOrder.List.decode_encode,
    Meaning.FirstOrder.List.decode_encode]

theorem growFit_kernel_at (count : Nat) (value : (space Nodes).Carrier)
    (parameter : (space Rows).Carrier) (sized : (rowsOf parameter).length = 1) :
    law (growFit count).kernel (growFit count).kernelSafe (value, parameter, ()) =
      law growDraw growDraw_safe (value, parameter, ()) := by
  rw [← Chain.kernelAt_apply (growFit count), growFit_kernelAt, Chain.kernelAt_apply,
    fitAt_fixed _ _ sized]
  rfl

/-- A growth by a block of one row is the kernel of `growFit count`. -/
theorem chains_fit (count : Nat) {b : Frame Δ Γ} {parameter : Val Γ Rows} {parameter' : Val Δ Rows}
    {latent : Val Γ Nodes} {index : Var b.latents Nodes}
    (readsParameter : b.translate parameter = some parameter')
    (readsLatent : PartialRenaming.renameOption (latent.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (one : ∀ (safe : Safe parameter' Measure.Set.univ) residual,
      (rowsOf (Safe.Meaning.meaning parameter' safe residual)).length = 1)
    (parameterSafe : Safe parameter Measure.Set.univ := by safe)
    (latentSafe : Safe latent Measure.Set.univ := by safe)
    (parameterSafe' : Safe parameter' Measure.Set.univ := by safe) :
    ChainsAs b (growDraw.subst (call₂ parameter latent)) index (growFit count).kernel parameter' where
  sourceSafe := (chains_call₂ growDraw_safe readsParameter readsLatent parameterSafe latentSafe
    parameterSafe').sourceSafe
  kernelSafe := (growFit count).kernelSafe
  parameterSafe := parameterSafe'
  chains defined residual point :=
    ((chains_call₂ growDraw_safe readsParameter readsLatent parameterSafe latentSafe
      parameterSafe').chains defined residual point).trans
      (growFit_kernel_at count _ _ (one parameterSafe' residual)).symm

end RePPL.Inference.Marginal.Network
