module

public import RePPL.Ch.Meaning.Safe.Repeat
public import RePPL.Inference.Marginal.Distributions.Categorical.Frame
public import RePPL.Distributions.Categorical.Runtime.Index
import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Categorical.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open Probability
open Probability.Real (NNReal)
open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Call (call₁ translate_args)
open RePPL.Inference.Marginal.Frame.Reading (images₁)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call)
open RePPL.Distributions.Categorical.Runtime.Code (uniformIndex Weights)
open RePPL.Distributions.Categorical.Runtime.Law (uniformIndex_safe uniformIndex_agrees)

variable {Γ Δ : Ctx} {element : Ty}

def flatWeights (shape : Val Δ (.list element)) : Val Δ Weights :=
  ch% shape.repeat (fun rest => 1 :: rest) ([1] : List ℝ≥0)

theorem flatWeights_safe {shape : Val Δ (.list element)} (safe : Safe shape Measure.Set.univ) :
    Safe (flatWeights shape) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (Safe.listCons (Safe.literal _ _) (Safe.var _))))
    (Safe.listCons (Safe.literal _ _) Safe.listNil) safe

theorem flatWeights_meaning (shape : Val Δ (.list element)) (safe : Safe shape Measure.Set.univ)
    (input : (environment Δ).Carrier) :
    weightsOf (meaning (flatWeights shape) (flatWeights_safe safe) input) =
      List.replicate ((FirstOrder.List.decode (meaning shape safe input)).length + 1) NNReal.one := by
  let one : {Ψ : Ctx} → Val Ψ (.real .nonneg) := fun {_} => .literal (.real .nonneg) ⟨1, by decide⟩
  have cell : Safe (.listCons one (.var .head) : Val (Weights :: element :: Δ) Weights)
      Measure.Set.univ := Safe.listCons (Safe.literal _ _) (Safe.var _)
  have initial : Safe (.listCons one .listNil : Val Δ Weights) Measure.Set.univ :=
    Safe.listCons (Safe.literal _ _) Safe.listNil
  let sequence (n : Nat) := FirstOrder.List.encode (element := .real .nonneg)
    (List.replicate (n + 1) NNReal.one)
  refine (congrArg weightsOf (Safe.List.repeat_apply cell initial safe input sequence ?_ ?_)).trans
    (FirstOrder.List.decode_encode _)
  · rw [Safe.Rules.listCons_apply _ _ initial (Safe.literal _ _) Safe.listNil,
      Safe.Rules.listNil_apply, Safe.Rules.literal_apply, FirstOrder.List.decode_encode]
    exact congrArg (fun x => FirstOrder.List.encode (element := .real .nonneg) [x]) NNReal.ofRat_one
  · intro e n
    rw [Safe.Rules.listCons_apply _ _ cell (Safe.literal _ _) (Safe.var _),
      Safe.Values.var_apply, Safe.Rules.literal_apply]
    change FirstOrder.List.encode (element := .real .nonneg)
      (NNReal.ofRat 1 (by decide) :: FirstOrder.List.decode (sequence n)) = sequence (n + 1)
    unfold sequence
    rw [FirstOrder.List.decode_encode, NNReal.ofRat_one, List.replicate_succ (n := n + 1)]

/-- Defer a uniform index when a residual list has the translated bound as
its length for every input. Only the length matters. The cell starts with
one unit weight per list element and one more for the inclusive bound.

For a local alias of `slots.length`, use `with_read xs := slots in` followed
by `defer_call choice.toDrawFamily drawing uniformIndex_draws_on xs rfl`.
Supply `size` when equality of lengths needs a separate proof. -/
@[api marginalization, trust_claim] theorem uniformIndex_draws_on {b : Frame Δ Γ} {bound : Val Γ .nat}
    {translated : Val Δ .nat} (shape : Val Δ (.list element))
    (reads : b.translate bound = some translated)
    (boundSafe : Safe bound Measure.Set.univ := by safe)
    (translatedSafe : Safe translated Measure.Set.univ := by safe)
    (shapeSafe : Safe shape Measure.Set.univ := by safe)
    (size : ∀ input, (FirstOrder.List.decode (meaning shape shapeSafe input)).length =
      meaning translated translatedSafe input := by
        intro input
        exact (_root_.RePPL.Ch.Meaning.Safe.List.length_apply _ _ input).symm) :
    DrawsAs b (uniformIndex.subst (call₁ bound)) choice.toDrawFamily (flatWeights shape) (.var .head) :=
  draws_call (σ' := call₁ translated) uniformIndex_safe (flatWeights_safe shapeSafe)
    (images₁ boundSafe) (images₁ translatedSafe) (fun | .head => reads) fun residual =>
      uniformIndex_agrees (meaning translated translatedSafe residual) _
        ((flatWeights_meaning shape shapeSafe residual).trans (by rw [size]))

/-- For a fixed bound, use `defer_call choice.toDrawFamily drawing
uniformIndex_draws 255` to defer a byte. The forward draw takes constant
time. The residual cell builds the 256 weights when it runs. -/
@[api marginalization, trust_claim] theorem uniformIndex_draws {b : Frame Δ Γ} {source : Val Γ .nat}
    (bound : Nat) (reads : b.translate source = some (.nat bound) := by rfl)
    (safe : Safe source Measure.Set.univ := by safe) :
    DrawsAs b (uniformIndex.subst (call₁ source)) choice.toDrawFamily
      (flatWeights (.nullary (.positions [bound]))) (.var .head) := by
  refine uniformIndex_draws_on _ reads safe (Safe.nat _) (Safe.nullary _) ?_
  intro input
  have positions : FirstOrder.List.decode (Space.Operations.nullaryValue (.positions [bound])) =
      Shape.enumerate [bound] := FirstOrder.List.decode_encode _
  rw [Safe.Rules.nullary_apply, Safe.Rules.nat_apply, positions, Shape.length_enumerate]
  exact Nat.mul_one bound

/-- Defer `uniformIndex xs.length` using `defer_call choice.toDrawFamily
drawing uniformIndex_draws_length rfl` when the frame translates `xs`.
The list can have any element type and its length can vary by input. -/
@[api marginalization, trust_claim] theorem uniformIndex_draws_length {b : Frame Δ Γ} {xs : Val Γ (.list element)}
    {xs' : Val Δ (.list element)} (reads : b.translate xs = some xs')
    (safe : Safe xs Measure.Set.univ := by safe) (safe' : Safe xs' Measure.Set.univ := by safe) :
    DrawsAs b (uniformIndex.subst (call₁ (Safe.List.lengthCode xs))) choice.toDrawFamily
      (flatWeights xs') (.var .head) :=
  uniformIndex_draws_on (translated := Safe.List.lengthCode xs') xs'
    (translate_args b (Safe.List.lengthCode (.var .head : Val [.list element] (.list element)))
      (σ := call₁ xs) (σ' := call₁ xs') (.cons reads .nil))
    (Safe.List.length_safe safe) (Safe.List.length_safe safe') safe'
    fun input => (Safe.List.length_apply xs' safe' input).symm

end RePPL.Inference.Marginal.Distributions.Categorical.Frame
