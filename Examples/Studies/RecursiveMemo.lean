module


public import RePPL.Ch.Surface.Notation
public import Probability.Measure.Integral.Lebesgue.Zero
public import RePPL.Ch.Meaning.RecursiveMemo
public import RePPL.Ch.Meaning.RecursiveFlat
public import RePPL.Inference.Derive
import RePPL.Ch.Syntax.EvalSimp


meta import RePPL.Inference.Derive
meta import RePPL.Ch.Surface.Notation

@[expose] public section
set_option autoImplicit false
open RePPL Ch Ch.Syntax.Core
namespace Examples.Studies.RecursiveMemo
ch def flat ⊢ Prob (ℕ → 𝔹) :=
  mem rec table (i : ℕ) ↦ pure false
ch def masked ⊢ Prob (ℕ → 𝔹) :=
  mem rec table (i : ℕ) ↦
    match table? i with
    | inl absent => pure false
    | inr value => pure value
ch def predecessor ⊢ Prob (ℕ → 𝔹) :=
  mem rec table (i : ℕ) ↦
    if 0 < i then pure (table (i - 1)) else pure false
ch def patterned ⊢ Prob (ℕ → 𝔹) :=
  mem rec table (i : ℕ) ↦
    match i with
    | 0 => pure false
    | n + 1 => pure (table n)
/-- False names A, drawn fairly; true names B, which copies A. -/
ch def copy ⊢ Prob (𝔹 → 𝔹) :=
  mem rec table (key : 𝔹) by (if key then 1 else 0) ↦
    if key then pure (table false) else do
      let draw ← uniform
      return draw < (1 / 2 : 𝕀)
ch def lexicographic ⊢ Prob ((ℕ × ℕ) → 𝔹) :=
  mem rec table (key : ℕ × ℕ) by key ↦
    if 0 < key.2 then pure (table (key.1, key.2 - 1))
    else if 0 < key.1 then pure (table (key.1 - 1, 42))
    else pure false
ch def listRead ⊢ Prob (List 𝔹 → 𝔹) :=
  mem rec table (key : List 𝔹) ↦
    match key with
    | [] => pure false
    | head :: tail => pure (table tail)
end Examples.Studies.RecursiveMemo
namespace Examples.Studies.RecursiveMemo
abbrev Byte : Ch.Syntax.Type.Ty := .index [256]
/-- Reuse an earlier draw with weight i/(i+θ), otherwise draw a fresh Boolean. -/
ch def urn (θ : ℝ>0) ⊢ Prob (ℕ → 𝔹) :=
  mem rec draws (i : ℕ) ↦ do
    let reuse ← uniform
    (if toReal reuse * (toReal i + toReal θ) < toReal i then do
      let select ← uniform
      let j := natFloor (toReal select * toReal i)
      (if j < i then pure (draws j) else do
        let fresh ← uniform
        return fresh < (1 / 2 : 𝕀))
    else do
      let fresh ← uniform
      return fresh < (1 / 2 : 𝕀))
/-- Earlier customers share a context; shorter contexts admit any customer index. -/
ch def backoff ⊢ Prob ((List Byte × ℕ) → 𝔹) :=
  mem rec rows (key : List Byte × ℕ) by (key.1.length, key.2) ↦ do
    let reuse ← uniform
    (if 0 < key.2 then
      if reuse < (1 / 2 : 𝕀) then pure (rows (key.1, key.2 - 1)) else
        match key.1 with
        | [] => do
          let fresh ← uniform
          return fresh < (1 / 2 : 𝕀)
        | token :: shorter => pure (rows (shorter, key.2 + 7))
    else
      match key.1 with
      | [] => do
        let fresh ← uniform
        return fresh < (1 / 2 : 𝕀)
      | token :: shorter => pure (rows (shorter, key.2 + 7)))
end Examples.Studies.RecursiveMemo
namespace Examples.Studies.RecursiveMemo
ch data Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree
ch def treeMemo ⊢ Prob (Tree → 𝔹) :=
  mem rec values (key : Tree) ↦
    match key with
    | Tree.leaf => pure false
    | Tree.node left right => pure (values left)
end Examples.Studies.RecursiveMemo

namespace Examples.Studies.RecursiveMemo
open RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Carrier.Space

theorem copyMeaning : FirstOrderInterpretation FirstOrderContext.nil
    (.memo .bool .bool) copy := by derive

theorem urnMeaning : FirstOrderInterpretation (FirstOrderContext.cons (.real .positive) .nil)
    (.memo .nat .bool) urn := by derive

def byteListKey : Key (.list Byte) :=
  .data 0 (.cons (.cons .unit (.cons (.index [256]) .nil)) .nil)

theorem backoffMeaning : FirstOrderInterpretation FirstOrderContext.nil
    (.memo (.product byteListKey .nat) .bool) backoff := by derive

abbrev copyBody : Code [.bool, .arrow .bool (.sum .unit .bool)] .prob .bool :=
  match copy with
  | .memRec _ _ _ body => body
  | _ => ch% pure false

abbrev copyRank : Val [.bool] .nat := ch% key ⊢ if key then (1 : ℕ) else 0

theorem copy_core : copy = Code.memRec .bool .nat copyRank copyBody := rfl

theorem copyBodyMeaning : FirstOrderInterpretation
    (.cons .bool (.cons (.memo .bool (.sum .unit .bool)) .nil)) .bool copyBody := by derive

noncomputable def copyBodyKernel :=
  FirstOrderInterpretation.recursiveBody .nil .bool .bool .nat copyRank copyBody copyMeaning ()

theorem copy_layered : Probability.Measure.Kernel.IsLayered
    Probability.Measure.Kernel.WellOrder.nat (fun key : Bool => bif key then 1 else 0)
    copyBodyKernel () (copyMeaning.kernel ()) := by
  have law := FirstOrderInterpretation.kernel_memRec_isLayered .nil .bool .bool .nat
    copyRank copyBody copyMeaning ()
  have sameRank : (fun point : Bool => copyRank.evalV Ch.Carrier.Base.base (point, ())) =
      (fun point : Bool => bif point then (1 : Nat) else (0 : Nat)) := by
    funext point
    cases point <;> simp [copyRank, phrase_eval, Var.get, LiteralForm.denote]
  erw [sameRank] at law
  exact law

abbrev urnBody : Code [.nat, .arrow .nat (.sum .unit .bool), .real .positive] .prob .bool :=
  match urn with
  | .memRec _ _ _ body => body
  | _ => ch% pure false

abbrev urnRank : Val [.nat] .nat := ch% index ⊢ index

noncomputable def urnBodyKernel (θ : (Ch.Syntax.Type.Ty.real .positive).denote Ch.Carrier.Base.base) :=
  FirstOrderInterpretation.recursiveBody (.cons (.real .positive) .nil) .nat .bool .nat
    urnRank urnBody urnMeaning (θ, ())

theorem urn_layered (θ : (Ch.Syntax.Type.Ty.real .positive).denote Ch.Carrier.Base.base) : Probability.Measure.Kernel.IsLayered
    Probability.Measure.Kernel.WellOrder.nat (fun key => key)
    (urnBodyKernel θ) () (urnMeaning.kernel (θ, ())) := by
  have law := FirstOrderInterpretation.kernel_memRec_isLayered (.cons (.real .positive) .nil)
    .nat .bool .nat urnRank urnBody urnMeaning (θ, ())
  have sameRank : (fun point : Nat => urnRank.evalV Ch.Carrier.Base.base (point, ())) =
      (fun point : Nat => point) := by
    funext point
    simp [urnRank, phrase_eval, Var.get]
  erw [sameRank] at law
  exact law

abbrev backoffKey : Ch.Syntax.Type.Ty := .product (.list Byte) .nat
abbrev backoffBody : Code [backoffKey, .arrow backoffKey (.sum .unit .bool)] .prob .bool :=
  match backoff with
  | .memRec _ _ _ body => body
  | _ => ch% pure false
abbrev backoffRank : Val [backoffKey] (.product .nat .nat) :=
  ch% key ⊢ (key.1.length, key.2)

noncomputable def backoffBodyKernel :=
  FirstOrderInterpretation.recursiveBody .nil (.product byteListKey .nat) .bool
    (.product .nat .nat) backoffRank backoffBody backoffMeaning ()

theorem backoff_layered : Probability.Measure.Kernel.IsLayered
    (Probability.Measure.Kernel.WellOrder.lex .nat .nat)
    (fun key => backoffRank.evalV Ch.Carrier.Base.base (key, ()))
    backoffBodyKernel () (backoffMeaning.kernel ()) :=
  FirstOrderInterpretation.kernel_memRec_isLayered .nil (.product byteListKey .nat) .bool
    (.product .nat .nat) backoffRank backoffBody backoffMeaning ()

end Examples.Studies.RecursiveMemo

namespace Examples.Studies.RecursiveMemo
open RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Real

abbrev copyYes : Code [.unit, .bool, .arrow .bool (.sum .unit .bool)] .prob .bool :=
  match copyBody with
  | .sumCases (left := .unit) (right := .unit) _ first _ => first
  | _ => ch% pure false

abbrev copyNo : Code [.unit, .bool, .arrow .bool (.sum .unit .bool)] .prob .bool :=
  match copyBody with
  | .sumCases (left := .unit) (right := .unit) _ _ second => second
  | _ => ch% pure false

theorem copyYesMeaning : FirstOrderInterpretation
    (.cons .unit (.cons .bool (.cons (.memo .bool (.sum .unit .bool)) .nil))) .bool copyYes := by derive

theorem copyNoMeaning : FirstOrderInterpretation
    (.cons .unit (.cons .bool (.cons (.memo .bool (.sum .unit .bool)) .nil))) .bool copyNo := by derive

theorem copyBody_copies (table : Bool → Bool) :
    copyBodyKernel (true, Kernel.lowerTable Kernel.WellOrder.nat
      (fun key : Bool => bif key then 1 else 0) 1 table, ()) =
      Measure.dirac (Space.discrete Bool) (table false) := by
  unfold copyBodyKernel
  erw [FirstOrderInterpretation.recursiveBody_apply _ _ _ _ _ _ _ copyBodyMeaning]
  erw [FirstOrderInterpretation.kernel_sumCases_apply .unit .unit copyBodyMeaning
    copyYesMeaning copyNoMeaning (by decide)]
  simp only [phrase_eval, Var.get, Sum.elim_inl]
  erw [FirstOrderInterpretation.kernel_ret_eval (by decide)]
  simp [checkedRead, phrase_eval, Var.get, LiteralForm.denote,
    Kernel.lowerTable, Kernel.WellOrder.nat]
  rfl

end Examples.Studies.RecursiveMemo

open Probability Probability.Measure Probability.Real
namespace Examples.Studies.RecursiveMemo.CopyLaw

def rank (key : Bool) : Nat := bif key then 1 else 0

noncomputable def mark (wanted value : Bool) : ENNReal :=
  if value = wanted then ENNReal.one else ENNReal.zero

noncomputable def maskedMark (wanted : Bool) (value : Unit ⊕ Bool) : ENNReal :=
  match value with
  | .inl _ => ENNReal.zero
  | .inr value => mark wanted value

theorem maskedMark_measurable (wanted : Bool) :
    ENNRealMeasurable (Space.sum (Space.discrete Unit) (Space.discrete Bool)) (maskedMark wanted) :=
  fun _ => ⟨trivial, trivial⟩

theorem copy_agree
    (measure : Measure (Space.pi fun _ : Bool => Space.discrete Bool))
    (body : Kernel (Kernel.RecSource (Space.discrete Bool) (Space.discrete Unit)
      (Space.discrete Bool)) (Space.discrete Bool))
    (layered : Kernel.IsLayered Kernel.WellOrder.nat rank body () measure)
    (copies : ∀ table, body (true, Kernel.lowerTable Kernel.WellOrder.nat rank 1 table, ()) =
      Measure.dirac (Space.discrete Bool) (table false)) :
    measure.AE (fun table => table true = table false) := by
  have zero (wanted : Bool) : measure.AEEq
      (fun table => ENNReal.mul (mark wanted (table false)) (mark (!wanted) (table true)))
      (fun _ => ENNReal.zero) := by
    have measurable := ENNRealMeasurable.mul
      ((ENNRealMeasurable.from_discrete (mark wanted)).comp
        (Space.coordinate_measurable (fun _ : Bool => Space.discrete Bool) false))
      ((ENNRealMeasurable.from_discrete (mark (!wanted))).comp
        (Space.coordinate_measurable (fun _ : Bool => Space.discrete Bool) true))
    apply ae_zero_of_lintegral_eq_zero measurable
    have law := layered.lintegral_coordinate true
      (ENNRealMeasurable.from_discrete (mark (!wanted)))
      ((maskedMark_measurable wanted).comp
        (Space.coordinate_measurable (fun _ : Bool => Space.sum (Space.discrete Unit) (Space.discrete Bool)) false))
    have mask (table : Bool → Bool) :
        maskedMark wanted (Kernel.lowerTable Kernel.WellOrder.nat rank 1 table false) =
          mark wanted (table false) := by
      simp [Kernel.lowerTable, rank, Kernel.WellOrder.nat, maskedMark]
    have law' : lintegral measure
        (fun table => ENNReal.mul (mark wanted (table false)) (mark (!wanted) (table true))) =
        lintegral measure (fun table => ENNReal.mul (mark wanted (table false))
          (mark (!wanted) (table false))) := by
      simpa only [rank, Bool.cond_true, mask, copies, lintegral_dirac,
        ENNRealMeasurable.from_discrete] using law
    rw [law']
    have vanished : (fun table : Bool → Bool => ENNReal.mul (mark wanted (table false))
        (mark (!wanted) (table false))) = fun _ => ENNReal.zero := by
      funext table
      cases wanted <;> cases table false <;> simp [mark, ENNReal.mul_zero, ENNReal.zero_mul]
    rw [vanished, lintegral_zero]
  apply ((zero false).and (zero true)).mono
  intro table both
  cases a : table false <;> cases b : table true <;> simp_all [mark, ENNReal.one_mul, ENNReal.one_ne_zero]

end Examples.Studies.RecursiveMemo.CopyLaw

namespace Examples.Studies.RecursiveMemo
open Probability Probability.Measure Probability.Real

theorem copy_agree : (copyMeaning.kernel ()).AE (fun table => table true = table false) :=
  CopyLaw.copy_agree _ _ copy_layered copyBody_copies

/-- A and B agree with probability one, although A is a fresh fair draw. -/
theorem copy_probability_one :
    copyMeaning.kernel () (fun table => table true = table false) = ENNReal.one := by
  have equal : copyMeaning.kernel () (fun table => table true = table false) =
      copyMeaning.kernel () Set.univ :=
    Measure.measure_eq_of_null_difference
      ((copyMeaning.kernel ()).null_empty.mono fun _ member => member.2 trivial)
      (Measure.NullSet.mono copy_agree fun _ member => member.2)
  rw [equal]
  exact (copyMeaning.kernel_isProbability ()).univ_eq_one

end Examples.Studies.RecursiveMemo
