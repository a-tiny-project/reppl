module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Walk.Basic
public import RePPL.Distributions.Categorical.Runtime.Call
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Pick

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning Probability.Measure Probability.Real Probability.Analysis
open Universe (letIn_pure eval_letIn)
open Walk
open Distributions.Categorical.Runtime.Code (Weights)
open Distributions.Categorical.Runtime.Law (readWith readTotalValue signValue)
open Ch.Surface.Derived.ListLaw (denoteDecode)

def numbered (share : NNReal → NNReal) : List NNReal → Nat → List (Nat × NNReal)
  | [], _ => []
  | each :: others, position => (position, share each) :: numbered share others (position + 1)

theorem numbered_range (share : NNReal → NNReal) (read : Nat → NNReal) :
    ∀ (values : List NNReal) (position : Nat),
      (∀ (index : Nat) (within : index < values.length),
        read (position + index) = share values[index]) →
        numbered share values position =
          (List.range' position values.length).map fun index => (index, read index)
  | [], _, _ => rfl
  | each :: others, position, agree => by
      have first : read position = share each := agree 0 (Nat.zero_lt_succ _)
      have later := numbered_range share read others (position + 1) fun index within => by
        have shifted : position + 1 + index = position + (index + 1) := by omega
        rw [shifted]
        exact agree (index + 1) (Nat.succ_lt_succ within)
      exact (congrArg (fun head => head :: numbered share others (position + 1))
        (congrArg (Prod.mk position) first.symm)).trans
        (congrArg (List.cons (position, read position)) later)

theorem numbered_zero (share : NNReal → NNReal) (read : Nat → NNReal) (values : List NNReal)
    (agree : ∀ (index : Nat) (within : index < values.length), read index = share values[index]) :
    numbered share values 0 = (List.range values.length).map fun index => (index, read index) := by
  rw [List.range_eq_range']
  exact numbered_range share read values 0 fun index within =>
    (congrArg read (Nat.zero_add index)).trans (agree index within)

noncomputable def shareOf (weights : List NNReal) (each : NNReal) : NNReal :=
  NNReal.div (readWith (signValue weights) each) (readTotalValue (signValue weights) weights)

noncomputable def lawShare (weights : List NNReal) (index : Nat) : NNReal :=
  NNReal.div (Distributions.Categorical.Runtime.Code.readAt weights index)
    (NNReal.additiveLaws.listSum
      ((List.range weights.length).map (Distributions.Categorical.Runtime.Code.readAt weights)))

theorem reads_listed (weights : List NNReal) :
    (List.range weights.length).map (Distributions.Categorical.Runtime.Code.readAt weights) =
      weights.map (readWith (signValue weights)) := by
  apply List.ext_getElem
  · simp
  · intro index first second
    simp only [List.getElem_map, List.getElem_range]
    exact (Distributions.Categorical.Runtime.Law.readWith_signValue weights
      ⟨index, by simpa using second⟩).symm

theorem norm_eq (weights : List NNReal) :
    readTotalValue (signValue weights) weights =
      NNReal.additiveLaws.listSum
        ((List.range weights.length).map
          (Distributions.Categorical.Runtime.Code.readAt weights)) :=
  (Distributions.Categorical.Runtime.Law.readTotalValue_eq _ _).trans
    (congrArg NNReal.additiveLaws.listSum (reads_listed weights).symm)

theorem lawShare_eq (weights : List NNReal) (index : Nat) (within : index < weights.length) :
    lawShare weights index = shareOf weights weights[index] :=
  (congrArg (fun top => NNReal.div top _)
      (Distributions.Categorical.Runtime.Law.readWith_signValue weights
        ⟨index, within⟩).symm).trans
    (congrArg (NNReal.div _) (norm_eq weights).symm)

theorem law_nil :
    Distributions.Categorical.Runtime.Code.law [] = Measure.dirac (Space.discrete Nat) 0 := by
  classical
  unfold Distributions.Categorical.Runtime.Code.law
  exact ite_eq_left rfl

theorem measure_numbered {weights : List NNReal} (nonempty : weights ≠ []) :
    RuntimeTable.measure (Space.discrete Nat) (numbered (shareOf weights) weights 0) =
      Distributions.Categorical.Runtime.Code.law weights := by
  classical
  have rows : numbered (shareOf weights) weights 0 =
      (List.range weights.length).map fun index => (index, lawShare weights index) :=
    numbered_zero (shareOf weights) (lawShare weights) weights (lawShare_eq weights)
  rw [rows]
  unfold Distributions.Categorical.Runtime.Code.law
  rw [ite_eq_right nonempty]
  unfold RuntimeTable.measure
  rw [List.map_map]
  rfl

theorem read_chain {γ : Type} (read : γ → List (Nat × NNReal)) (weight : NNReal)
    (share : NNReal → NNReal) (step : NNReal → (Nat → γ) → Nat → γ) (start : Nat → γ)
    (rest : List (Nat × NNReal))
    (stepReads : ∀ each later position,
      read (step each later position) =
        (position, NNReal.mul weight (share each)) :: read (later (position + 1)))
    (startReads : ∀ position, read (start position) = rest) :
    ∀ (values : List NNReal) (position : Nat),
      read (values.foldr step start position) =
        scaled weight (numbered share values position) rest
  | [], position => startReads position
  | each :: others, position =>
      (stepReads each (others.foldr step start) position).trans
        (congrArg ((position, NNReal.mul weight (share each)) :: ·)
          (read_chain read weight share step start rest stepReads startReads others
            (position + 1)))

variable (ops : ListOps.Carrier) {context : Ctx}

private theorem natTotal : Ty.nat.total = true := rfl

private theorem accumTotal : (Accum ops .nat).total = true := by
  have rowsTotal := ops.total natTotal
  simp [Accum, total_reads, rowsTotal]

def sumCode : Val (Weights :: context) (.real .nonneg) :=
  ch% weights ⊢ foldr (fun (weight : ℝ≥0) => fun (total : ℝ≥0) => total + weight) 0 weights

theorem sumCode_pure : Core.Pure (sumCode (context := context)) :=
  Surface.Derived.List.foldValue_pure
    (by first | rfl | simp [Core.Pure, Phrase.admitted, total_reads])
    (by first | rfl | simp [Core.Pure, Phrase.admitted, total_reads])
    (by first | rfl | simp [Core.Pure, Phrase.admitted, total_reads])

theorem eval_sumCode (weights : Weights.denote base) (input : Env base context) (pure) :
    (sumCode (context := context)).eval base pure (weights, input) =
      readTotalValue true (denoteDecode base (.real .nonneg) weights) := by
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure
  refine (Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2
    (weights, input)).trans ?_
  simp only [phrase_eval, Var.get]
  apply congrArg (fun step => List.foldr step _ _)
  funext weight total
  simp only [phrase_eval, BinaryOp.eval, readWith, cond] <;> rfl

def signCode : Val (Weights :: context) .bool :=
  ch% weights ⊢ 0 < toReal sumCode

theorem signCode_pure : Core.Pure (signCode (context := context)) := by
  have sum := sumCode_pure (context := context)
  simp only [Core.Pure] at sum
  simp [signCode, Core.Pure, Phrase.admitted, sum]

theorem eval_signCode (weights : Weights.denote base) (input : Env base context) (pure) :
    (signCode (context := context)).eval base pure (weights, input) =
      signValue (denoteDecode base (.real .nonneg) weights) := by
  have summed : (signCode (context := context)).eval base pure (weights, input) =
      base.lt (base.rat 0)
        (NNReal.toReal (readTotalValue true (denoteDecode base (.real .nonneg) weights))) := by
    simp only [signCode, phrase_eval, UnaryOp.eval, BinaryOp.eval, eval_sumCode] <;> rfl
  exact summed.trans (congrArg (fun total : NNReal => base.lt (base.rat 0) (NNReal.toReal total))
    ((Distributions.Categorical.Runtime.Law.readTotalValue_true _).trans
      (congrArg Prod.fst (Distributions.Categorical.Runtime.Law.summaryValue_eq _)).symm))

def normCode : Val (.bool :: Weights :: context) (.real .nonneg) :=
  ch% weights, live ⊢
    foldr (fun (weight : ℝ≥0) => fun (total : ℝ≥0) => total + (if live then weight else 1)) 0
      weights

theorem normCode_pure : Core.Pure (normCode (context := context)) :=
  Surface.Derived.List.foldValue_pure
    (by first | rfl | simp [Core.Pure, Phrase.admitted, total_reads])
    (by first | rfl | simp [Core.Pure, Phrase.admitted, total_reads])
    (by first | rfl | simp [Core.Pure, Phrase.admitted, total_reads])

theorem eval_normCode (live : Bool) (weights : Weights.denote base) (input : Env base context)
    (pure) :
    (normCode (context := context)).eval base pure (live, weights, input) =
      readTotalValue live (denoteDecode base (.real .nonneg) weights) := by
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure
  refine (Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2
    (live, weights, input)).trans ?_
  simp only [phrase_eval, Var.get]
  apply congrArg (fun step => List.foldr step _ _)
  funext weight total
  cases live <;>
    simp only [phrase_eval, BinaryOp.eval, readWith, cond] <;>
    rfl

def testCode : Val (.bool :: Weights :: context) (.sum .unit (.real .nonzero)) :=
  ch% weights, live ⊢ toNonzero? (toReal normCode)

theorem testCode_pure : Core.Pure (testCode (context := context)) := by
  have norm := normCode_pure (context := context)
  simp only [Core.Pure] at norm
  simp [testCode, Core.Pure, Phrase.admitted, norm]

theorem eval_testCode (live : Bool) (weights : Weights.denote base) (input : Env base context)
    (pure) :
    (testCode (context := context)).eval base pure (live, weights, input) =
      base.classify .nonzero
        (readTotalValue live (denoteDecode base (.real .nonneg) weights)).val := by
  simp only [testCode, phrase_eval]
  exact congrArg (fun total : NNReal => base.classify .nonzero total.val)
    (eval_normCode live weights input _)

def emptyRow :
    Val (ops.Rows .nat :: (.real .nonneg) :: context) (.product .nat (.real .nonneg)) :=
  ch% weight, rest ⊢ ((0 : ℕ), weight)

theorem emptyRow_pure : Core.Pure (emptyRow ops (context := context)) := by
  simp [emptyRow, Core.Pure, Phrase.admitted, total_reads]

theorem eval_emptyRow (rows : (ops.Rows .nat).denote base) (weight : NNReal)
    (input : Env base context) (pure) :
    (emptyRow ops).eval base pure (rows, weight, input) = ((0 : Nat), weight) := by
  simp only [emptyRow, phrase_eval, Var.get] <;> rfl

private theorem restPure :
    Core.Pure
      (.var .head : Val (ops.Rows .nat :: (.real .nonneg) :: context) (ops.Rows .nat)) := by
  have rowsTotal := ops.total natTotal
  simp [Core.Pure, Phrase.admitted, rowsTotal]

def emptyCode : Val context (Accum ops .nat) := ch% fun weight rest => ops.cons (emptyRow ops) rest

theorem emptyCode_pure : Core.Pure (emptyCode ops (context := context)) := by
  have rowsTotal := ops.total natTotal
  have consed := ops.cons_pure natTotal (emptyRow_pure ops (context := context)) (restPure ops)
  simp only [Core.Pure] at consed
  simp [emptyCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, consed]

theorem read_emptyCode (input : Env base context) (weight : NNReal)
    (rows : (ops.Rows .nat).denote base) (pure) :
    ops.read ((emptyCode ops).eval base pure input weight rows) =
      ((0 : Nat), weight) :: ops.read rows := by
  simp only [emptyCode, phrase_eval, Ty.share]
  rw [ops.read_cons natTotal (emptyRow_pure ops) (restPure ops)]
  simp only [phrase_eval, Var.get, eval_emptyRow] <;> rfl

def shareRow :
    Val (.nat :: .arrow .nat (ops.Rows .nat) :: (.real .nonneg) :: ops.Rows .nat ::
        (.real .nonneg) :: (.real .nonzero) :: .bool :: context)
      (.product .nat (.real .nonneg)) :=
  ch% live, scale, weight, rest, each, later, position ⊢
    (position, weight * toNNReal (toReal ((if live then each else 1) : ℝ≥0) / scale))

theorem shareRow_pure : Core.Pure (shareRow ops (context := context)) := by
  simp [shareRow, Core.Pure, Phrase.admitted, total_reads]

theorem eval_shareRow (position : Nat) (later : Nat → (ops.Rows .nat).denote base)
    (each : NNReal) (rows : (ops.Rows .nat).denote base) (weight norm : NNReal)
    (nonzero : NNReal.toReal norm ≠ Probability.Real.Construction.Dedekind.zero) (live : Bool)
    (input : Env base context) (pure) :
    (shareRow ops).eval base pure
        (position, later, each, rows, weight, (⟨NNReal.toReal norm, nonzero⟩ : Subtype _), live,
          input) =
      (position, NNReal.mul weight (NNReal.div (readWith live each) norm)) := by
  have share : NNReal.ofReal (Probability.Real.Construction.Dedekind.div
      (NNReal.toReal (readWith live each)) (NNReal.toReal norm)) =
      NNReal.div (readWith live each) norm := by
    rw [← NNReal.toReal_div]
    exact NNReal.ofReal_toReal _
  rw [← share]
  cases live <;>
    simp only [shareRow, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote,
      readWith, cond] <;>
    rfl

def laterRows : Val (.nat :: .arrow .nat (ops.Rows .nat) :: context) (ops.Rows .nat) :=
  ch% later, position ⊢ later (position + 1)

theorem laterRows_pure : Core.Pure (laterRows ops (context := context)) := by
  have rowsTotal := ops.total natTotal
  simp [laterRows, Core.Pure, Phrase.admitted, total_reads, rowsTotal]

theorem eval_laterRows (position : Nat) (later : Nat → (ops.Rows .nat).denote base)
    (input : Env base context) (pure) :
    (laterRows ops).eval base pure (position, later, input) = later (position + 1) := by
  simp only [laterRows, phrase_eval, Var.get, BinaryOp.eval, LiteralForm.denote] <;> rfl

def stepCode :
    Val (ops.Rows .nat :: (.real .nonneg) :: (.real .nonzero) :: .bool :: Weights :: context)
      (.arrow (.real .nonneg)
        (.arrow (.arrow .nat (ops.Rows .nat)) (.arrow .nat (ops.Rows .nat)))) :=
  ch% fun each later position => ops.cons (shareRow ops) (laterRows ops)

theorem stepCode_pure : Core.Pure (stepCode ops (context := context)) := by
  have rowsTotal := ops.total natTotal
  have consed := ops.cons_pure natTotal (shareRow_pure ops (context := Weights :: context))
    (laterRows_pure ops
      (context := (.real .nonneg) :: ops.Rows .nat :: (.real .nonneg) :: (.real .nonzero) ::
        .bool :: Weights :: context))
  simp only [Core.Pure] at consed
  simp [stepCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, consed]

theorem read_stepCode (position : Nat) (later : Nat → (ops.Rows .nat).denote base)
    (each : NNReal) (rows : (ops.Rows .nat).denote base) (weight norm : NNReal)
    (nonzero : NNReal.toReal norm ≠ Probability.Real.Construction.Dedekind.zero) (live : Bool)
    (weights : Weights.denote base) (input : Env base context) (pure) :
    ops.read ((stepCode ops).eval base pure
        (rows, weight, (⟨NNReal.toReal norm, nonzero⟩ : Subtype _), live, weights, input) each
        later position) =
      (position, NNReal.mul weight (NNReal.div (readWith live each) norm)) ::
        ops.read (later (position + 1)) := by
  simp only [stepCode, phrase_eval, Ty.share]
  rw [ops.read_cons natTotal (shareRow_pure ops) (laterRows_pure ops)]
  rw [eval_shareRow, eval_laterRows]

def restCode : Val (ops.Rows .nat :: context) (.arrow .nat (ops.Rows .nat)) :=
  ch% rows ⊢ fun _ => rows

theorem restCode_pure : Core.Pure (restCode ops (context := context)) := by
  have rowsTotal := ops.total natTotal
  simp [restCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal]

theorem eval_restCode (position : Nat) (rows : (ops.Rows .nat).denote base)
    (input : Env base context) (pure) :
    (restCode ops).eval base pure (rows, input) position = rows := by
  simp only [restCode, phrase_eval, Var.get, Ty.share] <;> rfl

private theorem sourcePure :
    Core.Pure
      (.var (.tail (.tail (.tail (.tail .head)))) : Val
        (ops.Rows .nat :: (.real .nonneg) :: (.real .nonzero) :: .bool :: Weights :: context)
        Weights) := by
  first | rfl | simp [Core.Pure, Phrase.admitted, total_reads]

def positionsCode :
    Val (ops.Rows .nat :: (.real .nonneg) :: (.real .nonzero) :: .bool :: Weights :: context)
      (.arrow .nat (ops.Rows .nat)) :=
  ch% weights, live, scale, weight, rest ⊢ foldr (stepCode ops) (restCode ops) weights

theorem positionsCode_pure : Core.Pure (positionsCode ops (context := context)) :=
  Surface.Derived.List.foldValue_pure (stepCode_pure ops) (restCode_pure ops) (sourcePure ops)

theorem read_positionsCode (rows : (ops.Rows .nat).denote base) (weight norm : NNReal)
    (nonzero : NNReal.toReal norm ≠ Probability.Real.Construction.Dedekind.zero) (live : Bool)
    (weights : Weights.denote base) (input : Env base context) (position : Nat) (pure) :
    ops.read ((positionsCode ops).eval base pure
        (rows, weight, (⟨NNReal.toReal norm, nonzero⟩ : Subtype _), live, weights, input)
        position) =
      scaled weight
        (numbered (fun each => NNReal.div (readWith live each) norm)
          (denoteDecode base (.real .nonneg) weights) position)
        (ops.read rows) := by
  have folded := Surface.Derived.ListLaw.eval_foldValue base
    (stepCode_pure ops (context := context)) (restCode_pure ops) (sourcePure ops)
    (rows, weight, (⟨NNReal.toReal norm, nonzero⟩ : Subtype _), live, weights, input)
  refine (congrArg
    (fun positions : Nat → (ops.Rows .nat).denote base => ops.read (positions position))
    folded).trans ?_
  simp only [phrase_eval, Var.get]
  exact read_chain ops.read weight (fun each => NNReal.div (readWith live each) norm) _ _
    (ops.read rows)
    (fun each later place =>
      read_stepCode ops place later each rows weight norm nonzero live weights input _)
    (fun place => congrArg ops.read (eval_restCode ops place rows _ _))
    (denoteDecode base (.real .nonneg) weights) position

def rowsCode : Val ((.real .nonzero) :: .bool :: Weights :: context) (Accum ops .nat) :=
  ch% fun weight rest => (positionsCode ops) (0 : ℕ)

theorem rowsCode_pure : Core.Pure (rowsCode ops (context := context)) := by
  have rowsTotal := ops.total natTotal
  have positions := positionsCode_pure ops (context := context)
  simp only [Core.Pure] at positions
  simp [rowsCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, positions]

theorem read_rowsCode (norm : NNReal)
    (nonzero : NNReal.toReal norm ≠ Probability.Real.Construction.Dedekind.zero) (live : Bool)
    (weights : Weights.denote base) (input : Env base context) (weight : NNReal)
    (rows : (ops.Rows .nat).denote base) (pure) :
    ops.read ((rowsCode ops).eval base pure
        ((⟨NNReal.toReal norm, nonzero⟩ : Subtype _), live, weights, input) weight rows) =
      scaled weight
        (numbered (fun each => NNReal.div (readWith live each) norm)
          (denoteDecode base (.real .nonneg) weights) 0)
        (ops.read rows) := by
  simp only [rowsCode, phrase_eval, Ty.share]
  exact read_positionsCode ops rows weight norm nonzero live weights input 0 _

def tableCode : Val (Weights :: context) (Accum ops .nat) :=
  ch%
    let live := signCode
    match testCode with
    | inl _ => emptyCode ops
    | inr scale => rowsCode ops

theorem tableCode_pure : Core.Pure (tableCode ops (context := context)) := by
  have test := testCode_pure (context := context)
  have empty := emptyCode_pure ops (context := .unit :: .bool :: Weights :: context)
  have rows := rowsCode_pure ops (context := context)
  have branches : Core.Pure
      (.valueSumCases testCode (emptyCode ops) (rowsCode ops) : Val
        (.bool :: Weights :: context) (Accum ops .nat)) := by
    simp only [Core.Pure] at test empty rows
    simp [Core.Pure, Phrase.admitted, test, empty, rows]
  exact letIn_pure rfl (accumTotal ops) signCode_pure branches

theorem read_tableCode_zero (weights : Weights.denote base) (input : Env base context)
    (weight : NNReal) (rows : (ops.Rows .nat).denote base) (pure)
    (zero : readTotalValue (signValue (denoteDecode base (.real .nonneg) weights))
      (denoteDecode base (.real .nonneg) weights) = NNReal.zero) :
    ops.read ((tableCode ops).eval base pure (weights, input) weight rows) =
      ((0 : Nat), weight) :: ops.read rows := by
  have classified : base.classify .nonzero
      (readTotalValue (signValue (denoteDecode base (.real .nonneg) weights))
        (denoteDecode base (.real .nonneg) weights)).val = .inl () :=
    classify_of_not_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero))
      fun nonzero => nonzero (by rw [zero]; exact NNReal.toReal_zero)
  simp only [tableCode, phrase_eval, Ty.share, eval_signCode, eval_testCode, classified]
  exact read_emptyCode ops _ weight rows _

theorem read_tableCode_positive (weights : Weights.denote base) (input : Env base context)
    (weight : NNReal) (rows : (ops.Rows .nat).denote base) (pure)
    (positive : readTotalValue (signValue (denoteDecode base (.real .nonneg) weights))
      (denoteDecode base (.real .nonneg) weights) ≠ NNReal.zero) :
    ops.read ((tableCode ops).eval base pure (weights, input) weight rows) =
      scaled weight
        (numbered (shareOf (denoteDecode base (.real .nonneg) weights))
          (denoteDecode base (.real .nonneg) weights) 0)
        (ops.read rows) := by
  have nonzero : NNReal.toReal
      (readTotalValue (signValue (denoteDecode base (.real .nonneg) weights))
        (denoteDecode base (.real .nonneg) weights)) ≠
      Probability.Real.Construction.Dedekind.zero := NNReal.toReal_ne_zero positive
  have classified : base.classify .nonzero
      (readTotalValue (signValue (denoteDecode base (.real .nonneg) weights))
        (denoteDecode base (.real .nonneg) weights)).val =
      .inr ⟨NNReal.toReal
        (readTotalValue (signValue (denoteDecode base (.real .nonneg) weights))
          (denoteDecode base (.real .nonneg) weights)), nonzero⟩ :=
    classify_of_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero)) nonzero
  simp only [tableCode, phrase_eval, Ty.share, eval_signCode, eval_testCode, classified]
  exact read_rowsCode ops _ nonzero _ weights input weight rows _

def pickCode (weights : Val context Weights) : Val context (Accum ops .nat) :=
  ch%
    let input := weights
    tableCode ops

theorem pickCode_pure {weights : Val context Weights} (pure : Core.Pure weights) :
    Core.Pure (pickCode ops weights) :=
  letIn_pure (by first | exact rfl | exact Phrase.admitted_total weights pure) (accumTotal ops)
    pure (tableCode_pure ops)

theorem emits_pick {weights : Val context Weights} (pure : Core.Pure weights) :
    Emits ops (Distributions.Categorical.Runtime.Call.call weights) (pickCode ops weights) := by
  have codePure := pickCode_pure ops pure
  refine ⟨codePure, fun environment result =>
    ⟨⟨Distributions.Categorical.Runtime.Call.call_safe (Safe.of_pure pure _)⟩,
      fun input weight rows => ?_⟩⟩
  rw [Distributions.Categorical.Runtime.Call.call_kernel pure (Safe.of_pure pure _) _ input]
  have unfolded : (pickCode ops weights).eval base codePure input =
      (tableCode ops).eval base (tableCode_pure ops) (weights.eval base pure input, input) :=
    eval_letIn base codePure pure (tableCode_pure ops) input
  rw [unfolded]
  by_cases zero :
      readTotalValue (signValue (denoteDecode base (.real .nonneg) (weights.eval base pure input)))
        (denoteDecode base (.real .nonneg) (weights.eval base pure input)) = NNReal.zero
  · have empty : denoteDecode base (.real .nonneg) (weights.eval base pure input) = [] :=
      Classical.byContradiction fun nonempty =>
        Distributions.Categorical.Runtime.Law.readTotalValue_ne_zero nonempty zero
    rw [read_tableCode_zero ops _ input weight rows _ zero, empty, law_nil]
    rfl
  · rw [read_tableCode_positive ops _ input weight rows _ zero, measure_scaled]
    refine congrArg (fun law => Measure.add (Measure.smul _ law) _) ?_
    exact measure_numbered fun empty => zero (by rw [empty]; exact NNReal.ofRat_zero)

theorem pushed (weights : Val context Weights) :
    Phrase.subst Distributions.Categorical.Runtime.Code.pick
        (Substitution.push Substitution.empty weights) =
      Distributions.Categorical.Runtime.Call.call weights :=
  congrArg (Phrase.subst Distributions.Categorical.Runtime.Code.pick)
    (Assignment.substitution_push weights (Assignment.substitution_nil _))

instance (weights : Val context Weights) :
    Emitted ops (Distributions.Categorical.Runtime.Call.call weights) where
  result :=
    if pure : Core.Pure weights then .ok ⟨_, emits_pick ops pure⟩
    else .error (.impure "categorical")

instance (weights : Val context Weights) :
    Emitted ops
      (Phrase.subst Distributions.Categorical.Runtime.Code.pick
        (Substitution.push Substitution.empty weights)) :=
  Emitted.restated ops (pushed weights) inferInstance

end RePPL.Inference.Exact.Enumerate.Pick

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
