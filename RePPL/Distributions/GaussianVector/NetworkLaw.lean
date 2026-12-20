module
import RePPL.Ch.Meaning.Safe.Tactic.Lemmas
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.GaussianVector.Network
public import RePPL.Distributions.Normal.Polar.Reading
public import RePPL.Ch.Carrier.Stock.List
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Relation
import Probability.Discrete.Nat
public import Probability.Analysis.Gaussian.Network.Block
meta import Trust.Claim

@[expose] public section

/-! # The law of the Gaussian network block

`gaussianNetwork μ B d` has the checked law (`value_toGiry`): the point mass at
`inl k` when the lists first fail to be shaped at `k`, and the network's law in
`inr` otherwise (`Probability…checkedLaw`). On shaped lists that is
`(ofLists μ B d).law.map inr` (`checkedLaw_shaped`), the plain form the Kalman
blocks lift.

The proof reads the block's own code. `networkDraw` is a `foldM`, and its law
over host rows is the left fold of the rows' Gaussian kernels from the empty
list, which is `Network.law` (`networkDraw_law`). Each step binds `gaussian`'s
law, the one every reading of the sampler draws (`gaussian_lawMeasure`),
against the append.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.NetworkLaw

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure toAtomic_measurable toAtomicEnvironment)
open RePPL.Ch.Meaning.Space.Comparison (toAtomic)
open RePPL.Ch.Meaning.Space.Types (space)
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Analysis.Gaussian (Row Network appendLaw)
open Normal.Polar.Proposal (parameterType)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)
open RePPL.Distributions.Functions.List (realList reals reals_realList realList_reals reals_length dotFn_reals
  snocFn_reals rowsReals variances variances_length lengthFn_decode)

/-! ### `gaussian`, read law-natively -/

/-- The measure `gaussian`'s law stands for at a mean and a positive variance is
the Gaussian law there: every reading of the sampler draws it
(`gaussian_kernel_at`). -/
@[trust_claim] theorem gaussian_lawMeasure
    (interpretable : Safe Normal.Polar.Family.Kernel.gaussian Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment [parameterType]).Carrier) :
    lawMeasure .prob (FirstOrder.real .all)
        (meaning Normal.Polar.Family.Kernel.gaussian interpretable input) =
      (Probability.Analysis.Gaussian.law
          (toAtomicEnvironment Normal.Polar.Family.Kernel.parameterEnvironment input).1.1.val
          (toAtomicEnvironment Normal.Polar.Family.Kernel.parameterEnvironment input).1.2.val).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let g : FirstOrderInterpretation Normal.Polar.Family.Kernel.parameterEnvironment (.real .all)
      Normal.Polar.Family.Kernel.gaussian := ⟨interpretable⟩
  have read := FirstOrderInterpretation.kernel_apply g
    (toAtomicEnvironment Normal.Polar.Family.Kernel.parameterEnvironment input)
  rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  generalize toAtomicEnvironment Normal.Polar.Family.Kernel.parameterEnvironment input = point
  obtain ⟨argument, ⟨⟩⟩ := point
  exact Normal.Polar.Family.Kernel.gaussian_kernel_at g argument

/-! ### One node -/

section Step

variable {c : Ctx}

/-- Lists of reals, a first-order carrier. -/
abbrev listCarrier : FirstOrder (.list (.real .all)) := .list (.real .all)

/-- Regression rows, a first-order carrier. -/
abbrev rowCarrier : FirstOrder Network.RowTy :=
  .product (.real .all) (.product (.list (.real .all)) (.real .positive))

theorem reals_measurable : MeasurableMap listCarrier.space (Space.list borel) reals := by
  intro region measurable
  exact FirstOrder.list_decode_measurable (FirstOrder.real .all)
    (Carrier.Stock.List.listMap_measurable Carrier.Stock.Real.realEquivalence.forward_measurable
      measurable)

theorem realList_measurable : MeasurableMap (Space.list borel) listCarrier.space realList := by
  intro region measurable
  exact Carrier.Stock.List.listMap_measurable Carrier.Stock.Real.realLift_measurable
    (FirstOrder.list_encode_measurable (FirstOrder.real .all) measurable)

/-- A drawn list, read as Probability's list of reals. -/
noncomputable def readReals (values : (space (.list (.real .all))).Carrier) : List Carrier :=
  reals (toAtomic listCarrier values)

theorem readReals_measurable :
    MeasurableMap (space (.list (.real .all))).toMeasurable (Space.list borel) readReals := by
  intro region measurable
  exact toAtomic_measurable listCarrier (reals_measurable measurable)

/-- A row value, read as a Probability row. -/
noncomputable def toRow (row : Network.RowTy.denote base) : Row :=
  ⟨row.1.val, reals row.2.1, row.2.2.val⟩

/-- The step's parameters carry to the row's conditional mean and variance. -/
theorem stepParameters_carried (evidence : FirstOrderContext c)
    (interpretable : Safe (Network.stepParameters (c := c)) Set.univ)
    (row : (space Network.RowTy).Carrier) (values : (space (.list (.real .all))).Carrier)
    (input : (Meaning.Space.Types.environment c).Carrier) :
    toAtomic Normal.Polar.Proposal.parameterOrder
        (meaning Network.stepParameters interpretable (row, values, input)) =
      (Carrier.Stock.Real.realLift ((toRow (toAtomic rowCarrier row)).mean (readReals values)),
        (toAtomic rowCarrier row).2.2) := by
  have pure : Pure (Network.stepParameters (c := c)) := rfl
  let carried : FirstOrderContext (Network.RowTy :: .list (.real .all) :: c) :=
    ⟨rowCarrier, listCarrier, evidence⟩
  have read := Safe.FirstOrder.toAtomic_meaning_ofAtomic carried
    Normal.Polar.Proposal.parameterOrder Network.stepParameters pure interpretable
    (toAtomicEnvironment carried (row, values, input))
  rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [read]
  simp only [Network.stepParameters, phrase_eval, Var.get, toAtomicEnvironment]
  refine Prod.ext (Subtype.ext ?_) rfl
  show Probability.Real.Construction.Dedekind.add _ (Subtype.val _) = _
  rw [dotFn_reals]
  rfl

/-- Pushing a bind forward, when every continuation pushes forward to a point
mass, is pushing the bound law forward along those points. -/
theorem map_bind_pointwise {domain codomain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {β : Type} {target : Measure.Space β} (law : Measure domain.toMeasurable)
    (kernel : QuasiBorel.Hom domain (QuasiBorel.SFinite.object codomain))
    (read : codomain.Carrier → β) (readMeasurable : MeasurableMap codomain.toMeasurable target read)
    (point : domain.Carrier → β) (pointMeasurable : MeasurableMap domain.toMeasurable target point)
    (pointwise : ∀ input,
      (kernel input).val.map read readMeasurable = Measure.dirac target (point input)) :
    (law.bind (QuasiBorel.SFinite.toKernel kernel)).map read readMeasurable =
      law.map point pointMeasurable := by
  rw [Measure.map_bind, ← Measure.bind_deterministic law point pointMeasurable]
  exact congrArg law.bind (Kernel.ext fun input => pointwise input)

/-- One node's parameters are pure, including the finite dot product. -/
theorem stepParameters_safe : Safe (Network.stepParameters (c := c)) Set.univ := Safe.of_pure rfl _

/-- Appending a drawn node is a pure list value. -/
theorem appendDrawn_safe : Safe (Network.appendDrawn (c := c)) Set.univ := Safe.of_pure rfl _

/-- The Gaussian draw and its pure append are safe everywhere. -/
theorem drawn_safe :
    Safe
      (.bind
        (Normal.Polar.Family.Kernel.gaussian.rename
          (Network.parameterPlace (c := Network.RowTy :: .list (.real .all) :: c)))
        (.ret Network.appendDrawn))
      Set.univ :=
  Safe.bind (Safe.rename _ _ Normal.Polar.Family.Kernel.gaussian_safe) (Safe.ret appendDrawn_safe)

/-- Each network step draws from the safe Gaussian sampler at its own
positive variance, then appends the node. -/
theorem drawStep_safe : Safe (Network.drawStep (c := c)) Set.univ :=
  Safe.bind (Safe.ret stepParameters_safe) drawn_safe

/-- One node's law: a Gaussian draw at the row's conditional mean and variance,
appended to the prefix. -/
theorem drawStep_law (evidence : FirstOrderContext c)
    (stepI : Safe (Network.drawStep (c := c)) Set.univ) (row : (space Network.RowTy).Carrier)
    (values : (space (.list (.real .all))).Carrier)
    (input : (Meaning.Space.Types.environment c).Carrier) :
    (Meaning.Space.Monad.Laws.embed .prob (space (.list (.real .all)))
          (meaning Network.drawStep stepI (row, values, input))).val.map
        readReals readReals_measurable =
      ((toRow (toAtomic rowCarrier row)).kernel (readReals values)).map
        (fun value => Probability.Analysis.Gaussian.snoc (readReals values, value))
        (Probability.Analysis.Gaussian.snocAt_measurable (readReals values)) := by
  let stepContext : FirstOrderContext (Network.RowTy :: .list (.real .all) :: c) :=
    ⟨rowCarrier, listCarrier, evidence⟩
  let drawContext : FirstOrderContext (parameterType :: Network.RowTy :: .list (.real .all) :: c) :=
    FirstOrderContext.cons Normal.Polar.Proposal.parameterOrder stepContext
  let source : FirstOrderInterpretation drawContext (.real .all)
      (Normal.Polar.Family.Kernel.gaussian.rename
        (Network.parameterPlace (c := Network.RowTy :: .list (.real .all) :: c))) :=
    Normal.Polar.Reading.gaussianReading.rename _ drawContext
  let returned : FirstOrderInterpretation (FirstOrderContext.cons (.real .all) drawContext)
      listCarrier (Phrase.ret (Network.appendDrawn (c := c))) :=
    FirstOrderInterpretation.ret (value := Network.appendDrawn (c := c)) rfl
  let drawn : FirstOrderInterpretation drawContext listCarrier
      (.bind
        (Normal.Polar.Family.Kernel.gaussian.rename
          (Network.parameterPlace (c := Network.RowTy :: .list (.real .all) :: c)))
        (.ret (Network.appendDrawn (c := c)))) := FirstOrderInterpretation.bind source returned
  let canonical : FirstOrderInterpretation stepContext listCarrier
      (.bind (.ret (Network.stepParameters (c := c)))
        (.bind
          (Normal.Polar.Family.Kernel.gaussian.rename
            (Network.parameterPlace (c := Network.RowTy :: .list (.real .all) :: c)))
          (.ret (Network.appendDrawn (c := c))))) :=
    FirstOrderInterpretation.bind (a := Normal.Polar.Proposal.parameterOrder)
      (FirstOrderInterpretation.ret (o := Normal.Polar.Proposal.parameterOrder)
        (value := Network.stepParameters (c := c)) rfl)
      drawn
  let original : FirstOrderInterpretation stepContext listCarrier (Network.drawStep (c := c)) :=
    ⟨stepI⟩
  let raw := toAtomicEnvironment stepContext (row, values, input)
  have view := FirstOrderInterpretation.kernel_apply original raw
  dsimp only [raw] at view
  rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at view
  have pushed :
      (Meaning.Space.Monad.Laws.embed .prob (space (.list (.real .all)))
              (meaning Network.drawStep stepI (row, values, input))).val.map
            readReals readReals_measurable =
          (lawMeasure .prob listCarrier (meaning Network.drawStep stepI (row, values, input))).map
            reals reals_measurable := by
    rw [Meaning.FirstOrder.Values.lawMeasure_eq .prob listCarrier]
    exact (Measure.map_comp _ (toAtomic listCarrier) reals (toAtomic_measurable listCarrier)
      reals_measurable).symm
  rw [pushed, ← view]
  have kernels := FirstOrderInterpretation.kernel_congr original canonical (by rfl)
  rw [kernels,
    FirstOrderInterpretation.kernel_ret_bind Normal.Polar.Proposal.parameterOrder
      (value := Network.stepParameters (c := c)) rfl canonical drawn]
  have parametersRead :=
    stepParameters_carried evidence (stepParameters_safe (c := c)) row values input
  have evaluated := Safe.FirstOrder.toAtomic_meaning stepContext
    Normal.Polar.Proposal.parameterOrder (Network.stepParameters (c := c)) rfl
    (stepParameters_safe (c := c)) (row, values, input)
  rw [evaluated] at parametersRead
  rw [parametersRead]
  let parameters : Normal.Typed :=
    (Carrier.Stock.Real.realLift ((toRow (toAtomic rowCarrier row)).mean (readReals values)),
      (toAtomic rowCarrier row).2.2)
  have appendRead (point : (Ty.real .all).denote base) : reals
        ((Network.appendDrawn (c := c)).eval base rfl (point, parameters, raw)) =
      Probability.Analysis.Gaussian.snoc (readReals values, point.val) := by
    simp only [Network.appendDrawn, phrase_eval, Var.get]
    rw [snocFn_reals]
    rfl
  have appendSame : (fun point =>
        (Network.appendDrawn (c := c)).eval base rfl (point, parameters, raw)) =
      fun point : (Ty.real .all).denote base =>
        realList (Probability.Analysis.Gaussian.snoc (readReals values, point.val)) :=
    funext fun point => (realList_reals _).symm.trans (congrArg realList (appendRead point))
  have appendMeasurable : MeasurableMap (FirstOrder.real .all).space listCarrier.space
      (fun point => (Network.appendDrawn (c := c)).eval base rfl (point, parameters, raw)) := by
    rw [appendSame]
    intro region measurable
    exact Carrier.Stock.Real.realEquivalence.forward_measurable
      (Probability.Analysis.Gaussian.snocAt_measurable (readReals values) (realList_measurable measurable))
  rw [FirstOrderInterpretation.kernel_bind_ret (.real .all) (value := Network.appendDrawn (c := c))
      rfl drawn returned (parameters, raw) appendMeasurable]
  have sourceKernel :=
    FirstOrderInterpretation.kernel_congr (drawn.source (a := .real .all)) source (by rfl)
  rw [sourceKernel,
    FirstOrderInterpretation.kernel_rename_apply source Normal.Polar.Reading.gaussianReading]
  have renamed : Renaming.eval base
        (Network.parameterPlace (c := Network.RowTy :: .list (.real .all) :: c)) (parameters, raw) =
      (parameters, ()) := rfl
  rw [renamed, Normal.Polar.Family.Kernel.gaussian_kernel_at, Normal.kernel_apply,
    Probability.Analysis.Gaussian.Row.kernel_apply, Measure.map_comp, Measure.map_comp]
  apply Measure.map_congr_function
  exact funext fun point => appendRead (Carrier.Stock.Real.realLift point)

end Step

/-! ### The fold -/

section Fold

variable {c : Ctx}

/-- Host rows, read as Probability rows. -/
noncomputable def toRows (rows : List (space Network.RowTy).Carrier) : List Row :=
  rows.map fun row => toRow (toAtomic rowCarrier row)

/-- One row's continuation, pushed to lists of reals, is the network's append
step at the row. -/
theorem drawStep_append (evidence : FirstOrderContext c)
    (stepI : Safe (Network.drawStep (c := c)) Set.univ)
    (input : (Meaning.Space.Types.environment c).Carrier) (row : (space Network.RowTy).Carrier)
    (law : QuasiBorel.SFinite.Law (space (.list (.real .all)))) :
    (QuasiBorel.SFinite.bind law
          (Meaning.Fold.Rule.Fold.stepKernel Network.drawStep stepI input row)).val.map
        readReals readReals_measurable =
      appendLaw (law.val.map readReals readReals_measurable) (toRow (toAtomic rowCarrier row)) := by
  unfold appendLaw Measure.semiproduct Meaning.Fold.Rule.Fold.stepKernel
  rw [QuasiBorel.SFinite.bind_val, Measure.map_bind, Measure.map_bind, Measure.bind_map]
  refine congrArg law.val.bind (Kernel.ext fun values => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply, Kernel.map_apply, Kernel.attach_apply,
    Measure.map_comp]
  exact drawStep_law evidence stepI row values input

/-- The rest of the draw over host rows, pushed to lists of reals, is the left
fold of the rows' append steps. -/
theorem rest_law (evidence : FirstOrderContext c)
    (stepI : Safe (Network.drawStep (c := c)) Set.univ)
    (input : (Meaning.Space.Types.environment c).Carrier) :
    ∀ (rows : List (space Network.RowTy).Carrier)
      (law : QuasiBorel.SFinite.Law (space (.list (.real .all)))),
      (QuasiBorel.SFinite.bind law
            (Meaning.Fold.Rule.Fold.rest Network.drawStep stepI input rows)).val.map
          readReals readReals_measurable =
        (toRows rows).foldl appendLaw (law.val.map readReals readReals_measurable)
  | [], law => by
      show (QuasiBorel.SFinite.bind law (QuasiBorel.SFinite.unit _)).val.map _ _ = _
      rw [QuasiBorel.SFinite.bind_unit]
      rfl
  | row :: rows, law => by
      show (QuasiBorel.SFinite.bind law
            (QuasiBorel.Hom.comp
              (QuasiBorel.SFinite.extend
                (Meaning.Fold.Rule.Fold.rest Network.drawStep stepI input rows))
              _)).val.map
          _ _ = _
      rw [← QuasiBorel.SFinite.bind_assoc, rest_law evidence stepI input rows,
        drawStep_append evidence stepI input row law]
      rfl

theorem empty_safe : Safe (Phrase.ret (.listNil : Val c (.list (.real .all)))) Set.univ :=
  Safe.ret Safe.listNil

/-- Drawing rows is safe when the rows value is safe. -/
@[trust_claim, safe_rule] theorem networkDraw_safe {rows : Val c (.list Network.RowTy)}
    (rowsSafe : Safe rows Set.univ) : Safe (Network.networkDraw rows) Set.univ :=
  Meaning.Fold.Rule.Fold.foldM_safe empty_safe drawStep_safe rowsSafe

theorem networkDraw_pushed (evidence : FirstOrderContext c) (rows : Val c (.list Network.RowTy))
    (rowsI : Safe rows Probability.Measure.Set.univ)
    (interpretable : Safe (Network.networkDraw rows) Set.univ)
    (input : (Meaning.Space.Types.environment c).Carrier) :
    (lawMeasure .prob listCarrier (meaning (Network.networkDraw rows) interpretable input)).map
        reals reals_measurable =
      (toRows (Meaning.FirstOrder.List.decode (meaning rows rowsI input))).foldl appendLaw
        (Measure.dirac _ []) := by
  rw [Meaning.FirstOrder.Values.lawMeasure_eq]
  refine (Measure.map_comp _ (toAtomic listCarrier) reals (toAtomic_measurable listCarrier)
      reals_measurable).trans
    ?_
  have folded := Meaning.Fold.Rule.foldM_embed (Phrase.ret .listNil) Network.drawStep rows
    interpretable empty_safe drawStep_safe rowsI input
  unfold Network.networkDraw at interpretable ⊢
  rw [folded]
  refine (rest_law evidence drawStep_safe input _ _).trans ?_
  rw [Meaning.Fold.Laws.ret_everywhere, Safe.Rules.listNil_apply]
  change (toRows (Meaning.FirstOrder.List.decode (meaning rows rowsI input))).foldl appendLaw
      ((Meaning.Space.Monad.Laws.embed .prob (space (.list (.real .all)))
        (Meaning.Space.Monad.Laws.unit .prob _ (Meaning.FirstOrder.List.encode []))).val.map _ _) = _
  have pointLaw (point : (space (.list (.real .all))).Carrier) :
      (Meaning.Space.Monad.Laws.embed .prob (space (.list (.real .all)))
              (Meaning.Space.Monad.Laws.unit .prob _ point)).val.map
            readReals readReals_measurable =
          Measure.dirac (Space.list borel) (readReals point) := by
    rw [Meaning.Space.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.map_dirac]
  have empty : readReals (Meaning.FirstOrder.List.encode []) = [] := by
    unfold readReals reals
    rw [FirstOrderInterpretation.toAtomic_list_decode (FirstOrder.real .all),
      Meaning.FirstOrder.List.decode_encode]
    rfl
  rw [pointLaw, empty]

/-- The draw over rows has, as its law, the left fold of the rows' append steps
from the empty list, carried into list values. At a network's rows that fold is
the network's law (`Network.law`). -/
theorem networkDraw_law (evidence : FirstOrderContext c) (rows : Val c (.list Network.RowTy))
    (rowsI : Safe rows Probability.Measure.Set.univ)
    (interpretable : Safe (Network.networkDraw rows) Set.univ)
    (input : (Meaning.Space.Types.environment c).Carrier) :
    lawMeasure .prob listCarrier (meaning (Network.networkDraw rows) interpretable input) =
      ((toRows (Meaning.FirstOrder.List.decode (meaning rows rowsI input))).foldl appendLaw
          (Measure.dirac _ [])).map
        realList realList_measurable := by
  rw [← networkDraw_pushed evidence rows rowsI interpretable input, Measure.map_comp,
    Measure.map_congr_function _ _ (MeasurableMap.identity _) (funext realList_reals),
    Measure.map_id]

end Fold

/-! ### The shape pass, evaluated -/

section Shape

open Probability.Analysis.Gaussian (triangularFrom triangularFailure rowsOf)

variable {c : Ctx} (env : Env base c)

/-- A failure position as the shape pass's answer. -/
def failureSum : Option Nat → Unit ⊕ Nat
  | none => .inl ()
  | some position => .inr position

theorem headOf_first {Γ : Ctx} {β : Ty}
    (pure : Pure (RePPL.Distributions.Functions.List.headOf (Phrase.projectFirst (Phrase.var Var.head) : Val
      (.product (.list (.real .all)) β :: Γ) (.list (.real .all)))))
    (input : Env base (.product (.list (.real .all)) β :: Γ)) :
    (RePPL.Distributions.Functions.List.headOf (Phrase.projectFirst (Phrase.var Var.head) : Val
          (.product (.list (.real .all)) β :: Γ) (.list (.real .all)))).eval
        base pure input =
      Carrier.Stock.Real.realLift
        (((denoteDecode base (.real .all) input.1.1).map Subtype.val).headD
          Construction.Dedekind.zero) := by
  apply Subtype.ext
  rw [RePPL.Distributions.Functions.List.headOf_eval]
  simp only [phrase_eval, Var.get]
  rfl

theorem raggedFn_eval (pure : Pure (Network.raggedFn (c := c)))
    (coefficients : (Ty.list (.list (.real .all))).denote base) :
    (Network.raggedFn (c := c)).eval base pure env coefficients =
      failureSum (triangularFrom 0 (rowsReals coefficients)) := by
  revert pure
  unfold Network.raggedFn
  intro pure
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right (Pure.right pure)))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, lengthFn_decode, RePPL.Distributions.Functions.List.next_head_eval,
    LiteralForm.denote]
  unfold rowsReals
  generalize (0 : Nat) = start
  generalize denoteDecode base (.list (.real .all)) coefficients = rows
  induction rows generalizing start with
  | nil => rfl
  | cons row rows holds =>
      simp only [BinaryOp.eval] at holds ⊢
      simp only [List.foldr_cons, List.map_cons, triangularFrom, reals_length]
      by_cases counted : (denoteDecode base (.real .all) row).length = start
      · subst counted
        simp only [Nat.beq_refl, ↓reduceIte]
        exact holds _
      · have different : Nat.beq (denoteDecode base (.real .all) row).length start = false := by
          cases found : Nat.beq (denoteDecode base (.real .all) row).length start
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true found) counted
        simp only [different, counted, ↓reduceIte]
        rfl

theorem failureFn_eval (pure : Pure (Network.failureFn (c := c)))
    (intercept : (Ty.list (.real .all)).denote base)
    (coefficients : (Ty.list (.list (.real .all))).denote base)
    (variance : (Ty.list (.real .positive)).denote base) :
    (Network.failureFn (c := c)).eval base pure env intercept coefficients variance =
      failureSum
        (triangularFailure (reals intercept) (rowsReals coefficients) (variances variance)) := by
  revert pure
  unfold Network.failureFn
  intro pure
  simp only [phrase_eval, Var.get, lengthFn_decode]
  rw [raggedFn_eval]
  unfold triangularFailure
  cases triangularFrom 0 (rowsReals coefficients) with
  | some position => rfl
  | none =>
      simp only [failureSum, BinaryOp.eval, Probability.Discrete.Nat.beq_decide, variances, reals, rowsReals, List.length_map]
      by_cases interceptCounted : (denoteDecode base (.real .all) intercept).length =
          (denoteDecode base (.list (.real .all)) coefficients).length <;>
        by_cases varianceCounted : (denoteDecode base (.real .positive) variance).length =
          (denoteDecode base (.list (.real .all)) coefficients).length <;>
        simp [interceptCounted, varianceCounted]

theorem zipRowsFn_eval (pure : Pure (Network.zipRowsFn (c := c)))
    (intercept : (Ty.list (.real .all)).denote base)
    (coefficients : (Ty.list (.list (.real .all))).denote base)
    (variance : (Ty.list (.real .positive)).denote base)
    (interceptLength : (rowsReals coefficients).length ≤ (reals intercept).length)
    (varianceLength : (rowsReals coefficients).length ≤ (variances variance).length) :
    (denoteDecode base Network.RowTy
          ((Network.zipRowsFn (c := c)).eval base pure env intercept coefficients variance)).map
        toRow = rowsOf (reals intercept) (rowsReals coefficients) (variances variance) := by
  revert pure
  unfold Network.zipRowsFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure)))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, RePPL.Distributions.Functions.List.tailOf_eval, RePPL.Distributions.Functions.List.headOr_eval]
  simp only [headOf_first, Network.positiveOne, phrase_eval]
  unfold rowsReals at interceptLength varianceLength ⊢
  rw [List.length_map, reals_length] at interceptLength
  rw [List.length_map, variances_length] at varianceLength
  generalize denoteDecode base (.list (.real .all)) coefficients = rows
    at interceptLength varianceLength ⊢
  induction rows generalizing intercept variance with
  | nil =>
      simp only [List.foldr_nil, denoteDecode_encode, List.map_nil]
      unfold reals variances
      cases denoteDecode base (.real .all) intercept <;>
        cases denoteDecode base (.real .positive) variance <;>
        rfl
  | cons row rows held =>
      simp only [List.foldr_cons, denoteDecode_encode, List.map_cons]
      cases hI : denoteDecode base (.real .all) intercept with
      | nil =>
          rw [hI] at interceptLength
          exact absurd interceptLength (by simp)
      | cons first rest =>
          cases hV : denoteDecode base (.real .positive) variance with
          | nil =>
              rw [hV] at varianceLength
              exact absurd varianceLength (by simp)
          | cons last restV =>
              rw [hI] at interceptLength
              rw [hV] at varianceLength
              simp only [List.map_cons, List.headD_cons, List.tail_cons]
              rw [held (denoteEncode base _ rest) (denoteEncode base _ restV)
                  (by rw [denoteDecode_encode]; exact Nat.le_of_succ_le_succ interceptLength)
                  (by rw [denoteDecode_encode]; exact Nat.le_of_succ_le_succ varianceLength)]
              unfold reals variances
              rw [hI, hV, denoteDecode_encode, denoteDecode_encode]
              rfl

end Shape

/-! ### The block -/

section Block

open Probability.Analysis.Gaussian (triangularFailure rowsOf Shaped checkedLaw checkedLaw_failure
  checkedLaw_shaped triangularFailure_none)

/-- The block's context is first order. -/
theorem networkCarrier : FirstOrderContext Network.NetworkCtx :=
  ⟨.list (.real .positive), .list (.list (.real .all)), .list (.real .all), trivial⟩

/-- The block's answer is first order. -/
abbrev resultCarrier : FirstOrder Network.ResultTy := .sum .nat (.list (.real .all))

/-- Probability's checked outcome, as the block's answer value. -/
noncomputable def resultList : Nat ⊕ List Carrier → Network.ResultTy.denote base :=
  Sum.map id realList

theorem resultList_measurable :
    MeasurableMap Probability.Analysis.Gaussian.checkedSpace resultCarrier.space resultList :=
  MeasurableMap.sum_map (MeasurableMap.identity _) realList_measurable

theorem variances_positive (variance : (Ty.list (.real .positive)).denote base) :
    ∀ value ∈ variances variance, Construction.Dedekind.lt Construction.Dedekind.zero value := by
  intro value member
  obtain ⟨positive, _, rfl⟩ := List.mem_map.mp member
  exact positive.property

/-- The intercepts, the coefficient rows and the variances an input carries. -/
noncomputable def intercepts
    (input : (Meaning.Space.Types.environment Network.NetworkCtx).Carrier) : List Carrier :=
  reals (toAtomicEnvironment networkCarrier input).2.2.1

noncomputable def coefficientRows
    (input : (Meaning.Space.Types.environment Network.NetworkCtx).Carrier) : List (List Carrier) :=
  rowsReals (toAtomicEnvironment networkCarrier input).2.1

noncomputable def varianceList
    (input : (Meaning.Space.Types.environment Network.NetworkCtx).Carrier) :
    (Ty.list (.real .positive)).denote base :=
  (toAtomicEnvironment networkCarrier input).1

theorem networkRows?_failure (pure : Pure Network.networkRows?) (raw : Env base Network.NetworkCtx)
    {position : Nat}
    (found : triangularFailure (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) =
      some position) : Network.networkRows?.eval base pure raw = .inl position := by
  revert pure
  unfold Network.networkRows?
  intro pure
  simp only [phrase_eval, Var.get]
  rw [failureFn_eval, found]
  rfl

theorem networkRows?_shaped (pure : Pure Network.networkRows?) (raw : Env base Network.NetworkCtx)
    (shaped : Shaped (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1)) :
    ∃ rows,
      Network.networkRows?.eval base pure raw = .inr rows ∧
        (denoteDecode base Network.RowTy rows).map toRow =
          rowsOf (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) := by
  revert pure
  unfold Network.networkRows?
  intro pure
  simp only [phrase_eval, Var.get]
  rw [failureFn_eval, triangularFailure_none.mpr shaped]
  exact ⟨_, rfl,
    zipRowsFn_eval _ _ _ _ _ (Nat.le_of_eq shaped.1.symm) (Nat.le_of_eq shaped.2.1.symm)⟩

theorem networkRows_safe : Safe Network.networkRows? Set.univ := Safe.of_pure rfl _

theorem networkSuccess_safe :
    Safe
      (.bind (Network.networkDraw (.var .head)) (.ret (.inr (.var .head))) : Code
        (.list Network.RowTy :: Network.NetworkCtx) .prob Network.ResultTy)
      Set.univ :=
  Safe.bind (networkDraw_safe (Safe.var _)) (Safe.ret (Safe.inr (Safe.var _)))

/-- Both the shape pass and the selected network draw are safe. -/
@[trust_claim] theorem gaussianNetwork_safe : Safe Network.gaussianNetwork Set.univ :=
  Safe.sumCases networkRows_safe (Safe.ret (Safe.inl (Safe.var _)))
    (Safe.safe_restrict _ (fun _ _ => trivial) networkSuccess_safe)

/-- The checked law at raw lists: the point mass at `inl k` at the first
failure `k`, and the network's law in `inr` on shaped lists. -/
noncomputable def checkedAt (raw : Env base Network.NetworkCtx) :
    Measure Probability.Analysis.Gaussian.checkedSpace :=
  checkedLaw (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) (variances_positive _)

/-- The block's law at its lists. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (Meaning.Space.Types.environment Network.NetworkCtx)
      (Meaning.Space.Monad.laws .prob (space Network.ResultTy)) :=
  meaning Network.gaussianNetwork gaussianNetwork_safe

/-- The block's meaning is `value`. It holds by definition: `value` is the
block's own interpretation, and its content is `value_toGiry`. -/
@[trust_claim] theorem gaussianNetwork_law
    (interpretable : Safe Network.gaussianNetwork Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment Network.NetworkCtx).Carrier) :
    meaning Network.gaussianNetwork interpretable input = value input :=
  congrArg
    (fun safe : Safe Network.gaussianNetwork Set.univ => meaning Network.gaussianNetwork safe input)
    (Subsingleton.elim interpretable gaussianNetwork_safe)

/-- The measure `value` stands for is the checked law of the lists it reads,
carried into answer values. -/
@[trust_claim] theorem value_toGiry
    (input : (Meaning.Space.Types.environment Network.NetworkCtx).Carrier) :
    lawMeasure .prob resultCarrier (value input) =
      (checkedAt (toAtomicEnvironment networkCarrier input)).map resultList
        resultList_measurable := by
  have pointLaw (point : (space Network.ResultTy).Carrier) :
      (Meaning.Space.Monad.Laws.embed .prob (space Network.ResultTy)
              (Meaning.Space.Monad.Laws.unit .prob _ point)).val.map
            (toAtomic resultCarrier) (toAtomic_measurable resultCarrier) =
          Measure.dirac resultCarrier.space (toAtomic resultCarrier point) := by
    rw [Meaning.Space.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.map_dirac]
  have pure : Pure Network.networkRows? := rfl
  unfold value Network.gaussianNetwork
  rw [Safe.Meaning.sumCases_everywhere Network.networkRows? (.ret (.inl (.var .head)))
      (.bind (Network.networkDraw (.var .head)) (.ret (.inr (.var .head)))) gaussianNetwork_safe
      networkRows_safe (Safe.ret (Safe.inl (Safe.var _))) networkSuccess_safe,
    Meaning.Space.Operations.sumCases_apply]
  change _ = (checkedLaw (intercepts input) (coefficientRows input) (variances (varianceList input))
    (variances_positive _)).map resultList resultList_measurable
  have related := Safe.FirstOrder.toAtomic_meaning_ofAtomic networkCarrier
    (.sum .nat (.list rowCarrier)) Network.networkRows? pure networkRows_safe
    (toAtomicEnvironment networkCarrier input)
  rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at related
  generalize meaning Network.networkRows? networkRows_safe input = value at related ⊢
  cases found : triangularFailure (intercepts input) (coefficientRows input)
      (variances (varianceList input)) with
  | some position =>
      rw [checkedLaw_failure _ found, Measure.map_dirac]
      rw [networkRows?_failure pure _ found] at related
      cases value with
      | inr rows => cases related
      | inl index =>
          dsimp only
          rw [Meaning.Fold.Laws.ret_everywhere, Safe.Rules.inl_apply _ _ (Safe.var _),
            Safe.Values.var_apply]
          change lawMeasure .prob resultCarrier (Meaning.Space.Monad.Laws.unit .prob _ (Sum.inl index)) = _
          refine (Meaning.FirstOrder.Values.lawMeasure_eq .prob resultCarrier _).trans
            ((pointLaw (.inl index)).trans ?_)
          have carried : (Sum.inl (toAtomic .nat index) : Nat ⊕
                (Ty.list Network.RowTy).denote base) = Sum.inl position := related
          exact congrArg (fun position => Measure.dirac resultCarrier.space (Sum.inl position))
            (Sum.inl.inj carried)
  | none =>
      have shaped := triangularFailure_none.mp found
      rw [checkedLaw_shaped _ shaped]
      obtain ⟨rawRows, evaluated, zipped⟩ := networkRows?_shaped pure _ shaped
      rw [evaluated] at related
      cases value with
      | inl index => cases related
      | inr rows =>
          have carried : toRows (Meaning.FirstOrder.List.decode rows) =
              rowsOf (intercepts input) (coefficientRows input)
                (variances (varianceList input)) := by
            have mapped : toAtomic (.list rowCarrier) rows = rawRows := Sum.inr.inj related
            have decoded := FirstOrderInterpretation.toAtomic_list_decode rowCarrier rows
            rw [mapped] at decoded
            exact ((List.map_map ..).symm.trans (congrArg (List.map toRow) decoded.symm)).trans
              zipped
          dsimp only
          have inner := Safe.Meaning.bind_embed_everywhere (Network.networkDraw (.var .head))
            (Phrase.ret (Val.inr (Val.var .head))) networkSuccess_safe
            (networkDraw_safe (Safe.var _)) (Safe.ret (Safe.inr (Safe.var _))) (rows, input)
          rw [Meaning.FirstOrder.Values.lawMeasure_eq]
          erw [inner]
          rw [QuasiBorel.SFinite.bind_val]
          refine (map_bind_pointwise _ _ _ _ (fun drawn => Sum.inr (toAtomic listCarrier drawn))
              (MeasurableMap.comp (MeasurableMap.inr _ _) (toAtomic_measurable listCarrier))
              fun drawn => ?_).trans
            ?_
          · simp only [QuasiBorel.Hom.comp_apply, Meaning.Fold.Laws.ret_everywhere,
              Safe.Rules.inr_apply _ _ (Safe.var _), Safe.Values.var_apply]
            change (Meaning.Space.Monad.Laws.embed .prob (space Network.ResultTy)
                (Meaning.Space.Monad.Laws.unit .prob _ (Sum.inr drawn))).val.map _ _ = _
            exact pointLaw (.inr drawn)
          rw [← Measure.map_comp _ (toAtomic listCarrier) Sum.inr (toAtomic_measurable listCarrier)
              (MeasurableMap.inr _ _),
            ← Meaning.FirstOrder.Values.lawMeasure_eq .prob listCarrier,
            networkDraw_law (FirstOrderContext.cons (.list rowCarrier) networkCarrier) (.var .head)
              (Safe.var _)]
          refine (Measure.map_comp _ realList Sum.inr realList_measurable
              (MeasurableMap.inr _ _)).trans
            ?_
          refine Eq.trans ?_
            (Measure.map_comp _ Sum.inr resultList (MeasurableMap.inr _ _)
              resultList_measurable).symm
          simp only [Safe.Values.var_apply, Safe.Tactic.lookup_head]
          rw [carried]
          rfl

/-- The block's first-order kernel is the checked law at the raw lists, carried
into answer values. -/
@[trust_claim] theorem gaussianNetwork_kernel
    (meaning : FirstOrderInterpretation networkCarrier resultCarrier Network.gaussianNetwork)
    (raw : Env base Network.NetworkCtx) :
    meaning.kernel raw = (checkedAt raw).map resultList resultList_measurable := by
  rw [FirstOrderInterpretation.kernel_apply]
  refine (congrArg (lawMeasure .prob resultCarrier) (gaussianNetwork_law meaning.safe _)).trans ?_
  exact (value_toGiry _).trans (congrArg
    (fun raw => (checkedAt raw).map resultList resultList_measurable)
    (Meaning.FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment networkCarrier raw))

/-- A call's first-order kernel is the checked law at the lists its arguments
evaluate to, carried into answer values. -/
@[trust_claim] theorem gaussianNetwork_call_kernel {context : Ctx}
    {environment : FirstOrderContext context}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar))
    (meaning : FirstOrderInterpretation environment resultCarrier
      (Network.gaussianNetwork.subst substitution))
    (raw : Env base context) :
    meaning.kernel raw =
      (checkedAt (substitution.eval base pure raw)).map resultList resultList_measurable := by
  rw [FirstOrderInterpretation.kernel_subst_apply meaning ⟨gaussianNetwork_safe⟩ pure
      (fun boundVar => Safe.of_pure (pure boundVar) _)]
  exact gaussianNetwork_kernel _ _

end Block

end RePPL.Distributions.GaussianVector.NetworkLaw
