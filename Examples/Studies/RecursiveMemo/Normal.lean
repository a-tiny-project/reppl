module

public import Examples.Studies.RecursiveMemo.GaussianLift
public import Examples.Studies.RecursiveMemo.Indices
public import RePPL.Ch.Meaning.RecursiveMemo
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.GaussianVector.NetworkLaw
public import RePPL.Ch.Meaning.Safe.Tactic
public import Probability.Measure.Kernel.Pi.Residual.ListPrefix
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Ch.Surface.Notation

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.Normal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.FirstOrder
open RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Base
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)
open RePPL.Distributions.Functions.List
open RePPL.Ch.Surface.Derived.ListLaw

abbrev Parameter : Ty := .product (.real .all) (.real .positive)
abbrev RealTy : Ty := .real .all
abbrev parameterOrder : Syntax.FirstOrder Parameter := .product (.real .all) (.real .positive)

abbrev Masked : Ty := .arrow .nat (.sum .unit RealTy)
abbrev bodyContext : FirstOrderContext [.nat, Masked, Parameter] :=
  .cons .nat (.cons (.memo Key.nat (.sum .unit (.real .all))) (.cons parameterOrder .nil))

ch def stepParameters (parameters : ℝ × ℝ>0) (below : ℕ → Unit ⊕ ℝ) (i : ℕ) ⊢ ℝ × ℝ>0 :=
  match i with
  | 0 => (0, 1)
  | j + 1 =>
      (parameters.1 * (match below j with | inl empty => 0 | inr previous => previous), parameters.2)

def body : Code [.nat, Masked, Parameter] .prob RealTy := ch% gaussian stepParameters

ch def table (parameters : ℝ × ℝ>0) ⊢ Prob (ℕ → ℝ) :=
  mem rec x (i : ℕ) ↦
    gaussian (match i with
      | 0 => (0, 1)
      | j + 1 => (parameters.1 * x j, parameters.2))

theorem table_eq : table = .memRec Key.nat .nat (.var .head) body := rfl

theorem bodyMeaning : FirstOrderInterpretation bodyContext (.real .all) body := by
  apply RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
  intro ty boundVar
  cases boundVar with
  | head => exact Safe.of_pure rfl _
  | tail boundVar => cases boundVar

theorem tableMeaning : FirstOrderInterpretation (.cons parameterOrder .nil)
    (.memo Key.nat (.real .all)) table := by
  rw [table_eq]
  exact ⟨Safe.memRecOn Key.nat RankType.nat rfl (.real .all)
    (Safe.safe_restrict body (fun _ _ => trivial) bodyMeaning.safe)⟩

theorem body_kernel (input : Env base [.nat, Masked, Parameter]) :
    bodyMeaning.kernel input =
      (RePPL.Distributions.Normal.kernel
        (RePPL.Distributions.Normal.decode (stepParameters.eval base rfl input))).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable :=
  RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_call_kernel rfl
    (Safe.of_pure rfl _) bodyMeaning input

theorem stepParameters_zero (parameters : Parameter.denote base) (lower : Masked.denote base) :
    (stepParameters.eval base rfl ((0 : Nat), lower, parameters, ())).1.val =
        Probability.Real.Construction.Dedekind.zero ∧
      (stepParameters.eval base rfl ((0 : Nat), lower, parameters, ())).2.val =
        Probability.Real.Construction.Dedekind.one := by
  simp only [stepParameters, phrase_eval, Var.get, Ty.share, BinaryOp.eval]
  change base.rat 0 = Probability.Real.Construction.Dedekind.zero ∧
    base.rat 1 = Probability.Real.Construction.Dedekind.one
  exact ⟨RePPL.Distributions.Functions.List.rat_zero, Probability.Real.Construction.Dedekind.ofRat_one⟩

theorem stepParameters_succ (parameters : Parameter.denote base) (lower : Masked.denote base)
    (index : Nat) (previous : RealTy.denote base) (fixed : lower index = Sum.inr previous) :
    stepParameters.eval base rfl (index + 1, lower, parameters, ()) =
      (Carrier.Stock.Real.realLift (Probability.Real.Construction.Dedekind.mul parameters.1.val previous.val),
        parameters.2) := by
  generalize (show Pure stepParameters from rfl) = pure
  revert pure
  unfold stepParameters
  intro pure
  erw [Val.eval_ite]
  simp only [phrase_eval, Val.eval_sumCases, Var.get, Ty.share, BinaryOp.eval]
  have different : Nat.beq (index + 1) (LiteralForm.denote base (place := .top) .nat (0 : Nat)) = false := by
    change Nat.beq (index + 1) 0 = false
    cases found : Nat.beq (index + 1) 0 with
    | false => rfl
    | true => exact (Nat.add_one_ne_zero index (Nat.eq_of_beq_eq_true found)).elim
  simp only [different, Bool.cond_false]
  have predecessor : Nat.sub (index + 1) (LiteralForm.denote base (place := .top) .nat (1 : Nat)) = index :=
    Nat.add_sub_cancel index 1
  simp only [predecessor, fixed, Sum.elim_inr]
  rfl


open Probability

def rawBody (parameters : Parameter.denote base) :
    Measure.Kernel
      (Measure.Kernel.RecSource (Syntax.FirstOrder.nat.space) (Measure.Space.discrete Unit)
        (Syntax.FirstOrder.real .all).space) (Syntax.FirstOrder.real .all).space :=
  bodyMeaning.kernel.precomp (fun point => (point.1, point.2.1, parameters, ()))
    (Measure.Space.pair_measurable (Measure.Space.first_measurable _ _)
      (Measure.Space.pair_measurable
        (Measure.MeasurableMap.comp (Measure.Space.first_measurable _ _)
          (Measure.Space.second_measurable _ _))
        (Measure.MeasurableMap.constant _ _ (parameters, ()))))

def selection (parameters : Parameter.denote base) : Measure.Kernel.Randomizer (rawBody parameters) :=
  Measure.Kernel.Randomizer.ofStandardBorel (rawBody parameters)
    (Syntax.FirstOrder.real .all).standardBorel fun point =>
      bodyMeaning.kernel_isProbability (point.1, point.2.1, parameters, ())

def keyed : Measure.Kernel.Residual.Keyed (Syntax.FirstOrder.nat.space) :=
  ⟨id, fun _ _ same => same, fun _ => Measure.Space.discrete_measurable _⟩

theorem table_layered (parameters : Parameter.denote base) :
    Measure.Kernel.IsLayered Measure.Kernel.WellOrder.nat (fun key => key)
      (rawBody parameters) () (tableMeaning.kernel (parameters, ())) := by
  have layered := FirstOrderInterpretation.kernel_memRec_isLayered
    (.cons parameterOrder .nil) Key.nat (.real .all) RankType.nat (.var .head)
    body tableMeaning (parameters, ())
  have same : FirstOrderInterpretation.recursiveBody
      (.cons parameterOrder .nil) Key.nat (.real .all) RankType.nat (.var .head)
      body tableMeaning (parameters, ()) = rawBody parameters := by
    apply Measure.Kernel.ext
    rintro ⟨key, lower, ⟨⟩⟩
    exact FirstOrderInterpretation.recursiveBody_apply
      (.cons parameterOrder .nil) Key.nat (.real .all) RankType.nat (.var .head)
      body tableMeaning bodyMeaning (parameters, ()) key lower
  rw [same] at layered
  simp only [RankType.order, Phrase.evalV, phrase_eval, Var.get] at layered
  exact cast (by rfl) layered

theorem table_residual (parameters : Parameter.denote base) :
    tableMeaning.kernel (parameters, ()) =
      Measure.Kernel.Residual.residual Measure.Kernel.WellOrder.nat (fun key => key)
        keyed (selection parameters) ((), fun _ => Sum.inl ()) :=
  (Measure.Kernel.Residual.residual_free Measure.Kernel.WellOrder.nat (fun key => key)
    keyed (selection parameters) () (tableMeaning.kernel_isProbability _)
    (table_layered parameters)).symm


theorem rawBody_list (parameters : Parameter.denote base) (values : List (RealTy.denote base)) :
    rawBody parameters (values.length, Measure.Kernel.Residual.listClamp values, ()) =
      ((NormalRows.row parameters.1.val parameters.2.val values.length).kernel
        (values.map Subtype.val)).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  change bodyMeaning.kernel (values.length, Measure.Kernel.Residual.listClamp values, parameters, ()) = _
  rw [body_kernel,
    RePPL.Distributions.Normal.kernel_apply, Probability.Analysis.Gaussian.Row.kernel_apply]
  cases counted : values.length with
  | zero =>
      rw [NormalRows.row_mean_zero]
      have initial := stepParameters_zero parameters (Measure.Kernel.Residual.listClamp values)
      change (Probability.Analysis.Gaussian.law
        (stepParameters.eval base rfl ((0 : Nat), Measure.Kernel.Residual.listClamp values, parameters, ())).1.val
        (stepParameters.eval base rfl ((0 : Nat), Measure.Kernel.Residual.listClamp values, parameters, ())).2.val).map _ _ = _
      rw [initial.1, initial.2]
      rfl
  | succ index =>
      have below : index < values.length := by rw [counted]; exact Nat.lt_succ_self index
      rw [stepParameters_succ parameters _ index values[index]
        (Measure.Kernel.Residual.listClamp_below below), NormalRows.row_mean_succ]
      have entry : Probability.Analysis.Gaussian.entry (values.map Subtype.val) index = values[index].val := by
        rw [Probability.Analysis.Gaussian.entry, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map]; exact below), Option.getD_some,
          List.getElem_map]
      rw [entry]
      rfl


def prefixStep (parameters : Parameter.denote base) (index : Nat) :
    Measure.Kernel (Measure.Space.list GaussianLift.refined) (Measure.Space.list GaussianLift.refined) :=
  GaussianLift.appendKernel (NormalRows.row parameters.1.val parameters.2.val index)

theorem prefixStep_law (parameters : Parameter.denote base) (values : List (RealTy.denote base)) :
    prefixStep parameters values.length values =
      (rawBody parameters (values.length, Measure.Kernel.Residual.listClamp values, ())).map
        (fun value => values ++ [value]) (Measure.Kernel.Residual.snocAt_measurable values) := by
  rw [prefixStep, GaussianLift.appendKernel_apply, Probability.Analysis.Gaussian.Row.appendKernel_apply,
    rawBody_list, Measure.Measure.map_comp, Measure.Measure.map_comp]
  apply Measure.Measure.map_congr_function
  funext value
  change GaussianLift.lift (GaussianLift.read values ++ [value]) = values ++ [Carrier.Stock.Real.realLift value]
  simp only [GaussianLift.lift, List.map_append, List.map_cons, List.map_nil]
  rw [show List.map Carrier.Stock.Real.realLift (GaussianLift.read values) = values from GaussianLift.lift_read values]

theorem table_prefix (parameters : Parameter.denote base) (count : Nat) :
    (tableMeaning.kernel (parameters, ())).map
      (Measure.Kernel.Residual.readList count) (Measure.Kernel.Residual.readList_measurable count) =
      (NormalRows.network parameters.1.val parameters.2.val parameters.2.property count).law.map
        GaussianLift.lift GaussianLift.lift_measurable := by
  rw [table_residual]
  have read := Measure.Kernel.Residual.residual_readList_of_steps keyed (selection parameters) ()
    (prefixStep parameters) (prefixStep_law parameters) [] count
  simp only [List.length_nil, Nat.zero_add, ← List.range_eq_range'] at read
  have empty : Measure.Kernel.Residual.listClamp ([] : List (RealTy.denote base)) =
      (fun _ => Sum.inl ()) := by funext key; cases key <;> rfl
  rw [empty] at read
  exact read.trans (GaussianLift.normal_network parameters.1.val parameters.2.val parameters.2.property count)

ch def readPath over c ⊢ (ℕ → ℝ) → List ℕ → List ℝ :=
  fun x keys => foldr (fun key rest => x key :: rest) [] keys

ch def path (parameters : ℝ × ℝ>0) (keys : List ℕ) ⊢ Prob (List ℝ) := do
  let x ← table parameters
  return readPath x keys

abbrev pathContext : FirstOrderContext [Ty.list .nat, Parameter] :=
  .cons (.list .nat) (.cons parameterOrder .nil)

def tableCall : Code [Ty.list .nat, Parameter] .prob (.arrow .nat RealTy) :=
  ch% parameters, _ ⊢ table parameters

def pathReturn : Val [.arrow .nat RealTy, Ty.list .nat, Parameter] (.list RealTy) :=
  ch% keys, table ⊢ readPath table keys

theorem path_eq : path = .bind tableCall (.ret pathReturn) := rfl

theorem tableCallMeaning : FirstOrderInterpretation pathContext
    (.memo Key.nat (.real .all)) tableCall := by
  apply tableMeaning.subst
  intro ty boundVar
  cases boundVar with
  | head => exact Safe.var _
  | tail boundVar => cases boundVar

theorem pathMeaning : FirstOrderInterpretation
    (.cons (.list .nat) (.cons parameterOrder .nil)) (.list (.real .all)) path := by
  rw [path_eq]
  exact tableCallMeaning.bind (FirstOrderInterpretation.ret (value := pathReturn) rfl)

theorem readPath_eval {c : Ctx} (pure : Pure (readPath (c := c)))
    (env : Env base c) (x : Nat → RealTy.denote base) (keys : (Ty.list .nat).denote base) :
    denoteDecode base RealTy ((readPath (c := c)).eval base pure env x keys) =
      (denoteDecode base .nat keys).map x := by
  revert pure
  unfold readPath
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  induction denoteDecode base .nat keys with
  | nil => rfl
  | cons key keys induction =>
      rw [List.foldr_cons, denoteDecode_encode, List.map_cons, induction]

theorem pathReturn_eval (parameters : Parameter.denote base) (keys : (Ty.list .nat).denote base)
    (x : Nat → RealTy.denote base) :
    pathReturn.eval base rfl (x, keys, parameters, ()) =
      denoteEncode base RealTy ((denoteDecode base .nat keys).map x) := by
  have read := readPath_eval (c := [.arrow .nat RealTy, Ty.list .nat, Parameter]) rfl
    (x, keys, parameters, ()) x keys
  have decoded : denoteDecode base RealTy (pathReturn.eval base rfl (x, keys, parameters, ())) =
      (denoteDecode base .nat keys).map x := by
    simpa only [pathReturn, phrase_eval, Var.get] using read
  exact (denoteEncode_decode base RealTy _).symm.trans (congrArg (denoteEncode base RealTy) decoded)

theorem pathReturn_measurable (parameters : Parameter.denote base) (keys : (Ty.list .nat).denote base) :
    Measure.MeasurableMap (Syntax.FirstOrder.memo Key.nat (.real .all)).space
      (Syntax.FirstOrder.list (.real .all)).space
      (fun x => pathReturn.eval base rfl (x, keys, parameters, ())) := by
  have same : (fun x => pathReturn.eval base rfl (x, keys, parameters, ())) =
      fun x => denoteEncode base RealTy (Measure.Kernel.Residual.readKeys
        (denoteDecode base .nat keys) x) := funext (pathReturn_eval parameters keys)
  rw [same]
  intro region measurable
  exact Measure.Kernel.Residual.readKeys_measurable (denoteDecode base .nat keys)
    (Syntax.FirstOrder.list_encode_measurable (.real .all) measurable)

theorem tableCall_kernel (parameters : Parameter.denote base) (keys : (Ty.list .nat).denote base) :
    tableCallMeaning.kernel (keys, parameters, ()) = tableMeaning.kernel (parameters, ()) := by
  have pure : ∀ {ty} (boundVar : Var [Parameter] ty),
      Pure (RePPL.Distributions.Normal.Polar.Reading.callSubstitution
        (.var (.tail .head) : Val [Ty.list .nat, Parameter] Parameter) boundVar) := by
    intro ty boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar
  have images : ∀ {ty} (boundVar : Var [Parameter] ty),
      Safe (RePPL.Distributions.Normal.Polar.Reading.callSubstitution
        (.var (.tail .head) : Val [Ty.list .nat, Parameter] Parameter) boundVar) Measure.Set.univ := by
    intro ty boundVar
    cases boundVar with
    | head => exact Safe.var _
    | tail boundVar => cases boundVar
  erw [FirstOrderInterpretation.kernel_subst_apply tableCallMeaning tableMeaning pure images]
  congr 1
  change (Phrase.eval base (.var (.tail .head) : Val [Ty.list .nat, Parameter] Parameter) _
    (keys, parameters, ()), ()) = (parameters, ())
  simp only [phrase_eval, Var.get]

theorem path_kernel (parameters : Parameter.denote base) (keys : (Ty.list .nat).denote base) :
    pathMeaning.kernel (keys, parameters, ()) =
      (tableMeaning.kernel (parameters, ())).map
        (fun x => denoteEncode base RealTy ((denoteDecode base .nat keys).map x))
        (Measure.MeasurableMap.comp (Syntax.FirstOrder.list_encode_measurable (.real .all))
          (Measure.Kernel.Residual.readKeys_measurable _)) := by
  have read := FirstOrderInterpretation.kernel_bind_ret
    (Syntax.FirstOrder.memo Key.nat (.real .all)) rfl pathMeaning
    (FirstOrderInterpretation.ret (value := pathReturn) rfl) (keys, parameters, ())
    (pathReturn_measurable parameters keys)
  have sourceSame := FirstOrderInterpretation.kernel_congr
    (pathMeaning.source (a := Syntax.FirstOrder.memo Key.nat (.real .all))) tableCallMeaning rfl
  erw [sourceSame, tableCall_kernel] at read
  exact read.trans (Measure.Measure.map_congr_function _ _ _ (funext (pathReturn_eval parameters keys)))


theorem path_prefix (parameters : Parameter.denote base) (count : Nat) :
    pathMeaning.kernel (denoteEncode base .nat (List.range count), parameters, ()) =
      (NormalRows.network parameters.1.val parameters.2.val parameters.2.property count).law.map
        realList RePPL.Distributions.GaussianVector.NetworkLaw.realList_measurable := by
  rw [path_kernel, denoteDecode_encode]
  have read := congrArg
    (fun law => law.map (denoteEncode base RealTy) (Syntax.FirstOrder.list_encode_measurable (.real .all)))
    (table_prefix parameters count)
  rw [Measure.Measure.map_comp, Measure.Measure.map_comp] at read
  exact read


abbrev orderedContext : FirstOrderContext [Ty.list .unit, Parameter] :=
  .cons (.list .unit) (.cons parameterOrder .nil)

def orderedArguments : Substitution [Ty.list .nat, Parameter] [Ty.list .unit, Parameter]
  | _, .head => ch% shape ⊢ indicesFn shape
  | _, .tail .head => ch% parameters, _ ⊢ parameters

def orderedPath : Code [Ty.list .unit, Parameter] .prob (.list RealTy) :=
  path.subst orderedArguments

theorem orderedArguments_pure : ∀ {ty} (boundVar : Var [Ty.list .nat, Parameter] ty),
    Pure (orderedArguments boundVar) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar

theorem orderedArguments_safe : ∀ {ty} (boundVar : Var [Ty.list .nat, Parameter] ty),
    Safe (orderedArguments boundVar) Measure.Set.univ :=
  fun boundVar => Safe.of_pure (orderedArguments_pure boundVar) _

theorem orderedMeaning : FirstOrderInterpretation orderedContext (.list (.real .all)) orderedPath :=
  pathMeaning.subst orderedContext orderedArguments orderedArguments_safe

theorem orderedArguments_eval (parameters : Parameter.denote base) (shape : (Ty.list .unit).denote base) :
    orderedArguments.eval base orderedArguments_pure (shape, parameters, ()) =
      (denoteEncode base .nat (List.range (denoteDecode base .unit shape).length), parameters, ()) := by
  change ((.app indicesFn (.var .head) : Val [Ty.list .unit, Parameter] (.list .nat)).eval base _
    (shape, parameters, ()), ((.var (.tail .head) : Val [Ty.list .unit, Parameter] Parameter).eval base _
      (shape, parameters, ()), ())) = _
  simp only [phrase_eval, Var.get]
  have decoded := indicesFn_eval (c := [Ty.list .unit, Parameter]) (α := .unit) rfl
    (shape, parameters, ()) shape
  have encoded := congrArg (denoteEncode base .nat) decoded
  rw [denoteEncode_decode] at encoded
  exact congrArg (fun keys => (keys, parameters, ())) encoded

theorem ordered_kernel (parameters : Parameter.denote base) (shape : (Ty.list .unit).denote base) :
    orderedMeaning.kernel (shape, parameters, ()) =
      (NormalRows.network parameters.1.val parameters.2.val parameters.2.property
        (denoteDecode base .unit shape).length).law.map
        realList RePPL.Distributions.GaussianVector.NetworkLaw.realList_measurable := by
  erw [FirstOrderInterpretation.kernel_subst_apply orderedMeaning pathMeaning orderedArguments_pure
    orderedArguments_safe, orderedArguments_eval]
  exact path_prefix parameters _

open RePPL.Distributions.GaussianVector.NetworkLaw

def networkRows : Val [Ty.list .unit, Parameter] (.list RePPL.Distributions.GaussianVector.Network.RowTy) :=
  ch% parameters, shape ⊢ NormalRows.rowsFn parameters shape

def networkPath : Code [Ty.list .unit, Parameter] .prob (.list RealTy) :=
  RePPL.Distributions.GaussianVector.Network.networkDraw networkRows

theorem networkMeaning : FirstOrderInterpretation orderedContext (.list (.real .all)) networkPath :=
  ⟨networkDraw_safe (Safe.of_pure rfl _)⟩

theorem networkRows_eval (parameters : Parameter.denote base) (shape : (Ty.list .unit).denote base) :
    (denoteDecode base RePPL.Distributions.GaussianVector.Network.RowTy
      (networkRows.eval base rfl (shape, parameters, ()))).map toRow =
        NormalRows.rows parameters.1.val parameters.2.val (denoteDecode base .unit shape).length := by
  simp only [networkRows, phrase_eval, Var.get]
  have read := NormalRows.rowsFn_read (c := [Ty.list .unit, Parameter]) (α := .unit)
    (shape, parameters, ()) rfl parameters (denoteDecode base .unit shape)
  rw [denoteEncode_decode] at read
  exact read

theorem network_kernel (parameters : Parameter.denote base) (shape : (Ty.list .unit).denote base) :
    networkMeaning.kernel (shape, parameters, ()) =
      (NormalRows.network parameters.1.val parameters.2.val parameters.2.property
        (denoteDecode base .unit shape).length).law.map realList realList_measurable := by
  rw [FirstOrderInterpretation.kernel_apply]
  erw [networkDraw_law orderedContext networkRows (Safe.of_pure rfl _) networkMeaning.safe]
  have evaluated := Safe.FirstOrder.toAtomic_meaning_ofAtomic orderedContext (.list rowCarrier)
    networkRows rfl (Safe.of_pure rfl _) (shape, parameters, ())
  have decoded := FirstOrderInterpretation.toAtomic_list_decode rowCarrier
    (Safe.Meaning.meaning networkRows (Safe.of_pure rfl _)
      (FirstOrder.Values.ofAtomicEnvironmentHom orderedContext (shape, parameters, ())))
  rw [evaluated] at decoded
  have carried : toRows (FirstOrder.List.decode
      (Safe.Meaning.meaning networkRows (Safe.of_pure rfl _)
        (FirstOrder.Values.ofAtomicEnvironmentHom orderedContext (shape, parameters, ())))) =
      NormalRows.rows parameters.1.val parameters.2.val (denoteDecode base .unit shape).length := by
    unfold toRows
    exact ((List.map_map ..).symm.trans (congrArg (List.map toRow) decoded.symm)).trans
      (networkRows_eval parameters shape)
  rw [carried]
  rfl


theorem ordered_meaning : Safe.Meaning.meaning networkPath networkMeaning.safe =
    Safe.Meaning.meaning orderedPath orderedMeaning.safe := by
  apply QuasiBorel.Hom.ext
  intro point
  apply FirstOrder.Values.lawMeasure_injective .prob (.list (.real .all))
  have kernels : networkMeaning.kernel = orderedMeaning.kernel := by
    apply Measure.Kernel.ext
    rintro ⟨shape, parameters, ⟨⟩⟩
    exact (network_kernel parameters shape).trans (ordered_kernel parameters shape).symm
  have same := congrArg (fun kernel => kernel (FirstOrder.Values.toAtomicEnvironment orderedContext point)) kernels
  erw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply,
    FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at same
  exact same


theorem ordered_law : Rewrite.LawRefines orderedPath networkPath :=
  Rewrite.LawRefines.of_meaning_eq orderedMeaning.safe networkMeaning.safe ordered_meaning

theorem network_law : Rewrite.LawRefines networkPath orderedPath :=
  Rewrite.LawRefines.of_meaning_eq networkMeaning.safe orderedMeaning.safe ordered_meaning.symm

end Examples.Studies.RecursiveMemo.Normal
