module

public import Examples.Studies.RecursiveMemo.UrnPrior
public import Examples.Studies.RecursiveMemo.UrnSeatingLaw
public import Examples.Studies.RecursiveMemo.UrnMeans
public import Examples.Studies.RecursiveMemo.UrnPath
public import Probability.Measure.Configuration.Position
public import Probability.Measure.Kernel.Composition.Bind.Transport
import RePPL.Ch.Syntax.EvalSimp

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Safe.FirstOrder Ch.Carrier.Space Ch.Carrier.Base
open Ch.Surface.Derived.ListLaw
open Probability
open scoped Probability.Real.Grind

abbrev meanContext : FirstOrderContext (MeanTy :: PriorCtx) :=
  .cons (.memo .nat (.real .all)) seatingContext

theorem meansDrawMeaning : FirstOrderInterpretation seatingContext (.memo .nat (.real .all)) meansDraw :=
  UrnMeans.programMeaning seatingContext

theorem seatingDrawMeaning : FirstOrderInterpretation meanContext (.list .nat) seatingDraw :=
  seatingMeaning.rename (Renaming.weaken MeanTy) meanContext

theorem pathReturnMeaning : FirstOrderInterpretation (.cons (.list .nat) meanContext)
    (.list (.real .all)) pathReturn := FirstOrderInterpretation.ret rfl

theorem priorTailMeaning : FirstOrderInterpretation meanContext (.list (.real .all))
    (.bind seatingDraw pathReturn) := seatingDrawMeaning.bind pathReturnMeaning

theorem priorMeaning : FirstOrderInterpretation seatingContext (.list (.real .all)) prior :=
  meansDrawMeaning.bind priorTailMeaning

theorem pathValue_eval (input : Env base PriorCtx) (means : MeanTy.denote base)
    (labels : (Ty.list .nat).denote base) :
    pathValue.eval base rfl (labels, means, input) =
      denoteEncode base (.real .all) ((denoteDecode base .nat labels).map means) := by
  have read := eval_mapValue base
    (show Pure (.var (.tail .head) : Val (.list .nat :: MeanTy :: PriorCtx) MeanTy) from rfl)
    (show Pure (.var .head : Val (.list .nat :: MeanTy :: PriorCtx) (.list .nat)) from rfl)
    (labels, means, input)
  simpa only [pathValue, phrase_eval, Var.get] using! read

def readValues (means : MeanTy.denote base) : (Ty.list .nat).denote base → (Ty.list (.real .all)).denote base :=
  fun labels => denoteEncode base (.real .all) ((denoteDecode base .nat labels).map means)

theorem readValues_measurable (means : MeanTy.denote base) :
    Measure.MeasurableMap (Syntax.FirstOrder.list .nat).space
      (Syntax.FirstOrder.list (.real .all)).space (readValues means) :=
  Measure.MeasurableMap.comp
    (Measure.positions_map_measurable (Syntax.FirstOrder.list (.real .all)).space
      (fun labels => denoteEncode base (.real .all) (labels.map means)))
    (Syntax.FirstOrder.list_decode_measurable .nat)

theorem pathValue_measurable (input : Env base PriorCtx) (means : MeanTy.denote base) :
    Measure.MeasurableMap (Syntax.FirstOrder.list .nat).space
      (Syntax.FirstOrder.list (.real .all)).space
      (fun labels => pathValue.eval base rfl (labels, means, input)) := by
  have same : (fun labels => pathValue.eval base rfl (labels, means, input)) = readValues means :=
    funext (pathValue_eval input means)
  rw [same]
  intro region measurable
  exact readValues_measurable means measurable

theorem seatingDraw_kernel (input : Env base PriorCtx) (means : MeanTy.denote base) :
    seatingDrawMeaning.kernel (means, input) = seatingMeaning.kernel input := by
  erw [FirstOrderInterpretation.kernel_rename_apply seatingDrawMeaning seatingMeaning (means, input)]
  rfl

theorem priorTail_kernel (input : Env base PriorCtx) (means : MeanTy.denote base) :
    priorTailMeaning.kernel (means, input) =
      (seatingMeaning.kernel input).map (readValues means) (readValues_measurable means) := by
  have read := FirstOrderInterpretation.kernel_bind_ret (.list .nat) rfl priorTailMeaning
    pathReturnMeaning (means, input) (pathValue_measurable input means)
  have sourceSame := FirstOrderInterpretation.kernel_congr
    (priorTailMeaning.source (a := Syntax.FirstOrder.list .nat)) seatingDrawMeaning rfl
  erw [sourceSame, seatingDraw_kernel] at read
  exact read.trans (Measure.Measure.map_congr_function _ _ _ (funext (pathValue_eval input means)))

theorem meansDraw_product (input : Env base PriorCtx) :
    Measure.Pi.IsProduct (meansDrawMeaning.kernel input)
      (fun _ => Paper.Collapse.baseMeaning.kernel ()) :=
  UrnMeans.program_product seatingContext input

theorem priorTail_kernel_of_seating (input : Env base PriorCtx) (means : MeanTy.denote base)
    {n : Nat} (labels : Measure.Measure (Measure.Exchangeable.historySpace (Measure.Space.discrete Nat) n))
    (finite : Measure.Measure.SFinite labels)
    (seated : (seatingMeaning.kernel input).map (denoteDecode base .nat)
      (Syntax.FirstOrder.list_decode_measurable .nat) =
        labels.map Measure.Exchangeable.toList
          (Measure.Exchangeable.toList_measurable (Measure.Space.discrete Nat) n)) :
    priorTailMeaning.kernel (means, input) =
      ((Measure.Exchangeable.CopyUrn.freshReadKernel labels finite) means).map
        (UrnPath.encodeTuple n) (UrnPath.encodeTuple_measurable n) := by
  rw [priorTail_kernel]
  have mapped := congrArg (fun law => law.map
    (fun keys => denoteEncode base (.real .all) (keys.map means))
    (Measure.positions_map_measurable (Syntax.FirstOrder.list (.real .all)).space
      (fun keys => denoteEncode base (.real .all) (keys.map means)))) seated
  simp only [Measure.Measure.map_comp] at mapped
  refine mapped.trans ((Measure.Measure.map_comp labels Measure.Exchangeable.toList
    (fun keys => denoteEncode base (.real .all) (keys.map means))
    (Measure.Exchangeable.toList_measurable (Measure.Space.discrete Nat) n)
    (Measure.positions_map_measurable (Syntax.FirstOrder.list (.real .all)).space
      (fun keys => denoteEncode base (.real .all) (keys.map means)))).trans ?_)
  change _ = (labels.map (fun history position => means (history position))
    (fun _ => Measure.Exchangeable.historySpace_nat_measurable n _)).map _ _
  rw [Measure.Measure.map_comp]
  apply Measure.Measure.map_congr_function
  funext history
  exact congrArg (denoteEncode base (.real .all)) (List.map_ofFn (f := history) (g := means))

theorem prior_kernel_of_seating (input : Env base PriorCtx)
    {n : Nat} (labels : Measure.Measure (Measure.Exchangeable.historySpace (Measure.Space.discrete Nat) n))
    (finite : Measure.Measure.SFinite labels)
    (seated : (seatingMeaning.kernel input).map (denoteDecode base .nat)
      (Syntax.FirstOrder.list_decode_measurable .nat) =
        labels.map Measure.Exchangeable.toList
          (Measure.Exchangeable.toList_measurable (Measure.Space.discrete Nat) n)) :
    priorMeaning.kernel input = (meansDrawMeaning.kernel input).bind
      ((Measure.Exchangeable.CopyUrn.freshReadKernel labels finite).map
        (UrnPath.encodeTuple n) (UrnPath.encodeTuple_measurable n)) := by
  have bound := FirstOrderInterpretation.kernel_bind_apply (.memo .nat (.real .all)) priorMeaning priorTailMeaning input
  refine bound.trans ?_
  have sourceSame := FirstOrderInterpretation.kernel_congr
    (priorMeaning.source (a := Syntax.FirstOrder.memo .nat (.real .all))) meansDrawMeaning rfl
  erw [sourceSame]
  apply congrArg (Measure.Measure.bind (meansDrawMeaning.kernel input))
  apply Measure.Kernel.ext
  intro means
  exact priorTail_kernel_of_seating input means labels finite seated

abbrev labelLaw (α : (Ty.real .positive).denote base) (n : Nat) :=
  (Measure.Exchangeable.PitmanYor.pyUrn α.val 0).law
    (Measure.Exchangeable.PitmanYor.pySampled
      (Measure.Exchangeable.CopyUrn.zeroDiscountRegime (Paper.Collapse.concentration_positive α)))
    (Measure.Exchangeable.PitmanYor.pyUrn α.val 0).init n

def labelLawFinite (α : (Ty.real .positive).denote base) (n : Nat) :
    Measure.Measure.SFinite (labelLaw α n) :=
  Measure.Measure.SFinite.ofFinite
    ((Measure.Exchangeable.Urn.law_isProbability
      (Measure.Exchangeable.PitmanYor.pySampled
        (Measure.Exchangeable.CopyUrn.zeroDiscountRegime (Paper.Collapse.concentration_positive α)))
      (Measure.Exchangeable.PitmanYor.pySampled
        (Measure.Exchangeable.CopyUrn.zeroDiscountRegime (Paper.Collapse.concentration_positive α))).valid_init
      n).to_finite)

theorem ordered_kernel_of_seating (α : (Ty.real .positive).denote base)
    (shape : (Ty.list (.real .all)).denote base)
    (seated : (seatingMeaning.kernel (shape, α, ())).map (denoteDecode base .nat)
      (Syntax.FirstOrder.list_decode_measurable .nat) =
        (labelLaw α (denoteDecode base (.real .all) shape).length).map Measure.Exchangeable.toList
          (Measure.Exchangeable.toList_measurable (Measure.Space.discrete Nat)
            (denoteDecode base (.real .all) shape).length)) :
    UrnPath.orderedMeaning.kernel (shape, α, ()) = priorMeaning.kernel (shape, α, ()) := by
  have source := UrnPath.ordered_mixture α shape (meansDraw_product (shape, α, ()))
  have swapped := Measure.Exchangeable.CopyUrn.swap_labels
    (labelLaw α (denoteDecode base (.real .all) shape).length)
    (meansDrawMeaning.kernel (shape, α, ()))
    (labelLawFinite α (denoteDecode base (.real .all) shape).length)
    (Measure.Measure.SFinite.ofFinite (meansDrawMeaning.kernel_isProbability (shape, α, ())).to_finite)
  have mapped := congrArg (fun law => law.map
    (UrnPath.encodeTuple (denoteDecode base (.real .all) shape).length)
    (UrnPath.encodeTuple_measurable (denoteDecode base (.real .all) shape).length)) swapped
  refine source.trans (mapped.trans ?_)
  exact (Measure.Measure.map_bind _ _ _ _).trans
    (prior_kernel_of_seating (shape, α, ()) _ _ seated).symm

theorem ordered_kernel (α : (Ty.real .positive).denote base)
    (shape : (Ty.list (.real .all)).denote base) :
    UrnPath.orderedMeaning.kernel (shape, α, ()) = priorMeaning.kernel (shape, α, ()) :=
  ordered_kernel_of_seating α shape (seating_kernel (shape, α, ()))

theorem ordered_meaning : Safe.Meaning.meaning prior priorMeaning.safe =
    Safe.Meaning.meaning UrnPath.orderedPath UrnPath.orderedMeaning.safe := by
  apply QuasiBorel.Hom.ext
  intro point
  apply FirstOrder.Values.lawMeasure_injective .prob (.list (.real .all))
  have kernels : priorMeaning.kernel = UrnPath.orderedMeaning.kernel := by
    apply Measure.Kernel.ext
    rintro ⟨shape, α, ⟨⟩⟩
    exact (ordered_kernel α shape).symm
  have same := congrArg
    (fun kernel => kernel (FirstOrder.Values.toAtomicEnvironment seatingContext point)) kernels
  erw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply,
    FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at same
  exact same

theorem source_law : Rewrite.LawRefines UrnPath.orderedPath prior :=
  Rewrite.LawRefines.of_meaning_eq UrnPath.orderedMeaning.safe priorMeaning.safe ordered_meaning

theorem prior_law : Rewrite.LawRefines prior UrnPath.orderedPath :=
  Rewrite.LawRefines.of_meaning_eq priorMeaning.safe UrnPath.orderedMeaning.safe ordered_meaning.symm

end Examples.Studies.RecursiveMemo.UrnCollapse
