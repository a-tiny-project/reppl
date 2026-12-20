module

public import Examples.Studies.RecursiveMemo.Collapse
public import Examples.Studies.RecursiveMemo.Indices
public import Probability.Measure.Exchangeable.CopyUrn.Labels
public import RePPL.Ch.Meaning.Rewrite
public import Probability.Measure.Kernel.Pi.Residual.ListPrefix
public import RePPL.Ch.Carrier.Stock.List
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Surface.Notation

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnPath

open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Safe.FirstOrder Ch.Carrier.Space Ch.Carrier.Base
open Ch.Surface.Derived.ListLaw RePPL.Distributions.Functions.List
open Probability
open scoped Probability.Real.Grind

abbrev RealTy : Ty := .real .all
abbrev TableTy : Ty := .arrow .nat RealTy
abbrev Alpha : Ty := .real .positive
abbrev PathCtx : Ctx := [.list .nat, Alpha]
abbrev pathContext : FirstOrderContext PathCtx := .cons (.list .nat) (.cons (.real .positive) .nil)

def tableArguments : Substitution [Alpha] PathCtx :=
  (Assignment.cons (ch% α, _ ⊢ α : Val PathCtx Alpha) Assignment.nil).substitution

def tableCall : Code PathCtx .prob TableTy := ch% α, _ ⊢ Paper.urn α

def pathReturn : Val (TableTy :: PathCtx) (.list RealTy) := ch% keys, table ⊢ keys.map table

def path : Code PathCtx .prob (.list RealTy) :=
  ch% keys ⊢ do
    let table ← tableCall
    return keys.map table

theorem path_eq : path = .bind tableCall (.ret pathReturn) := rfl

theorem tableArguments_pure : ∀ {ty} (boundVar : Var [Alpha] ty), Pure (tableArguments boundVar) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => cases boundVar

theorem tableArguments_safe : ∀ {ty} (boundVar : Var [Alpha] ty),
    Safe (tableArguments boundVar) Measure.Set.univ :=
  fun boundVar => Safe.of_pure (tableArguments_pure boundVar) _

theorem tableCallMeaning : FirstOrderInterpretation pathContext
    (.memo .nat (.real .all)) tableCall :=
  Paper.urnMeaning.subst pathContext tableArguments tableArguments_safe

theorem pathMeaning : FirstOrderInterpretation pathContext (.list (.real .all)) path := by
  rw [path_eq]
  exact tableCallMeaning.bind (FirstOrderInterpretation.ret rfl)

theorem pathReturn_eval (α : Alpha.denote base) (keys : (Ty.list .nat).denote base)
    (draws : Nat → RealTy.denote base) :
    pathReturn.eval base rfl (draws, keys, α, ()) =
      denoteEncode base RealTy ((denoteDecode base .nat keys).map draws) := by
  have read := eval_mapValue base
    (show Pure (.var .head : Val (TableTy :: PathCtx) TableTy) from rfl)
    (show Pure (.var (.tail .head) : Val (TableTy :: PathCtx) (.list .nat)) from rfl)
    (draws, keys, α, ())
  simpa only [pathReturn, phrase_eval, Var.get] using! read

theorem pathReturn_measurable (α : Alpha.denote base) (keys : (Ty.list .nat).denote base) :
    Measure.MeasurableMap (Syntax.FirstOrder.memo .nat (.real .all)).space
      (Syntax.FirstOrder.list (.real .all)).space
      (fun draws => pathReturn.eval base rfl (draws, keys, α, ())) := by
  have same : (fun draws => pathReturn.eval base rfl (draws, keys, α, ())) =
      fun draws => denoteEncode base RealTy (Measure.Kernel.Residual.readKeys
        (denoteDecode base .nat keys) draws) := funext (pathReturn_eval α keys)
  rw [same]
  intro region measurable
  exact Measure.Kernel.Residual.readKeys_measurable (denoteDecode base .nat keys)
    (Syntax.FirstOrder.list_encode_measurable (.real .all) measurable)

theorem tableCall_kernel (α : Alpha.denote base) (keys : (Ty.list .nat).denote base) :
    tableCallMeaning.kernel (keys, α, ()) = Paper.urnMeaning.kernel (α, ()) := by
  erw [FirstOrderInterpretation.kernel_subst_apply tableCallMeaning Paper.urnMeaning
    tableArguments_pure tableArguments_safe]
  change Paper.urnMeaning.kernel (((.var (.tail .head) : Val PathCtx Alpha).eval base rfl (keys, α, ())), ()) = _
  simp only [phrase_eval, Var.get]

theorem path_kernel (α : Alpha.denote base) (keys : (Ty.list .nat).denote base) :
    pathMeaning.kernel (keys, α, ()) =
      (Paper.urnMeaning.kernel (α, ())).map
        (fun draws => denoteEncode base RealTy ((denoteDecode base .nat keys).map draws))
        (Measure.MeasurableMap.comp (Syntax.FirstOrder.list_encode_measurable (.real .all))
          (Measure.Kernel.Residual.readKeys_measurable _)) := by
  have read := FirstOrderInterpretation.kernel_bind_ret
    (Syntax.FirstOrder.memo .nat (.real .all)) rfl pathMeaning
    (FirstOrderInterpretation.ret (value := pathReturn) rfl) (keys, α, ())
    (pathReturn_measurable α keys)
  have sourceSame := FirstOrderInterpretation.kernel_congr
    (pathMeaning.source (a := Syntax.FirstOrder.memo .nat (.real .all))) tableCallMeaning rfl
  erw [sourceSame, tableCall_kernel] at read
  exact read.trans (Measure.Measure.map_congr_function _ _ _ (funext (pathReturn_eval α keys)))

abbrev OrderedCtx : Ctx := [.list RealTy, Alpha]
abbrev orderedContext : FirstOrderContext OrderedCtx :=
  .cons (.list (.real .all)) (.cons (.real .positive) .nil)

def orderedArguments : Substitution PathCtx OrderedCtx
  | _, .head => ch% shape ⊢ indicesFn shape
  | _, .tail .head => ch% α, _ ⊢ α

def orderedPath : Code OrderedCtx .prob (.list RealTy) := path.subst orderedArguments

theorem orderedArguments_pure : ∀ {ty} (boundVar : Var PathCtx ty),
    Pure (orderedArguments boundVar) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar

theorem orderedArguments_safe : ∀ {ty} (boundVar : Var PathCtx ty),
    Safe (orderedArguments boundVar) Measure.Set.univ :=
  fun boundVar => Safe.of_pure (orderedArguments_pure boundVar) _

theorem orderedMeaning : FirstOrderInterpretation orderedContext (.list (.real .all)) orderedPath :=
  pathMeaning.subst orderedContext orderedArguments orderedArguments_safe

theorem orderedArguments_eval (α : Alpha.denote base) (shape : (Ty.list RealTy).denote base) :
    orderedArguments.eval base orderedArguments_pure (shape, α, ()) =
      (denoteEncode base .nat (List.range (denoteDecode base RealTy shape).length), α, ()) := by
  change ((.app indicesFn (.var .head) : Val OrderedCtx (.list .nat)).eval base _
    (shape, α, ()), ((.var (.tail .head) : Val OrderedCtx Alpha).eval base _
      (shape, α, ()), ())) = _
  simp only [phrase_eval, Var.get]
  have decoded := indicesFn_eval (c := OrderedCtx) (α := RealTy) rfl (shape, α, ()) shape
  exact Prod.ext ((denoteEncode_decode base .nat _).symm.trans
    (congrArg (denoteEncode base .nat) decoded)) rfl

theorem ordered_kernel (α : Alpha.denote base) (shape : (Ty.list RealTy).denote base) :
    orderedMeaning.kernel (shape, α, ()) =
      (Paper.urnMeaning.kernel (α, ())).map
        (fun draws => denoteEncode base RealTy
          ((List.range (denoteDecode base RealTy shape).length).map draws))
        (Measure.MeasurableMap.comp (Syntax.FirstOrder.list_encode_measurable (.real .all))
          (Measure.Kernel.Residual.readKeys_measurable _)) := by
  erw [FirstOrderInterpretation.kernel_subst_apply orderedMeaning pathMeaning orderedArguments_pure
    orderedArguments_safe, orderedArguments_eval, path_kernel, denoteDecode_encode]

abbrev realSpace := (Syntax.FirstOrder.real .all).space

abbrev encodeTuple (n : Nat) : (Fin n → RealTy.denote base) → (Ty.list RealTy).denote base :=
  fun values => denoteEncode base RealTy (Measure.Exchangeable.toList values)

theorem encodeTuple_measurable (n : Nat) :
    Measure.MeasurableMap (Measure.Space.pi fun _ : Fin n => realSpace)
      (Syntax.FirstOrder.list (.real .all)).space (encodeTuple n) :=
  Measure.MeasurableMap.comp (Syntax.FirstOrder.list_encode_measurable (.real .all))
    (Measure.Exchangeable.toList_measurable realSpace n)

theorem tuple_range (n : Nat) (values : Nat → RealTy.denote base) :
    Measure.Exchangeable.toList (fun index : Fin n => values index.val) =
      (List.range n).map values := by
  apply List.ext_getElem
  · simp only [Measure.Exchangeable.toList, List.length_ofFn, List.length_map, List.length_range]
  · intro index left right
    simp only [Measure.Exchangeable.toList, List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem table_mixture (α : Alpha.denote base)
    {fresh : Measure.Measure (Measure.Space.pi fun _ : Nat => realSpace)}
    (product : Measure.Pi.IsProduct fresh fun _ => Paper.Collapse.baseMeaning.kernel ())
    (n : Nat) :
    (Paper.urnMeaning.kernel (α, ())).map (fun values (position : Fin n) => values position.val)
        (Measure.Space.pi_reindex (fun _ : Nat => realSpace) Fin.val) =
      ((Measure.Exchangeable.PitmanYor.pyUrn α.val 0).law
        (Measure.Exchangeable.PitmanYor.pySampled
          (Measure.Exchangeable.CopyUrn.zeroDiscountRegime (Paper.Collapse.concentration_positive α)))
        (Measure.Exchangeable.PitmanYor.pyUrn α.val 0).init n).bind
          (Measure.Exchangeable.CopyUrn.labelReadKernel fresh n) :=
  Measure.Exchangeable.CopyUrn.table_pyMixture (Paper.Collapse.concentration_positive α)
    (Paper.Collapse.urn_layered α) (Paper.Collapse.urnMeaning.kernel_isProbability _)
    Paper.Collapse.baseFinite Paper.Collapse.base_isProbability
    (Syntax.FirstOrder.standardBorel (.real .all))
    (fun key table => Measure.Exchangeable.CopyUrn.seed_copies
      (source := Measure.Space.discrete Unit) Paper.Collapse.natFloor_isFloor
      (Paper.Collapse.concentration_positive α) Paper.Collapse.baseFinite
      Paper.Collapse.base_isProbability key table () (Paper.Collapse.body_seeded α key table))
    product Fin.val (fun _ _ same => Fin.eq_of_val_eq same)

theorem ordered_mixture (α : Alpha.denote base) (shape : (Ty.list RealTy).denote base)
    {fresh : Measure.Measure (Measure.Space.pi fun _ : Nat => realSpace)}
    (product : Measure.Pi.IsProduct fresh fun _ => Paper.Collapse.baseMeaning.kernel ()) :
    orderedMeaning.kernel (shape, α, ()) =
      (((Measure.Exchangeable.PitmanYor.pyUrn α.val 0).law
        (Measure.Exchangeable.PitmanYor.pySampled
          (Measure.Exchangeable.CopyUrn.zeroDiscountRegime (Paper.Collapse.concentration_positive α)))
        (Measure.Exchangeable.PitmanYor.pyUrn α.val 0).init
        (denoteDecode base RealTy shape).length).bind
          (Measure.Exchangeable.CopyUrn.labelReadKernel fresh (denoteDecode base RealTy shape).length)).map
            (encodeTuple (denoteDecode base RealTy shape).length)
            (encodeTuple_measurable (denoteDecode base RealTy shape).length) := by
  rw [ordered_kernel, ← table_mixture α product]
  rw [Measure.Measure.map_comp]
  apply Measure.Measure.map_congr_function
  funext values
  exact congrArg (denoteEncode base RealTy) (tuple_range _ values).symm

end Examples.Studies.RecursiveMemo.UrnPath
