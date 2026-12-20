module

public import Examples.Studies.RecursiveMemo.NormalRows
public import Probability.Measure.Kernel.FoldList.Map

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.GaussianLift

open Probability Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Gaussian
open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Carrier.Stock.Real

abbrev RealTy : Ty := .real .all

abbrev refined : Space (RealTy.denote base) := (Syntax.FirstOrder.real .all).space

private theorem listMap_measurable {α β : Type} {source : Space α} {target : Space β}
    {function : α → β} (measured : MeasurableMap source target function) :
    MeasurableMap (Space.list source) (Space.list target) (List.map function) := by
  have folded : MeasurableMap (Space.product (Space.list source) (Space.discrete Unit))
      (Space.list target)
      (fun input => input.1.foldr (fun head rest => function head :: rest) []) :=
    ListSpace.fold_measurable (initial := fun _ => ([] : List β))
      (step := fun input => function input.1 :: input.2.1)
      (MeasurableMap.constant _ _ [])
      (MeasurableMap.comp (ListSpace.cons_measurable target)
        (Space.pair_measurable (MeasurableMap.comp measured (Space.first_measurable _ _))
          (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))))
  have composed : MeasurableMap (Space.list source) (Space.list target)
      (fun values => values.foldr (fun head rest => function head :: rest) []) :=
    MeasurableMap.comp folded
    (Space.pair_measurable (MeasurableMap.identity (Space.list source))
      (MeasurableMap.constant _ (Space.discrete Unit) ()))
  have equal : List.map function =
      (fun values => values.foldr (fun head rest => function head :: rest) []) :=
    funext fun _ => List.map_eq_foldr
  rw [equal]
  exact fun {set} => composed (set := set)

def lift (values : List Carrier) : List (RealTy.denote base) := values.map realLift

def read (values : List (RealTy.denote base)) : List Carrier := values.map Subtype.val

theorem lift_measurable : MeasurableMap (Space.list borel) (Space.list refined) lift :=
  listMap_measurable realLift_measurable

theorem read_measurable : MeasurableMap (Space.list refined) (Space.list borel) read :=
  listMap_measurable realEquivalence.forward_measurable

theorem read_lift (values : List Carrier) : read (lift values) = values := by
  simp only [read, lift, List.map_map]
  exact List.map_id values

theorem lift_read (values : List (RealTy.denote base)) : lift (read values) = values := by
  simp only [read, lift, List.map_map]
  exact List.map_id values

def appendKernel (row : Row) : Kernel (Space.list refined) (Space.list refined) :=
  (row.appendKernel.precomp read read_measurable).map lift lift_measurable

theorem appendKernel_apply (row : Row) (values : List (RealTy.denote base)) :
    appendKernel row values = (row.appendKernel (read values)).map lift lift_measurable :=
  rfl

theorem appendKernel_lift (row : Row) (values : List Carrier) :
    appendKernel row (lift values) = (row.appendKernel values).map lift lift_measurable := by
  rw [appendKernel_apply, read_lift]

theorem foldList_bind {α : Type} (row : α → Row) (indices : List α)
    (start : Measure (Space.list borel)) :
    (start.map lift lift_measurable).bind (Kernel.foldList (fun index => appendKernel (row index)) indices) =
      (start.bind (Kernel.foldList (fun index => (row index).appendKernel) indices)).map lift lift_measurable :=
  (Kernel.foldList_map (fun index => (row index).appendKernel)
    (fun index => appendKernel (row index)) lift lift_measurable
    (fun index values => (appendKernel_lift (row index) values).symm) indices start).symm

theorem foldList_apply {α : Type} (row : α → Row) (indices : List α)
    (values : List Carrier) :
    Kernel.foldList (fun index => appendKernel (row index)) indices (lift values) =
      (Kernel.foldList (fun index => (row index).appendKernel) indices values).map lift lift_measurable := by
  have transported := foldList_bind row indices (Measure.dirac (Space.list borel) values)
  rw [Measure.map_dirac, Measure.dirac_bind, Measure.dirac_bind] at transported
  exact transported

theorem foldList_read {α : Type} (row : α → Row) (indices : List α)
    (values : List (RealTy.denote base)) :
    Kernel.foldList (fun index => appendKernel (row index)) indices values =
      (Kernel.foldList (fun index => (row index).appendKernel) indices (read values)).map lift lift_measurable := by
  have transported := foldList_apply row indices (read values)
  rw [lift_read] at transported
  exact transported

theorem normal_fold (slope variance : Carrier) (count : Nat) :
    Kernel.foldList (fun index => appendKernel (NormalRows.row slope variance index))
        (List.range count) [] =
      (restKernel (NormalRows.rows slope variance count) []).map lift lift_measurable := by
  rw [NormalRows.restKernel_rows]
  exact foldList_apply (NormalRows.row slope variance) (List.range count) []

theorem normal_network (slope variance : Carrier) (positive : lt zero variance) (count : Nat) :
    Kernel.foldList (fun index => appendKernel (NormalRows.row slope variance index))
        (List.range count) [] =
      (NormalRows.network slope variance positive count).law.map lift lift_measurable := by
  rw [normal_fold, Network.law, foldl_appendLaw, Measure.dirac_bind]
  rfl

end Examples.Studies.RecursiveMemo.GaussianLift
