module
meta import Trust.Claim

public import RePPL.Distributions.Stick.Memo
public import RePPL.Ch.Meaning.Fold.Laws
public import Probability.Measure.Stick.Allocation
public import Probability.Measure.Configuration.Position
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Carrier.Stock.List
import RePPL.Ch.Meaning.FirstOrder.ProductRead

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.History

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel
open Probability.Real.Construction.Dedekind

abbrev historyNext (context : Ctx) :
    Code (.list .nat :: .arrow .nat (.real .positive) :: context) .prob .nat :=
  ch% (Memo.capturedSearch context).rename (fun {_} v => .tail v)

def historySnoc (context : Ctx) :
    Val (.nat :: .list .nat :: .arrow .nat (.real .positive) :: context) (.list .nat) :=
  FirstOrder.Fold.append (ch% sticks, history, atom ⊢ history) (ch% sticks, history, atom ⊢ [atom])

@[trust_claim] theorem historySnoc_safe (context : Ctx) :
    Safe (historySnoc context) Measure.Set.univ :=
  Fold.Laws.Fold.append_safe (Safe.var _) (Safe.listCons (Safe.var _) Safe.listNil)

@[trust_claim] theorem historySnoc_read (context : Ctx)
    (input : (environment
      (.nat :: .list .nat :: .arrow .nat (.real .positive) :: context)).Carrier) :
    FirstOrder.List.decode (meaning (historySnoc context) (historySnoc_safe context) input) =
      List.append (FirstOrder.List.decode input.2.1) [input.1] := by
  refine (congrArg FirstOrder.List.decode
      (Fold.Laws.Fold.append_apply (historySnoc_safe context) (Safe.var _)
        (Safe.listCons (Safe.var _) Safe.listNil) input)).trans
    ?_
  rw [FirstOrder.List.decode_encode, listCons_apply _ _ _ (Safe.var _) Safe.listNil,
    FirstOrder.List.decode_encode, var_apply, var_apply, listNil_apply,
    FirstOrder.List.decode_encode]
  rfl

def capturedHistory (context : Ctx) :
    Nat → Code (.arrow .nat (.real .positive) :: context) .prob (.list .nat)
  | 0 => ch% pure []
  | count + 1 =>
      ch% do
          let history ← capturedHistory context count
          let atom ← historyNext context
          return historySnoc context

@[trust_claim] theorem historyNext_safe (context : Ctx) :
    Safe (historyNext context) ((Memo.GoodCapturedSticks context).extend (.list .nat)) :=
  Safe.renameOn (Memo.capturedSearch context) (fun {_} v => .tail v) (fun point => point.property)
    (Memo.capturedSearch_safe context)

@[trust_claim] theorem capturedHistory_safe (context : Ctx) :
    ∀ count, Safe (capturedHistory context count) (Memo.GoodCapturedSticks context)
  | 0 => Safe.ret Safe.listNil
  | count + 1 =>
      bind_safe _ _ (capturedHistory_safe context count)
        (bind_safe _ _ (historyNext_safe context)
          (safe_restrict _ (fun _ _ => trivial) (Safe.ret (historySnoc_safe context))))

@[trust_claim] theorem historyNext_law (context : Ctx)
    (point : ((Memo.GoodCapturedSticks context).extend (.list .nat)).space.Carrier) :
    SFinite.ofProbability (meaningOn (historyNext context) _ (historyNext_safe context) point) =
      meaning Code.search Code.search_safe (point.val.2.1, ()) := by
  have read := rename_on (Memo.capturedSearch context) (fun {_} v => .tail v)
    (fun point => point.property) (Memo.capturedSearch_safe context) (historyNext_safe context)
    point
  exact (congrArg SFinite.ofProbability read).trans (Memo.capturedSearch_law _)

noncomputable def historyKernel (weights : Nat → Real.ENNReal) :
    Measure.Kernel (Measure.Space.discrete (List Nat)) (Measure.Space.discrete (List Nat)) where
  toFun := fun history =>
    Measure.Measure.sum fun atom =>
      Measure.Measure.smul (weights atom)
        (Measure.Measure.dirac (Measure.Space.discrete (List Nat)) (history ++ [atom]))
  measurable := fun _ => Measure.ENNRealMeasurable.from_discrete _

@[trust_claim] theorem historySum_bind (count : Nat)
    (term : List Nat → Measure.Measure (Measure.Space.discrete (List Nat)))
    (kernel : Measure.Kernel (Measure.Space.discrete (List Nat))
      (Measure.Space.discrete (List Nat))) :
    (Measure.Stick.historySum count term).bind kernel =
      Measure.Stick.historySum count (fun history => (term history).bind kernel) := by
  induction count generalizing term with
  | zero => rfl
  | succ count induction =>
      simp only [Measure.Stick.historySum, induction, Measure.Measure.bind_sum_left]

@[trust_claim] theorem smul_sum (factor : Real.ENNReal)
    (term : Nat → Measure.Measure (Measure.Space.discrete (List Nat))) :
    Measure.Measure.smul factor (Measure.Measure.sum term) =
      Measure.Measure.sum (fun atom => Measure.Measure.smul factor (term atom)) := by
  apply Measure.Measure.ext
  intro region measured
  simp only [Measure.Measure.smul_apply_measurable _ _ measured,
    Measure.Measure.sum_apply _ measured]
  exact (Real.ENNReal.tsum_mul_left factor _).symm

@[trust_claim] theorem allocationKernel_succ (table : Nat → Measure.Real.Carrier) (count : Nat) :
    Measure.Stick.allocationKernel Measure.Stick.unitBreak (count + 1) table =
      (Measure.Stick.allocationKernel Measure.Stick.unitBreak count table).bind
        (historyKernel (Measure.Stick.weight Measure.Stick.unitBreak table)) := by
  rw [show Measure.Stick.allocationKernel Measure.Stick.unitBreak count table =
      Measure.Stick.historySum count (fun history =>
        Measure.Measure.smul
          (Measure.Stick.drawMass (Measure.Stick.weight Measure.Stick.unitBreak table) history)
          (Measure.Measure.dirac _ history))
      from rfl,
    historySum_bind]
  change Measure.Stick.historySum count _ = Measure.Stick.historySum count _
  congr 1
  funext history
  rw [Measure.Measure.smul_bind, Measure.Measure.dirac_bind, historyKernel, smul_sum]
  congr 1
  funext atom
  dsimp only
  rw [Measure.Measure.smul_smul, Measure.Stick.drawMass_snoc]

@[trust_claim] theorem history_discrete_measurable :
    Measure.MeasurableMap (space (.list .nat)).toMeasurable (Measure.Space.discrete (List Nat))
      (FirstOrder.List.decode (element := .nat)) := by
  have same : (fun history =>
        Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat
          (toAtomic (Syntax.FirstOrder.list .nat) history)) =
      FirstOrder.List.decode (element := .nat) := by
    funext history
    rw [FirstOrderInterpretation.toAtomic_list_decode .nat history]
    exact List.map_id _
  rw [← same]
  intro region measured
  exact (toAtomic_measurable (Syntax.FirstOrder.list .nat))
    ((Syntax.FirstOrder.list_decode_measurable .nat)
      ((Measure.positions_map_measurable (Measure.Space.discrete (List Nat))
          (fun history => history))
        measured))

noncomputable def historyLaw (law : Probability.Law (space (.list .nat))) :
    Measure.Measure (Measure.Space.discrete (List Nat)) :=
  (SFinite.ofProbability law).val.map (FirstOrder.List.decode (element := .nat))
    history_discrete_measurable

@[trust_claim] theorem historyTail_safe (context : Ctx) :
    Safe (Code.bind (historyNext context) (.ret (historySnoc context)))
      ((Memo.GoodCapturedSticks context).extend (.list .nat)) :=
  bind_safe _ _ (historyNext_safe context)
    (safe_restrict _ (fun _ _ => trivial) (Safe.ret (historySnoc_safe context)))

noncomputable def historySnocAt (context : Ctx)
    (input : (environment (.list .nat :: .arrow .nat (.real .positive) :: context)).Carrier) :
    Hom (space .nat) (space (.list .nat)) :=
  Hom.comp (meaning (historySnoc context) (historySnoc_safe context))
    (Space.pair (Hom.identity _) (Hom.constant _ _ input))

@[trust_claim] theorem historyTail_measure (context : Ctx)
    (point : ((Memo.GoodCapturedSticks context).extend (.list .nat)).space.Carrier) :
    (SFinite.ofProbability (meaningOn (Code.bind (historyNext context) (.ret (historySnoc context)))
        _ (historyTail_safe context) point)).val =
      (historyKernel (Measure.Stick.weight Measure.Stick.unitBreak (Memo.tableRaw point.val.2.1))
          (FirstOrder.List.decode point.val.1)).map
        (FirstOrder.List.encode (element := .nat)) (Measure.MeasurableMap.from_discrete _ _) := by
  let bodySafe : Safe (Code.ret (historySnoc context))
      (((Memo.GoodCapturedSticks context).extend (.list .nat)).extend .nat) :=
    safe_restrict _ (fun _ _ => trivial) (Safe.ret (historySnoc_safe context))
  have kernel : SFinite.toKernel (Hom.comp (Laws.embed .prob (space (.list .nat)))
        (Hom.comp (meaningOn (Code.ret (historySnoc context)) _ bodySafe)
          (Hom.comp (((Memo.GoodCapturedSticks context).extend (.list .nat)).extendMap .nat)
            (Space.pair (Hom.identity _) (Hom.constant _ _ point))))) =
      Measure.Kernel.deterministic (historySnocAt context point.val)
        (historySnocAt context point.val).toMeasurable := by
    apply Measure.Kernel.ext
    intro atom
    change (SFinite.ofProbability (meaningOn (Code.ret (historySnoc context)) _ bodySafe
      ⟨(atom, point.val), point.property⟩)).val = _
    exact congrArg
      (fun law : Probability.Law (space (.list .nat)) => (SFinite.ofProbability law).val)
      ((meaningOn_eq_meaning (Code.ret (historySnoc context)) (Safe.ret (historySnoc_safe context))
          bodySafe _).trans
        (ret_everywhere_of _ (Safe.ret (historySnoc_safe context)) (historySnoc_safe context) _))
  have read := congrArg (fun law : SFinite.Law (space (.list .nat)) => law.val)
    (bind_embed (historyNext context) (.ret (historySnoc context)) (historyTail_safe context)
      (historyNext_safe context) bodySafe point)
  rw [SFinite.bind_val, kernel, Measure.Measure.bind_deterministic] at read
  change (SFinite.ofProbability (meaningOn
    (Code.bind (historyNext context) (.ret (historySnoc context))) _
    (historyTail_safe context) point)).val =
    (SFinite.ofProbability (meaningOn (historyNext context) _ (historyNext_safe context) point)).val.map
      (historySnocAt context point.val) (historySnocAt context point.val).toMeasurable at read
  rw [historyNext_law, Law.search_measure _ point.property.1] at read
  rw [read, Measure.Measure.map_sum]
  change Measure.Measure.sum _ = (Measure.Measure.sum _).map _ _
  erw [Measure.Measure.map_sum]
  congr 1
  funext atom
  erw [Measure.Measure.map_smul, Measure.Measure.map_dirac,
    Measure.Measure.map_smul, Measure.Measure.map_dirac]
  exact congrArg
    (fun history =>
      Measure.Measure.smul
        (Measure.Stick.weight Measure.Stick.unitBreak (Memo.tableRaw point.val.2.1) atom)
        (Measure.Measure.dirac _ history))
    ((FirstOrder.List.encode_decode _).symm.trans
      (congrArg FirstOrder.List.encode (historySnoc_read context (atom, point.val))))

@[trust_claim] theorem capturedHistory_measure (context : Ctx) :
    ∀ count (point : (Memo.GoodCapturedSticks context).space.Carrier),
      (SFinite.ofProbability (meaningOn (capturedHistory context count) _
          (capturedHistory_safe context count) point)).val =
        (Measure.Stick.allocationKernel Measure.Stick.unitBreak count
            (Memo.tableRaw point.val.1)).map
          (FirstOrder.List.encode (element := .nat)) (Measure.MeasurableMap.from_discrete _ _)
  | 0, point => by
      change (SFinite.ofProbability (meaningOn (Code.ret .listNil) _ _ point)).val = _
      have read := ret_apply (Val.listNil (context := .arrow .nat (.real .positive) :: context))
        (capturedHistory_safe context 0) point
      have nilRead := listNilOn_apply (context := .arrow .nat (.real .positive) :: context)
        (region := Memo.GoodCapturedSticks context) (capturedHistory_safe context 0).ret_value point
      rw [nilRead] at read
      rw [read]
      change Measure.Measure.dirac _ (FirstOrder.List.encode []) =
        (Measure.Measure.smul Real.ENNReal.one (Measure.Measure.dirac _ [])).map _ _
      rw [Measure.Measure.one_smul]
      erw [Measure.Measure.map_dirac]
  | count + 1, point => by
      have read := congrArg (fun law : SFinite.Law (space (.list .nat)) => law.val)
        (bind_embed (capturedHistory context count)
          (Code.bind (historyNext context) (.ret (historySnoc context)))
          (capturedHistory_safe context (count + 1)) (capturedHistory_safe context count)
          (historyTail_safe context) point)
      rw [SFinite.bind_val] at read
      change (SFinite.ofProbability (meaningOn (capturedHistory context (count + 1)) _
        (capturedHistory_safe context (count + 1)) point)).val =
        (SFinite.ofProbability (meaningOn (capturedHistory context count) _
          (capturedHistory_safe context count) point)).val.bind _ at read
      rw [capturedHistory_measure context count point] at read
      erw [Measure.Measure.bind_map] at read
      rw [read, allocationKernel_succ]
      erw [Measure.Measure.map_bind]
      apply congrArg (Measure.Measure.bind _)
      apply Measure.Kernel.ext
      intro history
      have tail :=
        historyTail_measure context ⟨(FirstOrder.List.encode history, point.val), point.property⟩
      rw [FirstOrder.List.decode_encode] at tail
      exact tail

@[trust_claim] theorem capturedHistory_law (context : Ctx) (count : Nat)
    (point : (Memo.GoodCapturedSticks context).space.Carrier) :
    historyLaw
        (meaningOn (capturedHistory context count) _ (capturedHistory_safe context count) point) =
      Measure.Stick.allocationKernel Measure.Stick.unitBreak count (Memo.tableRaw point.val.1) := by
  unfold historyLaw
  rw [capturedHistory_measure]
  erw [Measure.Measure.map_comp]
  have same : (fun history : List Nat =>
        FirstOrder.List.decode (FirstOrder.List.encode (element := .nat) history)) =
      fun history => history := funext fun history =>
    FirstOrder.List.decode_encode (element := .nat) history
  exact (Ch.Meaning.FirstOrder.ProductRead.map_congr_fun _ _ _ same).trans (Measure.Measure.map_id _)

@[trust_claim] theorem capturedHistory_singleton (context : Ctx) (count : Nat)
    (point : (Memo.GoodCapturedSticks context).space.Carrier) (history : List Nat) :
    historyLaw
        (meaningOn (capturedHistory context count) _ (capturedHistory_safe context count) point)
        (Measure.Set.singleton history) =
      if history.length = count then
        Measure.Stick.drawMass
          (Measure.Stick.weight Measure.Stick.unitBreak (Memo.tableRaw point.val.1)) history
      else Real.ENNReal.zero := by
  rw [capturedHistory_law, Measure.Stick.allocationKernel_apply]
  calc
    _ = Measure.Stick.overHistories count (fun raw =>
      if raw = history then
        Measure.Stick.drawMass
          (Measure.Stick.weight Measure.Stick.unitBreak (Memo.tableRaw point.val.1)) raw
      else Real.ENNReal.zero) := by
      apply Measure.Stick.overHistories_congr
      intro raw _
      by_cases same : raw = history <;>
        simp only [Measure.Set.singleton, same, ite_eq_left, ite_eq_right, not_false_eq_true]
    _ = _ := Measure.Stick.overHistories_singleton count history _

def pitmanYorHistory (context : Ctx) (count : Nat) :
    Code (Memo.ShapeContext context) .prob (.list .nat) :=
  ch% do
    let sticks ← Memo.pitmanYorTable context
    capturedHistory (Memo.ShapeContext context) count

@[trust_claim] theorem pitmanYorHistory_sourceSafe (context : Ctx)
    (theta discount : Measure.Real.Carrier) :
    Safe (Memo.pitmanYorTable context) (Memo.PitmanYorShapes context theta discount) :=
  safe_restrict _ (fun _ _ => trivial) (Memo.pitmanYorTable_safe context)

@[trust_claim] theorem pitmanYorHistory_support (context : Ctx)
    (theta discount : Measure.Real.Carrier) (discountNonnegative : le zero discount)
    (discountBelowOne : lt discount one) (thetaAdmissible : lt (neg discount) theta)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier) :
    SFinite.safe
      (Hom.comp (Laws.embed .prob (space (.arrow .nat (.real .positive))))
        (meaningOn (Memo.pitmanYorTable context) _
          (pitmanYorHistory_sourceSafe context theta discount)))
      ((Memo.PitmanYorShapes context theta discount).bindRegion
        (Memo.GoodCapturedSticks (Memo.ShapeContext context)))
      point := by
  change (SFinite.ofProbability (meaningOn (Memo.pitmanYorTable context) _
    (pitmanYorHistory_sourceSafe context theta discount) point)).val.AE _
  rw [meaningOn_eq_meaning _ (Memo.pitmanYorTable_safe context)]
  exact Memo.pitmanYorTable_ae_good theta discount discountNonnegative discountBelowOne
    thetaAdmissible point.val point.property

@[trust_claim] theorem pitmanYorHistory_safe (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (discountNonnegative : le zero discount)
    (discountBelowOne : lt discount one) (thetaAdmissible : lt (neg discount) theta) :
    Safe (pitmanYorHistory context count) (Memo.PitmanYorShapes context theta discount) :=
  bind_safe_on (Memo.pitmanYorTable context) (capturedHistory (Memo.ShapeContext context) count)
    (pitmanYorHistory_sourceSafe context theta discount)
    (Memo.GoodCapturedSticks (Memo.ShapeContext context))
    (Region.bindRegion_measurable _ (Memo.goodCapturedSticks_measurable _))
    (capturedHistory_safe _ count)
    (pitmanYorHistory_support context theta discount discountNonnegative discountBelowOne
      thetaAdmissible)

@[trust_claim] theorem pitmanYorHistory_law (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (discountNonnegative : le zero discount)
    (discountBelowOne : lt discount one) (thetaAdmissible : lt (neg discount) theta)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier) :
    historyLaw (meaningOn (pitmanYorHistory context count) _
        (pitmanYorHistory_safe context count theta discount discountNonnegative discountBelowOne
          thetaAdmissible)
        point) =
      Measure.Stick.allocation Measure.Stick.unitBreak
        ((SFinite.ofProbability (meaning (Memo.pitmanYorTable context)
            (Memo.pitmanYorTable_safe context) point.val)).val.map
          Memo.tableRaw Memo.tableRaw_measurable)
        count := by
  let measured :
      (Space.product (Memo.PitmanYorShapes context theta discount).space
            (space (.arrow .nat (.real .positive)))).toMeasurable.Measurable
          ((Memo.PitmanYorShapes context theta discount).bindRegion
            (Memo.GoodCapturedSticks (Memo.ShapeContext context))) :=
    Region.bindRegion_measurable (Memo.PitmanYorShapes context theta discount)
      (Memo.goodCapturedSticks_measurable (Memo.ShapeContext context))
  let body := Hom.comp (Laws.embed .prob (space (.list .nat)))
    (Hom.comp
      (meaningOn (capturedHistory (Memo.ShapeContext context) count) _
        (capturedHistory_safe _ count))
      ((Memo.PitmanYorShapes context theta discount).bindMap
        (Memo.GoodCapturedSticks (Memo.ShapeContext context))))
  have read := congrArg (fun law : SFinite.Law (space (.list .nat)) => law.val)
    (bind_glue (Memo.pitmanYorTable context) (capturedHistory (Memo.ShapeContext context) count)
      (pitmanYorHistory_safe context count theta discount discountNonnegative discountBelowOne
        thetaAdmissible)
      (pitmanYorHistory_sourceSafe context theta discount) measured (capturedHistory_safe _ count)
      (pitmanYorHistory_support context theta discount discountNonnegative discountBelowOne
        thetaAdmissible)
      point)
  rw [SFinite.glue_val] at read
  change (SFinite.ofProbability (meaningOn (pitmanYorHistory context count) _
    (pitmanYorHistory_safe context count theta discount discountNonnegative discountBelowOne
      thetaAdmissible) point)).val =
    (SFinite.ofProbability (meaningOn (Memo.pitmanYorTable context) _
      (pitmanYorHistory_sourceSafe context theta discount) point)).val.bind
        (SFinite.toKernel (Space.curry (SFinite.extendZero measured body) point)) at read
  rw [meaningOn_eq_meaning _ (Memo.pitmanYorTable_safe context)] at read
  unfold historyLaw
  rw [read]
  erw [Measure.Measure.map_bind]
  rw [Measure.Stick.allocation, Measure.Measure.bind_map]
  apply Measure.Measure.bind_congr_ae
  exact (Memo.pitmanYorTable_ae_good theta discount discountNonnegative discountBelowOne
      thetaAdmissible point.val point.property).mono
    fun table good => by
      change ((SFinite.extendZero measured body (point, table)).val.map
        (FirstOrder.List.decode (element := .nat)) history_discrete_measurable) = _
      rw [SFinite.extendZero_inside measured body (point, table) good]
      exact capturedHistory_law (Memo.ShapeContext context) count ⟨(table, point.val), good⟩

end RePPL.Distributions.Stick.History
