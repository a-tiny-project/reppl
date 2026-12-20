module
meta import Trust.Claim

public import RePPL.Distributions.Stick.JointSource
public import RePPL.Ch.Meaning.Reading.LawOn

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.JointAtomic

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Retry.Kernel RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Reading.LawOn RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Probability.Real.Construction.Dedekind

attribute [local instance] Classical.propDecidable
attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

variable {context : Ctx} {element : Ty}

noncomputable def jointFamily
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier) :
    Hom (Space.product (space (.arrow .nat element)) (space (.list .nat)))
      (SFinite.object (space (JointSource.View element))) :=
  Hom.comp (meaning (JointSource.localProject effect) (JointSource.localProject_safe effectSafe))
    (Space.pair (Space.second _ _) (Space.pair (Space.first _ _) (Hom.constant _ _ input)))

@[trust_claim] theorem joint_commuted (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (firstOrder : Syntax.FirstOrder element) (base : Code (Memo.ShapeContext context) .prob element)
    (effect : Code (element :: .nat :: JointSource.View element :: Memo.ShapeContext context) .sfin
      .unit)
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier) :
    meaningOn (JointSource.joint context count base effect) _
        (JointSource.joint_safe context count theta discount nonnegative below above firstOrder
          baseSafe effectSafe)
        point =
      SFinite.bind
        (SFinite.ofProbability (meaningOn (History.pitmanYorHistory context count) _
          (History.pitmanYorHistory_safe context count theta discount nonnegative below above)
          point))
        (SFinite.bindContext
          (Hom.constant _ _
            (SFinite.ofProbability
              (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) point.val)))
          (Hom.comp (jointFamily effect effectSafe point.val) (Space.swap _ _))) := by
  have read := bind_embed (Replay.memo base) (JointSource.historyProject context count effect)
    (JointSource.joint_safe context count theta discount nonnegative below above firstOrder baseSafe
      effectSafe)
    (safe_restrict _ (fun _ _ => trivial) (Replay.memo_safe firstOrder baseSafe))
    (JointSource.historyProject_safe context count theta discount nonnegative below above
      effectSafe)
    point
  change meaningOn (JointSource.joint context count base effect) _ _ point = _ at read
  rw [read, meaningOn_eq_meaning _ (Replay.memo_safe firstOrder baseSafe)]
  rw [← SFinite.bind_comm]
  apply SFinite.bind_congr rfl
  intro table
  rw [SFinite.bindContext_apply]
  exact JointSource.historyProject_apply context count theta discount nonnegative below above effect
    effectSafe point table

noncomputable def atomKernel
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (keys : List Nat) :
    Hom (space (.arrow .nat element)) (SFinite.object (space (JointSource.View element))) :=
  Hom.comp (meaning (JointSource.localProject effect) (JointSource.localProject_safe effectSafe))
    (Space.pair (Hom.constant _ _ (FirstOrder.List.encode (element := .nat) keys))
      (Space.pair (Hom.identity _) (Hom.constant _ _ input)))

noncomputable def atomicHistoryReading (firstOrder : Syntax.FirstOrder element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (prior : Probability.Law (space (.arrow .nat element))) :
    Measure.Kernel (Measure.Space.discrete (List Nat))
      (Syntax.FirstOrder.product (.list .nat) (.list firstOrder)).space where
  toFun := fun keys =>
    (lawMeasure .prob (.memo .nat firstOrder) prior).bind (readKernel (.memo .nat firstOrder)
      (.product (.list .nat) (.list firstOrder)) (atomKernel effect effectSafe input keys))
  measurable := fun _ => Measure.ENNRealMeasurable.from_discrete _

noncomputable def atomicHistoryKernel (firstOrder : Syntax.FirstOrder element)
    (base : Code context .prob element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (input : (environment context).Carrier) :
    Measure.Kernel (Measure.Space.discrete (List Nat))
      (Syntax.FirstOrder.product (.list .nat) (.list firstOrder)).space :=
  atomicHistoryReading firstOrder effect effectSafe input
    (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) input)

@[trust_claim] theorem ofAtomic_list_read (item : Syntax.FirstOrder element)
    (values : (Ty.list element).denote Carrier.Base.base) :
    ofAtomic (.list item) values =
      FirstOrder.List.encode
        ((Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element values).map
          (ofAtomic item)) := by
  have read := FirstOrderInterpretation.toAtomic_list_decode item (ofAtomic (.list item) values)
  rw [toAtomic_ofAtomic] at read
  rw [read, List.map_map]
  have same : (ofAtomic item ∘ toAtomic item) = id := funext (ofAtomic_toAtomic item)
  rw [same, List.map_id, FirstOrder.List.encode_decode]

@[trust_claim] theorem history_read (law : Probability.Law (space (.list .nat))) :
    History.historyLaw law =
      (lawMeasure .sfin (.list .nat) (SFinite.ofProbability law)).map
        (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat)
        (Measure.MeasurableMap.comp
          (Measure.positions_map_measurable (Measure.Space.discrete (List Nat)) id)
          (Syntax.FirstOrder.list_decode_measurable .nat)) := by
  rw [lawMeasure_eq .sfin]
  change History.historyLaw law = ((SFinite.ofProbability law).val.map _ _).map _ _
  erw [Measure.Measure.map_comp]
  apply Measure.Measure.map_congr_function
  funext history
  change FirstOrder.List.decode history = Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat (toAtomic (.list .nat) history)
  rw [FirstOrderInterpretation.toAtomic_list_decode]
  exact (List.map_id _).symm

@[trust_claim] theorem independent_read (firstOrder : Syntax.FirstOrder element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (atoms : Probability.Law (space (.arrow .nat element)))
    (histories : Probability.Law (space (.list .nat))) :
    lawMeasure .sfin (.product (.list .nat) (.list firstOrder))
        (SFinite.bind (SFinite.ofProbability histories)
          (SFinite.bindContext (Hom.constant _ _ (SFinite.ofProbability atoms))
            (Hom.comp (jointFamily effect effectSafe input) (Space.swap _ _)))) =
      (History.historyLaw histories).bind
        (atomicHistoryReading firstOrder effect effectSafe input atoms) := by
  rw [history_read]
  erw [Measure.Measure.bind_map]
  refine lawMeasure_bind_reading (.list .nat) (.product (.list .nat) (.list firstOrder)) _ _ _ ?_
  intro keys
  rw [SFinite.bindContext_apply]
  have keysRead : ofAtomic (.list .nat) keys =
      FirstOrder.List.encode (element := .nat)
        (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat keys) :=
    (ofAtomic_list_read .nat keys).trans (congrArg FirstOrder.List.encode (List.map_id _))
  rw [keysRead]
  have reading := lawMeasure_bind_reading (.memo .nat firstOrder)
    (.product (.list .nat) (.list firstOrder)) (SFinite.ofProbability atoms)
    (atomKernel effect effectSafe input
      (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat keys))
    (readKernel (.memo .nat firstOrder) (.product (.list .nat) (.list firstOrder))
      (atomKernel effect effectSafe input
        (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat keys)))
    (readKernel_apply _ _ _)
  erw [lawMeasure_embed .prob (.memo .nat firstOrder)] at reading
  exact reading.symm

@[trust_claim] theorem joint_read (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (firstOrder : Syntax.FirstOrder element) (base : Code (Memo.ShapeContext context) .prob element)
    (effect : Code (element :: .nat :: JointSource.View element :: Memo.ShapeContext context) .sfin
      .unit)
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier) :
    lawMeasure .sfin (.product (.list .nat) (.list firstOrder))
        (meaningOn (JointSource.joint context count base effect) _
          (JointSource.joint_safe context count theta discount nonnegative below above firstOrder
            baseSafe effectSafe)
          point) =
      (History.historyLaw (meaningOn (History.pitmanYorHistory context count) _
          (History.pitmanYorHistory_safe context count theta discount nonnegative below above)
          point)).bind
        (atomicHistoryKernel firstOrder base effect baseSafe effectSafe point.val) := by
  rw [joint_commuted context count theta discount nonnegative below above firstOrder base effect
      baseSafe effectSafe point]
  exact independent_read firstOrder effect effectSafe point.val _ _

noncomputable def atomicWeight (firstOrder : Syntax.FirstOrder element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (fallback : element.denote Carrier.Base.base) (seating : List Nat)
    (atoms : List (element.denote Carrier.Base.base)) : Real.ENNReal :=
  JointSource.canonicalWeight effect effectSafe input (ofAtomic firstOrder fallback)
    (FirstOrder.List.encode (element := .nat) seating,
      FirstOrder.List.encode (atoms.map (ofAtomic firstOrder)))

@[trust_claim] theorem view_ofAtomic (firstOrder : Syntax.FirstOrder element) (seating : List Nat)
    (atoms : List (element.denote Carrier.Base.base)) :
    ofAtomic (.product (.list .nat) (.list firstOrder))
        (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating,
          Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element atoms) =
      (FirstOrder.List.encode (element := .nat) seating,
        FirstOrder.List.encode (atoms.map (ofAtomic firstOrder))) := by
  change (ofAtomic (.list .nat) (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating),
    ofAtomic (.list firstOrder) (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element atoms)) = _
  rw [ofAtomic_list_read .nat, ofAtomic_list_read firstOrder,
    Surface.Derived.ListLaw.denoteDecode_encode, Surface.Derived.ListLaw.denoteDecode_encode]
  exact Prod.ext (congrArg FirstOrder.List.encode (List.map_id seating)) rfl

private theorem getD_measurable (firstOrder : Syntax.FirstOrder element)
    (fallback : element.denote Carrier.Base.base) (label : Nat) :
    Measure.MeasurableMap (Measure.Space.list firstOrder.space) firstOrder.space
      (fun atoms => atoms.getD label fallback) := by
  have equal : (fun atoms : List (element.denote Carrier.Base.base) => atoms.getD label fallback) =
      (fun atoms =>
        Sum.elim (fun _ : Unit => fallback) (fun value => value)
          (Measure.ListSpace.coordinate label atoms)) := by
    funext atoms
    induction atoms generalizing label with
    | nil => cases label <;> rfl
    | cons value values induction =>
        cases label with
        | zero => rfl
        | succ label => exact induction label
  rw [equal]
  intro region measured
  exact Measure.MeasurableMap.comp
    (Measure.MeasurableMap.sum_elim
      (Measure.MeasurableMap.constant (Measure.Space.discrete Unit) firstOrder.space fallback)
      (Measure.MeasurableMap.identity firstOrder.space))
    (Measure.ListSpace.coordinate_measurable firstOrder.space label) measured

private theorem getD_map {α β : Type} (function : α → β) (fallback : α) (atoms : List α)
    (label : Nat) :
    (atoms.map function).getD label (function fallback) = function (atoms.getD label fallback) := by
  induction atoms generalizing label with
  | nil => rfl
  | cons value values induction =>
      cases label with
      | zero => rfl
      | succ label => exact induction label

@[trust_claim] theorem atomicWeight_measurable (firstOrder : Syntax.FirstOrder element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (fallback : element.denote Carrier.Base.base) (seating : List Nat) :
    Measure.ENNRealMeasurable (Measure.Space.list firstOrder.space)
      (atomicWeight firstOrder effect effectSafe input fallback seating) := by
  have trace (labels : List Nat) (index : Nat) : Measure.ENNRealMeasurable
      (Measure.Space.list firstOrder.space) (fun atoms =>
        Replay.chronologicalWeight effect effectSafe
          ((FirstOrder.List.encode (element := .nat) seating,
              FirstOrder.List.encode (atoms.map (ofAtomic firstOrder))),
            input)
          index
          (Measure.Stick.replayAtoms labels (ofAtomic firstOrder fallback)
            (atoms.map (ofAtomic firstOrder)))) := by
    induction labels generalizing index with
    | nil => exact Measure.ENNRealMeasurable.constant _ _
    | cons label labels induction =>
        change Measure.ENNRealMeasurable (Measure.Space.list firstOrder.space) (fun atoms => Real.ENNReal.mul
          (Replay.weight effect effectSafe
            ((FirstOrder.List.encode (element := .nat) seating,
              FirstOrder.List.encode (atoms.map (ofAtomic firstOrder))), input) index
            ((atoms.map (ofAtomic firstOrder)).getD label (ofAtomic firstOrder fallback))) _)
        apply Measure.ENNRealMeasurable.mul ?_ (induction (index + 1))
        simp only [getD_map]
        let family : Hom (space (.product element (JointSource.View element)))
            (SFinite.object (space .unit)) :=
          Hom.comp (meaning effect effectSafe)
            (Space.pair (Space.first _ _)
              (Space.pair (Hom.constant _ _ index)
                (Space.pair (Space.second _ _) (Hom.constant _ _ input))))
        have measured := atomic_measurable
          (.product firstOrder (.product (.list .nat) (.list firstOrder)))
          (Hom.comp family
            (ofAtomic (.product firstOrder (.product (.list .nat) (.list firstOrder)))))
          (space .unit).toMeasurable.univ
        have measuredStep := Measure.ENNRealMeasurable.comp measured
          (Measure.Space.pair_measurable (getD_measurable firstOrder fallback label)
            (Measure.Space.pair_measurable
              (Measure.MeasurableMap.constant _ _
                (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating))
              (Syntax.FirstOrder.list_encode_measurable firstOrder)))
        change Measure.ENNRealMeasurable (Measure.Space.list firstOrder.space)
          (fun atoms => Replay.weight effect effectSafe
            (ofAtomic (.product (.list .nat) (.list firstOrder))
              (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating,
                Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element atoms), input) index
            (ofAtomic firstOrder (atoms.getD label fallback))) at measuredStep
        have same : (fun atoms : List (element.denote Carrier.Base.base) =>
              Replay.weight effect effectSafe
                (ofAtomic (.product (.list .nat) (.list firstOrder))
                    (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating,
                      Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element atoms),
                  input)
                index (ofAtomic firstOrder (atoms.getD label fallback))) =
            (fun atoms =>
              Replay.weight effect effectSafe
                ((FirstOrder.List.encode (element := .nat) seating,
                    FirstOrder.List.encode (atoms.map (ofAtomic firstOrder))),
                  input)
                index (ofAtomic firstOrder (atoms.getD label fallback))) := by
          funext atoms
          exact congrArg
            (fun view =>
              Replay.weight effect effectSafe (view, input) index
                (ofAtomic firstOrder (atoms.getD label fallback)))
            (view_ofAtomic firstOrder seating atoms)
        exact Eq.mp
          (congrArg (Measure.ENNRealMeasurable (Measure.Space.list firstOrder.space)) same)
          measuredStep
  unfold atomicWeight JointSource.canonicalWeight
  simp only [FirstOrder.List.decode_encode]
  exact trace seating 0

@[trust_claim] theorem atomKernel_read (firstOrder : Syntax.FirstOrder element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (fallback : element.denote Carrier.Base.base) (keys : List Nat)
    (table : Nat → element.denote Carrier.Base.base) :
    readKernel (.memo .nat firstOrder) (.product (.list .nat) (.list firstOrder))
        (atomKernel effect effectSafe input keys) table =
      Measure.Measure.smul
        (atomicWeight firstOrder effect effectSafe input fallback
          (Measure.Exchangeable.PitmanYor.canon keys)
          (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))
        (Measure.Measure.dirac (Syntax.FirstOrder.product (.list .nat) (.list firstOrder)).space
          (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat
              (Measure.Exchangeable.PitmanYor.canon keys),
            Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element
              (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))) := by
  rw [readKernel_apply]
  change lawMeasure .sfin (.product (.list .nat) (.list firstOrder))
    (meaning (JointSource.localProject effect) (JointSource.localProject_safe effectSafe)
      (FirstOrder.List.encode (element := .nat) keys, ofAtomic (.memo .nat firstOrder) table, input)) = _
  rw [JointSource.localProject_apply effect effectSafe input _ _ (ofAtomic firstOrder fallback),
    FirstOrder.List.decode_encode (element := .nat)]
  have view : (FirstOrder.List.encode (element := .nat) (Measure.Exchangeable.PitmanYor.canon keys),
        FirstOrder.List.encode (element := element)
          (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys)
            (ofAtomic (.memo .nat firstOrder) table))) =
      ofAtomic (.product (.list .nat) (.list firstOrder))
        (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat
            (Measure.Exchangeable.PitmanYor.canon keys),
          Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element
            (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table)) := by
    rw [view_ofAtomic]
    refine Prod.ext rfl (congrArg FirstOrder.List.encode ?_)
    change List.map (fun key => ofAtomic firstOrder (table key)) (Measure.Exchangeable.PitmanYor.firstUse keys) =
      List.map (ofAtomic firstOrder) (List.map table (Measure.Exchangeable.PitmanYor.firstUse keys))
    rw [List.map_map]
    rfl
  rw [view, lawMeasure_eq .sfin]
  change (SFinite.scale (space (JointSource.View element)) (_, SFinite.pure _ _)).val.map _ _ = _
  rw [SFinite.scale_val, SFinite.pure_val, Measure.Measure.map_smul, Measure.Measure.map_dirac,
    toAtomic_ofAtomic, view_ofAtomic]
  rfl

noncomputable def partitionRead
    (view : (Ty.list .nat).denote Carrier.Base.base × (Ty.list element).denote Carrier.Base.base) :
    List Nat × List (element.denote Carrier.Base.base) :=
  (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat view.1,
    Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element view.2)

@[trust_claim] theorem partitionRead_measurable (firstOrder : Syntax.FirstOrder element) :
    Measure.MeasurableMap (Syntax.FirstOrder.product (.list .nat) (.list firstOrder)).space
      (Measure.Space.product (Measure.Space.discrete (List Nat))
        (Measure.Space.list firstOrder.space))
      (partitionRead (element := element)) :=
  Measure.Space.pair_measurable
    (Measure.MeasurableMap.comp
      (Measure.positions_map_measurable (Measure.Space.discrete (List Nat)) id)
      (Measure.MeasurableMap.comp (Syntax.FirstOrder.list_decode_measurable .nat)
        (Measure.Space.first_measurable _ _)))
    (Measure.MeasurableMap.comp (Syntax.FirstOrder.list_decode_measurable firstOrder)
      (Measure.Space.second_measurable _ _))

@[trust_claim] theorem partitionRead_encode (seating : List Nat)
    (atoms : List (element.denote Carrier.Base.base)) :
    partitionRead (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating,
        Surface.Derived.ListLaw.denoteEncode Carrier.Base.base element atoms) = (seating, atoms) :=
  Prod.ext (Surface.Derived.ListLaw.denoteDecode_encode _ _ _)
    (Surface.Derived.ListLaw.denoteDecode_encode _ _ _)

@[trust_claim] theorem atomicHistoryKernel_raw (firstOrder : Syntax.FirstOrder element)
    (base : Code context .prob element)
    (effect : Code (element :: .nat :: JointSource.View element :: context) .sfin .unit)
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (input : (environment context).Carrier) (fallback : element.denote Carrier.Base.base) :
    (atomicHistoryKernel firstOrder base effect baseSafe effectSafe input).map partitionRead
        (partitionRead_measurable firstOrder) =
      Measure.Stick.rawHistoryAtoms
        (lawMeasure .prob (.memo .nat firstOrder)
          (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) input))
        (fun history =>
          atomicWeight firstOrder effect effectSafe input fallback
            (Measure.Exchangeable.PitmanYor.canon history)) := by
  apply Measure.Kernel.ext
  intro keys
  apply Measure.Measure.ext
  intro region measured
  have sourceMeasured := partitionRead_measurable firstOrder measured
  have addLabels : Measure.MeasurableMap (Measure.Space.list firstOrder.space)
      (Measure.Space.product (Measure.Space.discrete (List Nat))
        (Measure.Space.list firstOrder.space))
      (fun atoms => (Measure.Exchangeable.PitmanYor.canon keys, atoms)) :=
    Measure.Space.pair_measurable (Measure.MeasurableMap.constant _ _ _)
      (Measure.MeasurableMap.identity _)
  have rawMeasured : (Measure.Space.pi fun _ : Nat => firstOrder.space).Measurable (fun table =>
    region (Measure.Exchangeable.PitmanYor.canon keys,
      Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table)) :=
    (Measure.Space.pair_measurable (Measure.MeasurableMap.constant _ _ _)
        (Measure.Stick.readAtoms_measurable _))
      measured
  change ((lawMeasure .prob (.memo .nat firstOrder)
    (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) input)).bind
      (readKernel (.memo .nat firstOrder) (.product (.list .nat) (.list firstOrder))
        (atomKernel effect effectSafe input keys))).map partitionRead (partitionRead_measurable firstOrder) region = _
  rw [Measure.Measure.map_apply _ _ _ measured, Measure.Measure.bind_apply _ _ sourceMeasured]
  change _ = (((lawMeasure .prob (.memo .nat firstOrder)
    (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) input)).withDensity
      (fun table => atomicWeight firstOrder effect effectSafe input fallback
        (Measure.Exchangeable.PitmanYor.canon keys)
        (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))).map
          (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys))
          (Measure.Stick.readAtoms_measurable _)).map
            (fun atoms => (Measure.Exchangeable.PitmanYor.canon keys, atoms)) addLabels region
  rw [Measure.Measure.map_comp]
  erw [Measure.Measure.map_apply _ _ _ measured]
  erw [Measure.Measure.withDensity_apply _ _ rawMeasured]
  erw [← Measure.lintegral_indicator _ _ rawMeasured]
  apply Measure.lintegral_congr
  intro table
  rw [atomKernel_read firstOrder effect effectSafe input fallback keys table,
    Measure.Measure.smul_apply_measurable _ _ sourceMeasured,
    Measure.Measure.dirac_apply _ _ sourceMeasured]
  change Real.ENNReal.mul _ (if region (partitionRead _) then Real.ENNReal.one else Real.ENNReal.zero) =
    Measure.ennrealIndicator _ _ table
  rw [partitionRead_encode]
  by_cases inside : region (Measure.Exchangeable.PitmanYor.canon keys,
      Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table)
  · rw [ite_eq_left inside, Real.ENNReal.mul_one]
    exact (Measure.ennrealIndicator_of_mem (point := table)
      (region := fun table =>
        region (Measure.Exchangeable.PitmanYor.canon keys,
          Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))
      (function := fun table =>
        atomicWeight firstOrder effect effectSafe input fallback
          (Measure.Exchangeable.PitmanYor.canon keys)
          (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))
      inside).symm
  · rw [ite_eq_right inside, Real.ENNReal.mul_zero]
    exact (Measure.ennrealIndicator_of_not_mem (point := table)
      (region := fun table =>
        region (Measure.Exchangeable.PitmanYor.canon keys,
          Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))
      (function := fun table =>
        atomicWeight firstOrder effect effectSafe input fallback
          (Measure.Exchangeable.PitmanYor.canon keys)
          (Measure.Stick.readAtoms (Measure.Exchangeable.PitmanYor.firstUse keys) table))
      inside).symm

@[trust_claim] theorem joint_partition (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (firstOrder : Syntax.FirstOrder element) (base : Code (Memo.ShapeContext context) .prob element)
    (effect : Code (element :: .nat :: JointSource.View element :: Memo.ShapeContext context) .sfin
      .unit)
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier)
    (fallback : element.denote Carrier.Base.base) :
    (lawMeasure .sfin (.product (.list .nat) (.list firstOrder))
          (meaningOn (JointSource.joint context count base effect) _
            (JointSource.joint_safe context count theta discount nonnegative below above firstOrder
              baseSafe effectSafe)
            point)).map
        partitionRead (partitionRead_measurable firstOrder) =
      (Measure.Stick.pitmanYorPartition theta discount count).bind (Measure.Stick.partitionAtoms
        (lawMeasure .prob (.memo .nat firstOrder)
          (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) point.val))
        (atomicWeight firstOrder effect effectSafe point.val fallback)) := by
  rw [joint_read context count theta discount nonnegative below above firstOrder base effect
      baseSafe effectSafe point,
    Measure.Measure.map_bind,
    atomicHistoryKernel_raw firstOrder base effect baseSafe effectSafe point.val fallback,
    History.pitmanYorHistory_law context count theta discount nonnegative below above point]
  exact Measure.Stick.allocation_pitmanYor_atoms_scored
    (Memo.memoBeta_pitmanYor_product (Memo.firstParameter context) (Memo.secondParameter context)
      (Memo.firstParameter_safe context) (Memo.secondParameter_safe context) point.val theta
      discount
      (fun i =>
        (congrArg Subtype.val (Memo.firstParameter_read point.val i)).trans point.property.1)
      (fun i =>
        (congrArg Subtype.val (Memo.secondParameter_read point.val i)).trans (point.property.2 i)))
    (by simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq] using nonnegative)
    (by simpa only [Probability.Real.Grind.one_eq, Probability.Real.Grind.lt_eq] using below) above
    (Replay.memo_product firstOrder base baseSafe point.val) count
    (atomicWeight_measurable firstOrder effect effectSafe point.val fallback)

end RePPL.Distributions.Stick.JointAtomic
