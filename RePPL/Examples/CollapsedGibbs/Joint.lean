import RePPL.Examples.CollapsedGibbs.Urn
import RePPL.Examples.CollapsedGibbs.Target
import RePPL.Examples.CollapsedGibbs.Church

set_option autoImplicit false

/-! # The collapsed posterior as a program

The urn over every item, reweighted by the masses at the assignment's distinct
keys, is the memo block collapsed after the urn (`MemoBlock.collapsed`).
Reading the seating its slots spell gives `collapsedSeating`, a program over
label lists. At `θ = 1`, `d = 1/2`, while the horizon has a lane for every
item, its law is the collapsed posterior over the canonical partitions
(`collapsedSeating_law`): the urn's seating carries each partition's
probability (`seating_sum`), and the reweighting carries its collapsed
likelihood.

The scan keeps that law (`scan_keeps`). On the joint law of the urn and the
table of means, reading the seating, scanning it, and drawing the table from
the posteriors at the keys of the assignment the scanned seating fills keeps
the joint law (`joint_scan_invariant`). The joint law is the collapsed
assignment followed by those posterior draws (`MemoBlock.memo_joint_reconstruct`),
and the table drawn before the scan is not read.
-/

namespace RePPL.Examples.CollapsedGibbs

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Examples.PitmanYor
open RePPL.Examples.CollapsedFilter (urnUpTo urnUpTo_interpretable keysOf_apply keysOf_interpretable)
open Problib Problib.Real Problib.Measure Problib.Probability
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind

noncomputable section

/-! ### The seating's partitions -/

/-- A table with one row per listed list. -/
def listed (points : List (List Nat)) (weight : List Nat → NNRat) : FiniteMeasure (List Nat) :=
  points.foldr (fun point rest => FiniteMeasure.scale (weight point) (FiniteMeasure.dirac point) + rest) 0

theorem listed_mass (weight : List Nat → NNRat) (point : List Nat) :
    ∀ {points : List (List Nat)}, points.Nodup →
      (listed points weight).mass point = if point ∈ points then weight point else 0
  | [], _ => rfl
  | first :: rest, distinct => by
      have rest_mass := listed_mass weight point (List.nodup_cons.mp distinct).2
      change (FiniteMeasure.scale (weight first) (FiniteMeasure.dirac first) + listed rest weight).mass point = _
      rw [FiniteMeasure.mass_add, FiniteMeasure.mass_scale, FiniteMeasure.mass_dirac, rest_mass]
      by_cases same : first = point
      · subst same
        rw [ite_eq_left rfl, ite_eq_right (List.nodup_cons.mp distinct).1, ite_eq_left (List.mem_cons_self ..)]
        exact NNRat.ext (by simp)
      · rw [ite_eq_right same]
        by_cases member : point ∈ rest
        · rw [ite_eq_left member, ite_eq_left (List.mem_cons_of_mem _ member)]
          exact NNRat.ext (by simp)
        · rw [ite_eq_right member, ite_eq_right fun inside =>
            (List.mem_cons.mp inside).elim (fun equal => same equal.symm) member]
          exact NNRat.ext (by simp)

theorem listed_toMeasure (weight : List Nat → NNRat) (space : Space (List Nat)) :
    ∀ points : List (List Nat), (listed points weight).toMeasure space =
      Measure.listSum (points.map fun point => Measure.smul (weight point).toENNReal (Measure.dirac space point))
  | [] => rfl
  | first :: rest => by
      change (FiniteMeasure.scale (weight first) (FiniteMeasure.dirac first) + listed rest weight).toMeasure space = _
      rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_scale, FiniteMeasure.toMeasure_dirac,
        listed_toMeasure weight space rest]
      rfl

/-- The categorical seating's law is each canonical partition's Pitman–Yor
probability at `θ = 1`, `d = 1/2`, while the horizon has a lane for every item. -/
theorem seating_sum (horizon count : Nat) (capacity : count ≤ horizon) :
    lawMeasure .prob (.list .nat) (interpret (categoricalSeating horizon count)
      (seating_interpretable horizon count) ()) =
    Measure.listSum ((partitions count).map fun z =>
      Measure.smul (ENNReal.ofReal (eppf 1 (1 / 2) z)) (Measure.dirac (Semantics.FirstOrder.list .nat).space z)) := by
  have same : ∀ point, (seatingTable horizon count).mass point =
      (listed (partitions count) (seatingTable horizon count).mass).mass point := fun point => by
    rw [listed_mass _ _ (partitions_nodup count)]
    by_cases member : point ∈ partitions count
    · rw [ite_eq_left member]
    · rw [ite_eq_right member]
      exact Classical.byContradiction fun nonzero =>
        member (mem_partitions.mpr (seatingTable_support capacity point nonzero))
  rw [seating_lawMeasure, seatingTable_measure,
    FiniteMeasure.toMeasure_eq_of_equivalent _ (FiniteMeasure.Equivalent.of_mass same), listed_toMeasure]
  refine congrArg Measure.listSum (List.map_congr_left fun z member => congrArg (Measure.smul · _) ?_)
  rw [← (seatingTable_mass capacity z).trans (ite_eq_left (mem_partitions.mp member))]
  show ENNReal.finite _ = ENNReal.finite (NNReal.ofReal _)
  rw [NNReal.ofReal_ofRat_of_nonnegative ((seatingTable horizon count).mass z).nonnegative]

/-! ### The collapsed seating -/

variable (horizon : Nat) {n : Nat} {context : Ctx} {result : Ty} (c : KeyCertificate context (n + 1) result)

/-- The urn over every item, reweighted by the masses at the assignment's
distinct keys, read as the seating the slots spell. -/
def collapsedSeating : Code context .sfin (.list .nat) :=
  Phrase.bind (left := .sfin) (right := .sfin)
    (MemoBlock.collapsed (urnUpTo (PitmanYor.choose horizon) (n + 1)) c.mass)
    (.lift (.ret (CollapsedFilter.seatingOf (.var .head) (n + 1))))

theorem collapsedSeating_interpretable : Interpretable (collapsedSeating horizon c) :=
  ⟨⟨urnUpTo_interpretable (PitmanYor.choose_interpretable horizon) (n + 1),
    MemoBlock.collapsedBlock_interpretable c.massI⟩, keysOf_interpretable (by trivial) _⟩

/-- The collapsed seating binds the categorical seating against the collapsed
weight of the slots it fills, at the seating itself. -/
theorem collapsedSeating_bind (outer : (environment context).Carrier) :
    ∃ kernel : QuasiBorel.Hom (space (.list .nat)) (QuasiBorel.SFinite.object (space (.list .nat))),
      Laws.embed .sfin _ (interpret (collapsedSeating horizon c) (collapsedSeating_interpretable horizon c) outer) =
          QuasiBorel.SFinite.bind (seating horizon (n + 1)) kernel ∧
        ∀ z : List Nat, z.length = n + 1 → kernel z = QuasiBorel.SFinite.scale _
          (ENNReal.finite (interpret (MemoBlock.collapsedWeight c.mass) (MemoBlock.collapsedWeight_interpretable c.massI)
            (slots n z, outer)), QuasiBorel.SFinite.pure _ z) := by
  have I := collapsedSeating_interpretable horizon c
  have readI : Interpretable (Phrase.lift (Phrase.ret
      (CollapsedFilter.seatingOf (.var .head) (n + 1) : Val (Assignment (n + 1) :: context) (.list .nat)))) :=
    keysOf_interpretable (by trivial) _
  let block : QuasiBorel.Hom (space (Assignment (n + 1))) (QuasiBorel.SFinite.object (space (Assignment (n + 1)))) :=
    QuasiBorel.Hom.comp (Laws.embed .sfin _) (QuasiBorel.Hom.comp (interpret (MemoBlock.collapsedBlock c.mass)
      (MemoBlock.collapsedBlock_interpretable c.massI))
        (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))
  let read : QuasiBorel.Hom (space (Assignment (n + 1))) (QuasiBorel.SFinite.object (space (.list .nat))) :=
    QuasiBorel.Hom.comp (Laws.embed .sfin _) (QuasiBorel.Hom.comp (interpret _ readI)
      (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))
  refine ⟨QuasiBorel.Hom.comp (QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend read) block) (slots n), ?_,
    fun z length => ?_⟩
  · rw [show Laws.embed .sfin _ (interpret (collapsedSeating horizon c) I outer) = _
      from interpret_bind_embed (left := .sfin) (right := .sfin) _ _ I outer,
      show Laws.embed .sfin _ (interpret (MemoBlock.collapsed (urnUpTo (PitmanYor.choose horizon) (n + 1)) c.mass)
        I.1 outer) = _ from interpret_bind_embed (left := .sfin) (right := .sfin) _ _ I.1 outer,
      QuasiBorel.SFinite.bind_assoc, urn_seating horizon n outer (n + 1) (Nat.le_refl _),
      QuasiBorel.SFinite.bind_map]
  · show QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret (MemoBlock.collapsedBlock c.mass)
        (MemoBlock.collapsedBlock_interpretable c.massI) (slots n z, outer)))
        (QuasiBorel.Hom.comp (Laws.embed .sfin _) (QuasiBorel.Hom.comp (interpret _ readI)
          (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))) = _
    rw [MemoBlock.collapsedBlock_law c.massI, ← QuasiBorel.SFinite.scale_bind, QuasiBorel.SFinite.pure_bind]
    refine congrArg (fun law => QuasiBorel.SFinite.scale _ (_, law)) ?_
    show Laws.embed .sfin _ (interpret _ readI (slots n z, outer)) = _
    rw [interpret_lift_ret]
    refine congrArg (QuasiBorel.SFinite.pure _) ((keysOf_apply (by trivial) _ _ _).trans ?_)
    exact slots_spell n z length (Nat.le_refl _)

/-- A label list read on the first-order carrier is itself. -/
theorem ofAtomic_list (z : List Nat) : ofAtomic (Semantics.FirstOrder.list .nat) z = z :=
  List.map_id' z

theorem toAtomic_list (z : List Nat) : toAtomic (Semantics.FirstOrder.list .nat) z = z :=
  List.map_id' z

/-- The collapsed weight of the slots a list fills is the list's collapsed
likelihood. -/
theorem collapsedWeight_slots (outer : (environment context).Carrier) (z : List Nat) :
    ENNReal.finite (interpret (MemoBlock.collapsedWeight c.mass) (MemoBlock.collapsedWeight_interpretable c.massI)
      (slots n z, outer)) = c.likelihood outer (labelsOf z) := by
  have filled : slots n z = assignmentOf (labelsOf z) := QuasiBorel.Hom.ext fun index => slots_apply n z index
  rw [MemoBlock.finite_collapsedWeight c.massI (slots n z) outer (labelsOf z) fun item => slots_apply n z (item, ()),
    filled]
  rfl

/-- At `θ = 1`, `d = 1/2`, while the horizon has a lane for every item, the
collapsed seating's law is the collapsed posterior over the canonical
partitions. -/
@[trust_claim] theorem collapsedSeating_law (capacity : n + 1 ≤ horizon) (outer : (environment context).Carrier) :
    lawMeasure .sfin (.list .nat) (interpret (collapsedSeating horizon c) (collapsedSeating_interpretable horizon c)
      outer) = target c outer 1 (1 / 2) := by
  obtain ⟨kernel, law, each⟩ := collapsedSeating_bind horizon c outer
  apply Measure.ext
  intro set measurable
  have preimage : (space (.list .nat)).toMeasurable.Measurable
      (Set.preimage (toAtomic (Semantics.FirstOrder.list .nat)) set) := toAtomic_measurable _ measurable
  rw [lawMeasure_eq .sfin]
  refine (Measure.map_apply _ _ _ measurable).trans ?_
  change (Laws.embed .sfin _ (interpret (collapsedSeating horizon c) (collapsedSeating_interpretable horizon c)
    outer)).val (Set.preimage (toAtomic (Semantics.FirstOrder.list .nat)) set) = _
  rw [law, QuasiBorel.SFinite.bind_val, Measure.bind_apply _ _ (by exact preimage)]
  change lintegral (Laws.embed .prob _ (interpret (categoricalSeating horizon (n + 1))
    (seating_interpretable horizon (n + 1)) ())).val (fun value => (kernel value).val _) = _
  rw [lintegral_embed (Semantics.FirstOrder.list .nat) _ kernel (by exact preimage), seating_sum horizon (n + 1) capacity,
    lintegral_listSum]
  unfold target
  rw [Measure.listSum_apply _ measurable, List.map_map, List.map_map]
  refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun z member => ?_)
  have singleton : (Semantics.FirstOrder.list .nat).space.Measurable (Set.singleton z) :=
    positions_map_measurable (Space.discrete (List Nat)) id (set := Set.singleton z) trivial
  have kept : Set.preimage (toAtomic (Semantics.FirstOrder.list .nat)) set z = set z :=
    congrArg set (toAtomic_list z)
  show lintegral (Measure.smul _ (Measure.dirac _ z)) _ = Measure.smul _ (Measure.dirac _ z) set
  rw [lintegral_smul_measure, lintegral_dirac_of_measurable_singleton _ _ _ singleton,
    Measure.smul_apply_measurable _ _ measurable, Measure.dirac_apply _ _ measurable, ofAtomic_list,
    each z (mem_partitions.mp member).2, QuasiBorel.SFinite.scale_val,
    Measure.smul_apply_measurable _ _ (by exact preimage)]
  have point : ∀ value : (space (.list .nat)).Carrier, (QuasiBorel.SFinite.pure (space (.list .nat)) value).val
      (Set.preimage (toAtomic (Semantics.FirstOrder.list .nat)) set) =
        @ite _ (Set.preimage (toAtomic (Semantics.FirstOrder.list .nat)) set value) (Classical.propDecidable _)
          ENNReal.one ENNReal.zero := fun value => by
    rw [QuasiBorel.SFinite.pure_val, Measure.dirac_apply _ _ (by exact preimage)]
  refine (congrArg (fun mass => ENNReal.mul _ (ENNReal.mul _ mass)) ((point z).trans
    (congrArg (fun holds => @ite _ holds (Classical.propDecidable holds) ENNReal.one ENNReal.zero) kept))).trans ?_
  refine (congrArg (fun mass => ENNReal.mul _ (ENNReal.mul mass _)) (collapsedWeight_slots c outer z)).trans ?_
  exact (ENNReal.mul_assoc _ _ _).symm

/-! ### Appendix D's parameters -/

theorem appendix_one : selection.ofRat 1 = (1 : selection.Carrier) := rfl

theorem appendix_half : selection.ofRat (1 / 2) = (1 / 2 : selection.Carrier) := by
  rw [ofRat_div]
  rfl

/-- `θ = 1`, `d = 1/2` is in the infinite-block regime. -/
theorem appendix_regime :
    0 ≤ selection.ofRat (1 / 2) ∧ selection.ofRat (1 / 2) < 1 ∧ -selection.ofRat (1 / 2) < selection.ofRat 1 := by
  refine ⟨(ofRat_le_iff 0 (1 / 2)).mpr (by decide +kernel), (ofRat_lt_iff (1 / 2) 1).mpr (by decide +kernel), ?_⟩
  rw [show -selection.ofRat (1 / 2) = selection.ofRat (-(1 / 2)) from (ofRat_neg (1 / 2)).symm]
  exact (ofRat_lt_iff _ _).mpr (by decide +kernel)

/-! ### The scan on the joint law -/

/-- A bind read on the carriers is the law's measure bound against the kernel's
measures. -/
theorem lawMeasure_bind {τ σ : Ty} (o : Semantics.FirstOrder τ) (o' : Semantics.FirstOrder σ)
    (law : (laws .sfin (space τ)).Carrier)
    (kernel : QuasiBorel.Hom (space τ) (QuasiBorel.SFinite.object (space σ)))
    (reading : Kernel o.space o'.space)
    (each : ∀ value, reading value = lawMeasure .sfin o' (kernel (ofAtomic o value))) :
    lawMeasure .sfin o' (QuasiBorel.SFinite.bind law kernel) = (lawMeasure .sfin o law).bind reading := by
  apply Measure.ext
  intro set measurable
  have preimage : (space σ).toMeasurable.Measurable (Set.preimage (toAtomic o') set) :=
    toAtomic_measurable _ measurable
  rw [lawMeasure_eq .sfin]
  refine (Measure.map_apply _ _ _ measurable).trans ?_
  change (QuasiBorel.SFinite.bind law kernel).val (Set.preimage (toAtomic o') set) = _
  rw [QuasiBorel.SFinite.bind_val, Measure.bind_apply _ _ (by exact preimage), Measure.bind_apply _ _ measurable]
  change lintegral (Laws.embed .sfin _ law).val (fun value => (kernel value).val _) = _
  rw [lintegral_embed o law kernel (by exact preimage)]
  refine lintegral_congr _ fun value => ?_
  rw [each, lawMeasure_eq .sfin]
  exact (Measure.map_apply _ _ _ measurable).symm

theorem readI : Interpretable (Phrase.lift (Phrase.ret
    (CollapsedFilter.seatingOf (.var .head) (n + 1) : Val (Assignment (n + 1) :: context) (.list .nat)))) :=
  keysOf_interpretable (by trivial) _

/-- Read the seating an assignment's slots spell. -/
def readKernel (outer : (environment context).Carrier) :
    QuasiBorel.Hom (space (Assignment (n + 1))) (QuasiBorel.SFinite.object (space (.list .nat))) :=
  QuasiBorel.Hom.comp (Laws.embed .sfin _) (QuasiBorel.Hom.comp (interpret _ readI)
    (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))

/-- The scan at a seating. -/
def scanKernel (outer : (environment context).Carrier)
    (scanI : Interpretable (Church.scanCode (context := context) n 1 (1 / 2) c.mass (List.finRange (n + 1)))) :
    QuasiBorel.Hom (space (.list .nat)) (QuasiBorel.SFinite.object (space (.list .nat))) :=
  QuasiBorel.Hom.comp (Laws.embed .prob _) (QuasiBorel.Hom.comp (interpret _ scanI)
    (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))

/-- Draw the table of posteriors at an assignment's keys. -/
def redraw (outer : (environment context).Carrier) : QuasiBorel.Hom (space (Assignment (n + 1)))
    (QuasiBorel.SFinite.object (space (.product (Assignment (n + 1)) (.tensor [n + 1] result)))) :=
  QuasiBorel.Hom.comp (Laws.embed .prob _) (QuasiBorel.Hom.comp
    (interpret (MemoBlock.reconstructBlock c.posterior) (MemoBlock.reconstructBlock_interpretable c.ready c.posteriorI))
    (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))

/-- Read the seating, scan it, and draw the table of posteriors at the
assignment the scanned seating fills. -/
def scanMove (outer : (environment context).Carrier)
    (scanI : Interpretable (Church.scanCode (context := context) n 1 (1 / 2) c.mass (List.finRange (n + 1)))) :
    QuasiBorel.Hom (space (Assignment (n + 1)))
      (QuasiBorel.SFinite.object (space (.product (Assignment (n + 1)) (.tensor [n + 1] result)))) :=
  QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend (QuasiBorel.Hom.comp (redraw c outer) (slots n)))
    (QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend (scanKernel c outer scanI)) (readKernel outer))

/-- The joint move: the scan move at the assignment. The table drawn before is
not read. -/
def jointMove (outer : (environment context).Carrier)
    (scanI : Interpretable (Church.scanCode (context := context) n 1 (1 / 2) c.mass (List.finRange (n + 1)))) :
    QuasiBorel.Hom (space (.product (Assignment (n + 1)) (.tensor [n + 1] result)))
      (QuasiBorel.SFinite.object (space (.product (Assignment (n + 1)) (.tensor [n + 1] result)))) :=
  QuasiBorel.Hom.comp (scanMove c outer scanI) (QuasiBorel.Space.first _ _)

/-- An assignment of every item is filled back from the seating it spells. -/
theorem slots_spelled (assignment : (space (Assignment (n + 1))).Carrier) :
    slots n (((List.finRange (n + 1)).take (n + 1)).map fun item => assignment (item, ())) = assignment :=
  QuasiBorel.Hom.ext fun index => by
    obtain ⟨item, ⟨⟩⟩ := index
    rw [slots_apply]
    simp [List.getD_eq_getElem?_getD]

/-- The scan keeps the collapsed seating's law. -/
theorem scan_keeps (environment : Semantics.FirstOrderContext context) (massPure : Pure c.mass)
    (capacity : n + 1 ≤ horizon) (raw : Env Semantics.base context)
    (scanI : Interpretable (Church.scanCode (context := context) n 1 (1 / 2) c.mass (List.finRange (n + 1)))) :
    QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret (collapsedSeating horizon c)
        (collapsedSeating_interpretable horizon c) (ofAtomicEnvironmentHom environment raw)))
        (scanKernel c (ofAtomicEnvironmentHom environment raw) scanI) =
      Laws.embed .sfin _ (interpret (collapsedSeating horizon c) (collapsedSeating_interpretable horizon c)
        (ofAtomicEnvironmentHom environment raw)) := by
  let reading := Church.scanReading environment n 1 (1 / 2) c.mass massPure (List.finRange (n + 1))
  obtain ⟨_, conservative⟩ := interpret_conservative reading
  have each : ∀ value, Church.slice environment ⟦reading⟧ raw value = lawMeasure .sfin (.list .nat)
      (scanKernel c (ofAtomicEnvironmentHom environment raw) scanI
        (ofAtomic (Semantics.FirstOrder.list .nat) value)) := fun value => by
    change _ = lawMeasure .sfin (.list .nat) (Laws.embed .prob _ (interpret _ scanI
      (ofAtomicEnvironmentHom (Semantics.FirstOrderContext.cons (.list .nat) environment) (value, raw))))
    rw [lawMeasure_embed, conservative, toAtomicEnvironment_ofAtomicEnvironment]
    rfl
  have law : lawMeasure .sfin (.list .nat) (interpret (collapsedSeating horizon c)
      (collapsedSeating_interpretable horizon c) (ofAtomicEnvironmentHom environment raw)) =
        target c (ofAtomicEnvironmentHom environment raw) (selection.ofRat 1) (selection.ofRat (1 / 2)) := by
    rw [appendix_one, appendix_half]
    exact collapsedSeating_law horizon c capacity _
  apply MemoBlock.lawMeasure_sfin_injective (Semantics.FirstOrder.list .nat)
  rw [lawMeasure_bind (Semantics.FirstOrder.list .nat) (Semantics.FirstOrder.list .nat) _ _ _ each, lawMeasure_embed, law]
  exact Church.scan_invariant environment n 1 (1 / 2) c massPure appendix_regime raw (List.finRange (n + 1))

/-- The scan is interpretable, since it has a first-order reading. -/
theorem scan_interpretable (environment : Semantics.FirstOrderContext context) (massPure : Pure c.mass) :
    Interpretable (Church.scanCode (context := context) n 1 (1 / 2) c.mass (List.finRange (n + 1))) := by
  obtain ⟨interpretable, _⟩ :=
    interpret_conservative (Church.scanReading environment n 1 (1 / 2) c.mass massPure (List.finRange (n + 1)))
  exact interpretable

theorem jointI (horizon : Nat) : Interpretable (c.block.joint (urnUpTo (PitmanYor.choose horizon) (n + 1))) :=
  ⟨urnUpTo_interpretable (PitmanYor.choose_interpretable horizon) (n + 1), MemoBlock.source_interpretable c.ready⟩

/-- On the joint law of the urn and the table of means, the move that reads
the seating, scans it, and redraws the table from the posteriors at the new
keys keeps the joint law. -/
@[trust_claim] theorem joint_scan_invariant (environment : Semantics.FirstOrderContext context) (massPure : Pure c.mass)
    (capacity : n + 1 ≤ horizon) (raw : Env Semantics.base context)
    (scanI : Interpretable (Church.scanCode (context := context) n 1 (1 / 2) c.mass (List.finRange (n + 1)))) :
    QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret (c.block.joint (urnUpTo (PitmanYor.choose horizon) (n + 1)))
        (jointI c horizon) (ofAtomicEnvironmentHom environment raw)))
        (jointMove c (ofAtomicEnvironmentHom environment raw) scanI) =
      Laws.embed .sfin _ (interpret (c.block.joint (urnUpTo (PitmanYor.choose horizon) (n + 1)))
        (jointI c horizon) (ofAtomicEnvironmentHom environment raw)) := by
  have urnI := urnUpTo_interpretable (PitmanYor.choose_interpretable (context := context) horizon) (n := n + 1) (n + 1)
  have factor : c.block.Factorizes c.ready c.mass c.massI c.posterior c.posteriorI :=
    fun assignment x key _ => c.scored (key, (assignment, x))
  have collapsedI : Interpretable (MemoBlock.collapsed (urnUpTo (PitmanYor.choose horizon) (n + 1)) c.mass) :=
    ⟨urnI, MemoBlock.collapsedBlock_interpretable c.massI⟩
  have reconstructedI : Interpretable (MemoBlock.reconstructed (urnUpTo (PitmanYor.choose horizon) (n + 1)) c.mass
      c.posterior) := ⟨collapsedI, MemoBlock.reconstructBlock_interpretable c.ready c.posteriorI⟩
  let outer := ofAtomicEnvironmentHom environment raw
  let collapsedLaw := Laws.embed .sfin _ (interpret _ collapsedI outer)
  have jointLaw : Laws.embed .sfin _ (interpret (c.block.joint (urnUpTo (PitmanYor.choose horizon) (n + 1)))
      (jointI c horizon) outer) = QuasiBorel.SFinite.bind collapsedLaw (redraw c outer) := by
    rw [MemoBlock.memo_joint_reconstruct c.ready urnI c.massI c.posteriorI factor]
    exact interpret_bind_embed (left := .sfin) (right := .sfin) _ _ reconstructedI outer
  have seatingLaw : QuasiBorel.SFinite.bind collapsedLaw (readKernel outer) =
      Laws.embed .sfin _ (interpret (collapsedSeating horizon c) (collapsedSeating_interpretable horizon c) outer) :=
    (interpret_bind_embed (left := .sfin) (right := .sfin) _ _ (collapsedSeating_interpretable horizon c) outer).symm
  have moved : ∀ assignment, QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend (jointMove c outer scanI))
      (redraw c outer) assignment = scanMove c outer scanI assignment := fun assignment => by
    have first : QuasiBorel.SFinite.map (QuasiBorel.Space.first _ _) (redraw c outer assignment) =
        QuasiBorel.SFinite.pure _ assignment :=
      MemoBlock.reconstructBlock_first c.ready c.posteriorI (assignment, outer)
    show QuasiBorel.SFinite.bind (redraw c outer assignment)
      (QuasiBorel.Hom.comp (scanMove c outer scanI) (QuasiBorel.Space.first _ _)) = _
    rw [← QuasiBorel.SFinite.bind_map, first, QuasiBorel.SFinite.pure_bind]
  have back : ∀ assignment, QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend
      (QuasiBorel.Hom.comp (redraw c outer) (slots n))) (readKernel outer) assignment =
        redraw c outer assignment := fun assignment => by
    show QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret _ readI (assignment, outer))) _ = _
    rw [interpret_lift_ret]
    refine (congrArg (fun law => QuasiBorel.SFinite.bind (QuasiBorel.SFinite.pure _ law) _)
      (keysOf_apply (by trivial) _ _ _)).trans ?_
    exact (QuasiBorel.SFinite.pure_bind _ _).trans (congrArg (redraw c outer) (slots_spelled assignment))
  have spelled : QuasiBorel.SFinite.bind collapsedLaw (scanMove c outer scanI) =
      QuasiBorel.SFinite.bind (QuasiBorel.SFinite.bind (QuasiBorel.SFinite.bind collapsedLaw (readKernel outer))
        (scanKernel c outer scanI)) (QuasiBorel.Hom.comp (redraw c outer) (slots n)) :=
    ((congrArg (fun law => QuasiBorel.SFinite.bind law (QuasiBorel.Hom.comp (redraw c outer) (slots n)))
      (QuasiBorel.SFinite.bind_assoc collapsedLaw (readKernel outer) (scanKernel c outer scanI))).trans
        (QuasiBorel.SFinite.bind_assoc _ _ _)).symm
  rw [jointLaw, QuasiBorel.SFinite.bind_assoc]
  refine (QuasiBorel.SFinite.bind_congr rfl moved).trans ?_
  rw [spelled, seatingLaw, scan_keeps horizon c environment massPure capacity raw scanI, ← seatingLaw,
    QuasiBorel.SFinite.bind_assoc]
  exact QuasiBorel.SFinite.bind_congr rfl back

end

end RePPL.Examples.CollapsedGibbs
