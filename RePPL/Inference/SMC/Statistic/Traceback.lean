module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.SMC.Statistic.Capability
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Statistic.Traceback

open Probability Probability.Measure
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Ch.Meaning.Safe.FirstOrder Ch.Meaning Ch.Meaning.Fold.Rule Inference.Exact.Plan Inference.SMC.Forms.Population RePPL.Inference.SMC.Statistic.Producer

variable {context : Ctx} {row path carriedStat stat choice label report mark : Ty}
  {count capacity : Nat} [NeZero count] {environment : FirstOrderContext context}
  {rowType : FirstOrder row} {pathType : FirstOrder path} {carriedStatType : FirstOrder carriedStat}
  {statType : FirstOrder stat} {choiceType : FirstOrder choice} {labelType : FirstOrder label}
  {reportType : FirstOrder report} {markType : FirstOrder mark}
  {source : SMC.Statistic.Contract.Source context row path label}
  {terms : SMC.Statistic.Contract.Terms context row path carriedStat choice label}
  {rows : Val context (.list row)} {rowsP : Pure rows}
  {lanes : SMC.Statistic.Genealogy.Lanes count context row stat choice report}
  {recording : SMC.Statistic.Genealogy.Recording capacity context row stat choice mark}
  {witness : SMC.Statistic.Contract.Witness source terms rows rowsP environment rowType pathType
    carriedStatType choiceType labelType}
  {reading : lanes.Reading environment rowType statType choiceType reportType}
  (sim : Simulation witness reading recording markType)
  (laws : SMC.Statistic.History.Laws recording.access source rows rowsP)

section Traceback

abbrev Input := .index [count] :: Genealogy.StoredState count capacity stat report mark :: context

abbrev inputType :
    FirstOrderContext (Input (count := count) (capacity := capacity) (stat := stat)
      (report := report) (mark := mark) (context := context)) :=
  .cons (.index [count])
    (.cons (Genealogy.Lanes.storedType count capacity statType reportType markType) environment)

def beneath :
    Renaming context
      (Input (count := count) (capacity := capacity) (stat := stat) (report := report)
        (mark := mark) (context := context)) :=
  fun v => .tail (.tail v)

omit [NeZero count] in
def decodeSite :
    Assignment
      (.index [count] ::
        .index [capacity] ::
        Input (count := count) (capacity := capacity) (stat := stat) (report := report)
          (mark := mark) (context := context))
      (mark :: context) :=
  Assignment.cons (ch% stored, queryLane, rowSlot, lane ⊢ stored.2.1.2[rowSlot][lane])
    (.base (Substitution.ofRenaming (fun v => .tail (.tail (.tail (.tail v))))))

variable (value : Val (mark :: context) label)

def labels :
    Val
      (Input (count := count) (capacity := capacity) (stat := stat) (report := report)
        (mark := mark) (context := context))
      (History.Labels count capacity label) :=
  ch% tabulate fun rowSlot => tabulate fun lane => value.call decodeSite

def length : Val context .nat :=
  ch% foldr (fun (_item : row) => fun (total : .nat) => total + 1) 0 rows

def site :
    Assignment
      (Input (count := count) (capacity := capacity) (stat := stat) (report := report)
        (mark := mark) (context := context))
      (History.Site count capacity context label) :=
  Assignment.cons (.var .head)
    (Assignment.cons ((length (rows := rows)).rename beneath)
      (Assignment.cons (ch% stored, lane ⊢ stored.2.1.1)
        (Assignment.cons (labels value) (.base (Substitution.ofRenaming beneath)))))

def query :
    Code
      (Input (count := count) (capacity := capacity) (stat := stat) (report := report)
        (mark := mark) (context := context))
      .prob path :=
  (recording.access.traceback source rows).call (site (rows := rows) value)

include environment statType reportType markType in
omit [NeZero count] in
theorem decodeSite_pure :
    ∀ {ty : Ty} (v : Var (mark :: context) ty),
      Pure
        ((decodeSite (count := count) (capacity := capacity) (stat := stat) (report := report)).get
          v) :=
  Assignment.pure_cons
    (by
      simp only [Core.Pure, Phrase.admitted, Ty.total, statType.total, reportType.total,
        markType.total, Bool.and_self])
    fun v => by exact (environment.lookup v).total

include rowType rowsP in
theorem length_pure : Pure (length (rows := rows)) := by
  have p := rowsP
  have t := rowType.total
  simp only [length, Core.Pure, Phrase.listFold_admitted, Phrase.admitted, p, t, Ty.total,
    Bool.and_self]

variable (decoder : ChurchValue (.cons markType environment) labelType)

include environment rowType statType reportType markType rowsP in
omit [NeZero count] in
theorem site_pure :
    ∀ {ty : Ty} (v : Var (History.Site count capacity context label) ty),
      Pure
        ((site (count := count) (capacity := capacity) (stat := stat) (report := report)
            (rows := rows) decoder.value).get
          v) := by
  apply Assignment.pure_cons rfl
  apply Assignment.pure_cons
    ((Phrase.admitted_rename _ _).trans (length_pure (rowsP := rowsP) (rowType := rowType)))
  apply Assignment.pure_cons
  · simp only [Core.Pure, Phrase.admitted, Ty.total, statType.total, reportType.total,
      markType.total, Bool.and_self]
  apply Assignment.pure_cons
  · have p := call_pure decoder.evidence.pure
      (decodeSite (count := count) (capacity := capacity) (stat := stat) (report := report))
      (decodeSite_pure (environment := environment) (statType := statType)
        (reportType := reportType) (markType := markType))
    simpa only [labels, Core.Pure, Phrase.admitted] using p
  exact fun v => (environment.lookup v).total

include laws rowType pathType labelType environment in
omit [NeZero count] in
theorem historyReading :
    FirstOrderInterpretation
      (History.Laws.siteFirstOrder (count := count) (capacity := capacity) environment labelType)
      pathType (recording.access.traceback source rows) := by
  have lineageP := laws.lineage_pure (rowType := rowType) (count := count) (label := label)
  have initialP : Pure (source.initial.rename
    (History.Access.beneathLineageSite (count := count) (capacity := capacity) (label := label))) :=
    (Phrase.admitted_rename _ _).trans laws.initialP
  have stepP := laws.replayValue_pure (environment := environment) (rowType := rowType)
    (pathType := pathType) (labelType := labelType) (count := count)
  have renamedP : Pure (rows.rename
    (History.Access.beneathLineageSite (count := count) (capacity := capacity) (label := label))) :=
    (Phrase.admitted_rename _ _).trans rowsP
  let lineageType : FirstOrder (History.Lineage count capacity) :=
    .tensor [capacity] (.index [count])
  let lineageContext := FirstOrderContext.cons lineageType
    (History.Laws.siteFirstOrder (count := count) (capacity := capacity) environment labelType)
  have startI : FirstOrderInterpretation lineageContext pathType
      (.ret (source.initial.rename History.Access.beneathLineageSite)) :=
    FirstOrderInterpretation.ret initialP
  have stepI : FirstOrderInterpretation (.cons rowType (.cons pathType lineageContext)) pathType
      (.ret (recording.access.replayValue source.write)) := FirstOrderInterpretation.ret stepP
  exact (FirstOrderInterpretation.ret (o := lineageType) lineageP).bind
    ⟨Fold.foldM_safe startI.safe stepI.safe (Safe.of_pure renamedP _)⟩

include laws rowType rowsP in
omit [NeZero count] in
theorem interpretation :
    FirstOrderInterpretation
      (inputType (count := count) (capacity := capacity) (environment := environment)
        (statType := statType) (reportType := reportType) (markType := markType))
      pathType (query (recording := recording) (source := source) (rows := rows) decoder.value) :=
  (historyReading (environment := environment) (rowType := rowType) (pathType := pathType)
      (labelType := labelType) laws).call
    (inputType (count := count) (capacity := capacity) (environment := environment)
      (statType := statType) (reportType := reportType) (markType := markType))
    (site (rows := rows) decoder.value) (fun v =>
      Safe.of_pure
        (site_pure (environment := environment) (markType := markType) (rowsP := rowsP)
          (rowType := rowType) (statType := statType) (reportType := reportType) decoder v)
        _)

include rowType in
theorem length_eval (ρ : Env base context) :
    (length (rows := rows)).eval base (length_pure (rowsP := rowsP) (rowType := rowType)) ρ =
      (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length := by
  refine (Surface.Derived.ListLaw.eval_listFold base _ ρ).trans ?_
  simp only [phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  generalize Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base _ ρ) = items
  induction items with
  | nil => rfl
  | cons r rest ih => rw [List.foldr_cons, ih]; rfl

variable (decode : ∀ m ρ, decoder.eval (m, ρ) = sim.markLabel m)

include decode environment statType reportType markType in
omit [NeZero count] in
theorem labels_eval (s : (Genealogy.StoredState count capacity stat report mark).denote base)
    (lane : Shape.Index [count]) (ρ : Env base context)
    (pure : Pure (labels (count := count) (capacity := capacity) (stat := stat) (report := report)
      decoder.value)) :
    (labels decoder.value).eval base pure (lane, s, ρ) = sim.project s.2.1.2 := by
  funext slot i
  simp only [labels, phrase_eval]
  rw [eval_call_pure decoder.evidence.pure decodeSite
      (decodeSite_pure (environment := environment) (statType := statType)
        (reportType := reportType) (markType := markType))]
  have same : Substitution.eval base decodeSite.substitution
        (decodeSite_pure (environment := environment) (statType := statType)
          (reportType := reportType) (markType := markType))
        (i, slot, lane, s, ρ) = (s.2.1.2 slot i, ρ) := by
    apply Env.ext
    intro ty v
    simp only [Substitution.eval]
    rw [Var.get_tabulate]
    cases v <;>
      simp only [decodeSite, Assignment.substitution, Assignment.get_cons_head,
        Assignment.get_cons_tail, Assignment.get_base, Substitution.ofRenaming, phrase_eval,
        Var.get]
  rw [same]
  exact decode _ _

include decode in
omit [NeZero count] in
@[trust_claim] theorem query_law
    (s : (Genealogy.StoredState count capacity stat report mark).denote base)
    (lane : Shape.Index [count]) (ρ : Env base context) :
    (interpretation (environment := environment) (rowType := rowType) (pathType := pathType)
          (statType := statType) (reportType := reportType) (markType := markType) laws
          decoder).kernel
        (lane, s, ρ) =
      Measure.dirac pathType.space
        ((sim.carriedOf laws
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ s
          lane).1.2) := by
  refine (FirstOrderInterpretation.kernel_call_apply
      (interpretation (environment := environment) (rowType := rowType) (pathType := pathType)
        (statType := statType) (reportType := reportType) (markType := markType) laws decoder)
      (historyReading (environment := environment) (rowType := rowType) (pathType := pathType)
        (labelType := labelType) laws)
      (site_pure (environment := environment) (markType := markType) (rowsP := rowsP)
        (rowType := rowType) (statType := statType) (reportType := reportType) decoder)
      (fun v =>
        Safe.of_pure
          (site_pure (environment := environment) (markType := markType) (rowsP := rowsP)
            (rowType := rowType) (statType := statType) (reportType := reportType) decoder v)
          _)
      (lane, s, ρ)).trans
    ?_
  have same : Substitution.eval base (site (rows := rows) decoder.value).substitution
        (site_pure (environment := environment) (markType := markType) (rowsP := rowsP)
          (rowType := rowType) (statType := statType) (reportType := reportType) decoder)
        (lane, s, ρ) =
      (lane, (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length, s.2.1.1,
        sim.project s.2.1.2, ρ) := by
    apply Env.ext
    intro ty v
    simp only [Substitution.eval]
    rw [Var.get_tabulate]
    cases v with
    | head =>
        simp only [site, Assignment.substitution, Assignment.get_cons_head, phrase_eval, Var.get]
    | tail v =>
        cases v with
        | head =>
            have pure :=
              (Phrase.admitted_rename (length (rows := rows))
                  (beneath (count := count) (capacity := capacity) (stat := stat) (report := report)
                    (mark := mark))).trans
                (length_pure (rowsP := rowsP) (rowType := rowType))
            have shifted := congrFun
              (Phrase.eval_rename base (length (rows := rows))
                (beneath (count := count) (capacity := capacity) (stat := stat) (report := report)
                  (mark := mark))
                pure)
              (lane, s, ρ)
            simp only [JDen.comap, beneath, Renaming.eval, Var.get, Env.tabulate_get] at shifted
            simpa only [site, Assignment.substitution, Assignment.get_cons_head,
              Assignment.get_cons_tail, Assignment.get_base, Substitution.ofRenaming,
              Renaming.shift_cons, Renaming.shift_nil, Var.get] using shifted.trans
              (length_eval (rowsP := rowsP) (rowType := rowType) ρ)
        | tail v =>
            cases v with
            | head =>
                simp only [site, Assignment.substitution, Assignment.get_cons_head,
                  Assignment.get_cons_tail, phrase_eval, Var.get]
            | tail v =>
                cases v with
                | head =>
                    simpa only [site, Assignment.substitution, Assignment.get_cons_head,
                      Assignment.get_cons_tail, Assignment.get_base, Substitution.ofRenaming,
                      Renaming.shift_cons, Renaming.shift_nil, Var.get] using labels_eval sim
                      decoder decode s lane ρ _
                | tail v =>
                    simp only [site, Assignment.substitution, Assignment.get_cons_tail,
                      Assignment.get_base, Substitution.ofRenaming, beneath, phrase_eval, Var.get]
  rw [same]
  exact laws.traceback_law (environment := environment) (rowType := rowType) (pathType := pathType)
    (labelType := labelType)
    (historyReading (environment := environment) (rowType := rowType) (pathType := pathType)
      (labelType := labelType) laws)
    ρ _ (Nat.le_refl _) _ _ lane

def lanePath (lane : Shape.Index [count])
    (population : (populationTy count (.product carriedStat path)).denote base) :
    path.denote base :=
  (population lane).1.2

omit [NeZero count] in
theorem lanePath_measurable (lane : Shape.Index [count]) :
    MeasurableMap (populationType count (.product carriedStatType pathType)).space pathType.space
      (lanePath lane) :=
  MeasurableMap.comp (Space.second_measurable _ _)
    (MeasurableMap.comp (Space.first_measurable _ _)
      (Space.coordinate_measurable
        (fun _ : Shape.Index [count] =>
          (FirstOrder.product (.product carriedStatType pathType) (.real .nonneg)).space)
        lane))

noncomputable def returnedKernel (lane : Shape.Index [count]) (ρ : Env base context) :
    Kernel (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      pathType.space :=
  (interpretation (environment := environment) (rowType := rowType) (pathType := pathType)
      (statType := statType) (reportType := reportType) (markType := markType) laws
      decoder).kernel.precomp
    (fun s => (lane, s, ρ))
    (Space.pair_measurable (MeasurableMap.constant _ _ lane)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ρ)))

include decode in
omit [NeZero count] in
@[trust_claim] theorem returnedKernel_eq (lane : Shape.Index [count]) (ρ : Env base context) :
    returnedKernel (environment := environment) (rowType := rowType) (pathType := pathType)
        (statType := statType) (reportType := reportType) (markType := markType) laws decoder lane
        ρ =
      Kernel.deterministic
        (fun s =>
          lanePath lane
            (sim.carriedOf laws
              (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ s))
        (MeasurableMap.comp
          (lanePath_measurable (carriedStatType := carriedStatType) (pathType := pathType) lane)
          (sim.carriedOf_measurable laws _ ρ)) := by
  apply Kernel.ext
  intro s
  exact query_law sim laws decoder decode s lane ρ

include decode in
@[trust_claim] theorem readout
    {coreI : FirstOrderInterpretation environment
      (Genealogy.Lanes.coreType count statType reportType) (lanes.core rows)}
    {target : Code context .prob (populationTy count (.product carriedStat path))}
    (answer : Capability.StoredHistoryAnswer sim laws coreI target)
    (meaning : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType) answer.exhibit)
    (targetI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType)) target)
    (lane : Shape.Index [count]) (ρ : Env base context) :
    (meaning.kernel ρ).bind (returnedKernel (environment := environment) (rowType := rowType)
        (pathType := pathType) (statType := statType) (reportType := reportType)
        (markType := markType) laws decoder lane ρ) =
      (targetI.kernel ρ).map (lanePath lane)
        (lanePath_measurable (carriedStatType := carriedStatType) (pathType := pathType) lane) := by
  rw [returnedKernel_eq sim laws decoder decode, Measure.bind_deterministic]
  have carried := (answer.readouts meaning targetI ρ).2
  have mapped := congrArg
    (fun law =>
      law.map (lanePath lane)
        (lanePath_measurable (carriedStatType := carriedStatType) (pathType := pathType) lane))
    carried
  rw [Measure.map_comp] at mapped
  exact mapped

end Traceback

end RePPL.Inference.SMC.Statistic.Traceback
