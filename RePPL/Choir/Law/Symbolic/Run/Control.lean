module

public import RePPL.Choir.Law.Table.Product
public import RePPL.Choir.Law.Sound
public import RePPL.Choir.Law.Symbolic.Store
public import RePPL.Choir.Semantics.Symbolic.Run
public import RePPL.Choir.Law.Symbolic.Eval.Simulation
public import RePPL.Ch.Exact.Representation.CategoricalLaw

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Run.Control

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Probability.QuasiBorel Meaning.Space.Comparison Meaning.Space.Monad Meaning.FirstOrder.Values Meaning.Space.Primitive Meaning.Space.Types
open Probability.Real Probability.Real.Construction Probability.Measure

theorem observes_partial_bind_assoc {α β γ : Type} {target : Space SFinite.realSource}
    {related : γ → target.Carrier → Prop} {table : Option (Exact.Table α)}
    (first : α → Option (Exact.Table β)) (last : β → Option (Exact.Table γ))
    {law : SFinite.Law target}
    (observes : Table.Product.PartialObserves related
      (Exact.Table.Algebra.tableBind table fun value =>
        Exact.Table.Algebra.tableBind (first value) last)
      law) :
    Table.Product.PartialObserves related
      (Exact.Table.Algebra.tableBind (Exact.Table.Algebra.tableBind table first) last) law := by
  intro found defined
  obtain ⟨middle, middleRan, finished⟩ := Option.bind_eq_some_iff.mp defined
  obtain ⟨source, sourceRan, stepped⟩ := Option.bind_eq_some_iff.mp middleRan
  obtain ⟨family, familyRows, rfl⟩ := Exact.Table.Bind.bindTable?_rows source first stepped
  obtain ⟨answers, answerRows, rfl⟩ :=
    Exact.Table.Bind.bindTable?_rows (source.prune.bind family) last finished
  let boundTable := source.prune.bind family
  let continued := fun value => (family value).prune.bind answers
  have firstMember {outer : α × Exact.Term.NNTerm} (member : outer ∈ source.prune.weights) {inner :
    β × Exact.Term.NNTerm} (inside : inner ∈ (family outer.1).prune.weights) : (inner.1,
          Exact.Term.NNTerm.mul outer.2 inner.2) ∈ boundTable.prune.weights := by
    apply Table.Weights.bind_mem_prune family ?_ inside
    simpa only [Table.Weights.prune_idempotent] using member
  have each : ∀ row ∈ source.prune.weights,
      Exact.Table.Algebra.tableBind (first row.1) last = some (continued row.1) := by
    intro row member
    rw [Exact.Table.Algebra.tableBind, familyRows row member, Option.bind_some]
    exact Exact.Table.Bind.bindTable?_of_prune_rows (family row.1) answers last fun inner inside =>
      answerRows (inner.1, Exact.Term.NNTerm.mul row.2 inner.2) (firstMember member inside)
  have regrouped : Exact.Table.Algebra.tableBind table
        (fun value => Exact.Table.Algebra.tableBind (first value) last) =
      some (source.prune.bind continued) := by
    rw [Exact.Table.Algebra.tableBind, sourceRan, Option.bind_some]
    exact Exact.Table.Bind.bindTable?_of_prune_rows source continued _ each
  have observed := observes _ regrouped
  intro test observer agree
  have compatible : ∀ row ∈ (source.prune.bind continued).prune.weights,
      ∀ point, related row.1 point → test point = observer row.1 := by
    intro row member
    simp only [continued, Exact.Table.prune_bind_prune] at member
    apply Semantics.Draw.Carried.mem_bind
      (fun value => (family value).prune.bind fun other => (answers other).prune)
      (fun value => ∀ point, related value point → test point = observer value) source.prune.weights
      ?_ row member
    intro outer outerMember inner innerMember
    apply Semantics.Draw.Carried.mem_bind (fun other => (answers other).prune)
      (fun value => ∀ point, related value point → test point = observer value)
      (family outer.1).prune.weights ?_ inner innerMember
    intro between betweenMember final finalMember point holds
    have present := firstMember outerMember betweenMember
    have visited : (final.1,
          Exact.Term.NNTerm.mul (Exact.Term.NNTerm.mul outer.2 between.2) final.2) ∈
        (boundTable.prune.bind answers).prune.weights := by
      apply Table.Weights.bind_mem_prune (table := boundTable.prune)
        (row := (between.1, Exact.Term.NNTerm.mul outer.2 between.2)) answers ?_ finalMember
      simpa only [Table.Weights.prune_idempotent] using present
    exact agree _ visited point holds
  calc
    _ = Table.Weights.weigh (source.prune.bind continued) observer :=
      observed test observer compatible
    _ = _ := by simp only [continued, Table.Weights.weigh_bind, Table.Weights.weigh_prune]

theorem observes_rows {α : Type} {target : Space SFinite.realSource}
    {related : α → target.Carrier → Prop} {table : Exact.Table α}
    {semantic : Exact.Table target.Carrier} {law : SFinite.Law target}
    (rows : Exact.Representation.Relation.RowsAgree related table semantic)
    (equal : law.val = semantic.toMeasure target.toMeasurable) :
    Table.Product.Observes related table law := by
  have raw : ∀ {left : List (α × Exact.Term.NNTerm)} {right},
      Probability.Relation.ListLift
          (fun first second => first.2 = second.2 ∧ related first.1 second.1) left right →
        ∀ (test : Hom target SFinite.weightSpace) (observer : α → ENNReal),
          (∀ row ∈ left, ∀ point, related row.1 point → test point = observer row.1) →
            lintegral ((Exact.Table.mk right).toMeasure target.toMeasurable) test =
              Table.Weights.weigh (Exact.Table.mk left) observer := by
    intro left right held
    induction held with
    | nil => intro test observer _; exact lintegral_zero_measure _
    | @cons first second left right head tail induction =>
        intro test observer agree
        rw [Exact.Table.toMeasure_cons, lintegral_add_measure, lintegral_smul_measure,
          lintegral_dirac _ _ (SFinite.weight_measurable test), ← head.1,
          agree first (List.mem_cons_self ..) second.1 head.2,
          induction test observer (fun row member => agree row (List.mem_cons_of_mem _ member))]
        rfl
  intro test observer agree
  rw [SFinite.integral_apply, equal, ← Exact.Table.toMeasure_prune]
  exact (raw (Exact.Representation.Relation.RowsAgree.prune rows) test observer agree).trans
    (Table.Weights.weigh_prune table observer)

theorem integral_uniform_bind {target : Space SFinite.realSource}
    (test : Hom target SFinite.weightSpace)
    (kernel : Hom (space (.real .unitInterval)) (SFinite.object target)) :
    SFinite.integral target (test, SFinite.bind (Laws.embed .prob _ uniformLaw) kernel) =
      lintegral Probability.Measure.Real.uniform01
        (fun sample => SFinite.integral target (test, kernel sample)) := by
  let evidence := (Syntax.FirstOrder.real .unitInterval)
  have uniformRead : lawMeasure .prob evidence uniformLaw = Probability.Measure.Real.uniform01 := by
    change (Probability.StandardBorel.toGiry _
      (Probability.map (Hom.identity _) uniformLaw)).val = _
    rw [Probability.map_id]
    exact uniformLaw_toGiry
  let after := Hom.comp (SFinite.integral target)
    (Space.pair
      (Hom.constant (space (.real .unitInterval)) (Space.exponential target SFinite.weightSpace)
        test)
      kernel)
  rw [SFinite.integral_bind, SFinite.integral_apply]
  change lintegral (Laws.embed .prob _ uniformLaw).val after = _
  calc
    _ = lintegral
        ((Laws.embed .prob _ uniformLaw).val.map (toAtomic evidence) (toAtomic_measurable evidence))
        (fun sample => after (ofAtomic evidence sample)) := by
      have transported := lintegral_map (Laws.embed .prob _ uniformLaw).val (toAtomic evidence)
        (toAtomic_measurable evidence)
        (ENNRealMeasurable.comp (SFinite.weight_measurable after) (ofAtomic_measurable evidence))
      refine Eq.trans ?_ transported.symm
      apply lintegral_congr
      intro point
      rw [ofAtomic_toAtomic]
    _ = _ := by
      rw [← lawMeasure_eq .prob evidence uniformLaw, uniformRead]
      rfl

theorem uniformLaw_type (slots : Law.Slots) (next : Nat) (attributes : List (String × Dialect.Attr))
    (result : Ty) {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (lawful : Law.opLaw .sfin slots next (.mk .uniform [] result attributes []) = some law) :
    result = .real .unitInterval := by
  refine TyFold.walk
    (onTy := fun result =>
      ∀ {law : Hom (environment (Law.context slots)) (laws .sfin (space result))},
        Law.opLaw .sfin slots next (.mk .uniform [] result attributes []) = some law →
          result = .real .unitInterval)
    (onFields := fun _ => True) (onList := fun _ => True) ?_ result lawful
  refine { unit := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           bool := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           atom := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           nat := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           real := ?_
           index := by
             intro _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           product := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           sum := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           arrow := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           tensor := by
             intro _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           thunk := by
             intro _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           data := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  intro domain law lawful
  cases domain <;>
    first | rfl | (simp only [Law.opLaw.eq_def, Dialect.Op.result] at lawful; cases lawful)

theorem categoricalLaw_type (slots : Law.Slots) (next : Nat) (weight : Nat)
    (attributes : List (String × Dialect.Attr)) (result : Ty)
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (lawful : Law.opLaw .sfin slots next (.mk .categorical [weight] result attributes []) =
      some law) : ∃ count, result = .index [count] := by
  refine TyFold.walk
    (onTy := fun result =>
      ∀ {law : Hom (environment (Law.context slots)) (laws .sfin (space result))},
        Law.opLaw .sfin slots next (.mk .categorical [weight] result attributes []) = some law →
          ∃ count, result = .index [count])
    (onFields := fun _ => True) (onList := fun _ => True) ?_ result lawful
  refine { unit := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           bool := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           atom := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           nat := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           real := by
             intro _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           index := ?_
           product := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           sum := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           arrow := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           tensor := by
             intro _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           thunk := by
             intro _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           data := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  intro shape law lawful
  cases shape with
  | nil => simp only [Law.opLaw.eq_def, Dialect.Op.result] at lawful; cases lawful
  | cons count rest =>
      cases rest with
      | nil => exact ⟨count, rfl⟩
      | cons _ _ => simp only [Law.opLaw.eq_def, Dialect.Op.result] at lawful; cases lawful

theorem vmapLaw_type (slots : Law.Slots) (next : Nat) (values : Nat) (region : Dialect.Region)
    (attributes : List (String × Dialect.Attr)) (result : Ty)
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (lawful : Law.opLaw .sfin slots next (.mk .vmap [values] result attributes [region]) =
      some law) : ∃ shape element, result = .tensor shape element := by
  refine TyFold.walk
    (onTy := fun result =>
      ∀ {law : Hom (environment (Law.context slots)) (laws .sfin (space result))},
        Law.opLaw .sfin slots next (.mk .vmap [values] result attributes [region]) = some law →
          ∃ shape element, result = .tensor shape element)
    (onFields := fun _ => True) (onList := fun _ => True) ?_ result lawful
  refine { unit := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           bool := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           atom := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           nat := by
             intro law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           real := by
             intro _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           index := by
             intro _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           product := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           sum := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           arrow := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           tensor := ?_
           thunk := by
             intro _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           data := by
             intro _ _ _ _ law impossible; simp only [Law.opLaw.eq_def,
               Dialect.Op.result] at impossible; cases impossible
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  intro shape element _ law lawful
  exact ⟨shape, element, rfl⟩

theorem observes_partial_categorical {count : Nat} [NeZero count]
    {stored : Dialect.Value (.tensor [count] (.real .nonneg))}
    {semantic : (space (.tensor [count] (.real .nonneg))).Carrier}
    (related : Table.Relation.Agrees (.tensor [count] (.real .nonneg)) stored semantic) :
    Table.Product.PartialObserves (Table.Relation.Agrees (.index [count]))
      (Exact.Table.Categorical.categoricalTable? count stored)
      (Laws.embed .prob _ (categoricalValue count semantic)) := by
  intro table ran
  have same : (fun lane => Exact.Term.NNTerm.denote (stored lane)) = fun lane => semantic lane := by
    funext lane
    exact (Exact.Representation.Relation.ValueRelated.toAtomic (Syntax.FirstOrder.real .nonneg)
      (related lane)).symm
  have represents : Exact.Representation.Relation.TableRepresents (.index [count]) table
      (Laws.embed .prob _ (categoricalValue count semantic)) := by
    apply Exact.Representation.Relation.TableRepresents.of_lawMeasure (grade := .prob)
      (Syntax.FirstOrder.index [count])
    rw [lawMeasure_eq, Exact.Representation.CategoricalLaw.embedTable_index,
      Exact.Representation.CategoricalLaw.categoricalTable?_sound _ ran]
    exact (categoricalValue_toGiry count semantic).trans
      (congrArg (Carrier.Lanes.laneDraw count) same.symm)
  obtain ⟨image, rows, equal⟩ := represents
  exact observes_rows rows equal

end RePPL.Choir.Law.Symbolic.Run.Control

namespace RePPL.Choir.Law.Symbolic.Run.Control.Symbolic

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Probability.QuasiBorel Meaning.Space.Comparison Meaning.Space.Monad Meaning.FirstOrder.Values Meaning.Space.Primitive Meaning.Space.Types

noncomputable def AgreesAll (ty : Ty) (value : Semantics.Symbolic.Value ty)
    (point : (space ty).Carrier) : Prop :=
  ∀ sample, Agrees sample ty value point

noncomputable def StepAgreesAll (operation : Dialect.Op) (entry : Semantics.Symbolic.Value.Entry)
    (point : (space operation.result).Carrier) : Prop :=
  (∃ stored, entry = ⟨operation.result, stored⟩ ∧ AgreesAll operation.result stored point) ∧
    ∀ natural, Law.Slot.natural? operation = some natural → entry.read .nat = some natural

theorem ordinary_simulates (payloadCorrect : Eval.Interface.PayloadCorrect)
    (recordedCorrect : Eval.Interface.RecordedCorrect) (operation : Dialect.Op) {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (fresh : Store.Fresh store next)
    {value : Hom (environment (Law.context slots)) (space operation.result)}
    (lawful : Law.opValue slots next operation = some value)
    {entry : Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Run.ordinary store next operation = some entry) :
    StepAgreesAll operation entry (value point) := by
  obtain ⟨tree, evaluated, selected⟩ := Option.bind_eq_some_iff.mp ran
  have each sample : Eval.Interface.StepAgrees sample operation entry (value point) := by
    have observed := Eval.Simulation.opValue_simulates payloadCorrect recordedCorrect operation
      (agrees sample) bounded fresh lawful evaluated
    rw [Convert.leaf?_at selected sample] at observed
    exact observed
  obtain ⟨⟨stored, typed, _⟩, recorded⟩ := each (Exact.Term.rat 0).denote
  subst entry
  refine ⟨⟨stored, rfl, ?_⟩, recorded⟩
  intro sample
  obtain ⟨⟨other, same, related⟩, _⟩ := each sample
  have equal : other = stored := by cases same; rfl
  exact equal ▸ related

theorem _root_.RePPL.Choir.Law.Symbolic.Store.StoresAgreeAll.cons_set {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat} {ty : Ty}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (value : Semantics.Symbolic.Value ty) (answer : (space ty).Carrier)
    (related : AgreesAll ty value answer) :
    Store.StoresAgreeAll (⟨next, ty, none⟩ :: slots) (store.set next ⟨ty, value⟩) (answer, point) :=
  fun sample => (agrees sample).cons_set bounded value answer (related sample)

theorem _root_.RePPL.Choir.Law.Symbolic.Store.StoresAgreeAll.read {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) {level : Nat} {ty : Ty}
    {reader : Hom (environment (Law.context slots)) (space ty)}
    (found : Law.read slots level ty = some reader) {value : Semantics.Symbolic.Value ty}
    (read : store.read level ty = some value) : AgreesAll ty value (reader point) :=
  fun sample => (agrees sample).read found read

theorem observes_partial_read {slots : Law.Slots} {store : Semantics.Symbolic.Value.Store}
    {point : (environment (Law.context slots)).Carrier} {level : Nat} {result : Ty}
    (agrees : Store.StoresAgreeAll slots store point)
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (lawful : (Law.read slots level result).map (fun value => Hom.comp (Laws.unit .sfin _) value) =
      some law) :
    Table.Product.PartialObserves (AgreesAll result)
      ((store.read level result).map Exact.Table.dirac) (law point) := by
  obtain ⟨value, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
  intro table ran
  obtain ⟨stored, read, rfl⟩ := Option.map_eq_some_iff.mp ran
  exact Table.Product.observes_return (agrees.read found read)

theorem observes_partial_stateWithin {context : Ctx} {state result : Ty}
    (point : (environment context).Carrier)
    (step : Semantics.Symbolic.Value state →
      Option (Exact.Table (Semantics.Symbolic.Value (.sum state result))))
    (body : Hom (environment (state :: context)) (laws .sfin (space (.sum state result))))
    (each : ∀ stored semantic,
      AgreesAll state stored semantic →
        Table.Product.PartialObserves (AgreesAll (.sum state result)) (step stored)
          (body (semantic, point))) :
    ∀ count stored semantic,
      AgreesAll state stored semantic →
        Table.Product.PartialObserves (AgreesAll result)
          (Exact.Table.stateWithin? step count stored)
          (Law.stateAccepted body count (semantic, point)) := by
  intro count
  induction count with
  | zero =>
      intro stored semantic related found defined
      cases Option.some.inj defined
      intro test observer _
      change SFinite.integral (space result) (test, SFinite.zero _) = Table.Weights.weigh 0 observer
      rw [SFinite.integral_apply, SFinite.zero_val, Probability.Measure.lintegral_zero_measure,
        Table.Weights.weigh_zero]
  | succ count induction =>
      intro stored semantic related
      rw [Law.stateAccepted, Laws.bindContext_apply]
      simp only [Laws.bind]
      let resume : Semantics.Symbolic.Value (.sum state result) →
          Option (Exact.Table (Semantics.Symbolic.Value result)) := fun outcome =>
            match outcome with
            | .inl current => Exact.Table.stateWithin? step count current
            | .inr answer => Exact.Table.Algebra.tableReturn answer
      have observed :=
        Table.Product.observes_partial_bind (other := AgreesAll result)
          (each stored semantic related) resume
          ((Space.curry (Law.stateKernel (Law.stateAccepted body count))) (semantic, point)) (by
            intro outcome semanticOutcome holds
            cases outcome with
            | inl current =>
                cases semanticOutcome with
                | inl next => exact induction current next holds
                | inr answer => exact (holds (Exact.Term.rat 0).denote).elim
            | inr answer =>
                cases semanticOutcome with
                | inl next => exact (holds (Exact.Term.rat 0).denote).elim
                | inr semanticAnswer => exact Table.Product.observes_partial_return holds)
      have runtime : Exact.Table.Algebra.tableBind (step stored) resume =
          Exact.Table.stateWithin? step (count + 1) stored := by
        unfold Exact.Table.Algebra.tableBind Exact.Table.stateWithin?
        apply congrArg ((step stored).bind)
        funext table
        apply congrArg (Exact.Table.Bind.bindTable? table)
        funext outcome
        cases outcome <;> rfl
      intro found ran
      apply observed found
      rw [runtime]
      exact ran

theorem observes_partial_categorical {count : Nat} [NeZero count]
    {stored : Semantics.Symbolic.Value (.tensor [count] (.real .nonneg))}
    {semantic : (space (.tensor [count] (.real .nonneg))).Carrier}
    (related : AgreesAll (.tensor [count] (.real .nonneg)) stored semantic)
    {concrete : Dialect.Value (.tensor [count] (.real .nonneg))}
    (converted : Semantics.Symbolic.Convert.reify (.tensor [count] (.real .nonneg)) stored =
      some concrete) :
    Table.Product.PartialObserves (AgreesAll (.index [count]))
      (Exact.Table.Categorical.categoricalTable? count concrete)
      (Laws.embed .prob _ (categoricalValue count semantic)) := by
  have observed := Control.observes_partial_categorical
    (Convert.reify_agrees (related (Exact.Term.rat 0).denote) converted)
  intro table ran test observer compatible
  apply observed table ran test observer
  intro row member point holds
  apply compatible row member point
  intro sample
  exact (Exact.Representation.Relation.ValueRelated.toAtomic (Syntax.FirstOrder.index [count])
    holds).symm

end RePPL.Choir.Law.Symbolic.Run.Control.Symbolic
