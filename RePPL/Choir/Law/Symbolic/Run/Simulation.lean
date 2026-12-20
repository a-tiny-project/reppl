module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Data
public import RePPL.Choir.Law.Symbolic.Run.Control
public import RePPL.Choir.Law.Symbolic.Run.DataChain.CPS
public import RePPL.Choir.Law.Symbolic.Uniform.Interface
public import RePPL.Choir.Law.Symbolic.Quiet
public import RePPL.Choir.Law.Symbolic.Integrate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Run.Simulation

open RePPL.Ch RePPL.Ch.Syntax.Type Probability.QuasiBorel Meaning.Space.Monad Meaning.Space.Primitive Meaning.Space.Types RePPL.Choir.Law.Symbolic.Run.DataChain.CPS Probability.Measure

/-- A `shape_chain`'s law is `data_chain`'s at the slots that hold the shape's
positions at the chain's own level. -/
private theorem shapeChain_held {slots : Law.Slots} {next initial captures : Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)} {region : Dialect.Region}
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (sourceLaw :
      Law.opLaw .sfin slots next (.mk .shapeChain [initial, captures] result attributes [region]) =
        some law) :
    ∃ (capture element right : Ty)
      (list : Hom (environment (Law.context slots)) (space (.list element)))
      (chain : Hom (environment (Law.context (⟨next, .list element, none⟩ :: slots)))
        (laws .sfin (space result))),
      region.argument = some (.product capture (.product element right)) ∧
        Law.positionsLaw slots (.list element) = some list ∧
        Law.opLaw .sfin (⟨next, .list element, none⟩ :: slots) next
            (.mk .dataChain [next, initial, captures] result attributes [region]) =
          some chain ∧
        law = Hom.comp chain (Space.pair list (Hom.identity _)) := by
  simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
  split at sourceLaw
  · next capture element right argumentFound =>
    obtain ⟨list, listLaw, sourceLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
    obtain ⟨start, startLaw, sourceLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
    obtain ⟨captured, capturedLaw, sourceLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
    obtain ⟨step, stepLaw, rfl⟩ := Option.map_eq_some_iff.mp sourceLaw
    refine ⟨capture, element, right, list, _, argumentFound, listLaw, ?_, rfl⟩
    have listRead := Sound.read_cons_self ⟨next, .list element, none⟩ slots
    simp only [Law.opLaw.eq_def, Dialect.Op.result, argumentFound, listRead, startLaw,
      capturedLaw, stepLaw, Option.bind_some]
    rfl
  · cases sourceLaw

/-- The interpreter's positions agree with the positions' law. -/
private theorem positions_agree {slots : Law.Slots} {ty : Ty}
    {list : Hom (environment (Law.context slots)) (space ty)}
    (lawful : Law.positionsLaw slots ty = some list) {value : Dialect.Value ty}
    (found : Semantics.Data.positionsAt Dialect.carrier ty = some value)
    (point : (environment (Law.context slots)).Carrier) :
    Table.Relation.Agrees ty value (list point) := by
  obtain ⟨shape, typed⟩ := Law.positionsLaw_type lawful
  subst ty
  rw [Law.positionsLaw_list] at lawful
  rw [Semantics.Data.positionsAt_list] at found
  cases lawful
  cases found
  exact Law.Data.positionsData_agrees shape
    (Exact.Representation.Relation.valueRelated_ofAtomic .unit ())
    (fun index => Exact.Representation.Relation.valueRelated_ofAtomic (.index shape) index)
    (Shape.enumerate shape)

private theorem simulates_bounded (payloadCorrect : Eval.Interface.PayloadCorrect)
    (recordedCorrect : Eval.Interface.RecordedCorrect)
    (uniformCorrect : Uniform.Interface.UniformPrefixCorrect) (cut : Semantics.Control.UniformCut)
    (bound : Nat) :
    (∀ (operations : List Dialect.Op), 2 * Dialect.Op.sizes operations + 1 ≤ bound →
      ∀ {slots : Law.Slots} {store : Semantics.Symbolic.Value.Store} {next : Nat}
        {point : (environment (Law.context slots)).Carrier}
        (_agrees : Store.StoresAgreeAll slots store point)
        (_bounded : Table.Store.SlotsBelow slots next)
        (_fresh : Store.Fresh store next) {α : Type} {target : Space SFinite.realSource}
        {related : α → target.Carrier → Prop}
        (consume : Semantics.Symbolic.Value.Store → Option (Exact.Table α))
        (continuation : (final : Law.Slots) →
          Nat →
          Option (Hom (environment (Law.context final)) (laws .sfin target)))
        (_each : ∀ final level stored semantic law,
          Store.StoresAgreeAll final stored semantic →
            continuation final level = some law →
            Table.Product.PartialObserves related (consume stored) (law semantic))
        {law : Hom (environment (Law.context slots)) (laws .sfin target)},
        Law.opsLaw .sfin slots next operations continuation = some law →
        Table.Product.PartialObserves related
          (Exact.Table.Algebra.tableBind (Semantics.Symbolic.Run.runOps (cut := cut) store next operations) consume)
          (law point)) ∧
    (∀ (region : Dialect.Region), 2 * region.size ≤ bound →
      ∀ {slots : Law.Slots} {store : Semantics.Symbolic.Value.Store} {next : Nat}
        {argument result : Ty} {point : (environment (Law.context slots)).Carrier}
        (_agrees : Store.StoresAgreeAll slots store point)
        (_bounded : Table.Store.SlotsBelow slots next)
        (_fresh : Store.Fresh store next) {stored : Semantics.Symbolic.Value argument}
        {semantic : (space argument).Carrier}
        (_related : Control.Symbolic.AgreesAll argument stored semantic)
        {law : Hom (environment (argument :: Law.context slots)) (laws .sfin (space result))},
        Law.regionLaw .sfin slots next region argument result = some law →
        Table.Product.PartialObserves (Control.Symbolic.AgreesAll result)
          (Semantics.Symbolic.Run.runRegion (cut := cut) store next region ⟨argument, stored⟩ result)
          (law (semantic, point))) := by
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    refine ⟨?_, ?_⟩
    · intro operations hBound slots store next point agrees bounded fresh α target related consume
        continuation each law lawful
      cases listShape : operations with
      | nil =>
          rw [listShape, Law.opsLaw.eq_1] at lawful
          rw [Semantics.Symbolic.Run.runOps.eq_def]
          simpa only [SFinite.pure_bind,
            Exact.Table.Algebra.tableReturn] using (Table.Product.observes_partial_bind
            (related := Store.StoresAgreeAll slots) (Table.Product.observes_partial_return agrees)
            consume law (fun stored semantic held => each slots next stored semantic law held lawful))
      | cons operation rest =>
          rw [listShape] at hBound
          rw [listShape, Law.opsLaw.eq_2] at lawful
          obtain ⟨source, sourceLaw, restLaw⟩ := Option.bind_eq_some_iff.mp lawful
          obtain ⟨later, laterLaw, rfl⟩ := Option.map_eq_some_iff.mp restLaw
          have hRestLt : 2 * Dialect.Op.sizes rest + 1 < bound := by
            have positive := operation.size_positive
            rw [Dialect.Op.sizes_cons] at hBound
            omega
          have afterEntry (entry : Semantics.Symbolic.Value.Entry) (semantic : (space
            operation.result).Carrier) (holds : Control.Symbolic.StepAgreesAll operation entry
              semantic) : Table.Product.PartialObserves related
                  (Exact.Table.Algebra.tableBind
                    (Semantics.Symbolic.Run.runOps (cut := cut) (store.set next entry) (next + operation.levels)
                      rest)
                    consume)
                  (later (semantic, point)) := by
            obtain ⟨⟨stored, typed, relation⟩, recorded⟩ := holds
            subst entry
            have extended : Store.StoresAgreeAll (Law.Slot.of next operation :: slots)
                (store.set next ⟨operation.result, stored⟩) (semantic, point) := by
              intro sample
              refine ⟨⟨?_, ?_⟩, (agrees sample).set_old bounded _⟩
              · intro entry found
                simp only [Law.Slot.of, Semantics.Symbolic.Value.Store.set, ↓reduceIte,
                  Option.some.injEq] at found
                exact ⟨stored, found.symm, relation sample⟩
              · intro natural constant
                simpa only [Law.Slot.of, Semantics.Symbolic.Value.Store.read,
                  Semantics.Symbolic.Value.Store.set, ↓reduceIte,
                  Semantics.Symbolic.Value.Entry.read] using recorded natural constant
            exact (ih _ hRestLt).1 rest (Nat.le_refl _) extended
              (bounded.cons
                (by have := operation.levels_positive; omega) _ _)
              (fresh.set _
                (by have := operation.levels_positive; omega)) consume continuation each laterLaw
          have bindStep (unrecorded : Law.Slot.natural? operation = none) (execution : Option
            (Exact.Table (Semantics.Symbolic.Value operation.result))) (observes :
            Table.Product.PartialObserves (Control.Symbolic.AgreesAll operation.result) execution
              (source point)) : Table.Product.PartialObserves related
                  (Exact.Table.Algebra.tableBind
                    (Exact.Table.Algebra.tableBind execution (fun answer =>
                      Semantics.Symbolic.Run.runOps (cut := cut) (store.set next ⟨operation.result, answer⟩)
                        (next + operation.levels) rest))
                    consume)
                  ((Laws.bindContext .sfin source (Hom.comp later (Space.swap _ _))) point) := by
            apply Control.observes_partial_bind_assoc _ consume
            rw [Laws.bindContext_apply]
            refine Table.Product.observes_partial_bind observes _ _ ?_
            intro stored semantic holds
            exact afterEntry ⟨operation.result, stored⟩ semantic
              ⟨⟨stored, rfl, holds⟩,
                fun natural constant => by rw [unrecorded] at constant; cases constant⟩
          rw [Semantics.Symbolic.Run.runOps.eq_def]
          split
          · rename_i impossible
            cases impossible
          · rename_i result attributes following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            have typed := Control.uniformLaw_type slots next attributes result sourceLaw
            subst result
            simp only [Semantics.Control.runResult, ty_walk, Semantics.Control.runResultAlgebra,
              beq_self_eq_true, ite_true]
            cases separated : cut.split rest with
            | none => intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
            | some parts =>
                obtain ⟨before, terminator, after⟩ := parts
                dsimp only
                cases prefixRan : Semantics.Symbolic.Eval.evalOps (store.set next ⟨.real .unitInterval, .inr Semantics.Draw.Affine.draw⟩) (next + 1) before with
                | none => intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
                | some tree =>
                    simp only [Bind.bind, Option.bind]
                    cases mappedRan : tree.bindM (fun final =>
                        (Semantics.Symbolic.Eval.evalOp final (next + 1 + Dialect.Op.levelsOf before) terminator).map
                          (fun answers => answers.map fun entry => final.set (next + 1 + Dialect.Op.levelsOf before) entry)) with
                    | none =>
                        intro table ran; simp only [Exact.Table.Algebra.tableBind,
                          Option.bind] at ran; cases ran
                    | some mapped =>
                        simp only
                        cases integrated : Semantics.Draw.Decision.integrate (.rat 0) (.rat 1) (mapped.map fun current => store.freeze current next) with
                        | none =>
                            intro table ran; simp only [Exact.Table.Algebra.tableBind,
                              Option.bind] at ran; cases ran
                        | some table =>
                            simp only
                            have shape := cut.reconstruct rest before terminator after separated
                            rw [shape.1] at laterLaw
                            simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
                            have sameSource := Option.some.inj sourceLaw
                            subst source
                            apply Control.observes_partial_bind_assoc (table := some table) _ consume
                            intro found ran test observer compatible
                            rw [Laws.bindContext_apply]
                            change SFinite.integral target (test,
                              SFinite.bind (Laws.embed .prob _ uniformLaw) _) = _
                            rw [Control.integral_uniform_bind]
                            apply Integrate.observes_integrate_bind integrated
                              (fun final =>
                                Exact.Table.Algebra.tableBind
                                  (Semantics.Symbolic.Run.runOps (cut := cut) final
                                    (next + 1 + Dialect.Op.levelsOf before + 1) after)
                                  consume)
                              (fun sample => later (sample, point)) _ ran test observer compatible
                            intro sample
                            obtain ⟨finalSlots, finalPoint, continued, done, equal, finalAgrees,
                                finalBounded, finalFresh⟩ := uniformCorrect slots store next point
                              agrees bounded fresh before terminator after shape.2 tree mapped prefixRan mappedRan
                              target continuation later laterLaw sample
                            have hAfterLt : 2 * Dialect.Op.sizes after + 1 < bound := by
                              have smaller := cut.sizes rest separated
                              omega
                            exact (congrArg
                                (fun semanticLaw =>
                                  Table.Product.PartialObserves related
                                    (Exact.Table.Algebra.tableBind
                                      (Semantics.Symbolic.Run.runOps (cut := cut)
                                        ((mapped.map fun current => store.freeze current next).at
                                          sample.val)
                                        (next + 1 + Dialect.Op.levelsOf before + 1) after)
                                      consume)
                                    semanticLaw)
                                equal).mpr
                              ((ih _ hAfterLt).1 after (Nat.le_refl _)
                                finalAgrees finalBounded finalFresh consume continuation each done)
          · rename_i weights result attributes following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            obtain ⟨count, typed⟩ := Control.categoricalLaw_type slots next weights attributes result sourceLaw
            subst result
            simp only [Semantics.Control.runResult, ty_walk, Semantics.Control.runResultAlgebra]
            simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
            split at sourceLaw
            · rename_i nonzero
              letI : NeZero count := ⟨nonzero⟩
              obtain ⟨weightsLaw, readLaw, rfl⟩ := Option.map_eq_some_iff.mp sourceLaw
              cases readStored : store.read weights (.tensor [count] (.real .nonneg)) with
              | none => intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
              | some stored =>
                  simp only [Bind.bind, Option.bind]
                  cases converted : Semantics.Symbolic.Convert.reify (.tensor [count] (.real .nonneg)) stored with
                  | none =>
                      intro table ran; simp only [Exact.Table.Algebra.tableBind,
                        Option.bind] at ran; cases ran
                  | some concrete =>
                      simp only
                      exact bindStep rfl _
                        (Control.Symbolic.observes_partial_categorical (agrees.read readLaw readStored)
                          converted)
            · cases sourceLaw
          · rename_i scrutinee result attributes onLeft onRight following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
            split at sourceLaw
            · rename_i left right leftArgument rightArgument
              obtain ⟨value, readLaw, bodyLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
              obtain ⟨first, firstLaw, bodyLaw⟩ := Option.bind_eq_some_iff.mp bodyLaw
              obtain ⟨second, secondLaw, rfl⟩ := Option.map_eq_some_iff.mp bodyLaw
              simp only [leftArgument, rightArgument]
              cases readStored : store.read scrutinee (.sum left right) with
              | none => intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
              | some stored =>
                  try simp only [Option.bind_some]
                  have holds := agrees.read readLaw readStored
                  have hLeftLt : 2 * onLeft.size < bound := by
                    simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq, Dialect.Region.sizes] at hBound
                    omega
                  have hRightLt : 2 * onRight.size < bound := by
                    simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq, Dialect.Region.sizes] at hBound
                    omega
                  have observed : Table.Product.PartialObserves (Control.Symbolic.AgreesAll result)
                      (match (generalizing := false) stored with
                      | .inl current =>
                          Semantics.Symbolic.Run.runRegion (cut := cut) store (next + 1) onLeft ⟨left, current⟩
                            result
                      | .inr current =>
                          Semantics.Symbolic.Run.runRegion (cut := cut) store (next + 1 + onLeft.levels) onRight
                            ⟨right, current⟩ result)
                      (Meaning.Space.Operations.sumCases value first second point) := by
                    rw [Meaning.Space.Operations.sumCases_apply]
                    clear readStored
                    generalize semanticCase : value point = semanticValue at holds ⊢
                    revert holds
                    cases stored with
                    | inl current =>
                        cases semanticValue with
                        | inl semantic =>
                            intro holds
                            change Control.Symbolic.AgreesAll left current semantic at holds
                            exact (ih _ hLeftLt).2 onLeft (Nat.le_refl _)
                              (argument := left) (result := result) (next := next + 1)
                              (stored := current) (semantic := semantic) agrees
                              (bounded.mono (Nat.le_succ _)) (fresh.mono (Nat.le_succ _)) holds firstLaw
                        | inr semantic => intro holds; exact (holds (Exact.Term.rat 0).denote).elim
                    | inr current =>
                        cases semanticValue with
                        | inl semantic => intro holds; exact (holds (Exact.Term.rat 0).denote).elim
                        | inr semantic =>
                            intro holds
                            change Control.Symbolic.AgreesAll right current semantic at holds
                            exact (ih _ hRightLt).2 onRight (Nat.le_refl _)
                              (argument := right) (result := result)
                              (next := next + 1 + onLeft.levels) (stored := current)
                              (semantic := semantic) agrees (bounded.mono
                                (by omega)) (fresh.mono (by omega)) holds secondLaw
                  cases stored <;>
                    with_unfolding_all simpa only [Exact.Table.Algebra.tableBind, Dialect.Op.result, Dialect.Op.levels, Dialect.Region.levelsOf,
                      Nat.add_zero, Nat.add_assoc] using (bindStep rfl _ observed)
            · cases sourceLaw
          · rename_i values result attributes region following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            obtain ⟨shape, element, typed⟩ := Control.vmapLaw_type slots next values region attributes result sourceLaw
            subst result
            simp only [Semantics.Control.runResult, ty_walk, Semantics.Control.runResultAlgebra]
            simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
            cases argumentFound : region.argument with
            | none => simp only [argumentFound] at sourceLaw; cases sourceLaw
            | some argument =>
                simp only [argumentFound] at sourceLaw ⊢
                obtain ⟨valuesLaw, readLaw, bodyLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
                obtain ⟨body, bodyFound, rfl⟩ := Option.map_eq_some_iff.mp bodyLaw
                cases readStored : store.read values (.tensor shape argument) with
                | none => intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
                | some stored =>
                    try simp only [Option.bind_some]
                    have hRegLt : 2 * region.size < bound := by
                      simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq, Dialect.Region.sizes] at hBound
                      omega
                    have productObserved := Table.Product.observes_partial_product
                      (space := space element) (parameter := environment (Law.context slots))
                      (related := Control.Symbolic.AgreesAll element) point shape
                      (fun index =>
                        Semantics.Symbolic.Run.runRegion (cut := cut) store (next + 1) region
                          ⟨argument, stored index⟩ element)
                      (Meaning.Space.Tensor.vmapFactor valuesLaw body) (fun index =>
                        (ih _ hRegLt).2 region (Nat.le_refl _)
                          (argument := argument) (result := element) agrees
                          (bounded.mono (Nat.le_succ _)) (fresh.mono (Nat.le_succ _))
                          (fun sample => agrees.read readLaw readStored sample index) bodyFound)
                    have observed := Table.Product.observes_partial_mapRight
                      (after := Control.Symbolic.AgreesAll (.tensor shape element)) productObserved
                      (Meaning.Space.Tensor.ofEntries shape element)
                      (fun exact semantic holds sample index => holds index sample)
                    simp only [Meaning.Space.Tensor.vmapValue_apply] at bindStep
                    have finished := bindStep rfl _ observed
                    simp only [Exact.Table.Algebra.tableBind, Dialect.Op.levels,
                      Dialect.Region.levelsOf, Nat.add_zero, Semantics.Symbolic.Value] at finished
                    with_unfolding_all exact finished
          · rename_i initial result attributes region following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
            cases argumentFound : region.argument with
            | none => simp only [argumentFound] at sourceLaw; cases sourceLaw
            | some state =>
                cases boundFound : Semantics.Control.boundOf attributes with
                | none =>
                    simp only
                    intro table ran
                    first | exact ran.elim | cases ran | simp at ran
                | some count =>
                    simp only [argumentFound, Semantics.Control.loops_of_boundOf boundFound]
                      at sourceLaw
                    simp only
                    obtain ⟨start, readLaw, bodyLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
                    obtain ⟨body, bodyFound, rfl⟩ := Option.map_eq_some_iff.mp bodyLaw
                    cases readStored : store.read initial state with
                    | none =>
                        intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
                    | some stored =>
                        try simp only [Option.bind_some]
                        have hRegLt : 2 * region.size < bound := by
                          simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq, Dialect.Region.sizes] at hBound
                          omega
                        have observed := Control.Symbolic.observes_partial_stateWithin point _ body
                          (fun current semantic holds =>
                            (ih _ hRegLt).2 region (Nat.le_refl _)
                              agrees (bounded.mono (Nat.le_succ _)) (fresh.mono (Nat.le_succ _)) holds
                              bodyFound)
                          count stored (start point) (agrees.read readLaw readStored)
                        simpa only [Exact.Table.Algebra.tableBind, Dialect.Op.result, Dialect.Op.levels,
                          Dialect.Region.levelsOf, Nat.add_zero, Law.stateLaw] using
                          (bindStep rfl _ observed)
          · rename_i operands result attributes regions following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            have observed := dataChain_simulates_cps_bind
              (fun level region argument result =>
                Semantics.Symbolic.Run.runRegion (cut := cut) store level region argument result)
              (agrees (Exact.Term.rat 0).denote).reify
              (fun chosen member level high argument answer stored semantic law lawful related =>
                have hChosenLt : 2 * chosen.size < bound := by
                  have sized := Semantics.DataChain.region_size_le member
                  simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq] at hBound
                  omega
                (ih _ hChosenLt).2 chosen (Nat.le_refl _) agrees
                  (bounded.mono (Nat.le_of_succ_le high)) (fresh.mono (Nat.le_of_succ_le high))
                  related lawful)
              sourceLaw
              (fun entry =>
                Semantics.Symbolic.Run.runOps (cut := cut) (store.set next entry)
                  (next + (Dialect.Op.mk .dataChain operands result attributes regions).levels) rest)
              consume ((Space.curry (Hom.comp later (Space.swap _ _))) point)
              (fun entry semantic holds =>
                afterEntry entry semantic ⟨holds, fun natural recorded => by cases recorded⟩)
            have binding := Laws.bindContext_apply .sfin source (Hom.comp later (Space.swap _ _)) point
            change (Laws.bindContext .sfin source (Hom.comp later (Space.swap _ _))) point =
              SFinite.bind (source point) ((Space.curry (Hom.comp later (Space.swap _ _))) point) at binding
            rw [← binding] at observed
            with_unfolding_all exact observed
          · rename_i initial captures result region following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            obtain ⟨capture, element, right, positions, chain, argumentFound, positionsFound,
              chainFound, rfl⟩ := shapeChain_held sourceLaw
            simp only [argumentFound]
            cases positioned : Semantics.Data.positionsAt Dialect.carrier (.list element) with
            | none => intro table ran; simp [Exact.Table.Algebra.tableBind] at ran
            | some concrete =>
            simp only [Option.bind_some]
            cases embedded : Semantics.Symbolic.Convert.embed (.list element) concrete with
            | none => intro table ran; simp [Exact.Table.Algebra.tableBind] at ran
            | some list =>
            simp only [Option.bind_some]
            have held : Store.StoresAgreeAll (⟨next, .list element, none⟩ :: slots)
                (store.set next ⟨.list element, list⟩) (positions point, point) :=
              fun sample => (agrees sample).cons_set bounded list (positions point)
                (Convert.embed_agrees (positions_agree positionsFound positioned point) embedded)
            have hRegLt : 2 * region.size < bound := by
              simp only [Dialect.Op.sizes_cons, Dialect.Op.size_eq, Dialect.Region.sizes] at hBound
              omega
            have observed := dataChain_simulates_cps_bind
              (fun level region argument result =>
                Semantics.Symbolic.Run.runRegion (cut := cut) (store.set next ⟨.list element, list⟩) level region
                  argument result)
              (held (Exact.Term.rat 0).denote).reify
              (fun chosen member level high argument answer stored semantic law lawful related =>
                have hChosenLt : 2 * chosen.size < bound := by
                  have sized := Semantics.DataChain.region_size_le member
                  simp only [Dialect.Region.sizes] at sized
                  omega
                (ih _ hChosenLt).2 chosen (Nat.le_refl _) held
                  ((bounded.cons (Nat.lt_succ_self _) _ _).mono high)
                  ((fresh.set _ (Nat.lt_succ_self _)).mono high) related lawful)
              chainFound
              (fun entry =>
                Semantics.Symbolic.Run.runOps (cut := cut) (store.set next entry)
                  (next + (Dialect.Op.mk .shapeChain [initial, captures] result [] [region]).levels)
                  rest)
              consume ((Space.curry (Hom.comp later (Space.swap _ _))) point)
              (fun entry semantic holds =>
                afterEntry entry semantic ⟨holds, fun natural recorded => by cases recorded⟩)
            have binding := Laws.bindContext_apply .sfin
              (Hom.comp chain (Space.pair positions (Hom.identity _)))
              (Hom.comp later (Space.swap _ _)) point
            change (Laws.bindContext .sfin (Hom.comp chain (Space.pair positions (Hom.identity _)))
                (Hom.comp later (Space.swap _ _))) point =
              SFinite.bind (chain (positions point, point))
                ((Space.curry (Hom.comp later (Space.swap _ _))) point) at binding
            rw [← binding] at observed
            with_unfolding_all exact observed
          · rename_i result attributes following same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst operation
            subst following
            dsimp only [Dialect.Op.result] at *
            change Hom (environment (Law.context slots)) (laws .sfin (space result)) at source
            change Hom (Space.product (space result) (environment (Law.context slots)))
              (laws .sfin target) at later
            simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
            have sameSource := Option.some.inj sourceLaw
            subst source
            intro table ran
            cases Option.some.inj ran
            intro test observer _
            rw [Laws.bindContext_apply]
            change SFinite.integral target (test, SFinite.bind (SFinite.zero _) _) = _
            rw [SFinite.zero_bind, SFinite.integral_apply, SFinite.zero_val, lintegral_zero_measure]
            rfl
          · rename_i selected following noUniform noCategorical noCase noVmap noState noList noShape noFail same
            obtain ⟨headEq, tailEq⟩ := List.cons.inj same
            subst selected
            subst following
            cases evaluated : Semantics.Symbolic.Run.ordinary store next operation with
            | none => intro table ran; simp [Exact.Table.Algebra.tableBind, Option.bind_none] at ran
            | some entry =>
                try simp only [Option.bind_some]
                obtain ⟨tree, selectedTree, _⟩ := Option.bind_eq_some_iff.mp evaluated
                rw [Sound.opLaw_quiet .sfin slots next operation
                    (Quiet.evalOp_quiet selectedTree)] at sourceLaw
                obtain ⟨pure, pureLaw, rfl⟩ := Option.map_eq_some_iff.mp sourceLaw
                rw [Sound.bindContext_unit]
                exact afterEntry entry (pure point)
                  (Control.Symbolic.ordinary_simulates payloadCorrect recordedCorrect operation agrees
                    bounded fresh pureLaw evaluated)
    · intro region hBound slots store next argument result point agrees bounded fresh stored
        semantic related law lawful
      unfold Law.regionLaw at lawful
      unfold Semantics.Symbolic.Run.runRegion
      have hBodyLt : 2 * Dialect.Op.sizes region.body + 1 < bound := by
        rw [Dialect.Region.size_eq] at hBound
        omega
      have observed := (ih _ hBodyLt).1 region.body (Nat.le_refl _)
        (slots := ⟨next, argument, none⟩ :: slots) (point := (semantic, point))
        (agrees.cons_set bounded stored semantic related) (bounded.cons (Nat.lt_succ_self _) _ _)
        (fresh.set _ (Nat.lt_succ_self _))
        (fun final => (final.read region.result result).map Exact.Table.dirac) _
        (fun final level current currentPoint value held found =>
          Control.Symbolic.observes_partial_read held found)
        lawful
      simp only [Exact.Table.Algebra.tableBind, Nat.succ_eq_add_one] at observed
      with_unfolding_all exact observed

theorem runOps_simulates (payloadCorrect : Eval.Interface.PayloadCorrect)
    (recordedCorrect : Eval.Interface.RecordedCorrect)
    (uniformCorrect : Uniform.Interface.UniformPrefixCorrect) (cut : Semantics.Control.UniformCut)
    (operations : List Dialect.Op)
    {slots : Law.Slots} {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (fresh : Store.Fresh store next) {α : Type} {target : Space SFinite.realSource}
    {related : α → target.Carrier → Prop}
    (consume : Semantics.Symbolic.Value.Store → Option (Exact.Table α))
    (continuation : (final : Law.Slots) →
      Nat →
      Option (Hom (environment (Law.context final)) (laws .sfin target)))
    (each : ∀ final level stored semantic law,
      Store.StoresAgreeAll final stored semantic →
        continuation final level = some law →
        Table.Product.PartialObserves related (consume stored) (law semantic))
    {law : Hom (environment (Law.context slots)) (laws .sfin target)}
    (lawful : Law.opsLaw .sfin slots next operations continuation = some law) :
    Table.Product.PartialObserves related
      (Exact.Table.Algebra.tableBind (Semantics.Symbolic.Run.runOps (cut := cut) store next operations) consume)
      (law point) :=
  (simulates_bounded payloadCorrect recordedCorrect uniformCorrect cut
    (2 * Dialect.Op.sizes operations + 1)).1 operations (Nat.le_refl _)
    agrees bounded fresh consume continuation each lawful

theorem runRegion_simulates (payloadCorrect : Eval.Interface.PayloadCorrect)
    (recordedCorrect : Eval.Interface.RecordedCorrect)
    (uniformCorrect : Uniform.Interface.UniformPrefixCorrect) (cut : Semantics.Control.UniformCut)
    (region : Dialect.Region)
    {slots : Law.Slots} {store : Semantics.Symbolic.Value.Store} {next : Nat} {argument result : Ty}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (fresh : Store.Fresh store next) {stored : Semantics.Symbolic.Value argument}
    {semantic : (space argument).Carrier}
    (related : Control.Symbolic.AgreesAll argument stored semantic)
    {law : Hom (environment (argument :: Law.context slots)) (laws .sfin (space result))}
    (lawful : Law.regionLaw .sfin slots next region argument result = some law) :
    Table.Product.PartialObserves (Control.Symbolic.AgreesAll result)
      (Semantics.Symbolic.Run.runRegion (cut := cut) store next region ⟨argument, stored⟩ result)
      (law (semantic, point)) :=
  (simulates_bounded payloadCorrect recordedCorrect uniformCorrect cut
    (2 * region.size)).2 region (Nat.le_refl _)
    agrees bounded fresh related lawful

end RePPL.Choir.Law.Symbolic.Run.Simulation
