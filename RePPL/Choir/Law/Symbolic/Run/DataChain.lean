module

public import RePPL.Choir.Semantics.Symbolic.Run
public import RePPL.Choir.Law.Symbolic.Stable
public import RePPL.Choir.Law.Table.Read
public import RePPL.Choir.Law.Table.Product

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types Probability.QuasiBorel

namespace Law.Symbolic.Run.DataChain

noncomputable def iterationKernel {parameter : Space randomSource} {element state : Ty}
    (point : parameter.Carrier)
    (body : Hom (Space.product (space (.product element state)) parameter)
      (laws .sfin (space state))) :
    List (space element).Carrier → Hom (space state) (laws .sfin (space state))
  | [] => Laws.unit .sfin _
  | head :: tail =>
      Laws.bindContext .sfin
        (Hom.comp body
          (Space.pair (Space.pair (Hom.constant _ _ head) (Hom.identity _))
            (Hom.constant _ _ point)))
        (Hom.comp (iterationKernel point body tail) (Space.second _ _))

theorem iterationKernel_cons {parameter : Space randomSource} {element state : Ty}
    (point : parameter.Carrier)
    (body : Hom (Space.product (space (.product element state)) parameter)
      (laws .sfin (space state)))
    (head : (space element).Carrier) (tail : List (space element).Carrier)
    (current : (space state).Carrier) :
    iterationKernel point body (head :: tail) current =
      SFinite.bind (body ((head, current), point)) (iterationKernel point body tail) := by
  rw [iterationKernel, Laws.bindContext_apply]
  change SFinite.bind _ _ = SFinite.bind _ _
  congr 1

theorem read_present {store : Dialect.Value.Store} {level : Nat} {ty : Ty}
    {value : Dialect.Value ty} (read : store.read level ty = some value) :
    store level = some ⟨ty, value⟩ := by
  unfold Dialect.Value.Store.read at read
  split at read
  · cases read
  · rename_i entry present
    obtain ⟨entryTy, entryValue⟩ := entry
    split at read
    · rename_i same
      dsimp only at same
      subst same
      cases read
      exact present
    · cases read

theorem listSites :
    (List.range Syntax.List.Declaration.children.length).flatMap (fun sort =>
        (List.finRange (Children.ctors Syntax.List.Declaration.children sort).length).map
          fun ctor => (⟨sort, ctor⟩ : Semantics.DataChain.Site Syntax.List.Declaration.children)) =
      [⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩] := by
  first
    | rfl
    | decide +kernel

theorem listChain_offset {element : Ty}
    (spec : Semantics.DataChain.Spec Syntax.List.Declaration.children
      (Syntax.List.Declaration.fields element))
    (nilFree : spec.regions 0 ⟨0, by decide⟩ = none) :
    spec.regionOffset ⟨0, ⟨1, by decide⟩⟩ = 0 := by
  have sites : spec.sites = [⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩] := listSites
  unfold Semantics.DataChain.Spec.regionOffset Semantics.DataChain.Spec.preceding
  rw [sites]
  show Dialect.Region.levelsOf
      (([⟨0, ⟨0,
              by decide⟩⟩] : List
                (Semantics.DataChain.Site Syntax.List.Declaration.children)).filterMap
        fun before => spec.regions before.sort before.ctor) = 0
  simp only [List.filterMap_cons, nilFree, List.filterMap_nil, Dialect.Region.levelsOf]

theorem listChain_eval {element : Ty}
    (operation : Semantics.DataChain.Operation Syntax.List.Declaration.children
      (Syntax.List.Declaration.fields element))
    (interpret : Semantics.DataChain.Interpreter Syntax.List.Declaration.children)
    (store : Dialect.Value.Store)
    {root : Dialect.Value (.data Syntax.List.Declaration.children
      (Syntax.List.Declaration.fields element) operation.spec.rootSort)}
    {initial : Dialect.Value operation.spec.state} {captured : Dialect.Value operation.spec.capture}
    (supported : operation.spec.supported (fun _ => true) (fun _ => true) = true)
    (rootRead : store.read operation.root
        (.data Syntax.List.Declaration.children (Syntax.List.Declaration.fields element)
          operation.spec.rootSort) = some root)
    (initialRead : store.read operation.initial operation.spec.state = some initial)
    (captureRead : store.read operation.captures operation.spec.capture = some captured) :
    operation.eval (fun _ => true) (fun _ => true) interpret store =
      Semantics.DataChain.run operation.spec interpret captured root initial := by
  simp [Semantics.DataChain.Operation.eval, supported, rootRead, initialRead, captureRead]

theorem observes_partial_listChain {parameter : Space randomSource} {element : Ty}
    (spec : Semantics.DataChain.Spec Syntax.List.Declaration.children
      (Syntax.List.Declaration.fields element))
    (interpret : Semantics.DataChain.Interpreter Syntax.List.Declaration.children)
    (captured : Dialect.Value spec.capture) (point : parameter.Carrier)
    (body : Hom (Space.product (space (.product element spec.state)) parameter)
      (laws .sfin (space spec.state)))
    (each : ∀ (head : Dialect.Value element) semanticHead current semanticCurrent,
      Table.Relation.Agrees element head semanticHead →
        Table.Relation.Agrees spec.state current semanticCurrent →
        Table.Product.PartialObserves (Table.Relation.Agrees spec.state)
          (Semantics.DataChain.step spec interpret captured 0 ⟨1,
              by decide⟩ head current) (body ((semanticHead, semanticCurrent), point))) :
    ∀ (semanticList : List (space element).Carrier) (tree : Dialect.Value (.list element)),
      Table.Relation.Agrees (.list element) tree (Meaning.FirstOrder.List.encode semanticList) →
        ∀ current semanticCurrent,
          Table.Relation.Agrees spec.state current semanticCurrent →
            Table.Product.PartialObserves (Table.Relation.Agrees spec.state)
              (Semantics.DataChain.run spec interpret captured tree current)
              (iterationKernel point body semanticList semanticCurrent) := by
  intro semanticList
  induction semanticList with
  | nil =>
      intro tree related current semanticCurrent holds
      rw [Meaning.FirstOrder.List.encode_nil] at related
      simp only [Table.Relation.Agrees, Table.Agreement] at related
      cases related with
      | node _ fieldRelated childrenRelated =>
          rw [Semantics.DataChain.run_leaf spec interpret captured 0 _ rfl]
          exact Table.Product.observes_partial_return holds
  | cons head tail induction =>
      intro tree related current semanticCurrent holds
      rw [Meaning.FirstOrder.List.encode_cons] at related
      simp only [Table.Relation.Agrees, Table.Agreement] at related
      cases related with
      | node _ fieldRelated childrenRelated =>
          rw [Semantics.DataChain.run_unary spec interpret captured 0 _ rfl, iterationKernel_cons]
          have observed := Table.Product.observes_partial_bind (each _ head current semanticCurrent
              (by
                first
                  | exact fieldRelated
                  | simpa only [Syntax.List.Declaration.fields, Table.Agreement.AgreementFields, Table.Agreement.AgreementFieldList] using
                      fieldRelated) holds) _ (iterationKernel point body tail)
            (fun next semanticNext nextHolds =>
              induction _
                (by
                  simp only [Table.Relation.Agrees, Table.Agreement]; exact childrenRelated
                    ⟨0, by decide⟩)
                next semanticNext nextHolds)
          exact observed

theorem iterateLaw_kernel {parameter : Space randomSource} {element state : Ty}
    (values : Hom parameter (space (.list element))) (start : Hom parameter (space state))
    (body : Hom (Space.product (space (.product element state)) parameter)
      (laws .sfin (space state)))
    (point : parameter.Carrier) :
    Law.iterateLaw .sfin values start body point =
      iterationKernel point body (Meaning.FirstOrder.List.decode (values point)) (start point) := by
  change (Law.listFoldValue (parameter := parameter) (element := element)
    (result := .arrow state (.thunk .sfin state)) _ _) (values point, point) (start point) = _
  rw [Law.listFoldValue_apply (element := element) (result := .arrow state (.thunk .sfin state))]
  generalize Meaning.FirstOrder.List.decode (values point) = elements
  generalize start point = current
  induction elements generalizing current with
  | nil => rfl
  | cons head tail induction =>
      rw [iterationKernel_cons]
      simp only [List.foldr_cons, Space.curry_apply, Laws.bindContext_apply]
      congr 1
      all_goals first
        | rfl
        | (apply Hom.ext; intro next
           simpa only [Space.curry_apply, Hom.comp_apply,
             Space.evaluate, Space.first, Space.second, Space.pair] using induction next)

end Law.Symbolic.Run.DataChain

namespace Law.Symbolic.Run.DataChain

abbrev RegionRunner :=
  Nat →
    Dialect.Region →
    Semantics.Symbolic.Value.Entry →
    (result : Ty) →
    Option (Exact.Table (Semantics.Symbolic.Value result))

def dataChainRunCPS {α : Type} (run : RegionRunner) (store : Semantics.Symbolic.Value.Store)
    (next : Nat) (raw : Dialect.Op) (regions : List Dialect.Region)
    (consume : Semantics.Symbolic.Value.Entry → Option (Exact.Table α)) : Option (Exact.Table α) :=
  (Semantics.DataChain.decode store.reify raw).bind fun decoded =>
    (decoded.operation.eval (fun _ => true) (fun _ => true) (fun site region argument result =>
          if _member : region ∈ regions then do
            let symbolic ← Semantics.Symbolic.Value.Entry.embed argument
            let measure ← run (next + 1 + decoded.operation.spec.regionOffset site) region symbolic
              result
            Exact.Table.Bind.bindTable? measure fun answer =>
              (Semantics.Symbolic.Convert.reify result answer).map Exact.Table.dirac
          else none) store.reify).bind fun measure =>
            Exact.Table.Bind.bindTable? measure fun answer =>
              (Semantics.Symbolic.Convert.embed decoded.operation.spec.state answer).bind
                fun symbolic => consume ⟨decoded.operation.spec.state, symbolic⟩

theorem observes_partial_reify {result : Ty}
    {table : Option (Exact.Table (Semantics.Symbolic.Value result))}
    {law : SFinite.Law (space result)}
    (observed : Table.Product.PartialObserves
      (fun value point => ∀ sample, Symbolic.Agrees sample result value point) table law) :
    Table.Product.PartialObserves (Table.Relation.Agrees result)
      (Exact.Table.Algebra.tableBind table fun value =>
        (Semantics.Symbolic.Convert.reify result value).map Exact.Table.dirac)
      law := by
  rw [← SFinite.bind_unit law]
  refine Table.Product.observes_partial_bind observed _ (Laws.unit .sfin _) ?_
  intro value point holds found defined
  obtain ⟨concrete, converted, rfl⟩ := Option.map_eq_some_iff.mp defined
  exact Table.Product.observes_return
    (Convert.reify_agrees (holds ((Exact.Term.rat 0).denote)) converted)

theorem observes_partial_embed_bind {α : Type} {target : Space SFinite.realSource}
    {related : α → target.Carrier → Prop} {result : Ty}
    {table : Option (Exact.Table (Dialect.Value result))} {law : SFinite.Law (space result)}
    (observed : Table.Product.PartialObserves (Table.Relation.Agrees result) table law)
    (consume : Semantics.Symbolic.Value.Entry → Option (Exact.Table α))
    (kernel : Hom (space result) (SFinite.object target))
    (eachReturn : ∀ entry semantic,
      (∃ value,
          entry = (⟨result, value⟩ : Semantics.Symbolic.Value.Entry) ∧
            ∀ sample, Symbolic.Agrees sample result value semantic) →
        Table.Product.PartialObserves related (consume entry) (kernel semantic)) :
    Table.Product.PartialObserves related
      (Exact.Table.Algebra.tableBind table fun value =>
        (Semantics.Symbolic.Convert.embed result value).bind fun symbolic =>
          consume ⟨result, symbolic⟩)
      (SFinite.bind law kernel) := by
  refine Table.Product.observes_partial_bind observed _ kernel ?_
  intro value point holds found defined
  obtain ⟨symbolic, converted, defined⟩ := Option.bind_eq_some_iff.mp defined
  exact eachReturn ⟨result, symbolic⟩ point
    ⟨symbolic, rfl, fun sample => Convert.embed_agrees holds converted⟩ found defined

theorem dataChain_simulates_cps {α : Type} {target : Space SFinite.realSource}
    {related : α → target.Carrier → Prop} (run : RegionRunner) {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Table.Store.StoresAgree slots store.reify point) {operands : List Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)} {regions : List Dialect.Region}
    (each : ∀ chosen,
      chosen ∈ regions →
        ∀ later,
          next + 1 ≤ later →
            ∀ argument answer stored semantic
              (law : Hom (environment (argument :: Law.context slots)) (laws .sfin (space answer))),
              Law.regionLaw .sfin slots later chosen argument answer = some law →
                (∀ sample, Symbolic.Agrees sample argument stored semantic) →
                Table.Product.PartialObserves
                  (fun value point => ∀ sample, Symbolic.Agrees sample answer value point)
                  (run later chosen ⟨argument, stored⟩ answer) (law (semantic, point)))
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (sourceLaw : Law.opLaw .sfin slots next (.mk .dataChain operands result attributes regions) =
      some law)
    (consume : Semantics.Symbolic.Value.Entry → Option (Exact.Table α))
    (kernel : Hom (space result) (SFinite.object target))
    (eachReturn : ∀ entry semantic,
      (∃ value,
          entry = (⟨result, value⟩ : Semantics.Symbolic.Value.Entry) ∧
            ∀ sample, Symbolic.Agrees sample result value semantic) →
        Table.Product.PartialObserves related (consume entry) (kernel semantic)) :
    Table.Product.PartialObserves related
      (dataChainRunCPS run store next (.mk .dataChain operands result attributes regions) regions
        consume)
      (SFinite.bind (law point) kernel) := by
  rcases operands with _ | ⟨values, _ | ⟨initial, _ | ⟨captures, _ | ⟨extra, more⟩⟩⟩⟩ <;>
    rcases regions with _ | ⟨region, _ | ⟨other, others⟩⟩ <;>
    simp only [Law.opLaw.eq_def, Dialect.Op.result] at sourceLaw
  all_goals (try cases sourceLaw)
  split at sourceLaw
  · next capture element right argumentFound =>
    obtain ⟨list, listLaw, sourceLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
    obtain ⟨start, startLaw, sourceLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
    obtain ⟨captured, capturedLaw, sourceLaw⟩ := Option.bind_eq_some_iff.mp sourceLaw
    obtain ⟨step, stepLaw, rfl⟩ := Option.map_eq_some_iff.mp sourceLaw
    unfold dataChainRunCPS
    cases decodedFound : Semantics.DataChain.decode store.reify
        (Dialect.Op.mk .dataChain [values, initial, captures] result [] [region]) with
    | none => intro table ran; simp at ran
    | some decoded =>
    simp only [Option.bind_some]
    obtain ⟨children, fields, ⟨⟨rootSort, state, capture', regions⟩, root, initial', captures'⟩,
      shape, roundtrip⟩ := decoded
    injection roundtrip with _ operandsEq stateEq _ regionsEq
    injection operandsEq with rootEq operandsEq
    injection operandsEq with initialEq operandsEq
    injection operandsEq with capturesEq
    dsimp only at rootEq initialEq capturesEq stateEq regionsEq
    subst root
    subst initial'
    subst captures'
    subst state
    cases rootRead : store.reify.read values (.data children fields rootSort) with
    | none =>
      intro table ran
      simp [Semantics.DataChain.Operation.eval, rootRead] at ran
    | some rootValue =>
    cases initialRead : store.reify.read initial result with
    | none =>
      intro table ran
      simp [Semantics.DataChain.Operation.eval, rootRead, initialRead] at ran
    | some initialValue =>
    cases captureRead : store.reify.read captures capture' with
    | none =>
      intro table ran
      simp [Semantics.DataChain.Operation.eval, rootRead, initialRead, captureRead] at ran
    | some capturedValue =>
    obtain ⟨listValue, listEntry, listAgrees⟩ :=
      agrees.readEntry listLaw (read_present rootRead)
    injection listEntry with tyEq valueEq
    injection tyEq with childrenEq fieldsEq sortEq
    subst children
    have fieldsSame := eq_of_heq fieldsEq
    subst fields
    subst rootSort
    have valueSame := eq_of_heq valueEq
    subst rootValue
    obtain ⟨capturedStored, captureEntry, capturedAgrees⟩ :=
      agrees.readEntry capturedLaw (read_present captureRead)
    injection captureEntry with captureEq capturedEq
    subst capture'
    have capturedSame := eq_of_heq capturedEq
    subst capturedValue
    have initialAgrees := agrees.read startLaw initialRead
    have nilFree : regions 0 ⟨0, by decide⟩ = none := by
      have unary := Semantics.DataChain.Spec.unary_region _ shape ⟨0, ⟨0, by decide⟩⟩
      cases found : regions 0 ⟨0, by decide⟩ with
      | none => rfl
      | some chosen =>
        first
          | (simp only [found, Option.isSome_some] at unary; exact absurd unary (by decide))
          | simp [found] at unary
    have offset := listChain_offset (⟨0, result, capture, regions⟩ :
      Semantics.DataChain.Spec Syntax.List.Declaration.children (Syntax.List.Declaration.fields element)) nilFree
    rw [listChain_eval _ _ store.reify shape rootRead initialRead captureRead]
    apply observes_partial_embed_bind (consume := consume) (kernel := kernel)
    rotate_left
    · exact eachReturn
    have observed := observes_partial_listChain
      (parameter := environment (Law.context slots))
      (⟨0, result, capture, regions⟩ :
        Semantics.DataChain.Spec Syntax.List.Declaration.children (Syntax.List.Declaration.fields element))
      (fun site chosen argument answer =>
        if _member : chosen ∈ [region] then do
          let symbolic ← Semantics.Symbolic.Value.Entry.embed argument
          let measure ← run (next + 1 + Semantics.DataChain.Spec.regionOffset
            (⟨0, result, capture, regions⟩ :
              Semantics.DataChain.Spec Syntax.List.Declaration.children (Syntax.List.Declaration.fields element)) site)
            chosen symbolic answer
          Exact.Table.Bind.bindTable? measure fun value =>
            (Semantics.Symbolic.Convert.reify answer value).map Exact.Table.dirac
        else none)
      capturedStored point
      (Hom.comp step (Space.pair
        (Space.pair (Hom.comp captured (Space.second _ _)) (Space.first _ _))
        (Space.second _ _)))
      (fun head semanticHead current semanticCurrent headAgrees currentAgrees found defined => by
        unfold Semantics.DataChain.step at defined
        obtain ⟨chosen, chosenFound, defined⟩ := Option.bind_eq_some_iff.mp defined
        dsimp only at defined
        split at defined
        · split at defined
          · rename_i member
            rw [List.mem_singleton] at member
            subst chosen
            rw [offset, Nat.add_zero] at defined
            obtain ⟨symbolic, embedded, defined⟩ := Option.bind_eq_some_iff.mp defined
            have symbolicAgrees : ∃ value,
                symbolic = (⟨.product capture (.product element result), value⟩ : Semantics.Symbolic.Value.Entry) ∧
                  ∀ sample, Symbolic.Agrees sample
                    (.product capture (.product element result)) value
                    (captured point, semanticHead, semanticCurrent) := by
              obtain ⟨value, converted, rfl⟩ := Option.map_eq_some_iff.mp embedded
              exact ⟨value, rfl, fun sample => Convert.embed_agrees
                (ty := .product capture (.product element result))
                ⟨capturedAgrees, headAgrees, currentAgrees⟩ converted⟩
            obtain ⟨symbolicValue, rfl, symbolicAgrees⟩ := symbolicAgrees
            exact observes_partial_reify
              (each region (List.mem_singleton_self _) (next + 1) (Nat.le_refl _)
                (.product capture (.product element result)) result symbolicValue
                (captured point, semanticHead, semanticCurrent) step stepLaw symbolicAgrees)
              found defined
          · cases defined
        · cases defined)
      (Meaning.FirstOrder.List.decode (list point)) listValue
      (by rw [Meaning.FirstOrder.List.encode_decode]; exact listAgrees)
      initialValue (start point) initialAgrees
    rw [← iterateLaw_kernel list start _ point] at observed
    exact observed
  · cases sourceLaw

end Law.Symbolic.Run.DataChain

end RePPL.Choir
