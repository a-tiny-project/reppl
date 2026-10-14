import RePPL.Choir.Law.Sound
import Trust.Claim

/-! The forward fold preserves the law.

A forward fold, `foldM`'s force of its continuation, lowers to one
`church.list_iterate` whose region runs the step at the pair of the element and
the state. Its law is the fold's meaning read as an s-finite law.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Probability
open RePPL.Ch.Finite (PartialRenaming.lift)

/-! ### Meaning -/

/-- The interpretation gives every lowered phrase a meaning: the lowering
refuses every constructor whose meaning has a side condition. -/
@[trust_claim] theorem interpretable_of_lowered {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    Interpretable phrase := by
  induction phrase <;>
    simp_all [Interpretable, denote, Phrase.lowered, Denotation.map, Denotation.map2,
      Denotation.map3, Denotation.total]

/-! ### Removing a binder nothing reads -/

/-- A partial renaming defined at every variable of total type. -/
def TotalDefined {source target : Ctx} (reading : Finite.PartialRenaming source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), ty.total = true → (reading boundVar).isSome = true

theorem TotalDefined.lift {source target : Ctx} {bound : Ty}
    {reading : Finite.PartialRenaming source target} (defined : TotalDefined reading) :
    TotalDefined (PartialRenaming.lift (bound := bound) reading) := by
  intro ty boundVar total
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      show (Var.tail <$> reading boundVar).isSome = true
      simpa using defined boundVar total

theorem TotalDefined.isSome {source target : Ctx}
    {reading : Finite.PartialRenaming source target} (defined : TotalDefined reading) {ty : Ty}
    (boundVar : Var source ty) (total : ty.total = true) : (reading boundVar).isSome = true :=
  defined boundVar total

theorem isSome_map {α β : Type} (function : α → β) (option : Option α) :
    (function <$> option).isSome = option.isSome := by
  cases option <;> rfl

theorem isSome_seq {α β : Type} (function : Option (α → β)) (option : Option α) :
    (function <*> option).isSome = (function.isSome && option.isSome) := by
  cases function <;> cases option <;> rfl

/-- A partial renaming defined at every variable of total type renames every
lowered phrase. -/
theorem renameOption_lowered {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (lowered : phrase.lowered = true) :
    ∀ {target : Ctx} (reading : Finite.PartialRenaming source target), TotalDefined reading →
      (Finite.renameOption phrase reading).isSome = true := by
  induction phrase <;> intro target reading defined <;> revert lowered <;>
    simp only [Phrase.lowered, Bool.and_eq_true, Bool.false_eq_true, and_imp, false_implies] <;>
    intros <;>
    simp only [Finite.renameOption, isSome_map, isSome_seq, Bool.and_eq_true,
      Option.isSome_some] <;>
    (try repeat' apply And.intro) <;>
    solve_by_elim only [*, TotalDefined.isSome, TotalDefined.lift]

/-- Dropping the newest binder is defined at every variable of total type when
that binder's type is not total. -/
theorem dropping_defined {context : Ctx} {bound : Ty} (partial_ : bound.total = false) :
    TotalDefined (Finite.dropping (context := context) (bound := bound)) := by
  intro ty boundVar total
  cases boundVar with
  | head => rw [partial_] at total; cases total
  | tail _ => rfl

/-! ### The fold's law -/

/-- A forward fold's law, read at a point, is a fold of laws over the list: the
end of the list is the Dirac law of the state, and each element binds the step's
law into the rest. -/
theorem iterateLaw_embed {parameter : QuasiBorel.Space randomSource} {element state : Ty}
    (values : QuasiBorel.Hom parameter (space (.list element)))
    (start : QuasiBorel.Hom parameter (space state))
    (step : QuasiBorel.Hom (QuasiBorel.Space.product (space (.product element state)) parameter)
      (laws .sfin (space state)))
    (point : parameter.Carrier)
    (fold : List (space element).Carrier → (space state).Carrier →
      (laws .prob (space state)).Carrier)
    (nil : ∀ current, Laws.embed .prob (space state) (fold [] current) = Laws.unit .sfin (space state) current)
    (cons : ∀ head tail current (kernel : QuasiBorel.Hom (space state) (laws .sfin (space state))),
      (∀ next, kernel next = Laws.embed .prob (space state) (fold tail next)) →
      Laws.embed .prob (space state) (fold (head :: tail) current) =
        Laws.bind .sfin (step ((head, current), point)) kernel) :
    iterateLaw .sfin values start step point =
      Laws.embed .prob (space state) (fold (values point) (start point)) := by
  show QuasiBorel.Space.listFoldAt
      (result := QuasiBorel.Space.exponential (space state) (laws .sfin (space state))) _ _
      (values point) point (start point) = _
  generalize start point = current
  generalize values point = elements
  induction elements generalizing current with
  | nil => exact (nil current).symm
  | cons head tail induction =>
      rw [cons head tail current _ fun next => induction next]
      simp only [QuasiBorel.Space.listFoldAt_apply, List.foldr_cons,
        QuasiBorel.Space.curry_apply, Laws.bindContext_apply]
      congr 1
      all_goals first
        | rfl
        | (apply QuasiBorel.Hom.ext; intro next; rfl)

/-- The end of a fold returns its state. -/
theorem embed_retAt_zero {context : Ctx} {bound : Ty} {grade : Grade}
    (body : Phrase (bound :: context) (.code grade bound)) (atZero : IsRetAt 0 body = true)
    (interpretable : Interpretable body) (point : (space bound).Carrier)
    (input : (environment context).Carrier) :
    Laws.embed grade (space bound) (interpret body interpretable (point, input)) =
      Laws.unit .sfin (space bound) point := by
  cases body with
  | ret value =>
      cases value with
      | var boundVar =>
          cases boundVar with
          | head =>
              show Laws.embed .prob (space bound) (Laws.unit .prob (space bound) point) = _
              rw [Laws.embed_unit]
              rfl
          | tail _ => simp [IsRetAt, IsVarAt, varIndex] at atZero
      | _ => simp [IsRetAt, IsVarAt] at atZero
  | _ => simp [IsRetAt] at atZero

theorem embed_unitAt_zero {context : Ctx} {bound : Ty} {grade : Grade}
    (body : Phrase (bound :: context) (.code grade bound)) (atZero : IsUnitAt 0 body = true)
    (interpretable : Interpretable body) (point : (space bound).Carrier)
    (input : (environment context).Carrier) :
    Laws.embed grade (space bound) (interpret body interpretable (point, input)) =
      Laws.unit .sfin (space bound) point := by
  cases body with
  | ret value =>
      exact embed_retAt_zero (.ret value) atZero interpretable point input
  | lift inner =>
      exact embed_retAt_zero inner atZero interpretable point input
  | _ => simp [IsUnitAt] at atZero

theorem embed_foldDone {context : Ctx} {state : Ty} {grade : Grade}
    (done : Phrase context (.val (.arrow state (.thunk grade state))))
    (shape : IsFoldDone done = true) (interpretable : Interpretable done)
    (input : (environment context).Carrier) (point : (space state).Carrier) :
    Laws.embed grade (space state) (interpret done interpretable input point) = Laws.unit .sfin (space state) point := by
  cases done with
  | lam body =>
      cases body with
      | thunk body =>
          simp only [IsFoldDone, UnderLam, UnderThunk] at shape
          exact embed_unitAt_zero body shape interpretable point input
      | _ => simp [IsFoldDone, UnderLam, UnderThunk] at shape
  | _ => simp [IsFoldDone, UnderLam] at shape

/-- A fold's step resumes the rest of the fold at the state it leaves. -/
theorem interpret_resume {context : Ctx} {element state : Ty} {grade : Grade}
    (rest : Phrase (state :: state :: .arrow state (.thunk grade state) :: element :: context)
      (.code grade state))
    (resumes : IsResumeAt 2 0 rest = true) (interpretable : Interpretable rest)
    (next current : (space state).Carrier)
    (continuation : (space (.arrow state (.thunk grade state))).Carrier)
    (head : (space element).Carrier) (input : (environment context).Carrier) :
    interpret rest interpretable (next, current, continuation, head, input) = continuation next := by
  cases rest with
  | force value =>
      cases value with
      | app function argument =>
          simp only [IsResumeAt, IsAppAt, Bool.and_eq_true] at resumes
          obtain ⟨atTwo, atZero⟩ := resumes
          cases function with
          | var boundVar =>
              cases argument with
              | var argumentVar =>
                  cases argumentVar with
                  | head =>
                      cases boundVar with
                      | tail boundVar =>
                          cases boundVar with
                          | tail boundVar =>
                              cases boundVar with
                              | head => rfl
                              | tail _ => simp [IsVarAt, varIndex] at atTwo
                  | tail _ => simp [IsVarAt, varIndex] at atZero
              | _ => simp [IsVarAt] at atZero
          | _ => simp [IsVarAt] at atTwo
      | _ => simp [IsResumeAt, IsAppAt] at resumes
  | _ => simp [IsResumeAt] at resumes

/-! ### The lowering -/

/-- Binding a law into the Dirac law of its own result is the law. -/
theorem bindContext_unit_first (grade : Grade) {parameter domain : QuasiBorel.Space randomSource}
    (law : QuasiBorel.Hom parameter (laws grade domain)) :
    Laws.bindContext grade law
        (QuasiBorel.Hom.comp
          (QuasiBorel.Hom.comp (Laws.unit grade domain) (QuasiBorel.Space.first domain parameter))
          (QuasiBorel.Space.swap _ _)) = law := by
  apply QuasiBorel.Hom.ext
  intro point
  rw [Laws.bindContext_apply]
  exact Laws.bind_unit grade _

variable {budget : Nat}

theorem opLaw_iterate (slots : Slots) (next initial values : Nat) (element state : Ty)
    (attributes : List (String × Attr)) (ops : List Op) (level : Nat) :
    opLaw .sfin slots next (.mk .listIterate [initial, values] state attributes
        [.mk (some (.product element state)) ops level]) =
      (read slots values (.list element)).bind fun list =>
        (read slots initial state).bind fun start =>
          (regionLaw .sfin slots (next + 1) (.mk (some (.product element state)) ops level)
            (.product element state) state).map fun step => iterateLaw .sfin list start step := by
  rw [opLaw.eq_def]
  try rfl

/-- A forward fold lowers its list, its start, then one operation around a
region that projects the pair of the element and the state and runs the step. -/
theorem emit_iterate {context : Ctx} {element state result after : Ty} {left right : Grade}
    (step : Code (state :: .arrow state (.thunk (Grade.join left right) result) :: element :: context)
      left after)
    (rest : Code (after :: state :: .arrow state (.thunk (Grade.join left right) result) ::
      element :: context) right result)
    (done : Val context (.arrow state (.thunk (Grade.join left right) result)))
    (values : Val context (.list element)) (start : Val context state) (scope : List Nat)
    (next : Nat) :
    emit budget (Phrase.force
        (.app (.listFold (.lam (.lam (.lam (.thunk (.bind step rest))))) done values) start))
        scope next =
      ((emit budget start scope (emit budget values scope next).2.2).2.2,
        (emit budget values scope next).2.1 ++
          (emit budget start scope (emit budget values scope next).2.2).2.1 ++
          [.mk .listIterate [(emit budget start scope (emit budget values scope next).2.2).1,
              (emit budget values scope next).1] result []
            [.mk (some (.product element state))
              (.mk .first [(emit budget start scope (emit budget values scope next).2.2).2.2 + 1]
                  element [] [] ::
                .mk .second [(emit budget start scope (emit budget values scope next).2.2).2.2 + 1]
                  state [] [] ::
                (emit budget step
                  (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) :: 0 ::
                    ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) ::
                    scope)
                  ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4)).2.1)
              (emit budget step
                (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) :: 0 ::
                  ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
                ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4)).1]],
        (emit budget step
          (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) :: 0 ::
            ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
          ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4)).2.2) :=
  rfl

/-- The region of a forward fold has, at the pair of the element and the state,
the law of the step with the continuation's binder dropped. -/
theorem regionLaw_iterate {source : Ctx} {element state : Ty}
    {step : Phrase (state :: element :: source) (.code .prob state)}
    (interpretable : Interpretable step) (lowered : step.lowered = true)
    {slots : Slots} {self : Nat} {scope : List Nat}
    {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : place slots source scope = some placed) (below : ∀ level ∈ scope, level < self + 1) :
    ∃ law, regionLaw .sfin slots (self + 1)
        (.mk (some (.product element state))
          (.mk .first [self + 1] element [] [] :: .mk .second [self + 1] state [] [] ::
            (emit budget step ((self + 3) :: (self + 2) :: scope) (self + 4)).2.1)
          (emit budget step ((self + 3) :: (self + 2) :: scope) (self + 4)).1)
        (.product element state) state = some law ∧
      ∀ head current point, law ((head, current), point) =
        Laws.embed .prob (space state) (interpret step interpretable (current, head, placed point)) := by
  let product := (⟨self + 1, .product element state, none⟩ : Slot) :: slots
  let firstOp : Op := .mk .first [self + 1] element [] []
  let secondOp : Op := .mk .second [self + 1] state [] []
  have pairRead : read product (self + 1) (.product element state) =
      some (QuasiBorel.Space.first _ _) := read_head _ _ _
  obtain ⟨_, pairEntry⟩ := entry_of_read pairRead
  have firstFound : opValue product (self + 2) firstOp =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _)) := by
    rw [opValue.eq_def]
    show pureValue _ _ _ _ _ _ = _
    simp only [pureValue, pairEntry, Option.bind_some, pairRead] <;> rfl
  let projected := Slot.of (self + 2) firstOp :: product
  have pairRead' : read projected (self + 1) (.product element state) =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)) := by
    rw [read_cons_ne _ _ _ _ (by simp [Slot.of]), pairRead]
    rfl
  obtain ⟨_, pairEntry'⟩ := entry_of_read pairRead'
  have secondFound : opValue projected (self + 3) secondOp =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
        (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))) := by
    rw [opValue.eq_def]
    show pureValue _ _ _ _ _ _ = _
    simp only [pureValue, pairEntry', Option.bind_some, pairRead'] <;> rfl
  have projections : Extends product (self + 2) [firstOp, secondOp] _ _ _ :=
    Extends.append (Extends.single product (self + 2) firstOp _ firstFound)
      (Extends.single projected (self + 3) secondOp _ secondFound)
      (by simp [firstOp, Op.levelsOf, Op.levels, Region.levelsOf])
  let inner := Slot.of (self + 3) secondOp :: projected
  have stateRead : read inner (self + 3) state = some (QuasiBorel.Space.first _ _) :=
    read_cons_self _ _
  have elementRead : read inner (self + 2) element =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)) := by
    rw [read_cons_ne _ _ _ _ (by simp [Slot.of]),
      show read projected (self + 2) element = some (QuasiBorel.Space.first _ _) from
        read_cons_self _ _]
    rfl
  have frame : ∀ level < self + 1, ∀ ty : Ty, read inner level ty =
      (read slots level ty).map fun value => QuasiBorel.Hom.comp value
        (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _))) := by
    intro level below ty
    rw [read_cons_ne _ _ _ _ (by simp [Slot.of]; omega),
      read_cons_ne _ _ _ _ (by simp [Slot.of]; omega),
      read_cons_ne _ _ _ _ (by show level ≠ self + 1; omega)]
    rcases read slots level ty with _ | value
    · rfl
    · rfl
  have innerPlaced : place inner (state :: element :: source) ((self + 3) :: (self + 2) :: scope) =
      some (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Space.pair
          (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
          (QuasiBorel.Hom.comp placed
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
              (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                (QuasiBorel.Space.second _ _)))))) := by
    rw [place_cons, place_cons, stateRead, elementRead, place_frame _ frame source scope below,
      found]
    rfl
  have innerBelow : ∀ level ∈ (self + 3) :: (self + 2) :: scope, level < self + 4 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | member
    · omega
    · omega
    · have := below level member
      omega
  obtain ⟨final, drop, result, reading, _, law⟩ :=
    lawful (budget := budget) step interpretable lowered _ (self + 4) inner _
      (lowerable_of_lowered step lowered) innerPlaced innerBelow
  refine ⟨QuasiBorel.Hom.comp
    (QuasiBorel.Hom.comp
      (QuasiBorel.Hom.comp (Laws.embed .prob (space state)) (interpret step interpretable))
      (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
        (QuasiBorel.Space.pair
          (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
          (QuasiBorel.Hom.comp placed
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
              (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                (QuasiBorel.Space.second _ _)))))))
    (QuasiBorel.Hom.comp
      (QuasiBorel.Space.pair
        (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)))
        (QuasiBorel.Hom.identity _))
      (QuasiBorel.Space.pair
        (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))
        (QuasiBorel.Hom.identity _))), ?_, fun head current point => by
    simp only [QuasiBorel.Hom.comp_apply]
    rfl⟩
  rw [regionLaw.eq_1]
  show opsLaw .sfin product (self + 2) ([firstOp, secondOp] ++ _) _ = _
  rw [opsLaw_append, opsLaw_quiet _ _ _ _
    (fun op member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [Quiet, Op.mnemonic, firstOp, secondOp]),
    projections.1]
  rw [show self + 2 + Op.levelsOf [firstOp, secondOp] = self + 4 by
    simp [firstOp, secondOp, Op.levelsOf, Op.levels, Region.levelsOf]]
  rw [law _ (QuasiBorel.Hom.comp (Laws.unit .sfin (space state))
      (QuasiBorel.Space.first (space state) (environment (context inner))))
    (by
      show (read final (emit budget step ((self + 3) :: (self + 2) :: scope) (self + 4)).1
        state).map _ = _
      rw [reading]
      rfl)]
  rw [Option.map_some, bindContext_unit_first]
  rfl

/-- A forward fold whose step is at the probability grade delivers its meaning,
read as an s-finite law. The step's region binds the pair, its two
projections, and the continuation's slot, which the step never reads. -/
theorem codeLawful_fold {context : Ctx} {element state : Ty}
    {step : Code (state :: .arrow state (.thunk (Grade.join .prob .prob) state) :: element ::
      context) .prob state}
    {rest : Code (state :: state :: .arrow state (.thunk (Grade.join .prob .prob) state) ::
      element :: context) .prob state}
    {done : Val context (.arrow state (.thunk (Grade.join .prob .prob) state))}
    {values : Val context (.list element)} {start : Val context state}
    (valuesLowered : values.lowered = true) (startLowered : start.lowered = true)
    (stepLowered : step.lowered = true) (doneShape : IsFoldDone done = true)
    (resumes : IsResumeAt 2 0 rest = true)
    (interpretable : Interpretable (Phrase.force
      (.app (.listFold (.lam (.lam (.lam (.thunk (.bind step rest))))) done values) start))) :
    CodeLawful budget (Phrase.force
        (.app (.listFold (.lam (.lam (.lam (.thunk (.bind step rest))))) done values) start))
      (QuasiBorel.Hom.comp (Laws.embed (Grade.join .prob .prob) (space state))
        (interpret _ interpretable)) := by
  obtain ⟨step0, dropped⟩ := Option.isSome_iff_exists.mp
    (renameOption_lowered step stepLowered
      (PartialRenaming.lift (Finite.dropping (context := element :: context)
        (bound := .arrow state (.thunk (Grade.join .prob .prob) state))))
      (TotalDefined.lift (dropping_defined (by simp [Ty.total]))))
  have restored : step0.rename (Renaming.lift (Renaming.weaken _)) = step :=
    Finite.rename_of_renameOption step _ _
      (fun boundVar image found => by
        cases boundVar with
        | head => cases found; rfl
        | tail boundVar =>
            cases boundVar with
            | head => cases found
            | tail inner => cases found; rfl)
      dropped
  subst restored
  have lowered0 : step0.lowered = true := by
    rw [Phrase.lowered_rename] at stepLowered
    exact stepLowered
  have interpretable0 := interpretable_of_lowered step0 lowered0
  intro scope next slots placed _ found below
  rw [emit_iterate]
  dsimp only
  obtain ⟨middle, extended, drop, run, valuesReads, counter, valuesBelow⟩ :=
    first_child (lawful (budget := budget) values) interpretable.1.2.2 valuesLowered found below
  obtain ⟨final, second, secondDrop, startRun, ⟨startValue, startRead, startEqual⟩, startCounter,
      _⟩ :=
    child (lawful (budget := budget) start) interpretable.2 startLowered found below run counter
  obtain ⟨list, listRead, listEqual⟩ := ReadsAt.lift valuesReads startRun valuesBelow
  have both := Extends.append run startRun counter
  have selfBelow : ∀ level ∈ scope, level <
      (emit budget start scope (emit budget values scope next).2.2).2.2 + 1 := by
    intro level member
    have := below level member
    omega
  have placedFinal : place final context scope =
      some (QuasiBorel.Hom.comp placed (QuasiBorel.Hom.comp drop secondDrop)) := by
    rw [place_frame _ both.2.2 context scope below, found]
    rfl
  have renamedEmit := emit_rename (budget := budget) step0
    (Renaming.lift (Renaming.weaken (.arrow state (.thunk (Grade.join .prob .prob) state))))
    (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) ::
      ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
    (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) :: 0 ::
      ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
    ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4)
    (getD_lift (Renaming.weaken _) _ _ _ fun _ => rfl)
  rw [renamedEmit]
  obtain ⟨stepLaw, region, stepAt⟩ := regionLaw_iterate (budget := budget) interpretable0 lowered0
    placedFinal selfBelow
  have stepEmitted := emit_lowerable_scoped (budget := budget) step0
    (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) ::
      ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
    ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4)
    (lowerable_of_lowered step0 lowered0)
    (by simp only [List.length_cons]; have := place_long slots context scope placed found; omega)
    (by
      intro level member
      simp only [List.mem_cons] at member
      rcases member with rfl | rfl | member
      · omega
      · omega
      · have := selfBelow level member
        omega)
  refine finishCode both ?quiet _ ?counter (.mk .listIterate _ state _ _) _ ?after ?law ?found ?equal
  case quiet =>
    exact fun op member => (List.mem_append.mp member).elim
      (emit_quiet (budget := budget) values scope next op)
      (emit_quiet (budget := budget) start scope _ op)
  case counter =>
    rw [Op.levelsOf_append]
    omega
  case after =>
    rw [stepEmitted.2.1]
    simp [Op.levels, Op.levelsOf, Region.levelsOf, Region.levels] <;> omega
  case law => exact iterateLaw .sfin list startValue stepLaw
  case found =>
    simp only [opLaw_iterate, listRead, Option.bind_some, startRead, region,
      Option.map_some] <;> rfl
  apply QuasiBorel.Hom.ext
  intro point
  have back : QuasiBorel.Hom.comp drop secondDrop
      (QuasiBorel.Hom.comp second extended point) = point := hom_apply both.2.1 point
  have listAt : list (QuasiBorel.Hom.comp second extended point) =
      interpret values interpretable.1.2.2 (placed point) := hom_apply listEqual point
  have startAt : startValue (QuasiBorel.Hom.comp second extended point) =
      interpret start interpretable.2 (placed point) := hom_apply startEqual point
  have placedAt : QuasiBorel.Hom.comp placed (QuasiBorel.Hom.comp drop secondDrop)
      (QuasiBorel.Hom.comp second extended point) = placed point := congrArg placed back
  show iterateLaw .sfin list startValue stepLaw (QuasiBorel.Hom.comp second extended point) =
    Laws.embed .prob (space state) ((interpret (Phrase.listFold _ done values) interpretable.1 (placed point))
      (interpret start interpretable.2 (placed point)))
  rw [interpret_listFold]
  refine (iterateLaw_embed list startValue stepLaw _
    (fun elements current =>
      (elements.foldr (fun head rest => interpret _ interpretable.1.1 (placed point) head rest)
        (interpret done interpretable.1.2.1 (placed point))) current)
    (fun current => embed_foldDone done doneShape _ _ current) ?_).trans ?_
  · intro head tail current kernel kernelAt
    rw [stepAt, placedAt]
    show Laws.embed .prob (space state)
      (Laws.sequence .prob .prob (interpret _ interpretable.1.1.1) (interpret rest interpretable.1.1.2)
        (current, _, head, placed point)) = _
    rw [Laws.sequence_apply]
    refine (Laws.embed_bind .prob _ _).trans ?_
    show QuasiBorel.SFinite.bind _ _ = QuasiBorel.SFinite.bind _ _
    congr 1
    · exact congrArg (fun law => Laws.embed .prob (space state) law)
        (interpret_rename_at step0 interpretable0 _ _ _ _ fun boundVar => by
          cases boundVar <;> rfl)
    · apply QuasiBorel.Hom.ext
      intro next
      rw [kernelAt]
      exact congrArg (fun law => Laws.embed .prob (space state) law)
        (interpret_resume rest resumes interpretable.1.1.2 next current _ head (placed point))
  · rw [listAt, startAt]

/-- A forward fold's lowering delivers its meaning, read as an s-finite law. -/
theorem codeLawful_iterate {context : Ctx} {grade : Grade} {ty : Ty}
    {value : Val context (.thunk grade ty)} (lowerable : Lowerable (Phrase.force value) = true)
    (interpretable : Interpretable (Phrase.force value)) :
    CodeLawful budget (Phrase.force value)
      (QuasiBorel.Hom.comp (Laws.embed grade (space ty))
        (interpret (Phrase.force value) interpretable)) := by
  cases_iterate value as step rest done values start then
    obtain ⟨joined, sameState, _, startLowered, _, valuesLowered, doneShape, leftProb, sameAfter,
      stepLowered, resumes⟩ := lowerable_iterate lowerable
    subst leftProb
    simp only [Grade.join] at joined
    subst joined sameAfter sameState
    exact codeLawful_fold valuesLowered startLowered stepLowered doneShape resumes interpretable
  else simp [Lowerable, IsForwardFold, IsFoldChain, IsFoldCons, IsFoldStep, UnderLam,
    UnderThunk] at lowerable

end RePPL.Choir.Law
