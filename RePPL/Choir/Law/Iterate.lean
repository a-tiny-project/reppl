module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Sound
public import RePPL.Choir.Lower.Weaken
public import RePPL.Ch.Meaning.Fold.Rule
meta import Trust.Claim

@[expose] public section

/-! `foldM` preserves the law.

`foldM initial step rows` lowers its initial code, its list, a unit capture and
one `church.data_chain` over the list's declaration, whose cons region runs the
step at the capture's pair of the element and the state. Where the list is
written as a shape's positions, no list is lowered and the chain is one
`church.shape_chain`, whose law is `data_chain`'s at those positions
(`opLaw_shapeChain`). Its law is the initial
law bound against the fold of the step's law over the list (`foldMLaw`), which is
the fold's meaning read as an s-finite law (`foldMLaw_meaning`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Iterate

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open Probability Probability.Discrete
open Syntax.Binding (PartialRenaming.lift)

/-! ### Meaning -/

/-- The existing loop-free lowering check derives safety everywhere. -/
@[trust_claim] theorem safe_of_lowered {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    Safe phrase Probability.Measure.Set.univ :=
  Safety.lowered_safe phrase lowered Probability.Measure.Set.univ

/-! ### Removing a binder nothing reads -/

/-- A partial renaming defined at every variable of total type. -/
def TotalDefined {source target : Ctx} (reading : PartialRenaming source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), ty.total = true → (reading boundVar).isSome = true

theorem TotalDefined.lift {source target : Ctx} {bound : Ty}
    {reading : PartialRenaming source target} (defined : TotalDefined reading) :
    TotalDefined (PartialRenaming.lift (bound := bound) reading) := by
  intro ty boundVar total
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      show (Var.tail <$> reading boundVar).isSome = true
      simpa using defined boundVar total

theorem TotalDefined.isSome {source target : Ctx} {reading : PartialRenaming source target}
    (defined : TotalDefined reading) {ty : Ty} (boundVar : Var source ty)
    (total : ty.total = true) : (reading boundVar).isSome = true :=
  defined boundVar total

theorem isSome_map {α β : Type} (function : α → β) (option : Option α) :
    (function <$> option).isSome = option.isSome := by
  cases option <;> rfl

theorem isSome_seq {α β : Type} (function : Option (α → β)) (option : Option α) :
    (function <*> option).isSome = (function.isSome && option.isSome) := by
  cases function <;> cases option <;> rfl

/-- A partial renaming defined at every variable of total type renames every
lowered phrase. -/
theorem renameOption_lowered {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    (lowered : phrase.lowered = true) :
    ∀ {target : Ctx} (reading : PartialRenaming source target),
      TotalDefined reading → (PartialRenaming.renameOption phrase reading).isSome = true := by
  induction phrase <;>
    intro target reading defined <;>
    revert lowered <;>
    simp only [phrase_walk, LiteralForm.lowered, Bool.and_eq_true, Bool.false_eq_true, and_imp,
      false_implies] <;>
    intros <;>
    simp only [phrase_walk, isSome_map, isSome_seq, Bool.and_eq_true, Option.isSome_some] <;>
    (try repeat' apply And.intro) <;>
    (first
      | exact defined _ (by assumption)
      | solve_by_elim only [*, TotalDefined.isSome, TotalDefined.lift])

/-- Dropping the newest binder is defined at every variable of total type when
that binder's type is not total. -/
theorem dropping_defined {context : Ctx} {bound : Ty} (partial_ : bound.total = false) :
    TotalDefined (PartialRenaming.dropping (context := context) (bound := bound)) := by
  intro ty boundVar total
  cases boundVar with
  | head => rw [partial_] at total; cases total
  | tail _ => rfl

/-! ### The fold's law -/

/-- A fold's law at a point is any fold of laws over the list that ends in the
Dirac law of the state and binds the step's law at each element into the rest. -/
theorem iterateLaw_fold {parameter : QuasiBorel.Space randomSource} {element state : Ty}
    (values : QuasiBorel.Hom parameter (space (.list element)))
    (start : QuasiBorel.Hom parameter (space state))
    (step : QuasiBorel.Hom (QuasiBorel.Space.product (space (.product element state)) parameter)
      (laws .sfin (space state)))
    (point : parameter.Carrier)
    (fold : List (space element).Carrier →
      (space state).Carrier →
      (laws .sfin (space state)).Carrier)
    (nil : ∀ current, fold [] current = Laws.unit .sfin (space state) current)
    (cons : ∀ head tail current (kernel : QuasiBorel.Hom (space state) (laws .sfin (space state))),
      (∀ next, kernel next = fold tail next) →
        fold (head :: tail) current = Laws.bind .sfin (step ((head, current), point)) kernel) :
    iterateLaw .sfin values start step point =
      fold (FirstOrder.List.decode (values point)) (start point) := by
  show (listFoldValue (element := element) (result := .arrow state (.thunk .sfin state)) _ _
        (values point, point))
      (start point) = _
  rw [listFoldValue_apply]
  generalize start point = current
  generalize FirstOrder.List.decode (values point) = elements
  induction elements generalizing current with
  | nil => exact (nil current).symm
  | cons head tail induction =>
      rw [cons head tail current _ fun next => induction next]
      simp only [List.foldr_cons, QuasiBorel.Space.curry_apply, Laws.bindContext_apply]
      exact QuasiBorel.SFinite.bind_congr rfl fun next => rfl

/-- A fold's law at a point reads its list, its start and its step only there. -/
theorem iterateLaw_congr_at {parameter other : QuasiBorel.Space randomSource} {element state : Ty}
    {values : QuasiBorel.Hom parameter (space (.list element))}
    {values' : QuasiBorel.Hom other (space (.list element))}
    {start : QuasiBorel.Hom parameter (space state)} {start' : QuasiBorel.Hom other (space state)}
    {step : QuasiBorel.Hom (QuasiBorel.Space.product (space (.product element state)) parameter)
      (laws .sfin (space state))}
    {step' : QuasiBorel.Hom (QuasiBorel.Space.product (space (.product element state)) other)
      (laws .sfin (space state))}
    {point : parameter.Carrier} {point' : other.Carrier} (valuesAt : values point = values' point')
    (startAt : start point = start' point')
    (stepAt : ∀ pair, step (pair, point) = step' (pair, point')) :
    iterateLaw .sfin values start step point = iterateLaw .sfin values' start' step' point' := by
  let kernel (head : (space element).Carrier) :
      QuasiBorel.Hom (space state) (laws .sfin (space state)) :=
    QuasiBorel.Hom.comp step
      (QuasiBorel.Space.pair
        (QuasiBorel.Space.pair (QuasiBorel.Hom.constant _ _ head) (QuasiBorel.Hom.identity _))
        (QuasiBorel.Hom.constant _ _ point))
  let fold (elements : List (space element).Carrier) :
      QuasiBorel.Hom (space state) (laws .sfin (space state)) :=
    elements.foldr (fun head rest =>
      QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend rest) (kernel head))
      (Laws.unit .sfin (space state))
  have fold_nil (current : (space state).Carrier) :
      fold [] current = Laws.unit .sfin (space state) current := rfl
  have fold_cons (head : (space element).Carrier) (tail : List (space element).Carrier)
      (current : (space state).Carrier)
      (rest : QuasiBorel.Hom (space state) (laws .sfin (space state)))
      (restAt : ∀ next, rest next = fold tail next) :
      fold (head :: tail) current = Laws.bind .sfin (step ((head, current), point)) rest := by
    change QuasiBorel.SFinite.bind (kernel head current) (fold tail) = _
    exact QuasiBorel.SFinite.bind_congr rfl fun next => (restAt next).symm
  have left := iterateLaw_fold values start step point (fun elements current => fold elements current)
    fold_nil fold_cons
  have right := iterateLaw_fold values' start' step' point'
    (fun elements current => fold elements current) fold_nil (by
      intro head tail current rest restAt
      rw [fold_cons head tail current rest restAt]
      exact QuasiBorel.SFinite.bind_congr (stepAt (head, current)) fun _ => rfl)
  rw [left, right, valuesAt, startAt]

/-- The step's environment at the pair of an element and a state, over the
environment the initial code's state extends: the element, the state, then the
fold's own environment. -/
noncomputable def stepPoint (context : Ctx) (element state : Ty) :
    QuasiBorel.Hom
      (QuasiBorel.Space.product (space (.product element state)) (environment (state :: context)))
      (environment (element :: state :: context)) :=
  QuasiBorel.Space.pair
    (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))
    (QuasiBorel.Space.pair
      (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.first _ _))
      (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _ _)))

/-- The fold of the step's law over the list, from the state the initial code
left. -/
noncomputable def restLaw {context : Ctx} {element state : Ty}
    (rows : QuasiBorel.Hom (environment context) (space (.list element)))
    (stepLaw : QuasiBorel.Hom (environment (element :: state :: context))
      (laws .sfin (space state))) :
    QuasiBorel.Hom (environment (state :: context)) (laws .sfin (space state)) :=
  iterateLaw .sfin (QuasiBorel.Hom.comp rows (QuasiBorel.Space.second _ _))
    (QuasiBorel.Space.first _ _) (QuasiBorel.Hom.comp stepLaw (stepPoint context element state))

/-- A fold's law: the initial law bound against the fold of the step's law over
the list. -/
noncomputable def foldMLaw {context : Ctx} {element state : Ty}
    (rows : QuasiBorel.Hom (environment context) (space (.list element)))
    (initialLaw : QuasiBorel.Hom (environment context) (laws .sfin (space state)))
    (stepLaw : QuasiBorel.Hom (environment (element :: state :: context))
      (laws .sfin (space state))) :
    QuasiBorel.Hom (environment context) (laws .sfin (space state)) :=
  Laws.bindContext .sfin initialLaw
    (QuasiBorel.Hom.comp (restLaw rows stepLaw) (QuasiBorel.Space.swap _ _))

/-- On a fold whose parts are safe, the fold's law of their meanings is the
fold's meaning, read as an s-finite law. -/
theorem foldMLaw_meaning {context : Ctx} {element state : Ty} {grade : Grade}
    (initial : Code context grade state) (step : Code (element :: state :: context) grade state)
    (rows : Val context (.list element))
    (safe : Safe (Phrase.foldM initial step rows) Probability.Measure.Set.univ)
    (initialSafe : Safe initial Probability.Measure.Set.univ)
    (stepSafe : Safe step Probability.Measure.Set.univ)
    (rowsSafe : Safe rows Probability.Measure.Set.univ) :
    foldMLaw (Meaning.meaning rows rowsSafe)
        (QuasiBorel.Hom.comp (Laws.embed grade (space state)) (Meaning.meaning initial initialSafe))
        (QuasiBorel.Hom.comp (Laws.embed grade (space state)) (Meaning.meaning step stepSafe)) =
      QuasiBorel.Hom.comp (Laws.embed grade (space state))
        (Meaning.meaning (Phrase.foldM initial step rows) safe) := by
  apply QuasiBorel.Hom.ext
  intro input
  show Laws.bindContext .sfin _ _ input =
    Laws.embed grade (space state) (Meaning.meaning (Phrase.foldM initial step rows) safe input)
  rw [Laws.bindContext_apply,
    Ch.Meaning.Fold.Rule.foldM_embed initial step rows safe initialSafe stepSafe rowsSafe input]
  refine congrArg (QuasiBorel.SFinite.bind _) (QuasiBorel.Hom.ext fun current => ?_)
  show iterateLaw .sfin
      (QuasiBorel.Hom.comp (Meaning.meaning rows rowsSafe) (QuasiBorel.Space.second _ _))
      (QuasiBorel.Space.first _ _)
      (QuasiBorel.Hom.comp
        (QuasiBorel.Hom.comp (Laws.embed grade (space state)) (Meaning.meaning step stepSafe))
        (stepPoint context element state))
      (current, input) =
    Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input
      (FirstOrder.List.decode (Meaning.meaning rows rowsSafe input)) current
  have nil : ∀ now, Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input [] now =
      Laws.unit .sfin (space state) now := fun now =>
    (FirstOrder.Fold.kernel_nil_apply (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe input)
      now).trans (Ch.Meaning.Space.Laws.embed_unit .sfin now).symm
  have cons : ∀ head tail now
      (kernel : QuasiBorel.Hom (space state) (laws .sfin (space state))),
      (∀ next, kernel next = Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input tail next) →
        Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input (head :: tail) now =
          Laws.bind .sfin
            ((QuasiBorel.Hom.comp
              (QuasiBorel.Hom.comp (Laws.embed grade (space state)) (Meaning.meaning step stepSafe))
              (stepPoint context element state)) ((head, now), (current, input))) kernel := by
    intro head tail now kernel kernelAt
    have kernelEq : kernel = Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input tail :=
      QuasiBorel.Hom.ext kernelAt
    subst kernelEq
    exact Ch.Meaning.Fold.Rule.Fold.rest_cons step stepSafe input head tail now
  exact iterateLaw_fold
    (QuasiBorel.Hom.comp (Meaning.meaning rows rowsSafe) (QuasiBorel.Space.second _ _))
    (QuasiBorel.Space.first _ _)
    (QuasiBorel.Hom.comp
      (QuasiBorel.Hom.comp (Laws.embed grade (space state)) (Meaning.meaning step stepSafe))
      (stepPoint context element state))
    (current, input)
    (fun elements now => Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input elements now)
    nil cons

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

variable {budget : Dialect.Loops}

theorem opLaw_dataChain (slots : Slots) (next values initial captures : Nat) (element state : Ty)
    (ops : List Dialect.Op) (level : Nat) :
    opLaw .sfin slots next
        (.mk .dataChain [values, initial, captures] state []
          [.mk (some (.product .unit (.product element state))) ops level]) =
      (read slots values (.list element)).bind fun list =>
        (read slots initial state).bind fun start =>
          (read slots captures .unit).bind fun captured =>
            (regionLaw .sfin slots (next + 1)
                (.mk (some (.product .unit (.product element state))) ops level)
                (.product .unit (.product element state)) state).map
              fun step =>
                iterateLaw .sfin list start
                  (QuasiBorel.Hom.comp step
                    (QuasiBorel.Space.pair
                      (QuasiBorel.Space.pair
                        (QuasiBorel.Hom.comp captured (QuasiBorel.Space.second _ _))
                        (QuasiBorel.Space.first _ _))
                      (QuasiBorel.Space.second _ _))) := by
  rw [opLaw.eq_def]
  try rfl

/-- The cons region of a `foldM`: it projects the element and the state from the
capture's pair, then runs the step. -/
def foldRegion (element state : Ty) (self : Nat) (stepOps : List Dialect.Op) (stepResult : Nat) :
    Dialect.Region :=
  .mk (some (.product .unit (.product element state)))
    (.mk .second [self + 2] (.product element state) [] [] ::
      .mk .first [self + 3] element [] [] ::
      .mk .second [self + 3] state [] [] ::
      stepOps)
    stepResult

/-- A `foldM` lowers its initial code, its list, a unit capture, then one
`data_chain` around the cons region. -/
theorem emit_foldM [Lower.Fusion.Fusions] {context : Ctx} {element state : Ty} {grade : Grade}
    (initial : Code context grade state) (step : Code (element :: state :: context) grade state)
    (rows : Val context (.list element)) (scope : List Nat) (next : Nat)
    (listed : ¬Lower.positional rows = true) :
    Lower.emitUnchecked budget (Phrase.foldM initial step rows) scope next =
      ((Lower.emitUnchecked budget rows scope
            (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 1,
        (Lower.emitUnchecked budget initial scope next).2.1 ++
          (Lower.emitUnchecked budget rows scope
            (Lower.emitUnchecked budget initial scope next).2.2).2.1 ++
          [.mk .unit [] .unit [] [],
            .mk .dataChain
              [(Lower.emitUnchecked budget rows scope
                  (Lower.emitUnchecked budget initial scope next).2.2).1,
                (Lower.emitUnchecked budget initial scope next).1,
                (Lower.emitUnchecked budget rows scope
                  (Lower.emitUnchecked budget initial scope next).2.2).2.2]
              state []
              [foldRegion element state
                (Lower.emitUnchecked budget rows scope
                  (Lower.emitUnchecked budget initial scope next).2.2).2.2
                (Lower.emitUnchecked budget step
                  (((Lower.emitUnchecked budget rows scope
                        (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 4) ::
                    ((Lower.emitUnchecked budget rows scope
                        (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 5) ::
                    scope)
                  ((Lower.emitUnchecked budget rows scope
                      (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 6)).2.1
                (Lower.emitUnchecked budget step
                  (((Lower.emitUnchecked budget rows scope
                        (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 4) ::
                    ((Lower.emitUnchecked budget rows scope
                        (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 5) ::
                    scope)
                  ((Lower.emitUnchecked budget rows scope
                      (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 6)).1]],
        (Lower.emitUnchecked budget step
          (((Lower.emitUnchecked budget rows scope
                (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 4) ::
            ((Lower.emitUnchecked budget rows scope
                (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 5) ::
            scope)
          ((Lower.emitUnchecked budget rows scope
              (Lower.emitUnchecked budget initial scope next).2.2).2.2 + 6)).2.2) := by
  simp only [choir_emit, foldRegion, listed, Bool.false_eq_true, ↓reduceIte]

/-- A `foldM` over a shape's positions lowers its initial code, a unit capture,
then one `shape_chain` around the cons region. No list is lowered. -/
theorem emit_shapeFold [Lower.Fusion.Fusions] {context : Ctx} {element state : Ty} {grade : Grade}
    (initial : Code context grade state) (step : Code (element :: state :: context) grade state)
    (rows : Val context (.list element)) (scope : List Nat) (next : Nat)
    (listed : Lower.positional rows = true) :
    Lower.emitUnchecked budget (Phrase.foldM initial step rows) scope next =
      ((Lower.emitUnchecked budget initial scope next).2.2 + 1,
        (Lower.emitUnchecked budget initial scope next).2.1 ++
          [.mk .unit [] .unit [] [],
            .mk .shapeChain
              [(Lower.emitUnchecked budget initial scope next).1,
                (Lower.emitUnchecked budget initial scope next).2.2]
              state []
              [foldRegion element state (Lower.emitUnchecked budget initial scope next).2.2
                (Lower.emitUnchecked budget step
                  (((Lower.emitUnchecked budget initial scope next).2.2 + 4) ::
                    ((Lower.emitUnchecked budget initial scope next).2.2 + 5) ::
                    scope)
                  ((Lower.emitUnchecked budget initial scope next).2.2 + 6)).2.1
                (Lower.emitUnchecked budget step
                  (((Lower.emitUnchecked budget initial scope next).2.2 + 4) ::
                    ((Lower.emitUnchecked budget initial scope next).2.2 + 5) ::
                    scope)
                  ((Lower.emitUnchecked budget initial scope next).2.2 + 6)).1]],
        (Lower.emitUnchecked budget step
          (((Lower.emitUnchecked budget initial scope next).2.2 + 4) ::
            ((Lower.emitUnchecked budget initial scope next).2.2 + 5) ::
            scope)
          ((Lower.emitUnchecked budget initial scope next).2.2 + 6)).2.2) := by
  simp only [choir_emit, foldRegion, listed, ↓reduceIte]

/-- A list written as a shape's positions has the positions' law at any slots:
the constant list its meaning is at every environment. -/
theorem positional_law {source : Ctx} {ty : Ty} (rows : Val source ty)
    (listed : Lower.positional rows = true) (safe : Safe rows Probability.Measure.Set.univ)
    (slots : Slots) :
    ∃ list : QuasiBorel.Hom (environment (Law.context slots)) (space ty),
      positionsLaw slots ty = some list ∧
        ∀ input point, list input = Meaning.meaning rows safe point := by
  cases rows with
  | nullary op =>
      cases op with
      | positions shape =>
          refine ⟨_, positionsLaw_list slots shape, fun input point => ?_⟩
          have read := Safe.nullaryOn_apply _ safe ⟨point, trivial⟩
          simp only [← Safe.Meaning.meaning_apply] at read
          exact read.symm
      | _ => exact Bool.noConfusion listed
  | _ => exact Bool.noConfusion listed

/-- A `shape_chain`'s law: `data_chain`'s, with the list a slot at the chain's
own level that holds the shape's positions. -/
theorem opLaw_shapeChain (slots : Slots) (next initial captures : Nat) (element state : Ty)
    (ops : List Dialect.Op) (level : Nat) :
    opLaw .sfin slots next
        (.mk .shapeChain [initial, captures] state []
          [.mk (some (.product .unit (.product element state))) ops level]) =
      (positionsLaw slots (.list element)).bind fun list =>
        (read (⟨next, .list element, none⟩ :: slots) initial state).bind fun start =>
          (read (⟨next, .list element, none⟩ :: slots) captures .unit).bind fun captured =>
            (regionLaw .sfin (⟨next, .list element, none⟩ :: slots) (next + 1)
                (.mk (some (.product .unit (.product element state))) ops level)
                (.product .unit (.product element state)) state).map
              fun step =>
                QuasiBorel.Hom.comp
                  (iterateLaw (element := element) .sfin
                    (QuasiBorel.Space.first (space (.list element))
                      (environment (Law.context slots)))
                    start
                    (QuasiBorel.Hom.comp step
                      (QuasiBorel.Space.pair
                        (QuasiBorel.Space.pair
                          (QuasiBorel.Hom.comp captured (QuasiBorel.Space.second _ _))
                          (QuasiBorel.Space.first _ _))
                        (QuasiBorel.Space.second _ _))))
                  (QuasiBorel.Space.pair list (QuasiBorel.Hom.identity _)) := by
  rw [opLaw.eq_def]
  try rfl

private theorem opValue_first (slots : Slots) (next child : Nat) (left right : Ty)
    {value : QuasiBorel.Hom (environment (context slots)) (space (.product left right))}
    (found : read slots child (.product left right) = some value) :
    opValue slots next (.mk .first [child] left [] []) =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) value) := by
  obtain ⟨_, hEntry⟩ := Sound.entry_of_read found
  rw [opValue_payload _ _ .first [child] left [] []
    (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)]
  change (entry slots child).bind (fun found =>
    match found.1 with
    | .product _ r => (read slots child (.product left r)).map fun value =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) value
    | _ => none) = _
  rw [hEntry, Option.bind_some]
  dsimp only
  rw [found]
  rfl

private theorem opValue_second (slots : Slots) (next child : Nat) (left right : Ty)
    {value : QuasiBorel.Hom (environment (context slots)) (space (.product left right))}
    (found : read slots child (.product left right) = some value) :
    opValue slots next (.mk .second [child] right [] []) =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) value) := by
  obtain ⟨_, hEntry⟩ := Sound.entry_of_read found
  rw [opValue_payload _ _ .second [child] right [] []
    (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)]
  change (entry slots child).bind (fun found =>
    match found.1 with
    | .product l _ => (read slots child (.product l right)).map fun value =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) value
    | _ => none) = _
  rw [hEntry, Option.bind_some]
  dsimp only
  rw [found]
  rfl

/-- The cons region of a `foldM` has, at the capture's pair of the element and
the state, the law of the step there. -/
theorem regionLaw_foldM [Lower.Fusion.Fusions] {source : Ctx} {element state : Ty} {grade : Grade}
    {step : Code (element :: state :: source) grade state}
    {stepLaw : QuasiBorel.Hom (environment (element :: state :: source))
      (laws .sfin (space state))}
    (lowerable : Lower.Fragment.Lowerable step = true)
    (stepLawful : Sound.CodeLawful budget step stepLaw) {slots : Slots} {self : Nat}
    {scope : List Nat} {placed : QuasiBorel.Hom (environment (context slots)) (environment source)}
    (found : Sound.place slots source scope = some placed)
    (below : ∀ level ∈ scope, level < self + 2) :
    ∃ law,
      regionLaw .sfin slots (self + 1 + 1)
            (foldRegion element state self
              (Lower.emitUnchecked budget step ((self + 4) :: (self + 5) :: scope)
                (self + 6)).2.1
              (Lower.emitUnchecked budget step ((self + 4) :: (self + 5) :: scope) (self + 6)).1)
            (.product .unit (.product element state)) state = some law ∧
        ∀ head current point,
          law (((), (head, current)), point) = stepLaw (head, current, placed point) := by
  let argument : Ty := .product .unit (.product element state)
  let product := (⟨self + 1 + 1, argument, none⟩ : Slot) :: slots
  let pairOp : Dialect.Op := .mk .second [self + 2] (.product element state) [] []
  let firstOp : Dialect.Op := .mk .first [self + 3] element [] []
  let secondOp : Dialect.Op := .mk .second [self + 3] state [] []
  have argumentRead : read product (self + 2) argument = some (QuasiBorel.Space.first _ _) :=
    Sound.read_head _ _ _
  have pairFound : opValue product (self + 3) pairOp =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.first _ _)) :=
    opValue_second product (self + 3) (self + 2) .unit (.product element state) argumentRead
  let paired := Slot.of (self + 3) pairOp :: product
  have pairRead : read paired (self + 3) (.product element state) =
      some (QuasiBorel.Space.first _ _) := Sound.read_cons_self _ _
  have firstFound : opValue paired (self + 4) firstOp =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _)) :=
    opValue_first paired (self + 4) (self + 3) element state pairRead
  let projected := Slot.of (self + 4) firstOp :: paired
  have pairRead' : read projected (self + 3) (.product element state) =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)) := by
    rw [Sound.read_cons_ne _ _ _ _ (by simp [Slot.of]), pairRead]
    rfl
  have secondFound : opValue projected (self + 5) secondOp =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
        (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))) :=
    opValue_second projected (self + 5) (self + 3) element state pairRead'
  have projections : Sound.Extends product (self + 3) [pairOp, firstOp, secondOp] _ _ _ :=
    Sound.Extends.append
      (Sound.Extends.append (Sound.Extends.single product (self + 3) pairOp _ pairFound)
        (Sound.Extends.single paired (self + 4) firstOp _ firstFound)
        (by simp [pairOp, Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf]))
      (Sound.Extends.single projected (self + 5) secondOp _ secondFound)
      (by simp [pairOp, firstOp, Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf])
  let inner := Slot.of (self + 5) secondOp :: projected
  have stateRead : read inner (self + 5) state = some (QuasiBorel.Space.first _ _) :=
    Sound.read_cons_self _ _
  have elementRead : read inner (self + 4) element =
      some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)) := by
    rw [Sound.read_cons_ne _ _ _ _
        (by simp [Slot.of]),
      show read projected (self + 4) element = some (QuasiBorel.Space.first _ _)
        from Sound.read_cons_self _ _]
    rfl
  have frame : ∀ level < self + 2, ∀ ty : Ty, read inner level ty =
      (read slots level ty).map fun value => QuasiBorel.Hom.comp value
        (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
              (QuasiBorel.Space.second _ _)))) := by
    intro level below ty
    rw [Sound.read_cons_ne _ _ _ _
        (by simp [Slot.of]; omega), Sound.read_cons_ne _ _ _ _
        (by simp [Slot.of]; omega), Sound.read_cons_ne _ _ _ _
        (by simp [Slot.of]; omega),
      Sound.read_cons_ne _ _ _ _ (by show level ≠ self + 1 + 1; omega)]
    rcases read slots level ty with _ | value
    · rfl
    · rfl
  have innerPlaced : Sound.place inner (element :: state :: source)
        ((self + 4) :: (self + 5) :: scope) =
      some (QuasiBorel.Space.pair
        (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp placed
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
              (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                  (QuasiBorel.Space.second _ _))))))) := by
    rw [Sound.place_cons, Sound.place_cons, stateRead, elementRead,
      Sound.place_frame _ frame source scope below, found]
    rfl
  have innerBelow : ∀ level ∈ (self + 4) :: (self + 5) :: scope, level < self + 6 := by
    intro level member
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | member
    · omega
    · omega
    · have := below level member
      omega
  obtain ⟨final, drop, result, reading, _, law⟩ :=
    stepLawful _ (self + 6) inner _ lowerable innerPlaced innerBelow
  refine ⟨QuasiBorel.Hom.comp
      (QuasiBorel.Hom.comp stepLaw
        (QuasiBorel.Space.pair
          (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
          (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
            (QuasiBorel.Hom.comp placed
              (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
                    (QuasiBorel.Space.second _ _))))))))
      (QuasiBorel.Hom.comp
        (QuasiBorel.Space.pair
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _)
            (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)))
          (QuasiBorel.Hom.identity _))
        (QuasiBorel.Hom.comp
          (QuasiBorel.Space.pair
            (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))
            (QuasiBorel.Hom.identity _))
          (QuasiBorel.Space.pair
            (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.first _ _))
            (QuasiBorel.Hom.identity _)))),
    ?_, fun head current point => by
      simp only [QuasiBorel.Hom.comp_apply]
      rfl⟩
  rw [regionLaw.eq_1]
  show opsLaw .sfin product (self + 3) ([pairOp, firstOp, secondOp] ++ _) _ = _
  rw [Sound.opsLaw_append, Sound.opsLaw_quiet _ _ _ _ (fun op member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;>
        simp [Lower.Quiet, Dialect.Op.mnemonic, pairOp, firstOp, secondOp]), projections.1]
  rw [show self + 3 + Dialect.Op.levelsOf [pairOp, firstOp, secondOp] = self + 6 by
      simp [pairOp, firstOp, secondOp, Dialect.Op.levelsOf, Dialect.Op.levels,
        Dialect.Region.levelsOf]]
  rw [law _
      (QuasiBorel.Hom.comp (Laws.unit .sfin (space state))
        (QuasiBorel.Space.first (space state) (environment (context inner))))
      (by
        show (read final
              (Lower.emitUnchecked budget step ((self + 4) :: (self + 5) :: scope) (self + 6)).1
              state).map
            _ = _
        rw [reading]
        rfl)]
  rw [Option.map_some, bindContext_unit_first]
  rfl

/-- A fold whose list is held beside its parameter, read at a point the
parameter extends: the fold at the list there. -/
theorem iterateLaw_held {parameter before : QuasiBorel.Space randomSource} {element state : Ty}
    (list : QuasiBorel.Hom parameter (space (.list element)))
    (start : QuasiBorel.Hom (QuasiBorel.Space.product (space (.list element)) parameter)
      (space state))
    (step : QuasiBorel.Hom
      (QuasiBorel.Space.product (space (.product element state))
        (QuasiBorel.Space.product (space (.list element)) parameter))
      (laws .sfin (space state)))
    (extended : QuasiBorel.Hom before parameter) (point : before.Carrier) :
    (QuasiBorel.Hom.comp
        (QuasiBorel.Hom.comp
          (iterateLaw (element := element) .sfin (QuasiBorel.Space.first _ _) start step)
          (QuasiBorel.Space.pair list (QuasiBorel.Hom.identity _)))
        extended) point =
      iterateLaw (element := element) .sfin (QuasiBorel.Space.first _ _) start step
        (list (extended point), extended point) :=
  rfl

/-- A `foldM` over a shape's positions delivers its fold's law through one
`shape_chain`. -/
theorem codeLawful_shapeFold [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {context : Ctx}
    {element state : Ty} {grade : Grade} {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {rows : Val context (.list element)}
    {initialLaw : QuasiBorel.Hom (environment context) (laws .sfin (space state))}
    {stepLaw : QuasiBorel.Hom (environment (element :: state :: context))
      (laws .sfin (space state))}
    (listed : Lower.positional rows = true)
    (rowsSafe : Safe rows Probability.Measure.Set.univ)
    (initialLawful : Sound.CodeLawful budget initial initialLaw)
    (stepLawful : Sound.CodeLawful budget step stepLaw) :
    Sound.CodeLawful budget (Phrase.foldM initial step rows)
      (foldMLaw (Meaning.meaning rows rowsSafe) initialLaw stepLaw) := by
  intro scope next slots placed lowerable found below
  obtain ⟨_, _, initialLowerable, stepLowerable, _⟩ :=
    Lower.Fragment.lowerable_foldM lowerable
  rw [emit_shapeFold _ _ _ _ _ listed]
  obtain ⟨middle, initialDrop, initialResult, initialRead, initialFrame, initialRun⟩ :=
    initialLawful scope next slots placed initialLowerable found below
  have initialEmitted := Lower.Wellformed.emit_lowerable_scoped (budget := budget) initial scope
    next initialLowerable (Sound.place_long slots context scope placed found) below
  have initialGrowth := initialEmitted.growth
  have initialBefore : Nat.lt (Lower.emitUnchecked budget initial scope next).1
      (Lower.emitUnchecked budget initial scope next).2.2 := initialEmitted.2.2
  generalize Lower.emitUnchecked budget initial scope next = I
    at initialRead initialRun initialGrowth initialBefore ⊢
  have middleBelow : ∀ level ∈ scope, level < I.2.2 := fun level member => by
    have := below level member
    omega
  have middlePlaced : Sound.place middle context scope =
      some (QuasiBorel.Hom.comp placed initialDrop) := by
    rw [Sound.place_frame initialDrop initialFrame context scope below, found]
    rfl
  have unitFound : opValue middle I.2.2 (.mk .unit [] .unit [] []) =
      some (QuasiBorel.Hom.constant _ _ ()) := by
    rw [opValue_payload _ _ .unit [] .unit [] []
        (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)]
    rfl
  have all := Sound.Extends.single middle I.2.2 (.mk .unit [] .unit [] []) _ unitFound
  obtain ⟨list, listFound, listEqual⟩ := positional_law rows listed rowsSafe
    (Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle)
  have initialRead' :
      read (Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle) I.1 state =
      some (QuasiBorel.Hom.comp initialResult (QuasiBorel.Space.second _ _)) := by
    rw [all.2.2 I.1 initialBefore state, initialRead]
    rfl
  have initialHeld :
      read (⟨I.2.2 + 1, .list element, none⟩ ::
          Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle) I.1 state =
      some (QuasiBorel.Hom.comp
        (QuasiBorel.Hom.comp initialResult (QuasiBorel.Space.second _ _))
        (QuasiBorel.Space.second _ _)) := by
    rw [Sound.read_cons_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt initialBefore)),
      initialRead']
    rfl
  have unitRead :
      read (Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle) I.2.2 .unit =
        some (QuasiBorel.Space.first _ _) :=
    Sound.read_cons_self _ _
  have unitHeld :
      read (⟨I.2.2 + 1, .list element, none⟩ ::
          Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle) I.2.2 .unit =
        some (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)) := by
    rw [Sound.read_cons_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self I.2.2)), unitRead]
    rfl
  have selfBelow : ∀ level ∈ scope, level < I.2.2 + 2 := fun level member => by
    have := middleBelow level member
    omega
  have placedUnit :
      Sound.place (Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle) context scope =
      some (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed initialDrop)
        (QuasiBorel.Space.second _ _)) := by
    rw [Sound.place_frame _ all.2.2 context scope middleBelow, middlePlaced]
    rfl
  have placedHeld :
      Sound.place (⟨I.2.2 + 1, .list element, none⟩ ::
          Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle) context scope =
      some (QuasiBorel.Hom.comp
        (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed initialDrop)
          (QuasiBorel.Space.second _ _))
        (QuasiBorel.Space.second _ _)) := by
    rw [Sound.place_frame (slots := Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle)
        (final := ⟨I.2.2 + 1, .list element, none⟩ ::
          Slot.of I.2.2 (.mk .unit [] .unit [] []) :: middle)
        (next := I.2.2 + 1) (QuasiBorel.Space.second _ _)
        (fun level levelBelow ty => Sound.read_cons_ne _ _ _ _ (Nat.ne_of_lt levelBelow))
        context scope (fun level member => Nat.lt_succ_of_lt (middleBelow level member)),
      placedUnit]
    rfl
  obtain ⟨regionStep, region, stepAt⟩ :=
    regionLaw_foldM (budget := budget) stepLowerable stepLawful placedHeld selfBelow
  have stepEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) step
      ((I.2.2 + 4) :: (I.2.2 + 5) :: scope) (I.2.2 + 6) stepLowerable
      (by
        simp only [List.length_cons]
        have := Sound.place_long slots context scope placed found
        omega)
      (by
        intro level member
        simp only [List.mem_cons] at member
        rcases member with rfl | rfl | member
        · omega
        · omega
        · have := selfBelow level member
          omega)
  have stepLevels := stepEmitted.2.1
  generalize Lower.emitUnchecked budget step ((I.2.2 + 4) :: (I.2.2 + 5) :: scope) (I.2.2 + 6) = S
    at region stepLevels ⊢
  let restAt : QuasiBorel.Hom (environment (Law.context middle)) (laws .sfin (space state)) :=
    QuasiBorel.Hom.comp (restLaw (Meaning.meaning rows rowsSafe) stepLaw)
      (QuasiBorel.Space.pair initialResult (QuasiBorel.Hom.comp placed initialDrop))
  obtain ⟨final, finalDrop, result, resultRead, finalFrame, finalRun⟩ :=
    Sound.finishCode all
      (by
        intro op member
        simp only [List.mem_singleton] at member
        subst member
        simp [Lower.Quiet, Dialect.Op.mnemonic])
      (I.2.2 + 1)
      (by simp [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf])
      (.mk .shapeChain [I.1, I.2.2] state []
        [foldRegion element state I.2.2 S.2.1 S.1])
      S.2.2
      (by
        rw [stepLevels]
        simp [foldRegion, Dialect.Op.levels, Dialect.Op.levelsOf, Dialect.Region.levelsOf,
          Dialect.Region.levels] <;> omega)
      (QuasiBorel.Hom.comp
        (iterateLaw (element := element) .sfin
          (QuasiBorel.Space.first (space (.list element)) _)
          (QuasiBorel.Hom.comp
            (QuasiBorel.Hom.comp initialResult (QuasiBorel.Space.second _ _))
            (QuasiBorel.Space.second _ _))
          (QuasiBorel.Hom.comp regionStep
            (QuasiBorel.Space.pair
              (QuasiBorel.Space.pair
                (QuasiBorel.Hom.comp
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
                  (QuasiBorel.Space.second _ _))
                (QuasiBorel.Space.first _ _))
              (QuasiBorel.Space.second _ _))))
        (QuasiBorel.Space.pair list (QuasiBorel.Hom.identity _)))
      (by
        unfold foldRegion at region ⊢
        rw [opLaw_shapeChain]
        simp only [listFound, initialHeld, unitHeld, Option.bind, region]
          <;> rfl)
      (meaning := restAt)
      (by
        apply QuasiBorel.Hom.ext
        intro point
        refine (iterateLaw_held list _ _ _ point).trans ?_
        refine (iterateLaw_congr_at (point' := (initialResult point, placed (initialDrop point)))
          (values' := QuasiBorel.Hom.comp (Meaning.meaning rows rowsSafe)
            (QuasiBorel.Space.second _ _))
          (start' := QuasiBorel.Space.first _ _)
          (step' := QuasiBorel.Hom.comp stepLaw (stepPoint context element state))
          (listEqual _ _) rfl fun pair => ?_)
        obtain ⟨head, current⟩ := pair
        exact stepAt head current _)
  refine ⟨final, QuasiBorel.Hom.comp initialDrop finalDrop, result, resultRead, ?_, ?_⟩
  · intro other otherBelow ty
    rw [finalFrame other (by omega) ty, initialFrame other otherBelow ty]
    rcases read slots other ty with _ | value
    · rfl
    · rfl
  · intro codomain continuation kernel reads
    have foldStep := finalRun continuation
      (QuasiBorel.Hom.comp kernel
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp initialDrop (QuasiBorel.Space.second _ _))))
      (reads.trans rfl)
    show opsLaw .sfin slots next (I.2.1 ++ _) continuation = _
    rw [Sound.opsLaw_append, initialRun _
        (Laws.bindContext .sfin
          (QuasiBorel.Hom.comp (restLaw (Meaning.meaning rows rowsSafe) stepLaw)
            (QuasiBorel.Space.pair
              (QuasiBorel.Space.first (space state) (environment (Law.context slots)))
              (QuasiBorel.Hom.comp placed
                (QuasiBorel.Space.second (space state) (environment (Law.context slots))))))
          (QuasiBorel.Hom.comp
            (QuasiBorel.Hom.comp kernel
              (QuasiBorel.Space.pair
                (QuasiBorel.Space.first (space state)
                  (QuasiBorel.Space.product (space state) (environment (Law.context slots))))
                (QuasiBorel.Hom.comp
                  (QuasiBorel.Space.second (space state) (environment (Law.context slots)))
                  (QuasiBorel.Space.second (space state)
                    (QuasiBorel.Space.product (space state) (environment (Law.context slots)))))))
            (QuasiBorel.Space.swap _ _)))
        (foldStep.trans (congrArg some (by
          apply QuasiBorel.Hom.ext
          intro point
          show Laws.bindContext .sfin _ _ point =
            Laws.bindContext
              (parameter :=
                QuasiBorel.Space.product (space state) (environment (Law.context slots)))
              .sfin _ _ (initialResult point, initialDrop point)
          rw [Laws.bindContext_apply]
          exact (Laws.bindContext_apply .sfin _ _ point).trans rfl)))]
    exact congrArg some (Sound.bindContext_assoc initialLaw
      (restLaw (Meaning.meaning rows rowsSafe) stepLaw) placed kernel)

/-- A `foldM` delivers its fold's law: its initial code's law bound against the
fold of its step's law over its list. -/
theorem codeLawful_foldM [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful] {context : Ctx}
    {element state : Ty} {grade : Grade} {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {rows : Val context (.list element)}
    {initialLaw : QuasiBorel.Hom (environment context) (laws .sfin (space state))}
    {stepLaw : QuasiBorel.Hom (environment (element :: state :: context))
      (laws .sfin (space state))}
    (rowsSafe : Safe rows Probability.Measure.Set.univ)
    (initialLawful : Sound.CodeLawful budget initial initialLaw)
    (stepLawful : Sound.CodeLawful budget step stepLaw) :
    Sound.CodeLawful budget (Phrase.foldM initial step rows)
      (foldMLaw (Meaning.meaning rows rowsSafe) initialLaw stepLaw) := by
  by_cases listed : Lower.positional rows = true
  · exact codeLawful_shapeFold listed rowsSafe initialLawful stepLawful
  intro scope next slots placed lowerable found below
  obtain ⟨_, _, initialLowerable, stepLowerable, rowsLowered⟩ :=
    Lower.Fragment.lowerable_foldM lowerable
  rw [emit_foldM _ _ _ _ _ listed]
  obtain ⟨middle, initialDrop, initialResult, initialRead, initialFrame, initialRun⟩ :=
    initialLawful scope next slots placed initialLowerable found below
  have initialEmitted := Lower.Wellformed.emit_lowerable_scoped (budget := budget) initial scope
    next initialLowerable (Sound.place_long slots context scope placed found) below
  have initialGrowth := initialEmitted.growth
  have initialBefore : Nat.lt (Lower.emitUnchecked budget initial scope next).1
      (Lower.emitUnchecked budget initial scope next).2.2 := initialEmitted.2.2
  generalize Lower.emitUnchecked budget initial scope next = I
    at initialRead initialRun initialGrowth initialBefore ⊢
  have middleBelow : ∀ level ∈ scope, level < I.2.2 := fun level member => by
    have := below level member
    omega
  have middlePlaced : Sound.place middle context scope =
      some (QuasiBorel.Hom.comp placed initialDrop) := by
    rw [Sound.place_frame initialDrop initialFrame context scope below, found]
    rfl
  obtain ⟨rowsFinal, extended, drop, run, rowsReads, counter, rowsBefore⟩ :=
    Sound.first_child (Sound.lawful (budget := budget) rows) rowsSafe rowsLowered middlePlaced
      middleBelow
  obtain ⟨list, listRead, listEqual⟩ := rowsReads
  generalize rowsEq : Lower.emitUnchecked budget rows scope I.2.2 = R
    at run listRead counter rowsBefore ⊢
  have unitFound : opValue rowsFinal R.2.2 (.mk .unit [] .unit [] []) =
      some (QuasiBorel.Hom.constant _ _ ()) := by
    rw [opValue_payload _ _ .unit [] .unit [] []
        (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)]
    rfl
  have unitRun := Sound.Extends.single rowsFinal R.2.2 (.mk .unit [] .unit [] []) _ unitFound
  have all := Sound.Extends.append run unitRun counter
  have rowsGrowth : I.2.2 ≤ R.2.2 := by
    have : R.2.2 = I.2.2 + Dialect.Op.levelsOf R.2.1 := counter
    omega
  have listRead' :
      read (Slot.of R.2.2 (.mk .unit [] .unit [] []) :: rowsFinal) R.1 (.list element) =
      some (QuasiBorel.Hom.comp list (QuasiBorel.Space.second _ _)) := by
    rw [Sound.read_cons_ne _ _ _ _ (by simp only [Slot.of]; exact Nat.ne_of_lt rowsBefore),
      listRead]
    rfl
  have initialRead' :
      read (Slot.of R.2.2 (.mk .unit [] .unit [] []) :: rowsFinal) I.1 state =
      some (QuasiBorel.Hom.comp initialResult
        (QuasiBorel.Hom.comp drop (QuasiBorel.Space.second _ _))) := by
    rw [all.2.2 I.1 initialBefore state, initialRead]
    rfl
  have unitRead :
      read (Slot.of R.2.2 (.mk .unit [] .unit [] []) :: rowsFinal) R.2.2 .unit =
        some (QuasiBorel.Space.first _ _) :=
    Sound.read_cons_self _ _
  have selfBelow : ∀ level ∈ scope, level < R.2.2 + 2 := fun level member => by
    have := middleBelow level member
    omega
  have placedFinal :
      Sound.place (Slot.of R.2.2 (.mk .unit [] .unit [] []) :: rowsFinal) context scope =
      some (QuasiBorel.Hom.comp (QuasiBorel.Hom.comp placed initialDrop)
        (QuasiBorel.Hom.comp drop (QuasiBorel.Space.second _ _))) := by
    rw [Sound.place_frame _ all.2.2 context scope middleBelow, middlePlaced]
    rfl
  obtain ⟨regionStep, region, stepAt⟩ :=
    regionLaw_foldM (budget := budget) stepLowerable stepLawful placedFinal selfBelow
  have stepEmitted :=
    Lower.Wellformed.emit_lowerable_scoped (budget := budget) step
      ((R.2.2 + 4) :: (R.2.2 + 5) :: scope) (R.2.2 + 6) stepLowerable
      (by
        simp only [List.length_cons]
        have := Sound.place_long slots context scope placed found
        omega)
      (by
        intro level member
        simp only [List.mem_cons] at member
        rcases member with rfl | rfl | member
        · omega
        · omega
        · have := selfBelow level member
          omega)
  have stepLevels := stepEmitted.2.1
  generalize Lower.emitUnchecked budget step ((R.2.2 + 4) :: (R.2.2 + 5) :: scope) (R.2.2 + 6) = S
    at region stepLevels ⊢
  let restAt : QuasiBorel.Hom (environment (Law.context middle)) (laws .sfin (space state)) :=
    QuasiBorel.Hom.comp (restLaw (Meaning.meaning rows rowsSafe) stepLaw)
      (QuasiBorel.Space.pair initialResult (QuasiBorel.Hom.comp placed initialDrop))
  obtain ⟨final, finalDrop, result, resultRead, finalFrame, finalRun⟩ :=
    Sound.finishCode all
      (by
        intro op member
        rcases List.mem_append.mp member with member | member
        · exact Lower.Quiet.emit_quiet (budget := budget) rows scope I.2.2 op
            (by rw [rowsEq]; exact member)
        · simp only [List.mem_singleton] at member
          subst member
          simp [Lower.Quiet, Dialect.Op.mnemonic])
      (R.2.2 + 1)
      (by
        simp only [Dialect.Op.levelsOf_append, Dialect.Op.levelsOf, Dialect.Op.levels,
          Dialect.Region.levelsOf]
        have : R.2.2 = I.2.2 + Dialect.Op.levelsOf R.2.1 := counter
        omega)
      (.mk .dataChain [R.1, I.1, R.2.2] state []
        [foldRegion element state R.2.2 S.2.1 S.1])
      S.2.2
      (by
        rw [stepLevels]
        simp [foldRegion, Dialect.Op.levels, Dialect.Op.levelsOf, Dialect.Region.levelsOf,
          Dialect.Region.levels] <;> omega)
      (iterateLaw .sfin (QuasiBorel.Hom.comp list (QuasiBorel.Space.second _ _))
        (QuasiBorel.Hom.comp initialResult
          (QuasiBorel.Hom.comp drop (QuasiBorel.Space.second _ _)))
        (QuasiBorel.Hom.comp regionStep
          (QuasiBorel.Space.pair
            (QuasiBorel.Space.pair
              (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
              (QuasiBorel.Space.first _ _))
            (QuasiBorel.Space.second _ _))))
      (by
        unfold foldRegion at region ⊢
        rw [opLaw_dataChain]
        simp only [listRead', initialRead', unitRead, Option.bind, region, Option.map_some]
          <;> rfl)
      (meaning := restAt)
      (by
        apply QuasiBorel.Hom.ext
        intro point
        have back : drop (extended point) = point := Sound.hom_apply run.2.1 point
        have listAt : list (extended point) =
            Meaning.meaning rows rowsSafe (placed (initialDrop point)) :=
          Sound.hom_apply listEqual point
        change iterateLaw .sfin
            (QuasiBorel.Hom.comp list (QuasiBorel.Space.second _ _))
            (QuasiBorel.Hom.comp initialResult
              (QuasiBorel.Hom.comp drop (QuasiBorel.Space.second _ _)))
            (QuasiBorel.Hom.comp regionStep
              (QuasiBorel.Space.pair
                (QuasiBorel.Space.pair
                  (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _))
                  (QuasiBorel.Space.first _ _))
                (QuasiBorel.Space.second _ _)))
            ((), extended point) =
          iterateLaw .sfin
            (QuasiBorel.Hom.comp (Meaning.meaning rows rowsSafe) (QuasiBorel.Space.second _ _))
            (QuasiBorel.Space.first _ _)
            (QuasiBorel.Hom.comp stepLaw (stepPoint context element state))
            (initialResult point, placed (initialDrop point))
        refine iterateLaw_congr_at listAt (congrArg initialResult back) fun pair => ?_
        obtain ⟨head, current⟩ := pair
        refine (stepAt head current _).trans ?_
        exact congrArg (fun environment => stepLaw (head, current, environment))
          (congrArg (fun inner => placed (initialDrop inner)) back))
  refine ⟨final, QuasiBorel.Hom.comp initialDrop finalDrop, result, resultRead, ?_, ?_⟩
  · intro other otherBelow ty
    rw [finalFrame other (by omega) ty, initialFrame other otherBelow ty]
    rcases read slots other ty with _ | value
    · rfl
    · rfl
  · intro codomain continuation kernel reads
    have foldStep := finalRun continuation
      (QuasiBorel.Hom.comp kernel
        (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
          (QuasiBorel.Hom.comp initialDrop (QuasiBorel.Space.second _ _))))
      (reads.trans rfl)
    show opsLaw .sfin slots next (I.2.1 ++ R.2.1 ++ _) continuation = _
    rw [List.append_assoc, List.append_cons R.2.1 (Dialect.Op.mk .unit [] .unit [] []),
      Sound.opsLaw_append, initialRun _
        (Laws.bindContext .sfin
          (QuasiBorel.Hom.comp (restLaw (Meaning.meaning rows rowsSafe) stepLaw)
            (QuasiBorel.Space.pair
              (QuasiBorel.Space.first (space state) (environment (Law.context slots)))
              (QuasiBorel.Hom.comp placed
                (QuasiBorel.Space.second (space state) (environment (Law.context slots))))))
          (QuasiBorel.Hom.comp
            (QuasiBorel.Hom.comp kernel
              (QuasiBorel.Space.pair
                (QuasiBorel.Space.first (space state)
                  (QuasiBorel.Space.product (space state) (environment (Law.context slots))))
                (QuasiBorel.Hom.comp
                  (QuasiBorel.Space.second (space state) (environment (Law.context slots)))
                  (QuasiBorel.Space.second (space state)
                    (QuasiBorel.Space.product (space state) (environment (Law.context slots)))))))
            (QuasiBorel.Space.swap _ _)))
        (foldStep.trans (congrArg some (by
          apply QuasiBorel.Hom.ext
          intro point
          show Laws.bindContext .sfin _ _ point =
            Laws.bindContext
              (parameter :=
                QuasiBorel.Space.product (space state) (environment (Law.context slots)))
              .sfin _ _ (initialResult point, initialDrop point)
          rw [Laws.bindContext_apply]
          exact (Laws.bindContext_apply .sfin _ _ point).trans rfl)))]
    exact congrArg some (Sound.bindContext_assoc initialLaw
      (restLaw (Meaning.meaning rows rowsSafe) stepLaw) placed kernel)

end RePPL.Choir.Law.Iterate
