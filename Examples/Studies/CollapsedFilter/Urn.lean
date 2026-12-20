module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Ch.Meaning.FirstOrder.Fold
public import Examples.Studies.CollapsedFilter.Support.Assignment
public import Examples.Studies.PitmanYorFilter.Model

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! # The urn first

The example's mixture draws the table of means, then seats each item from the
seating so far, reads the mean at its label and scores the item there. No step
reads the table except through its score, so every score can wait until the
urn has seated every item. The library owns the general score-deferral law, Mixture.lean owns the
following table exchange, and this module owns allocation over runtime coordinates.

The urn records each runtime item's label in its assignment slot. One fixed
step selects earlier coordinates from the declared schema and reads their
keys. The source has one runtime fold, independent of the active list's
length. With schema capacity `n` and `m` active rows, selection costs `O(mn)`
and the assignment occupies `O(n)` space; the complete `n`-row urn still
performs `O(n²)` work.
-/

namespace Examples.Studies.CollapsedFilter.Urn

open RePPL


open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Meaning.Fold.Rule RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.FirstOrder Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel
open Probability.Measure (Set)

-- Imported semantic-list equations need the carrier visible.
attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

/-- Closes safety goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-! ### Laws -/

/-- A score followed by code scales the code's law by the weight. -/
theorem meaning_score_bind {current : Ctx} {result : Ty} (weight : Val current (.real .nonneg))
    (body : Code (.unit :: current) .sfin result)
    (safe : Safe (Phrase.bind (left := .sfin) (right := .sfin) (.score weight) body) Set.univ)
    (weightS : Safe weight Set.univ) (bodyS : Safe body Set.univ)
    (input : (environment current).Carrier) :
    meaning (Phrase.bind (left := .sfin) (right := .sfin) (.score weight) body) safe input =
      SFinite.scale (space result)
        (Real.ENNReal.finite (meaning weight weightS input), meaning body bodyS ((), input)) := by
  refine (bind_embed_everywhere (left := .sfin) (right := .sfin) (.score weight) body safe
      (Safe.score weightS) bodyS input).trans
    ?_
  rw [score_apply weight (Safe.score weightS) weightS input]
  change SFinite.bind (scoreValue (meaning weight weightS input)) _ = _
  rw [scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  rfl

/-- Keep lifted global readings abstract when comparing compound programs. -/
private theorem global_lift {current : Ctx} {result : Ty} (body : Code current .prob result)
    (safe : Safe body Set.univ) (point : (environment current).Carrier) :
    meaning (.lift body) (Safe.lift safe) point =
      Laws.embed .prob (space result) (meaning body safe point) :=
  (meaning_apply _ _ point).trans ((lift_apply body (Safe.lift safe) ⟨point, trivial⟩).trans
    (congrArg SFinite.ofProbability (meaning_apply body safe point).symm))

/-- Equal phrases mean alike. -/
theorem meaning_eq_of {current : Ctx} {judgment : Judgment} {first second : Phrase current judgment}
    (same : first = second) (firstS : Safe first Set.univ) (secondS : Safe second Set.univ) :
    meaning first firstS = meaning second secondS := by
  subst same
  rfl

/-! ### The urn -/

section Urn

variable {context : Ctx} {n : Nat}
  (chooser : Code (.list .nat :: context) .sfin (.product .nat .unit))

/-- The chooser reads the keys before the runtime item. -/
def seatingSubst (item : Val (Assignment n :: context) (.index [n])) :
    Substitution (.list .nat :: context) (Assignment n :: context)
  | _, .head =>
      keysOf (ch% assignment ⊢ assignment)
        (ch% (earlierItems (n := n) (m := n)) (itemCoordinates n) item)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Record the chosen key at the runtime item's slot. -/
abbrev seated (item : Val (Assignment n :: context) (.index [n])) :
    Val (.product .nat .unit :: Assignment n :: context) (Assignment n) :=
  ch% assignment, choice ⊢ seatAt (n := n) assignment item choice.1

/-- Seat a runtime item using one fixed chooser substitution and slot update. -/
def seatStep (item : Val (Assignment n :: context) (.index [n])) :
    Code (Assignment n :: context) .sfin (Assignment n) :=
  ch% do
    let choice ← chooser.subst (seatingSubst item)
    lift (pure (seated item))

/-- The assignment before any item is seated. -/
def unseated : Code context .sfin (Assignment n) := ch% lift (pure ⟨(item : Fin [n]) ↦ 0⟩)

/-- The fixed empty assignment is safe everywhere. -/
theorem unseated_safe : Safe (unseated (context := context) (n := n)) Set.univ :=
  Safe.lift (Safe.ret (Safe.tabulate (Safe.nat 0)))

/-- The one runtime urn extension, with the coordinate before the assignment. -/
def urnStep : Code (.index [n] :: Assignment n :: context) .sfin (Assignment n) :=
  (seatStep (chooser.rename (Renaming.lift (Renaming.weaken (.index [n]))))
      (ch% item, assignment ⊢ item)).rename
    Laws.swap

/-- The urn reads its active coordinates from one runtime list. -/
def urnUpTo (items : Val context (.list (.index [n]))) : Code context .sfin (Assignment n) :=
  ch% Code.foldM unseated (urnStep (n := n) chooser) items

variable {chooser} (chooserS : Safe chooser Set.univ)

theorem seatingSubst_images {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) {ty : Ty} (boundVar : Var (.list .nat :: context) ty) :
    Safe (seatingSubst item boundVar) Set.univ := by
  cases boundVar with
  | head => exact keysOf_safe (Safe.var _) (earlierItems_safe itemS)
  | tail => exact Safe.var _

theorem seated_safe {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) : Safe (seated item) Set.univ :=
  seatAt_safe (Safe.var _) (Safe.rename item (Renaming.weaken _) itemS)
    (Safe.projectFirst (Safe.var _))

include chooserS in
theorem seatStep_safe {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) : Safe (seatStep chooser item) Set.univ :=
  Safe.bind (Safe.subst chooser _ (seatingSubst_images itemS) chooserS)
    (Safe.lift (Safe.ret (seated_safe itemS)))

include chooserS in
theorem urnStep_safe : Safe (urnStep (n := n) chooser) Set.univ :=
  Safe.rename _ Laws.swap
    (seatStep_safe (chooser := chooser.rename (Renaming.lift (Renaming.weaken (.index [n]))))
      (Safe.rename chooser _ chooserS)
      (item := (ch% item, _ ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
      (Safe.var _))

include chooserS in
theorem urnUpTo_safe {items : Val context (.list (.index [n]))} (itemsS : Safe items Set.univ) :
    Safe (urnUpTo chooser items) Set.univ :=
  Fold.foldM_safe (initial := unseated) (step := urnStep (n := n) chooser) (ys := items)
    unseated_safe (urnStep_safe (n := n) (chooser := chooser) chooserS) itemsS

/-- A step's law is the chooser at the keys of the selected runtime prefix,
followed by the runtime slot update. -/
theorem seatStep_bind {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom (space (Assignment n)) (SFinite.object target))
    (chosen : Hom (space (.product .nat .unit)) (SFinite.object target))
    (spec : ∀ choice,
      chosen choice =
        kernel (meaning (seated item) (seated_safe itemS) (choice, (assignment, outer)))) :
    SFinite.bind
        (Laws.embed .sfin _
          (meaning (seatStep chooser item) (seatStep_safe chooserS itemS) (assignment, outer)))
        kernel =
      SFinite.bind
        (Laws.embed .sfin _
          (meaning chooser chooserS
            (List.encode (element := .nat)
                ((List.decode (meaning
                    (.app
                      (.app ((earlierItems (n := n)).subst RePPL.Ch.Syntax.Binding.Substitution.empty)
                        (itemCoordinates n))
                      item)
                    (earlierItems_safe itemS) (assignment, outer))).map
                  (fun other => assignment other)),
              outer)))
        chosen := by
  have substitutedS := Safe.subst chooser _ (seatingSubst_images itemS) chooserS
  have liftS : Safe (Phrase.lift (Phrase.ret (seated item))) Set.univ :=
    Safe.lift (Safe.ret (seated_safe itemS))
  rw [show Laws.embed .sfin _
        (meaning (seatStep chooser item) (seatStep_safe chooserS itemS) (assignment, outer)) = _
      from bind_embed_everywhere (left := .sfin) (right := .sfin) _ _ (seatStep_safe chooserS itemS)
        substitutedS liftS (assignment, outer),
    SFinite.bind_assoc]
  refine SFinite.bind_congr (congrArg (Laws.embed .sfin _) (subst_at chooser chooserS _
        (seatingSubst_images itemS) substitutedS _ _ (fun boundVar => by
          cases boundVar with
          | head =>
              have assignmentS : Safe (.var .head : Val (Assignment n :: context) (Assignment n))
                  Set.univ := by safe
              have keysS := keysOf_safe assignmentS (earlierItems_safe itemS)
              have read :=
                keysOf_apply assignmentS (earlierItems_safe itemS) keysS (assignment, outer)
              dsimp only [Val.var] at read
              rw [var_apply] at read
              exact read
          | tail => exact var_apply _ _ _))) (fun choice => ?_)
  refine Eq.trans ?_ (spec choice).symm
  change SFinite.bind (Laws.embed .sfin _ (meaning (Phrase.lift (Phrase.ret (seated item))) liftS
    (choice, (assignment, outer)))) kernel = _
  rw [lift_ret_at]
  exact SFinite.pure_bind _ kernel

/-- Read a swapped step while its syntax remains abstract. -/
private theorem swappedKernel_apply {row state : Ty}
    (step : Code (state :: row :: context) .sfin state) (stepS : Safe step Set.univ)
    (outer : (environment context).Carrier) (value : (space row).Carrier)
    (point : (space state).Carrier) :
    Fold.stepKernel (step.rename Laws.swap) (Safe.rename step Laws.swap stepS) outer value point =
      meaning step stepS (point, value, outer) :=
  rename_at step stepS Laws.swap (Safe.rename step Laws.swap stepS) (value, point, outer)
    (point, value, outer) (Laws.swap_agreement _ _ _)

/-- Equal fixed source steps give equal semantic kernels without expanding
those steps inside a dependent safety argument. -/
private theorem stepKernel_equal {row state : Ty} {grade : Grade}
    {first second : Code (row :: state :: context) grade state} (same : first = second)
    (firstS : Safe first Set.univ) (secondS : Safe second Set.univ)
    (outer : (environment context).Carrier) (value : (space row).Carrier) :
    Fold.stepKernel first firstS outer value = Fold.stepKernel second secondS outer value := by
  cases same
  rfl

private theorem urnStep_code :
    urnStep (n := n) chooser =
      (seatStep (chooser.rename (Renaming.lift (Renaming.weaken (.index [n]))))
          (ch% item, assignment ⊢ item)).rename
        Laws.swap :=
  rfl

-- The source equation is the only expansion needed at the semantic boundary.
attribute [local irreducible] urnStep

/-- The one runtime extension chooses from the preceding slots and writes
its label at the selected slot. No coordinate is used to construct source. -/
theorem urnStep_bind (item : Fin n) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom (space (Assignment n)) (SFinite.object target))
    (chosen : Hom (space (.product .nat .unit)) (SFinite.object target))
    (spec : ∀ choice,
      chosen choice =
        kernel (meaning (seatAt (n := n)) (Safe.of_pure
            (by rfl) (region := _)) () assignment (item, ()) choice.1)) :
    SFinite.bind
        (Fold.stepKernel (urnStep (n := n) chooser)
          (urnStep_safe (n := n) (chooser := chooser) chooserS) outer (item, ()) assignment)
        kernel =
      SFinite.bind
        (meaning chooser chooserS
          (List.encode (element := .nat)
              (((List.finRange n).take item.val).map (fun other => assignment (other, ()))),
            outer))
        chosen := by
  let moved := chooser.rename (Renaming.lift (Renaming.weaken (.index [n])))
  let coordinate : Val (Assignment n :: .index [n] :: context) (.index [n]) := ch% item, _ ⊢ item
  have coordinateS : Safe coordinate Set.univ := by safe
  have movedS : Safe moved Set.univ :=
    Safe.rename chooser (Renaming.lift (Renaming.weaken (.index [n]))) chooserS
  have oneS : Safe (seatStep moved coordinate) Set.univ :=
    seatStep_safe (chooser := moved) (item := coordinate) movedS coordinateS
  have stepCode : urnStep (n := n) chooser = (seatStep moved coordinate).rename Laws.swap :=
    urnStep_code (n := n) (chooser := chooser)
  have stepAt := stepKernel_equal (context := context) (row := .index [n]) (state := Assignment n)
    (grade := .sfin) (first := urnStep (n := n) chooser)
    (second := (seatStep moved coordinate).rename Laws.swap) stepCode
    (urnStep_safe (n := n) (chooser := chooser) chooserS) (Safe.rename _ Laws.swap oneS) outer
    (item, ())
  refine (congrArg (fun law => SFinite.bind law kernel)
      ((congrArg (fun reading => reading assignment) stepAt).trans (swappedKernel_apply
        (context := context) (row := .index [n]) (state := Assignment n) (seatStep moved coordinate)
        oneS outer (item, ()) assignment))).trans
    ?_
  have seatedAt (choice : (space (.product .nat .unit)).Carrier) : meaning (seated coordinate)
        (seated_safe (item := coordinate) coordinateS) (choice, assignment, (item, ()), outer) =
      meaning (seatAt (n := n)) (Safe.of_pure
          (by rfl) (region := _)) () assignment (item, ()) choice.1 := by
    have assignmentS : Safe
        (.var (.tail .head) : Val (.product .nat .unit :: Assignment n :: .index [n] :: context)
          (Assignment n))
        Set.univ := by safe
    have itemS : Safe (coordinate.weaken (.product .nat .unit)) Set.univ :=
      Safe.rename coordinate (Renaming.weaken (.product .nat .unit)) coordinateS
    have pairS : Safe
        (.var .head : Val (.product .nat .unit :: Assignment n :: .index [n] :: context)
          (.product .nat .unit))
        Set.univ := by safe
    have keyS : Safe
        (.projectFirst (.var .head) : Val
          (.product .nat .unit :: Assignment n :: .index [n] :: context) .nat)
        Set.univ := by safe
    have callS := seatAt_safe assignmentS itemS keyS
    have read :=
      seatAt_call_apply assignmentS itemS keyS callS (choice, assignment, (item, ()), outer)
    have assignmentAt : meaning (.var (.tail .head)) assignmentS
          (choice, assignment, (item, ()), outer) = assignment :=
      var_apply (.tail .head) assignmentS _
    have itemAt : meaning (coordinate.weaken (.product .nat .unit)) itemS
          (choice, assignment, (item, ()), outer) = (item, ()) :=
      var_apply (.tail (.tail .head)) itemS _
    have pairAt : meaning (.var .head) pairS (choice, assignment, (item, ()), outer) = choice :=
      var_apply .head pairS _
    have keyAt : meaning (.projectFirst (.var .head)) keyS (choice, assignment, (item, ()), outer) =
        choice.1 := (projectFirst_apply _ keyS pairS _).trans (congrArg Prod.fst pairAt)
    rw [assignmentAt, itemAt, keyAt] at read
    exact read
  have law := seatStep_bind (context := .index [n] :: context) (n := n) (target := target)
    (chooser := moved) (item := coordinate) movedS coordinateS assignment ((item, ()), outer) kernel
    chosen (fun choice => (spec choice).trans (congrArg kernel (seatedAt choice).symm))
  have selected := earlierItems_call_apply (current := Assignment n :: .index [n] :: context)
    (n := n) (m := n) (item := coordinate) coordinateS (assignment, (item, ()), outer)
  have coordinateAt : meaning coordinate coordinateS (assignment, (item, ()), outer) = (item, ()) :=
    var_apply (.tail .head) coordinateS _
  rw [coordinateAt] at selected
  rw [selected, List.decode_encode, List.map_map] at law
  refine law.trans (SFinite.bind_congr ?_ (fun _ => rfl))
  exact rename_at chooser chooserS (Renaming.lift (Renaming.weaken (.index [n]))) movedS
    (List.encode (element := .nat)
        (((List.finRange n).take item.val).map (fun other => assignment (other, ()))),
      (item, ()), outer)
    (List.encode (element := .nat)
        (((List.finRange n).take item.val).map (fun other => assignment (other, ()))),
      outer)
    (fun boundVar => by cases boundVar <;> rfl)

end Urn

/-! ### The same allocation fold at probability grade -/

section Draw

variable {context : Ctx} {n : Nat} (draw : Code (.list .nat :: context) .prob (.product .nat .unit))

/-- Seat the runtime coordinate by one fixed probability step. -/
def drawStep (item : Val (Assignment n :: context) (.index [n])) :
    Code (Assignment n :: context) .prob (Assignment n) :=
  ch% do
    let choice ← draw.subst (seatingSubst item)
    pure (seated item)

/-- The probability part of that same runtime extension. -/
def drawBody : Code (.index [n] :: Assignment n :: context) .prob (Assignment n) :=
  (drawStep (draw.rename (Renaming.lift (Renaming.weaken (.index [n]))))
      (ch% item, assignment ⊢ item)).rename
    Laws.swap

/-- The probability urn is one fold over runtime coordinates. -/
def drawUpTo (items : Val context (.list (.index [n]))) : Code context .prob (Assignment n) :=
  let step := drawBody (n := n) draw
  ch% Code.foldM (pure ⟨(item : Fin [n]) ↦ (0 : ℕ)⟩) step items

variable {draw} (drawS : Safe draw Set.univ)

include drawS in
theorem drawStep_safe {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) : Safe (drawStep draw item) Set.univ :=
  Safe.bind (Safe.subst draw _ (seatingSubst_images itemS) drawS) (Safe.ret (seated_safe itemS))

include drawS in
theorem drawBody_safe : Safe (drawBody (n := n) draw) Set.univ :=
  Safe.rename _ Laws.swap
    (drawStep_safe (draw := draw.rename (Renaming.lift (Renaming.weaken (.index [n]))))
      (Safe.rename draw _ drawS)
      (item := (ch% item, _ ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
      (Safe.var _))

include drawS in
theorem drawUpTo_safe {items : Val context (.list (.index [n]))} (itemsS : Safe items Set.univ) :
    Safe (drawUpTo draw items) Set.univ :=
  Fold.foldM_safe (initial := ch% pure ⟨(item : Fin [n]) ↦ (0 : ℕ)⟩) (step := drawBody (n := n) draw)
    (ys := items) (by safe) (drawBody_safe (draw := draw) drawS) itemsS

include drawS in
/-- A single probability draw and the lifted urn step have the same law. -/
private theorem drawStep_law {item : Val (Assignment n :: context) (.index [n])}
    (itemS : Safe item Set.univ) (point : (environment (Assignment n :: context)).Carrier) :
    Laws.embed .prob (space (Assignment n))
        (meaning (drawStep draw item) (drawStep_safe (draw := draw) (item := item) drawS itemS)
          point) =
      meaning (seatStep (.lift draw) item)
        (seatStep_safe (chooser := .lift draw) (item := item) (Safe.lift drawS) itemS) point := by
  rw [← global_lift (drawStep draw item) (drawStep_safe drawS itemS) point]
  exact congrArg (fun reading => reading point)
    (lift_bind (draw.subst (seatingSubst item)) (.ret (seated item))
      (Safe.lift (drawStep_safe (draw := draw) (item := item) drawS itemS))
      (Safe.subst draw _ (seatingSubst_images itemS) drawS) (Safe.ret (seated_safe itemS)))

/-- Kernel agreement survives exchanging the row and state inputs. Keep the
steps abstract while reading their renamings. -/
private theorem stepKernel_swap_congr {row state : Ty} {firstGrade secondGrade : Grade}
    (first : Code (state :: row :: context) firstGrade state)
    (second : Code (state :: row :: context) secondGrade state) (firstS : Safe first Set.univ)
    (secondS : Safe second Set.univ)
    (same : ∀ point,
      Laws.embed firstGrade (space state) (meaning first firstS point) =
        Laws.embed secondGrade (space state) (meaning second secondS point))
    (outer : (environment context).Carrier) (value : (space row).Carrier)
    (stateValue : (space state).Carrier) :
    Fold.stepKernel (first.rename Laws.swap) (Safe.rename first Laws.swap firstS) outer value
        stateValue =
      Fold.stepKernel (second.rename Laws.swap) (Safe.rename second Laws.swap secondS) outer value
        stateValue := by
  change Laws.embed firstGrade (space state) (meaning (first.rename Laws.swap) _ (value, stateValue, outer)) =
    Laws.embed secondGrade (space state) (meaning (second.rename Laws.swap) _ (value, stateValue, outer))
  rw [rename_at first firstS Laws.swap _ (value, stateValue, outer) (stateValue, value, outer)
      (Laws.swap_agreement _ _ _),
    rename_at second secondS Laws.swap _ (value, stateValue, outer) (stateValue, value, outer)
      (Laws.swap_agreement _ _ _)]
  exact same _

/-- Lift agreement of the initial and fixed step kernels to their folds.
The source expressions stay abstract during the list-kernel proof. -/
private theorem foldM_lifted {row state : Ty} (initial : Code context .prob state)
    (initialSfin : Code context .sfin state) (step : Code (row :: state :: context) .prob state)
    (stepSfin : Code (row :: state :: context) .sfin state) (initialS : Safe initial Set.univ)
    (initialSfinS : Safe initialSfin Set.univ) (stepS : Safe step Set.univ)
    (stepSfinS : Safe stepSfin Set.univ) {items : Val context (.list row)}
    (itemsS : Safe items Set.univ) (foldS : Safe (Code.foldM initial step items) Set.univ)
    (foldSfinS : Safe (Code.foldM initialSfin stepSfin items) Set.univ)
    (starts : ∀ outer,
      Laws.embed .prob (space state) (meaning initial initialS outer) =
        meaning initialSfin initialSfinS outer)
    (steps : ∀ outer value point,
      Fold.stepKernel step stepS outer value point =
        Fold.stepKernel stepSfin stepSfinS outer value point)
    (outer : (environment context).Carrier) :
    Laws.embed .prob (space state) (meaning (Code.foldM initial step items) foldS outer) =
      meaning (Code.foldM initialSfin stepSfin items) foldSfinS outer := by
  refine (foldM_embed initial step items foldS initialS stepS itemsS outer).trans ?_
  refine Eq.trans ?_
    (foldM_sfin_apply initialSfin stepSfin items foldSfinS initialSfinS stepSfinS itemsS outer).symm
  exact SFinite.bind_congr (starts outer)
    (Fold.kernel_congr (List.decode (meaning items itemsS outer))
      (fun value _ point => steps outer value point))

private theorem drawBody_code :
    drawBody (n := n) draw =
      (drawStep (draw.rename (Renaming.lift (Renaming.weaken (.index [n]))))
          (ch% item, assignment ⊢ item)).rename
        Laws.swap :=
  rfl

attribute [local irreducible] urnStep drawBody

include drawS in
/-- Lifting the one probability fold gives the s-finite urn at every runtime
list, including the empty list. -/
private theorem drawUpTo_lift_law {items : Val context (.list (.index [n]))}
    (itemsS : Safe items Set.univ) (outer : (environment context).Carrier) :
    Laws.embed .prob (space (Assignment n))
        (meaning (drawUpTo draw items) (drawUpTo_safe (draw := draw) (items := items) drawS itemsS)
          outer) =
      meaning (urnUpTo (.lift draw) items)
        (urnUpTo_safe (chooser := .lift draw) (items := items) (Safe.lift drawS) itemsS) outer := by
  let movedDraw := draw.rename (Renaming.lift (Renaming.weaken (.index [n])))
  have movedS : Safe movedDraw Set.univ := Safe.rename draw _ drawS
  let item : Val (Assignment n :: .index [n] :: context) (.index [n]) := ch% item, _ ⊢ item
  let oneDraw := drawStep movedDraw item
  let oneSeat := seatStep (.lift movedDraw) item
  have oneDrawS : Safe oneDraw Set.univ :=
    drawStep_safe (draw := movedDraw) (item := item) movedS (Safe.var _)
  have oneSeatS : Safe oneSeat Set.univ :=
    seatStep_safe (chooser := .lift movedDraw) (item := item) (Safe.lift movedS) (Safe.var _)
  have drawCode : drawBody (n := n) draw = oneDraw.rename Laws.swap :=
    drawBody_code (n := n) (draw := draw)
  have seatCode : urnStep (n := n) (.lift draw) = oneSeat.rename Laws.swap :=
    urnStep_code (n := n) (chooser := .lift draw)
  exact foldM_lifted (.ret (.tabulate (shape := [n]) (.nat 0)))
    (unseated (context := context) (n := n)) (drawBody (n := n) draw)
    (urnStep (n := n) (.lift draw))
    (by safe) unseated_safe (drawBody_safe (n := n) (draw := draw) drawS)
    (urnStep_safe (n := n) (chooser := .lift draw) (Safe.lift drawS)) itemsS
    (drawUpTo_safe (draw := draw) (items := items) drawS itemsS)
    (urnUpTo_safe (chooser := .lift draw) (items := items) (Safe.lift drawS) itemsS)
    (fun outer =>
      (global_lift (.ret (Val.tabulate (shape := [n]) (.nat 0)) : Code context .prob (Assignment n))
        (Safe.ret (Safe.tabulate (Safe.nat 0))) outer).symm)
    (fun outer coordinate state =>
      (congrArg (fun reading => reading state)
          (stepKernel_equal drawCode (drawBody_safe (n := n) (draw := draw) drawS)
            (Safe.rename _ Laws.swap oneDrawS) outer coordinate)).trans
        ((stepKernel_swap_congr oneDraw oneSeat oneDrawS oneSeatS
            (drawStep_law (draw := movedDraw) movedS (item := item) (Safe.var _)) outer coordinate
            state).trans
          (congrArg (fun reading => reading state)
            (stepKernel_equal seatCode
              (urnStep_safe (n := n) (chooser := .lift draw) (Safe.lift drawS))
              (Safe.rename _ Laws.swap oneSeatS) outer coordinate)).symm))
    outer

include drawS in
/-- The probability fold reads as any chooser identified with its lift. The
Code equality is transported before reading, without substituting into an
expanded dependent fold proof. -/
theorem drawUpTo_law {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)}
    (chooserS : Safe chooser Set.univ) (lifted : chooser = .lift draw)
    {items : Val context (.list (.index [n]))} (itemsS : Safe items Set.univ)
    (outer : (environment context).Carrier) :
    Laws.embed .prob (space (Assignment n))
        (meaning (drawUpTo draw items) (drawUpTo_safe (draw := draw) (items := items) drawS itemsS)
          outer) =
      Laws.embed .sfin (space (Assignment n))
        (meaning (urnUpTo chooser items)
          (urnUpTo_safe (chooser := chooser) (items := items) chooserS itemsS) outer) := by
  have readings := meaning_eq_of (congrArg (fun code => urnUpTo code items) lifted)
    (urnUpTo_safe (chooser := chooser) (items := items) chooserS itemsS)
    (urnUpTo_safe (chooser := .lift draw) (items := items) (Safe.lift drawS) itemsS)
  exact (drawUpTo_lift_law (draw := draw) drawS itemsS outer).trans (congrArg
    (fun reading : Hom (environment context) (SFinite.object (space (Assignment n))) =>
      reading outer)
    readings).symm

end Draw

section SeatDraw

variable {context : Ctx} (horizon : Nat)

/-- The seat weights' draw as probability code: `PitmanYor.choose` lifts it. -/
def seatDraw : Code (.list .nat :: context) .prob (.product .nat .unit) :=
  ch% do
    let lane ← Distributions.Categorical.Code.code (horizon + 1)
      ((PitmanYor.seatWeights (n := horizon)).rename PitmanYorFilter.Model.seatingScope)
    pure ((PitmanYor.laneLabels (n := horizon))[lane], ())

theorem seatDraw_safe : Safe (seatDraw (context := context) horizon) Set.univ :=
  Safe.bind
    (Distributions.Categorical.Law.code_safe (Safe.rename _ PitmanYorFilter.Model.seatingScope
      (Safe.of_pure (PitmanYor.seatWeights_pure horizon) _)))
    (Safe.ret (Safe.pair (Safe.tensorIndex (Safe.literal _ _) (Safe.var _)) Safe.unit))

theorem seatDraw_lift :
    PitmanYorFilter.Model.choose horizon (context := context) =
      .lift (seatDraw (context := context) horizon) :=
  rfl

end SeatDraw

end Examples.Studies.CollapsedFilter.Urn
