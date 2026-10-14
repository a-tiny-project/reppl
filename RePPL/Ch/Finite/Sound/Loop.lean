import RePPL.Ch.Finite.Loop
import RePPL.Ch.Finite.Sound
import RePPL.Ch.HigherOrder.Fold
import RePPL.Ch.HigherOrder.Substitution
import Trust.Claim

/-! # The fold walker is sound

Wherever `loopTable?` returns a table, every interpretation of the program is
the measure the table represents (`loopTable?_sound`), as `Finite.sound` states
for `table?`.

The walker reads a code through an erasure, so its proof carries what undoes
one (`Erases`): a renaming back into the walker's context, and a substitution
that fills each erased binder with an interpretable value. The renaming reads
an erased leaf's law as the leaf's law; the substitution gives the erased leaf
its interpretability. A fold's rest binder is filled with the fold's last code,
which is interpretable wherever the fold is.

A fold's law is its list's right fold of element laws (`interpret_listFold`), and
one element's law is its step's, bound to the rest (`FoldView.cons_apply`). The
tables bound element by element represent those laws (`foldRows_represents`).
Compaction keeps the measure: a zero weight adds nothing, and at a first-order
state each related point is its exact value carried back, so rows with equal
values carry one point.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib Problib.Measure Problib.Real

/-- A carrier with a decided equality is first order. -/
theorem sameAt?_firstOrder : (ty : Ty) → {same : DecidableEq (ty.denote base)} →
    sameAt? ty = some same → FirstOrder ty
  | .unit, _, _ => .unit
  | .bool, _, _ => .bool
  | .atom, _, _ => .atom
  | .nat, _, _ => .nat
  | .real, _, _ => .real
  | .nnreal, _, _ => .nnreal
  | .positive, _, _ => .positive
  | .unitInterval, _, _ => .unitInterval
  | .index shape, _, _ => .index shape
  | .product left right, _, found => by
      simp only [sameAt?, Option.bind_eq_some_iff] at found
      obtain ⟨_, first, _, second, _⟩ := found
      exact .product (sameAt?_firstOrder left first) (sameAt?_firstOrder right second)
  | .sum left right, _, found => by
      simp only [sameAt?, Option.bind_eq_some_iff] at found
      obtain ⟨_, first, _, second, _⟩ := found
      exact .sum (sameAt?_firstOrder left first) (sameAt?_firstOrder right second)
  | .list element, _, found => by
      simp only [sameAt?, Option.bind_eq_some_iff] at found
      obtain ⟨_, inner, _⟩ := found
      exact .list (sameAt?_firstOrder element inner)
  | .arrow _ _, _, found | .tensor _ _, _, found | .thunk _ _, _, found => nomatch found

/-- At a first-order type, related rows are their exact values carried back. -/
theorem RowsRelated.canonical {ty : Ty} (o : FirstOrder ty) {table : Table (ty.denote base)}
    {semantic : Table (HigherOrder.space ty).Carrier} (rows : RowsRelated ty table semantic) :
    semantic = table.map fun value => HigherOrder.ofAtomic o (embed o value) := by
  cases table
  cases semantic
  dsimp only [RowsRelated] at rows
  dsimp only [Table.map]
  congr 1
  induction rows with
  | nil => rfl
  | cons head _ ih =>
      refine congr (congrArg List.cons (Prod.ext ?_ head.1.symm)) ih
      exact (HigherOrder.ofAtomic_toAtomic o _).symm.trans
        (congrArg (fun point => HigherOrder.ofAtomic o point) (head.2.toAtomic o))

/-- A table relates to its values carried back. -/
theorem rowsRelated_canonical {ty : Ty} (o : FirstOrder ty) (table : Table (ty.denote base)) :
    RowsRelated ty table (table.map fun value => HigherOrder.ofAtomic o (embed o value)) := by
  cases table with
  | mk rows =>
      dsimp only [RowsRelated, Table.map]
      induction rows with
      | nil => exact .nil
      | cons head _ ih => exact .cons ⟨rfl, valueRelated_ofAtomic o head.1⟩ ih

/-- Compaction keeps what a table represents. -/
theorem TableRepresents.compactAt {ty : Ty} {table : Table (ty.denote base)}
    {law : QuasiBorel.SFinite.Law (HigherOrder.space ty)} (represented : TableRepresents ty table law) :
    TableRepresents ty (compactAt ty table) law := by
  unfold Finite.compactAt
  split
  · rename_i same found
    letI := same
    have o : FirstOrder ty := sameAt?_firstOrder ty found
    obtain ⟨semantic, rows, equal⟩ := represented
    refine ⟨table.compact.map fun value => HigherOrder.ofAtomic o (embed o value),
      rowsRelated_canonical o _, ?_⟩
    rw [equal, rows.canonical o]
    exact (Table.toMeasure_map_compact _ _ table).symm
  · exact represented

/-- A bind whose continuation's tables represent a kernel at related points
represents the bound law. -/
theorem TableRepresents.bind_rows {first ty : Ty} {table : Table (first.denote base)}
    {law : QuasiBorel.SFinite.Law (HigherOrder.space first)} (represented : TableRepresents first table law)
    (kernel : QuasiBorel.Hom (HigherOrder.space first)
      (QuasiBorel.SFinite.object (HigherOrder.space ty)))
    {continuation : first.denote base → Option (Table (ty.denote base))}
    {result : Table (ty.denote base)} (found : bindTable? table continuation = some result)
    (each : ∀ row ∈ table.weights, ∀ point, ValueRelated first row.1 point →
      ∀ {inner}, continuation row.1 = some inner → TableRepresents ty inner (kernel point)) :
    TableRepresents ty result (QuasiBorel.SFinite.bind law kernel) := by
  obtain ⟨family, rows, rfl⟩ := bindTable?_rows _ _ found
  obtain ⟨semantic, related, equal⟩ := represented
  obtain ⟨target, targetRows, targetEqual⟩ := RowsRelated.bind related family kernel
    fun row member point pointRelated => each row member point pointRelated (rows row member)
  refine ⟨target, targetRows, ?_⟩
  rw [QuasiBorel.SFinite.bind_val, equal]
  exact targetEqual

/-- A related list is related element by element. -/
theorem ValueRelated.list {element : Ty} : (values : List (element.denote base)) →
    {points : (HigherOrder.space (.list element)).Carrier} →
    ValueRelated (.list element) values points →
      Problib.Relation.ListLift (ValueRelated element) values points
  | [], _, ⟨raw, represented, agrees⟩ => by
      cases raw with
      | nil => cases agrees; exact .nil
      | cons _ _ => exact (represented : False).elim
  | _ :: values, _, ⟨raw, represented, agrees⟩ => by
      cases raw with
      | nil => exact (represented : False).elim
      | cons head tail =>
          cases agrees with
          | cons headAgrees tailAgrees =>
              exact .cons ⟨head, represented.1, headAgrees⟩
                (ValueRelated.list values ⟨tail, represented.2, tailAgrees⟩)

/-! ### Erasures -/

/-- What undoes an erasure: a renaming back into the walker's context, and a
substitution that fills each erased binder with an interpretable value. -/
structure Erases {current context : Ctx} (drop : PartialRenaming current context) where
  back : Renaming context current
  fill : Substitution current context
  back_drop : ∀ {ty : Ty} (boundVar : Var current ty) (image : Var context ty),
    drop boundVar = some image → back image = boundVar
  fill_back : ∀ {ty : Ty} (boundVar : Var context ty), fill (back boundVar) = .var boundVar
  images : HigherOrder.SubstitutionInterpretable fill

namespace Erases

variable {current context : Ctx} {drop : PartialRenaming current context}

/-- A semantic environment and an erased one agree through the renaming back. -/
def Agrees (erases : Erases drop) (semantic : (HigherOrder.environment current).Carrier)
    (erased : (HigherOrder.environment context).Carrier) : Prop :=
  ∀ {ty : Ty} (boundVar : Var context ty),
    HigherOrder.lookup (erases.back boundVar) semantic = HigherOrder.lookup boundVar erased

/-- Nothing erased. -/
def identity (context : Ctx) :
    Erases (fun boundVar => some boundVar : PartialRenaming context context) where
  back := fun boundVar => boundVar
  fill := Substitution.id
  back_drop := fun _ _ found => (Option.some.inj found).symm
  fill_back := fun _ => rfl
  images := fun _ => trivial

/-- An erasure beneath a binder it keeps. -/
def lift {bound : Ty} (erases : Erases drop) : Erases (drop.lift (bound := bound)) where
  back := Renaming.lift erases.back
  fill := Substitution.lift erases.fill
  back_drop := by
    intro _ boundVar image found
    cases boundVar with
    | head => cases found; rfl
    | tail boundVar =>
        change Var.tail <$> drop boundVar = some image at found
        cases erased : drop boundVar with
        | none => rw [erased] at found; cases found
        | some outer =>
            rw [erased] at found
            cases found
            exact congrArg Var.tail (erases.back_drop boundVar outer erased)
  fill_back := by
    intro _ boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        show (erases.fill (erases.back boundVar)).weaken bound = _
        rw [erases.fill_back]
        rfl
  images := by
    intro _ boundVar
    cases boundVar with
    | head => trivial
    | tail boundVar => exact (erases.images boundVar).rename _

theorem Agrees.lift {bound : Ty} {erases : Erases drop}
    {semantic : (HigherOrder.environment current).Carrier}
    {erased : (HigherOrder.environment context).Carrier} (agrees : erases.Agrees semantic erased)
    (point : (HigherOrder.space bound).Carrier) :
    (erases.lift (bound := bound)).Agrees (point, semantic) (point, erased) := by
  intro _ boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact agrees boundVar

/-- The renaming back past a fold's state, rest and element. -/
def restBack {element state rest : Ty} (back : Renaming context current) :
    Renaming (state :: element :: context) (state :: rest :: element :: current)
  | _, .head => .head
  | _, .tail .head => .tail (.tail .head)
  | _, .tail (.tail boundVar) => .tail (.tail (.tail (back boundVar)))

/-- The substitution past a fold's state, rest and element: the rest binder
is filled with `filler`. -/
def restFill {element state rest : Ty} (fill : Substitution current context)
    (filler : Val context rest) :
    Substitution (state :: rest :: element :: current) (state :: element :: context)
  | _, .head => .var .head
  | _, .tail .head => (filler.weaken element).weaken state
  | _, .tail (.tail .head) => .var (.tail .head)
  | _, .tail (.tail (.tail boundVar)) => ((fill boundVar).weaken element).weaken state

/-- The erasure inside a fold's element. -/
def rest {element state rest : Ty} (erases : Erases drop) (filler : Val context rest)
    (fillerI : HigherOrder.Interpretable filler) :
    Erases (restDrop (element := element) (state := state) (rest := rest) drop) where
  back := restBack erases.back
  fill := restFill erases.fill filler
  back_drop := by
    intro _ boundVar image found
    cases boundVar with
    | head => cases found; rfl
    | tail boundVar =>
        cases boundVar with
        | head => cases found
        | tail boundVar =>
            cases boundVar with
            | head => cases found; rfl
            | tail boundVar =>
                change (fun found => Var.tail (Var.tail found)) <$> drop boundVar = some image
                  at found
                cases erased : drop boundVar with
                | none => rw [erased] at found; cases found
                | some outer =>
                    rw [erased] at found
                    cases found
                    exact congrArg (fun boundVar => Var.tail (Var.tail (Var.tail boundVar)))
                      (erases.back_drop boundVar outer erased)
  fill_back := by
    intro _ boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            show ((erases.fill (erases.back boundVar)).weaken element).weaken state = _
            rw [erases.fill_back]
            rfl
  images := by
    intro _ boundVar
    cases boundVar with
    | head => trivial
    | tail boundVar =>
        cases boundVar with
        | head => exact (fillerI.rename _).rename _
        | tail boundVar =>
            cases boundVar with
            | head => trivial
            | tail boundVar => exact ((erases.images boundVar).rename _).rename _

theorem Agrees.rest {element state rest : Ty} {erases : Erases drop}
    {semantic : (HigherOrder.environment current).Carrier}
    {erased : (HigherOrder.environment context).Carrier} (agrees : erases.Agrees semantic erased)
    (filler : Val context rest) (fillerI : HigherOrder.Interpretable filler)
    (point : (HigherOrder.space state).Carrier) (restPoint : (HigherOrder.space rest).Carrier)
    (value : (HigherOrder.space element).Carrier) :
    (erases.rest (element := element) (state := state) filler fillerI).Agrees
      (point, restPoint, value, semantic) (point, value, erased) := by
  intro _ boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar => exact agrees boundVar

/-- An erased value means at the erased environment what it meant before. -/
theorem meaning {ty : Ty} (erases : Erases drop) {value : Val current ty}
    {erasedValue : Val context ty} (dropped : renameOption value drop = some erasedValue)
    (pure : Pure erasedValue) (valueI : HigherOrder.Interpretable value)
    {semantic : (HigherOrder.environment current).Carrier}
    {erased : (HigherOrder.environment context).Carrier} (agrees : erases.Agrees semantic erased) :
    HigherOrder.interpret value valueI semantic = HigherOrder.meaning erasedValue pure erased := by
  have renamed := rename_of_renameOption value drop erases.back erases.back_drop dropped
  subst renamed
  exact HigherOrder.interpret_rename_at erasedValue (HigherOrder.Interpretable.of_pure pure)
    erases.back valueI semantic erased agrees

end Erases

/-! ### The walker -/

/-- A walker is sound when each table it returns represents the code's law at
every pair of agreeing environments related to its own. -/
def WalkSound (walk : Walker) : Prop :=
  ∀ {context current : Ctx} {grade : Grade} {ty : Ty} {drop : PartialRenaming current context}
    (erases : Erases drop) (phrase : Code current grade ty)
    (interpretable : HigherOrder.Interpretable phrase) (exact : Env base context)
    (semantic : (HigherOrder.environment current).Carrier)
    (erased : (HigherOrder.environment context).Carrier),
    InputsRelated context exact erased → erases.Agrees semantic erased →
    ∀ {table : Table (ty.denote base)}, walk drop phrase exact = some table →
      TableRepresents ty table (HigherOrder.Laws.embed grade (HigherOrder.space ty)
        (HigherOrder.interpret phrase interpretable semantic))

/-- A leaf's erased table represents the leaf's law. -/
theorem leafTable?_sound : WalkSound leafTable? := by
  intro context current grade ty drop erases phrase interpretable exact semantic erased inputs agrees
    table found
  unfold leafTable? at found
  obtain ⟨closed, dropped, out⟩ := Option.bind_eq_some_iff.mp found
  have renamed := rename_of_renameOption phrase drop erases.back erases.back_drop dropped
  have identity : @Substitution.preRename context current context erases.back erases.fill =
      @Substitution.id context := by
    funext _ boundVar
    exact erases.fill_back boundVar
  have closedI : HigherOrder.Interpretable closed := by
    have filled := interpretable.subst erases.fill erases.images
    rwa [← renamed, Phrase.subst_rename, identity, Phrase.subst_id] at filled
  subst renamed
  rw [HigherOrder.interpret_rename_at closed closedI erases.back interpretable semantic erased agrees]
  exact table_represents closed closedI exact erased inputs out

/-- Element by element, the bound tables represent the fold's laws. -/
theorem foldRows_represents {cap : Nat} {state result : Ty} {α β : Type}
    (step : α → state.denote base → Option (Table (state.denote base)))
    (last : state.denote base → Option (Table (result.denote base)))
    (related : α → β → Prop)
    (kernel : List β → QuasiBorel.Hom (HigherOrder.space state)
      (QuasiBorel.SFinite.object (HigherOrder.space result)))
    (stepKernel : β → List β → QuasiBorel.Hom (HigherOrder.space state)
      (QuasiBorel.SFinite.object (HigherOrder.space state)))
    (kernel_cons : ∀ point points value, kernel (point :: points) value =
      QuasiBorel.SFinite.bind (stepKernel point points value) (kernel points))
    (stepSound : ∀ element point points, related element point → ∀ value semantic,
      ValueRelated state value semantic → ∀ {table}, step element value = some table →
        TableRepresents state table (stepKernel point points semantic))
    (lastSound : ∀ value semantic, ValueRelated state value semantic → ∀ {table},
      last value = some table → TableRepresents result table (kernel [] semantic)) :
    {elements : List α} → {points : List β} → Problib.Relation.ListLift related elements points →
      ∀ {table : Table (state.denote base)} {law}, TableRepresents state table law →
      ∀ {folded}, foldRows cap (compactAt state) step elements table = some folded →
      ∀ {final}, bindTable? folded last = some final →
        TableRepresents result final (QuasiBorel.SFinite.bind law (kernel points))
  | _, _, .nil, _, _, represented, _, found, _, lastFound => by
      cases found
      exact TableRepresents.bind_rows represented _ lastFound
        fun row _ point pointRelated => lastSound row.1 point pointRelated
  | _, _, .cons (head := element) (other := point) (rest := points) elementRelated rest, table, law,
      represented, _, found, _, lastFound => by
      obtain ⟨next, nextFound, kept⟩ := Option.bind_eq_some_iff.mp found
      dsimp only at kept
      split at kept
      · have stepped := TableRepresents.bind_rows represented (stepKernel point points) nextFound
          fun row _ semantic rowRelated =>
            stepSound element point points elementRelated row.1 semantic rowRelated
        have later := foldRows_represents step last related kernel stepKernel kernel_cons
          stepSound lastSound rest (TableRepresents.compactAt stepped) kept lastFound
        rw [QuasiBorel.SFinite.bind_assoc] at later
        have composed : kernel (point :: points) =
            QuasiBorel.Hom.comp (QuasiBorel.SFinite.extend (kernel points))
              (stepKernel point points) :=
          QuasiBorel.Hom.ext fun value => kernel_cons point points value
        rw [composed]
        exact later
      · cases kept

namespace FoldView

variable {current : Ctx} {grade : Grade} {result : Ty} (view : FoldView current grade result)

theorem step_interpretable (consI : HigherOrder.Interpretable view.cons) :
    HigherOrder.Interpretable view.step := by
  cases grade <;> exact consI.1

/-- One element's law is its step's, bound to the rest. -/
theorem cons_apply (consI : HigherOrder.Interpretable view.cons)
    (stepI : HigherOrder.Interpretable view.step)
    (semantic : (HigherOrder.environment current).Carrier)
    (value : (HigherOrder.space view.element).Carrier)
    (rest : (HigherOrder.space (.arrow view.state (.thunk grade result))).Carrier)
    (point : (HigherOrder.space view.state).Carrier) :
    HigherOrder.Laws.embed grade (HigherOrder.space result)
        (HigherOrder.interpret view.cons consI semantic value rest point) =
      QuasiBorel.SFinite.bind (HigherOrder.Laws.embed grade (HigherOrder.space view.state)
          (HigherOrder.interpret view.step stepI (point, rest, value, semantic)))
        (QuasiBorel.Hom.comp (HigherOrder.Laws.embed grade (HigherOrder.space result)) rest) := by
  show HigherOrder.Laws.embed grade (HigherOrder.space result)
    (HigherOrder.interpret (HigherOrder.Fold.seq view.step view.next)
    consI (point, rest, value, semantic)) = _
  exact (HigherOrder.Fold.interpret_seq view.step view.next stepI ⟨trivial, trivial⟩ consI
    (point, rest, value, semantic)).trans (QuasiBorel.SFinite.bind_congr rfl fun _ => rfl)

end FoldView

/-- A fold's table represents the fold's law, when its walker is sound. -/
theorem foldTable?_represents {cap : Nat} {walk : Walker} (sound : WalkSound walk) {context current : Ctx}
    {grade : Grade} {result : Ty} {drop : PartialRenaming current context} (erases : Erases drop)
    (view : FoldView current grade result) (interpretable : HigherOrder.Interpretable view.phrase)
    (exact : Env base context) (semantic : (HigherOrder.environment current).Carrier)
    (erased : (HigherOrder.environment context).Carrier) (inputs : InputsRelated context exact erased)
    (agrees : erases.Agrees semantic erased) {table : Table (result.denote base)}
    (found : foldTable? cap walk drop view exact = some table) :
    TableRepresents result table (HigherOrder.Laws.embed grade (HigherOrder.space result)
      (HigherOrder.interpret view.phrase interpretable semantic)) := by
  have consI : HigherOrder.Interpretable view.cons := interpretable.1.1
  have doneI : HigherOrder.Interpretable view.done := interpretable.1.2.1
  have valuesI : HigherOrder.Interpretable view.values := interpretable.1.2.2
  have startI : HigherOrder.Interpretable view.start := interpretable.2
  have stepI := view.step_interpretable consI
  unfold foldTable? at found
  obtain ⟨values, valuesDropped, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨start, startDropped, found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  case isFalse => cases found
  rename_i readable
  split at found
  case isFalse => cases found
  rename_i accepted
  obtain ⟨valuesAccepted, startAccepted⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨folded, foldedFound, lastFound⟩ := Option.bind_eq_some_iff.mp found
  have valuesRelated := eval_value_related values readable.1 exact erased inputs valuesAccepted
  have startRelated := eval_value_related start readable.2 exact erased inputs startAccepted
  rw [← erases.meaning valuesDropped readable.1 valuesI agrees] at valuesRelated
  rw [← erases.meaning startDropped readable.2 startI agrees] at startRelated
  let rest : List (HigherOrder.space view.element).Carrier →
      (HigherOrder.space (.arrow view.state (.thunk grade result))).Carrier := fun points =>
    points.foldr (fun point rest => HigherOrder.interpret view.cons consI semantic point rest)
      (HigherOrder.interpret view.done doneI semantic)
  let filler := view.done.subst erases.fill
  have fillerI : HigherOrder.Interpretable filler :=
    HigherOrder.Interpretable.subst (phrase := view.done) doneI erases.fill erases.images
  have represented := foldRows_represents
    (fun value state => walk (restDrop drop) view.step (state, value, exact))
    (fun state => walk drop.lift view.last (state, exact)) (ValueRelated view.element)
    (fun points => QuasiBorel.Hom.comp (HigherOrder.Laws.embed grade _) (rest points))
    (fun point points => QuasiBorel.Hom.comp
      (QuasiBorel.Hom.comp (HigherOrder.Laws.embed grade _) (HigherOrder.interpret view.step stepI))
      (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _)
        (QuasiBorel.Hom.constant _ _ (rest points, point, semantic))))
    (fun point points value => view.cons_apply consI stepI semantic point (rest points) value)
    (fun element point points elementRelated value point' rowRelated {_} stepFound =>
      sound (erases.rest filler fillerI) view.step stepI (value, element, exact)
        (point', rest points, point, semantic) (point', point, erased)
        (InputsRelated.cons rowRelated (InputsRelated.cons elementRelated inputs))
        (agrees.rest filler fillerI point' (rest points) point) stepFound)
    (fun value point rowRelated {_} lastFound =>
      sound erases.lift view.last doneI (value, exact) (point, semantic) (point, erased)
        (InputsRelated.cons rowRelated inputs) (agrees.lift point) lastFound)
    (ValueRelated.list _ valuesRelated) (TableRepresents.pure startRelated) foldedFound lastFound
  rw [QuasiBorel.SFinite.pure_bind] at represented
  show TableRepresents result table (HigherOrder.Laws.embed grade (HigherOrder.space result)
    ((HigherOrder.interpret (Phrase.listFold view.cons view.done view.values) interpretable.1
      semantic) (HigherOrder.interpret view.start startI semantic)))
  rw [HigherOrder.interpret_listFold]
  exact represented

/-- The fueled walker is sound. -/
theorem walkTable?_sound (cap : Nat) : (fuel : Nat) → WalkSound (walkTable? cap fuel)
  | 0 => fun erases phrase interpretable exact semantic erased inputs agrees {_} found =>
      leafTable?_sound erases phrase interpretable exact semantic erased inputs agrees found
  | fuel + 1 => fun erases phrase interpretable exact semantic erased inputs agrees {table} found => by
      have leaf := fun (leafFound : leafTable? _ phrase exact = some table) =>
        leafTable?_sound erases phrase interpretable exact semantic erased inputs agrees leafFound
      cases phrase with
      | bind source continuation =>
        rcases Option.or_eq_some_iff.mp found with leafFound | ⟨_, found⟩
        · exact leaf leafFound
        obtain ⟨sourceTable, sourceFound, bound⟩ := Option.bind_eq_some_iff.mp found
        rw [HigherOrder.interpret_bind_embed]
        exact TableRepresents.bind_rows
          (walkTable?_sound cap fuel erases source interpretable.1 exact semantic erased inputs agrees
            sourceFound) _ bound
          fun row _ point rowRelated {_} continuationFound =>
            walkTable?_sound cap fuel erases.lift continuation interpretable.2 (row.1, exact)
              (point, semantic) (point, erased) (InputsRelated.cons rowRelated inputs)
              (agrees.lift point) continuationFound
      | lift body =>
        rcases Option.or_eq_some_iff.mp found with leafFound | ⟨_, found⟩
        · exact leaf leafFound
        exact walkTable?_sound cap fuel erases body interpretable exact semantic erased inputs agrees found
      | normalize body =>
        rcases Option.or_eq_some_iff.mp found with leafFound | ⟨_, found⟩
        · exact leaf leafFound
        obtain ⟨bodyTable, bodyFound, normalized⟩ := Option.bind_eq_some_iff.mp found
        exact TableRepresents.normalize
          (walkTable?_sound cap fuel erases body interpretable.1 exact semantic erased inputs agrees
            bodyFound) normalized (interpretable.2 interpretable.1 semantic)
          (HigherOrder.interpret_normalize_val body interpretable semantic)
      | sumCases scrutinee first second =>
        rcases Option.or_eq_some_iff.mp found with leafFound | ⟨_, found⟩
        · exact leaf leafFound
        obtain ⟨erasedScrutinee, dropped, found⟩ := Option.bind_eq_some_iff.mp found
        split at found
        case isFalse => cases found
        rename_i pure
        split at found
        case isFalse => cases found
        rename_i accepted
        have related := eval_value_related erasedScrutinee pure exact erased inputs accepted
        change TableRepresents _ table ((HigherOrder.Laws.embed _ _).toFun (HigherOrder.sumCases
          (HigherOrder.interpret scrutinee interpretable.1) (HigherOrder.interpret first interpretable.2.1)
          (HigherOrder.interpret second interpretable.2.2) semantic))
        rw [HigherOrder.sumCases_apply, erases.meaning dropped pure interpretable.1 agrees]
        split at found
        · rename_i value evaluated
          rw [evaluated] at related
          obtain ⟨point, equal, pointRelated⟩ := ValueRelated.inl related
          rw [equal]
          exact walkTable?_sound cap fuel erases.lift first interpretable.2.1 (value, exact)
            (point, semantic) (point, erased) (InputsRelated.cons pointRelated inputs)
            (agrees.lift point) found
        · rename_i value evaluated
          rw [evaluated] at related
          obtain ⟨point, equal, pointRelated⟩ := ValueRelated.inr related
          rw [equal]
          exact walkTable?_sound cap fuel erases.lift second interpretable.2.2 (value, exact)
            (point, semantic) (point, erased) (InputsRelated.cons pointRelated inputs)
            (agrees.lift point) found
      | force value =>
        rcases Option.or_eq_some_iff.mp found with leafFound | ⟨_, found⟩
        · exact leaf leafFound
        obtain ⟨⟨view, viewPhrase⟩, _, found⟩ := Option.bind_eq_some_iff.mp found
        clear leaf
        revert interpretable
        rw [← viewPhrase]
        intro interpretable
        exact foldTable?_represents (walkTable?_sound cap fuel) erases view interpretable exact semantic
          erased inputs agrees found
      | _ => exact leaf found

/-- At first-order endpoints the law reads as the measure the walker's table
represents. -/
@[trust_claim] theorem loopTable?_law {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (code : Code context grade ty) (interpretable : HigherOrder.Interpretable code)
    {exact : Env base context} {cap : Nat} {table : Table (ty.denote base)}
    (found : loopTable? code exact cap = some table) :
    HigherOrder.lawMeasure grade result (HigherOrder.interpret code interpretable
      (HigherOrder.ofAtomicEnvironmentHom environment (embedEnv environment exact))) =
      embedTable result table := by
  obtain ⟨semantic, rows, equal⟩ := walkTable?_sound cap loopFuel (Erases.identity context) code
    interpretable exact (HigherOrder.ofAtomicEnvironmentHom environment (embedEnv environment exact))
    _ (InputsRelated.embed environment exact) (fun _ => rfl) found
  rw [HigherOrder.lawMeasure_eq, equal,
    ← Table.toMeasure_map _ _ (HigherOrder.toAtomic_measurable result), rows.read result]
  rfl

/-- The walker is sound: wherever it returns a table, every interpretation of
the program is the measure the table represents. -/
@[trust_claim] theorem loopTable?_sound {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    {exact : Env base context} {cap : Nat} {table : Table (ty.denote base)}
    (found : loopTable? code exact cap = some table) :
    ⟦interpretation⟧ (embedEnv environment exact) = embedTable result table := by
  obtain ⟨interpretable, kernel⟩ := HigherOrder.interpret_firstOrderKernel interpretation
  show interpretation.meaning.kernel _ = _
  rw [← kernel, HigherOrder.firstOrderKernel_apply, Problib.QuasiBorel.Hom.comp_apply,
    HigherOrder.lawMeasure_embed]
  exact loopTable?_law environment result code interpretable found

end RePPL.Ch.Finite
