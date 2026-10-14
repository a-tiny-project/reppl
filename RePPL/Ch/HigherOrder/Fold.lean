import RePPL.Ch.HigherOrder.Fold.Code
import RePPL.Ch.HigherOrder.Laws
import Trust.Claim

set_option autoImplicit false

/-!
# A fold over a runtime list

`foldM initial step ys` runs `initial`, then `step` once per element of the
runtime list `ys`, in order, each time from the state the last step left.
The list is a value of the program, so one program serves every list: no type
or definition mentions its length.

The fold's code is in [Fold/Code](Fold/Code.lean), apart from these laws, so
the surface can build it without them. The fold has one grade throughout: a
probability fold of probability steps is a Markov kernel, and an s-finite fold
may score.

`interpret_foldM` reads the fold, as an s-finite law, as the initial law bound
against `Fold.rest`, the s-finite kernel that runs the step once per host
element. `Fold.rest` is `Fold.kernel`, the ordered kernel of a host list of
kernels, at the step's kernel. `interpret_foldM_sfin` states the law at the
s-finite grade without the embedding.

The ordered kernel has the laws of a list fold: appending lists composes their
kernels (`kernel_append`), mapping the list precomposes the kernels
(`kernel_map`), and a kernel that commutes with every step commutes with the
whole fold (`kernel_fusion`). Their code-level corollaries fold over an
appended list (`interpret_foldM_append`), over a mapped list
(`interpret_foldM_map`), and fuse a fold with the code after it
(`interpret_foldM_fusion`).
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

universe a b

variable {context : Ctx} {grade : Grade} {element state : Ty}

namespace Fold

theorem seq_interpretable {first result : Ty} {source : Code context grade first}
    {body : Code (first :: context) grade result} (sourceI : Interpretable source)
    (bodyI : Interpretable body) : Interpretable (seq source body) := by
  cases grade <;> exact ⟨sourceI, bodyI⟩

theorem unit_interpretable {result : Ty} {value : Val context result} (valueI : Interpretable value) :
    Interpretable (unit (grade := grade) value) := by
  cases grade <;> exact valueI

/-- Sequencing at a grade, read as s-finite laws, binds the readings. -/
theorem interpret_seq {first result : Ty} (source : Code context grade first)
    (body : Code (first :: context) grade result) (sourceI : Interpretable source)
    (bodyI : Interpretable body) (interpretable : Interpretable (seq source body))
    (input : (environment context).Carrier) :
    Laws.embed grade (space result) (interpret (seq source body) interpretable input) =
      SFinite.bind (Laws.embed grade (space first) (interpret source sourceI input))
        (Hom.comp (Laws.embed grade (space result))
          (Hom.comp (interpret body bodyI)
            (Space.pair (Hom.identity (space first)) (Hom.constant _ _ input)))) := by
  cases grade
  · exact interpret_bind_embed (left := .prob) (right := .prob) source body interpretable input
  · exact interpret_bind_embed (left := .sfin) (right := .sfin) source body interpretable input

/-- A return at a grade, read as an s-finite law, is the Dirac law. -/
theorem interpret_unit {result : Ty} (value : Val context result)
    (interpretable : Interpretable (unit (grade := grade) value)) (valueI : Interpretable value)
    (input : (environment context).Carrier) :
    Laws.embed grade (space result) (interpret (unit (grade := grade) value) interpretable input) =
      SFinite.pure (space result) (interpret value valueI input) := by
  cases grade
  · exact Laws.embed_unit .prob _
  · exact SFinite.ofProbability_pure _

theorem cons_interpretable {step : Code (element :: state :: context) grade state}
    (stepI : Interpretable step) : Interpretable (cons step) :=
  seq_interpretable (stepI.rename _) ⟨trivial, trivial⟩

theorem done_interpretable : Interpretable (done (context := context) (grade := grade) (state := state)) :=
  unit_interpretable trivial

theorem chain_interpretable {step : Code (element :: state :: context) grade state}
    {ys : Val context (.list element)} (stepI : Interpretable step) (ysI : Interpretable ys) :
    Interpretable (chain step ys) :=
  ⟨cons_interpretable stepI, done_interpretable, ysI⟩

/-- The ordered kernel of a host list of s-finite kernels: each kernel in turn,
from the first element to the last. -/
noncomputable def kernel {space : Space SFinite.realSource} {α : Type a}
    (k : α → Hom space (SFinite.object space)) : List α → Hom space (SFinite.object space)
  | [] => SFinite.unit space
  | y :: ys => Hom.comp (SFinite.extend (kernel k ys)) (k y)

/-- The step at one host element, read as an s-finite kernel of the state. -/
noncomputable def stepKernel (step : Code (element :: state :: context) grade state)
    (stepI : Interpretable step) (input : (environment context).Carrier) (y : (space element).Carrier) :
    Hom (space state) (SFinite.object (space state)) :=
  Hom.comp (Hom.comp (Laws.embed grade (space state)) (interpret step stepI))
    (Space.pair (Hom.constant _ _ y) (Space.pair (Hom.identity _) (Hom.constant _ _ input)))

/-- The rest of the fold over host elements, as an s-finite kernel of the
state: the ordered kernel of the step. -/
noncomputable def rest (step : Code (element :: state :: context) grade state)
    (stepI : Interpretable step) (input : (environment context).Carrier) :
    List (space element).Carrier → Hom (space state) (SFinite.object (space state)) :=
  kernel (stepKernel step stepI input)

theorem rest_cons (step : Code (element :: state :: context) grade state)
    (stepI : Interpretable step) (input : (environment context).Carrier)
    (y : (space element).Carrier) (ys : List (space element).Carrier)
    (point : (space state).Carrier) :
    rest step stepI input (y :: ys) point =
      SFinite.bind (Laws.embed grade (space state) (interpret step stepI (y, point, input)))
        (rest step stepI input ys) :=
  rfl

/-- `rest_cons` at the s-finite grade, where the embedding is the identity. -/
theorem rest_cons_sfin (step : Code (element :: state :: context) .sfin state)
    (stepI : Interpretable step) (input : (environment context).Carrier)
    (y : (space element).Carrier) (ys : List (space element).Carrier)
    (point : (space state).Carrier) :
    rest step stepI input (y :: ys) point =
      SFinite.bind (interpret step stepI (y, point, input)) (rest step stepI input ys) :=
  rfl

section Kernel

variable {space other : Space SFinite.realSource} {α : Type a} {β : Type b}

theorem kernel_nil_apply (k : α → Hom space (SFinite.object space)) (point : space.Carrier) :
    kernel k [] point = SFinite.pure space point :=
  rfl

theorem kernel_cons_apply (k : α → Hom space (SFinite.object space)) (y : α) (ys : List α)
    (point : space.Carrier) :
    kernel k (y :: ys) point = SFinite.bind (k y point) (kernel k ys) :=
  rfl

/-- The kernel of an appended list runs the first list's kernel, then the
second's. -/
@[trust_claim] theorem kernel_append (k : α → Hom space (SFinite.object space)) (xs ys : List α)
    (point : space.Carrier) :
    kernel k (xs ++ ys) point = SFinite.bind (kernel k xs point) (kernel k ys) := by
  induction xs generalizing point with
  | nil => exact (SFinite.pure_bind point (kernel k ys)).symm
  | cons y xs holds =>
      refine Eq.trans ?_ (SFinite.bind_assoc (k y point) (kernel k xs) (kernel k ys)).symm
      exact SFinite.bind_congr (left := kernel k (xs ++ ys))
        (right := Hom.comp (SFinite.extend (kernel k ys)) (kernel k xs)) rfl holds

/-- The kernel of a mapped list is the kernel of the precomposed steps. -/
@[trust_claim] theorem kernel_map (k : α → Hom space (SFinite.object space)) (f : β → α) :
    (xs : List β) → kernel k (xs.map f) = kernel (fun y => k (f y)) xs
  | [] => rfl
  | y :: xs => congrArg (fun rest => Hom.comp (SFinite.extend rest) (k (f y))) (kernel_map k f xs)

/-- Kernels whose steps agree at every listed element agree. -/
@[trust_claim] theorem kernel_congr {k k' : α → Hom space (SFinite.object space)} :
    (xs : List α) → (∀ y ∈ xs, ∀ point, k y point = k' y point) → ∀ point, kernel k xs point = kernel k' xs point
  | [], _, _ => rfl
  | y :: xs, agree, point => by
      rw [kernel_cons_apply, kernel_cons_apply, agree y (List.mem_cons_self ..) point]
      exact SFinite.bind_congr rfl
        (kernel_congr xs (fun z member => agree z (List.mem_cons_of_mem _ member)))

/-- Fusion: a kernel `relate` that commutes with each step, taking the steps
`k'` on its domain to the steps `k` on its codomain, commutes with the whole
ordered kernel. -/
@[trust_claim] theorem kernel_fusion (relate : Hom other (SFinite.object space))
    (k : α → Hom space (SFinite.object space)) (k' : α → Hom other (SFinite.object other)) :
    (xs : List α) → (∀ y ∈ xs, ∀ point, SFinite.bind (k' y point) relate = SFinite.bind (relate point) (k y)) →
      ∀ point, SFinite.bind (kernel k' xs point) relate = SFinite.bind (relate point) (kernel k xs)
  | [], _, point => (SFinite.pure_bind point relate).trans (SFinite.bind_unit (relate point)).symm
  | y :: xs, commute, point => by
      have later := kernel_fusion relate k k' xs fun z member => commute z (List.mem_cons_of_mem _ member)
      rw [kernel_cons_apply, SFinite.bind_assoc]
      refine (SFinite.bind_congr (right := Hom.comp (SFinite.extend (kernel k xs)) relate) rfl later).trans ?_
      rw [← SFinite.bind_assoc, commute y (List.mem_cons_self ..) point, SFinite.bind_assoc]
      rfl

end Kernel

theorem rest_eq_kernel (step : Code (element :: state :: context) grade state)
    (stepI : Interpretable step) (input : (environment context).Carrier) :
    rest step stepI input = kernel (stepKernel step stepI input) :=
  rfl

/-- One element's continuation runs the step there, then the rest. -/
theorem interpret_cons_apply (step : Code (element :: state :: context) grade state)
    (stepI : Interpretable step) (input : (environment context).Carrier)
    (y : (space element).Carrier) (rest : (space (Rest grade state)).Carrier)
    (point : (space state).Carrier) :
    Laws.embed grade (space state) (interpret (cons step) (cons_interpretable stepI) input y rest point) =
      SFinite.bind (Laws.embed grade (space state) (interpret step stepI (y, point, input)))
        (Hom.comp (Laws.embed grade (space state)) rest) := by
  show Laws.embed grade (space state)
      (interpret (seq (step.rename stepPlace) (.force (.app (.var (.tail (.tail .head))) (.var .head))))
        (cons_interpretable stepI) (point, rest, y, input)) = _
  refine (interpret_seq (step.rename stepPlace) (.force (.app (.var (.tail (.tail .head))) (.var .head)))
    (stepI.rename stepPlace) ⟨trivial, trivial⟩ (cons_interpretable stepI)
    (point, rest, y, input)).trans (SFinite.bind_congr ?_ fun _ => rfl)
  exact congrArg (Laws.embed grade (space state))
    (interpret_rename_at step stepI stepPlace _ _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar <;> rfl)

/-- The continuation `chain` denotes, read as s-finite laws, is `rest` at the
evaluated list. -/
theorem interpret_chain (step : Code (element :: state :: context) grade state)
    (ys : Val context (.list element)) (stepI : Interpretable step) (ysI : Interpretable ys)
    (input : (environment context).Carrier) :
    Hom.comp (Laws.embed grade (space state)) (interpret (chain step ys) (chain_interpretable stepI ysI) input) =
      rest step stepI input (interpret ys ysI input) := by
  refine (congrArg (Hom.comp (Laws.embed grade (space state)))
    (interpret_listFold (cons step) done ys _ input)).trans ?_
  generalize interpret ys _ input = values
  induction values with
  | nil =>
      exact Hom.ext fun point =>
        interpret_unit (grade := grade) (context := state :: context) (.var .head)
          (unit_interpretable (context := state :: context) trivial) trivial (point, input)
  | cons y values holds =>
      rw [List.foldr_cons]
      exact Hom.ext fun point => (interpret_cons_apply step stepI input y _ point).trans
        (congrArg (SFinite.bind _) holds)

/-- Host values as a runtime list. -/
def ofList : List (Val context element) → Val context (.list element)
  | [] => .listNil
  | y :: ys => .listCons y (ofList ys)

theorem ofList_interpretable : {ys : List (Val context element)} →
    (∀ y ∈ ys, Interpretable y) → Interpretable (ofList ys)
  | [], _ => trivial
  | y :: _, valuesI => ⟨valuesI y (List.mem_cons_self ..),
      ofList_interpretable fun z member => valuesI z (List.mem_cons_of_mem _ member)⟩

/-- A list of host-indexed values holds each value at the point, in order. -/
theorem interpret_ofList_map {input : Type} (value : input → Val context element)
    (point : (environment context).Carrier) :
    (inputs : List input) → (valuesI : ∀ y ∈ inputs.map value, Interpretable y) →
      interpret (ofList (inputs.map value)) (ofList_interpretable valuesI) point =
        inputs.attach.map fun y => interpret (value y.1) (valuesI _ (List.mem_map_of_mem y.2)) point
  | [], _ => rfl
  | y :: ys, valuesI => by
      have tail := interpret_ofList_map value point ys fun z member =>
        valuesI z (List.mem_cons_of_mem _ member)
      rw [List.attach_cons]
      refine List.cons_eq_cons.mpr ⟨rfl, ?_⟩
      refine tail.trans ?_
      rw [List.map_map]
      exact congrArg (List.map · _) (funext fun ⟨_, _⟩ => rfl)

/-! ### Folds over runtime lists of values -/

/-- Two runtime lists, one after the other. -/
def append (xs ys : Val context (.list element)) : Val context (.list element) :=
  .listFold (.lam (.lam (.listCons (.var (.tail .head)) (.var .head)))) ys xs

/-- A runtime list with `f` applied to each element. -/
def map {source : Ty} (f : Val (source :: context) element) (ys : Val context (.list source)) :
    Val context (.list element) :=
  .listFold (.lam (.lam (.listCons (f.weaken (.list element)) (.var .head)))) .listNil ys

/-- The sum of a real summand over a runtime list of keys, added in order. -/
def sumOver {key : Ty} (keys : Val context (.list key)) (summand : Val (key :: context) .real) :
    Val context .real :=
  .listFold (.lam (.lam (.realAdd (summand.weaken .real) (.var .head)))) (.real 0) keys

/-- A fold step that reads `f` at its source element in place of the element. -/
def mapSubst {source : Ty} (f : Val (source :: context) element) :
    Ch.Substitution (element :: state :: context) (source :: state :: context) :=
  fun {_} boundVar => match boundVar with
    | .head => f.rename (Renaming.lift (Renaming.weaken state))
    | .tail boundVar => .var (.tail boundVar)

theorem append_interpretable {xs ys : Val context (.list element)} (xsI : Interpretable xs)
    (ysI : Interpretable ys) : Interpretable (append xs ys) :=
  ⟨⟨trivial, trivial⟩, ysI, xsI⟩

theorem map_interpretable {source : Ty} {f : Val (source :: context) element}
    {ys : Val context (.list source)} (fI : Interpretable f) (ysI : Interpretable ys) :
    Interpretable (map f ys) :=
  ⟨⟨fI.rename _, trivial⟩, trivial, ysI⟩

theorem sumOver_interpretable {key : Ty} {keys : Val context (.list key)}
    {summand : Val (key :: context) .real} (keysI : Interpretable keys) (summandI : Interpretable summand) :
    Interpretable (sumOver keys summand) :=
  ⟨⟨summandI.rename _, trivial⟩, trivial, keysI⟩

theorem mapSubst_interpretable {source : Ty} {f : Val (source :: context) element} (fI : Interpretable f) :
    SubstitutionInterpretable (mapSubst (state := state) f) :=
  fun {_} boundVar => match boundVar with
    | .head => fI.rename _
    | .tail _ => trivial

theorem interpret_append {xs ys : Val context (.list element)} (xsI : Interpretable xs)
    (ysI : Interpretable ys) (input : (environment context).Carrier) :
    interpret (append xs ys) (append_interpretable xsI ysI) input =
      List.append (interpret xs xsI input) (interpret ys ysI input) := by
  refine (interpret_listFold _ _ _ (append_interpretable xsI ysI) input).trans ?_
  generalize interpret xs xsI input = values
  induction values with
  | nil => rfl
  | cons y values holds => exact congrArg (y :: ·) holds

theorem interpret_map {source : Ty} {f : Val (source :: context) element}
    {ys : Val context (.list source)} (fI : Interpretable f) (ysI : Interpretable ys)
    (input : (environment context).Carrier) :
    interpret (map f ys) (map_interpretable fI ysI) input =
      (interpret ys ysI input).map fun y => interpret f fI (y, input) := by
  refine (interpret_listFold _ _ _ (map_interpretable fI ysI) input).trans ?_
  generalize interpret ys ysI input = values
  induction values with
  | nil => rfl
  | cons y values holds =>
      exact (congrArg (· :: _)
        (interpret_rename_at f fI (Renaming.weaken _) (fI.rename _) _ (y, input) fun _ => rfl)).trans
        (congrArg (_ :: ·) holds)

theorem foldM_interpretable {initial : Code context grade state}
    {step : Code (element :: state :: context) grade state} {ys : Val context (.list element)}
    (initialI : Interpretable initial) (stepI : Interpretable step) (ysI : Interpretable ys) :
    Interpretable (foldM initial step ys) :=
  seq_interpretable initialI ⟨(chain_interpretable stepI ysI).rename _, trivial⟩

end Fold

/-- An s-finite sequence at a point binds the source's law against the body. -/
theorem interpret_bind_sfin_apply {first result : Ty} (source : Code context .sfin first)
    (body : Code (first :: context) .sfin result)
    (interpretable : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) source body))
    (input : (environment context).Carrier) :
    interpret (Phrase.bind (left := .sfin) (right := .sfin) source body) interpretable input =
      SFinite.bind (interpret source interpretable.1 input)
        (Hom.comp (interpret body interpretable.2)
          (Space.pair (Hom.identity (space first)) (Hom.constant _ _ input))) :=
  interpret_bind_embed source body interpretable input

/-- A lifted return is the Dirac law of its value. -/
theorem interpret_lift_ret_at {result : Ty} (value : Val context result)
    (interpretable : Interpretable (Phrase.lift (Phrase.ret value)))
    (input : (environment context).Carrier) :
    interpret (Phrase.lift (Phrase.ret value)) interpretable input =
      SFinite.pure (space result) (interpret value interpretable input) :=
  SFinite.ofProbability_pure _

/-- A fold, read as an s-finite law, is its initial law bound against the step,
once per element of the evaluated list. -/
@[trust_claim] theorem interpret_foldM (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state) (ys : Val context (.list element))
    (initialI : Interpretable initial) (stepI : Interpretable step) (ysI : Interpretable ys)
    (interpretable : Interpretable (foldM initial step ys))
    (input : (environment context).Carrier) :
    Laws.embed grade (space state) (interpret (foldM initial step ys) interpretable input) =
      SFinite.bind (Laws.embed grade (space state) (interpret initial initialI input))
        (Fold.rest step stepI input (interpret ys ysI input)) := by
  refine (Fold.interpret_seq initial
    (.force (.app ((Fold.chain step ys).rename (Renaming.weaken state)) (.var .head))) initialI
    ⟨(Fold.chain_interpretable stepI ysI).rename _, trivial⟩ interpretable input).trans (SFinite.bind_congr rfl fun point => ?_)
  have chained : Hom.comp (Laws.embed grade (space state))
      (interpret ((Fold.chain step ys).rename (Renaming.weaken state))
        ((Fold.chain_interpretable stepI ysI).rename _) (point, input)) =
        Fold.rest step stepI input (interpret ys ysI input) :=
    (congrArg (Hom.comp (Laws.embed grade (space state)))
      (interpret_rename_at (Fold.chain step ys) (Fold.chain_interpretable stepI ysI)
        (Renaming.weaken state) _ (point, input) input (fun _ => rfl))).trans
      (Fold.interpret_chain step ys stepI ysI input)
  have atPoint := congrArg
    (fun kernel : Hom (space state) (SFinite.object (space state)) => kernel point) chained
  exact atPoint

/-- The fold's law at the s-finite grade, where the embedding is the identity. -/
@[trust_claim] theorem interpret_foldM_sfin (initial : Code context .sfin state)
    (step : Code (element :: state :: context) .sfin state) (ys : Val context (.list element))
    (initialI : Interpretable initial) (stepI : Interpretable step) (ysI : Interpretable ys)
    (interpretable : Interpretable (foldM initial step ys))
    (input : (environment context).Carrier) :
    interpret (foldM initial step ys) interpretable input =
      SFinite.bind (interpret initial initialI input)
        (Fold.rest step stepI input (interpret ys ysI input)) :=
  interpret_foldM initial step ys initialI stepI ysI interpretable input

/-- The empty list runs only the initial code. -/
@[trust_claim] theorem interpret_foldM_nil (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state)
    (initialI : Interpretable initial) (stepI : Interpretable step)
    (interpretable : Interpretable (foldM initial step .listNil))
    (input : (environment context).Carrier) :
    interpret (foldM initial step .listNil) interpretable input = interpret initial initialI input :=
  Laws.embed_injective grade (space state)
    ((interpret_foldM initial step .listNil initialI stepI trivial interpretable input).trans
      (SFinite.bind_unit _))

/-- A list with a head runs the step at the head, then the fold of the tail. -/
@[trust_claim] theorem interpret_foldM_cons (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state)
    (y : Val context element) (ys : Val context (.list element))
    (initialI : Interpretable initial) (stepI : Interpretable step)
    (yI : Interpretable y) (ysI : Interpretable ys)
    (interpretable : Interpretable (foldM initial step (.listCons y ys)))
    (input : (environment context).Carrier) :
    Laws.embed grade (space state) (interpret (foldM initial step (.listCons y ys)) interpretable input) =
      SFinite.bind (SFinite.bind (Laws.embed grade (space state) (interpret initial initialI input))
          (Hom.comp (Hom.comp (Laws.embed grade (space state)) (interpret step stepI))
            (Space.pair (Hom.constant _ _ (interpret y yI input))
              (Space.pair (Hom.identity _) (Hom.constant _ _ input)))))
        (Fold.rest step stepI input (interpret ys ysI input)) := by
  rw [interpret_foldM initial step (.listCons y ys) initialI stepI ⟨yI, ysI⟩ interpretable input,
    SFinite.bind_assoc]
  rfl

/-- Folds whose parts agree at every point agree. -/
@[trust_claim] theorem interpret_foldM_congr {initial initial' : Code context grade state}
    {step step' : Code (element :: state :: context) grade state}
    {ys ys' : Val context (.list element)}
    (initialI : Interpretable initial) (stepI : Interpretable step) (ysI : Interpretable ys)
    (initialI' : Interpretable initial') (stepI' : Interpretable step') (ysI' : Interpretable ys')
    (interpretable : Interpretable (foldM initial step ys))
    (interpretable' : Interpretable (foldM initial' step' ys'))
    (input : (environment context).Carrier)
    (initialEq : interpret initial initialI input = interpret initial' initialI' input)
    (stepEq : ∀ point, interpret step stepI point = interpret step' stepI' point)
    (ysEq : interpret ys ysI input = interpret ys' ysI' input) :
    interpret (foldM initial step ys) interpretable input =
      interpret (foldM initial' step' ys') interpretable' input := by
  refine Laws.embed_injective grade (space state) ?_
  rw [interpret_foldM initial step ys initialI stepI ysI interpretable input,
    interpret_foldM initial' step' ys' initialI' stepI' ysI' interpretable' input, initialEq, ysEq]
  refine SFinite.bind_congr rfl fun point => ?_
  have rests : ∀ values point,
      Fold.rest step stepI input values point = Fold.rest step' stepI' input values point := by
    intro values
    induction values with
    | nil => exact fun _ => rfl
    | cons y values holds =>
        intro point
        rw [Fold.rest_cons, Fold.rest_cons, stepEq]
        exact SFinite.bind_congr rfl holds
  exact rests _ point

/-! ### Append, map and fusion -/

/-- A fold over an appended list folds the first list, then the second from the
state the first leaves. -/
@[trust_claim] theorem interpret_foldM_append (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state) (xs ys : Val context (.list element))
    (initialI : Interpretable initial) (stepI : Interpretable step) (xsI : Interpretable xs)
    (ysI : Interpretable ys) (input : (environment context).Carrier) :
    interpret (foldM initial step (Fold.append xs ys))
        (Fold.foldM_interpretable initialI stepI (Fold.append_interpretable xsI ysI)) input =
      interpret (foldM (foldM initial step xs) step ys)
        (Fold.foldM_interpretable (Fold.foldM_interpretable initialI stepI xsI) stepI ysI) input := by
  refine Laws.embed_injective grade (space state) ?_
  rw [interpret_foldM initial step _ initialI stepI (Fold.append_interpretable xsI ysI) _ input,
    interpret_foldM (foldM initial step xs) step ys (Fold.foldM_interpretable initialI stepI xsI) stepI ysI _ input,
    interpret_foldM initial step xs initialI stepI xsI _ input, SFinite.bind_assoc,
    Fold.interpret_append xsI ysI input]
  exact SFinite.bind_congr rfl fun point => Fold.kernel_append _ _ _ point

/-- A fold over a mapped list is the fold whose step reads the mapped element. -/
@[trust_claim] theorem interpret_foldM_map {source : Ty} (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state) (f : Val (source :: context) element)
    (ys : Val context (.list source)) (initialI : Interpretable initial) (stepI : Interpretable step)
    (fI : Interpretable f) (ysI : Interpretable ys) (input : (environment context).Carrier) :
    interpret (foldM initial step (Fold.map f ys))
        (Fold.foldM_interpretable initialI stepI (Fold.map_interpretable fI ysI)) input =
      interpret (foldM initial (step.subst (Fold.mapSubst f)) ys)
        (Fold.foldM_interpretable initialI (stepI.subst _ (Fold.mapSubst_interpretable fI)) ysI) input := by
  refine Laws.embed_injective grade (space state) ?_
  rw [interpret_foldM initial step _ initialI stepI (Fold.map_interpretable fI ysI) _ input,
    interpret_foldM initial (step.subst (Fold.mapSubst f)) ys initialI
      (stepI.subst _ (Fold.mapSubst_interpretable fI)) ysI _ input,
    Fold.interpret_map fI ysI input]
  refine SFinite.bind_congr rfl fun point => ?_
  refine (congrArg (fun kernel : Hom (space state) (SFinite.object (space state)) => kernel point)
    (Fold.kernel_map (Fold.stepKernel step stepI input) (fun y => interpret f fI (y, input)) _)).trans ?_
  refine Fold.kernel_congr _ (fun y _ current => congrArg (Laws.embed grade (space state))
    (interpret_subst_at step stepI (Fold.mapSubst f) (Fold.mapSubst_interpretable fI) _ _ _
      fun boundVar => ?_).symm) point
  cases boundVar with
  | head =>
      exact interpret_rename_at f fI _ _ _ _ fun boundVar => by cases boundVar <;> rfl
  | tail boundVar => rfl

/-- The code after a fold, read as a kernel of the fold's state. -/
noncomputable def Fold.afterKernel {other : Ty} (after : Code (state :: context) grade other)
    (afterI : Interpretable after) (input : (environment context).Carrier) :
    Hom (space state) (SFinite.object (space other)) :=
  Hom.comp (Laws.embed grade (space other))
    (Hom.comp (interpret after afterI) (Space.pair (Hom.identity (space state)) (Hom.constant _ _ input)))

/-- Fusion: code after a fold is a fold from the code after the start, when the
code after commutes with each step, taking `step` to `step'`. -/
@[trust_claim] theorem interpret_foldM_fusion {other : Ty} (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state) (after : Code (state :: context) grade other)
    (step' : Code (element :: other :: context) grade other) (ys : Val context (.list element))
    (initialI : Interpretable initial) (stepI : Interpretable step) (afterI : Interpretable after)
    (step'I : Interpretable step') (ysI : Interpretable ys) (input : (environment context).Carrier)
    (commute : ∀ y, List.Mem y (interpret ys ysI input) → ∀ point,
      SFinite.bind (Laws.embed grade (space state) (interpret step stepI (y, point, input)))
          (Fold.afterKernel after afterI input) =
        SFinite.bind (Laws.embed grade (space other) (interpret after afterI (point, input)))
          (Fold.stepKernel step' step'I input y)) :
    interpret (Fold.seq (foldM initial step ys) after)
        (Fold.seq_interpretable (Fold.foldM_interpretable initialI stepI ysI) afterI) input =
      interpret (foldM (Fold.seq initial after) step' ys)
        (Fold.foldM_interpretable (Fold.seq_interpretable initialI afterI) step'I ysI) input := by
  refine Laws.embed_injective grade (space other) ?_
  rw [Fold.interpret_seq (foldM initial step ys) after (Fold.foldM_interpretable initialI stepI ysI) afterI _ input,
    interpret_foldM initial step ys initialI stepI ysI _ input,
    interpret_foldM (Fold.seq initial after) step' ys (Fold.seq_interpretable initialI afterI) step'I ysI _ input,
    Fold.interpret_seq initial after initialI afterI _ input, SFinite.bind_assoc, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun point => Fold.kernel_fusion (Fold.afterKernel after afterI input)
    (Fold.stepKernel step' step'I input) (Fold.stepKernel step stepI input) _ commute point

end RePPL.Ch.HigherOrder
