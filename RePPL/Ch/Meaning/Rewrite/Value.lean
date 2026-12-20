module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Rewrite.Global
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Arguments
public import RePPL.Ch.Meaning.Fold.TabulateM
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # A returned value as code

A value can hold a computation's structure, such as a list fold. The
rewrites here move that structure out of the value and into code, so that a
transformation working on code, such as store passing, can reach what each
step of the structure does.

A returned right fold over a list rewrites to two code folds: the first
reverses the list, and the second runs a step over the reversed list from the
initial value, with the accumulated value as its state
(`ret_listFold_of_run`). The second fold reads the elements last to first,
which is the order in which the value fold's catamorphism evaluates its step,
since a list's tail is folded before its head. The step is the fold's function
applied to the element and the accumulated value, for any function
(`ret_listFold_app_lawRefines`); for a function written as a two-argument
lambda it is the lambda's body (`ret_listFold_lawRefines`), the beta-reduced
instance.

A returned value context `C` at a value `v`, written as a value `C` over one
more variable instantiated at `v`, rewrites to a bind that names `v`, the
context returned beneath it: `ret C[v]` to `let a := v; ret C[a]`
(`ret_instantiate_lawRefines`). It asks, on each region where the return is
safe, that `v` be safe there and `C` safe at every binder value over it. Some
premise on `v` is needed, since `C` need not read its variable: with `C` the
unit and `v` the thunk of `promote fail`, the return is safe and the bind is not. The
other direction is `bind_ret_lawRefines`: a bind of a returned value is its
continuation at the value.

An application rewrites with its function (`app_function_lawRefines`), so an
abstraction applied to several arguments reduces from its head, one
`beta_lawRefines` for each.

A call rewrites with its arguments: where each argument refines, the call at
the arguments refines the call at their refinements (`call_lawRefines`), for
any callee and judgment. It asks, on each region where the call is safe, what
`Safe.call_safe` asks of a call: the arguments safe there and the callee safe on
a region holding their environments. A callee safe everywhere at arguments safe
wherever the call is meets it (`call_lawRefines_of_univ`).
-/

namespace RePPL.Ch.Meaning.Rewrite.Value

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

variable {context : Ctx} {element result : Ty}

/-- Where a value fold's step body reads its variables once the step runs in a
code fold over the reversed list: the accumulated value is the fold's state,
the element is its element, and the rest of the context sits beneath the
reversed list. -/
def stepRenaming (rows : Ty) :
    Renaming (result :: element :: context) (element :: result :: rows :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail (.tail boundVar))

/-- The list reversed by a code fold that puts each element before its state. -/
abbrev reverseCode (values : Val context (.list element)) : Code context .prob (.list element) :=
  ch% Code.foldM (pure []) (fun rest x => pure (x :: rest)) values

/-- A value fold as code: the list reversed, then a step run over it from the
initial value, with the element and the accumulated value at its head. -/
abbrev foldWith (run : Val (element :: result :: .list element :: context) result)
    (initial : Val context result) (values : Val context (.list element)) :
    Code context .prob result :=
  ch% do
    let reversed ← reverseCode values
    Code.foldM (pure initial) (fun acc x => pure run) reversed

/-- A value fold whose step is a two-argument lambda as code: the list
reversed, then the lambda's body run over it from the initial value. -/
abbrev foldCode (body : Val (result :: element :: context) result) (initial : Val context result)
    (values : Val context (.list element)) : Code context .prob result :=
  foldWith (body.rename (stepRenaming (.list element))) initial values

/-- The context beneath a fold step's element, accumulated value and rows. -/
def beneath (rows : Ty) : Renaming context (element :: result :: rows :: context) :=
  fun boundVar => .tail (.tail (.tail boundVar))

/-- A fold's function, beneath the step's element, accumulated value and
reversed list, applied to the element and then to the accumulated value. -/
abbrev applied (combine : Val context (.arrow element (.arrow result result))) :
    Val (element :: result :: .list element :: context) result :=
  ch% reversed, acc, x ⊢ combine x acc

/-- A fold whose step returns a value runs no effect: it is the left fold of
the value over the list, as a Dirac law. -/
theorem rest_ret {state : Ty} (step : Val (element :: state :: context) state)
    (stepSafe : Safe (Phrase.ret step) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    ∀ (values : List (Space.Types.space element).Carrier) (point : (Space.Types.space state).Carrier),
      Fold.Rule.Fold.rest (.ret step) stepSafe input values point =
        SFinite.pure _ (values.foldl
          (fun state value => Safe.Meaning.meaning step stepSafe.ret_value (value, state, input))
          point)
  | [], _ => rfl
  | value :: values, point => by
      rw [Fold.Rule.Fold.rest_cons,
        Safe.Rules.ret_everywhere_of step stepSafe stepSafe.ret_value, Space.Laws.embed_unit,
        SFinite.pure_bind]
      exact rest_ret step stepSafe input values _

/-- Putting each element before the state reverses the list onto the initial
state. -/
theorem foldl_cons (values rest : List (Space.Types.space element).Carrier) :
    values.foldl (fun state value => FirstOrder.List.encode (value :: FirstOrder.List.decode state))
        (FirstOrder.List.encode rest) =
      FirstOrder.List.encode (values.reverse ++ rest) := by
  induction values generalizing rest with
  | nil => rfl
  | cons value values holds =>
      rw [List.foldl_cons, FirstOrder.List.decode_encode, holds, List.reverse_cons,
        List.append_assoc, List.singleton_append]

/-- The reversing fold's law is the Dirac law of the reversed list. -/
theorem reverseCode_embed (values : Val context (.list element))
    (safe : Safe (reverseCode values) Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (reverseCode values) safe input) =
      SFinite.pure _ (FirstOrder.List.encode
        (FirstOrder.List.decode (Safe.Meaning.meaning values valuesSafe input)).reverse) := by
  have nilSafe : Safe (Phrase.ret (Phrase.listNil (context := context) (element := element)))
      Measure.Set.univ := Safe.ret Safe.listNil
  have consSafe : Safe (Phrase.ret (Phrase.listCons
      (Phrase.var (Var.head : Var (element :: .list element :: context) element))
      (Phrase.var (Var.tail Var.head)))) Measure.Set.univ :=
    Safe.ret (Safe.listCons (Safe.var _) (Safe.var _))
  rw [Fold.Rule.foldM_embed _ _ values safe nilSafe consSafe valuesSafe input,
    Safe.Rules.ret_everywhere_of _ nilSafe nilSafe.ret_value, Space.Laws.embed_unit,
    SFinite.pure_bind, rest_ret _ consSafe input, Safe.Rules.listNil_apply]
  have step : ∀ (state : (Space.Types.space (.list element)).Carrier)
      (value : (Space.Types.space element).Carrier),
      Safe.Meaning.meaning _ consSafe.ret_value (value, state, input) =
        FirstOrder.List.encode (value :: FirstOrder.List.decode state) :=
    fun state value => by
      rw [Safe.Rules.listCons_apply _ _ consSafe.ret_value (Safe.var _) (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      rfl
  simp only [step]
  rw [foldl_cons, List.append_nil]

/-- The step's body, read through `stepRenaming`, is the body at the
accumulated value and the element. -/
theorem body_renamed (body : Val (result :: element :: context) result)
    (bodySafe : Safe body Measure.Set.univ)
    (renamedSafe : Safe (body.rename (stepRenaming (.list element))) Measure.Set.univ)
    (value : (Space.Types.space element).Carrier) (state : (Space.Types.space result).Carrier)
    (rows : (Space.Types.space (.list element)).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (body.rename (stepRenaming (.list element))) renamedSafe
        (value, state, rows, input) =
      Safe.Meaning.meaning body bodySafe (state, value, input) :=
  Safe.Meaning.rename_at body bodySafe _ renamedSafe _ _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        cases boundVar with
        | head => rfl
        | tail boundVar => rfl

/-- A returned right fold rewrites to the list reversed, then a step run over
it from the initial value, when the step at an element and an accumulated value
means the fold's function applied to them. -/
theorem ret_listFold_of_run (combine : Val context (.arrow element (.arrow result result)))
    (run : Val (element :: result :: .list element :: context) result)
    (initial : Val context result) (values : Val context (.list element))
    (combineSafe : Safe combine Measure.Set.univ) (runSafe : Safe run Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (agrees : ∀ (value : (Space.Types.space element).Carrier)
      (state : (Space.Types.space result).Carrier)
      (rows : (Space.Types.space (.list element)).Carrier)
      (input : (Space.Types.environment context).Carrier),
      Safe.Meaning.meaning run runSafe (value, state, rows, input) =
        Safe.Meaning.meaning combine combineSafe input value state) :
    LawRefines (Phrase.ret (Phrase.listFold combine initial values))
      (foldWith run initial values) := by
  have foldSafe : Safe (Phrase.listFold combine initial values) Measure.Set.univ :=
    Safe.listFold combineSafe initialSafe valuesSafe
  have programSafe := Safe.ret foldSafe
  have reverseSafe : Safe (reverseCode values) Measure.Set.univ :=
    Fold.Rule.Fold.foldM_safe (Safe.ret Safe.listNil)
      (Safe.ret (Safe.listCons (Safe.var _) (Safe.var _))) valuesSafe
  have startSafe : Safe (Phrase.ret (initial.weaken (.list element))) Measure.Set.univ :=
    Safe.ret (Safe.rename initial _ initialSafe)
  have stepSafe : Safe (Phrase.ret run) Measure.Set.univ := Safe.ret runSafe
  have overSafe := Fold.Rule.Fold.foldM_safe startSafe stepSafe (Safe.var .head)
  refine LawRefines.of_everywhere programSafe (Safe.bind reverseSafe overSafe) ?_
  refine Space.Laws.ext_embed .prob fun input => ?_
  refine (Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _
    (Safe.bind reverseSafe overSafe) reverseSafe overSafe input).trans ?_
  rw [reverseCode_embed values reverseSafe valuesSafe input, SFinite.pure_bind]
  change Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning _ overSafe (_, input)) = _
  rw [Fold.Rule.foldM_embed _ _ _ overSafe startSafe stepSafe (Safe.var .head),
    Safe.Rules.ret_everywhere_of _ startSafe startSafe.ret_value, Space.Laws.embed_unit,
    SFinite.pure_bind, rest_ret _ stepSafe,
    Safe.Rules.ret_everywhere_of _ programSafe foldSafe, Space.Laws.embed_unit,
    Safe.Values.listFold_apply _ _ _ foldSafe combineSafe initialSafe valuesSafe input]
  congr 1
  have rows : ∀ rows : List (Space.Types.space element).Carrier,
      FirstOrder.List.decode
        ((Space.Types.lookup (Var.head : Var (.list element :: context) (.list element))).toFun
          (FirstOrder.List.encode rows, input)) = rows :=
    fun rows => FirstOrder.List.decode_encode rows
  simp only [Hom.identity_apply]
  rw [Safe.Values.var_apply, rows, List.foldl_reverse,
    Safe.Meaning.weaken initial initialSafe startSafe.ret_value]
  congr 1
  funext value state
  exact agrees value state _ input

/-- A returned right fold rewrites to the list reversed, then the fold's
function applied over it from the initial value. -/
@[trust_claim] theorem ret_listFold_app_lawRefines
    (combine : Val context (.arrow element (.arrow result result)))
    (initial : Val context result) (values : Val context (.list element))
    (combineSafe : Safe combine Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) :
    LawRefines (Phrase.ret (Phrase.listFold combine initial values))
      (foldWith (applied combine) initial values) := by
  have renamedSafe : Safe (combine.rename (beneath (element := element) (result := result)
      (.list element))) Measure.Set.univ :=
    Safe.rename combine _ combineSafe
  have partSafe := Safe.app renamedSafe (Safe.var (Var.head (context := result :: .list element :: context)
    (ty := element)))
  have runSafe : Safe (applied combine) Measure.Set.univ := Safe.app partSafe (Safe.var _)
  refine ret_listFold_of_run combine _ initial values combineSafe runSafe initialSafe valuesSafe ?_
  intro value state rows input
  erw [Safe.Values.app_apply _ _ runSafe partSafe (Safe.var _),
    Safe.Values.app_apply _ _ partSafe renamedSafe (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply,
    Safe.Meaning.rename_at combine combineSafe _ renamedSafe _ input fun _ => rfl]
  rfl

/-- A returned right fold whose function is a two-argument lambda rewrites to
the list reversed, then the lambda's body run over it. -/
@[trust_claim] theorem ret_listFold_lawRefines (body : Val (result :: element :: context) result)
    (initial : Val context result) (values : Val context (.list element))
    (bodySafe : Safe body Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) :
    LawRefines (Phrase.ret (Phrase.listFold (.lam (.lam body)) initial values))
      (foldCode body initial values) := by
  have innerSafe : Safe (Phrase.lam body) Measure.Set.univ :=
    Safe.lam (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  have stepSafe : Safe (Phrase.lam (Phrase.lam body)) Measure.Set.univ :=
    Safe.lam (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
  have renamedSafe : Safe (body.rename (stepRenaming (.list element))) Measure.Set.univ :=
    Safe.rename body _ bodySafe
  refine ret_listFold_of_run _ _ initial values stepSafe renamedSafe initialSafe valuesSafe ?_
  intro value state rows input
  rw [body_renamed body bodySafe renamedSafe, Safe.Values.lam_apply _ stepSafe innerSafe,
    Safe.Values.lam_apply _ innerSafe bodySafe]

/-- A returned value context at a value rewrites to a bind of the value's return
with the context returned beneath it, where the value is safe and the context
is safe at every binder value. -/
@[trust_claim] theorem ret_instantiate_lawRefines {bound : Ty} (value : Val context bound)
    (body : Val (bound :: context) result)
    (valueSafe : ∀ region : Safe.Region context,
      Safe (Phrase.ret (body.instantiate value)) region → Safe value region)
    (bodySafe : ∀ region : Safe.Region context,
      Safe (Phrase.ret (body.instantiate value)) region → Safe body (region.extend bound)) :
    LawRefines (Phrase.ret (body.instantiate value))
      (Phrase.bind (Phrase.ret value) (Phrase.ret body)) := by
  intro region safe
  have named : Safe (Phrase.bind (Phrase.ret value) (Phrase.ret body)) region := by
    refine Safe.bind_safe_on _ _ (Safe.ret (valueSafe region safe)) (region.extend bound) ?_
      (Safe.ret (bodySafe region safe)) fun point => ?_
    · rw [Safe.Region.bindRegion_extend]
      exact (Space.product _ _).toMeasurable.univ
    · rw [Safe.Region.bindRegion_extend]
      exact Safe.Cast.safe_univ _ point
  obtain ⟨_, same⟩ := ret_bind_lawRefines (LawRefines.refl value) (Phrase.ret body) region named
  exact ⟨named, same.symm⟩

/-- An application whose function rewrites rewrites, at the same argument. -/
@[trust_claim] theorem app_function_lawRefines {argument : Ty}
    {function rewritten : Val context (.arrow argument result)}
    (refines : LawRefines function rewritten) (value : Val context argument) :
    LawRefines (Phrase.app function value) (Phrase.app rewritten value) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.app_function
  refine ⟨Safe.app rewrittenSafe safe.app_argument, Hom.ext fun point => ?_⟩
  rw [Safe.appOn_apply _ _ _ rewrittenSafe safe.app_argument point,
    Safe.appOn_apply _ _ safe safe.app_function safe.app_argument point, same]

/-- A bind of a returned value rewrites to its continuation at the value. -/
@[trust_claim] theorem bind_ret_lawRefines {bound : Ty} {grade : Grade} (value : Val context bound)
    (body : Code (bound :: context) grade result) :
    LawRefines (Phrase.bind (Phrase.ret value) body) (body.instantiate value) :=
  ret_bind_lawRefines (LawRefines.refl value) body

/-- **A call rewrites with its arguments.** Where each argument refines, the call
refines the call at the refined arguments, on every region where the call is
safe by `Safe.call_safe`: its arguments safe there and the callee safe on a
region holding their environments. That premise is what this proof uses; no
counterexample to the statement without it is known. The statement without it
would be a structural induction over every phrase, the relational counterpart
of `Safe.Substitution.denoteOn_subst`: weakening keeps the arguments' refinement
beneath binders (`weaken_safe_reflect`, `weaken_safe`), the regions a
constructor's safety names are rewritten along its children's meaning
equalities, and a `fix` goes through `fixRead`, whose strengthened pieces are
safe everywhere. -/
@[trust_claim] theorem call_lawRefines {source : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {arguments refined : Assignment context source}
    (refines : ∀ {ty : Ty} (boundVar : Var source ty),
      LawRefines (arguments.get boundVar) (refined.get boundVar))
    (demands : ∀ region : Safe.Region context, Safe (callee.call arguments) region →
      ∃ argumentsSafe : Safe.AssignmentSafe arguments region, ∃ calleeRegion : Safe.Region source,
        Safe callee calleeRegion ∧ ∀ point, calleeRegion (argumentsSafe.map point)) :
    LawRefines (callee.call arguments) (callee.call refined) := by
  intro region safe
  obtain ⟨argumentsSafe, calleeRegion, calleeSafe, maps⟩ := demands region safe
  have refinedSafe : Safe.AssignmentSafe refined region := fun boundVar =>
    (refines boundVar region (argumentsSafe boundVar)).1
  have sameMap : ∀ point, refinedSafe.map point = argumentsSafe.map point := fun point =>
    Safe.Substitution.environment_ext _ _ fun boundVar =>
      (refinedSafe.lookup_map boundVar point).trans
        ((congrFun (congrArg Hom.toFun (refines boundVar region (argumentsSafe boundVar)).2) point).trans
          (argumentsSafe.lookup_map boundVar point).symm)
  obtain ⟨called, calledAt⟩ := Safe.call_safe callee argumentsSafe maps calleeSafe
  obtain ⟨refinedCalled, refinedAt⟩ := Safe.call_safe callee refinedSafe
    (fun point => (sameMap point).symm ▸ maps point) calleeSafe
  refine ⟨refinedCalled, Hom.ext fun point => ?_⟩
  exact (refinedAt point).trans
    ((congrArg (Safe.meaningOn callee calleeRegion calleeSafe) (Subtype.ext (sameMap point))).trans
      (calledAt point).symm)

/-- A callee safe everywhere rewrites with its arguments wherever they are safe
where the call is. -/
@[trust_claim] theorem call_lawRefines_of_univ {source : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {arguments refined : Assignment context source}
    (refines : ∀ {ty : Ty} (boundVar : Var source ty),
      LawRefines (arguments.get boundVar) (refined.get boundVar))
    (calleeSafe : Safe callee Measure.Set.univ)
    (argumentsSafe : ∀ region : Safe.Region context, Safe (callee.call arguments) region →
      Safe.AssignmentSafe arguments region) :
    LawRefines (callee.call arguments) (callee.call refined) :=
  call_lawRefines callee refines fun region safe =>
    ⟨argumentsSafe region safe, Measure.Set.univ, calleeSafe, fun _ => trivial⟩

open RePPL.Ch.Surface.Derived.Unroll (laneAt) in
/-- Mapping a returned value tabulates it with each input lane in place of its argument. -/
@[trust_claim] theorem vmap_ret_lawRefines {shape : Shape} {argument ty : Ty}
    {values : Val context (.tensor shape argument)}
    {body : Val (argument :: context) ty}
    (valuesSafe : Safe values Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    LawRefines (Phrase.vmap values (.ret body))
      (.ret (.tabulate (body.subst (laneAt values (.var .head))))) := by
  have indexed := Fold.TabulateM.indexed_safe valuesSafe bodySafe
  have table := Safe.tabulate indexed
  refine (Fold.TabulateM.unroll_lawRefines valuesSafe (Safe.ret bodySafe) table).trans ?_
  have run := Fold.TabulateM.tabulateM_safe (Safe.ret indexed) table
  refine LawRefines.of_everywhere run (Safe.ret table) (Hom.ext fun input => ?_)
  exact Space.Monad.Laws.embed_injective _ _
    ((Fold.Rule.Fold.unit_embed (grade := .prob) _ (Safe.ret table) table input).trans
      (Fold.TabulateM.tabulateM_unit_embed (grade := .prob) _ indexed _ table run table input).symm)

section Prepare

open RePPL.Ch.Surface.Derived.Unroll

variable {shape : Shape} {arg mid : Ty} {grade : Grade}
  {values : Val context (.tensor shape arg)} {prepare : Val (arg :: context) mid}
  {body : Code (mid :: arg :: context) grade result}

private theorem lanePair_safe :
    ∀ {b} (x : Var (mid :: arg :: context) b), Safe (lanePair shape x) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.projectSecond (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

/-- In a map, a pure binding can be tabulated first. The continuation still
receives the original argument beside the prepared value in every lane. -/
@[trust_claim] theorem vmap_prepare_lawRefines (valuesSafe : Safe values Measure.Set.univ)
    (ready : Safe prepare Measure.Set.univ) (valid : Safe body Measure.Set.univ) :
    LawRefines (.vmap values (.bind (.ret prepare) body)) (prepareLanes values prepare body) := by
  have lane := Safe.bind (Safe.ret ready) valid
  have source := Safe.vmap valuesSafe (Safe.safe_restrict _ (fun _ _ => trivial) lane)
  have datum := Safe.pair ready (Safe.var .head)
  have row := Fold.TabulateM.indexed_safe valuesSafe datum
  have inputs := Safe.tabulate row
  have changed := Safe.subst body (lanePair shape) lanePair_safe valid
  have read : Safe (.var .head : Val (.tensor shape (.product mid arg) :: context)
      (.tensor shape (.product mid arg))) Measure.Set.univ := Safe.var _
  have rest := Safe.vmap read (Safe.safe_restrict _ (fun _ _ => trivial) changed)
  have target := Safe.bind (Safe.ret inputs) rest
  refine LawRefines.of_everywhere source target (Hom.ext fun input => ?_)
  rw [Safe.Equations.bind_ret_apply _ _ target inputs rest,
    Safe.Values.vmap_apply _ _ rest read changed,
    Safe.Values.vmap_apply _ _ source valuesSafe lane]
  refine congrArg (Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)).toFun
    (Space.Tensor.Laws.product_congr_at grade shape _ _ fun i => ?_)
  let table := Safe.Meaning.meaning _ inputs input
  let value := Safe.Meaning.meaning _ valuesSafe input i
  change Safe.Meaning.meaning _ changed (Safe.Meaning.meaning _ read (table, input) i, table, input) =
    Safe.Meaning.meaning _ lane (value, input)
  rw [Safe.Values.var_apply, Safe.Equations.bind_ret_apply _ _ lane ready valid]
  refine Safe.Meaning.subst_at body valid _ lanePair_safe changed _ _ ?_
  have entry : table i = (Safe.Meaning.meaning _ ready (value, input), value) :=
    (Safe.Values.tabulate_apply _ inputs row input i).trans
      ((Fold.TabulateM.indexed_apply valuesSafe datum row input i).trans
        ((Safe.Rules.pair_apply _ _ datum ready (Safe.var .head) _).trans
          (congrArg (Prod.mk _) (Safe.Values.var_apply .head _ (value, input)))))
  intro b x
  cases x with
  | head =>
    refine (Safe.Rules.projectFirst_apply (.var .head) _ (Safe.var .head) _).trans ?_
    rw [Safe.Values.var_apply]
    exact congrArg Prod.fst entry
  | tail x =>
    cases x with
    | head =>
      refine (Safe.Rules.projectSecond_apply (.var .head) _ (Safe.var .head) _).trans ?_
      rw [Safe.Values.var_apply]
      exact congrArg Prod.snd entry
    | tail old => exact Safe.Values.var_apply (.tail (.tail old)) _ _

end Prepare

end RePPL.Ch.Meaning.Rewrite.Value
