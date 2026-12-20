module

public import RePPL.Ch.Cps.Translate
public import RePPL.Ch.Meaning.Safe.Accept
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Finding a `fix` body's translation

`compile` finds the frame layout, the site bodies and the step that a `fix`
body translates to (`Translates`), or refuses. It reads the body once for its
call sites (`sitesOf`), which fixes the layout, a right comb with one leaf per
call bound into the rest of the body, in order. It then reads the body again
against that layout (`emit`), building the step and each site's body.

A piece is call-free when partial renaming removes `again` from it, and the
compiler takes it when an `Accept` does (`Ch.Meaning.Safe.Accept`), a test that
implies safety everywhere.
The body is read with no backtracking: a call-free piece answers; a call of
`again` is a tail call; a bind of a call is a push, its rest the site's body; a
bind of call-free code, or a case split on a call-free value, is kept; a bind of
other code that calls `again` at the body's result type is a join, its rest the
site's body and its code read over the pushed stack. Anything else refuses.

A push or a join first narrows the scope to the locals the bind reads
(`liveOf`), so a frame captures only those. The narrowed scope reads call-free
code through the inverse of its renaming found by search (`findVar`), and a
partial renaming that refuses only `again` (`Erases`) decides that a join's
code calls.

`emit` checks, at each push, that the layout's next site captures the scope's
locals, so the first reading is never trusted. `compile_translates` proves the
result translates the body.
-/

namespace RePPL.Ch.Cps.Compile

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Defun.Records (tuple Layout)
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (Accept)
open RePPL.Ch.Cps.Translate
open RePPL.Ch.Syntax.Binding.PartialRenaming (renameOption rename_of_renameOption
  renameOption_isSome_of)

/-- A partial renaming whose every image the renaming sends back. -/
def Inverse {source local_ : Ctx} (drop : PartialRenaming source local_)
    (back : Renaming local_ source) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty) (image : Var local_ ty),
    drop boundVar = some image → back image = boundVar

theorem Inverse.lift {source local_ : Ctx} {bound : Ty} {drop : PartialRenaming source local_}
    {back : Renaming local_ source} (inverse : Inverse drop back) :
    Inverse (PartialRenaming.lift (bound := bound) drop) (Renaming.lift back) := by
  intro ty boundVar image found
  cases boundVar with
  | head => cases found; rfl
  | tail boundVar =>
      change Var.tail <$> drop boundVar = some image at found
      cases dropped : drop boundVar with
      | none => rw [dropped] at found; cases found
      | some outer =>
          rw [dropped] at found
          cases found
          exact congrArg Var.tail (inverse boundVar outer dropped)

/-- A renaming's inverse found by search: a variable is the first local the
renaming sends to it. -/
def findVar {source : Ctx} : (local_ : Ctx) → Renaming local_ source → PartialRenaming source local_
  | [], _ => fun _ => none
  | _ :: local_, back => fun boundVar =>
      match Var.same? (back .head) boundVar with
      | some same => some (retype (congrArg Sigma.fst same.down) .head)
      | none => (findVar local_ (fun boundVar => back (.tail boundVar)) boundVar).map .tail
where
  retype {current : Ctx} {first second : Ty} (same : first = second) (boundVar : Var current first) :
      Var current second :=
    same ▸ boundVar

theorem findVar_inverse {source : Ctx} :
    (local_ : Ctx) → (back : Renaming local_ source) → Inverse (findVar local_ back) back
  | [], _ => by
      intro _ _ found
      cases found
  | _ :: local_, back => by
      intro boundVar image found
      cases same : Var.same? (back .head) boundVar with
      | some equal =>
          simp only [findVar, same] at found
          cases found
          obtain ⟨down⟩ := equal
          cases down
          rfl
      | none =>
          simp only [findVar, same] at found
          cases inner : findVar local_ (fun boundVar => back (.tail boundVar)) boundVar with
          | none => rw [inner] at found; cases found
          | some image =>
              rw [inner] at found
              cases found
              exact findVar_inverse local_ _ boundVar image inner

/-- A partial renaming that refuses no variable but `again`. -/
def Erases {state result : Ty} {source erased : Ctx} (erase : PartialRenaming source erased)
    (againVar : Var source (again state result)) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), erase boundVar = none →
    ∃ same : ty = again state result, same ▸ boundVar = againVar

theorem Erases.lift {state result : Ty} {source erased : Ctx} {bound : Ty}
    {erase : PartialRenaming source erased} {againVar : Var source (again state result)}
    (erases : Erases erase againVar) :
    Erases (PartialRenaming.lift (bound := bound) erase) (.tail againVar) := by
  intro ty boundVar refused
  cases boundVar with
  | head => cases refused
  | tail boundVar =>
      change Var.tail <$> erase boundVar = none at refused
      cases found : erase boundVar with
      | some _ => rw [found] at refused; cases refused
      | none =>
          obtain ⟨same, back⟩ := erases boundVar found
          subst same
          exact ⟨rfl, congrArg Var.tail back⟩

/-- Code that a partial renaming refusing only `again` refuses calls `again`. -/
theorem calls_of_erased {state result : Ty} {layout : Layout} {context local_ source target erased : Ctx}
    {scope : Scope state result layout context local_ source target}
    {erase : PartialRenaming source erased} (erases : Erases erase scope.againVar)
    {judgment : Judgment} {phrase : Phrase source judgment}
    (refused : renameOption phrase erase = none) : scope.Calls phrase := by
  intro _ drop dropped
  cases found : renameOption phrase drop with
  | none => rfl
  | some _ =>
      have wide := renameOption_isSome_of phrase drop erase (fun boundVar kept => by
          cases erased : erase boundVar with
          | some _ => rfl
          | none =>
              obtain ⟨same, back⟩ := erases boundVar erased
              subst same
              subst back
              rw [dropped] at kept
              cases kept)
        (by rw [found]; rfl)
      rw [refused] at wide
      cases wide

theorem narrow_againVar {state result : Ty} {layout : Layout} {context local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → (keep : Renaming kept local_) → (scope.narrow kept keep).againVar = scope.againVar
  | [], _ => rfl
  | _ :: kept, _ => narrow_againVar scope kept _

/-! ### Live locals -/

/-- Every variable of a context. -/
def varsOf : (current : Ctx) → List (Σ ty, Var current ty)
  | [] => []
  | ty :: current => ⟨ty, .head⟩ :: (varsOf current).map fun found => ⟨found.1, .tail found.2⟩

/-- The partial renaming that refuses one variable. -/
def avoiding {source : Ctx} {avoidedTy : Ty} (avoided : Var source avoidedTy) :
    PartialRenaming source source :=
  fun boundVar => if (Var.same? boundVar avoided).isSome then none else some boundVar

/-- The locals of a scope, outside the program context, that a phrase reads. -/
def liveOf {state result : Ty} {layout : Layout} {context local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) {judgment : Judgment}
    (phrase : Phrase source judgment) : List (Σ ty, Var local_ ty) :=
  (varsOf local_).filter fun found =>
    !((varsOf context).any fun outer => (Var.same? (scope.outer outer.2) found.2).isSome) &&
      (renameOption phrase (avoiding (scope.sourceMap found.2))).isNone

/-- The locals of a scope, outside the program context, that a bind's rest
reads beneath its bound result. -/
def liveOfRest {state result : Ty} {layout : Layout} {context local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) {first : Ty}
    {judgment : Judgment} (rest : Phrase (first :: source) judgment) :
    List (Σ ty, Var local_ ty) :=
  (varsOf local_).filter fun found =>
    !((varsOf context).any fun outer => (Var.same? (scope.outer outer.2) found.2).isSome) &&
      (renameOption rest (avoiding (.tail (scope.sourceMap found.2)))).isNone

/-- The types of a list of locals. -/
@[reducible] def keptOf {local_ : Ctx} (found : List (Σ ty, Var local_ ty)) : Ctx :=
  found.map Sigma.fst

/-- The locals of a list, as a renaming. -/
def keepOf {local_ : Ctx} : (found : List (Σ ty, Var local_ ty)) → Renaming (keptOf found) local_
  | [], _, boundVar => nomatch boundVar
  | entry :: _, _, .head => entry.2
  | _ :: found, _, .tail boundVar => keepOf found boundVar

/-! ### Layouts -/

/-- The layout with one leaf per site, as a right comb. With no site, one leaf
no step reaches. -/
@[reducible] def comb : List Ctx → Layout
  | [] => .leaf []
  | [captures] => .leaf captures
  | captures :: next :: rest => .node (.leaf captures) (comb (next :: rest))

/-- The path to a comb's site at an index. -/
def pathAt : (sites : List Ctx) → Nat → Option (Layout.Path (comb sites))
  | [_], 0 => some .here
  | _ :: _ :: _, 0 => some (.left .here)
  | _ :: next :: rest, index + 1 => (pathAt (next :: rest) index).map .right
  | _, _ => none

/-- Every path of a layout. -/
def paths : (layout : Layout) → List (Layout.Path layout)
  | .leaf _ => [.here]
  | .node left right => (paths left).map .left ++ (paths right).map .right

theorem mem_paths : {layout : Layout} → (path : Layout.Path layout) → path ∈ paths layout
  | .leaf _, .here => List.mem_singleton_self _
  | .node _ _, .left path => List.mem_append_left _ (List.mem_map.mpr ⟨path, mem_paths path, rfl⟩)
  | .node _ _, .right path => List.mem_append_right _ (List.mem_map.mpr ⟨path, mem_paths path, rfl⟩)

section Emit

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- The body of a site whose locals are `captures`. -/
abbrev Site (state result : Ty) (layout : Layout) (context : Ctx) (captures : Ctx) : Type :=
  Code (siteContext state result layout captures context) .sfin (outcome state result layout)

/-- Site bodies, each beside the locals it captures. -/
abbrev Sites (state result : Ty) (layout : Layout) (context : Ctx) : Type :=
  List (Σ captures : Ctx, Site state result layout context captures)

variable {local_ source target : Ctx}

/-- Answer a call-free result on the same stack. -/
@[reducible] def answerStep (scope : Scope state result layout context local_ source target)
    (code : Code local_ .sfin result) : Code target .sfin (outcome state result layout) :=
  .bind (code.rename scope.targetMap)
    (.lift (.ret (.inl (.pair (.inr (.var .head)) (.var (.tail scope.stackVar))))))

/-- Call at a state on the same stack. -/
@[reducible] def tailStep (scope : Scope state result layout context local_ source target)
    (argument : Val local_ state) : Code target .sfin (outcome state result layout) :=
  .lift (.ret (.inl (.pair (.inl (argument.rename scope.targetMap)) (.var scope.stackVar))))

/-- Call at a state on the stack with a site's frame pushed. -/
@[reducible] def pushStep (scope : Scope state result layout context local_ source target)
    (argument : Val local_ state) (path : Layout.Path layout)
    (captured : path.captures = scope.captures) : Code target .sfin (outcome state result layout) :=
  .lift (.ret (.inl (.pair (.inl (argument.rename scope.targetMap))
    (.listCons (inject path (captured.symm ▸ scope.capture)) (.var scope.stackVar)))))

/-- Call at a state on the stack with a site's narrowed frame pushed. -/
@[reducible] def pushNarrowStep (scope : Scope state result layout context local_ source target)
    (argument : Val local_ state) (kept : Ctx) (keep : Renaming kept local_)
    (path : Layout.Path layout)
    (captured : path.captures = (scope.narrow kept keep).captures) :
    Code target .sfin (outcome state result layout) :=
  .lift (.ret (.inl (.pair (.inl (argument.rename scope.targetMap))
    (.listCons
      (inject path (captured.symm ▸ ((scope.narrow kept keep).capture.rename (scope.embed kept keep))))
      (.var scope.stackVar)))))

/-- Push a site's frame, then run a step over the pushed stack. -/
@[reducible] def joinStep (scope : Scope state result layout context local_ source target)
    (path : Layout.Path layout) (captured : path.captures = scope.captures)
    (startStep : Code (stack layout :: target) .sfin (outcome state result layout)) :
    Code target .sfin (outcome state result layout) :=
  .bind (.lift (.ret (.listCons (inject path (captured.symm ▸ scope.capture))
    (.var scope.stackVar)))) startStep

/-- Run call-free code, then the rest's step. -/
@[reducible] def bindStep (scope : Scope state result layout context local_ source target)
    {first : Ty} : {grade : Grade} → Code local_ grade first →
      Code (first :: target) .sfin (outcome state result layout) →
      Code target .sfin (outcome state result layout)
  | .prob, code, restStep => .bind (code.rename scope.targetMap) restStep
  | .sfin, code, restStep => .bind (code.rename scope.targetMap) restStep

/-- A phrase at the body's judgment, read as code. -/
@[reducible] def along {source : Ctx} {judgment : Judgment} (same : judgment = .code .sfin result)
    (phrase : Phrase source judgment) : Phrase source (.code .sfin result) :=
  same ▸ phrase

/-- A phrase's step when it is accepted call-free code at the body's type. -/
def answer (accept : Accept) (scope : Scope state result layout context local_ source target)
    (drop : PartialRenaming source local_) {judgment : Judgment} (phrase : Phrase source judgment) :
    Option (Code target .sfin (outcome state result layout)) :=
  if same : judgment = .code .sfin result then
    match renameOption (along same phrase) drop with
    | some code => if accept.code code then some (answerStep scope code) else none
    | none => none
  else none

/-- The dropped argument of a call of `again`, when it is accepted. -/
def callOf (accept : Accept) (scope : Scope state result layout context local_ source target)
    (drop : PartialRenaming source local_) {argumentTy : Ty} {grade : Grade} {ty : Ty}
    (boundVar : Var source (.arrow argumentTy (.thunk grade ty))) (argument : Val source argumentTy) :
    Option (Val local_ state) :=
  if same : Ty.arrow argumentTy (.thunk grade ty) = again state result then
    if (same ▸ boundVar : Var source (again state result)) = scope.againVar then
      match renameOption ((Ty.arrow.inj same).1 ▸ argument) drop with
      | some dropped => if accept.val dropped then some dropped else none
      | none => none
    else none
  else none

/-- The dropped argument of a phrase that calls `again`. -/
def callFunction (accept : Accept) (scope : Scope state result layout context local_ source target)
    (drop : PartialRenaming source local_) {argumentTy : Ty} :
    {ty : Ty} → Val source (.arrow argumentTy ty) → Val source argumentTy → Option (Val local_ state)
  | .thunk _ _, .var boundVar, argument => callOf accept scope drop boundVar argument
  | _, _, _ => none

/-- The dropped argument of an application of `again`. -/
def callValue (accept : Accept) (scope : Scope state result layout context local_ source target)
    (drop : PartialRenaming source local_) : {ty : Ty} → Val source ty → Option (Val local_ state)
  | _, .app function argument => callFunction accept scope drop function argument
  | _, _ => none

/-- The dropped argument of a phrase that calls `again`. -/
def callArgument (accept : Accept) (scope : Scope state result layout context local_ source target)
    (drop : PartialRenaming source local_) :
    {judgment : Judgment} → Phrase source judgment → Option (Val local_ state)
  | _, .force thunk => callValue accept scope drop thunk
  | _, _ => none

end Emit

section Emit

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- A scope narrowed to the locals a phrase reads. -/
@[reducible] def narrowTo {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) {judgment : Judgment}
    (phrase : Phrase source judgment) :
    Scope state result layout context (keptOf (liveOf scope phrase) ++ context) source
      (keptOf (liveOf scope phrase) ++ stack layout :: context) :=
  scope.narrow (keptOf (liveOf scope phrase)) (keepOf (liveOf scope phrase))

/-- A scope narrowed to the locals a bind's rest reads beneath its bound
result. -/
@[reducible] def narrowToRest {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) {first : Ty}
    {judgment : Judgment} (rest : Phrase (first :: source) judgment) :
    Scope state result layout context (keptOf (liveOfRest scope rest) ++ context) source
      (keptOf (liveOfRest scope rest) ++ stack layout :: context) :=
  scope.narrow (keptOf (liveOfRest scope rest)) (keepOf (liveOfRest scope rest))

/-- The step of a phrase at a scope, and the bodies of the sites it pushes,
numbered from `count`. `drop` reads call-free code at the scope's locals, and
`erase` refuses only `again`. A push narrows the frame to the locals the bind's
rest reads, and a join narrows the scope to the locals the bind reads. -/
def emit (accept : Accept) (pathAt : Nat → Option (Layout.Path layout)) {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target)
    (drop : PartialRenaming source local_) {erased : Ctx} (erase : PartialRenaming source erased)
    (count : Nat) {judgment : Judgment} (phrase : Phrase source judgment) :
    Option (Code target .sfin (outcome state result layout) × Sites state result layout context) :=
  match answer accept scope drop phrase with
  | some step => some (step, [])
  | none =>
      match phrase with
      | .force thunk =>
          (callArgument accept scope drop (.force thunk)).map
            fun argument => (tailStep scope argument, [])
      | @Phrase.bind _ first _ _ _ start rest =>
          match callArgument accept scope drop start with
          | some argument =>
              if same : first = result then
                match pathAt count with
                | some path =>
                    if captured : path.captures = (narrowToRest scope rest).captures then
                      (emit accept pathAt ((narrowToRest scope rest).cons first)
                        (PartialRenaming.lift (findVar _ (narrowToRest scope rest).sourceMap))
                        (PartialRenaming.lift erase) (count + 1) rest).map fun (restStep, sites) =>
                          (pushNarrowStep scope argument (keptOf (liveOfRest scope rest))
                              (keepOf (liveOfRest scope rest)) path captured,
                            ⟨(narrowToRest scope rest).captures,
                              same ▸ restStep.subst
                                (Substitution.lift (narrowToRest scope rest).restore)⟩ ::
                              sites)
                    else none
                | none => none
              else none
          | none =>
              match renameOption start drop with
              | some code =>
                  if accept.code code then
                    (emit accept pathAt (scope.cons first) (PartialRenaming.lift drop)
                      (PartialRenaming.lift erase) count rest).map
                      fun (restStep, sites) => (bindStep scope code restStep, sites)
                  else none
              | none =>
                  if same : first = result then
                    if renameOption start erase = none then
                      match pathAt count with
                      | some path =>
                          if captured : path.captures = (narrowTo scope (.bind start rest)).captures then
                            match emit accept pathAt (narrowTo scope (.bind start rest)).over
                                (findVar _ (narrowTo scope (.bind start rest)).sourceMap) erase
                                (count + 1) start with
                            | some (startStep, startSites) =>
                                (emit accept pathAt ((narrowTo scope (.bind start rest)).cons first)
                                  (PartialRenaming.lift
                                    (findVar _ (narrowTo scope (.bind start rest)).sourceMap))
                                  (PartialRenaming.lift erase) (count + 1 + startSites.length)
                                  rest).map fun (restStep, restSites) =>
                                    ((joinStep (narrowTo scope (.bind start rest)) path captured
                                        startStep).rename (scope.embed (keptOf (liveOf scope (.bind start rest)))
                                    (keepOf (liveOf scope (.bind start rest)))),
                                      ⟨(narrowTo scope (.bind start rest)).captures,
                                        same ▸ restStep.subst (Substitution.lift
                                          (narrowTo scope (.bind start rest)).restore)⟩ ::
                                        (startSites ++ restSites))
                            | none => none
                          else none
                      | none => none
                    else none
                  else none
      | @Phrase.sumCases _ left right _ _ scrutinee first second =>
          match renameOption scrutinee drop with
          | some dropped =>
              if accept.val dropped then
                match emit accept pathAt (scope.cons left) (PartialRenaming.lift drop)
                    (PartialRenaming.lift erase) count first with
                | some (firstStep, firstSites) =>
                    match emit accept pathAt (scope.cons right) (PartialRenaming.lift drop)
                        (PartialRenaming.lift erase) (count + firstSites.length) second with
                    | some (secondStep, secondSites) =>
                        some (.sumCases (dropped.rename scope.targetMap) firstStep secondStep,
                          firstSites ++ secondSites)
                    | none => none
                | none => none
              else none
          | none => none
      | _ => none

/-- The locals each push of a phrase captures, in order, read as `emit` reads
the phrase. -/
def sitesOf (accept : Accept) {local_ source target : Ctx}
    (scope : Scope state result (.leaf []) context local_ source target)
    (drop : PartialRenaming source local_) {judgment : Judgment} (phrase : Phrase source judgment) :
    List Ctx :=
  match answer accept scope drop phrase with
  | some _ => []
  | none =>
      match phrase with
      | @Phrase.bind _ first _ _ _ start rest =>
          match callArgument accept scope drop start with
          | some _ =>
              (narrowToRest scope rest).captures ::
                sitesOf accept ((narrowToRest scope rest).cons first)
                  (PartialRenaming.lift (findVar _ (narrowToRest scope rest).sourceMap)) rest
          | none =>
              match renameOption start drop with
              | some _ => sitesOf accept (scope.cons first) (PartialRenaming.lift drop) rest
              | none =>
                  (narrowTo scope (.bind start rest)).captures ::
                    (sitesOf accept (narrowTo scope (.bind start rest)).over
                        (findVar _ (narrowTo scope (.bind start rest)).sourceMap) start ++
                      sitesOf accept ((narrowTo scope (.bind start rest)).cons first)
                        (PartialRenaming.lift (findVar _ (narrowTo scope (.bind start rest)).sourceMap))
                        rest)
      | @Phrase.sumCases _ left right _ _ _ first second =>
          sitesOf accept (scope.cons left) (PartialRenaming.lift drop) first ++
            sitesOf accept (scope.cons right) (PartialRenaming.lift drop) second
      | _ => []

/-- The site at a step that answers. -/
def unreached (captures : Ctx) : Site state result layout context captures :=
  .lift (.ret (.inr (.var .head)))

/-- The body of the site a comb's path names, read from the emitted sites. -/
def lookup : (captures : List Ctx) → Sites state result layout context →
    (path : Layout.Path (comb captures)) → Site state result layout context path.captures
  | [captures], site :: _, .here =>
      if same : captures = site.1 then same ▸ site.2 else unreached captures
  | captures :: _ :: _, site :: _, .left .here =>
      if same : captures = site.1 then same ▸ site.2 else unreached captures
  | _ :: next :: rest, _ :: sites, .right path => lookup (next :: rest) sites path
  | _, _, path => unreached path.captures

/-- The locals of a body's sites, in order. -/
def bodySites (accept : Accept) {state result : Ty} {context : Ctx}
    (body : Code (state :: again state result :: context) .sfin result) : List Ctx :=
  sitesOf accept (Scope.root (layout := .leaf [])) Meaning.Safe.FixScope.dropSecond body

end Emit

/-- A compiled body: its layout, the step's code at a called state, and the
site bodies. -/
structure Compiled (state result : Ty) (context : Ctx) where
  layout : Layout
  entry : Code (state :: stack layout :: context) .sfin (outcome state result layout)
  bodies : Bodies state result layout context

/-- The translation of a `fix` body, or a refusal. -/
def compile (accept : Accept) {state result : Ty} {context : Ctx}
    (body : Code (state :: again state result :: context) .sfin result) :
    Option (Compiled state result context) :=
  match emit accept (pathAt (bodySites accept body))
      (Scope.root (layout := comb (bodySites accept body)))
      Meaning.Safe.FixScope.dropSecond Meaning.Safe.FixScope.dropSecond 0 body with
  | some (entry, sites) =>
      some ⟨comb (bodySites accept body), entry, lookup (bodySites accept body) sites⟩
  | none => none

/-! ### Soundness -/

section Sound

variable {accept : Accept} {state result : Ty} {layout : Layout} {context : Ctx}
  {local_ source target : Ctx}

/-- Site bodies agree with emitted ones, numbered from `count`. -/
def Agrees (bodies : Bodies state result layout context)
    (pathFor : Nat → Option (Layout.Path layout)) (count : Nat)
    (sites : Sites state result layout context) : Prop :=
  ∀ (index : Nat) (site : Σ captures : Ctx, Site state result layout context captures),
    sites[index]? = some site → ∀ path, pathFor (count + index) = some path →
      ∀ captured : path.captures = site.1, bodies path = captured.symm ▸ site.2

variable {bodies : Bodies state result layout context} {pathFor : Nat → Option (Layout.Path layout)}

theorem Agrees.head {count : Nat} {site : Σ captures : Ctx, Site state result layout context captures}
    {sites : Sites state result layout context} (agrees : Agrees bodies pathFor count (site :: sites))
    {path : Layout.Path layout} (found : pathFor count = some path)
    (captured : path.captures = site.1) : bodies path = captured.symm ▸ site.2 :=
  agrees 0 site rfl path found captured

theorem Agrees.tail {count : Nat} {site : Σ captures : Ctx, Site state result layout context captures}
    {sites : Sites state result layout context} (agrees : Agrees bodies pathFor count (site :: sites)) :
    Agrees bodies pathFor (count + 1) sites := by
  intro index entry found path at_ captured
  refine agrees (index + 1) entry found path ?_ captured
  rw [show count + (index + 1) = count + 1 + index by omega]
  exact at_

theorem Agrees.left {count : Nat} {first second : Sites state result layout context}
    (agrees : Agrees bodies pathFor count (first ++ second)) : Agrees bodies pathFor count first := by
  intro index entry found path at_ captured
  refine agrees index entry ?_ path at_ captured
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

theorem Agrees.right {count : Nat} {first second : Sites state result layout context}
    (agrees : Agrees bodies pathFor count (first ++ second)) :
    Agrees bodies pathFor (count + first.length) second := by
  intro index entry found path at_ captured
  refine agrees (first.length + index) entry ?_ path ?_ captured
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact found
  · rw [← Nat.add_assoc]
    exact at_

theorem answer_translates {scope : Scope state result layout context local_ source target}
    {drop : PartialRenaming source local_} (inverse : Inverse drop scope.sourceMap)
    {judgment : Judgment} (phrase : Phrase source judgment)
    {step : Code target .sfin (outcome state result layout)}
    (found : answer accept scope drop phrase = some step) :
    ∃ same : judgment = .code .sfin result, Translates bodies scope (along same phrase) step := by
  unfold answer at found
  split at found
  next same =>
    subst same
    split at found
    next code dropped =>
      split at found
      next accepted =>
        cases found
        have back := rename_of_renameOption phrase drop scope.sourceMap inverse dropped
        subst back
        exact ⟨rfl, Translates.answer code (accept.code_safe code accepted)⟩
      next => cases found
    next => cases found
  next => cases found

theorem callOf_translates {scope : Scope state result layout context local_ source target}
    {drop : PartialRenaming source local_} (inverse : Inverse drop scope.sourceMap)
    {argumentTy : Ty} {grade : Grade} {ty : Ty}
    (boundVar : Var source (.arrow argumentTy (.thunk grade ty))) (argument : Val source argumentTy)
    {dropped : Val local_ state} (found : callOf accept scope drop boundVar argument = some dropped) :
    accept.val dropped = true ∧
      ∃ same : Judgment.code grade ty = .code .sfin result,
        along same (Phrase.force (.app (.var boundVar) argument)) =
          Phrase.force (.app (.var scope.againVar) (dropped.rename scope.sourceMap)) := by
  unfold callOf at found
  split at found
  next same =>
    obtain ⟨argumentSame, thunkSame⟩ := Ty.arrow.inj same
    obtain ⟨gradeSame, resultSame⟩ := Ty.thunk.inj thunkSame
    have argumentSame := argumentSame.symm
    have resultSame := resultSame.symm
    subst argumentSame gradeSame resultSame
    split at found
    next called =>
      have called : boundVar = scope.againVar := called
      subst called
      split at found
      next value renamed =>
        split at found
        next accepted =>
          cases found
          refine ⟨accepted, rfl, ?_⟩
          rw [rename_of_renameOption argument drop scope.sourceMap inverse renamed]
        next => cases found
      next => cases found
    next => cases found
  next => cases found

theorem callArgument_translates {scope : Scope state result layout context local_ source target}
    {drop : PartialRenaming source local_} (inverse : Inverse drop scope.sourceMap)
    {judgment : Judgment} (phrase : Phrase source judgment) {dropped : Val local_ state}
    (found : callArgument accept scope drop phrase = some dropped) :
    accept.val dropped = true ∧
      ∃ same : judgment = .code .sfin result,
        along same phrase =
          Phrase.force (.app (.var scope.againVar) (dropped.rename scope.sourceMap)) := by
  cases phrase with
  | force thunk =>
      cases thunk with
      | app function argument =>
          cases function with
          | var boundVar => exact callOf_translates inverse boundVar argument found
          | _ => cases found
      | _ => cases found
  | _ => cases found

theorem emit_translates : (size : Nat) →
    ∀ {local_ source target : Ctx} (scope : Scope state result layout context local_ source target)
      (drop : PartialRenaming source local_), Inverse drop scope.sourceMap →
      ∀ {erased : Ctx} (erase : PartialRenaming source erased), Erases erase scope.againVar →
      ∀ (count : Nat) {judgment : Judgment} (phrase : Phrase source judgment), phrase.size ≤ size →
        ∀ {step : Code target .sfin (outcome state result layout)}
          {sites : Sites state result layout context},
          emit accept pathFor scope drop erase count phrase = some (step, sites) →
            Agrees bodies pathFor count sites →
              ∃ same : judgment = .code .sfin result, Translates bodies scope (along same phrase) step
  | 0, _, _, _, _, _, _, _, _, _, _, _, phrase, small, _, _, _, _ => by
      cases phrase <;> simp [Phrase.size] at small
  | size + 1, _, _, _, scope, drop, inverse, _, erase, erases, count, _, phrase, small, step, sites,
      found, agrees => by
      unfold emit at found
      cases answered : answer accept scope drop phrase with
      | some answeredStep =>
          simp only [answered, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          exact answer_translates inverse phrase answered
      | none =>
          simp only [answered] at found
          cases phrase with
          | @force _ grade ty thunk =>
              cases called : callArgument accept scope drop (Phrase.force thunk) with
              | none => simp [called] at found
              | some argument =>
                  simp only [called, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
                  obtain ⟨rfl, rfl⟩ := found
                  obtain ⟨accepted, same, shaped⟩ := callArgument_translates inverse _ called
                  refine ⟨same, ?_⟩
                  rw [shaped]
                  exact Translates.tail argument (accept.val_safe argument accepted)
          | @bind _ first ty left right start rest =>
              simp only [Phrase.size] at small
              cases called : callArgument accept scope drop start with
              | some argument =>
                  simp only [called] at found
                  obtain ⟨accepted, startSame, shaped⟩ := callArgument_translates inverse _ called
                  obtain ⟨leftSame, firstSame⟩ := Judgment.code.inj startSame
                  subst leftSame
                  have resultSame := firstSame.symm
                  subst resultSame
                  have shaped : start = _ := shaped
                  split at found
                  next =>
                    have narrowErases : Erases erase (narrowToRest scope rest).againVar :=
                      (narrow_againVar scope _ _).symm ▸ erases
                    cases located : pathFor count with
                    | none => simp [located] at found
                    | some path =>
                        simp only [located] at found
                        split at found
                        next captured =>
                          cases restFound : emit accept pathFor
                              ((narrowToRest scope rest).cons result)
                              (PartialRenaming.lift
                                (findVar _ (narrowToRest scope rest).sourceMap))
                              (PartialRenaming.lift erase) (count + 1) rest with
                          | none => simp [restFound] at found
                          | some pair =>
                              obtain ⟨restStep, restSites⟩ := pair
                              simp only [restFound, Option.map_some, Option.some.injEq,
                                Prod.mk.injEq] at found
                              obtain ⟨rfl, rfl⟩ := found
                              obtain ⟨restSame, restTranslates⟩ :=
                                emit_translates size _ _ (Inverse.lift (findVar_inverse _ _)) _
                                  (Erases.lift narrowErases) (count + 1) rest (by omega) restFound agrees.tail
                              obtain ⟨rightSame, tySame⟩ := Judgment.code.inj restSame
                              subst rightSame
                              have tySame := tySame.symm
                              subst tySame
                              exact ⟨rfl, (congrArg (fun (start : Code _ .sfin result) =>
                                Translates bodies scope (Phrase.bind start rest) _) shaped).mpr
                                (Translates.pushNarrow argument (accept.val_safe argument accepted)
                                  (keptOf (liveOfRest scope rest)) (keepOf (liveOfRest scope rest))
                                  path captured restTranslates (agrees.head located captured))⟩
                        next => cases found
                  next unequal => exact absurd rfl unequal
              | none =>
                  simp only [called] at found
                  cases renamed : renameOption start drop with
                  | none =>
                      simp only [renamed] at found
                      split at found
                      next =>
                        split at found
                        next refused =>
                          have narrowErases :
                              Erases erase (narrowTo scope (Phrase.bind start rest)).againVar :=
                            (narrow_againVar scope _ _).symm ▸ erases
                          cases located : pathFor count with
                          | none => simp [located] at found
                          | some path =>
                              simp only [located] at found
                              split at found
                              next captured =>
                                cases startFound : emit accept pathFor
                                    (narrowTo scope (Phrase.bind start rest)).over
                                    (findVar _ (narrowTo scope (Phrase.bind start rest)).sourceMap) erase
                                    (count + 1) start with
                                | none => simp [startFound] at found
                                | some startPair =>
                                    obtain ⟨startStep, startSites⟩ := startPair
                                    simp only [startFound] at found
                                    cases restFound : emit accept pathFor
                                        ((narrowTo scope (Phrase.bind start rest)).cons first)
                                        (PartialRenaming.lift
                                          (findVar _ (narrowTo scope (Phrase.bind start rest)).sourceMap))
                                        (PartialRenaming.lift erase) (count + 1 + startSites.length)
                                        rest with
                                    | none => simp [restFound] at found
                                    | some restPair =>
                                        obtain ⟨restStep, restSites⟩ := restPair
                                        simp only [restFound, Option.map_some, Option.some.injEq,
                                          Prod.mk.injEq] at found
                                        obtain ⟨rfl, rfl⟩ := found
                                        obtain ⟨startSame, startTranslates⟩ :=
                                          emit_translates size
                                            (narrowTo scope (Phrase.bind start rest)).over _
                                            (findVar_inverse _ _) _ narrowErases (count + 1) start (by omega) startFound
                                            agrees.tail.left
                                        obtain ⟨restSame, restTranslates⟩ :=
                                          emit_translates size _ _ (Inverse.lift (findVar_inverse _ _)) _
                                            (Erases.lift narrowErases) (count + 1 + startSites.length) rest
                                            (by omega) restFound agrees.tail.right
                                        obtain ⟨leftSame, firstSame⟩ := Judgment.code.inj startSame
                                        subst leftSame
                                        have resultSame := firstSame.symm
                                        subst resultSame
                                        obtain ⟨rightSame, tySame⟩ := Judgment.code.inj restSame
                                        subst rightSame
                                        have tySame := tySame.symm
                                        subst tySame
                                        exact ⟨rfl, Translates.narrow _ _ (Translates.join path captured
                                          (calls_of_erased narrowErases refused) startTranslates
                                          restTranslates (agrees.head located captured))⟩
                              next => cases found
                        next => cases found
                      next => cases found
                  | some code =>
                      simp only [renamed] at found
                      split at found
                      next accepted =>
                        cases restFound : emit accept pathFor (scope.cons first)
                            (PartialRenaming.lift drop) (PartialRenaming.lift erase) count rest with
                        | none => simp [restFound] at found
                        | some pair =>
                            obtain ⟨restStep, restSites⟩ := pair
                            simp only [restFound, Option.map_some, Option.some.injEq,
                              Prod.mk.injEq] at found
                            obtain ⟨rfl, rfl⟩ := found
                            obtain ⟨restSame, restTranslates⟩ :=
                              emit_translates size (scope.cons first) (PartialRenaming.lift drop)
                                inverse.lift _ erases.lift count rest (by omega) restFound agrees
                            obtain ⟨rightSame, tySame⟩ := Judgment.code.inj restSame
                            subst rightSame
                            have tySame := tySame.symm
                            subst tySame
                            have back := rename_of_renameOption start drop scope.sourceMap inverse
                              renamed
                            subst back
                            cases left with
                            | prob =>
                                exact ⟨rfl, Translates.bindProb code (accept.code_safe code accepted)
                                  restTranslates⟩
                            | sfin =>
                                exact ⟨rfl, Translates.bindSfin code (accept.code_safe code accepted)
                                  restTranslates⟩
                      next => cases found
          | @sumCases _ left right ty grade scrutinee first second =>
              simp only [Phrase.size] at small
              cases renamed : renameOption scrutinee drop with
              | none => simp [renamed] at found
              | some dropped =>
                  simp only [renamed] at found
                  split at found
                  next accepted =>
                    cases firstFound : emit accept pathFor (scope.cons left)
                        (PartialRenaming.lift drop) (PartialRenaming.lift erase) count first with
                    | none => simp [firstFound] at found
                    | some firstPair =>
                        obtain ⟨firstStep, firstSites⟩ := firstPair
                        simp only [firstFound] at found
                        cases secondFound : emit accept pathFor (scope.cons right)
                            (PartialRenaming.lift drop) (PartialRenaming.lift erase)
                            (count + firstSites.length) second with
                        | none => simp [secondFound] at found
                        | some secondPair =>
                            obtain ⟨secondStep, secondSites⟩ := secondPair
                            simp only [secondFound, Option.some.injEq, Prod.mk.injEq] at found
                            obtain ⟨rfl, rfl⟩ := found
                            obtain ⟨firstSame, firstTranslates⟩ :=
                              emit_translates size (scope.cons left) (PartialRenaming.lift drop)
                                inverse.lift _ erases.lift count first (by omega) firstFound agrees.left
                            obtain ⟨secondSame, secondTranslates⟩ :=
                              emit_translates size (scope.cons right) (PartialRenaming.lift drop)
                                inverse.lift _ erases.lift (count + firstSites.length) second (by omega)
                                secondFound agrees.right
                            obtain ⟨gradeSame, tySame⟩ := Judgment.code.inj firstSame
                            subst gradeSame
                            have tySame := tySame.symm
                            subst tySame
                            have back := rename_of_renameOption scrutinee drop scope.sourceMap
                              inverse renamed
                            subst back
                            exact ⟨rfl, Translates.cases dropped (accept.val_safe dropped accepted)
                              firstTranslates secondTranslates⟩
                  next => cases found
          | _ => cases found

theorem lookup_agrees : (captures : List Ctx) → (sites : Sites state result layout context) →
    ∀ (index : Nat) (site : Σ captures : Ctx, Site state result layout context captures),
      sites[index]? = some site → ∀ (path : Layout.Path (comb captures)),
        pathAt captures index = some path → ∀ captured : path.captures = site.1,
          lookup captures sites path = captured.symm ▸ site.2
  | [], _, _, _, _, _, located, _ => by cases located
  | [captures], sites, index, site, found, path, located, captured => by
      cases index with
      | succ _ => cases located
      | zero =>
          cases located
          cases sites with
          | nil => cases found
          | cons entry _ =>
              cases found
              obtain ⟨entryCaptures, body⟩ := site
              change captures = entryCaptures at captured
              subst captured
              exact dite_eq_left rfl
  | captures :: next :: rest, sites, index, site, found, path, located, captured => by
      cases index with
      | zero =>
          cases located
          cases sites with
          | nil => cases found
          | cons entry _ =>
              cases found
              obtain ⟨entryCaptures, body⟩ := site
              change captures = entryCaptures at captured
              subst captured
              exact dite_eq_left rfl
      | succ index =>
          simp only [pathAt, Option.map_eq_some_iff] at located
          obtain ⟨inner, innerLocated, rfl⟩ := located
          cases sites with
          | nil => cases found
          | cons _ sites =>
              exact lookup_agrees (next :: rest) sites index site (by simpa using found) inner
                innerLocated captured

theorem rootErases :
    Erases (Meaning.Safe.FixScope.dropSecond (first := state) (second := again state result)
        (context := context))
      (Scope.root (state := state) (result := result) (layout := layout)
        (context := context)).againVar := by
  intro ty boundVar refused
  cases boundVar with
  | head => cases refused
  | tail boundVar =>
      cases boundVar with
      | head => exact ⟨rfl, rfl⟩
      | tail _ => cases refused

theorem rootInverse :
    Inverse (Meaning.Safe.FixScope.dropSecond (first := state) (second := again state result)
        (context := context))
      (Scope.root (state := state) (result := result) (layout := layout)
        (context := context)).sourceMap := by
  intro ty boundVar image found
  cases boundVar with
  | head => cases found; rfl
  | tail boundVar =>
      cases boundVar with
      | head => cases found
      | tail outer => cases found; rfl

/-- A compiled body translates to its step, against its site bodies. -/
@[trust_claim] theorem compile_translates
    {body : Code (state :: again state result :: context) .sfin result}
    {compiled : Compiled state result context} (found : compile accept body = some compiled) :
    Translates compiled.bodies Scope.root body compiled.entry := by
  unfold compile at found
  split at found
  next entry sites emitted =>
    cases found
    obtain ⟨_, translates⟩ := emit_translates _ Scope.root _ rootInverse _ rootErases 0 body
      (Nat.le_refl _)
      emitted (fun index site present path located captured =>
        lookup_agrees _ sites index site present path (by simpa using located) captured)
    exact translates
  next => cases found

end Sound

end RePPL.Ch.Cps.Compile
