module

public import RePPL.Ch.Defun.Records
public import RePPL.Ch.Meaning.Safe
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Surface.Derived.Retry
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A `fix` body as a state loop over an explicit stack

A `fix` whose body calls `again` outside tail position runs as a state loop
whose state is a control and a stack of frames. The control is a call at a
state or a returned result. A frame is the rest of the body after one call
site, defunctionalized: a tag that names the site, with a tuple of the locals
the site captures. The program context is never captured, because the loop
reads it at every step.

`Translates` relates a body to the step it becomes, against a fixed frame
layout (`Defun.Records.Layout`) and fixed site bodies, one per frame. A body is
built from call-free code, which it reads through a renaming that skips
`again`, tail calls, calls bound into the rest of the body, code that calls
`again` bound into the rest of the body at the body's result type, binds of
call-free code, and case splits on call-free values. Its translation:

- answers the result of call-free code as a returned control on the same
  stack;
- turns a tail call into a call control on the same stack;
- turns a bound call into a call control on a stack with the site's frame
  pushed, the frame holding the site's captured locals; the rest of the body
  is that site's body, read back from the frame (`restore`);
- turns bound code that calls `again` into the frame of the rest pushed once,
  then that code's translation over the pushed stack (`Scope.over`), so the
  rest is one site body however many ways the code returns;
- keeps binds and case splits, whose binders join the captured locals;
- reads code at a narrower scope that keeps only some of the locals
  (`Scope.narrow`), its step renamed back (`Scope.embed`), so a frame pushed
  there captures only those.

Each call-free piece is safe everywhere, the restriction under which the
translation keeps the body's least law.

The step of the loop (`step`) cases on the control. A call runs the body's
translation at the called state. A result on an empty stack answers. A result
on a frame runs that frame's site body at the result.
-/

namespace RePPL.Ch.Cps.Translate

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Defun.Records (tuple Layout)
open RePPL.Ch.Meaning (Safe)

/-- The frame type of a layout: a sum over its sites of their captured
locals. -/
@[reducible] def frame : Layout → Ty
  | .leaf captures => tuple captures
  | .node left right => .sum (frame left) (frame right)

/-- A stack of frames. -/
@[reducible] def stack (layout : Layout) : Ty := .list (frame layout)

/-- The loop's state: a call at a state or a returned result, and the stack. -/
@[reducible] def machine (state result : Ty) (layout : Layout) : Ty :=
  .product (.sum state result) (stack layout)

/-- One step's outcome: the next state of the loop, or its answer. -/
@[reducible] def outcome (state result : Ty) (layout : Layout) : Ty :=
  .sum (machine state result layout) result

/-- The type of the recursion a `fix` body binds. -/
@[reducible] def again (state result : Ty) : Ty := .arrow state (.thunk .sfin result)

/-- A site's frame from its captured locals. -/
def inject {context : Ctx} : {layout : Layout} → (path : Layout.Path layout) →
    Val context (tuple path.captures) → Val context (frame layout)
  | .leaf _, .here, captured => captured
  | .node _ _, .left path, captured => .inl (inject path captured)
  | .node _ _, .right path, captured => .inr (inject path captured)

/-- The context a site body reads: the result of the call, the site's captured
locals as a tuple, the rest of the stack, and the program context. -/
@[reducible] def siteContext (_state result : Ty) (layout : Layout) (captures : Ctx)
    (context : Ctx) : Ctx :=
  result :: tuple captures :: stack layout :: context

/-- The site bodies of a layout: each frame's rest of the body, read at the
result of its call. -/
abbrev Bodies (state result : Ty) (layout : Layout) (context : Ctx) :=
  (path : Layout.Path layout) →
    Code (siteContext state result layout path.captures context) .sfin
      (outcome state result layout)

/-- Read the captured locals beneath one more binder: the new local is the
tuple's first entry, and the rest are read from its second. -/
def restoreCons {source : Ctx} {bound : Ty} {captures : Ctx} {after : Ctx}
    (restore : Substitution source (tuple captures :: after)) :
    Substitution (bound :: source) (tuple (bound :: captures) :: after) :=
  Substitution.push
    (Substitution.comp restore
      (Substitution.replaceHead (.projectSecond (.var .head))))
    (.projectFirst (.var .head))

/-- The parameters a translation reads at one point of a body: how call-free
code reaches each side, where `again` and the stack sit, the captured locals,
and how a site body reads them back. -/
structure Scope (state result : Ty) (layout : Layout) (context : Ctx)
    (local_ source target : Ctx) where
  sourceMap : Renaming local_ source
  targetMap : Renaming local_ target
  againVar : Var source (again state result)
  stackVar : Var target (stack layout)
  outer : Renaming context local_
  captures : Ctx
  capture : Val target (tuple captures)
  restore : Substitution target (tuple captures :: stack layout :: context)

namespace Scope

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- At the root, the state is the tuple's one entry, and the stack and the
program context are read as themselves. -/
def rootRestore :
    Substitution (state :: stack layout :: context) (tuple [state] :: stack layout :: context) :=
  Substitution.push (Substitution.ofRenaming (Renaming.weaken _)) (.projectFirst (.var .head))

/-- The scope at a body's root: the state and the program context are its
locals, `again` sits beneath the state in the source and the stack in the
target, and the state is the one captured local. -/
def root : Scope state result layout context (state :: context)
    (state :: again state result :: context) (state :: stack layout :: context) where
  sourceMap := Renaming.lift (Renaming.weaken _)
  targetMap := Renaming.lift (Renaming.weaken _)
  againVar := .tail .head
  stackVar := .tail .head
  outer := Renaming.weaken state
  captures := [state]
  capture := .pair (.var .head) .unit
  restore := rootRestore

/-- The scope beneath one binder, whose local joins the captured ones. -/
def cons {local_ source target : Ctx} (scope : Scope state result layout context local_ source target)
    (bound : Ty) :
    Scope state result layout context (bound :: local_) (bound :: source) (bound :: target) where
  sourceMap := Renaming.lift scope.sourceMap
  targetMap := Renaming.lift scope.targetMap
  againVar := .tail scope.againVar
  stackVar := .tail scope.stackVar
  outer := fun boundVar => .tail (scope.outer boundVar)
  captures := bound :: scope.captures
  capture := .pair (.var .head) (scope.capture.weaken bound)
  restore := restoreCons scope.restore

/-- The scope over a pushed stack: the stack is a new binder of the target,
read nowhere else, and the locals and their capture are unchanged. A site body
reads the pushed stack back as the stack beneath its own frame. -/
def over {local_ source target : Ctx} (scope : Scope state result layout context local_ source target) :
    Scope state result layout context local_ source (stack layout :: target) where
  sourceMap := scope.sourceMap
  targetMap := fun boundVar => .tail (scope.targetMap boundVar)
  againVar := scope.againVar
  stackVar := .head
  outer := scope.outer
  captures := scope.captures
  capture := scope.capture.weaken (stack layout)
  restore := Substitution.push scope.restore (.var (.tail .head))

/-- A phrase that names `again`: every partial renaming that drops `again`
refuses it. -/
def Calls {local_ source target : Ctx} (scope : Scope state result layout context local_ source target)
    {judgment : Judgment} (phrase : Phrase source judgment) : Prop :=
  ∀ {erased : Ctx} (drop : PartialRenaming source erased), drop scope.againVar = none →
    PartialRenaming.renameOption phrase drop = none

/-- The scope with no locals but the program context: the stack beneath it in
the target, and nothing captured. -/
def base {local_ source target : Ctx} (scope : Scope state result layout context local_ source target) :
    Scope state result layout context context source (stack layout :: context) where
  sourceMap := fun boundVar => scope.sourceMap (scope.outer boundVar)
  targetMap := Renaming.weaken (stack layout)
  againVar := scope.againVar
  stackVar := .head
  outer := fun boundVar => boundVar
  captures := []
  capture := .unit
  restore := Substitution.ofRenaming (Renaming.weaken _)

/-- The scope with one more local, read in the source at `sourceVar`: it is a
new binder of the target, and it joins the captured locals. -/
def keepOne {local_ source target : Ctx} {bound : Ty}
    (scope : Scope state result layout context local_ source target) (sourceVar : Var source bound) :
    Scope state result layout context (bound :: local_) source (bound :: target) where
  sourceMap := fun {_} boundVar => match boundVar with
    | .head => sourceVar
    | .tail boundVar => scope.sourceMap boundVar
  targetMap := Renaming.lift scope.targetMap
  againVar := scope.againVar
  stackVar := .tail scope.stackVar
  outer := fun boundVar => .tail (scope.outer boundVar)
  captures := bound :: scope.captures
  capture := .pair (.var .head) (scope.capture.weaken bound)
  restore := restoreCons scope.restore

/-- The scope that keeps the locals `keep` names, beside the program context. -/
def narrow {local_ source target : Ctx} (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → Renaming kept local_ →
      Scope state result layout context (kept ++ context) source (kept ++ stack layout :: context)
  | [], _ => scope.base
  | _ :: kept, keep =>
      (scope.narrow kept fun boundVar => keep (.tail boundVar)).keepOne (scope.sourceMap (keep .head))

/-- Where a narrowed scope's target sits in the scope's own: each kept local
at its target, then the stack and the program context. -/
def embed {local_ source target : Ctx} (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → Renaming kept local_ → Renaming (kept ++ stack layout :: context) target
  | [], _, _, .head => scope.stackVar
  | [], _, _, .tail boundVar => scope.targetMap (scope.outer boundVar)
  | _ :: _, keep, _, .head => scope.targetMap (keep .head)
  | _ :: kept, keep, _, .tail boundVar =>
      scope.embed kept (fun boundVar => keep (.tail boundVar)) boundVar

end Scope

/-- A body and the step code it becomes, at a scope, against fixed site
bodies. -/
inductive Translates {state result : Ty} {layout : Layout} {context : Ctx}
    (bodies : Bodies state result layout context) :
    {local_ source target : Ctx} → Scope state result layout context local_ source target →
    Code source .sfin result → Code target .sfin (outcome state result layout) → Prop
  | answer {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      (code : Code local_ .sfin result) (safe : Safe code Probability.Measure.Set.univ) :
      Translates bodies scope (code.rename scope.sourceMap)
        (.bind (code.rename scope.targetMap)
          (.lift (.ret (.inl (.pair (.inr (.var .head)) (.var (.tail scope.stackVar)))))))
  | tail {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      (argument : Val local_ state) (safe : Safe argument Probability.Measure.Set.univ) :
      Translates bodies scope (.force (.app (.var scope.againVar) (argument.rename scope.sourceMap)))
        (.lift (.ret (.inl (.pair (.inl (argument.rename scope.targetMap)) (.var scope.stackVar)))))
  | push {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      (argument : Val local_ state) (safe : Safe argument Probability.Measure.Set.univ)
      (path : Layout.Path layout)
      (captured : path.captures = scope.captures)
      {rest : Code (result :: source) .sfin result}
      {restStep : Code (result :: target) .sfin (outcome state result layout)} :
      Translates bodies (scope.cons result) rest restStep →
      bodies path = captured.symm ▸ restStep.subst (Substitution.lift scope.restore) →
      Translates bodies scope
        (.bind (.force (.app (.var scope.againVar) (argument.rename scope.sourceMap))) rest)
        (.lift (.ret (.inl (.pair (.inl (argument.rename scope.targetMap))
          (.listCons (inject path (captured.symm ▸ scope.capture)) (.var scope.stackVar))))))
  | pushNarrow {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      (argument : Val local_ state) (safe : Safe argument Probability.Measure.Set.univ)
      (kept : Ctx) (keep : Renaming kept local_)
      (path : Layout.Path layout)
      (captured : path.captures = (scope.narrow kept keep).captures)
      {rest : Code (result :: source) .sfin result}
      {restStep : Code (result :: kept ++ stack layout :: context) .sfin (outcome state result layout)} :
      Translates bodies ((scope.narrow kept keep).cons result) rest restStep →
      bodies path = captured.symm ▸ restStep.subst (Substitution.lift (scope.narrow kept keep).restore) →
      Translates bodies scope
        (.bind (.force (.app (.var scope.againVar) (argument.rename scope.sourceMap))) rest)
        (.lift (.ret (.inl (.pair (.inl (argument.rename scope.targetMap))
          (.listCons
            (inject path (captured.symm ▸ ((scope.narrow kept keep).capture.rename (scope.embed kept keep))))
            (.var scope.stackVar))))))
  | join {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      (path : Layout.Path layout) (captured : path.captures = scope.captures)
      {start : Code source .sfin result} (calls : scope.Calls start)
      {startStep : Code (stack layout :: target) .sfin (outcome state result layout)}
      {rest : Code (result :: source) .sfin result}
      {restStep : Code (result :: target) .sfin (outcome state result layout)} :
      Translates bodies scope.over start startStep →
      Translates bodies (scope.cons result) rest restStep →
      bodies path = captured.symm ▸ restStep.subst (Substitution.lift scope.restore) →
      Translates bodies scope (.bind start rest)
        (.bind (.lift (.ret (.listCons (inject path (captured.symm ▸ scope.capture))
          (.var scope.stackVar)))) startStep)
  | bindProb {local_ source target : Ctx}
      {scope : Scope state result layout context local_ source target}
      {first : Ty} (code : Code local_ .prob first) (safe : Safe code Probability.Measure.Set.univ)
      {rest : Code (first :: source) .sfin result}
      {restStep : Code (first :: target) .sfin (outcome state result layout)} :
      Translates bodies (scope.cons first) rest restStep →
      Translates bodies scope (.bind (code.rename scope.sourceMap) rest)
        (.bind (code.rename scope.targetMap) restStep)
  | bindSfin {local_ source target : Ctx}
      {scope : Scope state result layout context local_ source target}
      {first : Ty} (code : Code local_ .sfin first) (safe : Safe code Probability.Measure.Set.univ)
      {rest : Code (first :: source) .sfin result}
      {restStep : Code (first :: target) .sfin (outcome state result layout)} :
      Translates bodies (scope.cons first) rest restStep →
      Translates bodies scope (.bind (code.rename scope.sourceMap) rest)
        (.bind (code.rename scope.targetMap) restStep)
  | narrow {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      (kept : Ctx) (keep : Renaming kept local_) {phrase : Code source .sfin result}
      {step : Code (kept ++ stack layout :: context) .sfin (outcome state result layout)} :
      Translates bodies (scope.narrow kept keep) phrase step →
      Translates bodies scope phrase (step.rename (scope.embed kept keep))
  | cases {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
      {left right : Ty} (scrutinee : Val local_ (.sum left right))
      (safe : Safe scrutinee Probability.Measure.Set.univ)
      {first : Code (left :: source) .sfin result} {second : Code (right :: source) .sfin result}
      {firstStep : Code (left :: target) .sfin (outcome state result layout)}
      {secondStep : Code (right :: target) .sfin (outcome state result layout)} :
      Translates bodies (scope.cons left) first firstStep →
      Translates bodies (scope.cons right) second secondStep →
      Translates bodies scope (.sumCases (scrutinee.rename scope.sourceMap) first second)
        (.sumCases (scrutinee.rename scope.targetMap) firstStep secondStep)

/-- Run the site body a frame names: a case split down the layout, and at a
site, its code at the frame's tuple. -/
def dispatch {context : Ctx} {grade : Grade} {ty : Ty} :
    (layout : Layout) → ((path : Layout.Path layout) → Code (tuple path.captures :: context) grade ty) →
    Val context (frame layout) → Code context grade ty
  | .leaf _, site, value => (site .here).subst (Substitution.single value)
  | .node left right, site, value =>
      .sumCases value
        (dispatch left (fun path => (site (.left path)).rename (Renaming.lift (Renaming.weaken _)))
          (.var .head))
        (dispatch right (fun path => (site (.right path)).rename (Renaming.lift (Renaming.weaken _)))
          (.var .head))

/-- Run a body's translation at a called state, on the loop's stack. -/
def enter {state result : Ty} {layout : Layout} {context : Ctx} :
    Substitution (state :: stack layout :: context)
      (state :: machine state result layout :: context) :=
  Substitution.push
    (Substitution.push (Substitution.ofRenaming fun boundVar => .tail (.tail boundVar))
      (.projectSecond (.var (.tail .head))))
    (.var .head)

/-- Run a site body at a returned result, the frame's tuple and the rest of the
stack. -/
def resume {state result : Ty} {layout : Layout} {context : Ctx} (captures : Ctx) :
    Substitution (siteContext state result layout captures context)
      (tuple captures :: .product (frame layout) (stack layout) :: result ::
        machine state result layout :: context) :=
  Substitution.push
    (Substitution.push
      (Substitution.push
        (Substitution.ofRenaming fun boundVar => .tail (.tail (.tail (.tail boundVar))))
        (.projectSecond (.var (.tail .head))))
      (.var .head))
    (.var (.tail (.tail .head)))

/-- The loop's step: a call runs the body's translation at the called state; a
result answers on an empty stack and resumes the top frame's site body
otherwise. -/
def step {state result : Ty} {layout : Layout} {context : Ctx}
    (entry : Code (state :: stack layout :: context) .sfin (outcome state result layout))
    (bodies : Bodies state result layout context) :
    Code (machine state result layout :: context) .sfin (outcome state result layout) :=
  .sumCases (.projectFirst (.var .head))
    (entry.subst enter)
    (.sumCases (.listView (.projectSecond (.var (.tail .head))))
      (.lift (.ret (.inr (.var (.tail .head)))))
      (dispatch layout (fun path => (bodies path).subst (resume path.captures))
        (.projectFirst (.var .head))))

/-- The loop a `fix` becomes: from a call at its initial state on the empty
stack, run the step until it answers. -/
def loop {state result : Ty} {layout : Layout} {context : Ctx}
    (init : Val context state)
    (entry : Code (state :: stack layout :: context) .sfin (outcome state result layout))
    (bodies : Bodies state result layout context) : Code context .prob result :=
  Code.stateLoop (.pair (.inl init) .listNil) (step entry bodies)

end RePPL.Ch.Cps.Translate
