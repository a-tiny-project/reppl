import RePPL.Ag.Reflection.Semantics
import RePPL.Ag.Continuous.ADEV.Plan
import Trust.Claim

set_option autoImplicit false

/-!
# Reflective answering and its soundness

`answerPlan` folds a handler record and a policy over a Church program. At
each code occurrence it expands the node with the chosen handler, uses a
supplied contribution through the contribution's own site binding, or refuses
by name. Its premise is the remaining obligation, `Need`.
`reflective_answer_sound` is the paper's Theorem 4.1: when every supplied
contribution is sound and `Need` is discharged, the reconstructed exhibit
realizes a witness of the requested form at the program's family kernel.

The fold carries fuel. A recognized recursive body's children are renamed out
of the body, so they are not its syntactic subterms, and fuel keeps the fold a
structural recursion that `Need` reduces through. The fold is sound at every
fuel. `fold_fuel_sufficient` shows that the program's size plus one is enough
fuel, so exhausted fuel never shows in a reduced `Need`.
-/

namespace RePPL.Ag.Reflection

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open RePPL.Ag.Continuous.ADEV (MissingRule missing)

/-- The rule a fold would need to go on once its fuel is spent. Enough fuel
never spends it, so a reduced `Need` never names it. -/
@[trust_claim] def fuelExhaustedRule : String := "fold fuel exhausted"

variable {context : Ctx} {grade : Grade} {ty : Ty} {nodes : NodeSemantics}

/-- A recognized body's children are smaller than its recursion. -/
@[trust_claim] theorem Recognized.child_size_lt {context' : Ctx} {grade' : Grade} {ty' : Ty}
    {body : Code (.thunk grade' ty' :: context') grade' ty'} (recognized : Recognized body)
    (child : recognized.Child) : child.val.code.size < (Phrase.recur body).size := by
  obtain ⟨child, member⟩ := child
  cases recognized with
  | loop attempt =>
      simp only [Recognized.children, List.mem_singleton] at member
      subst member
      change attempt.size < (Code.loop attempt).size
      rw [Code.loop_size]
      omega

section Fold

variable (handlers : Handlers nodes) (policy : AnswerPolicy handlers)
  {program : Code context grade ty}
  (family : ContributionFamily (CutSite policy.cut program) siteCarrier (SiteBinding nodes))

/-- A plan for every code occurrence of the program. The fold passes one of
these to each step for the children. -/
@[trust_claim] abbrev OccurrencePlan (program : Code context grade ty) : Type 1 :=
  {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → (code : Code context' grade' ty') →
    Occurrence program code → NodePlan nodes code

/-- Expand a node with the policy's handler, planning its children by
`recurse`. A recursive body goes to the recursion handler when it is
recognized, and to the unrecognized handler otherwise. -/
@[trust_claim] def expandPlan (recurse : OccurrencePlan (nodes := nodes) program) :
    {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → (code : Code context' grade' ty') →
      Occurrence program code → NodePlan nodes code
  | _, _, _, .ret value, _ => handlers.ret (policy.choose (.ret value)) value
  | _, _, _, .realFn function argument, _ =>
      handlers.realFn (policy.choose (.realFn function argument)) function argument
  | _, _, _, .prim primitive arguments, _ =>
      handlers.prim (policy.choose (.prim primitive arguments)) primitive arguments
  | _, _, _, .lift inner, occurrence =>
      handlers.lift (policy.choose (.lift inner)) (recurse inner occurrence.lift)
  | _, _, _, .bind source continuation, occurrence =>
      handlers.bind (policy.choose (.bind source continuation))
        (recurse source occurrence.bindSource) (recurse continuation occurrence.bindContinuation)
  | _, _, _, .score weight, _ => handlers.score (policy.choose (.score weight)) weight
  | _, _, _, .normalize inner, occurrence =>
      handlers.normalize (policy.choose (.normalize inner)) (recurse inner occurrence.normalize)
  | _, _, _, .sumCases scrutinee first second, occurrence =>
      handlers.sumCases (policy.choose (.sumCases scrutinee first second)) scrutinee
        (recurse first occurrence.sumFirst) (recurse second occurrence.sumSecond)
  | _, _, _, .superpose countable branch, occurrence =>
      handlers.superpose (policy.choose (.superpose countable branch)) countable
        (recurse branch occurrence.superpose)
  | _, _, _, .mem keyed branch, occurrence =>
      handlers.mem (policy.choose (.mem keyed branch)) keyed (recurse branch occurrence.mem)
  | _, _, _, .vmap values branch, occurrence =>
      handlers.vmap (policy.choose (.vmap values branch)) values (recurse branch occurrence.vmap)
  | _, _, _, .force thunk, _ => handlers.force (policy.choose (.force thunk)) thunk
  | _, _, _, .recur body, occurrence =>
      match recognize? body with
      | some recognized =>
          handlers.recur (policy.choose (.recur body)) recognized fun child =>
            recurse child.val.code (occurrence.recurChild recognized child)
      | none => handlers.unrecognized (policy.choose (.recur body)) body

/-- A supplied contribution at a site: its adapter's condition enters `Need`,
and its node is the adapter's reading of the artifact's exhibit. -/
@[trust_claim] def suppliedPlan (site : CutSite policy.cut program)
    (supply : (family.spec site).Artifact × SiteBinding nodes site (family.spec site))
    (demand : nodes.Demand site.environment site.result) :
    Refinement.{1, 1} (nodes.Node site.environment site.result site.subterm demand) :=
  Refinement.dependent (PLift (supply.2.adapter.Condition demand)) fun _ =>
    Refinement.solved (supply.2.adapter.node demand ((family.spec site).read supply.1))

/-- A selected site with nothing supplied refuses by naming the site. -/
@[trust_claim] def missingContribution {Result : Type} (site : CutSite policy.cut program) :
    Refinement.{1, 1} Result where
  Premise := MissingContribution site
  reconstruct := fun absent => nomatch absent

/-- The fold's step at a node under a cut mode. An expanded node runs its
handler. An offered cut uses a supplied contribution and otherwise expands. A
selected cut uses a supplied contribution and otherwise refuses. -/
@[trust_claim] def modePlan (recurse : OccurrencePlan (nodes := nodes) program) {context' : Ctx}
    {grade' : Grade} {ty' : Ty} (code : Code context' grade' ty')
    (occurrence : Occurrence program code) (environment : FirstOrderContext context')
    (result : FirstOrder ty') (demand : nodes.Demand environment result) :
    (mode : CutMode) → policy.cut code = mode →
      Refinement.{1, 1} (nodes.Node environment result code demand)
  | .expand, _ => expandPlan handlers policy recurse code occurrence environment result demand
  | .offer, offered =>
      match family.supplied
          ⟨_, _, _, code, occurrence, environment, result, by rw [offered]; decide⟩ with
      | some supply => suppliedPlan handlers policy family _ supply demand
      | none => expandPlan handlers policy recurse code occurrence environment result demand
  | .select, selected =>
      match family.supplied
          ⟨_, _, _, code, occurrence, environment, result, by rw [selected]; decide⟩ with
      | some supply => suppliedPlan handlers policy family _ supply demand
      | none => missingContribution handlers policy
          ⟨_, _, _, code, occurrence, environment, result, by rw [selected]; decide⟩

/-- One step of the fold at an occurrence, under the policy's cut mode there. -/
@[trust_claim] def stepPlan (recurse : OccurrencePlan (nodes := nodes) program) {context' : Ctx}
    {grade' : Grade} {ty' : Ty} (code : Code context' grade' ty')
    (occurrence : Occurrence program code) : NodePlan nodes code :=
  fun environment result demand =>
    modePlan handlers policy family recurse code occurrence environment result demand
      (policy.cut code) rfl

/-- The fold, one step per unit of fuel. Spent fuel refuses by name. -/
@[trust_claim] def fold : Nat → OccurrencePlan (nodes := nodes) program
  | 0, _, _, _, _, _ => fun _ _ _ => missing fuelExhaustedRule
  | fuel + 1, _, _, _, code, occurrence =>
      stepPlan handlers policy family (fold fuel) code occurrence

/-- Expansion is sound when the children's plans are. -/
@[trust_claim] theorem expandPlan_sound {recurse : OccurrencePlan (nodes := nodes) program}
    (children : ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (recurse code occurrence).Sound) :
    ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (expandPlan handlers policy recurse code occurrence).Sound
  | _, _, _, .ret value, _ => handlers.ret_sound _ value
  | _, _, _, .realFn function argument, _ => handlers.realFn_sound _ function argument
  | _, _, _, .prim primitive arguments, _ => handlers.prim_sound _ primitive arguments
  | _, _, _, .lift inner, occurrence =>
      handlers.lift_sound _ _ (children inner occurrence.lift)
  | _, _, _, .bind source continuation, occurrence =>
      handlers.bind_sound _ _ _ (children source occurrence.bindSource)
        (children continuation occurrence.bindContinuation)
  | _, _, _, .score weight, _ => handlers.score_sound _ weight
  | _, _, _, .normalize inner, occurrence =>
      handlers.normalize_sound _ _ (children inner occurrence.normalize)
  | _, _, _, .sumCases scrutinee first second, occurrence =>
      handlers.sumCases_sound _ scrutinee _ _ (children first occurrence.sumFirst)
        (children second occurrence.sumSecond)
  | _, _, _, .superpose countable branch, occurrence =>
      handlers.superpose_sound _ countable _ (children branch occurrence.superpose)
  | _, _, _, .mem keyed branch, occurrence =>
      handlers.mem_sound _ keyed _ (children branch occurrence.mem)
  | _, _, _, .vmap values branch, occurrence =>
      handlers.vmap_sound _ values _ (children branch occurrence.vmap)
  | _, _, _, .force thunk, _ => handlers.force_sound _ thunk
  | _, _, _, .recur body, occurrence => by
      simp only [expandPlan]
      split
      · exact handlers.recur_sound _ _ _ fun child => children _ _
      · exact handlers.unrecognized_sound _ body

/-- A supplied contribution is sound for the binding's interpretation of its
subterm: the contract holds at the specification's target, the binding moves
it to that interpretation's kernel, and the adapter concludes. -/
@[trust_claim] theorem suppliedPlan_sound (evidence : family.Sound) (site : CutSite policy.cut program)
    (supply : (family.spec site).Artifact × SiteBinding nodes site (family.spec site))
    (supplied : family.supplied site = some supply)
    (demand : nodes.Demand site.environment site.result)
    (premise : (suppliedPlan handlers policy family site supply demand).Premise) :
    ∃ interpretation, nodes.Sound
      ((suppliedPlan handlers policy family site supply demand).reconstruct premise) interpretation := by
  obtain ⟨witness, satisfied, realized⟩ := evidence site supply supplied
  refine ⟨supply.2.interpretation, supply.2.adapter.sound demand supply.2.interpretation
    premise.1.down _ witness ?_ realized⟩
  rw [← supply.2.target_eq]
  exact satisfied

/-- A step under any cut mode is sound when the plans it passes to the
children are. -/
@[trust_claim] theorem modePlan_sound (evidence : family.Sound)
    {recurse : OccurrencePlan (nodes := nodes) program}
    (children : ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (recurse code occurrence).Sound)
    {context' : Ctx} {grade' : Grade} {ty' : Ty} (code : Code context' grade' ty')
    (occurrence : Occurrence program code) (environment : FirstOrderContext context')
    (result : FirstOrder ty') (demand : nodes.Demand environment result) :
    ∀ mode (moded : policy.cut code = mode) premise, ∃ interpretation, nodes.Sound
      ((modePlan handlers policy family recurse code occurrence environment result demand mode
        moded).reconstruct premise) interpretation
  | .expand, _ =>
      expandPlan_sound handlers policy children code occurrence environment result demand
  | .offer, _ => by
      dsimp only [modePlan]
      split
      · intro premise
        exact suppliedPlan_sound handlers policy family evidence _ _ (by assumption) demand premise
      · exact expandPlan_sound handlers policy children code occurrence environment result demand
  | .select, _ => by
      dsimp only [modePlan]
      split
      · intro premise
        exact suppliedPlan_sound handlers policy family evidence _ _ (by assumption) demand premise
      · intro premise
        exact nomatch premise

/-- A step is sound when the plans it passes to the children are. -/
@[trust_claim] theorem stepPlan_sound (evidence : family.Sound)
    {recurse : OccurrencePlan (nodes := nodes) program}
    (children : ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (recurse code occurrence).Sound)
    {context' : Ctx} {grade' : Grade} {ty' : Ty} (code : Code context' grade' ty')
    (occurrence : Occurrence program code) :
    (stepPlan handlers policy family recurse code occurrence).Sound :=
  fun environment result demand =>
    modePlan_sound handlers policy family evidence children code occurrence environment result
      demand (policy.cut code) rfl

/-- The fold is sound at every fuel and every occurrence. -/
@[trust_claim] theorem fold_sound (evidence : family.Sound) :
    ∀ fuel {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (fold handlers policy family fuel code occurrence).Sound
  | 0, _, _, _, _, _ => fun _ _ _ premise => nomatch premise
  | fuel + 1, _, _, _, code, occurrence =>
      stepPlan_sound handlers policy family evidence (fold_sound evidence fuel) code occurrence

/-- Expansion reads its children's plans only. -/
@[trust_claim] theorem expandPlan_congr {recurse recurse' : OccurrencePlan (nodes := nodes) program} :
    ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (∀ {context'' grade'' ty''} (child : Code context'' grade'' ty'') childOccurrence,
        child.size < code.size → recurse child childOccurrence = recurse' child childOccurrence) →
      expandPlan handlers policy recurse code occurrence =
        expandPlan handlers policy recurse' code occurrence
  | _, _, _, .ret _, _, _ | _, _, _, .realFn _ _, _, _ | _, _, _, .prim _ _, _, _
  | _, _, _, .score _, _, _ | _, _, _, .force _, _, _ => rfl
  | _, _, _, .lift inner, occurrence, same => by
      simp only [expandPlan, same inner occurrence.lift (by simp only [Phrase.size]; omega)]
  | _, _, _, .normalize inner, occurrence, same => by
      simp only [expandPlan, same inner occurrence.normalize (by simp only [Phrase.size]; omega)]
  | _, _, _, .bind source continuation, occurrence, same => by
      simp only [expandPlan, same source occurrence.bindSource (by simp only [Phrase.size]; omega),
        same continuation occurrence.bindContinuation (by simp only [Phrase.size]; omega)]
  | _, _, _, .sumCases scrutinee first second, occurrence, same => by
      simp only [expandPlan, same first occurrence.sumFirst (by simp only [Phrase.size]; omega),
        same second occurrence.sumSecond (by simp only [Phrase.size]; omega)]
  | _, _, _, .superpose countable branch, occurrence, same => by
      simp only [expandPlan, same branch occurrence.superpose (by simp only [Phrase.size]; omega)]
  | _, _, _, .mem keyed branch, occurrence, same => by
      simp only [expandPlan, same branch occurrence.mem (by simp only [Phrase.size]; omega)]
  | _, _, _, .vmap values branch, occurrence, same => by
      simp only [expandPlan, same branch occurrence.vmap (by simp only [Phrase.size]; omega)]
  | _, _, _, .recur body, occurrence, same => by
      simp only [expandPlan]
      split
      · rename_i recognized _
        congr 1
        funext child
        exact same _ _ (recognized.child_size_lt child)
      · rfl

/-- A step reads its children's plans only through expansion. -/
@[trust_claim] theorem modePlan_congr {recurse recurse' : OccurrencePlan (nodes := nodes) program}
    {context' : Ctx} {grade' : Grade} {ty' : Ty} (code : Code context' grade' ty')
    (occurrence : Occurrence program code)
    (same : expandPlan handlers policy recurse code occurrence =
      expandPlan handlers policy recurse' code occurrence)
    (environment : FirstOrderContext context') (result : FirstOrder ty')
    (demand : nodes.Demand environment result) :
    ∀ mode (moded : policy.cut code = mode),
      modePlan handlers policy family recurse code occurrence environment result demand mode
          moded =
        modePlan handlers policy family recurse' code occurrence environment result demand mode
          moded
  | .expand, _ => by simp only [modePlan, same]
  | .offer, _ => by simp only [modePlan, same]
  | .select, _ => rfl

/-- Two fuels above a node's size fold it to the same plan. -/
@[trust_claim] theorem fold_fuel_eq : ∀ (fuel fuel' : Nat) {context' grade' ty'}
    (code : Code context' grade' ty') (occurrence : Occurrence program code),
    code.size < fuel → code.size < fuel' →
      fold handlers policy family fuel code occurrence =
        fold handlers policy family fuel' code occurrence
  | 0, _, _, _, _, _, _, small, _ => absurd small (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, small => absurd small (Nat.not_lt_zero _)
  | fuel + 1, fuel' + 1, _, _, _, code, occurrence, _, _ => by
      have same := expandPlan_congr handlers policy (recurse := fold handlers policy family fuel)
        (recurse' := fold handlers policy family fuel') code occurrence
        fun child childOccurrence smaller =>
          fold_fuel_eq fuel fuel' child childOccurrence (by omega) (by omega)
      funext environment result demand
      exact modePlan_congr handlers policy family code occurrence same environment result demand
        (policy.cut code) rfl

/-- Coverage: the program's size plus one is enough fuel. More fuel folds to
the same plan, so the fuel `answerPlan` spends never runs out. -/
@[trust_claim] theorem fold_fuel_sufficient {context' grade' ty'} (code : Code context' grade' ty')
    (occurrence : Occurrence program code) (fuel : Nat) (enough : code.size < fuel) :
    fold handlers policy family fuel code occurrence =
      fold handlers policy family (code.size + 1) code occurrence :=
  fold_fuel_eq handlers policy family fuel (code.size + 1) code occurrence enough (by omega)

end Fold

/-! ### The statement -/

section Statement

variable {α : Type} {source : Space α} {seat : Seat source context ty}

/-- The root's condition at the program's meaning. `Need` is computed before
any interpretation exists, so it asks the condition at every interpretation,
which `Interpretation.unique` makes one kernel. -/
@[trust_claim] def RootNeed {program : Code context grade ty} {form : RequestForm seat grade}
    (root : FormSemantics nodes program form) : Prop :=
  ∀ interpretation : Interpretation seat.environment seat.result program,
    root.RootCondition (⟦interpretation⟧.precomp seat.encode seat.measurable)

/-- answer_π: the root's condition, then the fold at the root with the
program's size plus one as fuel, read as a candidate. The candidate carries no
proof. `reflective_answer_sound` proves it sound. -/
@[trust_claim] def answerPlan (handlers : Handlers nodes) (policy : AnswerPolicy handlers)
    (program : Code context grade ty) (form : RequestForm seat grade)
    (root : FormSemantics nodes program form)
    (family : ContributionFamily (CutSite policy.cut program) siteCarrier (SiteBinding nodes)) :
    Refinement.{1, 1} form.Candidate :=
  Refinement.dependent (PLift (RootNeed root)) fun _ =>
    (fold handlers policy family (program.size + 1) program .here seat.environment seat.result
        root.rootDemand).map fun node => { exhibit := root.root node, ledger := .nil }

/-- The paper's Theorem 4.1. Every supplied contribution sound and `Need`
discharged, the reconstructed exhibit realizes a witness of the requested form
at the program's family kernel. -/
@[trust_claim] theorem reflective_answer_sound (handlers : Handlers nodes) (policy : AnswerPolicy handlers)
    (program : Code context grade ty) (form : RequestForm seat grade)
    (root : FormSemantics nodes program form)
    (family : ContributionFamily (CutSite policy.cut program) siteCarrier (SiteBinding nodes))
    (evidence : family.Sound) (need : (answerPlan handlers policy program form root family).Premise) :
    ∃ interpretation : Interpretation seat.environment seat.result program,
      ∃ witness, Sat form.request (⟦interpretation⟧.precomp seat.encode seat.measurable) witness ∧
        Realizes (Iface form.request)
          ((answerPlan handlers policy program form root family).reconstruct need).exhibit witness := by
  obtain ⟨⟨rootNeed⟩, premise⟩ := need
  obtain ⟨interpretation, sound⟩ :=
    fold_sound handlers policy family evidence (program.size + 1) program .here
      seat.environment seat.result root.rootDemand premise
  exact ⟨interpretation, root.root_sound _ interpretation sound (rootNeed interpretation)⟩

/-- The paper's corollary: cuts that use proved contributions add no premise
beyond `Need`. -/
@[trust_claim] theorem reflective_answer_sound_closed (handlers : Handlers nodes)
    (policy : AnswerPolicy handlers) (program : Code context grade ty)
    (form : RequestForm seat grade) (root : FormSemantics nodes program form)
    (proved : ContributionFamily.Proved (CutSite policy.cut program) siteCarrier
      (SiteBinding nodes))
    (need : (answerPlan handlers policy program form root proved.toFamily).Premise) :
    ∃ interpretation : Interpretation seat.environment seat.result program,
      ∃ witness, Sat form.request (⟦interpretation⟧.precomp seat.encode seat.measurable) witness ∧
        Realizes (Iface form.request)
          ((answerPlan handlers policy program form root proved.toFamily).reconstruct
            need).exhibit witness :=
  reflective_answer_sound handlers policy program form root proved.toFamily proved.sound need

/-- The answer is sound at every interpretation of the program, and one
exists. -/
@[trust_claim] theorem reflective_answer_sound_unique (handlers : Handlers nodes)
    (policy : AnswerPolicy handlers) (program : Code context grade ty)
    (form : RequestForm seat grade) (root : FormSemantics nodes program form)
    (family : ContributionFamily (CutSite policy.cut program) siteCarrier (SiteBinding nodes))
    (evidence : family.Sound) (need : (answerPlan handlers policy program form root family).Premise) :
    Nonempty (Interpretation seat.environment seat.result program) ∧
      ∀ interpretation : Interpretation seat.environment seat.result program,
        ∃ witness, Sat form.request (⟦interpretation⟧.precomp seat.encode seat.measurable) witness ∧
          Realizes (Iface form.request)
            ((answerPlan handlers policy program form root family).reconstruct need).exhibit
              witness := by
  obtain ⟨found, holds⟩ :=
    reflective_answer_sound handlers policy program form root family evidence need
  refine ⟨⟨found⟩, fun other => ?_⟩
  have same : ⟦other⟧ = ⟦found⟧ := Interpretation.unique other found
  rw [same]
  exact holds

end Statement

end RePPL.Ag.Reflection
