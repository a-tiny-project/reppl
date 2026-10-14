import RePPL.Ag.Reflection.Soundness
import RePPL.Ag.Reflection.Joint
import RePPL.Ch.Semantics.Loop
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ag.Continuous.ADEV.Sound
import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ag.Lanewise.Product
import RePPL.Ch.Semantics.Unrolling
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

/-!
# Standard handler records and site adapters

The records the acceptance cases answer with. Each refusal names the rule it
would need, so a reduced `Need` says why a node is not answered.

A sampler certificate is a presentation of its node: a joint program on a
first-order trace and a pure return over the trace. It is sound for an
interpretation when the joint pushed forward through the return is the
interpretation's kernel. The handlers are landing 3's joint rules, over child
certificates instead of joint evidence, so a supplied sampler at a cut is a
certificate like any other. At the root the sampler runs the joint and
returns.

Density and exact expectation refuse at every node that is not cut. Exact
expectation arrives only through cuts.
-/

namespace RePPL.Ag.Reflection

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open RePPL.Ag.Continuous.ADEV (MissingRule missing)

/-! ### Refusals -/

/-- A probability recursion the recognizer does not select. -/
@[trust_claim] def unrecognizedRecurRule : String := "unrecognized probability recursion"

/-- An s-finite recursion. It has no interpretation. -/
@[trust_claim] def sfinRecurRule : String := "s-finite recursion"

/-- A `force` of a thunk. It has no interpretation. -/
@[trust_claim] def forceRule : String := "force of a thunk"

/-- A density by elimination through a trace. -/
@[trust_claim] def traceDensityRule : String := "trace density"

/-- An exact expectation by elimination. -/
@[trust_claim] def exactExpectationRule : String := "exact expectation by elimination"

/-- A constructor that has no joint presentation rule. -/
@[trust_claim] def jointRule : String := "joint presentation"

/-- A bind whose bound value is not first order. -/
@[trust_claim] def higherOrderBindRule : String := "bind of a value that is not first order"

/-- A `vmap` over entries that are not first order has no lane environment. -/
@[trust_claim] def higherOrderVmapRule : String := "vmap over entries that are not first order"

/-- The refusal of a recursive body the recognizer does not select, by grade. -/
@[trust_claim] def recurRefusal : Grade → String
  | .prob => unrecognizedRecurRule
  | .sfin => sfinRecurRule

/-- Refuse a node by naming the rule it would need. -/
@[trust_claim] def refuse {nodes : NodeSemantics} (rule : String) {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} : NodePlan nodes code :=
  fun _ _ _ => missing rule

@[trust_claim] theorem refuse_sound {nodes : NodeSemantics} (rule : String) {context : Ctx} {grade : Grade}
    {ty : Ty} {code : Code context grade ty} : (refuse (nodes := nodes) rule (code := code)).Sound :=
  fun _ _ _ premise => nomatch premise

/-- Handlers that refuse every constructor under one rule. -/
@[trust_claim] def refusingHandlers (nodes : NodeSemantics) (rule : String) : Handlers nodes where
  Choice := PUnit
  ret := fun _ {_ _} _ => refuse rule
  realFn := fun _ {_} _ _ => refuse rule
  prim := fun _ {_} _ _ => refuse rule
  lift := fun _ {_ _ _} _ => refuse rule
  bind := fun _ {_ _ _ _ _ _ _} _ _ => refuse rule
  score := fun _ {_} _ => refuse rule
  normalize := fun _ {_ _ _} _ => refuse rule
  sumCases := fun _ {_ _ _ _ _} _ {_ _} _ _ => refuse rule
  superpose := fun _ {_ _ _} _ {_} _ => refuse rule
  mem := fun _ {_ _ _} _ {_} _ => refuse rule
  vmap := fun _ {_ _ _ _ _} _ {_} _ => refuse rule
  force := fun _ {_ _ _} _ => refuse rule
  recur := fun _ {_ _ _ _} _ _ => refuse rule
  unrecognized := fun _ {_ _ _} _ => refuse rule
  ret_sound := fun _ {_ _} _ => refuse_sound rule
  realFn_sound := fun _ {_} _ _ => refuse_sound rule
  prim_sound := fun _ {_} _ _ => refuse_sound rule
  lift_sound := fun _ {_ _ _} _ _ => refuse_sound rule
  bind_sound := fun _ {_ _ _ _ _ _ _} _ _ _ _ => refuse_sound rule
  score_sound := fun _ {_} _ => refuse_sound rule
  normalize_sound := fun _ {_ _ _} _ _ => refuse_sound rule
  sumCases_sound := fun _ {_ _ _ _ _} _ {_ _} _ _ _ _ => refuse_sound rule
  superpose_sound := fun _ {_ _ _} _ {_} _ _ => refuse_sound rule
  mem_sound := fun _ {_ _ _} _ {_} _ _ => refuse_sound rule
  vmap_sound := fun _ {_ _ _ _ _} _ {_} _ _ => refuse_sound rule
  force_sound := fun _ {_ _ _} _ => refuse_sound rule
  recur_sound := fun _ {_ _ _ _} _ _ _ => refuse_sound rule
  unrecognized_sound := fun _ {_ _ _} _ => refuse_sound rule

/-- A semantics with no certificate. A fold over it answers nothing, and
every premise it leaves names a refusal. -/
@[trust_claim] def refusedNodes : NodeSemantics where
  Demand := fun {_} _ {_} _ => PUnit
  Node := fun {_ _ _} _ _ _ _ => Empty
  Sound := fun {_ _ _ _ _ _ _} _ _ => False

/-- The root of any form over the refused semantics. It is never reached. -/
@[trust_claim] def FormSemantics.refused {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {seat : Seat source context ty} {grade : Grade} (program : Code context grade ty)
    (form : RequestForm seat grade) : FormSemantics refusedNodes program form where
  rootDemand := PUnit.unit
  RootCondition := fun _ => True
  root := fun node => nomatch node
  root_sound := fun node => nomatch node

/-- Density by elimination belongs to the trace density rule, which is not
landed. Every node that is not cut refuses by its name. -/
@[trust_claim] def densityHandlers : Handlers refusedNodes :=
  refusingHandlers refusedNodes traceDensityRule

/-! ### Sampler certificates -/

section Sampler

variable {context : Ctx} {grade : Grade} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- A presentation of a node: a joint program on a first-order trace, and a
pure return over the trace with its measurability. -/
@[trust_claim] structure SampleNode (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) : Type where
  trace : Ty
  traceType : FirstOrder trace
  joint : Code context grade trace
  ret : (context, trace) ⊢ ty
  retEvidence : ValueEvidence (FirstOrderContext.cons traceType environment) result ret

/-- The node's joint, pushed forward through its return, is the
interpretation's kernel. -/
@[trust_claim] def SampleNode.Presents {program : Code context grade ty}
    (node : SampleNode environment result program)
    (interpretation : Interpretation environment result program) : Prop :=
  ∃ jointInterpretation : Interpretation environment node.traceType node.joint,
    Kernel.Presents ⟦interpretation⟧ ⟦jointInterpretation⟧
      (returnMap environment node.traceType node.retEvidence)
      (returnMap_measurable environment node.traceType node.retEvidence)

/-- The presentation joint evidence certifies. -/
@[implicit_reducible, trust_claim] noncomputable def SampleNode.ofEvidence {trace : Ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    SampleNode environment result program :=
  ⟨trace, traceType, joint, ret, evidence.retEvidence⟩

@[trust_claim] theorem SampleNode.ofEvidence_presents {trace : Ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret)
    (interpretation : Interpretation environment result program) :
    (SampleNode.ofEvidence evidence).Presents interpretation :=
  ⟨evidence.jointInterpretation, joint_pushforward evidence interpretation⟩

/-- The return that reads the trace itself. -/
@[trust_claim] def headEvidence (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons result environment) result (.var .head) :=
  ⟨result.total, ValueMeasurable.var (FirstOrderContext.cons result environment) .head⟩

/-- Code at probability grade, at a node's grade: itself, or lifted. -/
@[trust_claim] def liftTo {context : Ctx} {ty : Ty} : (grade : Grade) → (context ⊢ Prob ty) →
    Code context grade ty
  | .prob, code => code
  | .sfin, code => .lift code

/-- The interpretation of lifted code is the code's own. -/
@[trust_claim] noncomputable def liftToInterpretation {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} :
    (grade : Grade) → {code : context ⊢ Prob ty} →
      Interpretation environment result code →
        Interpretation environment result (liftTo grade code)
  | .prob, _, interpretation => interpretation
  | .sfin, _, interpretation => Interpretation.lift interpretation

@[trust_claim] theorem liftToInterpretation_kernel {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} :
    (grade : Grade) → {code : context ⊢ Prob ty} →
      (interpretation : Interpretation environment result code) →
        ⟦liftToInterpretation grade interpretation⟧ = ⟦interpretation⟧
  | .prob, _, _ => rfl
  | .sfin, _, _ => rfl

/-- A node whose joint is delivered code with the node's kernel, and whose
return reads the trace. -/
@[implicit_reducible, trust_claim] def SampleNode.delivered {program : Code context grade ty} (joint : context ⊢ Prob ty) :
    SampleNode environment result program :=
  ⟨ty, result, liftTo grade joint, .var .head, headEvidence environment result⟩

@[trust_claim] theorem SampleNode.delivered_presents {program : Code context grade ty}
    {joint : context ⊢ Prob ty} (interpretation : Interpretation environment result program)
    (jointInterpretation : Interpretation environment result joint)
    (same : ⟦jointInterpretation⟧ = ⟦interpretation⟧) :
    (SampleNode.delivered (program := program) joint).Presents interpretation :=
  ⟨liftToInterpretation grade jointInterpretation, fun input => by
    refine (Measure.map_id _).trans ?_
    rw [liftToInterpretation_kernel, same]⟩

end Sampler

/-! ### Sampler handlers -/

section SampleHandlers

/-- Sampler certificates. A parent asks nothing of a child beyond its
presentation. -/
@[trust_claim] def sampleNodes : NodeSemantics where
  Demand := fun {_} _ {_} _ => PUnit
  Node := fun {_ _ _} environment result program _ => SampleNode environment result program
  Sound := fun {_ _ _ _ _ _ _} node interpretation => SampleNode.Presents node interpretation

variable {context : Ctx}

/-- A return presents itself on the unit trace once its value is measurable. -/
@[trust_claim] noncomputable def sampleRet {ty : Ty} (value : context ⊢ ty) :
    NodePlan sampleNodes (.ret value) :=
  fun environment result _ => (ValueEvidence.build? environment result value).map fun evidence =>
    SampleNode.ofEvidence (JointEvidence.ret value evidence)

@[trust_claim] theorem sampleRet_sound {ty : Ty} (value : context ⊢ ty) : (sampleRet value).Sound :=
  fun environment result _ premise =>
    let evidence := (ValueEvidence.build? environment result value).reconstruct premise
    ⟨_, SampleNode.ofEvidence_presents (JointEvidence.ret value evidence)
      (JointEvidence.ret value evidence).sourceInterpretation⟩

/-- A uniform draw presents itself. -/
@[trust_claim] noncomputable def samplePrim : (primitive : Prim) → (arguments : Args context primitive.parameters) →
    NodePlan sampleNodes (.prim primitive arguments)
  | .uniform, .argsNil => fun environment _ _ =>
      Refinement.solved (SampleNode.ofEvidence (JointEvidence.uniform (environment := environment)))
  | .categorical _ _ _, _ => refuse jointRule

@[trust_claim] theorem samplePrim_sound : (primitive : Prim) → (arguments : Args context primitive.parameters) →
    (samplePrim primitive arguments).Sound
  | .uniform, .argsNil => fun environment _ _ _ =>
      ⟨_, SampleNode.ofEvidence_presents (JointEvidence.uniform (environment := environment))
        (JointEvidence.uniform (environment := environment)).sourceInterpretation⟩
  | .categorical _ _ _, _ => refuse_sound jointRule

/-- A score presents itself on the unit trace once its weight is measurable. -/
@[trust_claim] noncomputable def sampleScore (weight : context ⊢ ℝ≥0) : NodePlan sampleNodes (.score weight) :=
  fun environment _ _ => (ValueEvidence.build? environment FirstOrder.nnreal weight).map
    fun evidence => SampleNode.ofEvidence (JointEvidence.score weight evidence)

@[trust_claim] theorem sampleScore_sound (weight : context ⊢ ℝ≥0) : (sampleScore weight).Sound :=
  fun environment _ _ premise =>
    let evidence := (ValueEvidence.build? environment FirstOrder.nnreal weight).reconstruct premise
    ⟨_, SampleNode.ofEvidence_presents (JointEvidence.score weight evidence)
      (JointEvidence.score weight evidence).sourceInterpretation⟩

/-- A lift presents its inner program's trace, lifted. -/
@[trust_claim] def sampleLift {ty : Ty} {inner : context ⊢ Prob ty} (plan : NodePlan sampleNodes inner) :
    NodePlan sampleNodes (.lift inner) :=
  fun environment result demand => (plan environment result demand).map fun node =>
    (⟨node.trace, node.traceType, .lift node.joint, node.ret, node.retEvidence⟩ :
      SampleNode environment result (.lift inner))

@[trust_claim] theorem sampleLift_sound {ty : Ty} {inner : context ⊢ Prob ty}
    (plan : NodePlan sampleNodes inner) (sound : plan.Sound) : (sampleLift plan).Sound := by
  intro environment result demand premise
  obtain ⟨interpretation, jointInterpretation, presents⟩ := sound environment result demand premise
  exact ⟨Interpretation.lift interpretation, Interpretation.lift jointInterpretation, presents⟩

/-- The presentation of a bind: the source's trace paired with the
continuation's, read through both returns. -/
@[implicit_reducible, trust_claim] noncomputable def SampleNode.bind {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    (firstNode : SampleNode environment firstType source)
    (restNode : SampleNode (FirstOrderContext.cons firstType environment) result continuation) :
    SampleNode environment result (.bind source continuation) :=
  ⟨.product firstNode.trace restNode.trace,
    FirstOrder.product firstNode.traceType restNode.traceType,
    bindJoint firstNode.joint firstNode.ret restNode.joint,
    bindReturn firstNode.ret restNode.ret,
    bindReturnEvidence (environment := environment) (firstType := firstType)
      (firstTraceType := firstNode.traceType) (restTraceType := restNode.traceType)
      firstNode.retEvidence restNode.retEvidence⟩

@[trust_claim] theorem SampleNode.bind_presents {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    (firstNode : SampleNode environment firstType source)
    (restNode : SampleNode (FirstOrderContext.cons firstType environment) result continuation)
    (sourceInterpretation : Interpretation environment firstType source)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (firstPresents : firstNode.Presents sourceInterpretation)
    (restPresents : restNode.Presents continuationInterpretation) :
    (SampleNode.bind firstNode restNode).Presents
      (Interpretation.bind sourceInterpretation continuationInterpretation) := by
  obtain ⟨firstInterpretation, firstPresents⟩ := firstPresents
  obtain ⟨restInterpretation, restPresents⟩ := restPresents
  exact ⟨bindJointInterpretation (environment := environment) (firstType := firstType)
      (firstTraceType := firstNode.traceType) (restTraceType := restNode.traceType)
      firstInterpretation firstNode.retEvidence restInterpretation,
    presentation_bind_sound sourceInterpretation continuationInterpretation firstInterpretation
      restInterpretation firstNode.retEvidence restNode.retEvidence firstPresents restPresents⟩

/-- A bind of a first-order value presents the pair of both traces. A bind of
a value that is not first order has no trace to read it from. -/
@[trust_claim] noncomputable def sampleBind {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (sourcePlan : NodePlan sampleNodes source) (continuationPlan : NodePlan sampleNodes continuation) :
    NodePlan sampleNodes (.bind source continuation) :=
  fun environment result _ =>
    match firstOrder? first with
    | some firstType =>
        Build.pairWith (fun firstNode restNode => SampleNode.bind firstNode restNode)
          (sourcePlan environment firstType.down PUnit.unit)
          (continuationPlan (FirstOrderContext.cons firstType.down environment) result PUnit.unit)
    | none => missing higherOrderBindRule

@[trust_claim] theorem sampleBind_sound {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (sourcePlan : NodePlan sampleNodes source) (continuationPlan : NodePlan sampleNodes continuation)
    (sourceSound : sourcePlan.Sound) (continuationSound : continuationPlan.Sound) :
    (sampleBind sourcePlan continuationPlan).Sound := by
  intro environment result demand
  unfold sampleBind
  split
  · rename_i firstType _
    intro premise
    obtain ⟨sourceInterpretation, firstPresents⟩ :=
      sourceSound environment firstType.down PUnit.unit premise.1
    obtain ⟨continuationInterpretation, restPresents⟩ :=
      continuationSound (FirstOrderContext.cons firstType.down environment) result PUnit.unit
        premise.2
    exact ⟨_, SampleNode.bind_presents _ _ sourceInterpretation continuationInterpretation
      firstPresents restPresents⟩
  · intro premise
    exact nomatch premise

/-- A normalization presents its source's trace, normalized. The source must
be normalizable at every input, which moves to the joint. -/
@[trust_claim] noncomputable def sampleNormalize {ty : Ty} {inner : context ⊢ Measure ty}
    (plan : NodePlan sampleNodes inner) : NodePlan sampleNodes (.normalize inner) :=
  fun environment result demand =>
    Refinement.dependent (PLift (∀ interpretation : Interpretation environment result inner,
        NormalizableEverywhere interpretation)) fun _ =>
      (plan environment result demand).map fun node =>
        (⟨node.trace, node.traceType, .normalize node.joint, node.ret, node.retEvidence⟩ :
          SampleNode environment result (.normalize inner))

@[trust_claim] theorem sampleNormalize_sound {ty : Ty} {inner : context ⊢ Measure ty}
    (plan : NodePlan sampleNodes inner) (sound : plan.Sound) : (sampleNormalize plan).Sound := by
  intro environment result demand premise
  let node : SampleNode environment result inner := (plan environment result demand).reconstruct
    premise.2
  obtain ⟨sourceInterpretation, jointInterpretation, presents⟩ :=
    sound environment result demand premise.2
  have normalizable : NormalizableEverywhere sourceInterpretation := premise.1.down _
  have jointNormalizable : ∀ input, Measure.IsNormalizable (⟦jointInterpretation⟧ input) :=
    fun input => normalizable_of_map _ _
      (Kernel.section_measurable (returnMap_measurable environment node.traceType node.retEvidence)
        input)
      ((presents input) ▸ normalizable input)
  refine ⟨Interpretation.normalize sourceInterpretation normalizable,
    Interpretation.normalize jointInterpretation jointNormalizable, fun input => ?_⟩
  have measurable : MeasurableMap node.traceType.space result.space fun point =>
      returnMap environment node.traceType node.retEvidence (input, point) :=
    Kernel.section_measurable (returnMap_measurable environment node.traceType node.retEvidence)
      input
  refine (congrArg (fun measure => Measure.map measure _ measurable)
    (Meaning.normalize_apply jointInterpretation.meaning jointNormalizable input)).trans ?_
  refine (Measure.normalize_map _ (jointNormalizable input) _ measurable).symm.trans ?_
  refine Eq.trans ?_ (Meaning.normalize_apply sourceInterpretation.meaning normalizable
    input).symm
  exact normalize_congr (presents input) _ _

/-- An attempt that returns through its presentation has the attempt's kernel. -/
@[trust_claim] theorem SampleNode.attempt_kernel {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {attempt : context ⊢ Prob ty}
    (node : SampleNode environment result attempt)
    (attemptInterpretation : Interpretation environment result attempt)
    (jointInterpretation : Interpretation environment node.traceType node.joint)
    (presents : Kernel.Presents ⟦attemptInterpretation⟧ ⟦jointInterpretation⟧
      (returnMap environment node.traceType node.retEvidence)
      (returnMap_measurable environment node.traceType node.retEvidence)) (input : Env base context) :
    ⟦jointInterpretation.bind (Interpretation.ret node.ret node.retEvidence.measurable)⟧ input =
      ⟦attemptInterpretation⟧ input :=
  (Interpretation.bind_ret_apply jointInterpretation node.ret node.retEvidence.measurable input).trans
    (presents input)

/-- The guarded loop presents its result as the trace of a loop over the
presented attempt. Both attempts must lie in the admitted fragment and accept
at every captured parameter. -/
@[trust_claim] noncomputable def sampleRecur {grade : Grade} {ty : Ty}
    {body : Code (.thunk grade ty :: context) grade ty} :
    (recognized : Recognized body) →
      ((child : recognized.Child) → NodePlan sampleNodes child.val.code) →
        NodePlan sampleNodes (.recur body)
  | .loop attempt, childPlans => fun environment result _ =>
      let plan := childPlans ⟨⟨_, _, _, attempt⟩, List.Mem.head _⟩ environment
        (FirstOrder.sum FirstOrder.unit result) PUnit.unit
      Refinement.dependent (PLift (attempt.admitted = true)) fun _ =>
      Refinement.dependent (PLift (∀ interpretation : Interpretation environment
          (FirstOrder.sum FirstOrder.unit result) attempt,
          Meaning.LoopReady result interpretation.meaning)) fun _ =>
      Refinement.dependent plan.Premise fun premise =>
        let node : SampleNode environment (FirstOrder.sum FirstOrder.unit result) attempt :=
          plan.reconstruct premise
        Refinement.dependent (PLift ((Code.bind node.joint (.ret node.ret) :
            context ⊢ Prob (Option ty)).admitted = true)) fun _ =>
          Refinement.solved (SampleNode.delivered (Code.loop (.bind node.joint (.ret node.ret))))

@[trust_claim] theorem sampleRecur_sound {grade : Grade} {ty : Ty}
    {body : Code (.thunk grade ty :: context) grade ty} (recognized : Recognized body)
    (childPlans : (child : recognized.Child) → NodePlan sampleNodes child.val.code)
    (sound : ∀ child, (childPlans child).Sound) : (sampleRecur recognized childPlans).Sound := by
  cases recognized with
  | loop attempt =>
    intro environment result _ premise
    obtain ⟨⟨admitted⟩, ⟨ready⟩, childPremise, ⟨jointAdmitted⟩, _⟩ := premise
    let node : SampleNode environment (FirstOrder.sum FirstOrder.unit result) attempt :=
      (childPlans ⟨⟨_, _, _, attempt⟩, List.Mem.head _⟩ environment
        (FirstOrder.sum FirstOrder.unit result) PUnit.unit).reconstruct childPremise
    obtain ⟨attemptInterpretation, jointInterpretation, presents⟩ :=
      sound ⟨⟨_, _, _, attempt⟩, List.Mem.head _⟩ environment
        (FirstOrder.sum FirstOrder.unit result) PUnit.unit childPremise
    let bodyInterpretation := jointInterpretation.bind
      (Interpretation.ret node.ret node.retEvidence.measurable)
    have same : ∀ input, ⟦bodyInterpretation⟧ input = ⟦attemptInterpretation⟧ input :=
      SampleNode.attempt_kernel node attemptInterpretation jointInterpretation presents
    have bodyReady : Meaning.LoopReady result bodyInterpretation.meaning := by
      intro input
      have accepts := ready attemptInterpretation input
      unfold Meaning.accepting Meaning.attemptAccepted at accepts ⊢
      rw [Kernel.comap_apply] at accepts ⊢
      rwa [same input]
    exact ⟨_, SampleNode.delivered_presents
      (Interpretation.loop result attemptInterpretation admitted (ready attemptInterpretation))
      (Interpretation.loop result bodyInterpretation jointAdmitted bodyReady)
      (Kernel.ext fun input => Meaning.loopKernel_apply_congr result
        attemptInterpretation.meaning bodyInterpretation.meaning input input (same input))⟩

section Vmap

variable {shape : Shape} {argument ty : Ty}

/-- One lane of the `vmap`'s joint: the body's joint, then its return. -/
def laneSampler {grade : Grade} {trace : Ty} (joint : Code (argument :: context) grade trace)
    (ret : Val (trace :: argument :: context) ty) : Code (argument :: context) grade ty :=
  gradedBind joint (gradedRet grade ret)

/-- The `vmap`'s certificate: the lane sampler mapped over the lanes, on the
trace of the lanes' results, returned as they are. -/
@[implicit_reducible] def SampleNode.vmap {grade : Grade} {environment : FirstOrderContext context}
    {argumentType : FirstOrder argument} {result : FirstOrder (.tensor shape ty)}
    (values : context ⊢ argument^shape) {branch : Code (argument :: context) grade ty}
    (node : SampleNode (FirstOrderContext.cons argumentType environment) result.tensor_element
      branch) :
    SampleNode environment result (.vmap values branch) :=
  ⟨.tensor shape ty, result, .vmap values (laneSampler node.joint node.ret), .var .head,
    headEvidence environment result⟩

/-- A `vmap` samples lane by lane: the entries' evidence, then the body's
certificate at the lane environment. -/
noncomputable def sampleVmap {grade : Grade} (values : context ⊢ argument^shape)
    {branch : Code (argument :: context) grade ty} (plan : NodePlan sampleNodes branch) :
    NodePlan sampleNodes (.vmap values branch) :=
  fun environment result _ =>
    match firstOrder? argument with
    | some argumentType =>
        Build.pairWith (fun (_ : ValueEvidence environment (.tensor shape argumentType.down) values)
            (node : SampleNode (FirstOrderContext.cons argumentType.down environment)
              result.tensor_element branch) =>
              SampleNode.vmap (argumentType := argumentType.down) values node)
          (ValueEvidence.build? environment (.tensor shape argumentType.down) values)
          (plan (FirstOrderContext.cons argumentType.down environment) result.tensor_element
            PUnit.unit)
    | none => missing higherOrderVmapRule

/-- The lane sampler, interpreted, pushes the body's joint through its return. -/
@[trust_claim] theorem laneSampler_apply {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {trace : Ty} {traceType : FirstOrder trace}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (jointInterpretation : Interpretation environment traceType joint)
    (evidence : ValueEvidence (FirstOrderContext.cons traceType environment) result ret)
    (input : Env base context) :
    (gradedBindInterpretation jointInterpretation
        (gradedRetInterpretation evidence.measurable grade)).meaning.kernel input =
      (jointInterpretation.meaning.kernel input).map
        (fun point => returnMap environment traceType evidence (input, point))
        (Kernel.section_measurable (returnMap_measurable environment traceType evidence) input) := by
  rw [gradedBindInterpretation_apply]
  refine Eq.trans ?_ (Measure.bind_deterministic _ _ _)
  apply congrArg (Measure.bind (jointInterpretation.meaning.kernel input))
  apply Kernel.ext
  intro point
  rw [Kernel.precomp_apply, gradedRetInterpretation_apply]
  rfl

@[trust_claim] theorem sampleVmap_sound {grade : Grade} (values : context ⊢ argument^shape)
    {branch : Code (argument :: context) grade ty} (plan : NodePlan sampleNodes branch)
    (sound : plan.Sound) : (sampleVmap values plan).Sound := by
  intro environment result demand
  unfold sampleVmap
  split
  · rename_i argumentType _
    intro premise
    let evidence := (ValueEvidence.build? environment (.tensor shape argumentType.down)
      values).reconstruct premise.1
    let node := (plan (FirstOrderContext.cons argumentType.down environment)
      result.tensor_element PUnit.unit).reconstruct premise.2
    obtain ⟨branchInterpretation, jointInterpretation, presents⟩ :=
      sound (FirstOrderContext.cons argumentType.down environment) result.tensor_element PUnit.unit
        premise.2
    let laneInterpretation := gradedBindInterpretation (grade := grade) jointInterpretation
      (gradedRetInterpretation node.retEvidence.measurable grade)
    have lanes : laneInterpretation.meaning.kernel = branchInterpretation.meaning.kernel :=
      Kernel.ext fun input =>
        (laneSampler_apply jointInterpretation node.retEvidence input).trans (presents input)
    refine ⟨Interpretation.vmap argumentType.down evidence.measurable branchInterpretation,
      Interpretation.vmap argumentType.down evidence.measurable laneInterpretation,
      fun input => (Measure.map_id _).trans ?_⟩
    exact congrArg (fun kernel => Kernel.toFun kernel input)
      (Lanewise.vmap_congr argumentType.down values evidence.measurable lanes)
  · intro premise
    exact nomatch premise

end Vmap

/-- The standard sampler: landing 3's joint rules over child certificates,
the guarded loop, and `vmap` lane by lane. -/
@[trust_claim] noncomputable def sampleHandlers : Handlers sampleNodes where
  Choice := PUnit
  ret := fun _ {_ _} value => sampleRet value
  realFn := fun _ {_} _ _ => refuse jointRule
  prim := fun _ {_} primitive arguments => samplePrim primitive arguments
  lift := fun _ {_ _ _} plan => sampleLift plan
  bind := fun _ {_ _ _ _ _ _ _} sourcePlan continuationPlan => sampleBind sourcePlan continuationPlan
  score := fun _ {_} weight => sampleScore weight
  normalize := fun _ {_ _ _} plan => sampleNormalize plan
  sumCases := fun _ {_ _ _ _ _} _ {_ _} _ _ => refuse jointRule
  superpose := fun _ {_ _ _} _ {_} _ => refuse jointRule
  mem := fun _ {_ _ _} _ {_} _ => refuse jointRule
  vmap := fun _ {_ _ _ _ _} values {_} plan => sampleVmap values plan
  force := fun _ {_ _ _} _ => refuse forceRule
  recur := fun _ {_ _ _ _} recognized childPlans => sampleRecur recognized childPlans
  unrecognized := fun _ {_ grade _} _ => refuse (recurRefusal grade)
  ret_sound := fun _ {_ _} value => sampleRet_sound value
  realFn_sound := fun _ {_} _ _ => refuse_sound jointRule
  prim_sound := fun _ {_} primitive arguments => samplePrim_sound primitive arguments
  lift_sound := fun _ {_ _ _} plan sound => sampleLift_sound plan sound
  bind_sound := fun _ {_ _ _ _ _ _ _} sourcePlan continuationPlan sourceSound continuationSound =>
    sampleBind_sound sourcePlan continuationPlan sourceSound continuationSound
  score_sound := fun _ {_} weight => sampleScore_sound weight
  normalize_sound := fun _ {_ _ _} plan sound => sampleNormalize_sound plan sound
  sumCases_sound := fun _ {_ _ _ _ _} _ {_ _} _ _ _ _ => refuse_sound jointRule
  superpose_sound := fun _ {_ _ _} _ {_} _ _ => refuse_sound jointRule
  mem_sound := fun _ {_ _ _} _ {_} _ _ => refuse_sound jointRule
  vmap_sound := fun _ {_ _ _ _ _} values {_} plan sound => sampleVmap_sound values plan sound
  force_sound := fun _ {_ _ _} _ => refuse_sound forceRule
  recur_sound := fun _ {_ _ _ _} recognized childPlans sound =>
    sampleRecur_sound recognized childPlans sound
  unrecognized_sound := fun _ {_ grade _} _ => refuse_sound (recurRefusal grade)

end SampleHandlers

/-! ### The sampler's root and cut adapter -/

section SampleRoot

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- The sampler runs the root's joint and returns through its presentation. -/
@[trust_claim] noncomputable def sampleRoot (seat : Seat source context ty) (program : context ⊢ Prob ty) :
    FormSemantics sampleNodes program (RequestForm.exact (RequestKind.sample (seat := seat))) where
  rootDemand := PUnit.unit
  RootCondition := fun _ => True
  root := fun node => (Code.bind (SampleNode.joint node) (.ret (SampleNode.ret node)) :
    context ⊢ Prob ty)
  root_sound := by
    intro node interpretation presents _
    obtain ⟨jointInterpretation, presents⟩ := presents
    refine ⟨⟦interpretation⟧.precomp seat.encode seat.measurable,
      ⟨rfl, fun input => ?_⟩, ⟨jointInterpretation.bind
        (Interpretation.ret (SampleNode.ret node) (SampleNode.retEvidence node).measurable),
        Kernel.ext fun input => ?_⟩⟩
    · rw [Kernel.precomp_apply]
      exact Interpretation.probability interpretation (seat.encode input)
    · rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact SampleNode.attempt_kernel node interpretation jointInterpretation presents _

/-- A supplied sampler at a cut: its program, lifted to the site's grade, is
the node's joint, and the node returns the trace. -/
@[trust_claim] noncomputable def SiteAdapter.sampler {grade : Grade}
    {cut : {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → CutMode}
    {program : Code context grade ty} (site : CutSite cut program) :
    SiteAdapter sampleNodes site (sampleRequest (churchFamily site.environment.space
      site.environment site.result .prob id (MeasurableMap.identity _))) where
  Condition := fun _ => True
  node := fun _ exhibit => SampleNode.delivered exhibit
  sound := by
    intro _ interpretation _ exhibit witness satisfied realizes
    obtain ⟨exhibitInterpretation, law⟩ := realizes
    refine SampleNode.delivered_presents interpretation exhibitInterpretation
      (Kernel.ext fun input => ?_)
    have atInput := congrArg (fun kernel : Kernel _ _ => kernel input) (law.trans satisfied.1)
    simp only [Kernel.precomp_apply] at atInput
    exact atInput

end SampleRoot

/-! ### Gradient certificates -/

section Gradient

open Problib.Real.Construction.Dedekind Problib.Analysis.Real
open RePPL.Ag.Continuous.ADEV

/-- The case split over a type that is not first order. -/
@[trust_claim] def higherOrderCasesRule : String := "case split over a type that is not first order"

/-- A superposition under ADEV. -/
@[trust_claim] def adevSuperposeRule : String := "ADEV superposition"

/-- A memo table under ADEV. -/
@[trust_claim] def adevMemRule : String := "ADEV memo table"

/-- A tensor map under ADEV. -/
@[trust_claim] def adevMapRule : String := "ADEV tensor map"

/-- A guarded loop under ADEV. -/
@[trust_claim] def adevLoopRule : String := "ADEV guarded loop"

variable {side : Problib.Analysis.Real.Side} {context : Ctx}

/-- A gradient certificate: the source interpretation and the generated
program. -/
@[trust_claim] structure GradientNode {grade : Grade} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context grade ty) : Type where
  interpretation : Interpretation environment result program
  generated : Generated environment result

/-- A gradient certificate is sound at loss data when the generated program is
sound for the source against the data under every proof that the data is
related. The plan hands down data, and relatedness is proved by the soundness
induction. -/
@[trust_claim] def GradientNode.Sound {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : Code context grade ty} (data : LossData context result)
    (node : GradientNode environment result program)
    (side : Problib.Analysis.Real.Side := .two) : Prop :=
  ∀ related : data.Related side, ADEV.Sound node.interpretation node.generated ⟨data, related⟩

/-- Gradient certificates. A parent asks a child for its certificate against
loss data. -/
@[trust_claim] def gradientNodes (side : Problib.Analysis.Real.Side := .two) : NodeSemantics where
  Demand := fun {context} _ {_} result => LossData context result
  Node := fun {_ _ _} environment result program _ => GradientNode environment result program
  Sound := fun {_ _ _ _ _ _ demand} node _ => GradientNode.Sound (side := side) demand node

/-- A sound certificate is sound for its own interpretation. -/
@[trust_claim] theorem GradientNode.exists_sound {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty} {data : LossData context result}
    (node : GradientNode environment result program) (holds : node.Sound (side := side) data) :
    ∃ interpretation, (gradientNodes (side := side)).Sound (demand := data) node interpretation :=
  ⟨node.interpretation, holds⟩

/-- Finish a certificate whose soundness the plan's own premises prove. -/
@[trust_claim] def GradientNode.proven {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : Code context grade ty} {data : LossData context result}
    (plan : Refinement.{1, 1} {node : GradientNode environment result program //
      node.Sound (side := side) data}) :
    Refinement.{1, 1} (GradientNode environment result program) :=
  plan.map Subtype.val

/-- The site of a return: admissibility against the data's domain. -/
@[trust_claim] noncomputable def gradientRetSite {ty : Ty} (value : context ⊢ ty)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (data : LossData context result) (source : ValueEvidence environment result value)
    (dual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue value)) :
    Refinement.{1, 1} {node : GradientNode environment result (.ret value) // node.Sound (side := side) data} :=
  assume (AlongRelated (side := side) context data.domain fun curve _ =>
      Admissible side value source.pure (curve zero))
    fun admissible =>
      ⟨⟨Interpretation.ret value source.measurable, Generated.ret value dual⟩,
        fun related => ADEV.Sound.ret value source dual ⟨data, related⟩ admissible⟩

/-- A return, against the data's domain. -/
@[trust_claim] noncomputable def gradientRet {ty : Ty} (value : context ⊢ ty) :
    NodePlan (gradientNodes (side := side)) (.ret value) :=
  fun environment result data => (GradientNode.proven (side := side)) <|
    valueSite environment result value ((gradientRetSite (side := side)) value environment result data)

/-- The site of a real function: admissibility and smoothness against the
data's domain. -/
@[trust_claim] noncomputable def gradientRealFnSite (function : RealFunction) (argument : context ⊢ ℝ)
    (environment : FirstOrderContext context) (result : FirstOrder (ty% ℝ))
    (data : LossData context result) (source : ValueEvidence environment .real argument)
    (dual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder .real)
      (dualValue argument)) :
    Refinement.{1, 1} {node : GradientNode environment result (.realFn function argument) //
      node.Sound (side := side) data} :=
  assume (AlongRelated (side := side) context data.domain fun curve dualInput =>
      Admissible side argument source.pure (curve zero) ∧
        RealFunction.Smooth function ((dualValue argument).eval base dual.pure dualInput).1)
    fun smooth =>
      ⟨⟨Interpretation.realFn function argument source.measurable,
          Generated.realFn (environment := environment) function argument dual⟩,
        fun related => ADEV.Sound.realFn function argument source dual ⟨data, related⟩ smooth⟩

/-- A real function, against the data's domain. -/
@[trust_claim] noncomputable def gradientRealFn (function : RealFunction) (argument : context ⊢ ℝ) :
    NodePlan (gradientNodes (side := side)) (.realFn function argument) :=
  fun environment result data => (GradientNode.proven (side := side)) <|
    valueSite environment .real argument ((gradientRealFnSite (side := side)) function argument environment result data)

/-- A uniform draw asks domination of difference quotients. Other primitives
need a call summary. -/
@[trust_claim] noncomputable def gradientPrim : (primitive : Prim) →
    (arguments : Args context primitive.parameters) →
      NodePlan (gradientNodes (side := side)) (.prim primitive arguments)
  | .uniform, .argsNil => fun environment _ data => (GradientNode.proven (side := side)) <|
      assume (AlongRelated (side := side) context data.domain fun curve _ =>
          ∃ family : IntegralFamily uniform01,
            (∀ step draw, family.integrand step draw = data.value (curve step) draw) ∧
              HasDominatedDifferenceQuotients family zero side)
        fun dominated =>
          ⟨⟨Interpretation.uniform environment, Generated.uniform environment⟩,
            fun related => ADEV.Sound.uniform environment ⟨data, related⟩ dominated⟩
  | .categorical _ _ _, _ => refuse "ADEV primitive without a call summary"

/-- The site of a score: admissibility against the data's domain. -/
@[trust_claim] noncomputable def gradientScoreSite (weight : context ⊢ ℝ≥0)
    (environment : FirstOrderContext context) (result : FirstOrder (ty% Unit))
    (data : LossData context result) (source : ValueEvidence environment .nnreal weight)
    (dual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder .nnreal)
      (dualValue weight)) :
    Refinement.{1, 1} {node : GradientNode environment result (.score weight) // node.Sound (side := side) data} :=
  assume (AlongRelated (side := side) context data.domain fun curve _ =>
      Admissible side weight source.pure (curve zero))
    fun admissible =>
      ⟨⟨Interpretation.score weight source.measurable,
          Generated.score (environment := environment) weight dual⟩,
        fun related => ADEV.Sound.score weight source dual ⟨data, related⟩ admissible⟩

/-- A score, against the data's domain. -/
@[trust_claim] noncomputable def gradientScore (weight : context ⊢ ℝ≥0) :
    NodePlan (gradientNodes (side := side)) (.score weight) :=
  fun environment result data => (GradientNode.proven (side := side)) <|
    valueSite environment .nnreal weight ((gradientScoreSite (side := side)) weight environment result data)

@[trust_claim] theorem GradientNode.proven_sound {grade : Grade} {ty : Ty} {program : Code context grade ty}
    (plan : NodePlan (gradientNodes (side := side)) program)
    (proven : ∀ environment result data, ∃ inner : Refinement.{1, 1}
      {node : GradientNode environment result program // node.Sound (side := side) data},
        plan environment result data = (GradientNode.proven (side := side)) inner) : plan.Sound := by
  intro environment result data premise
  obtain ⟨inner, equal⟩ := proven environment result data
  revert premise
  rw [equal]
  intro premise
  exact (GradientNode.exists_sound (side := side)) _ (inner.reconstruct premise).property

/-- A lift reads its inner certificate. -/
@[trust_claim] noncomputable def gradientLift {ty : Ty} {inner : context ⊢ Prob ty} (plan : NodePlan (gradientNodes (side := side)) inner) :
    NodePlan (gradientNodes (side := side)) (.lift inner) :=
  fun environment result data => (plan environment result data).map fun node =>
    (⟨Interpretation.lift node.interpretation, node.generated⟩ :
      GradientNode environment result (.lift inner))

@[trust_claim] theorem gradientLift_sound {ty : Ty} {inner : context ⊢ Prob ty}
    (plan : NodePlan (gradientNodes (side := side)) inner) (sound : plan.Sound) : ((gradientLift (side := side)) plan).Sound := by
  intro environment result data premise
  obtain ⟨_, innerSound⟩ := sound environment result data premise
  exact (GradientNode.exists_sound (side := side)) _ fun related => ADEV.Sound.lift (innerSound related)

/-- The phantom rule at its recognized site, against the data's domain. -/
@[trust_claim] noncomputable def gradientPhantomRule {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (data : LossData context result)
    (boundarySource : ValueEvidence environment .real site.boundary)
    (boundaryDual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder .real)
      (dualValue site.boundary))
    (thenSource : ValueEvidence environment result site.thenValue)
    (thenDual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue site.thenValue))
    (elseSource : ValueEvidence environment result site.elseValue)
    (elseDual : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue site.elseValue)) :
    Refinement.{1, 1} {node : GradientNode environment result
      (.bind (.prim .uniform .argsNil) (.ret value)) // node.Sound (side := side) data} :=
  assume (AlongRelated (side := side) context data.domain fun curve _ =>
      PhantomAdmissible (side := side) site environment result boundarySource thenSource
        elseSource curve)
    fun admissible =>
      ⟨⟨site.interpretation environment result boundarySource thenSource elseSource,
          Generated.phantom site.boundary site.thenValue site.elseValue boundaryDual thenDual
            elseDual⟩,
        fun related => ADEV.Sound.phantom site environment result boundarySource thenSource
          elseSource boundaryDual thenDual elseDual ⟨data, related⟩ admissible⟩

/-- A uniform draw bound into a comparison of the draw with a boundary: the
value sites of the boundary and both branches, then the phantom rule. -/
@[trust_claim] noncomputable def gradientPhantom {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) :
    NodePlan (gradientNodes (side := side)) (.bind (.prim .uniform .argsNil) (.ret value)) :=
  fun environment result data => (GradientNode.proven (side := side)) <|
    valueSite environment .real site.boundary fun boundarySource boundaryDual =>
      valueSite environment result site.thenValue fun thenSource thenDual =>
        valueSite environment result site.elseValue fun elseSource elseDual =>
          (gradientPhantomRule (side := side)) site environment result data boundarySource
            boundaryDual thenSource thenDual elseSource elseDual

@[trust_claim] theorem gradientPhantom_sound {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) : ((gradientPhantom (side := side)) site).Sound :=
  (GradientNode.proven_sound (side := side)) _ fun _ _ _ => ⟨_, rfl⟩

/-- A bind of a first-order value plans its continuation against the data
read beneath the binder, then its source against the continuation's
expectation of the data, then the bind's integrability. A continuation that
compares its bound value with a moving value is refused, as the fold refuses
it. A uniform draw bound into a recognized comparison takes the phantom rule
first, as the fold does. -/
@[trust_claim] noncomputable def gradientBind {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (sourcePlan : NodePlan (gradientNodes (side := side)) source)
    (continuationPlan : NodePlan (gradientNodes (side := side)) continuation) :
    NodePlan (gradientNodes (side := side)) (.bind source continuation) :=
  phantomOr (fun {_} code => NodePlan (gradientNodes (side := side)) code)
    (gradientPhantom (side := side)) source continuation
  fun environment result data =>
    match firstOrder? first with
    | some firstType =>
        refuseComparison continuation <|
        (andThen (andThen (continuationPlan (FirstOrderContext.cons firstType.down environment)
              result (data.weaken first))
            fun later => sourcePlan environment firstType.down
              (LossData.bind (environment := environment) (firstType := firstType.down) data
                later.interpretation later.generated))
          fun built =>
            assume (AlongRelated (side := side) context data.domain fun curve dualInput =>
                BindIntegrable built.2.interpretation built.1.interpretation
                  built.2.generated built.1.generated data curve dualInput side)
              fun _ =>
                (⟨Interpretation.bind built.2.interpretation built.1.interpretation,
                  Generated.bind built.2.generated built.1.generated⟩ :
                    GradientNode environment result (.bind source continuation))).map
          fun built => built.2
    | none => missing higherOrderBindRule

@[trust_claim] theorem gradientBind_sound {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (sourcePlan : NodePlan (gradientNodes (side := side)) source)
    (continuationPlan : NodePlan (gradientNodes (side := side)) continuation)
    (sourceSound : sourcePlan.Sound) (continuationSound : continuationPlan.Sound) :
    ((gradientBind (side := side)) sourcePlan continuationPlan).Sound := by
  unfold gradientBind
  refine phantomOr_holds (fun plan => NodePlan.Sound plan)
    (fun site => (gradientPhantom_sound (side := side)) site) source continuation ?_
  intro environment result data
  dsimp only
  split
  · rename_i firstType _
    unfold refuseComparison
    cases (comparisonScan 1 continuation).comparesBound
    case true =>
      intro premise
      exact nomatch premise
    intro premise
    obtain ⟨⟨continuationPremise, sourcePremise⟩, ⟨integrable⟩⟩ := premise
    obtain ⟨_, laterSound⟩ := continuationSound (FirstOrderContext.cons firstType.down environment)
      result (data.weaken first) continuationPremise
    obtain ⟨_, builtSound⟩ := sourceSound environment firstType.down _ sourcePremise
    refine (GradientNode.exists_sound (side := side)) _ fun related => ?_
    have later := laterSound (Loss.weaken ⟨data, related⟩ first).related
    exact ADEV.Sound.bind ⟨data, related⟩ later
      (builtSound (LossData.bind_related ⟨data, related⟩ _ _ later)) integrable
  · intro premise
    exact nomatch premise

/-- A normalization plans its source against the same data, then takes the
source's unnormalized mass and a mass jet related to it. -/
@[trust_claim] noncomputable def gradientNormalize {ty : Ty} {inner : context ⊢ Measure ty}
    (plan : NodePlan (gradientNodes (side := side)) inner) : NodePlan (gradientNodes (side := side)) (.normalize inner) :=
  fun environment result data =>
    (andThen (plan environment result data) fun built =>
      given fun (weights : UnnormalizedMass built.interpretation) =>
        given fun (mass : dualCtx context ⊢ Jet) =>
          given fun
              (massEvidence : ValueEvidence (dual_firstOrderContext environment)
                jetFirstOrder mass) =>
              assume (AlongRelated (side := side) context data.domain fun curve dualInput =>
                  ADEV.Related side .real (fun step => (weights.mass (curve step)).toReal)
                    (mass.eval base massEvidence.pure dualInput))
                fun _ =>
                  (⟨built.interpretation.normalize weights.normalizable,
                    built.generated.normalize mass massEvidence⟩ :
                    GradientNode environment result (.normalize inner))).map
      fun built => built.2

@[trust_claim] theorem gradientNormalize_sound {ty : Ty} {inner : context ⊢ Measure ty}
    (plan : NodePlan (gradientNodes (side := side)) inner) (sound : plan.Sound) :
    ((gradientNormalize (side := side)) plan).Sound := by
  intro environment result data premise
  obtain ⟨innerPremise, weights, mass, massEvidence, ⟨massRelated⟩⟩ := premise
  obtain ⟨_, innerSound⟩ := sound environment result data innerPremise
  exact (GradientNode.exists_sound (side := side)) _ fun related => ADEV.Sound.normalize ⟨data, related⟩
    (innerSound related) weights mass massEvidence massRelated

/-- The site of a case split: the scrutinee's admissibility against the
data's domain. Its certificate is sound whenever both branches are. -/
@[trust_claim] noncomputable def gradientCasesSite {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : context ⊢ left ⊕ right) {first : Code (left :: context) grade ty}
    {second : Code (right :: context) grade ty} (data : LossData context result)
    (firstNode : GradientNode (FirstOrderContext.cons leftType environment) result first)
    (secondNode : GradientNode (FirstOrderContext.cons rightType environment) result second)
    (source : ValueEvidence environment (.sum leftType rightType) scrutinee)
    (dual : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (.sum leftType rightType)) (dualValue scrutinee)) :
    Refinement.{1, 1} {node : GradientNode environment result (.sumCases scrutinee first second) //
      ∀ related : data.Related side,
        ADEV.Sound firstNode.interpretation firstNode.generated (Loss.weaken ⟨data, related⟩ left) →
        ADEV.Sound secondNode.interpretation secondNode.generated
          (Loss.weaken ⟨data, related⟩ right) →
        ADEV.Sound node.interpretation node.generated ⟨data, related⟩} :=
  assume (AlongRelated (side := side) context data.domain fun curve _ =>
      Admissible side scrutinee source.pure (curve zero))
    fun admissible =>
      ⟨⟨Interpretation.sumCases leftType rightType scrutinee source.measurable
          firstNode.interpretation secondNode.interpretation,
        Generated.sumCases (environment := environment) leftType rightType scrutinee dual
          firstNode.generated secondNode.generated⟩,
        fun related firstSound secondSound => ADEV.Sound.sumCases leftType rightType scrutinee
          source dual ⟨data, related⟩ admissible firstSound secondSound⟩

/-- A case split over first-order summands plans both branches against the
data read beneath their binders, then the scrutinee. -/
@[trust_claim] noncomputable def gradientSumCases {left right ty : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right) {first : Code (left :: context) grade ty}
    {second : Code (right :: context) grade ty} (firstPlan : NodePlan (gradientNodes (side := side)) first)
    (secondPlan : NodePlan (gradientNodes (side := side)) second) :
    NodePlan (gradientNodes (side := side)) (.sumCases scrutinee first second) :=
  fun environment result data =>
    match firstOrder? left, firstOrder? right with
    | some leftType, some rightType =>
        (andThen ((firstPlan (FirstOrderContext.cons leftType.down environment) result
              (data.weaken left)).pair
            (secondPlan (FirstOrderContext.cons rightType.down environment) result
              (data.weaken right)))
          fun branches => valueSite environment (.sum leftType.down rightType.down) scrutinee
            ((gradientCasesSite (side := side)) leftType.down rightType.down scrutinee data branches.1
              branches.2)).map
          fun built => built.2.val
    | _, _ => missing higherOrderCasesRule

@[trust_claim] theorem gradientSumCases_sound {left right ty : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right) {first : Code (left :: context) grade ty}
    {second : Code (right :: context) grade ty} (firstPlan : NodePlan (gradientNodes (side := side)) first)
    (secondPlan : NodePlan (gradientNodes (side := side)) second) (firstSound : firstPlan.Sound)
    (secondSound : secondPlan.Sound) : ((gradientSumCases (side := side)) scrutinee firstPlan secondPlan).Sound := by
  intro environment result data
  unfold gradientSumCases
  split
  · rename_i leftType rightType _ _
    intro premise
    obtain ⟨_, firstHolds⟩ := firstSound (FirstOrderContext.cons leftType.down environment) result
      (data.weaken left) premise.1.1
    obtain ⟨_, secondHolds⟩ := secondSound (FirstOrderContext.cons rightType.down environment)
      result (data.weaken right) premise.1.2
    refine (GradientNode.exists_sound (side := side)) _ fun related => ?_
    exact ((valueSite environment (.sum leftType.down rightType.down) scrutinee
      ((gradientCasesSite (side := side)) leftType.down rightType.down scrutinee data _ _)).reconstruct
      premise.2).property related (firstHolds (Loss.weaken ⟨data, related⟩ left).related)
        (secondHolds (Loss.weaken ⟨data, related⟩ right).related)
  · rename_i notBoth
    revert notBoth
    cases firstOrder? left <;> cases firstOrder? right <;> intro notBoth premise
    · exact nomatch premise
    · exact nomatch premise
    · exact nomatch premise
    · exact (notBoth _ _ rfl rfl).elim

/-- The standard gradient: the continuous ADEV rules, one arm per
constructor, each asking its rule's premises against the data it is handed. -/
@[trust_claim] noncomputable def adevHandlers (side : Problib.Analysis.Real.Side := .two) :
    Handlers (gradientNodes (side := side)) where
  Choice := PUnit
  ret := fun _ {_ _} value => (gradientRet (side := side)) value
  realFn := fun _ {_} function argument => (gradientRealFn (side := side)) function argument
  prim := fun _ {_} primitive arguments => (gradientPrim (side := side)) primitive arguments
  lift := fun _ {_ _ _} plan => (gradientLift (side := side)) plan
  bind := fun _ {_ _ _ _ _ _ _} sourcePlan continuationPlan =>
    (gradientBind (side := side)) sourcePlan continuationPlan
  score := fun _ {_} weight => (gradientScore (side := side)) weight
  normalize := fun _ {_ _ _} plan => (gradientNormalize (side := side)) plan
  sumCases := fun _ {_ _ _ _ _} scrutinee {_ _} firstPlan secondPlan =>
    (gradientSumCases (side := side)) scrutinee firstPlan secondPlan
  superpose := fun _ {_ _ _} _ {_} _ => refuse adevSuperposeRule
  mem := fun _ {_ _ _} _ {_} _ => refuse adevMemRule
  vmap := fun _ {_ _ _ _ _} _ {_} _ => refuse adevMapRule
  force := fun _ {_ _ _} _ => refuse forceRule
  recur := fun _ {_ _ _ _} _ _ => refuse adevLoopRule
  unrecognized := fun _ {_ grade _} _ => refuse (recurRefusal grade)
  ret_sound := fun _ {_ _} value => (GradientNode.proven_sound (side := side)) _ fun _ _ _ => ⟨_, rfl⟩
  realFn_sound := fun _ {_} _ _ => (GradientNode.proven_sound (side := side)) _ fun _ _ _ => ⟨_, rfl⟩
  prim_sound := fun _ {_} primitive arguments => by
    cases primitive with
    | uniform =>
        cases arguments
        exact (GradientNode.proven_sound (side := side)) _ fun _ _ _ => ⟨_, rfl⟩
    | categorical => exact refuse_sound "ADEV primitive without a call summary"
  lift_sound := fun _ {_ _ _} plan sound => (gradientLift_sound (side := side)) plan sound
  bind_sound := fun _ {_ _ _ _ _ _ _} sourcePlan continuationPlan sourceSound continuationSound =>
    (gradientBind_sound (side := side)) sourcePlan continuationPlan sourceSound continuationSound
  score_sound := fun _ {_} _ => (GradientNode.proven_sound (side := side)) _ fun _ _ _ => ⟨_, rfl⟩
  normalize_sound := fun _ {_ _ _} plan sound => (gradientNormalize_sound (side := side)) plan sound
  sumCases_sound := fun _ {_ _ _ _ _} scrutinee {_ _} firstPlan secondPlan firstSound
    secondSound => (gradientSumCases_sound (side := side)) scrutinee firstPlan secondPlan firstSound secondSound
  superpose_sound := fun _ {_ _ _} _ {_} _ _ => refuse_sound adevSuperposeRule
  mem_sound := fun _ {_ _ _} _ {_} _ _ => refuse_sound adevMemRule
  vmap_sound := fun _ {_ _ _ _ _} _ {_} _ _ => refuse_sound adevMapRule
  force_sound := fun _ {_ _ _} _ => refuse_sound forceRule
  recur_sound := fun _ {_ _ _ _} _ _ _ => refuse_sound adevLoopRule
  unrecognized_sound := fun _ {_ grade _} _ => refuse_sound (recurRefusal grade)

/-- The gradient's root: the identity loss on the valid domain, and every line
through a valid parameter staying valid for a while. The delivered estimator
runs the generated program on the line's jet, and its laws estimate the exact
jet. -/
@[trust_claim] noncomputable def gradientRoot {θ : Ty} {grade : Grade} (euclidean : Euclidean θ)
    (valid : θ.denote base → Prop) (program : Code [θ] grade (ty% ℝ)) :
    FormSemantics (gradientNodes (side := .two)) program
      (RequestForm.qualified (RequestKind.gradient euclidean valid)
        (churchDirectionalFamily euclidean valid) estimatesJet) where
  rootDemand := (Loss.identity [θ] (validDomain valid)).toLossData
  RootCondition := fun _ =>
    ∀ point : { point // valid point }, DirectionalNeighborhood euclidean valid point.val
  root := fun node => estimator euclidean (GradientNode.generated node)
  root_sound := by
    intro node interpretation sound neighborhood
    let built : Built euclidean.parameter_context .real program
        (Loss.identity [θ] (validDomain valid)) :=
      ⟨node.interpretation, node.generated, sound (Loss.identity [θ] (validDomain valid)).related⟩
    have same := Interpretation.unique node.interpretation interpretation
    refine ⟨fun point direction =>
        ⟦estimatorInterpretation euclidean built.generated⟧ (direction, point.val, ()),
      ⟨foldJet euclidean valid built, ⟨foldExpectation euclidean built, fun point => ?_,
        fun point => ⟨rfl, neighborhood point, fun direction =>
          (built_line euclidean built point.val direction (neighborhood point direction)).2.1⟩⟩,
      fun point direction =>
        estimator_estimates euclidean built.generated point.val direction
          (built_line euclidean built point.val direction (neighborhood point direction)).2.2⟩,
      estimatorInterpretation euclidean built.generated, fun _ _ => rfl⟩
    have atPoint : ⟦interpretation⟧ ((Seat.parameter euclidean valid).encode point) =
        ⟦node.interpretation⟧ (point.val, ()) :=
      (congrArg (fun kernel : Kernel _ _ => kernel (point.val, ())) same).symm
    exact atPoint ▸
      (built_line euclidean built point.val point.val (neighborhood point point.val)).1

/-- A gradient summary at a site: a certificate, sound at every loss data that
meets the summary's premise. It is a qualification of the site's sampler
request, so it adds no request. -/
@[implicit_reducible, trust_claim] noncomputable def adevSummary {grade : Grade} {ty : Ty}
    {cut : {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → CutMode}
    {program : Code context grade ty} (site : CutSite cut program)
    (Premise : LossData site.context' site.result → Prop)
    (side : Problib.Analysis.Real.Side := .two) : Request (siteCarrier site) :=
  qualify (sampleRequest (semanticValue (siteCarrier site)))
    (semanticValue (GradientNode site.environment site.result site.subterm))
    fun _ node => ∀ data, Premise data → node.Sound (side := side) data

/-- A supplied gradient summary at a cut. Its condition is the summary's
premise at the loss data the parent hands down, so a loss outside the summary
fails by name, one loss at a time. -/
@[trust_claim] noncomputable def SiteAdapter.adev {grade : Grade} {ty : Ty}
    {cut : {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → CutMode}
    {program : Code context grade ty} (site : CutSite cut program)
    (Premise : LossData site.context' site.result → Prop)
    (side : Problib.Analysis.Real.Side := .two) :
    SiteAdapter (gradientNodes (side := side)) site ((adevSummary (side := side)) site Premise) where
  Condition := Premise
  node := fun _ exhibit => exhibit
  sound := by
    intro data _ premise exhibit witness satisfied realizes
    obtain ⟨_, _, summary⟩ := satisfied
    cases realizes
    exact summary data premise

end Gradient

/-! ### Exact expectation -/

section Expectation

/-- Exact expectation certificates. A parent asks for the expectation of an
integrand of the child's result, and a certificate is that expectation at every
input. -/
@[trust_claim] def expectationNodes : NodeSemantics where
  Demand := fun {_} _ {ty} _ => ty.denote base → ENNReal
  Node := fun {context _ _} _ _ _ _ => Env base context → ENNReal
  Sound := fun {_ _ _ _ _ _ demand} node interpretation =>
    ∀ input, lintegral (⟦interpretation⟧ input) demand = node input

/-- Exact expectation by elimination is not landed. Every node that is not cut
refuses by its name, so an exact expectation arrives only through a cut. -/
@[trust_claim] def expectationHandlers : Handlers expectationNodes :=
  refusingHandlers expectationNodes exactExpectationRule

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- The root of a nonnegative expectation: the program is asked for the
integrand's expectation, read at the encoded parameter. -/
@[trust_claim] def expectationRoot (seat : Seat source context ty) {grade : Grade}
    (program : Code context grade ty) (integrand : ty.denote base → ENNReal)
    (measurable : ENNRealMeasurable seat.result.space integrand) :
    FormSemantics expectationNodes program
      (RequestForm.exact (RequestKind.expectation
        (ExpectationCarrier.nonnegative (seat := seat) integrand measurable))) where
  rootDemand := integrand
  RootCondition := fun _ => True
  root := fun node parameter => node (seat.encode parameter)
  root_sound := by
    intro node interpretation sound _
    refine ⟨fun parameter => node (seat.encode parameter), fun parameter => ?_, rfl⟩
    rw [Kernel.precomp_apply]
    exact sound (seat.encode parameter)

/-- A supplied expectation at a cut. The delivery's exhibit determines the
expectation it realizes, and the condition is that the parent asks for the
integrand the contribution integrates. -/
@[trust_claim] def SiteAdapter.integral {grade : Grade}
    {cut : {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → CutMode}
    {program : Code context grade ty} (site : CutSite cut program)
    (delivery : Interface (Env base site.context' → ENNReal))
    (evaluate : delivery.Exhibit → Env base site.context' → ENNReal)
    (evaluate_sound : ∀ exhibit value, delivery.realizes exhibit value → evaluate exhibit = value)
    (integrand : site.ty'.denote base → ENNReal) :
    SiteAdapter expectationNodes site (integralRequest delivery integrand) where
  Condition := fun demand => demand = integrand
  node := fun _ exhibit => evaluate exhibit
  sound := by
    intro demand interpretation asked exhibit witness satisfied realizes
    subst asked
    intro input
    rw [evaluate_sound exhibit witness realizes]
    exact satisfied input

end Expectation

/-! ### The Monte Carlo route -/

section MonteCarlo

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- The signed integrand a pure Church value reads at each parameter. -/
@[trust_claim] noncomputable def churchIntegrand (seat : Seat source context ty) {integrand : (context, ty) ⊢ ℝ}
    (evidence : ValueEvidence (FirstOrderContext.cons seat.result seat.environment) .real
      integrand) : α → ty.denote base → Carrier :=
  fun parameter sample => integrand.eval base evidence.pure (sample, seat.encode parameter)

@[trust_claim] theorem churchIntegrand_measurable (seat : Seat source context ty)
    {integrand : (context, ty) ⊢ ℝ}
    (evidence : ValueEvidence (FirstOrderContext.cons seat.result seat.environment) .real
      integrand) (parameter : α) :
    MeasurableMap seat.result.space borel (churchIntegrand seat evidence parameter) :=
  MeasurableMap.comp evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity seat.result.space)
      (MeasurableMap.constant seat.result.space seat.environment.space (seat.encode parameter)))

/-- The signed expectation of a Church integrand, qualified by an unbiased
estimator of it delivered as Church code. -/
@[trust_claim] noncomputable def monteCarloForm (seat : Seat source context ty) (count : Nat)
    {integrand : (context, ty) ⊢ ℝ}
    (evidence : ValueEvidence (FirstOrderContext.cons seat.result seat.environment) .real
      integrand) : RequestForm seat .prob :=
  .qualified (.expectation (.signed (churchIntegrand seat evidence)
      (churchIntegrand_measurable seat evidence)))
    (churchEstimatorFamily source seat.environment (.tensor [count] seat.result) seat.encode
      seat.measurable)
    unbiased

/-- Answer the Monte Carlo form from a sampler: run it `count` times and read
the integrand's mean. The condition is that the integrand has an expectation
at every parameter, which is a fact about the target. -/
@[trust_claim] noncomputable def FormRoute.monteCarlo (seat : Seat source context ty) (count : Nat)
    (positive : 0 < count) {integrand : (context, ty) ⊢ ℝ}
    (evidence : ValueEvidence (FirstOrderContext.cons seat.result seat.environment) .real
      integrand) :
    FormRoute (monteCarloForm seat count evidence) RequestKind.sample where
  Condition := fun target => ∀ parameter, ∃ value,
    HasRealIntegral (target parameter) (churchIntegrand seat evidence parameter) value
  exhibit := fun sampler => ⟨monteCarloDraws count sampler,
    ⟨monteCarloEstimate count integrand,
      ⟨monteCarloEstimate_pure count seat.environment seat.result evidence.pure,
        monteCarloEstimate_measurable (environment := seat.environment) (result := seat.result)
          count (integrandPure := evidence.pure) (by exact evidence.measurable)⟩⟩⟩
  sound := by
    intro target integrable sampler witness satisfied realizes
    obtain ⟨interpretation, law⟩ := realizes
    obtain ⟨same, _⟩ := satisfied
    subst same law
    refine ⟨⟨⟦drawsInterpretation count interpretation⟧.precomp seat.encode seat.measurable,
        fun parameter table => (monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count seat.environment seat.result evidence.pure)
          (table, seat.encode parameter)⟩,
      ⟨fun parameter => Classical.choose (integrable parameter),
        fun parameter => Classical.choose_spec (integrable parameter), fun parameter => ?_⟩,
      ⟨⟨drawsInterpretation count interpretation, rfl⟩, fun _ _ => rfl⟩⟩
    have atParameter : HasRealIntegral (⟦interpretation⟧ (seat.encode parameter))
        (churchIntegrand seat evidence parameter) (Classical.choose (integrable parameter)) :=
      Classical.choose_spec (integrable parameter)
    exact monte_carlo_unbiased_at count positive interpretation evidence.pure
      (seat.encode parameter) atParameter

end MonteCarlo

/-! ### Agreement with the ADEV fold -/

section Agreement

open Problib.Real.Construction.Dedekind Problib.Analysis.Real
open RePPL.Ag.Continuous.ADEV

/-- The policy that expands every node with one choice. -/
@[trust_claim] def AnswerPolicy.expandAll {nodes : NodeSemantics} (handlers : Handlers nodes)
    (choice : handlers.Choice) : AnswerPolicy handlers :=
  ⟨fun _ => .expand, fun _ => choice⟩

variable {side : Problib.Analysis.Real.Side} {context : Ctx}

/-- A built node agrees with a gradient certificate when both carry one
interpretation and one generated program. -/
@[trust_claim] def GradientNode.Agrees {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : Code context grade ty} {loss : Loss context result side}
    (node : GradientNode environment result program) (built : Built environment result program loss) :
    Prop :=
  built.interpretation = node.interpretation ∧ built.generated = node.generated

/-- A gradient plan agrees with the ADEV fold when every premise of the plan,
at a loss's data, gives a premise of the fold at that loss whose node agrees. -/
@[trust_claim] def NodePlan.AdevAgrees {grade : Grade} {ty : Ty} {program : Code context grade ty}
    (plan : NodePlan (gradientNodes (side := side)) program) : Prop :=
  ∀ environment result (loss : Loss context result side)
    (premise : (plan environment result loss.toLossData).Premise),
      ∃ built : (adevBuild program environment result loss).Premise,
        ((plan environment result loss.toLossData).reconstruct premise).Agrees
          ((adevBuild program environment result loss).reconstruct built)

/-- A gradient plan agrees with a fold plan for the same program when every
premise of the gradient plan, at a loss's data, gives a premise of the fold
plan at that loss whose node agrees. -/
@[trust_claim] def NodePlan.AgreesWith {grade : Grade} {ty : Ty} {program : Code context grade ty}
    (plan : NodePlan (gradientNodes (side := side)) program) (build : AdevMotive program) : Prop :=
  ∀ environment result (loss : Loss context result side)
    (premise : (plan environment result loss.toLossData).Premise),
      ∃ built : (build environment result loss).Premise,
        ((plan environment result loss.toLossData).reconstruct premise).Agrees
          ((build environment result loss).reconstruct built)

/-- The fold's structural branch: a premise of the rule gives a premise of the
node offered as a cut. -/
@[trust_claim] theorem cut_agrees {Second : Type} {plan : Refinement.{1, 1} Second}
    {relation : Second → Prop} (agrees : ∃ premise : plan.Premise, relation (plan.reconstruct premise)) :
    ∃ premise : (ADEV.cut plan).Premise, relation ((ADEV.cut plan).reconstruct premise) :=
  let ⟨premise, holds⟩ := agrees
  ⟨.inr premise, holds⟩

/-- Two value sites over one value agree when their continuations do. The
comparison refusal and the evidence premises are shared. -/
@[trust_claim] theorem valueSite_agrees {ty : Ty} {First Second : Type} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (value : context ⊢ ty)
    (first : ValueEvidence environment result value →
      ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
        (dualValue value) → Refinement.{1, 1} First)
    (second : ValueEvidence environment result value →
      ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
        (dualValue value) → Refinement.{1, 1} Second)
    (relation : First → Second → Prop)
    (agrees : ∀ source dual (premise : (first source dual).Premise),
      ∃ premise' : (second source dual).Premise,
        relation ((first source dual).reconstruct premise) ((second source dual).reconstruct premise'))
    (premise : (valueSite environment result value first).Premise) :
    ∃ premise' : (valueSite environment result value second).Premise,
      relation ((valueSite environment result value first).reconstruct premise)
        ((valueSite environment result value second).reconstruct premise') := by
  revert premise
  unfold valueSite
  intro premise
  obtain ⟨premise', holds⟩ := agrees _ _ premise.2
  exact ⟨⟨premise.1, premise'⟩, holds⟩

/-- A refusing plan agrees vacuously. -/
@[trust_claim] theorem refuse_agrees (rule : String) {grade : Grade} {ty : Ty} {program : Code context grade ty} :
    (refuse (nodes := (gradientNodes (side := side))) rule (code := program)).AdevAgrees (side := side) :=
  fun _ _ _ premise => nomatch premise

@[trust_claim] theorem gradientRet_agrees {ty : Ty} (value : context ⊢ ty) : ((gradientRet (side := side)) value).AdevAgrees (side := side) := by
  intro environment result loss premise
  refine cut_agrees ?_
  exact valueSite_agrees environment result value
    ((gradientRetSite (side := side)) value environment result loss.toLossData)
    (fun source dual => assumeAlong loss
      (fun curve _ => Admissible side value source.pure (curve zero)) fun admissible =>
        (⟨Interpretation.ret value source.measurable, Generated.ret value dual,
          ADEV.Sound.ret value source dual loss admissible⟩ :
            Built environment result (.ret value) loss))
    (fun node built => GradientNode.Agrees node.val built)
    (fun _ _ admissible => ⟨admissible, rfl, rfl⟩) premise

@[trust_claim] theorem gradientRealFn_agrees (function : RealFunction) (argument : context ⊢ ℝ) :
    ((gradientRealFn (side := side)) function argument).AdevAgrees (side := side) := by
  intro environment result loss premise
  refine cut_agrees ?_
  exact valueSite_agrees environment .real argument
    ((gradientRealFnSite (side := side)) function argument environment result loss.toLossData)
    (fun source dual => assumeAlong loss
      (fun curve dualInput => Admissible side argument source.pure (curve zero) ∧
        RealFunction.Smooth function ((dualValue argument).eval base dual.pure dualInput).1)
      fun smooth =>
        (⟨Interpretation.realFn function argument source.measurable,
          Generated.realFn (environment := environment) function argument dual,
          ADEV.Sound.realFn function argument source dual loss smooth⟩ :
            Built environment result (.realFn function argument) loss))
    (fun node built => GradientNode.Agrees node.val built)
    (fun _ _ smooth => ⟨smooth, rfl, rfl⟩) premise

@[trust_claim] theorem gradientPrim_agrees : (primitive : Prim) → (arguments : Args context primitive.parameters) →
    ((gradientPrim (side := side)) primitive arguments).AdevAgrees (side := side)
  | .uniform, .argsNil => fun _ _ _ premise => ⟨.inr premise, rfl, rfl⟩
  | .categorical _ _ _, _ => fun _ _ _ premise => nomatch premise

@[trust_claim] theorem gradientScore_agrees (weight : context ⊢ ℝ≥0) :
    ((gradientScore (side := side)) weight).AdevAgrees (side := side) := by
  intro environment result loss premise
  refine cut_agrees ?_
  exact valueSite_agrees environment .nnreal weight
    ((gradientScoreSite (side := side)) weight environment result loss.toLossData)
    (fun source dual => assumeAlong loss
      (fun curve _ => Admissible side weight source.pure (curve zero)) fun admissible =>
        (⟨Interpretation.score weight source.measurable,
          Generated.score (environment := environment) weight dual,
          ADEV.Sound.score weight source dual loss admissible⟩ :
            Built environment result (.score weight) loss))
    (fun node built => GradientNode.Agrees node.val built)
    (fun _ _ admissible => ⟨admissible, rfl, rfl⟩) premise

@[trust_claim] theorem gradientLift_agrees {ty : Ty} {inner : context ⊢ Prob ty}
    (plan : NodePlan (gradientNodes (side := side)) inner) (agrees : plan.AdevAgrees (side := side)) :
    ((gradientLift (side := side)) plan).AdevAgrees (side := side) := by
  intro environment result loss premise
  obtain ⟨built, same, sameGenerated⟩ := agrees environment result loss premise
  exact ⟨.inr built, congrArg Interpretation.lift same, sameGenerated⟩

/-- A cast of a gradient premise along equal data keeps the certificate's
interpretation and generated program. -/
@[trust_claim] theorem NodePlan.cast_reconstruct {grade : Grade} {ty : Ty} {program : Code context grade ty}
    (plan : NodePlan (gradientNodes (side := side)) program) {environment : FirstOrderContext context}
    {result : FirstOrder ty} {left right : LossData context result} (same : left = right)
    (premise : (plan environment result left).Premise) :
    ((plan environment result right).reconstruct
        (cast (congrArg (fun data => (plan environment result data).Premise) same) premise)).interpretation =
      ((plan environment result left).reconstruct premise).interpretation ∧
    ((plan environment result right).reconstruct
        (cast (congrArg (fun data => (plan environment result data).Premise) same) premise)).generated =
      ((plan environment result left).reconstruct premise).generated := by
  subst same
  exact ⟨rfl, rfl⟩

/-- Integrability of a bind moves along equal interpretations and generated
programs. -/
@[trust_claim] theorem bindIntegrable_congr {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {sourceCode : Code context left first}
    {continuationCode : Code (first :: context) right ty}
    {source source' : Interpretation environment firstType sourceCode}
    {continuation continuation' :
      Interpretation (FirstOrderContext.cons firstType environment) result continuationCode}
    {sourceGenerated sourceGenerated' : Generated environment firstType}
    {continuationGenerated continuationGenerated' :
      Generated (FirstOrderContext.cons firstType environment) result}
    {data : LossData context result} {domain : Env base context → Prop}
    (sameSource : source = source') (sameContinuation : continuation = continuation')
    (sameSourceGenerated : sourceGenerated = sourceGenerated')
    (sameContinuationGenerated : continuationGenerated = continuationGenerated')
    (holds : AlongRelated (side := side) context domain fun curve dualInput =>
      BindIntegrable source' continuation' sourceGenerated' continuationGenerated' data curve
        dualInput side) :
    AlongRelated (side := side) context domain fun curve dualInput =>
      BindIntegrable source continuation sourceGenerated continuationGenerated data curve
        dualInput side := by
  subst sameSource sameContinuation sameSourceGenerated sameContinuationGenerated
  exact holds

@[trust_claim] theorem gradientPhantom_agrees {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : PhantomSite value) :
    ((gradientPhantom (side := side)) site).AgreesWith (side := side) (phantomBuild site) := by
  intro environment result loss premise
  refine cut_agrees ?_
  exact valueSite_agrees environment .real site.boundary
    (fun boundarySource boundaryDual =>
      valueSite environment result site.thenValue fun thenSource thenDual =>
        valueSite environment result site.elseValue fun elseSource elseDual =>
          (gradientPhantomRule (side := side)) site environment result loss.toLossData
            boundarySource boundaryDual thenSource thenDual elseSource elseDual)
    (fun boundarySource boundaryDual =>
      valueSite environment result site.thenValue fun thenSource thenDual =>
        valueSite environment result site.elseValue fun elseSource elseDual =>
          phantomRule site environment result loss boundarySource boundaryDual thenSource
            thenDual elseSource elseDual)
    (fun node built => GradientNode.Agrees node.val built)
    (fun boundarySource boundaryDual boundaryPremise =>
      valueSite_agrees environment result site.thenValue
        (fun thenSource thenDual =>
          valueSite environment result site.elseValue fun elseSource elseDual =>
            (gradientPhantomRule (side := side)) site environment result loss.toLossData
              boundarySource boundaryDual thenSource thenDual elseSource elseDual)
        (fun thenSource thenDual =>
          valueSite environment result site.elseValue fun elseSource elseDual =>
            phantomRule site environment result loss boundarySource boundaryDual thenSource
              thenDual elseSource elseDual)
        (fun node built => GradientNode.Agrees node.val built)
        (fun thenSource thenDual thenPremise =>
          valueSite_agrees environment result site.elseValue
            (fun elseSource elseDual =>
              (gradientPhantomRule (side := side)) site environment result loss.toLossData
                boundarySource boundaryDual thenSource thenDual elseSource elseDual)
            (fun elseSource elseDual =>
              phantomRule site environment result loss boundarySource boundaryDual thenSource
                thenDual elseSource elseDual)
            (fun node built => GradientNode.Agrees node.val built)
            (fun _ _ admissible => ⟨admissible, rfl, rfl⟩) thenPremise)
        boundaryPremise)
    premise

@[trust_claim] theorem gradientBind_agrees {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (sourcePlan : NodePlan (gradientNodes (side := side)) source)
    (continuationPlan : NodePlan (gradientNodes (side := side)) continuation)
    (sourceAgrees : sourcePlan.AdevAgrees (side := side)) (continuationAgrees : continuationPlan.AdevAgrees (side := side)) :
    ((gradientBind (side := side)) sourcePlan continuationPlan).AdevAgrees (side := side) := by
  show NodePlan.AgreesWith (side := side) _ (adevBuild (.bind source continuation))
  rw [adevBuild]
  unfold gradientBind
  refine phantomOr_related
    (relation := fun plan build => NodePlan.AgreesWith (side := side) plan build)
    (fun site => (gradientPhantom_agrees (side := side)) site) source continuation ?_
  intro environment result loss
  dsimp only
  cases firstOrder? first with
  | none =>
      intro premise
      exact nomatch premise
  | some firstType =>
      unfold refuseComparison
      cases (comparisonScan 1 continuation).comparesBound
      case true =>
        intro premise
        exact nomatch premise
      intro premise
      obtain ⟨⟨continuationPremise, sourcePremise⟩, ⟨integrable⟩⟩ := premise
      obtain ⟨laterPremise, laterSame, laterGenerated⟩ :=
        continuationAgrees (FirstOrderContext.cons firstType.down environment) result
          (loss.weaken first) continuationPremise
      have dataSame : LossData.bind (environment := environment) (firstType := firstType.down)
          loss.toLossData
          ((continuationPlan (FirstOrderContext.cons firstType.down environment) result
            (loss.weaken first).toLossData).reconstruct continuationPremise).interpretation
          ((continuationPlan (FirstOrderContext.cons firstType.down environment) result
            (loss.weaken first).toLossData).reconstruct continuationPremise).generated =
          (Loss.bind (environment := environment) (firstType := firstType.down) loss
            ((adevBuild continuation (FirstOrderContext.cons firstType.down environment) result
              (loss.weaken first)).reconstruct laterPremise).interpretation
            ((adevBuild continuation (FirstOrderContext.cons firstType.down environment) result
              (loss.weaken first)).reconstruct laterPremise).generated
            ((adevBuild continuation (FirstOrderContext.cons firstType.down environment) result
              (loss.weaken first)).reconstruct laterPremise).sound).toLossData :=
        congr (congrArg (fun interpretation generated =>
          LossData.bind (environment := environment) (firstType := firstType.down) loss.toLossData
            interpretation generated) laterSame.symm) laterGenerated.symm
      obtain ⟨castSame, castGenerated⟩ :=
        NodePlan.cast_reconstruct sourcePlan dataSame sourcePremise
      obtain ⟨sourceBuilt, sourceSame, sourceGenerated⟩ :=
        sourceAgrees environment firstType.down _
          (cast (congrArg (fun data => (sourcePlan environment firstType.down data).Premise)
            dataSame) sourcePremise)
      refine cut_agrees ⟨⟨⟨laterPremise, sourceBuilt⟩, ⟨?_⟩⟩, ?_⟩
      · exact (bindIntegrable_congr (side := side)) (sourceSame.trans castSame) laterSame
          (sourceGenerated.trans castGenerated) laterGenerated integrable
      · exact ⟨congr (congrArg (fun sourceInterpretation continuationInterpretation =>
            Interpretation.bind sourceInterpretation continuationInterpretation)
            (sourceSame.trans castSame)) laterSame,
          congr (congrArg (fun sourceGenerated continuationGenerated =>
            Generated.bind sourceGenerated continuationGenerated)
            (sourceGenerated.trans castGenerated)) laterGenerated⟩

@[trust_claim] theorem UnnormalizedMass.cast_mass {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {unnormalized : context ⊢ Measure ty}
    {left right : Interpretation environment result unnormalized} (same : left = right)
    (weights : UnnormalizedMass right) :
    (cast (congrArg (fun interpretation => UnnormalizedMass interpretation) same.symm)
      weights).mass = weights.mass := by
  subst same
  rfl

@[trust_claim] theorem UnnormalizedMass.cast_normalize {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {unnormalized : context ⊢ Measure ty}
    {left right : Interpretation environment result unnormalized} (same : left = right)
    (weights : UnnormalizedMass right) :
    left.normalize (cast (congrArg (fun interpretation => UnnormalizedMass interpretation)
      same.symm) weights).normalizable = right.normalize weights.normalizable := by
  subst same
  rfl

@[trust_claim] theorem gradientNormalize_agrees {ty : Ty} {inner : context ⊢ Measure ty}
    (plan : NodePlan (gradientNodes (side := side)) inner) (agrees : plan.AdevAgrees (side := side)) :
    ((gradientNormalize (side := side)) plan).AdevAgrees (side := side) := by
  intro environment result loss premise
  obtain ⟨innerPremise, weights, mass, massEvidence, ⟨massRelated⟩⟩ := premise
  obtain ⟨built, same, sameGenerated⟩ := agrees environment result loss innerPremise
  refine cut_agrees ⟨⟨built, cast (congrArg (fun interpretation => UnnormalizedMass interpretation)
      same.symm) weights, mass, massEvidence, ⟨?_⟩⟩, ?_⟩
  · rw [UnnormalizedMass.cast_mass same weights]
    exact massRelated
  · exact ⟨UnnormalizedMass.cast_normalize same weights,
      congrArg (fun generated => Generated.normalize generated mass massEvidence) sameGenerated⟩

@[trust_claim] theorem gradientSumCases_agrees {left right ty : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right) {first : Code (left :: context) grade ty}
    {second : Code (right :: context) grade ty} (firstPlan : NodePlan (gradientNodes (side := side)) first)
    (secondPlan : NodePlan (gradientNodes (side := side)) second) (firstAgrees : firstPlan.AdevAgrees (side := side))
    (secondAgrees : secondPlan.AdevAgrees (side := side)) :
    ((gradientSumCases (side := side)) scrutinee firstPlan secondPlan).AdevAgrees (side := side) := by
  intro environment result loss
  rw [adevBuild]
  unfold gradientSumCases
  cases firstOrder? left <;> cases firstOrder? right
  · intro premise
    exact nomatch premise
  · intro premise
    exact nomatch premise
  · intro premise
    exact nomatch premise
  rename_i leftType rightType
  intro premise
  obtain ⟨⟨firstPremise, secondPremise⟩, valuePremise⟩ := premise
  obtain ⟨firstBuilt, firstSame, firstGenerated⟩ := firstAgrees
    (FirstOrderContext.cons leftType.down environment) result (loss.weaken left) firstPremise
  obtain ⟨secondBuilt, secondSame, secondGenerated⟩ := secondAgrees
    (FirstOrderContext.cons rightType.down environment) result (loss.weaken right) secondPremise
  let firstB := (adevBuild first (FirstOrderContext.cons leftType.down environment) result
    (loss.weaken left)).reconstruct firstBuilt
  let secondB := (adevBuild second (FirstOrderContext.cons rightType.down environment) result
    (loss.weaken right)).reconstruct secondBuilt
  have agrees := valueSite_agrees environment (.sum leftType.down rightType.down) scrutinee
    ((gradientCasesSite (side := side)) leftType.down rightType.down scrutinee loss.toLossData
      ((firstPlan (FirstOrderContext.cons leftType.down environment) result
        (loss.weaken left).toLossData).reconstruct firstPremise)
      ((secondPlan (FirstOrderContext.cons rightType.down environment) result
        (loss.weaken right).toLossData).reconstruct secondPremise))
    (fun source dual => assumeAlong loss
      (fun curve _ => Admissible side scrutinee source.pure (curve zero)) fun admissible =>
        (⟨Interpretation.sumCases leftType.down rightType.down scrutinee source.measurable
            firstB.interpretation secondB.interpretation,
          Generated.sumCases (environment := environment) leftType.down rightType.down scrutinee
            dual firstB.generated secondB.generated,
          ADEV.Sound.sumCases leftType.down rightType.down scrutinee source dual loss admissible
            firstB.sound secondB.sound⟩ :
          Built environment result (.sumCases scrutinee first second) loss))
    (fun node built => GradientNode.Agrees node.val built)
    (fun source dual admissible => ⟨admissible,
      congr (congrArg (fun firstBranch secondBranch =>
          Interpretation.sumCases leftType.down rightType.down scrutinee source.measurable
            firstBranch secondBranch) firstSame) secondSame,
      congr (congrArg (fun firstBranch secondBranch =>
          Generated.sumCases (environment := environment) leftType.down rightType.down scrutinee
            dual firstBranch secondBranch) firstGenerated) secondGenerated⟩)
    valuePremise
  obtain ⟨builtPremise, holds⟩ := agrees
  exact cut_agrees ⟨⟨⟨firstBuilt, secondBuilt⟩, builtPremise⟩, holds⟩

variable {grade : Grade} {ty : Ty} {program : Code context grade ty}
  (family : ContributionFamily
    (CutSite (AnswerPolicy.expandAll (adevHandlers (side := side)) PUnit.unit).cut program) siteCarrier
    (SiteBinding (gradientNodes (side := side))))

/-- Expansion under the standard gradient agrees with the ADEV fold when the
children's plans do. -/
@[trust_claim] theorem expandPlan_agrees {recurse : OccurrencePlan (nodes := (gradientNodes (side := side))) program}
    (children : ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (recurse code occurrence).AdevAgrees (side := side)) :
    ∀ {context' grade' ty'} (code : Code context' grade' ty') occurrence,
      (expandPlan (adevHandlers (side := side)) (AnswerPolicy.expandAll (adevHandlers (side := side)) PUnit.unit) recurse code
        occurrence).AdevAgrees (side := side)
  | _, _, _, .ret value, _ => (gradientRet_agrees (side := side)) value
  | _, _, _, .realFn function argument, _ => (gradientRealFn_agrees (side := side)) function argument
  | _, _, _, .prim primitive arguments, _ => (gradientPrim_agrees (side := side)) primitive arguments
  | _, _, _, .lift inner, occurrence =>
      (gradientLift_agrees (side := side)) _ (children inner occurrence.lift)
  | _, _, _, .bind source continuation, occurrence =>
      (gradientBind_agrees (side := side)) _ _ (children source occurrence.bindSource)
        (children continuation occurrence.bindContinuation)
  | _, _, _, .score weight, _ => (gradientScore_agrees (side := side)) weight
  | _, _, _, .normalize inner, occurrence =>
      (gradientNormalize_agrees (side := side)) _ (children inner occurrence.normalize)
  | _, _, _, .sumCases scrutinee first second, occurrence =>
      (gradientSumCases_agrees (side := side)) scrutinee _ _ (children first occurrence.sumFirst)
        (children second occurrence.sumSecond)
  | _, _, _, .superpose _ _, _ => (refuse_agrees (side := side)) adevSuperposeRule
  | _, _, _, .mem _ _, _ => (refuse_agrees (side := side)) adevMemRule
  | _, _, _, .vmap _ _, _ => (refuse_agrees (side := side)) adevMapRule
  | _, _, _, .force _, _ => (refuse_agrees (side := side)) forceRule
  | _, _, _, .recur body, _ => by
      simp only [expandPlan]
      cases recognize? body
      · exact (refuse_agrees (side := side)) _
      · exact (refuse_agrees (side := side)) _

/-- The expanding fold agrees with the ADEV fold at every fuel. -/
@[trust_claim] theorem fold_agrees : ∀ fuel {context' grade' ty'} (code : Code context' grade' ty') occurrence,
    (fold (adevHandlers (side := side)) (AnswerPolicy.expandAll (adevHandlers (side := side)) PUnit.unit) family fuel code
      occurrence).AdevAgrees (side := side)
  | 0, _, _, _, _, _ => fun _ _ _ premise => nomatch premise
  | fuel + 1, _, _, _, code, occurrence =>
      (expandPlan_agrees (side := side)) (fold_agrees fuel) code occurrence

end Agreement

/-- The standard gradient under the expanding policy asks what the directional
ADEV plan asks. Every discharged `Need` gives a premise of `adevPlan`, and the
two delivered estimators are one program. -/
@[trust_claim] theorem adev_expand_agrees {θ : Ty} (euclidean : Euclidean θ) (valid : θ.denote base → Prop)
    {grade : Grade} (program : Code [θ] grade (ty% ℝ))
    (family : ContributionFamily
      (CutSite (AnswerPolicy.expandAll adevHandlers PUnit.unit).cut program) siteCarrier
      (SiteBinding gradientNodes))
    (need : (answerPlan adevHandlers (AnswerPolicy.expandAll adevHandlers PUnit.unit) program
      (RequestForm.qualified (RequestKind.gradient euclidean valid)
        (churchDirectionalFamily euclidean valid) estimatesJet)
      (gradientRoot euclidean valid program) family).Premise) :
    ∃ premise : (ADEV.adevPlan euclidean valid program).Premise,
      ((ADEV.adevPlan euclidean valid program).reconstruct premise).exhibit =
        ((answerPlan adevHandlers (AnswerPolicy.expandAll adevHandlers PUnit.unit) program
          (RequestForm.qualified (RequestKind.gradient euclidean valid)
            (churchDirectionalFamily euclidean valid) estimatesJet)
          (gradientRoot euclidean valid program) family).reconstruct need).exhibit := by
  obtain ⟨⟨rootNeed⟩, premise⟩ := need
  obtain ⟨built, _, sameGenerated⟩ := fold_agrees family (program.size + 1) program .here
    euclidean.parameter_context .real (ADEV.Loss.identity [θ] (ADEV.validDomain valid)) premise
  exact ⟨⟨built, ⟨rootNeed ((ADEV.adevBuild program euclidean.parameter_context .real
      (ADEV.Loss.identity [θ] (ADEV.validDomain valid))).reconstruct built).interpretation⟩⟩,
    congrArg (ADEV.estimator euclidean) sameGenerated⟩

end RePPL.Ag.Reflection
