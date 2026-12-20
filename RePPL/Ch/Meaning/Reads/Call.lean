module

public import RePPL.Ch.Meaning.Reads
public import RePPL.Ch.Syntax.Binding.Call
meta import Trust.Claim

/-!
# Readings of calls

A call reads at the environment its arguments read as: `AssignmentReads` says each
variable's value reads as that environment's entry, and `Reads.call` reads the
call on any region that environment sends into the callee's. The callee need
not read everywhere, so a callee safe only at some arguments is called where
its arguments are such.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel
open Safe (Region)

variable {judgment : Syntax.Core.Judgment}

variable {source target : Syntax.Core.Ctx}

/-- An assignment reads on a region as an environment of the callee's context:
each variable's value reads as that environment's entry. -/
@[trust_claim] def AssignmentReads (arguments : Syntax.Binding.Assignment target source)
    (region : Region target)
    (environment : Hom region.space (Space.Types.environment source)) : Prop :=
  ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
    Reads (arguments.get boundVar) region (Hom.comp (Space.Types.lookup boundVar) environment)

namespace AssignmentReads

variable {region : Region target}

/-- A base substitution reads as an environment its images read the entries of. -/
@[trust_claim] theorem base {images : Syntax.Binding.Substitution source target}
    {environment : Hom region.space (Space.Types.environment source)}
    (reads : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Reads (images boundVar) region (Hom.comp (Space.Types.lookup boundVar) environment)) :
    AssignmentReads (.base images) region environment :=
  fun boundVar => reads boundVar

/-- No arguments read as the empty environment. -/
@[trust_claim] theorem nil (region : Region target) :
    AssignmentReads Syntax.Binding.Assignment.nil region (Space.terminate region.space) :=
  fun boundVar => nomatch boundVar

/-- Every variable passed as itself reads as the caller's environment. -/
@[trust_claim] theorem id (region : Region target) :
    AssignmentReads Syntax.Binding.Assignment.id region region.inclusion :=
  fun boundVar => Reads.var boundVar region

/-- Variables passed along a renaming read as the caller's environment renamed. -/
@[trust_claim] theorem ofRenaming (contextMap : Syntax.Binding.Renaming source target)
    (region : Region target) :
    AssignmentReads (.base (Syntax.Binding.Substitution.ofRenaming contextMap)) region
      (Hom.comp (Space.Renaming.renameEnvironment contextMap) region.inclusion) :=
  fun boundVar => (Reads.var (contextMap boundVar) region).congr fun point =>
    (Space.Traversal.lookup_assemble
      (fun boundVar => Space.Types.lookup (contextMap boundVar)) boundVar
      (region.inclusion point)).symm

/-- A written value over an assignment reads as its reading paired with the
assignment's environment. -/
@[trust_claim] theorem cons {bound : Syntax.Type.Ty} {value : Syntax.Core.Val target bound}
    {rest : Syntax.Binding.Assignment target source}
    {valueReading : Hom region.space (Space.Types.space bound)}
    {environment : Hom region.space (Space.Types.environment source)}
    (valueReads : Reads value region valueReading)
    (restReads : AssignmentReads rest region environment) :
    AssignmentReads (.cons value rest) region (Space.pair valueReading environment) :=
  fun boundVar =>
    match boundVar with
    | .head => valueReads.congr fun _ => rfl
    | .tail boundVar => (restReads boundVar).congr fun _ => rfl

end AssignmentReads

/-- Interpret a call by evaluating the callee's reading in the environment
supplied by the arguments. These environments must lie in the region where the
reading holds. -/
@[trust_claim] theorem Reads.call {callee : Syntax.Core.Phrase source judgment}
    {calleeRegion : Region source}
    {reading : Hom calleeRegion.space (Space.Values.judgmentSpace judgment)}
    (calleeReads : Reads callee calleeRegion reading)
    {arguments : Syntax.Binding.Assignment target source} {region : Region target}
    {environment : Hom region.space (Space.Types.environment source)}
    (argumentsRead : AssignmentReads arguments region environment)
    (maps : ∀ point, calleeRegion (environment point)) :
    Reads (callee.call arguments) region
      (Hom.comp reading (environment.subtypeLift calleeRegion maps)) := by
  have images : Safe.Substitution.SafeKit.substitution.Images arguments.substitution region :=
    Safe.Substitution.SafeKit.Images.ofSafe fun boundVar => (argumentsRead boundVar).safe
  have same : ∀ point, images.map point = environment point := fun point =>
    Safe.Substitution.environment_ext _ _ fun boundVar =>
      (images.lookup_map boundVar point).trans ((argumentsRead boundVar).apply _ point)
  obtain ⟨substituted, equal⟩ :=
    Safe.Substitution.subst_safe callee arguments.substitution images
      (fun point => (same point) ▸ maps point) calleeReads.safe
  exact ⟨substituted, fun point => (equal point).trans
    ((calleeReads.apply calleeReads.safe _).trans (congrArg reading (Subtype.ext (same point))))⟩

end RePPL.Ch.Meaning
