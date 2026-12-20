module

public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Syntax.Binding.Call
meta import Trust.Claim

/-!
# Calls on safe regions

A call's arguments are safe on a region when the value each variable gets is
(`AssignmentSafe`): each written value, and each image of the base
(`AssignmentSafe.cons`, `AssignmentSafe.base`). Safe arguments read a point of
the region as an environment of the callee (`AssignmentSafe.map`): the written
values' meanings, one after another, over the base's (`AssignmentSafe.map_cons`).

CALL. A callee safe on a region, called at arguments safe on a target region
whose environments land in the callee's, is safe on the target region, and
there it means the callee at the arguments' environment (`call_safe`). The
callee is any phrase and the arguments are any number of values over any base,
so one statement serves a closed program, a family read in its caller's
context and a callee a theorem takes as a parameter. Everywhere, the call at an
environment is the callee at the arguments read there (`call_at`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Binding (Assignment)

/-- Arguments safe on a region: the value each variable gets is safe there. -/
def AssignmentSafe {source target : Syntax.Core.Ctx} (arguments : Assignment target source)
    (region : Region target) : Prop :=
  ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
    Safe (arguments.get boundVar) region

namespace AssignmentSafe

variable {source target : Syntax.Core.Ctx} {region : Region target}
  {arguments : Assignment target source}

/-- A base whose images are safe is safe. -/
theorem base {images : Syntax.Binding.Substitution source target}
    (safe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (images boundVar) region) : AssignmentSafe (.base images) region :=
  fun boundVar => safe boundVar

/-- No arguments are safe on every region. -/
theorem nil : AssignmentSafe (Assignment.nil : Assignment target []) region :=
  fun boundVar => nomatch boundVar

/-- Every variable passed as itself is safe on every region. -/
theorem id {context : Syntax.Core.Ctx} {region : Region context} :
    AssignmentSafe (Assignment.id : Assignment context context) region :=
  fun boundVar => Safe.var boundVar

/-- A safe value written over safe arguments is safe. -/
theorem cons {bound : Syntax.Type.Ty} {value : Syntax.Core.Val target bound}
    {rest : Assignment target source} (head : Safe value region)
    (tail : AssignmentSafe rest region) : AssignmentSafe (.cons value rest) region :=
  Assignment.forall_cons (motive := fun _ _ image => Safe image region) head
    fun boundVar => tail boundVar

/-- Safe arguments, as the images of their substitution. -/
theorem images (safe : AssignmentSafe arguments region) :
    Substitution.SafeKit.substitution.Images arguments.substitution region :=
  Substitution.SafeKit.Images.ofSafe fun boundVar => safe boundVar

/-- Arguments safe on a region are safe on a smaller one. -/
theorem restrict (safe : AssignmentSafe arguments region) {smaller : Region target}
    (included : ∀ point, smaller point → region point) : AssignmentSafe arguments smaller :=
  fun boundVar => safe_restrict _ included (safe boundVar)

/-- The callee's environment at a point of the region: each variable read as
the meaning of its argument. -/
noncomputable def map (safe : AssignmentSafe arguments region) :
    Hom region.space (Space.Types.environment source) :=
  safe.images.map

theorem lookup_map (safe : AssignmentSafe arguments region) {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var source ty) (point : region.space.Carrier) :
    Space.Types.lookup boundVar (safe.map point) =
      meaningOn (arguments.get boundVar) region (safe boundVar) point :=
  safe.images.lookup_map boundVar point

/-- A written value's meaning heads the callee's environment. -/
theorem map_cons {bound : Syntax.Type.Ty} {value : Syntax.Core.Val target bound}
    {rest : Assignment target source} (head : Safe value region)
    (tail : AssignmentSafe rest region) (point : region.space.Carrier) :
    map (arguments := .cons value rest) (cons head tail) point =
      (meaningOn value region head point, tail.map point) := by
  have whole : AssignmentSafe (.cons value rest) region := cons head tail
  refine Substitution.environment_ext _ _ fun {ty} boundVar => ?_
  cases boundVar with
  | head => exact lookup_map whole .head point
  | tail boundVar =>
      exact (lookup_map whole (.tail boundVar) point).trans (lookup_map tail boundVar point).symm

end AssignmentSafe

variable {source target : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}

/-- CALL. A callee safe on a region, called at arguments safe on a target
region whose environments land in the callee's, is safe there, with the
callee's meaning at the arguments' environment. -/
theorem call_safe (callee : Syntax.Core.Phrase source judgment)
    {arguments : Assignment target source} {region : Region source} {targetRegion : Region target}
    (safeArguments : AssignmentSafe arguments targetRegion)
    (maps : ∀ point, region (safeArguments.map point)) (safe : Safe callee region) :
    ∃ called : Safe (callee.call arguments) targetRegion,
      ∀ point,
        meaningOn (callee.call arguments) targetRegion called point =
          meaningOn callee region safe ⟨safeArguments.map point, maps point⟩ :=
  Substitution.subst_safe callee arguments.substitution safeArguments.images maps safe

/-- Everywhere, a call at an environment is its callee at the arguments read
there. -/
theorem Meaning.call_at (callee : Syntax.Core.Phrase source judgment)
    (safe : Safe callee Measure.Set.univ) {arguments : Assignment target source}
    (safeArguments : AssignmentSafe arguments Measure.Set.univ)
    (called : Safe (callee.call arguments) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    Meaning.meaning (callee.call arguments) called input =
      Meaning.meaning callee safe (safeArguments.map ⟨input, trivial⟩) :=
  Meaning.subst_at callee safe arguments.substitution (fun boundVar => safeArguments boundVar)
    called input _ fun boundVar =>
      (Meaning.meaning_apply _ _ input).trans (safeArguments.lookup_map boundVar ⟨input, trivial⟩).symm

end RePPL.Ch.Meaning.Safe
