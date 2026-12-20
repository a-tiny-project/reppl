module

public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Substitution
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Substituted

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning Probability

variable {Γ Δ : Ctx} {a ty : Ty} {judgment : Judgment}

@[safe_rule] theorem push_safe {substitution : Substitution Γ Δ} {value : Val Δ a}
    {region : Safe.Region Δ} {boundVar : Var (a :: Γ) ty} (valueSafe : Safe value region)
    (imagesSafe : ∀ {ty : Ty} (boundVar : Var Γ ty), Safe (substitution boundVar) region) :
    Safe (Substitution.push @substitution value boundVar) region := by
  cases boundVar with
  | head => exact valueSafe
  | tail boundVar => exact imagesSafe boundVar

@[safe_rule] theorem call_safe {callee : Phrase Γ judgment} {substitution : Substitution Γ Δ}
    {region : Safe.Region Δ} (calleeSafe : Safe callee Measure.Set.univ)
    (imagesSafe : ∀ {ty : Ty} (boundVar : Var Γ ty), Safe (substitution boundVar) region) :
    Safe (callee.subst @substitution) region :=
  (Substitution.subst_safe callee substitution (Substitution.SafeKit.Images.ofSafe imagesSafe)
    (fun _ => trivial) calleeSafe).1

@[safe_rule] theorem phraseCall_safe {callee : Phrase Γ judgment} {arguments : Assignment Δ Γ}
    {region : Safe.Region Δ} (calleeSafe : Safe callee Measure.Set.univ)
    (imagesSafe : ∀ {ty : Ty} (boundVar : Var Γ ty), Safe (arguments.substitution boundVar) region) :
    Safe (callee.call arguments) region :=
  call_safe calleeSafe imagesSafe

@[safe_rule] theorem assignmentCons_safe {value : Val Δ a} {rest : Assignment Δ Γ}
    {region : Safe.Region Δ} {boundVar : Var (a :: Γ) ty} (valueSafe : Safe value region)
    (restSafe : ∀ {ty : Ty} (boundVar : Var Γ ty), Safe (rest.substitution boundVar) region) :
    Safe ((Assignment.cons value rest).substitution boundVar) region := by
  cases boundVar with
  | head => exact valueSafe
  | tail boundVar => exact restSafe boundVar

@[safe_rule] theorem assignmentBase_safe {images : Substitution Γ Δ}
    {region : Safe.Region Δ} {boundVar : Var Γ ty}
    (imagesSafe : ∀ {ty : Ty} (boundVar : Var Γ ty), Safe (images boundVar) region) :
    Safe ((Assignment.base images).substitution boundVar) region :=
  imagesSafe boundVar

@[safe_rule] theorem assignmentSubst_safe {middle : Ctx} {arguments : Assignment middle Γ}
    {after : Substitution middle Δ} {region : Safe.Region Δ} {boundVar : Var Γ ty}
    (firstSafe : Safe (arguments.substitution boundVar) Measure.Set.univ)
    (secondSafe : ∀ {ty : Ty} (boundVar : Var middle ty), Safe (after boundVar) region) :
    Safe ((arguments.subst after).substitution boundVar) region := by
  rw [Assignment.substitution_apply, Assignment.get_subst]
  exact call_safe firstSafe secondSafe

@[safe_rule] theorem single_safe {value : Val Δ a} {region : Safe.Region Δ}
    {boundVar : Var (a :: Δ) ty} (valueSafe : Safe value region) :
    Safe (Substitution.single value boundVar) region := by
  cases boundVar with
  | head => exact valueSafe
  | tail boundVar => exact Safe.var boundVar

@[safe_rule] theorem comp_safe {middle : Ctx}
    {first : Substitution Γ middle} {second : Substitution middle Δ}
    {region : Safe.Region Δ} {boundVar : Var Γ ty}
    (firstSafe : Safe (first boundVar) Measure.Set.univ)
    (secondSafe : ∀ {ty : Ty} (boundVar : Var middle ty), Safe (second boundVar) region) :
    Safe (Substitution.comp first second boundVar) region :=
  call_safe firstSafe secondSafe

end RePPL.Ch.Meaning.Safe.Substituted
