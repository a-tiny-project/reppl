module

public import RePPL.Inference.Exact.Integration.Relation
public import RePPL.Ch.Syntax.Binding.Renaming
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Registered blocks

The translation reads a bind's body node by node. Some library code has no
such reading: a sampler whose decoder reads its draw through tensor nodes the
translation refuses, for instance. Its library registers a `Block`, a reader of
the bind bodies it recognizes, which answers with the body's code read whole.
The translation reads a body by the registered blocks (`Blocks`) before it
reads it node by node, so it names no library sampler.

A block reads a body renamed under the bind's binder as it reads the body, and
answers with its code renamed (`rename`). That the block's code is safe and
related to the body is stated with the fundamental theorem.
-/

namespace RePPL.Inference.Exact.Integration.Block

open RePPL.Ch

/-- A context map carried to translated contexts. -/
@[trust_claim] def integratorRenaming :
    {source target : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source target →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var (Relation.integratorContext source) ty →
      Syntax.Core.Var (Relation.integratorContext target) ty
  | [], _, _, _, boundVar => nomatch boundVar
  | _ :: _, _, rename, _, .head => Relation.integratorVar (rename .head)
  | _ :: _, _, rename, _, .tail boundVar =>
      integratorRenaming (fun boundVar => rename (.tail boundVar)) boundVar

@[trust_claim] theorem integratorRenaming_var {source target : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty) :
    ∀ rename : Syntax.Binding.Renaming source target,
      integratorRenaming rename (Relation.integratorVar boundVar) =
        Relation.integratorVar (rename boundVar) := by
  induction boundVar with
  | head => intro rename; rfl
  | tail boundVar induction => intro rename; exact induction _

@[trust_claim] theorem integratorRenaming_skip {bound : Syntax.Type.Ty} :
    {source target : Syntax.Core.Ctx} →
      (rename : Syntax.Binding.Renaming source target) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var (Relation.integratorContext source) ty) →
      integratorRenaming (fun boundVar => Syntax.Core.Var.tail (other := bound) (rename boundVar))
          boundVar = .tail (integratorRenaming rename boundVar)
  | [], _, _, _, boundVar => nomatch boundVar
  | _ :: _, _, _, _, .head => rfl
  | _ :: _, _, rename, _, .tail boundVar =>
      integratorRenaming_skip (fun boundVar => rename (.tail boundVar)) boundVar

@[trust_claim] theorem integratorRenaming_lift {source target : Syntax.Core.Ctx}
    {bound : Syntax.Type.Ty} (rename : Syntax.Binding.Renaming source target) :
    @integratorRenaming (bound :: source) (bound :: target) (Syntax.Binding.Renaming.lift rename) =
      @Syntax.Binding.Renaming.lift (Relation.integratorContext source)
        (Relation.integratorContext target) (Relation.integrator bound)
        (integratorRenaming rename) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact integratorRenaming_skip rename boundVar

/-- A registered reader of the bind bodies a library's code has, answering with
the body's code read whole. -/
structure _root_.RePPL.Inference.Exact.Integration.Block where
  /-- The code of a bind's body, where the block reads the body. -/
  code? : {context : Syntax.Core.Ctx} → {bound : Syntax.Type.Ty} → {grade : Syntax.Type.Grade} → {result : Syntax.Type.Ty} →
    Syntax.Core.Phrase (bound :: context) (.code grade result) →
    Option (Syntax.Core.Phrase (Relation.integratorContext (bound :: context)) (.val (Relation.integrator (.thunk grade result))))
  /-- A body renamed under the binder reads as the body, with its code renamed. -/
  rename : ∀ {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (rename : Syntax.Binding.Renaming source target) (body : Syntax.Core.Phrase (bound :: source) (.code grade result)),
    code? (body.rename (Syntax.Binding.Renaming.lift rename)) =
      (code? body).map fun code => code.rename (integratorRenaming (Syntax.Binding.Renaming.lift rename))

/-- The blocks the translation reads bind bodies by, in the order it tries them. -/
class Blocks where
  list : List Block

@[instance_reducible] def Blocks.empty : Blocks := ⟨[]⟩

@[instance_reducible] def Blocks.singleton (block : Block) : Blocks := ⟨[block]⟩

@[instance_reducible] def Blocks.append (left right : Blocks) : Blocks := ⟨left.list ++ right.list⟩

/-- The code the first registered block that reads the body answers with. -/
def Blocks.code? [blocks : Blocks] {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result)) :
    Option (Syntax.Core.Phrase (Relation.integratorContext (bound :: context))
      (.val (Relation.integrator (.thunk grade result)))) :=
  blocks.list.findSome? fun block => block.code? body

theorem Blocks.code?_append (left right : Blocks) {context : Syntax.Core.Ctx}
    {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result)) :
    @Blocks.code? (Blocks.append left right) _ _ _ _ body =
      match @Blocks.code? left _ _ _ _ body with
      | some code => some code
      | none => @Blocks.code? right _ _ _ _ body := by
  unfold Blocks.code?
  change (left.list ++ right.list).findSome? _ = _
  induction left.list with
  | nil => rfl
  | cons block rest induction =>
      simp only [List.cons_append, List.findSome?]
      cases block.code? body with
      | none => exact induction
      | some _ => rfl

theorem Blocks.code?_rename [blocks : Blocks] {source target : Syntax.Core.Ctx}
    {bound : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (rename : Syntax.Binding.Renaming source target)
    (body : Syntax.Core.Phrase (bound :: source) (.code grade result)) :
    Blocks.code? (body.rename (Syntax.Binding.Renaming.lift rename)) =
      (Blocks.code? body).map fun code =>
        code.rename (integratorRenaming (Syntax.Binding.Renaming.lift rename)) := by
  unfold Blocks.code?
  induction blocks.list with
  | nil => rfl
  | cons block rest induction =>
      simp only [List.findSome?, block.rename rename body]
      cases block.code? body with
      | none => exact induction
      | some _ => rfl

end RePPL.Inference.Exact.Integration.Block
