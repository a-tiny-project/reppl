module

public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Syntax.Binding.Call

/-!
# Safe images of built substitutions

SUBSTITUTION asks that every variable's image be safe everywhere. A
substitution built from the combinators answers that by its construction: the
empty one has no variable (`closed`), the identity sends each variable to
itself (`id`), a single replacement is safe when the replaced value is
(`single`), a lifted one when the one beneath it is (`lift`), and a composite
when both parts are (`comp`). The proof's size follows the substitution's
construction, and no variable of the context is named.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Images

open Probability

variable {source middle target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}

/-- The empty context has no variable to send. -/
theorem closed {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var [] ty) :
    Safe (Syntax.Binding.Substitution.empty (target := target) boundVar) Measure.Set.univ :=
  nomatch boundVar

/-- The identity sends each variable to itself. -/
theorem id {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var target ty) :
    Safe (Syntax.Binding.Substitution.id boundVar) Measure.Set.univ :=
  Safe.var boundVar

/-- A single replacement is safe when the replaced value is. -/
theorem single {replacement : Syntax.Core.Val target bound}
    (safe : Safe replacement Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: target) ty),
      Safe (Syntax.Binding.Substitution.single replacement boundVar) Measure.Set.univ
  | _, .head => safe
  | _, .tail boundVar => Safe.var boundVar

/-- A lifted substitution is safe when the one beneath the binder is. -/
theorem lift {substitution : Syntax.Binding.Substitution source target}
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty),
      Safe (Syntax.Binding.Substitution.lift (bound := bound) substitution boundVar) Measure.Set.univ
  | _, .head => Safe.var .head
  | _, .tail boundVar => Safe.rename _ (Syntax.Binding.Renaming.weaken bound) (images boundVar)

/-- A composite is safe when both of its parts are. -/
theorem comp {first : Syntax.Binding.Substitution source middle}
    {second : Syntax.Binding.Substitution middle target}
    (firstImages : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (first boundVar) Measure.Set.univ)
    (secondImages : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var middle ty),
      Safe (second boundVar) Measure.Set.univ)
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty) :
    Safe (Syntax.Binding.Substitution.comp first second boundVar) Measure.Set.univ :=
  Safe.subst _ second secondImages (firstImages boundVar)

/-- A base assignment's substitution is safe when its base substitution is. -/
theorem assignment_base {images : Syntax.Binding.Substitution source target}
    (safe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (images boundVar) Measure.Set.univ)
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty) :
    Safe ((Syntax.Binding.Assignment.base images).substitution boundVar) Measure.Set.univ :=
  safe boundVar

/-- The empty assignment has no variable to send. -/
theorem assignment_nil {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var [] ty) :
    Safe ((Syntax.Binding.Assignment.nil (target := target)).substitution boundVar)
      Measure.Set.univ :=
  nomatch boundVar

/-- The identity assignment sends each variable to itself. -/
theorem assignment_id {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var target ty) :
    Safe ((Syntax.Binding.Assignment.id (context := target)).substitution boundVar)
      Measure.Set.univ :=
  Safe.var boundVar

/-- A cons assignment is safe when its tail assignment and head value are. -/
theorem assignment_cons {value : Syntax.Core.Val target bound}
    {rest : Syntax.Binding.Assignment target source}
    (tailSafe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (rest.substitution boundVar) Measure.Set.univ)
    (headSafe : Safe value Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty),
      Safe ((Syntax.Binding.Assignment.cons value rest).substitution boundVar) Measure.Set.univ
  | _, .head => headSafe
  | _, .tail boundVar => tailSafe boundVar

end RePPL.Ch.Meaning.Safe.Images
