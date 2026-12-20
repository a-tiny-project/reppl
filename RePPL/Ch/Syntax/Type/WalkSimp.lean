module
public meta import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.Tactic.Simp.RegisterCommand


@[expose] public section

namespace RePPL.Ch.Syntax.Type.WalkSimp

/-- The equations of `Phrase.walk` and `Phrase.walkLazy`, one per constructor
each, which `RePPL.Ch.Syntax.Walk` declares. -/
register_simp_attr phrase_walk

/-- The constructor equations of `TyFold.walk`, `walkFields` and `walkList`, and
of their `Lazy` forms, one per constructor each, which `RePPL.Ch.Syntax.Type.Fold`
declares. -/
register_simp_attr ty_walk

end RePPL.Ch.Syntax.Type.WalkSimp
