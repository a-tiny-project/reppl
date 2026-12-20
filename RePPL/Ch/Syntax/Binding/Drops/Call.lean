module

public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Binding.Drops

@[expose] public section

/-! # Calls beneath a thinning

A call without some of its caller's variables is the call of its callee,
without the variables the thinning of the callee's context erases, at the
arguments without them (`Drops.call`). The arguments are related one written
value at a time: a value the callee keeps is related beneath the caller's
thinning (`AssignmentDrops.cons`); a value for a variable the callee erases may
be any variable the caller's thinning erases (`AssignmentDrops.consDropped`);
and a base is related as a substitution (`AssignmentDrops.base`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Drops

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

variable {S S' T T' : Ctx} {s : Thin S S'} {t : Thin T T'}

/-- `erased` is `arguments` beneath the thinnings `s` of the callee's context
and `t` of the caller's. -/
def AssignmentDrops (s : Thin S S') (t : Thin T T') (arguments : Assignment T S)
    (erased : Assignment T' S') : Prop :=
  SubstDrops S S' T T' s t arguments.substitution erased.substitution

namespace AssignmentDrops

/-- A base is related as a substitution. -/
theorem base {σ : Substitution S T} {σ' : Substitution S' T'}
    (related : SubstDrops S S' T T' s t σ σ') : AssignmentDrops s t (.base σ) (.base σ') :=
  related

/-- A written value the callee keeps is related beneath the caller's thinning. -/
theorem cons {bound : Ty} {x : Phrase T (.val bound)} {x' : Phrase T' (.val bound)}
    {rest : Assignment T S} {rest' : Assignment T' S'} (tail : AssignmentDrops s t rest rest')
    (head : Drops T T' t _ x x') :
    AssignmentDrops (.keep S S' bound s) t (.cons x rest) (.cons x' rest') := by
  unfold AssignmentDrops
  rw [Assignment.substitution_cons, Assignment.substitution_cons]
  exact .push _ _ _ _ _ _ _ _ _ _ _ tail head

/-- A variable the callee erases may be written any variable the caller's
thinning erases. -/
theorem consDropped {bound : Ty} {v : Var T bound} {rest : Assignment T S}
    {rest' : Assignment T' S'} (tail : AssignmentDrops s t rest rest')
    (dropped : VarDropped T T' t bound v) :
    AssignmentDrops (.drop S S' bound s) t (.cons (.var v) rest) rest' := by
  unfold AssignmentDrops
  rw [Assignment.substitution_cons]
  exact .pushDropped _ _ _ _ _ _ _ _ _ _ tail dropped

end AssignmentDrops

/-- A map that is an assignment's substitution is related as the assignment is. -/
theorem SubstDrops.of_assignment {σ : Substitution S T} {a : Assignment T S} {a' : Assignment T' S'}
    (same : @σ = @Assignment.substitution S T a) (related : AssignmentDrops s t a a') :
    SubstDrops S S' T T' s t σ a'.substitution := by
  subst same
  exact related

/-- **A call beneath a thinning** is the call of its callee beneath the
thinning of the callee's context, at the arguments beneath both. -/
theorem call {judgment : Judgment} {p : Phrase S judgment} {p' : Phrase S' judgment}
    {a : Assignment T S} {a' : Assignment T' S'} (arguments : AssignmentDrops s t a a')
    (callee : Drops S S' s judgment p p') : Drops T T' t judgment (p.call a) (p'.call a') :=
  Drops.subst _ _ _ _ _ _ _ _ _ _ _ arguments callee

end RePPL.Ch.Syntax.Binding.Drops
