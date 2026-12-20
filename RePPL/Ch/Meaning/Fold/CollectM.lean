module

public import RePPL.Ch.Surface.Derived.Collect
public import RePPL.Ch.Meaning.Fold.Rule
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.CollectM

open Syntax.Core Syntax.Type Surface.Derived.List Probability

variable {context : Ctx} {item result : Ty} {grade : Grade} {region : Safe.Region context}

@[trust_claim, safe_rule] theorem reverseFn_safe :
    Safe (reverseFn (c := context) (α := result)) Measure.Set.univ := by
  unfold reverseFn
  safe

@[trust_claim, safe_rule] theorem collectM_safe_on
    {items : Val context (.list item)}
    {step : Code (item :: .list result :: context) grade result}
    (rows : Safe items region)
    (each : Safe step ((region.extend (.list result)).extend item)) :
    Safe (collectM items step) region := by
  cases grade <;> unfold collectM <;> safe

end RePPL.Ch.Meaning.Fold.CollectM
