module

public import RePPL.Ch.Meaning.Square
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Square

open Probability Probability.QuasiBorel

variable {S T X Y U V : Space.{0, 0} SFinite.realSource}

@[trust_claim] theorem Commutes.comp {start : Hom S (SFinite.object X)} {stop : Hom T (SFinite.object Y)}
    {entry : Hom X (SFinite.object U)} {exit : Hom Y (SFinite.object V)}
    {source : Hom U (SFinite.object V)} {middle : Hom X (SFinite.object Y)} {target : Hom S (SFinite.object T)}
    {s : S.Carrier} {valid : X.Carrier → Prop}
    (first : Commutes start middle target stop s) (reaches : SFinite.Concentrated (start s) valid)
    (second : ∀ x, valid x → Commutes entry source middle exit x) :
    Commutes (Hom.comp (SFinite.extend entry) start) source target (Hom.comp (SFinite.extend exit) stop) s := by
  change SFinite.bind (SFinite.bind (start s) entry) source = _
  unfold Commutes at first second
  rw [SFinite.bind_assoc, ← SFinite.bind_assoc (target s), ← first, SFinite.bind_assoc]
  exact reaches _ _ fun x here => second x here

end RePPL.Ch.Meaning.Square
