module
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

/-- Compute the arithmetic average of all entries in a fixed-shape numeric
tensor, multiplying the tensor's sum by the exact reciprocal of its element
count.

Built in `λCh` from `Val.reduce .sum` and `Val.mul` without introducing a
separate reduction primitive. -/
def Syntax.Core.Val.mean {context : Ctx} {shape : Type.Shape} :
    {element : Type.Ty} →
      Numeric element →
      Val context (.tensor shape element) →
      Val context element
  | _, .real domain row, tensor =>
      let scale : Type.Domain.RatIn domain :=
        ⟨Type.Shape.reciprocalCount shape,
          Type.Domain.numeric_nonneg row (Type.Shape.reciprocalCount_nonneg shape)⟩
      let coefficient : Val context (.real domain) := ch% Syntax.Core.Val.rat domain scale
      let total : Val context (.real domain) :=
        ch% Syntax.Core.Val.reduce .sum (.real domain row) tensor
      ch% Syntax.Core.Val.mul (Type.Domain.numeric_mul row) coefficient total

namespace Code

/-- Enforce a domain check inside a probabilistic model: keep the checked value
when the classifier succeeds (`inr payload`) and reject the execution path with
zero mass (`fail`) when it lies outside the target domain (`inl _`).

Typed as `Code context .sfin domain`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Code.cast {context : Syntax.Core.Ctx} {domain : Syntax.Type.Ty}
    (classified : Syntax.Core.Val context (.sum .unit domain)) :
    Syntax.Core.Code context .sfin domain :=
  ch% match classified with
    | inl _ => fail
    | inr payload => lift (pure payload)

/-- Restrict an arbitrary real value `ℝ` to a narrower domain `d` (such as
`ℝ>0` or `𝕀`), keeping the value when it lies in `d` and assigning zero mass
(`fail`) otherwise.

Composes `Val.classify d` with `Code.cast`, producing `Code context .sfin
(.real d)`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Code.asDomain {context : Syntax.Core.Ctx}
    (d : Syntax.Type.Domain) (value : Syntax.Core.Val context (.real .all)) :
    Syntax.Core.Code context .sfin (.real d) :=
  let classified : Syntax.Core.Val context (.sum .unit (.real d)) :=
    ch% Syntax.Core.Val.classify d value
  ch% Syntax.Core.Code.cast classified

/-- Reweight a prior distribution by a likelihood function of the drawn value:
sample `value` from `source`, score the run by `likelihood value`, and return
`value`, forming an unnormalized posterior measure.

Elaborates to `Code.bind` of `source`, `Code.score likelihood`, and `Code.ret`,
with type `Code context .sfin result`. -/
def _root_.RePPL.Ch.Syntax.Core.Code.condition {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob result)
    (likelihood : Syntax.Core.Val (result :: context) (.real .nonneg)) :
    Syntax.Core.Code context .sfin result :=
  ch% do
    let value ← source
    score (likelihood value)
    return value

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Code.condition_expands
    {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob result)
    (likelihood : Syntax.Core.Val (result :: context) (.real .nonneg)) :
    Syntax.Core.Code.condition source likelihood =
      Syntax.Core.Code.bind source
        (Syntax.Core.Code.bind (Syntax.Core.Code.score likelihood)
          (Syntax.Core.Code.ret (Syntax.Core.Val.var (.tail .head)))) :=
  rfl

/-- Draw a continuous uniform value on `[0, 1]` and widen its type to an
unrestricted real number (`ℝ`), for arithmetic with general reals.

Builds on the primitive `Uniform` draw with a deterministic widening step,
staying at grade `.prob`. -/
def _root_.RePPL.Ch.Syntax.Core.Code.uniformReal {context : Syntax.Core.Ctx} :
    Syntax.Core.Code context .prob (.real .all) :=
  ch% do
    let value ← uniform
    return value

end Code

end RePPL.Ch
