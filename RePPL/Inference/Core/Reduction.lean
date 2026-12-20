module

public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.Core.Via
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core

universe u

variable {X Y Z : Type u}

namespace Request

def ReducesTo (r : Request Z) : Guarantee Z Z :=
  fun target candidate => ∀ w, Sat r candidate w → Sat r target w

@[trust_claim] theorem reducesTo_iff_preserve (r : Request Z) (target candidate : Z) :
    r.ReducesTo target candidate ↔
      Sat (preserve r r Interface.unread (fun (_ : PUnit.{u+1}) w => w))
        (candidate, target) PUnit.unit :=
  Iff.rfl

variable {r : Request Z} {x y z : Z}

@[refl, trust_claim] theorem ReducesTo.refl (r : Request Z) (x : Z) : r.ReducesTo x x :=
  fun _ h => h

@[trust_claim] theorem ReducesTo.trans (first : r.ReducesTo x y) (second : r.ReducesTo y z) :
    r.ReducesTo x z :=
  fun w h => first w (second w h)

end Request

namespace Answer

variable {S : Subject X} {T : Subject Y} {p : Src S} {R : Guarantee X Y}

@[macro_inline, trust_claim] def throughFor {r : Request Z}
    (d : Answer S (Request.model T R) p) (view : X → Z) (read : Y → Z)
    (preserves : ∀ μ ν, R μ ν → r.ReducesTo (view μ) (read ν))
    (a : Answer T (r.pullback read) d.exhibit) : Answer S (r.pullback view) p where
  exhibit := a.exhibit
  holds := by
    obtain ⟨μ, w, den, ⟨ν, related, sat⟩, realized⟩ := (d.through a).holds
    exact ⟨μ, w, den, preserves μ ν related w sat, realized⟩

@[macro_inline, trust_claim] def throughView {view : X → Y} {r : Request Y}
    (d : Answer S (Request.model T (fun μ ν => view μ = ν)) p)
    (a : Answer T r d.exhibit) : Answer S (r.pullback view) p :=
  d.throughFor (r := r) view id (fun _ _ h => h ▸ Request.ReducesTo.refl _ _) a

end Answer

end RePPL.Inference.Core
