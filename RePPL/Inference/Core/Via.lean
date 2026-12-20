module

public import RePPL.Inference.Core.Guarantee
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core

universe u

variable {X Y Z : Type u}

namespace Request

@[implicit_reducible] def via (R : Guarantee X Y) (r : Request Y) : Request X :=
  request (Iface r) (Guarantee.comp R (Sat r))

@[implicit_reducible] def model (T : Answer.Subject Y) (R : Guarantee X Y) : Request X :=
  request ⟨T.Source, T.denotes⟩ R

@[trust_claim] theorem via_eq_qualify (T : Answer.Subject Y) (R : Guarantee X Y) (r : Request Y) :
    via R r = Guarantee.qualify (model T R) (Iface r) (Sat r) :=
  rfl

@[trust_claim] theorem via_model (R : Guarantee X Y) (T : Answer.Subject Z) (D : Guarantee Y Z) :
    via R (model T D) = model T (Guarantee.comp R D) :=
  rfl

@[trust_claim] theorem via_sat (R : Guarantee X Y) (r : Request Y) (x : X) (w : Wit r) :
    Sat (via R r) x w ↔ ∃ y, R x y ∧ Sat r y w :=
  Iff.rfl

@[trust_claim] theorem via_eq (r : Request X) : via Eq r = r := by
  apply eq_of_sat_iff
  exact fun x _ => ⟨fun ⟨_, e, h⟩ => e.symm ▸ h, fun h => ⟨x, rfl, h⟩⟩

@[trust_claim] theorem via_function (f : X → Y) (r : Request Y) :
    via (fun x y => f x = y) r = pullback f r := by
  apply eq_of_sat_iff
  exact fun x _ => ⟨fun ⟨_, e, h⟩ => e.symm ▸ h, fun h => ⟨f x, rfl, h⟩⟩

@[trust_claim] theorem via_comp (R : Guarantee X Y) (D : Guarantee Y Z) (r : Request Z) :
    via R (via D r) = via (Guarantee.comp R D) r := by
  apply eq_of_sat_iff
  exact fun x w => (Guarantee.comp_assoc R D (Sat r) x w).symm

@[trust_claim] theorem via_qualify (R : Guarantee X Y) (r : Request Y)
    (delivery : Interface Z) (g : Guarantee (Wit r) Z) :
    via R (Guarantee.qualify r delivery g) = Guarantee.qualify (via R r) delivery g := by
  apply eq_of_sat_iff
  exact fun x w => (Guarantee.comp_assoc R (Sat r) g x w).symm

end Request

namespace Answer

variable {S : Subject X} {T : Subject Y} {p : Src S} {R : Guarantee X Y} {r : Request Y}

@[macro_inline, trust_claim] def model {μ : X} {ν : Y} {q : Src T}
    (source : Sem S p μ) (candidate : Sem T q ν) (related : R μ ν) :
    Answer S (Request.model T R) p where
  exhibit := q
  holds := ⟨μ, ν, source, related, candidate⟩

@[trust_claim] theorem related (d : Answer S (Request.model T R) p)
    (a : Answer T r d.exhibit) : R d.target a.target := by
  have same : a.target = d.witness := a.target_of d.realization
  rw [same]
  exact d.satisfaction

@[trust_claim] theorem through_sat (d : Answer S (Request.model T R) p)
    (a : Answer T r d.exhibit) : Request.Sat (Request.via R r) d.target a.witness :=
  ⟨a.target, d.related a, a.satisfaction⟩

@[macro_inline, trust_claim] def through (d : Answer S (Request.model T R) p)
    (a : Answer T r d.exhibit) : Answer S (Request.via R r) p :=
  ofGuarantee (anchor := Request.model T R) (interface := Request.Iface r) (g := Request.Sat r)
    (exact := a.target) (candidate := a.witness) d.denotation (d.related a) a.satisfaction
    ⟨a.exhibit, a.realization⟩

@[trust_claim] theorem through_exhibit (d : Answer S (Request.model T R) p)
    (a : Answer T r d.exhibit) : (through d a).exhibit = a.exhibit :=
  rfl

@[macro_inline, trust_claim] def weakenVia {D : Guarantee X Y}
    (answer : Answer S (Request.via R r) p) (weaken : ∀ μ ν, R μ ν → D μ ν) :
    Answer S (Request.via D r) p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨μ, w, src, ⟨ν, related, sat⟩, realized⟩ := answer.holds
    exact ⟨μ, w, src, ⟨ν, weaken μ ν related, sat⟩, realized⟩

end Answer

end RePPL.Inference.Core
