import Trust.Claim

namespace RePPL.Ag

universe u

/-- A delivery interface selects exhibits and the proposition that an exhibit
realizes a mathematical witness. -/
structure Interface (W : Type u) where
  Exhibit : Type u
  realizes : Exhibit → W → Prop

/-- The paper's generic request former `Σ W, Σ ι, X → W → Prop`. Satisfaction
is a proposition, so an answer carries no data beyond what runtime reads. -/
abbrev Request (X : Type u) : Type (u + 1) :=
  Σ W : Type u, Σ _ι : Interface W, X → W → Prop

/-- Construct a request from its delivery interface and satisfaction relation. -/
@[implicit_reducible] def request {X W : Type u} (ι : Interface W)
    (sat : X → W → Prop) : Request X :=
  ⟨W, ι, sat⟩

/-- Mathematical witness type requested by `r`. -/
abbrev Wit {X : Type u} (r : Request X) : Type u :=
  r.1

/-- Delivery interface selected by `r`. -/
abbrev Iface {X : Type u} (r : Request X) : Interface (Wit r) :=
  r.2.1

/-- Satisfaction relation selected by `r`. -/
abbrev Sat {X : Type u} (r : Request X) : X → Wit r → Prop :=
  r.2.2

/-- Exhibit type selected by an interface. -/
abbrev Exh {W : Type u} (ι : Interface W) : Type u :=
  ι.Exhibit

/-- The interface-specific relation between an exhibit and its witness. -/
abbrev Realizes {W : Type u} (ι : Interface W) : Exh ι → W → Prop :=
  ι.realizes

/-- Exhibit type selected by a request. -/
abbrev RequestExh {X : Type u} (r : Request X) : Type u :=
  Exh (Iface r)

/-- An exhibit together with its interface-specific realization evidence. -/
structure Realizer {W : Type u} (ι : Interface W) (w : W) where
  exhibit : Exh ι
  realization : Realizes ι exhibit w

/-- Ask a request about a view of the target. Its witness, delivery interface,
and exhibit stay the request's. -/
@[implicit_reducible] def Request.pullback {X Y : Type u} (f : X → Y) (r : Request Y) : Request X :=
  request (Iface r) (fun x witness => Sat r (f x) witness)

@[trust_claim] theorem Request.pullback_sat {X Y : Type u} (f : X → Y) (r : Request Y)
    (x : X) (witness : Wit r) :
    Sat (r.pullback f) x witness ↔ Sat r (f x) witness :=
  Iff.rfl

@[simp, trust_claim]
theorem wit_request {X W : Type u} (ι : Interface W)
    (sat : X → W → Prop) :
    Wit (request ι sat) = W :=
  rfl

@[simp, trust_claim]
theorem iface_request {X W : Type u} (ι : Interface W)
    (sat : X → W → Prop) :
    Iface (request ι sat) = ι :=
  rfl

@[simp, trust_claim]
theorem sat_request {X W : Type u} (ι : Interface W)
    (sat : X → W → Prop) :
    Sat (request ι sat) = sat :=
  rfl

end RePPL.Ag
