module

public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.Core.Via
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core

universe u

variable {M D V : Type u}

def identifiedSet (data : M → D) (question : M → V) (admissible : M → Prop)
    (d : D) (value : V) : Prop :=
  ∃ m, admissible m ∧ data m = d ∧ question m = value

@[trust_claim] theorem identifiedSet_comp {E : Type u} (data : M → D) (read : D → E)
    (question : M → V) (admissible : M → Prop) (e : E) (v : V) :
    identifiedSet (read ∘ data) question admissible e v ↔
      ∃ d, read d = e ∧ identifiedSet data question admissible d v := by
  constructor
  · rintro ⟨m, ok, eq, hit⟩
    exact ⟨data m, eq, m, ok, rfl, hit⟩
  · rintro ⟨_, rfl, m, ok, rfl, hit⟩
    exact ⟨m, ok, rfl, hit⟩

namespace Request

@[implicit_reducible] def identify (r : Request M) (data : M → D)
    (delivery : Interface (D → Wit r)) : Request (M → Prop) :=
  sections (fun admissible m => admissible m) (fun _ m _ => m) r delivery
    (fun f m => f (data m))

@[trust_claim] theorem sat_identify (r : Request M) (data : M → D)
    (delivery : Interface (D → Wit r)) (admissible : M → Prop) (f : D → Wit r) :
    Sat (r.identify data delivery) admissible f ↔
      ∀ m, admissible m → Sat r m (f (data m)) :=
  Iff.rfl

@[implicit_reducible] def forallAlong (r : Request M) (R : Guarantee M D) : Request D :=
  sections (fun d m => R m d) (fun _ m _ => m) r (Iface r) (fun w _ => w)

@[trust_claim] theorem via_forallAlong (r : Request M) (s : Request D)
    (R : Guarantee M D) (read : Wit s → Wit r) :
    (∀ m w, Sat (via R s) m w → Sat r m (read w)) ↔
      ∀ d w, Sat s d w → Sat (r.forallAlong R) d (read w) := by
  constructor
  · exact fun h d w hw m hm => h m w ⟨d, hm, hw⟩
  · rintro h m w ⟨d, hm, hw⟩
    exact h d w hw m hm

@[trust_claim] theorem forallAlong_comp (r : Request M) (R : Guarantee M D)
    (S : Guarantee D V) :
    (r.forallAlong R).forallAlong S = r.forallAlong (Guarantee.comp R S) := by
  apply eq_of_sat_iff
  intro v w
  constructor
  · rintro h m ⟨d, left, right⟩
    exact h d right m left
  · exact fun h d right m left => h m ⟨d, left, right⟩

@[implicit_reducible] def onData (r : Request M) (data : M → D)
    (admissible : M → Prop) : Request D :=
  r.forallAlong (fun m d => admissible m ∧ data m = d)

@[trust_claim] theorem sat_onData (r : Request M) (data : M → D) (admissible : M → Prop)
    (d : D) (w : Wit r) :
    Sat (r.onData data admissible) d w ↔
      ∀ m, admissible m → data m = d → Sat r m w :=
  ⟨fun h m hm eq => h m ⟨hm, eq⟩, fun h m hm => h m hm.1 hm.2⟩

@[trust_claim] theorem onData_universal (r : Request M) (s : Request D)
    (data : M → D) (admissible : M → Prop) (read : D → Wit s → Wit r) :
    (∀ d w, Sat s d w → Sat (r.onData data admissible) d (read d w)) ↔
    (∀ m, admissible m → ∀ w, Sat (s.pullback data) m w → Sat r m (read (data m) w)) := by
  constructor
  · exact fun h m ok w hw => h (data m) w hw m ⟨ok, rfl⟩
  · rintro h d w hw m ⟨ok, rfl⟩
    exact h m ok w hw

@[trust_claim] theorem onData_comp (r : Request M) (data : M → D) (read : D → V)
    (admissible : M → Prop) :
    (r.onData data admissible).onData read (fun _ => True) =
      r.onData (read ∘ data) admissible := by
  apply eq_of_sat_iff
  intro d w
  constructor
  · exact fun h m hm => h (data m) ⟨trivial, hm.2⟩ m ⟨hm.1, rfl⟩
  · exact fun h _ hd m hm => h m ⟨hm.1, (congrArg read hm.2).trans hd.2⟩

@[trust_claim] theorem identify_iff_onData (r : Request M) (data : M → D)
    (delivery : Interface (D → Wit r)) (admissible : M → Prop) (f : D → Wit r) :
    Sat (r.identify data delivery) admissible f ↔
      ∀ d, Sat (r.onData data admissible) d (f d) := by
  constructor
  · rintro h _ m ⟨hm, rfl⟩
    exact h m hm
  · exact fun h m hm => h _ m ⟨hm, rfl⟩

def Identifiable (r : Request M) (data : M → D) (admissible : M → Prop) : Prop :=
  ∃ f, Sat (r.identify data .unread) admissible f

@[trust_claim] theorem Identifiable.of_finer {r : Request M} {data : M → D}
    {admissible : M → Prop} (h : r.Identifiable data admissible)
    (more : M → V) (read : V → D) (recover : ∀ m, admissible m → read (more m) = data m) :
    r.Identifiable more admissible := by
  obtain ⟨f, ok⟩ := h
  refine ⟨f ∘ read, fun m hm => ?_⟩
  change Sat r m (f (read (more m)))
  rw [recover _ hm]
  exact ok m hm

@[trust_claim] theorem identifiable_exact_iff (r : Request M) (data : M → D)
    (admissible : M → Prop) (value : M → Wit r)
    (unique : ∀ m, admissible m → ∀ w, Sat r m w ↔ w = value m) :
    r.Identifiable data admissible ↔
      ∃ f : D → Wit r, ∀ m, admissible m → f (data m) = value m :=
  ⟨fun ⟨f, h⟩ => ⟨f, fun m hm => (unique m hm _).mp (h m hm)⟩,
   fun ⟨f, h⟩ => ⟨f, fun m hm => (unique m hm _).mpr (h m hm)⟩⟩

structure Conflict (r : Request M) (data : M → D) (admissible : M → Prop) where
  left : M
  right : M
  left_ok : admissible left
  right_ok : admissible right
  same : data left = data right
  incompatible : ∀ w, Sat r left w → ¬ Sat r right w

@[trust_claim] theorem Conflict.refute {r : Request M} {data : M → D} {admissible : M → Prop}
    (c : Conflict r data admissible) (delivery : Interface (D → Wit r)) :
    ¬ ∃ f, Sat (r.identify data delivery) admissible f := by
  rintro ⟨f, ok⟩
  have h := (identify_iff_onData r data delivery admissible f).mp ok (data c.right)
  exact c.incompatible _ (h c.left ⟨c.left_ok, c.same⟩) (h c.right ⟨c.right_ok, rfl⟩)

@[trust_claim] theorem identify_iff_identifiedSet (r : Request V) (data : M → D)
    (question : M → V) (delivery : Interface (D → Wit r)) (admissible : M → Prop)
    (f : D → Wit r) :
    Sat ((r.pullback question).identify data delivery) admissible f ↔
      ∀ d v, identifiedSet data question admissible d v → Sat r v (f d) := by
  constructor
  · rintro h _ _ ⟨m, hm, rfl, rfl⟩
    exact h m hm
  · exact fun h m hm => h _ _ ⟨m, hm, rfl, rfl⟩

inductive Identification {X Y : Type} (r : Request X) (data : X → Y)
    (admissible : X → Prop) (delivery : Interface (Y → Wit r)) where
  | identified (answer : Answer (Answer.identitySubject (X → Prop))
      (r.identify data delivery) admissible)
  | refuted (conflict : r.Conflict data admissible)

namespace Identification

variable {X Y : Type} {r : Request X} {data : X → Y} {admissible : X → Prop}
  {delivery : Interface (Y → Wit r)}

def possible : Identification r data admissible delivery → Bool
  | .identified _ => true
  | .refuted _ => false

@[trust_claim] theorem possible_iff (d : Identification r data admissible delivery) :
    d.possible = true ↔ ∃ f, Sat (r.identify data delivery) admissible f := by
  cases d with
  | identified a =>
    obtain ⟨_, f, rfl, hf, _⟩ := a.holds
    exact iff_of_true rfl ⟨f, hf⟩
  | refuted c => exact iff_of_false Bool.false_ne_true (c.refute _)

def answer (d : Identification r data admissible delivery) (ok : d.possible = true) :
    Answer (Answer.identitySubject (X → Prop)) (r.identify data delivery) admissible :=
  match d with
  | .identified a => a
  | .refuted _ => nomatch ok

def conflict (d : Identification r data admissible delivery) (ok : d.possible = false) :
    r.Conflict data admissible :=
  match d with
  | .identified _ => nomatch ok
  | .refuted c => c

end Identification

end Request

end RePPL.Inference.Core
