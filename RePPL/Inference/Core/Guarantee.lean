module

public import RePPL.Inference.Core.Answer
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Guarantee

universe u v w z

/-- A guarantee relates exact mathematical witnesses to candidate witnesses.
Like satisfaction, it is a proposition. -/
abbrev _root_.RePPL.Inference.Core.Guarantee (W : Type u) (C : Type v) := W → C → Prop

namespace Guarantee

/-- Identity qualification preserves the mathematical witness. -/
def _root_.RePPL.Inference.Core.Guarantee.identity {W : Type u} : Guarantee W W :=
  fun exact candidate => exact = candidate

/-- Composition passes through some intermediate candidate. -/
def _root_.RePPL.Inference.Core.Guarantee.comp {W : Type u} {C : Type v} {D : Type w}
    (first : Guarantee W C) (second : Guarantee C D) : Guarantee W D :=
  fun exact candidate =>
    ∃ intermediate : C, first exact intermediate ∧ second intermediate candidate

/-- Conjunction requires both guarantees for the same selected witnesses. -/
def _root_.RePPL.Inference.Core.Guarantee.conj {W : Type u} {C : Type v} (left right : Guarantee W C) :
    Guarantee W C :=
  fun exact candidate => left exact candidate ∧ right exact candidate

/-- Composition is associative. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Guarantee.comp_assoc {W : Type u} {C : Type v}
    {D : Type w} {E : Type z} (first : Guarantee W C) (second : Guarantee C D)
    (third : Guarantee D E) (exact : W) (candidate : E) :
    comp (comp first second) third exact candidate ↔
      comp first (comp second third) exact candidate :=
  ⟨fun ⟨middle, ⟨initial, firstProof, secondProof⟩, thirdProof⟩ =>
      ⟨initial, firstProof, middle, secondProof, thirdProof⟩,
    fun ⟨initial, firstProof, middle, secondProof, thirdProof⟩ =>
      ⟨middle, ⟨initial, firstProof, secondProof⟩, thirdProof⟩⟩

/-- Identity is a left unit for composition. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Guarantee.identity_comp {W : Type u} {C : Type v}
    (relation : Guarantee W C) (exact : W) (candidate : C) :
    comp identity relation exact candidate ↔ relation exact candidate :=
  ⟨fun ⟨_, equal, proof⟩ => equal ▸ proof, fun proof => ⟨exact, rfl, proof⟩⟩

/-- Identity is a right unit for composition. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Guarantee.comp_identity {W : Type u} {C : Type v}
    (relation : Guarantee W C) (exact : W) (candidate : C) :
    comp relation identity exact candidate ↔ relation exact candidate :=
  ⟨fun ⟨_, proof, equal⟩ => equal ▸ proof, fun proof => ⟨candidate, proof, rfl⟩⟩

/-- Composition preserves pointwise weakening of both component guarantees. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Guarantee.comp_mono {W : Type u} {C : Type v}
    {D : Type w} {first weakerFirst : Guarantee W C} {second weakerSecond : Guarantee C D}
    (weakenFirst : ∀ exact candidate, first exact candidate → weakerFirst exact candidate)
    (weakenSecond : ∀ exact candidate, second exact candidate → weakerSecond exact candidate)
    {exact : W} {candidate : D} (proof : comp first second exact candidate) :
    comp weakerFirst weakerSecond exact candidate :=
  let ⟨intermediate, firstProof, secondProof⟩ := proof
  ⟨intermediate, weakenFirst _ _ firstProof, weakenSecond _ _ secondProof⟩

end Guarantee

/-- Qualify a request through a candidate interface and a witness relation:
some exact witness satisfies the anchor and guarantees the candidate. -/
@[implicit_reducible] def qualify {X C : Type u} (anchor : Request X)
    (interface : Request.Interface C) (guarantee : Guarantee (Request.Wit anchor) C) : Request X :=
  Request.request interface fun target candidate =>
    ∃ exact : Request.Wit anchor, Request.Sat anchor target exact ∧ guarantee exact candidate

@[simp, trust_claim] theorem sat_qualify {X C : Type u} (anchor : Request X)
    (interface : Request.Interface C) (guarantee : Guarantee (Request.Wit anchor) C) (target : X)
    (candidate : C) :
    Request.Sat (RePPL.Inference.Core.Guarantee.qualify anchor interface guarantee) target candidate =
      ∃ exact : Request.Wit anchor, Request.Sat anchor target exact ∧ guarantee exact candidate :=
  rfl

/-- Nested and composed qualification are satisfied by the same candidates. -/
@[trust_claim] theorem qualify_comp {X C D : Type u} (anchor : Request X)
    (middleInterface : Request.Interface C) (finalInterface : Request.Interface D)
    (first : Guarantee (Request.Wit anchor) C) (second : Guarantee C D) (target : X)
    (candidate : D) :
    Request.Sat
        (RePPL.Inference.Core.Guarantee.qualify
          (RePPL.Inference.Core.Guarantee.qualify anchor middleInterface first) finalInterface second)
        target candidate ↔
      Request.Sat
        (RePPL.Inference.Core.Guarantee.qualify anchor finalInterface (Guarantee.comp first second)) target
        candidate :=
  ⟨fun ⟨middle, ⟨exact, satisfaction, firstProof⟩, secondProof⟩ =>
      ⟨exact, satisfaction, middle, firstProof, secondProof⟩,
    fun ⟨exact, satisfaction, middle, firstProof, secondProof⟩ =>
      ⟨middle, ⟨exact, satisfaction, firstProof⟩, secondProof⟩⟩

/-- Identity qualification through the anchor's own interface adds nothing. -/
@[trust_claim] theorem qualify_identity {X : Type u} (anchor : Request X) (target : X)
    (candidate : Request.Wit anchor) :
    Request.Sat (RePPL.Inference.Core.Guarantee.qualify anchor (Request.Iface anchor) Guarantee.identity)
        target candidate ↔ Request.Sat anchor target candidate :=
  ⟨fun ⟨_, satisfaction, equal⟩ => equal ▸ satisfaction,
    fun satisfaction => ⟨candidate, satisfaction, rfl⟩⟩

/-- The witness a core answer's exhibit realizes. -/
noncomputable def _root_.RePPL.Inference.Core.Answer.CoreAnswer.witness {X : Type u} {r : Request X}
    {target : X} (answer : Answer.CoreAnswer r target) : Request.Wit r :=
  Classical.choose answer.holds

@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.CoreAnswer.satisfaction {X : Type u}
    {r : Request X} {target : X} (answer : Answer.CoreAnswer r target) :
    Request.Sat r target answer.witness :=
  (Classical.choose_spec answer.holds).1

@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.CoreAnswer.realization {X : Type u}
    {r : Request X} {target : X} (answer : Answer.CoreAnswer r target) :
    Request.Realizes (Request.Iface r) answer.exhibit answer.witness :=
  (Classical.choose_spec answer.holds).2

/-- Move a core answer to an equal target, keeping its exhibit. A
caller qualifies an answer whose witness it has proved equal to a value by
building the candidate at that value and moving it. Inlining keeps the move
out of compiled code, which would otherwise receive the chosen witness. -/
@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.CoreAnswer.transport {X : Type u}
    {r : Request X} {target other : X} (answer : Answer.CoreAnswer r target)
    (same : target = other) : Answer.CoreAnswer r other where
  exhibit := answer.exhibit
  holds := same ▸ answer.holds

/-- Materialize qualification from an exact answer and a candidate answer. -/
@[trust_claim] def _root_.RePPL.Inference.Core.Answer.CoreAnswer.qualify {X C : Type u}
    {anchor : Request X} {target : X} (answer : Answer.CoreAnswer anchor target)
    (interface : Request.Interface C) (guarantee : Guarantee (Request.Wit anchor) C)
    (candidate : Answer.CoreAnswer (Request.request interface guarantee) answer.witness) :
    Answer.CoreAnswer (RePPL.Inference.Core.Guarantee.qualify anchor interface guarantee) target where
  exhibit := candidate.exhibit
  holds :=
    ⟨candidate.witness, ⟨answer.witness, answer.satisfaction, candidate.satisfaction⟩,
      candidate.realization⟩

/-- Carry an answer to a revised request whose exhibit is read off the
original's. `transform` is evidence only: the target never enters the data, so
the result is as computable as the answer. -/
def _root_.RePPL.Inference.Core.Answer.mapCore {X : Type u} {subject : Answer.Subject X}
    {source : Answer.Src subject} {original revised : Request X}
    (answer : Answer subject original source)
    (exhibit : Request.RequestExh original → Request.RequestExh revised)
    (transform : ∀ target (core : Answer.CoreAnswer original target),
      ∃ witness,
        Request.Sat revised target witness ∧
          Request.Realizes (Request.Iface revised) (exhibit core.exhibit) witness) :
    Answer subject revised source where
  exhibit := exhibit answer.exhibit
  holds :=
    let ⟨witness, satisfaction, realization⟩ := transform answer.target answer.toCore
    ⟨answer.target, witness, answer.denotation, satisfaction, realization⟩

/-- Qualify a source-indexed answer using an explicitly delivered candidate. -/
@[trust_claim] def _root_.RePPL.Inference.Core.Answer.qualify {X C : Type u} {subject : Answer.Subject X}
    {source : Answer.Src subject} {anchor : Request X} (answer : Answer subject anchor source)
    (interface : Request.Interface C) (guarantee : Guarantee (Request.Wit anchor) C)
    (candidate : Answer.CoreAnswer (Request.request interface guarantee) answer.witness) :
    Answer subject (RePPL.Inference.Core.Guarantee.qualify anchor interface guarantee) source where
  exhibit := candidate.exhibit
  holds :=
    ⟨answer.target, candidate.witness, answer.denotation,
      ⟨answer.witness, answer.satisfaction, candidate.satisfaction⟩, candidate.realization⟩

/-- Answer a qualified request from the anchor's satisfaction at the source's
target, a guarantee and a realized candidate. No exact answer is needed, so a
candidate that only relates to the exact witness, such as a kernel that leaves
the requested law invariant, answers without an exact sampler. Inlining keeps
the answer computable where a plan builds it in compiled code. -/
@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.ofGuarantee {X C : Type u}
    {S : Answer.Subject X} {program : Answer.Src S} {target : X} {anchor : Request X}
    {interface : Request.Interface C} {g : Guarantee (Request.Wit anchor) C}
    {exact : Request.Wit anchor} {candidate : C} (denotation : Answer.Sem S program target)
    (anchorSat : Request.Sat anchor target exact) (guarantee : g exact candidate)
    (implementation : Request.Realizer interface candidate) :
    Answer S (RePPL.Inference.Core.Guarantee.qualify anchor interface g) program where
  exhibit := implementation.exhibit
  holds :=
    ⟨target, candidate, denotation, ⟨exact, anchorSat, guarantee⟩, implementation.realization⟩

/-- Weaken a guarantee with an explicit evidence map and the same interface. -/
def _root_.RePPL.Inference.Core.Answer.CoreAnswer.weakenQualification {X C : Type u} {anchor : Request X}
    {interface : Request.Interface C} {strong weak : Guarantee (Request.Wit anchor) C} {target : X}
    (answer : Answer.CoreAnswer (RePPL.Inference.Core.Guarantee.qualify anchor interface strong) target)
    (weaken : ∀ exact candidate, strong exact candidate → weak exact candidate) :
    Answer.CoreAnswer (RePPL.Inference.Core.Guarantee.qualify anchor interface weak) target where
  exhibit := answer.exhibit
  holds :=
    let ⟨exact, satisfaction, proof⟩ := answer.satisfaction
    ⟨answer.witness, ⟨exact, satisfaction, weaken _ _ proof⟩, answer.realization⟩

/-- Source-preserving guarantee weakening requires the same candidate delivery. -/
@[trust_claim] def _root_.RePPL.Inference.Core.Answer.weakenQualification {X C : Type u}
    {subject : Answer.Subject X} {source : Answer.Src subject} {anchor : Request X}
    {interface : Request.Interface C} {strong weak : Guarantee (Request.Wit anchor) C}
    (answer : Answer subject (RePPL.Inference.Core.Guarantee.qualify anchor interface strong) source)
    (weaken : ∀ exact candidate, strong exact candidate → weak exact candidate) :
    Answer subject (RePPL.Inference.Core.Guarantee.qualify anchor interface weak) source :=
  answer.mapCore id fun _ core => (core.weakenQualification weaken).holds

/-- Flatten nested qualification without changing the final exhibit. -/
def _root_.RePPL.Inference.Core.Answer.CoreAnswer.flattenQualification {X C D : Type u}
    {anchor : Request X} {middleInterface : Request.Interface C}
    {finalInterface : Request.Interface D} {first : Guarantee (Request.Wit anchor) C}
    {second : Guarantee C D} {target : X}
    (answer : Answer.CoreAnswer
      (RePPL.Inference.Core.Guarantee.qualify
        (RePPL.Inference.Core.Guarantee.qualify anchor middleInterface first) finalInterface second)
      target) :
    Answer.CoreAnswer
      (RePPL.Inference.Core.Guarantee.qualify anchor finalInterface (Guarantee.comp first second))
      target where
  exhibit := answer.exhibit
  holds :=
    ⟨answer.witness,
      (qualify_comp anchor middleInterface finalInterface first second target answer.witness).1
        answer.satisfaction,
      answer.realization⟩

/-- Restore nested qualification while preserving the final delivery evidence. -/
def _root_.RePPL.Inference.Core.Answer.CoreAnswer.nestQualification {X C D : Type u} {anchor : Request X}
    (middleInterface : Request.Interface C) {finalInterface : Request.Interface D}
    {first : Guarantee (Request.Wit anchor) C} {second : Guarantee C D} {target : X}
    (answer : Answer.CoreAnswer
      (RePPL.Inference.Core.Guarantee.qualify anchor finalInterface (Guarantee.comp first second))
      target) :
    Answer.CoreAnswer
      (RePPL.Inference.Core.Guarantee.qualify
        (RePPL.Inference.Core.Guarantee.qualify anchor middleInterface first) finalInterface second)
      target where
  exhibit := answer.exhibit
  holds :=
    ⟨answer.witness,
      (qualify_comp anchor middleInterface finalInterface first second target answer.witness).2
        answer.satisfaction,
      answer.realization⟩

/-- Source-preserving associator from nested to composed qualification. -/
@[trust_claim] def _root_.RePPL.Inference.Core.Answer.flattenQualification {X C D : Type u}
    {subject : Answer.Subject X} {source : Answer.Src subject} {anchor : Request X}
    {middleInterface : Request.Interface C} {finalInterface : Request.Interface D}
    {first : Guarantee (Request.Wit anchor) C} {second : Guarantee C D}
    (answer : Answer subject
      (RePPL.Inference.Core.Guarantee.qualify
        (RePPL.Inference.Core.Guarantee.qualify anchor middleInterface first) finalInterface second)
      source) :
    Answer subject
      (RePPL.Inference.Core.Guarantee.qualify anchor finalInterface (Guarantee.comp first second))
      source :=
  answer.mapCore id fun _ core => (core.flattenQualification).holds

/-- Source-preserving associator from composed to nested qualification. -/
@[trust_claim] def _root_.RePPL.Inference.Core.Answer.nestQualification {X C D : Type u}
    {subject : Answer.Subject X} {source : Answer.Src subject} {anchor : Request X}
    (middleInterface : Request.Interface C) {finalInterface : Request.Interface D}
    {first : Guarantee (Request.Wit anchor) C} {second : Guarantee C D}
    (answer : Answer subject
      (RePPL.Inference.Core.Guarantee.qualify anchor finalInterface (Guarantee.comp first second))
      source) :
    Answer subject
      (RePPL.Inference.Core.Guarantee.qualify
        (RePPL.Inference.Core.Guarantee.qualify anchor middleInterface first) finalInterface second)
      source :=
  answer.mapCore id fun _ core => (core.nestQualification middleInterface).holds

/-- Identity qualification reuses the original exact witness and interface. -/
def _root_.RePPL.Inference.Core.Answer.CoreAnswer.identityQualification {X : Type u} {anchor : Request X}
    {target : X} (answer : Answer.CoreAnswer anchor target) :
    Answer.CoreAnswer
      (RePPL.Inference.Core.Guarantee.qualify anchor (Request.Iface anchor) Guarantee.identity)
      target where
  exhibit := answer.exhibit
  holds := ⟨answer.witness, ⟨answer.witness, answer.satisfaction, rfl⟩, answer.realization⟩

/-- Eliminate identity qualification only when the delivery interface agrees. -/
def _root_.RePPL.Inference.Core.Answer.CoreAnswer.removeIdentityQualification {X : Type u}
    {anchor : Request X} {target : X}
    (answer : Answer.CoreAnswer
      (RePPL.Inference.Core.Guarantee.qualify anchor (Request.Iface anchor) Guarantee.identity) target) :
    Answer.CoreAnswer anchor target where
  exhibit := answer.exhibit
  holds :=
    ⟨answer.witness, (qualify_identity anchor target answer.witness).1 answer.satisfaction,
      answer.realization⟩

def _root_.RePPL.Inference.Core.Answer.identityQualification {X : Type u} {subject : Answer.Subject X}
    {source : Answer.Src subject} {anchor : Request X} (answer : Answer subject anchor source) :
    Answer subject
      (RePPL.Inference.Core.Guarantee.qualify anchor (Request.Iface anchor) Guarantee.identity) source :=
  answer.mapCore id fun _ core => (core.identityQualification).holds

def _root_.RePPL.Inference.Core.Answer.removeIdentityQualification {X : Type u}
    {subject : Answer.Subject X} {source : Answer.Src subject} {anchor : Request X}
    (answer : Answer subject
      (RePPL.Inference.Core.Guarantee.qualify anchor (Request.Iface anchor) Guarantee.identity) source) :
    Answer subject anchor source :=
  answer.mapCore id fun _ core => (core.removeIdentityQualification).holds

@[simp, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.identityQualification_roundtrip
    {X : Type u} {subject : Answer.Subject X} {source : Answer.Src subject} {anchor : Request X}
    (answer : Answer subject anchor source) :
    answer.identityQualification.removeIdentityQualification = answer :=
  rfl

@[simp, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.flattenQualification_roundtrip
    {X C D : Type u} {subject : Answer.Subject X} {source : Answer.Src subject} {anchor : Request X}
    {middleInterface : Request.Interface C} {finalInterface : Request.Interface D}
    {first : Guarantee (Request.Wit anchor) C} {second : Guarantee C D}
    (answer : Answer subject
      (RePPL.Inference.Core.Guarantee.qualify
        (RePPL.Inference.Core.Guarantee.qualify anchor middleInterface first) finalInterface second)
      source) : answer.flattenQualification.nestQualification middleInterface = answer :=
  rfl

end RePPL.Inference.Core.Guarantee
