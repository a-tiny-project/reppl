import RePPL.Ag.Answer
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

universe u v w z

/-- A guarantee relates exact mathematical witnesses to candidate witnesses.
Like satisfaction, it is a proposition. -/
abbrev Guarantee (W : Type u) (C : Type v) := W → C → Prop

namespace Guarantee

/-- Identity qualification preserves the mathematical witness. -/
def identity {W : Type u} : Guarantee W W :=
  fun exact candidate => exact = candidate

/-- Composition passes through some intermediate candidate. -/
def comp {W : Type u} {C : Type v} {D : Type w}
    (first : Guarantee W C) (second : Guarantee C D) : Guarantee W D :=
  fun exact candidate => ∃ intermediate : C, first exact intermediate ∧
    second intermediate candidate

/-- Conjunction requires both guarantees for the same selected witnesses. -/
def conj {W : Type u} {C : Type v} (left right : Guarantee W C) : Guarantee W C :=
  fun exact candidate => left exact candidate ∧ right exact candidate

/-- Composition is associative. -/
@[trust_claim] theorem comp_assoc {W : Type u} {C : Type v} {D : Type w} {E : Type z}
    (first : Guarantee W C) (second : Guarantee C D) (third : Guarantee D E)
    (exact : W) (candidate : E) :
    comp (comp first second) third exact candidate ↔
      comp first (comp second third) exact candidate :=
  ⟨fun ⟨middle, ⟨initial, firstProof, secondProof⟩, thirdProof⟩ =>
      ⟨initial, firstProof, middle, secondProof, thirdProof⟩,
    fun ⟨initial, firstProof, middle, secondProof, thirdProof⟩ =>
      ⟨middle, ⟨initial, firstProof, secondProof⟩, thirdProof⟩⟩

/-- Identity is a left unit for composition. -/
@[trust_claim] theorem identity_comp {W : Type u} {C : Type v} (relation : Guarantee W C)
    (exact : W) (candidate : C) :
    comp identity relation exact candidate ↔ relation exact candidate :=
  ⟨fun ⟨_, equal, proof⟩ => equal ▸ proof, fun proof => ⟨exact, rfl, proof⟩⟩

/-- Identity is a right unit for composition. -/
@[trust_claim] theorem comp_identity {W : Type u} {C : Type v} (relation : Guarantee W C)
    (exact : W) (candidate : C) :
    comp relation identity exact candidate ↔ relation exact candidate :=
  ⟨fun ⟨_, proof, equal⟩ => equal ▸ proof, fun proof => ⟨candidate, proof, rfl⟩⟩

/-- Composition preserves pointwise weakening of both component guarantees. -/
@[trust_claim] theorem comp_mono {W : Type u} {C : Type v} {D : Type w}
    {first weakerFirst : Guarantee W C} {second weakerSecond : Guarantee C D}
    (weakenFirst : ∀ exact candidate, first exact candidate → weakerFirst exact candidate)
    (weakenSecond : ∀ exact candidate, second exact candidate → weakerSecond exact candidate)
    {exact : W} {candidate : D} (proof : comp first second exact candidate) :
    comp weakerFirst weakerSecond exact candidate :=
  let ⟨intermediate, firstProof, secondProof⟩ := proof
  ⟨intermediate, weakenFirst _ _ firstProof, weakenSecond _ _ secondProof⟩

end Guarantee

/-- Qualify a request through a candidate interface and a witness relation:
some exact witness satisfies the anchor and guarantees the candidate. -/
@[implicit_reducible] def qualify {X C : Type u} (anchor : Request X) (interface : Interface C)
    (guarantee : Guarantee (Wit anchor) C) : Request X :=
  request interface fun target candidate =>
    ∃ exact : Wit anchor, Sat anchor target exact ∧ guarantee exact candidate

@[simp, trust_claim] theorem sat_qualify {X C : Type u} (anchor : Request X)
    (interface : Interface C) (guarantee : Guarantee (Wit anchor) C)
    (target : X) (candidate : C) :
    Sat (RePPL.Ag.qualify anchor interface guarantee) target candidate =
      ∃ exact : Wit anchor, Sat anchor target exact ∧ guarantee exact candidate :=
  rfl

/-- Nested and composed qualification are satisfied by the same candidates. -/
@[trust_claim] theorem qualify_comp {X C D : Type u} (anchor : Request X)
    (middleInterface : Interface C) (finalInterface : Interface D)
    (first : Guarantee (Wit anchor) C) (second : Guarantee C D)
    (target : X) (candidate : D) :
    Sat (RePPL.Ag.qualify (RePPL.Ag.qualify anchor middleInterface first)
        finalInterface second) target candidate ↔
      Sat (RePPL.Ag.qualify anchor finalInterface (Guarantee.comp first second))
        target candidate :=
  ⟨fun ⟨middle, ⟨exact, satisfaction, firstProof⟩, secondProof⟩ =>
      ⟨exact, satisfaction, middle, firstProof, secondProof⟩,
    fun ⟨exact, satisfaction, middle, firstProof, secondProof⟩ =>
      ⟨middle, ⟨exact, satisfaction, firstProof⟩, secondProof⟩⟩

/-- Identity qualification through the anchor's own interface adds nothing. -/
@[trust_claim] theorem qualify_identity {X : Type u} (anchor : Request X)
    (target : X) (candidate : Wit anchor) :
    Sat (RePPL.Ag.qualify anchor (Iface anchor) Guarantee.identity) target candidate ↔
      Sat anchor target candidate :=
  ⟨fun ⟨_, satisfaction, equal⟩ => equal ▸ satisfaction,
    fun satisfaction => ⟨candidate, satisfaction, rfl⟩⟩

/-- The witness a core answer's exhibit realizes. -/
noncomputable def CoreAnswer.witness {X : Type u} {r : Request X} {target : X}
    (answer : CoreAnswer r target) : Wit r :=
  Classical.choose answer.holds

@[trust_claim] theorem CoreAnswer.satisfaction {X : Type u} {r : Request X} {target : X}
    (answer : CoreAnswer r target) : Sat r target answer.witness :=
  (Classical.choose_spec answer.holds).1

@[trust_claim] theorem CoreAnswer.realization {X : Type u} {r : Request X} {target : X}
    (answer : CoreAnswer r target) : Realizes (Iface r) answer.exhibit answer.witness :=
  (Classical.choose_spec answer.holds).2

/-- Move a core answer to an equal target, keeping its exhibit and ledger. A
caller qualifies an answer whose witness it has proved equal to a value by
building the candidate at that value and moving it. Inlining keeps the move
out of compiled code, which would otherwise receive the chosen witness. -/
@[macro_inline, trust_claim] def CoreAnswer.transport {X : Type u} {r : Request X} {target other : X}
    (answer : CoreAnswer r target) (same : target = other) : CoreAnswer r other where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := same ▸ answer.holds

/-- Materialize qualification from an exact answer and a candidate answer.
The qualified ledger lists the exact answer's premises, then the candidate's. -/
@[trust_claim] def CoreAnswer.qualify {X C : Type u} {anchor : Request X} {target : X}
    (answer : CoreAnswer anchor target) (interface : Interface C)
    (guarantee : Guarantee (Wit anchor) C)
    (candidate : CoreAnswer (request interface guarantee) answer.witness) :
    CoreAnswer (RePPL.Ag.qualify anchor interface guarantee) target where
  exhibit := candidate.exhibit
  ledger := answer.ledger.append candidate.ledger
  holds := ⟨candidate.witness, ⟨answer.witness, answer.satisfaction, candidate.satisfaction⟩,
    candidate.realization⟩

/-- Carry an answer to a revised request whose exhibit is read off the
original's. `transform` is evidence only: the target never enters the data, so
the result is as computable as the answer. -/
def Answer.mapCore {X : Type u} {subject : Subject X} {source : Src subject}
    {original revised : Request X} (answer : Answer subject original source)
    (exhibit : RequestExh original → RequestExh revised)
    (transform : ∀ target (core : CoreAnswer original target),
      ∃ witness, Sat revised target witness ∧
        Realizes (Iface revised) (exhibit core.exhibit) witness) :
    Answer subject revised source where
  exhibit := exhibit answer.exhibit
  ledger := answer.ledger
  holds :=
    let ⟨witness, satisfaction, realization⟩ := transform answer.target answer.toCore
    ⟨answer.target, witness, answer.denotation, satisfaction, realization⟩

/-- Qualify a source-indexed answer using an explicitly delivered candidate.
The qualified ledger lists the exact answer's premises, then the candidate's. -/
@[trust_claim] def Answer.qualify {X C : Type u} {subject : Subject X} {source : Src subject}
    {anchor : Request X} (answer : Answer subject anchor source)
    (interface : Interface C) (guarantee : Guarantee (Wit anchor) C)
    (candidate : CoreAnswer (request interface guarantee) answer.witness) :
    Answer subject (RePPL.Ag.qualify anchor interface guarantee) source where
  exhibit := candidate.exhibit
  ledger := answer.ledger.append candidate.ledger
  holds := ⟨answer.target, candidate.witness, answer.denotation,
    ⟨answer.witness, answer.satisfaction, candidate.satisfaction⟩, candidate.realization⟩

/-- Answer a qualified request from the anchor's satisfaction at the source's
target, a guarantee and a realized candidate. No exact answer is needed, so a
candidate that only relates to the exact witness, such as a kernel that leaves
the requested law invariant, answers without an exact sampler. The ledger is
empty; a plan appends the premises it discharged. Inlining keeps the answer
computable where a plan builds it in compiled code. -/
@[macro_inline, trust_claim] def Answer.ofGuarantee {X C : Type u} {S : Subject X}
    {program : Src S} {target : X}
    {anchor : Request X} {interface : Interface C} {g : Guarantee (Wit anchor) C}
    {exact : Wit anchor} {candidate : C}
    (denotation : Sem S program target) (anchorSat : Sat anchor target exact)
    (guarantee : g exact candidate) (implementation : Realizer interface candidate) :
    Answer S (RePPL.Ag.qualify anchor interface g) program where
  exhibit := implementation.exhibit
  ledger := .nil
  holds := ⟨target, candidate, denotation, ⟨exact, anchorSat, guarantee⟩,
    implementation.realization⟩

/-- Weaken a guarantee with an explicit evidence map and the same interface. -/
def CoreAnswer.weakenQualification {X C : Type u} {anchor : Request X}
    {interface : Interface C} {strong weak : Guarantee (Wit anchor) C} {target : X}
    (answer : CoreAnswer (RePPL.Ag.qualify anchor interface strong) target)
    (weaken : ∀ exact candidate, strong exact candidate → weak exact candidate) :
    CoreAnswer (RePPL.Ag.qualify anchor interface weak) target where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds :=
    let ⟨exact, satisfaction, proof⟩ := answer.satisfaction
    ⟨answer.witness, ⟨exact, satisfaction, weaken _ _ proof⟩, answer.realization⟩

/-- Source-preserving guarantee weakening requires the same candidate delivery. -/
@[trust_claim] def Answer.weakenQualification {X C : Type u} {subject : Subject X} {source : Src subject}
    {anchor : Request X} {interface : Interface C}
    {strong weak : Guarantee (Wit anchor) C}
    (answer : Answer subject (RePPL.Ag.qualify anchor interface strong) source)
    (weaken : ∀ exact candidate, strong exact candidate → weak exact candidate) :
    Answer subject (RePPL.Ag.qualify anchor interface weak) source :=
  answer.mapCore id fun _ core => (core.weakenQualification weaken).holds

/-- Flatten nested qualification without changing the final exhibit. -/
def CoreAnswer.flattenQualification {X C D : Type u} {anchor : Request X}
    {middleInterface : Interface C} {finalInterface : Interface D}
    {first : Guarantee (Wit anchor) C} {second : Guarantee C D}
    {target : X}
    (answer : CoreAnswer
      (RePPL.Ag.qualify (RePPL.Ag.qualify anchor middleInterface first)
        finalInterface second) target) :
    CoreAnswer (RePPL.Ag.qualify anchor finalInterface (Guarantee.comp first second))
      target where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := ⟨answer.witness, (qualify_comp anchor middleInterface finalInterface first second
    target answer.witness).1 answer.satisfaction, answer.realization⟩

/-- Restore nested qualification while preserving the final delivery evidence. -/
def CoreAnswer.nestQualification {X C D : Type u} {anchor : Request X}
    (middleInterface : Interface C) {finalInterface : Interface D}
    {first : Guarantee (Wit anchor) C} {second : Guarantee C D}
    {target : X}
    (answer : CoreAnswer
      (RePPL.Ag.qualify anchor finalInterface (Guarantee.comp first second)) target) :
    CoreAnswer
      (RePPL.Ag.qualify (RePPL.Ag.qualify anchor middleInterface first)
        finalInterface second) target where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := ⟨answer.witness, (qualify_comp anchor middleInterface finalInterface first second
    target answer.witness).2 answer.satisfaction, answer.realization⟩

/-- Source-preserving associator from nested to composed qualification. -/
@[trust_claim] def Answer.flattenQualification {X C D : Type u} {subject : Subject X} {source : Src subject}
    {anchor : Request X} {middleInterface : Interface C} {finalInterface : Interface D}
    {first : Guarantee (Wit anchor) C} {second : Guarantee C D}
    (answer : Answer subject
      (RePPL.Ag.qualify (RePPL.Ag.qualify anchor middleInterface first)
        finalInterface second) source) :
    Answer subject (RePPL.Ag.qualify anchor finalInterface (Guarantee.comp first second))
      source :=
  answer.mapCore id fun _ core => (core.flattenQualification).holds

/-- Source-preserving associator from composed to nested qualification. -/
@[trust_claim] def Answer.nestQualification {X C D : Type u} {subject : Subject X} {source : Src subject}
    {anchor : Request X} (middleInterface : Interface C) {finalInterface : Interface D}
    {first : Guarantee (Wit anchor) C} {second : Guarantee C D}
    (answer : Answer subject
      (RePPL.Ag.qualify anchor finalInterface (Guarantee.comp first second)) source) :
    Answer subject
      (RePPL.Ag.qualify (RePPL.Ag.qualify anchor middleInterface first)
        finalInterface second) source :=
  answer.mapCore id fun _ core => (core.nestQualification middleInterface).holds

/-- Identity qualification reuses the original exact witness and interface. -/
def CoreAnswer.identityQualification {X : Type u} {anchor : Request X} {target : X}
    (answer : CoreAnswer anchor target) :
    CoreAnswer (RePPL.Ag.qualify anchor (Iface anchor) Guarantee.identity) target where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := ⟨answer.witness, ⟨answer.witness, answer.satisfaction, rfl⟩, answer.realization⟩

/-- Eliminate identity qualification only when the delivery interface agrees. -/
def CoreAnswer.removeIdentityQualification {X : Type u} {anchor : Request X} {target : X}
    (answer : CoreAnswer (RePPL.Ag.qualify anchor (Iface anchor) Guarantee.identity)
      target) :
    CoreAnswer anchor target where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := ⟨answer.witness, (qualify_identity anchor target answer.witness).1 answer.satisfaction,
    answer.realization⟩

def Answer.identityQualification {X : Type u} {subject : Subject X} {source : Src subject}
    {anchor : Request X} (answer : Answer subject anchor source) :
    Answer subject (RePPL.Ag.qualify anchor (Iface anchor) Guarantee.identity) source :=
  answer.mapCore id fun _ core => (core.identityQualification).holds

def Answer.removeIdentityQualification {X : Type u} {subject : Subject X} {source : Src subject}
    {anchor : Request X}
    (answer : Answer subject (RePPL.Ag.qualify anchor (Iface anchor) Guarantee.identity)
      source) :
    Answer subject anchor source :=
  answer.mapCore id fun _ core => (core.removeIdentityQualification).holds

@[simp, trust_claim] theorem Answer.identityQualification_roundtrip {X : Type u}
    {subject : Subject X} {source : Src subject} {anchor : Request X}
    (answer : Answer subject anchor source) :
    answer.identityQualification.removeIdentityQualification = answer :=
  rfl

@[simp, trust_claim] theorem Answer.flattenQualification_roundtrip {X C D : Type u}
    {subject : Subject X} {source : Src subject} {anchor : Request X}
    {middleInterface : Interface C} {finalInterface : Interface D}
    {first : Guarantee (Wit anchor) C} {second : Guarantee C D}
    (answer : Answer subject
      (RePPL.Ag.qualify (RePPL.Ag.qualify anchor middleInterface first)
        finalInterface second) source) :
    answer.flattenQualification.nestQualification middleInterface = answer :=
  rfl

end RePPL.Ag
