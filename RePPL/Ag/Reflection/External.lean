import RePPL.Ag.Answer
import RePPL.Refinement
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

universe u v

variable {X : Type u}

/-- A source artifact, its exhibit, and the Lean check that accepts it. -/
structure ContributionSpec (X : Type u) : Type (u + 1) where
  request : Request X
  target : X
  Artifact : Type u
  read : Artifact → RequestExh request
  check : Artifact → Bool
  check_sound : ∀ artifact, check artifact = true →
    ∃ witness, Sat request target witness ∧
      Realizes (Iface request) (read artifact) witness

/-- An unchecked artifact can be used only with separate soundness evidence. -/
def ContributionSpec.unchecked (request : Request X) (target : X)
    (Artifact : Type u) (read : Artifact → RequestExh request) :
    ContributionSpec X where
  request := request
  target := target
  Artifact := Artifact
  read := read
  check := fun _ => false
  check_sound := by
    intro artifact accepted
    simp at accepted

/-- The supplied exhibit realizes a witness satisfying the request at its target. -/
def ContributionSound (spec : ContributionSpec X)
    (artifact : spec.Artifact) : Prop :=
  ∃ witness, Sat spec.request spec.target witness ∧
    Realizes (Iface spec.request) (spec.read artifact) witness

/-- The checker is part of the specification, so an artifact is never trusted by origin. -/
def checkContribution (spec : ContributionSpec X)
    (artifact : spec.Artifact) : Bool := spec.check artifact

@[trust_claim] theorem checkContribution_sound {spec : ContributionSpec X}
    {artifact : spec.Artifact}
    (accepted : checkContribution spec artifact = true) :
    ContributionSound spec artifact :=
  spec.check_sound artifact accepted

/-- A sound artifact supplies the exhibit and contract of a core answer. -/
def CoreAnswer.ofContribution (spec : ContributionSpec X)
    (artifact : spec.Artifact) (sound : ContributionSound spec artifact)
    (ledger : Ledger := .nil) : CoreAnswer spec.request spec.target where
  exhibit := spec.read artifact
  ledger := ledger
  holds := sound

/-- Lift a contribution through the source's denotation equation. -/
def Answer.ofContribution {S : Subject X} {source : Src S}
    (spec : ContributionSpec X) (denotes : Sem S source spec.target)
    (artifact : spec.Artifact) (sound : ContributionSound spec artifact)
    (ledger : Ledger := .nil) : Answer S spec.request source where
  exhibit := spec.read artifact
  ledger := ledger
  holds := by
    obtain ⟨witness, satisfies, realizes⟩ := sound
    exact ⟨spec.target, witness, denotes, satisfies, realizes⟩

/-- The sole residual premise is the contract for this artifact. -/
def externalPlan (spec : ContributionSpec X) (artifact : spec.Artifact) :
    Refinement (CoreAnswer spec.request spec.target) :=
  Refinement.dependent (ContributionSound spec artifact) fun sound =>
    Refinement.solved (CoreAnswer.ofContribution spec artifact sound)

/-- A requesting derivation turns a sound subanswer into a sound parent answer. -/
structure CutRule {Y : Type u} (subRequest : Request Y) (subTarget : Y)
    (request : Request X) (target : X) where
  exhibit : RequestExh subRequest → RequestExh request
  sound : ∀ subExhibit,
    (∃ witness, Sat subRequest subTarget witness ∧
      Realizes (Iface subRequest) subExhibit witness) →
    ∃ witness, Sat request target witness ∧
      Realizes (Iface request) (exhibit subExhibit) witness

/-- A root cut retains the subanswer unchanged. -/
def CutRule.identity (request : Request X) (target : X) :
    CutRule request target request target where
  exhibit := id
  sound := by
    intro _ sound
    exact sound

/-- A fold chooses its own sites and attaches site-specific data to supplies. -/
structure ContributionFamily (Site : Type) (X : Site → Type u)
    (Binding : (site : Site) → ContributionSpec (X site) → Type v) where
  spec : (site : Site) → ContributionSpec (X site)
  supplied : (site : Site) → Option ((spec site).Artifact × Binding site (spec site))

/-- Only the artifact's contribution contract enters family soundness. -/
def ContributionFamily.Sound {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (family : ContributionFamily Site X Binding) : Prop :=
  ∀ site supply, family.supplied site = some supply →
    ContributionSound (family.spec site) supply.1

/-- The case with no externally supplied site. -/
def ContributionFamily.empty {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (spec : (site : Site) → ContributionSpec (X site)) :
    ContributionFamily Site X Binding := ⟨spec, fun _ => none⟩

@[trust_claim] theorem ContributionFamily.empty_sound {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (spec : (site : Site) → ContributionSpec (X site)) :
    (ContributionFamily.empty (Binding := Binding) spec).Sound := by
  intro site supply supplied
  cases supplied

@[trust_claim] theorem ContributionFamily.sound_of_checked {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (family : ContributionFamily Site X Binding)
    (accepted : ∀ site supply, family.supplied site = some supply →
      checkContribution (family.spec site) supply.1 = true) :
    family.Sound := by
  intro site supply supplied
  exact checkContribution_sound (accepted site supply supplied)

/-- Supplied entries carry a binding and proof of their artifact's contract. -/
structure ContributionFamily.Proved (Site : Type) (X : Site → Type u)
    (Binding : (site : Site) → ContributionSpec (X site) → Type v) where
  spec : (site : Site) → ContributionSpec (X site)
  supplied : (site : Site) → Option
    ((artifact : (spec site).Artifact) ×'
      (Binding site (spec site) ×' ContributionSound (spec site) artifact))

/-- Forget the proofs while retaining each artifact and its binding. -/
@[implicit_reducible] def ContributionFamily.Proved.toFamily {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (proved : ContributionFamily.Proved Site X Binding) :
    ContributionFamily Site X Binding where
  spec := proved.spec
  supplied := fun site => (proved.supplied site).map (fun entry => (entry.1, entry.2.1))

/-- Soundness is a projection from each supplied entry. -/
@[trust_claim] theorem ContributionFamily.Proved.sound {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (proved : ContributionFamily.Proved Site X Binding) : proved.toFamily.Sound := by
  intro site supply supplied
  cases selected : proved.supplied site with
  | none => simp [ContributionFamily.Proved.toFamily, selected] at supplied
  | some entry =>
      have same : (entry.1, entry.2.1) = supply := by
        simpa [ContributionFamily.Proved.toFamily, selected] using supplied
      cases same
      exact entry.2.2

/-- Supplied entries carry a binding and successful check of their artifact. -/
structure ContributionFamily.Checked (Site : Type) (X : Site → Type u)
    (Binding : (site : Site) → ContributionSpec (X site) → Type v) where
  spec : (site : Site) → ContributionSpec (X site)
  supplied : (site : Site) → Option
    ((artifact : (spec site).Artifact) ×'
      (Binding site (spec site) ×'
        (checkContribution (spec site) artifact = true)))

/-- Convert each accepted check to a proof, preserving the site's binding. -/
def ContributionFamily.Checked.toProved {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (checked : ContributionFamily.Checked Site X Binding) :
    ContributionFamily.Proved Site X Binding where
  spec := checked.spec
  supplied := fun site => (checked.supplied site).map fun entry =>
    ⟨entry.1, ⟨entry.2.1, checkContribution_sound entry.2.2⟩⟩

/-- A checked family is also a raw family of source artifacts. -/
def ContributionFamily.Checked.toFamily {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (checked : ContributionFamily.Checked Site X Binding) :
    ContributionFamily Site X Binding :=
  checked.toProved.toFamily

@[trust_claim] theorem ContributionFamily.Checked.sound {Site : Type} {X : Site → Type u}
    {Binding : (site : Site) → ContributionSpec (X site) → Type v}
    (checked : ContributionFamily.Checked Site X Binding) : checked.toFamily.Sound :=
  checked.toProved.sound

/-- A sound contribution fills a requesting cut without strengthening the request. -/
@[trust_claim] theorem external_cut_sound {Y : Type u} {spec : ContributionSpec Y}
    {request : Request X} {target : X}
    (rule : CutRule spec.request spec.target request target)
    {artifact : spec.Artifact} (sound : ContributionSound spec artifact) :
    ∃ witness, Sat request target witness ∧
      Realizes (Iface request) (rule.exhibit (spec.read artifact)) witness :=
  rule.sound (spec.read artifact) sound

end RePPL.Ag
