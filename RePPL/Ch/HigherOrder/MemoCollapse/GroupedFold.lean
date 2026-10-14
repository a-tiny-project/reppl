import RePPL.Ch.HigherOrder.MemoCollapse
import RePPL.Ch.HigherOrder.MemoCollapse.ReadView
import RePPL.Ch.HigherOrder.MemoCollapse.Grouped
import RePPL.Ch.HigherOrder.Conservativity

set_option autoImplicit false

/-!
# The grouped fold as a program

A read view whose atoms each read one key scores the prior table by the
product of the atoms' likelihoods. The grouped program draws the allocation,
then the table from the posteriors at every key's statistic, and scores the
fold's evidence once. Both are written once for every list of atoms: the
statistic at a key is a `listFold` over the atoms, and the evidence is a
`listFold` that carries the atoms already folded.

`grouped_program_law` is the grouped fold's law as programs: given a key
equality, the per-key sequential contract on the carrier, and a prior table
whose body is the posterior at the starting statistic, the view's program and
the grouped program have one law.

The fold is quadratic in the atoms, each atom's statistic folding the atoms
after it, since Church has no finite maps: the law, not the cost, is what this
program delivers.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

/-- An equality of keys written as a value, true exactly at equal keys. -/
structure KeyEquality (key : Ty) where
  same : {current : Ctx} → Val current key → Val current key → Val current .bool
  interpretable : ∀ {current : Ctx} {left right : Val current key}, Interpretable left →
    Interpretable right → Interpretable (same left right)
  sound : ∀ {current : Ctx} {left right : Val current key} (leftI : Interpretable left)
    (rightI : Interpretable right) (input : (environment current).Carrier),
    interpret (same left right) (interpretable leftI rightI) input = true ↔
      interpret left leftI input = interpret right rightI input

/-- A per-key sequential update beneath an allocation: the starting statistic,
an atom's update of the statistic at its key and its evidence there, and the
posterior at a statistic. -/
structure KeyUpdate (context : Ctx) (alloc site stats value : Ty) where
  initial : Val (alloc :: context) stats
  update : Val (stats :: site :: alloc :: context) stats
  evidence : Val (stats :: site :: alloc :: context) .nnreal
  posterior : Code (stats :: alloc :: context) .prob value

/-- The parts of an update are interpretable. -/
structure KeyUpdate.Ready {context : Ctx} {alloc site stats value : Ty}
    (u : KeyUpdate context alloc site stats value) : Prop where
  initial : Interpretable u.initial
  update : Interpretable u.update
  evidence : Interpretable u.evidence
  posterior : Interpretable u.posterior

/-- A grouped fold: the atoms, the key each reads, and the per-key update. -/
structure Grouped (context : Ctx) (alloc site key value stats : Ty) where
  sites : Val (alloc :: context) (.list site)
  keyOf : Val (site :: alloc :: context) key
  update : KeyUpdate context alloc site stats value

namespace Grouped

variable {context : Ctx} {alloc site key value stats observed : Ty}
  (g : Grouped context alloc site key value stats) (equality : KeyEquality key)

/-- The statistic at a key after folding a list of atoms, beneath a renaming
of the allocation. -/
def statAt {current : Ctx} (below : Renaming (alloc :: context) current) (at_ : Val current key)
    (atoms : Val current (.list site)) : Val current stats :=
  .listFold (.lam (.lam (.ite
      (equality.same ((at_.weaken site).weaken stats) ((g.keyOf.rename (Renaming.lift below)).weaken stats))
      (g.update.update.rename (Renaming.lift (Renaming.lift below))) (.var .head))))
    (g.update.initial.rename below) atoms

/-- The atoms already folded beneath the evidence's accumulator. -/
abbrev Accumulated (site : Ty) : Ty := .product .nnreal (.list site)

/-- The evidence's step reads the statistic at the atom's key over the atoms
already folded. -/
def evidenceImages :
    Ch.Substitution (stats :: site :: alloc :: context) (Accumulated site :: site :: alloc :: context) :=
  fun {_} boundVar => match boundVar with
    | .head => g.statAt equality (fun boundVar => .tail (.tail boundVar)) (g.keyOf.weaken _)
        (.projectSecond (.var .head))
    | .tail boundVar => .var (.tail boundVar)

/-- The evidence and the atoms folded so far. -/
def evidenceFold : Val (alloc :: context) (Accumulated site) :=
  .listFold (.lam (.lam (.pair
      (.nnrealMul (g.update.evidence.subst (g.evidenceImages equality)) (.projectFirst (.var .head)))
      (.listCons (.var (.tail .head)) (.projectSecond (.var .head))))))
    (.pair (.nnrat 1) .listNil) g.sites

/-- The fold's evidence. -/
def evidence : Val (alloc :: context) .nnreal :=
  .projectFirst (g.evidenceFold equality)

/-- The posterior's statistic at the table's key: the fold over every atom. -/
def posteriorImages : Ch.Substitution (stats :: alloc :: context) (key :: alloc :: context) :=
  fun {_} boundVar => match boundVar with
    | .head => g.statAt equality (Renaming.weaken key) (.var .head) (g.sites.weaken key)
    | .tail boundVar => .var (.tail boundVar)

/-- The table's body: the posterior at the key's statistic. -/
def posteriorBody : Code (key :: alloc :: context) .prob value :=
  g.update.posterior.subst (g.posteriorImages equality)

/-- Draw the allocation, then the table from the posteriors, score the fold's
evidence, and observe. -/
def program (keyEvidence : Key key) (allocation : Code context .sfin alloc)
    (observe : Val (.arrow key value :: alloc :: context) observed) : Code context .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) allocation
    (Phrase.bind (left := .prob) (right := .sfin) (.mem keyEvidence (g.posteriorBody equality))
      (Phrase.bind (left := .sfin) (right := .sfin) (.score ((g.evidence equality).weaken _))
        (.lift (.ret (observe.weaken .unit)))))

/-- The parts of a grouped fold are interpretable. -/
structure Ready : Prop where
  sites : Interpretable g.sites
  keyOf : Interpretable g.keyOf
  update : g.update.Ready

variable {g} {equality}

theorem statAt_interpretable (ready : g.Ready) {current : Ctx} (below : Renaming (alloc :: context) current)
    {at_ : Val current key} (atI : Interpretable at_) {atoms : Val current (.list site)}
    (atomsI : Interpretable atoms) : Interpretable (g.statAt equality below at_ atoms) :=
  ⟨⟨equality.interpretable ((atI.rename _).rename _) ((ready.keyOf.rename _).rename _),
      ready.update.update.rename _, trivial⟩, ready.update.initial.rename _, atomsI⟩

theorem evidenceImages_interpretable (ready : g.Ready) :
    SubstitutionInterpretable (g.evidenceImages equality) := by
  intro _ boundVar
  cases boundVar with
  | head => exact statAt_interpretable ready _ (ready.keyOf.rename _) (by trivial)
  | tail boundVar => trivial

theorem evidenceFold_interpretable (ready : g.Ready) : Interpretable (g.evidenceFold equality) :=
  ⟨⟨⟨ready.update.evidence.subst _ (evidenceImages_interpretable ready), trivial⟩, trivial, trivial⟩,
    ⟨trivial, trivial⟩, ready.sites⟩

theorem evidence_interpretable (ready : g.Ready) : Interpretable (g.evidence equality) :=
  evidenceFold_interpretable ready

theorem posteriorImages_interpretable (ready : g.Ready) :
    SubstitutionInterpretable (g.posteriorImages equality) := by
  intro _ boundVar
  cases boundVar with
  | head => exact statAt_interpretable ready _ (by trivial) (ready.sites.rename _)
  | tail boundVar => trivial

theorem posteriorBody_interpretable (ready : g.Ready) : Interpretable (g.posteriorBody equality) :=
  ready.update.posterior.subst _ (posteriorImages_interpretable ready)

theorem program_interpretable (ready : g.Ready) (keyEvidence : Key key)
    (resultEvidence : Semantics.FirstOrder value) {allocation : Code context .sfin alloc}
    (allocationI : Interpretable allocation) {observe : Val (.arrow key value :: alloc :: context) observed}
    (observeI : Interpretable observe) :
    Interpretable (g.program equality keyEvidence allocation observe) :=
  ⟨allocationI, Interpretable.mem_firstOrder keyEvidence (posteriorBody_interpretable ready) resultEvidence,
    (evidence_interpretable ready).rename _, observeI.rename _⟩

/-! ### The folds' meanings -/

section Meaning

open Classical

variable (ready : g.Ready)

/-- The statistic's fold on the carrier: at the key `at`, each atom whose key
equals it updates the statistic. -/
noncomputable def statFold (z : (space alloc).Carrier) (input : (environment context).Carrier)
    (at_ : (space key).Carrier) (atoms : List (space site).Carrier) : (space stats).Carrier :=
  atoms.foldr (fun atom statistic =>
      if at_ = interpret g.keyOf ready.keyOf (atom, z, input) then
        interpret g.update.update ready.update.update (statistic, atom, z, input) else statistic)
    (interpret g.update.initial ready.update.initial (z, input))

theorem ite_of_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) {first second third fourth : α}
    (firstSame : first = third) (secondSame : second = fourth) :
    (if p then first else second) = if q then third else fourth := by
  subst firstSame secondSame
  by_cases held : p
  · rw [ite_eq_left held, ite_eq_left (same.mp held)]
  · rw [ite_eq_right held, ite_eq_right fun other => held (same.mpr other)]

theorem cond_of_iff {c : Bool} {held : Prop} (sound : c = true ↔ held) {α : Type} (first second : α) :
    cond c first second = if held then first else second := by
  by_cases inside : held
  · rw [ite_eq_left inside, sound.mpr inside]
    rfl
  · rw [ite_eq_right inside, Bool.eq_false_iff.mpr fun same => inside (sound.mp same)]
    rfl

/-- The statistic value folds the atoms at its key. -/
theorem interpret_statAt {current : Ctx} (below : Renaming (alloc :: context) current)
    {at_ : Val current key} (atI : Interpretable at_) {atoms : Val current (.list site)}
    (atomsI : Interpretable atoms) (interpretable : Interpretable (g.statAt equality below at_ atoms))
    (point : (environment current).Carrier) (z : (space alloc).Carrier) (input : (environment context).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var (alloc :: context) ty),
      lookup (below boundVar) point = lookup boundVar (z, input)) :
    interpret (g.statAt equality below at_ atoms) interpretable point =
      statFold ready z input (interpret at_ atI point) (interpret atoms atomsI point) := by
  refine (interpret_listFold _ _ _ interpretable point).trans ?_
  unfold statFold
  have initialAt := interpret_rename_at g.update.initial ready.update.initial below
    interpretable.2.1 point (z, input) agreement
  rw [initialAt]
  refine congrArg (fun step => List.foldr step _ (interpret atoms atomsI point))
    (funext fun atom => funext fun statistic => ?_)
  have keyAt := interpret_rename_at g.keyOf ready.keyOf (Renaming.lift below)
    ((ready.keyOf.rename _)) (atom, point) (atom, z, input) fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact agreement boundVar
  have updateAt := interpret_rename_at g.update.update ready.update.update (Renaming.lift (Renaming.lift below))
    interpretable.1.2.1 (statistic, atom, point) (statistic, atom, z, input) fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar => exact agreement boundVar
  refine (MemoBlock.interpret_ite_apply
    (condition := equality.same ((at_.weaken site).weaken stats) ((g.keyOf.rename (Renaming.lift below)).weaken stats))
    (left := g.update.update.rename (Renaming.lift (Renaming.lift below))) (right := .var .head)
    interpretable.1 interpretable.1.1 interpretable.1.2.1 trivial
    (statistic, atom, point)).trans ?_
  refine (cond_of_iff (equality.sound (current := stats :: site :: current) ((atI.rename _).rename _)
    ((ready.keyOf.rename _).rename _) (statistic, atom, point)) _ _).trans ?_
  have atAt : interpret ((at_.weaken site).weaken stats) ((atI.rename _).rename _) (statistic, atom, point) =
      interpret at_ atI point :=
    (interpret_rename_at (at_.weaken site) (atI.rename _) (Renaming.weaken stats) ((atI.rename _).rename _)
      (statistic, atom, point) (atom, point) fun _ => rfl).trans
      (interpret_rename_at at_ atI (Renaming.weaken site) (atI.rename _) (atom, point) point fun _ => rfl)
  have keyAtom : interpret ((g.keyOf.rename (Renaming.lift below)).weaken stats) ((ready.keyOf.rename _).rename _)
      (statistic, atom, point) = interpret g.keyOf ready.keyOf (atom, z, input) :=
    (interpret_rename_at (g.keyOf.rename (Renaming.lift below)) (ready.keyOf.rename _) (Renaming.weaken stats)
      ((ready.keyOf.rename _).rename _) (statistic, atom, point) (atom, point) fun _ => rfl).trans keyAt
  exact ite_of_iff (Iff.of_eq (congr (congrArg Eq atAt) keyAtom)) updateAt rfl

/-- The evidence's fold on the carrier: each atom's evidence at its key's
statistic over the atoms after it, and the atoms folded. -/
noncomputable def evidenceStep (z : (space alloc).Carrier) (input : (environment context).Carrier)
    (atom : (space site).Carrier) (current : (space (Accumulated site)).Carrier) :
    (space (Accumulated site)).Carrier :=
  (Semantics.base.nnrealMul (interpret g.update.evidence ready.update.evidence
      (statFold ready z input (interpret g.keyOf ready.keyOf (atom, z, input)) current.2, atom, z, input))
    current.1, atom :: current.2)

theorem interpret_evidenceFold (interpretable : Interpretable (g.evidenceFold equality))
    (z : (space alloc).Carrier) (input : (environment context).Carrier) :
    interpret (g.evidenceFold equality) interpretable (z, input) =
      (interpret g.sites ready.sites (z, input)).foldr (evidenceStep ready z input)
        (Semantics.base.nnrealLiteral 1, []) := by
  refine (interpret_listFold _ _ _ interpretable (z, input)).trans ?_
  refine congrArg (fun step => List.foldr step _ (interpret g.sites ready.sites (z, input)))
    (funext fun atom => funext fun current => ?_)
  refine Prod.ext ?_ rfl
  show Semantics.base.nnrealMul (interpret (g.update.evidence.subst (g.evidenceImages equality))
      interpretable.1.1.1 (current, atom, z, input)) current.1 = _
  refine congrArg (Semantics.base.nnrealMul · current.1) ?_
  refine interpret_subst_at g.update.evidence ready.update.evidence (g.evidenceImages equality)
    (evidenceImages_interpretable ready) _ _ _ fun boundVar => ?_
  cases boundVar with
  | head =>
      exact (interpret_statAt ready (current := Accumulated site :: site :: alloc :: context)
        (fun boundVar => .tail (.tail boundVar)) (ready.keyOf.rename _) (by trivial) _ (current, atom, z, input) z input
        fun _ => rfl).trans (congrArg (statFold ready z input · current.2)
          (interpret_rename_at g.keyOf ready.keyOf _ _ _ _ fun _ => rfl))
  | tail boundVar => rfl

end Meaning

/-! ### The grouped fold's law -/

section Law

open Classical
open Problib.Real Problib.Measure Problib.Measure.Measure

variable (ready : g.Ready) {view : ReadView context alloc site key value} (viewReady : view.Ready)
  {score : Val (value :: site :: alloc :: context) .nnreal} (scoreI : Interpretable score)

/-- The view's atoms each read the grouped fold's key and score the value
there. -/
structure Keyed : Prop where
  sites : ∀ point, interpret view.sites viewReady.sites point = interpret g.sites ready.sites point
  reads : ∀ atom z input, interpret view.reads viewReady.reads (atom, z, input) =
    [interpret g.keyOf ready.keyOf (atom, z, input)]
  likelihood : ∀ entry atom z input, interpret view.likelihood viewReady.likelihood ([entry], atom, z, input) =
    interpret score scoreI (entry, atom, z, input)

/-- The per-key sequential contract on the carrier: the posterior at a
statistic, weighted by an atom's likelihood, is the atom's evidence times the
posterior at the updated statistic. -/
def Contract (resultEvidence : Semantics.FirstOrder value) : Prop :=
  ∀ (z : (space alloc).Carrier) (input : (environment context).Carrier) (statistic : (space stats).Carrier)
    (atom : (space site).Carrier),
    (lawMeasure .prob resultEvidence
        (interpret g.update.posterior ready.update.posterior (statistic, z, input))).withDensity
      (fun entry => ENNReal.finite (interpret score scoreI (ofAtomic resultEvidence entry, atom, z, input))) =
      Measure.smul (ENNReal.finite (interpret g.update.evidence ready.update.evidence (statistic, atom, z, input)))
        (lawMeasure .prob resultEvidence (interpret g.update.posterior ready.update.posterior
          (interpret g.update.update ready.update.update (statistic, atom, z, input), z, input)))

variable {ready} {viewReady} {scoreI}

/-- A list's product of finite weights is the product of their masses. -/
theorem finite_foldr {α : Type} (items : List α) (weight : α → (space .nnreal).Carrier) :
    ENNReal.finite (items.foldr (fun item total => Semantics.base.nnrealMul (weight item) total)
        (Semantics.base.nnrealLiteral 1)) =
      Pi.massProduct items fun item => ENNReal.finite (weight item) := by
  induction items with
  | nil => exact ENNReal.ofRat_one
  | cons item rest induction =>
      rw [Pi.massProduct_cons, ← induction]
      exact (ENNReal.finite_mul_finite _ _).symm

/-- The statistic's fold is the measure-level key fold at the key's carrier. -/
theorem statFold_keyFold (z : (space alloc).Carrier) (input : (environment context).Carrier)
    (keyEvidence : Key key) (at_ : (space key).Carrier) (atoms : List (space site).Carrier) :
    statFold ready z input at_ atoms =
      (PerKey.keyFold (fun atom => toAtomic keyEvidence.countable.firstOrder
          (interpret g.keyOf ready.keyOf (atom, z, input)))
        (fun statistic atom => interpret g.update.update ready.update.update (statistic, atom, z, input))
        (fun statistic atom => interpret g.update.evidence ready.update.evidence (statistic, atom, z, input))
        atoms (interpret g.update.initial ready.update.initial (z, input))
        (toAtomic keyEvidence.countable.firstOrder at_)).1 := by
  induction atoms with
  | nil => rfl
  | cons atom rest induction =>
      change (if at_ = interpret g.keyOf ready.keyOf (atom, z, input) then
          interpret g.update.update ready.update.update (statFold ready z input at_ rest, atom, z, input)
          else statFold ready z input at_ rest) =
        ((if toAtomic keyEvidence.countable.firstOrder at_ = toAtomic keyEvidence.countable.firstOrder
            (interpret g.keyOf ready.keyOf (atom, z, input)) then _ else _ : (space stats).Carrier × ENNReal)).1
      by_cases same : at_ = interpret g.keyOf ready.keyOf (atom, z, input)
      · rw [ite_eq_left same, ite_eq_left (congrArg _ same), induction]
        rfl
      · rw [ite_eq_right same, ite_eq_right fun equal => same (by
          rw [← ofAtomic_toAtomic keyEvidence.countable.firstOrder at_, equal, ofAtomic_toAtomic]), induction]
        rfl

/-- The evidence's fold carries the atoms and the grouped fold's evidence. -/
theorem evidenceStep_fold (z : (space alloc).Carrier) (input : (environment context).Carrier)
    (keyEvidence : Key key) (atoms : List (space site).Carrier) :
    (atoms.foldr (evidenceStep ready z input) (Semantics.base.nnrealLiteral 1, [])).2 = atoms ∧
      ENNReal.finite (atoms.foldr (evidenceStep ready z input) (Semantics.base.nnrealLiteral 1, [])).1 =
        (PerKey.groupedFold (fun atom => toAtomic keyEvidence.countable.firstOrder
            (interpret g.keyOf ready.keyOf (atom, z, input)))
          (fun statistic atom => interpret g.update.update ready.update.update (statistic, atom, z, input))
          (fun statistic atom => interpret g.update.evidence ready.update.evidence (statistic, atom, z, input))
          atoms fun _ => interpret g.update.initial ready.update.initial (z, input)).2 := by
  induction atoms with
  | nil => exact ⟨rfl, ENNReal.ofRat_one⟩
  | cons atom rest induction =>
      refine ⟨congrArg (atom :: ·) induction.1, ?_⟩
      change ENNReal.finite (Semantics.base.nnrealMul (interpret g.update.evidence ready.update.evidence
          (statFold ready z input (interpret g.keyOf ready.keyOf (atom, z, input))
            (rest.foldr (evidenceStep ready z input) (Semantics.base.nnrealLiteral 1, [])).2, atom, z, input))
          (rest.foldr (evidenceStep ready z input) (Semantics.base.nnrealLiteral 1, [])).1) =
        ENNReal.mul (ENNReal.finite (interpret g.update.evidence ready.update.evidence
          ((PerKey.groupedFold _ _ _ rest _).1 _, atom, z, input))) (PerKey.groupedFold _ _ _ rest _).2
      rw [show Semantics.base.nnrealMul = Real.NNReal.mul from rfl, ← ENNReal.finite_mul_finite, induction.2,
        induction.1, statFold_keyFold z input keyEvidence, PerKey.groupedFold_statistic]

/-- The grouped fold's law as programs. The view's program, drawing the prior
table, has the law of the grouped program, drawing the table from the
posteriors at the fold's statistics and scoring the fold's evidence, when the
prior table's body has the posterior's law at the starting statistic and each atom
updates the posterior at its key. -/
@[trust_claim] theorem grouped_program_law (keyed : g.Keyed ready viewReady scoreI)
    (keyEvidence : Key key) (resultEvidence : Semantics.FirstOrder value)
    (contract : g.Contract ready scoreI resultEvidence)
    {body : Code (key :: context) .prob value} (bodyI : Interpretable body)
    (prior : ∀ (at_ : (space key).Carrier) (z : (space alloc).Carrier) (input : (environment context).Carrier),
      lawMeasure .prob resultEvidence (interpret body bodyI (at_, input)) =
        lawMeasure .prob resultEvidence (interpret g.update.posterior ready.update.posterior
          (interpret g.update.initial ready.update.initial (z, input), z, input)))
    {allocation : Code context .sfin alloc} (allocationI : Interpretable allocation)
    {observe : Val (.arrow key value :: alloc :: context) observed} (observeI : Interpretable observe)
    (input : (environment context).Carrier) :
    interpret (view.program allocation (.mem keyEvidence body) observe)
        (viewReady.program allocationI (Interpretable.mem_firstOrder keyEvidence bodyI resultEvidence) observeI)
        input =
      interpret (g.program equality keyEvidence allocation observe)
        (program_interpretable ready keyEvidence resultEvidence allocationI observeI) input := by
  refine (interpret_bind_sfin_apply _ _ _ input).trans
    ((SFinite.bind_congr rfl fun z => ?_).trans (interpret_bind_sfin_apply _ _ _ input).symm)
  refine (interpret_bind_embed (context := alloc :: context) (left := .prob) (right := .sfin) _ _ _
    (z, input)).trans (Eq.trans ?_ (interpret_bind_embed (context := alloc :: context) (left := .prob)
      (right := .sfin) _ _ _ (z, input)).symm)
  let memoEvidence : Semantics.FirstOrder (.arrow key value) := .memo keyEvidence resultEvidence
  let keyOrder := keyEvidence.countable.firstOrder
  let atoms := interpret g.sites ready.sites (z, input)
  let keyOfAt : (space site).Carrier → key.denote Semantics.base := fun atom =>
    toAtomic keyOrder (interpret g.keyOf ready.keyOf (atom, z, input))
  let updateAt := fun statistic atom => interpret g.update.update ready.update.update (statistic, atom, z, input)
  let evidenceAt := fun statistic atom => interpret g.update.evidence ready.update.evidence (statistic, atom, z, input)
  let posteriorAt := fun statistic => lawMeasure .prob resultEvidence
    (interpret g.update.posterior ready.update.posterior (statistic, z, input))
  let scoreAt : (space site).Carrier → value.denote Semantics.base → ENNReal := fun atom entry =>
    ENNReal.finite (interpret score scoreI (ofAtomic resultEvidence entry, atom, z, input))
  let start : key.denote Semantics.base → (space stats).Carrier :=
    fun _ => interpret g.update.initial ready.update.initial (z, input)
  let folded := PerKey.groupedFold keyOfAt updateAt evidenceAt atoms start
  have scoreMeasurable : ∀ atom, ENNRealMeasurable resultEvidence.space (scoreAt atom) := fun atom =>
    MemoBlock.finite_measurable resultEvidence (Hom.comp (interpret score scoreI)
      (Space.pair (ofAtomic resultEvidence) (Hom.constant _ _ (atom, z, input))))
  -- The prior table and the posterior table.
  have priorLaw : interpret ((Code.mem keyEvidence body).weaken alloc)
      ((Interpretable.mem_firstOrder keyEvidence bodyI resultEvidence).rename _) (z, input) =
        memValue keyEvidence resultEvidence (interpret body bodyI) input :=
    (interpret_rename_at (Code.mem keyEvidence body) (Interpretable.mem_firstOrder keyEvidence bodyI resultEvidence)
      (Renaming.weaken alloc) _ (z, input) input fun _ => rfl).trans
      (congrArg (fun law => law input) (interpret_mem_firstOrder keyEvidence body bodyI resultEvidence))
  have postLaw : interpret (Code.mem keyEvidence (g.posteriorBody equality))
      (Interpretable.mem_firstOrder keyEvidence (posteriorBody_interpretable ready) resultEvidence) (z, input) =
        memValue keyEvidence resultEvidence (interpret (g.posteriorBody equality)
          (posteriorBody_interpretable ready)) (z, input) := by
    rw [interpret_mem_firstOrder]
  have priorProduct := (memValue_isProduct keyEvidence resultEvidence (interpret body bodyI) input).congr_laws
    (other := fun key => posteriorAt (start key)) fun key => prior _ z input
  have postProduct := (memValue_isProduct keyEvidence resultEvidence
      (interpret (g.posteriorBody equality) (posteriorBody_interpretable ready)) (z, input)).congr_laws
    (other := fun entry => posteriorAt (folded.1 entry)) fun entry => by
      show lawMeasure .prob resultEvidence (interpret (g.posteriorBody equality) (posteriorBody_interpretable ready)
        (ofAtomic keyOrder entry, z, input)) = posteriorAt (folded.1 entry)
      refine congrArg (lawMeasure .prob resultEvidence) ?_
      refine (interpret_subst_at g.update.posterior ready.update.posterior (g.posteriorImages equality)
        (posteriorImages_interpretable ready) _ _ _ fun boundVar => ?_)
      cases boundVar with
      | head =>
          refine (interpret_statAt ready (current := key :: alloc :: context) (Renaming.weaken key)
            (at_ := .var .head) trivial (ready.sites.rename _) _ _ z input fun _ => rfl).trans ?_
          refine ((congrArg (statFold ready z input (ofAtomic keyOrder entry))
            (interpret_rename_at g.sites ready.sites (Renaming.weaken key) (ready.sites.rename _)
              (ofAtomic keyOrder entry, z, input) (z, input) fun _ => rfl)).trans
            (statFold_keyFold z input keyEvidence (ofAtomic keyOrder entry) atoms)).trans ?_
          rw [toAtomic_ofAtomic]
          exact (PerKey.groupedFold_statistic atoms start entry).symm
      | tail boundVar => rfl
  have law := PerKey.grouped_law (ι := key.denote Semantics.base) priorProduct scoreMeasurable
    (fun statistic atom => contract z input statistic atom) atoms postProduct
  -- The view's score at a table read on the carrier.
  have density : ENNRealMeasurable memoEvidence.space fun point =>
      Pi.massProduct atoms fun atom => scoreAt atom (point (keyOfAt atom)) :=
    Pi.massProduct_measurable atoms fun atom _ =>
      (scoreMeasurable atom).comp
        (Space.coordinate_measurable (fun _ : key.denote Semantics.base => resultEvidence.space) (keyOfAt atom))
  have weightAt : ∀ point, ENNReal.finite (interpret view.weight viewReady.weight
      (ofAtomic memoEvidence point, z, input)) = Pi.massProduct atoms fun atom => scoreAt atom (point (keyOfAt atom)) := by
    intro point
    rw [ReadView.interpret_weight viewReady]
    refine (finite_foldr _ (ReadView.atomWeight viewReady (ofAtomic memoEvidence point) z input)).trans ?_
    rw [keyed.sites]
    refine Pi.massProduct_congr fun atom _ => congrArg ENNReal.finite ?_
    unfold ReadView.atomWeight
    rw [keyed.reads]
    exact keyed.likelihood _ atom z input
  have evidenceValue : ENNReal.finite (interpret (g.evidence equality) (evidence_interpretable ready) (z, input)) =
      folded.2 := by
    show ENNReal.finite (interpret (g.evidenceFold equality) (evidenceFold_interpretable ready) (z, input)).1 = _
    rw [interpret_evidenceFold ready]
    exact (evidenceStep_fold z input keyEvidence atoms).2
  rw [priorLaw, postLaw]
  apply QuasiBorel.SFinite.Law.ext
  apply Measure.ext
  intro set measurable
  -- The observation's mass at the set, as a function of the table on the carrier.
  let observeKernel : Hom (atomic memoEvidence) (SFinite.object (space observed)) :=
    Hom.comp (Laws.embed .sfin (space observed)) (Hom.comp
      (interpret (Phrase.lift (Phrase.ret observe)) (MemoBlock.liftRet_interpretable observeI))
      (Space.pair (ofAtomic memoEvidence) (Hom.constant _ _ (z, input))))
  have returnedMeasurable : ENNRealMeasurable memoEvidence.space fun point => (observeKernel point).val set :=
    atomic_measurable memoEvidence observeKernel (by exact measurable)
  -- The two programs' kernels from the table.
  let viewKernel : Hom (space (.arrow key value)) (SFinite.object (space observed)) :=
    Hom.comp (Laws.embed .sfin (space observed)) (Hom.comp
      (interpret (view.scoreObserve observe) (viewReady.scoreObserve observeI))
      (Space.pair (Hom.identity _) (Hom.constant _ _ (z, input))))
  have groupedI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
      (.score ((g.evidence equality).weaken (.arrow key value))) ((Phrase.lift (Phrase.ret observe)).weaken .unit)) :=
    ⟨(evidence_interpretable ready).rename _, (MemoBlock.liftRet_interpretable observeI).rename _⟩
  let groupedKernel : Hom (space (.arrow key value)) (SFinite.object (space observed)) :=
    Hom.comp (Laws.embed .sfin (space observed)) (Hom.comp
      (interpret (Phrase.bind (left := .sfin) (right := .sfin)
          (.score ((g.evidence equality).weaken (.arrow key value))) ((Phrase.lift (Phrase.ret observe)).weaken .unit))
        groupedI)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (z, input))))
  have scoredAt : ∀ point, (viewKernel (ofAtomic memoEvidence point)).val set =
      ENNReal.mul (Pi.massProduct atoms fun atom => scoreAt atom (point (keyOfAt atom)))
        ((observeKernel point).val set) := by
    intro point
    change (interpret (Phrase.bind (left := .sfin) (right := .sfin) (.score view.weight)
      ((Phrase.lift (Phrase.ret observe)).weaken .unit)) (viewReady.scoreObserve observeI)
        (ofAtomic memoEvidence point, z, input)).val set = _
    rw [interpret_score_weaken_val view.weight (Phrase.lift (Phrase.ret observe)) (viewReady.scoreObserve observeI)
      (MemoBlock.liftRet_interpretable observeI), smul_apply_measurable _ _ (by exact measurable), weightAt]
    rfl
  have evidenceScored : ∀ point, (groupedKernel (ofAtomic memoEvidence point)).val set =
      ENNReal.mul folded.2 ((observeKernel point).val set) := by
    intro point
    change (interpret (Phrase.bind (left := .sfin) (right := .sfin)
      (.score ((g.evidence equality).weaken (.arrow key value))) ((Phrase.lift (Phrase.ret observe)).weaken .unit))
      groupedI (ofAtomic memoEvidence point, z, input)).val set = _
    rw [interpret_score_weaken_val _ (Phrase.lift (Phrase.ret observe)) _ (MemoBlock.liftRet_interpretable observeI),
      smul_apply_measurable _ _ (by exact measurable)]
    have evidenceAt : interpret ((g.evidence equality).weaken (.arrow key value)) ((evidence_interpretable ready).rename _)
        (ofAtomic memoEvidence point, z, input) = interpret (g.evidence equality) (evidence_interpretable ready) (z, input) :=
      interpret_rename_at (g.evidence equality) (evidence_interpretable ready) (Renaming.weaken _) _
        (ofAtomic memoEvidence point, z, input) (z, input) fun _ => rfl
    exact congr (congrArg ENNReal.mul ((congrArg ENNReal.finite evidenceAt).trans evidenceValue)) rfl
  rw [QuasiBorel.SFinite.bind_val, QuasiBorel.SFinite.bind_val, bind_apply _ _ (by exact measurable),
    bind_apply _ _ (by exact measurable)]
  change lintegral _ (fun table => (viewKernel table).val set) =
    lintegral _ (fun table => (groupedKernel table).val set)
  rw [lintegral_embed memoEvidence _ viewKernel (by exact measurable),
    lintegral_embed memoEvidence _ groupedKernel (by exact measurable)]
  refine (lintegral_congr _ fun point => scoredAt point).trans ?_
  refine Eq.trans ?_ (lintegral_congr _ fun point => evidenceScored point).symm
  refine (lintegral_withDensity _ density returnedMeasurable).symm.trans ?_
  refine (congrArg (fun measure => lintegral measure fun point => (observeKernel point).val set) law).trans ?_
  rw [lintegral_smul_measure]
  exact (lintegral_smul _ folded.2 returnedMeasurable).symm

end Law

/-! ### One read per atom -/

section Single

variable {element state choice : Ty}

/-- The weight beneath a record entry: the value read, then the entry's
choice, element and state. -/
def scoreImages :
    Ch.Substitution (value :: choice :: element :: state :: context)
      (value :: Entry element state choice :: Traced element state choice :: context)
  | _, .head => .var .head
  | _, .tail boundVar => (StepReads.entryImages boundVar).weaken _

theorem scoreImages_interpretable :
    SubstitutionInterpretable (scoreImages (context := context) (element := element) (state := state)
      (choice := choice) (value := value)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar => exact (StepReads.entryImages_interpretable boundVar).rename _

/-- The grouped fold of a step that reads one key: the record's atoms, each
keyed at its read. -/
def single (at_ : Val (choice :: element :: state :: context) key)
    (update : KeyUpdate context (Traced element state choice) (Entry element state choice) stats value) :
    Grouped context (Traced element state choice) (Entry element state choice) key value stats where
  sites := .projectSecond (.var .head)
  keyOf := at_.subst StepReads.entryImages
  update := update

variable {at_ : Val (choice :: element :: state :: context) key}
  {weight : Val (value :: choice :: element :: state :: context) .nnreal}
  {update : KeyUpdate context (Traced element state choice) (Entry element state choice) stats value}

theorem single_ready (atI : Interpretable at_) (updateReady : update.Ready) : (single at_ update).Ready :=
  { sites := trivial, keyOf := atI.subst _ StepReads.entryImages_interpretable, update := updateReady }

/-- A step that reads one key is keyed: its atom reads the key, and the
likelihood at the one value read is the weight there. -/
theorem single_keyed (atI : Interpretable at_) (weightI : Interpretable weight) (updateReady : update.Ready) :
    (single at_ update).Keyed (single_ready atI updateReady) (StepReads.single_ready atI weightI).view
      (weightI.subst _ scoreImages_interpretable) where
  sites _ := rfl
  reads _ _ _ := rfl
  likelihood entry atom z input := by
    have readsReady := StepReads.single_ready atI weightI
    refine (interpret_subst_at _ readsReady.likelihood StepReads.likelihoodImages
      StepReads.likelihoodImages_interpretable readsReady.view.likelihood _
        ([entry], atom.2.2, atom.1, atom.2.1, input) fun boundVar => ?_).trans ?_
    · cases boundVar with
      | head => rfl
      | tail boundVar =>
          refine (interpret_rename_at _ (StepReads.entryImages_interpretable boundVar) (Renaming.weaken _) _
            (_, atom, z, input) (atom, z, input) fun _ => rfl).trans ?_
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar => cases boundVar <;> rfl
    refine (interpret_listProduct (.var .head) _ (by trivial) (weightI.rename _) _ _).trans ?_
    show Semantics.base.nnrealMul _ (Semantics.base.nnrealLiteral 1) = _
    rw [show Semantics.base.nnrealLiteral 1 = Problib.Real.NNReal.one from Problib.Real.NNReal.ofRat_one,
      show Semantics.base.nnrealMul = Problib.Real.NNReal.mul from rfl, Problib.Real.NNReal.mul_one]
    refine (interpret_rename_at weight weightI _ (weightI.rename _) _ (entry, atom.2.2, atom.1, atom.2.1, input)
      fun boundVar => by cases boundVar <;> rfl).trans ?_
    refine (interpret_subst_at weight weightI scoreImages scoreImages_interpretable _ _ _ fun boundVar => ?_).symm
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        refine (interpret_rename_at _ (StepReads.entryImages_interpretable boundVar) (Renaming.weaken _) _
          (entry, atom, z, input) (atom, z, input) fun _ => rfl).trans ?_
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            cases boundVar with
            | head => rfl
            | tail boundVar => cases boundVar <;> rfl

end Single

end Grouped

end RePPL.Ch.HigherOrder
