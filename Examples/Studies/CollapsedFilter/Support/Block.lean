module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Meaning.FirstOrder.MemoCache
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Meaning.Safe.Images
public import RePPL.Ch.Meaning.Safe.Normalize
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Inference.Core.Law
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Marginal.Posterior
public import Probability.Measure.Kernel.Pi.Collapse
public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Integral.Lebesgue.Measure
public import Probability.Measure.Integral.Lebesgue.Transport
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

/-! # Study-local finite scored memo blocks

Local support for the `CollapsedFilter` W2 benchmark and `CollapsedGibbs` study
after retirement of the legacy `RePPL.Ch.Meaning.Memo.Collapse` and
`RePPL.Inference.Memo.Collapse` library stack. -/

namespace Examples.Studies.CollapsedFilter.Support

open RePPL Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning

/-- An assignment of `n` items to natural keys. -/
abbrev Assignment (n : Nat) : Ty := .tensor [n] .nat

/-- A finite scored memo block over `n` items. -/
structure MemoBlock (context : Ctx) (n : Nat) (result : Ty) where
  body : Code (.nat :: context) .prob result
  score : Fin n → Val (result :: Assignment n :: context) (.real .nonneg)

namespace MemoBlock

variable {context : Ctx} {n : Nat} {result : Ty} (b : MemoBlock context n result)

/-- The key the assignment gives an item. -/
def itemKey {current : Ctx} (assignment : Val current (Assignment n))
    (item : Fin n) : Val current .nat :=
  ch% assignment[item]

/-- The body beneath the assignment. -/
def body' : Code (.nat :: Assignment n :: context) .prob result :=
  b.body.rename (Renaming.lift (Renaming.weaken _))

/-- A product of nonnegative values, one per listed item. -/
def productOver {current : Ctx} (items : List (Fin n))
    (factor : Fin n → Val current (.real .nonneg)) : Val current (.real .nonneg) :=
  items.foldr (fun item (total : Val current (.real .nonneg)) =>
      let likelihood := factor item
      ch% likelihood * total) (ch% 1)

/-- The product of the scores of the items the assignment sends to the key at
the head, at the value above it. -/
def localWeight : Val (result :: .nat :: Assignment n :: context) (.real .nonneg) :=
  productOver (List.finRange n) fun item =>
    let assigned := itemKey
      (ch% assignment, key, value ⊢ assignment : Val
        (result :: .nat :: Assignment n :: context) (Assignment n))
      item
    let likelihood :=
      (b.score item).rename (Renaming.lift (Renaming.weaken _))
    ch% assignment, key, value ⊢ if assigned == key then likelihood else 1

/-- One key's scored law: the body at the key, scored by the items assigned to it. -/
def localScored : Code (.nat :: Assignment n :: context) .sfin result :=
  ch% do
    let value ← b.body'
    score b.localWeight
    lift (pure value)

ch def distinctMasses (mass : ℕ → ℝ≥0) (keys : List ℕ) : ℝ≥0 :=
  (foldr (fun (key : ℕ) => fun (held : ℝ≥0 × List ℕ) =>
    (if foldr (fun (other : ℕ) => fun (found : 𝔹) =>
          if other == key then true else found) false held.2
      then held.1 else mass key * held.1,
     key :: held.2)) ((1, ([] : List ℕ)) : ℝ≥0 × List ℕ) keys).1

/-- The product of the masses at the assignment's distinct keys. -/
def collapsedWeight (mass : Val (.nat :: Assignment n :: context) (.real .nonneg)) :
    Val (Assignment n :: context) (.real .nonneg) :=
  let keys := FirstOrder.Fold.ofList ((List.finRange n).map (itemKey
    (ch% assignment ⊢ assignment : Val (Assignment n :: context) (Assignment n))))
  let distinct : Val (Assignment n :: context)
      (.arrow (.arrow .nat (.real .nonneg)) (.arrow (.list .nat) (.real .nonneg))) :=
    distinctMasses.subst Substitution.empty
  ch% distinct (fun (key : ℕ) => mass) keys

/-- Score the used keys' masses and return the assignment. -/
def collapsedBlock (mass : Val (.nat :: Assignment n :: context) (.real .nonneg)) :
    Code (Assignment n :: context) .sfin (Assignment n) :=
  let weight := collapsedWeight mass
  let returned : Code (Assignment n :: context) .sfin (Assignment n) :=
    ch% assignment ⊢ lift (pure assignment)
  let afterScore := returned.weaken .unit
  ch% do
    score weight
    afterScore

/-- The allocation reweighted by the used keys' masses. -/
def collapsed (allocation : Code context .sfin (Assignment n))
    (mass : Val (.nat :: Assignment n :: context) (.real .nonneg)) :
    Code context .sfin (Assignment n) :=
  let block := collapsedBlock mass
  ch% do
    let assignment ← allocation
    block

theorem distinctMasses_pure : Pure distinctMasses := rfl

/-- The constituents the global meaning reads, each safe everywhere. -/
structure Ready : Prop where
  body : Safe b.body Measure.Set.univ
  firstOrder : FirstOrder result
  score : ∀ item, Safe (b.score item) Measure.Set.univ

variable {b}

section Carrier

open Probability.Real Probability.Measure Probability.Measure.Measure

theorem finite_measurable {ty : Ty} (evidence : FirstOrder ty)
    (weight : Hom (atomic evidence) (space (.real .nonneg))) :
    ENNRealMeasurable evidence.space fun value => ENNReal.finite (weight value) := by
  have measurable := FirstOrder.Values.atomic_measurable evidence
    (Hom.comp Space.Primitive.scoreValue weight) (space .unit).toMeasurable.univ
  have equal : (fun value => ENNReal.finite (weight value)) =
      fun value => ((Hom.comp Space.Primitive.scoreValue weight) value).val Set.univ :=
    funext fun value => by
      rw [← SFinite.mass_apply]
      change ENNReal.finite (weight value) = SFinite.mass _ (Space.Primitive.scoreValue (weight value))
      rw [Space.Primitive.scoreValue_apply, SFinite.mass_map, SFinite.mass_score]
  exact (congrArg (ENNRealMeasurable evidence.space) equal).mpr measurable

theorem lawMeasure_scored {ty : Ty} (evidence : FirstOrder ty)
    (law : (laws .prob (space ty)).Carrier)
    (kernel : Hom (space ty) (SFinite.object (space ty)))
    (weight : (space ty).Carrier → ENNReal)
    (pointwise : ∀ value,
      (kernel value).val = Measure.smul (weight value) (SFinite.pure (space ty) value).val) :
    FirstOrder.Values.lawMeasure .sfin evidence
        (SFinite.bind (Laws.embed .prob _ law) kernel) =
      (FirstOrder.Values.lawMeasure .prob evidence law).withDensity fun value =>
        weight (Space.Comparison.ofAtomic evidence value) := by
  apply Measure.ext
  intro set measurable
  have preimage : (space ty).toMeasurable.Measurable
      (Set.preimage (Space.Comparison.toAtomic evidence) set) :=
    FirstOrder.Values.toAtomic_measurable evidence measurable
  rw [withDensity_apply _ _ measurable, ← lintegral_indicator _ _ measurable,
    FirstOrder.Values.lawMeasure_eq .sfin]
  refine (Measure.map_apply _ _ _ measurable).trans ?_
  change (SFinite.bind _ kernel).val _ = _
  rw [SFinite.bind_val, Measure.bind_apply _ _ (by exact preimage)]
  change lintegral _ (fun value => (kernel value).val _) = _
  rw [FirstOrder.Values.lintegral_embed evidence law kernel (by exact preimage)]
  apply lintegral_congr
  intro value
  have back : Set.preimage (Space.Comparison.toAtomic evidence) set
        (Space.Comparison.ofAtomic evidence value) ↔ set value := by
    show set (Space.Comparison.toAtomic evidence (Space.Comparison.ofAtomic evidence value)) ↔
      set value
    rw [Space.Comparison.toAtomic_ofAtomic]
  rw [pointwise, smul_apply_measurable _ _ (by exact preimage),
    SFinite.pure_val, dirac_apply _ _ (by exact preimage)]
  by_cases member : set value
  · rw [ennrealIndicator_of_mem member, ite_eq_left (back.mpr member), ENNReal.mul_one]
  · rw [ennrealIndicator_of_not_mem member, ite_eq_right fun inside => member (back.mp inside),
      ENNReal.mul_zero]

end Carrier

theorem productOver_safe {current : Ctx}
    (items : List (Fin n)) {factor : Fin n → Val current (.real .nonneg)}
    (factorSafe : ∀ item, Safe (factor item) Measure.Set.univ) :
    Safe (productOver items factor) Measure.Set.univ := by
  induction items with
  | nil => exact Safe.literal (.real .nonneg) ⟨1, by decide⟩
  | cons item rest induction =>
      show Safe (Phrase.mul rfl (factor item) (productOver rest factor)) Measure.Set.univ
      exact Safe.binary _ (factorSafe item) induction

theorem liftRet_safe {current : Ctx} {ty : Ty} {value : Val current ty}
    (safe : Safe value Measure.Set.univ) :
    Safe (Phrase.lift (Phrase.ret value)) Measure.Set.univ :=
  Safe.lift (Safe.ret safe)

theorem body'_safe (ready : Ready b) : Safe b.body' Measure.Set.univ :=
  Safe.rename _ _ ready.body

theorem localFactor_safe (ready : Ready b) (item : Fin n) :
    Safe (Phrase.ite
      (.natEq (itemKey (.var (.tail (.tail .head))) item) (.var (.tail .head)))
      ((b.score item).rename (Renaming.lift (Renaming.weaken .nat)))
      (.rat .nonneg ⟨1, by decide⟩)) Measure.Set.univ :=
  Safe.ite (by unfold itemKey; safe) (Safe.rename _ _ (ready.score item))
    (Safe.literal (.real .nonneg) ⟨1, by decide⟩)

theorem localWeight_safe (ready : Ready b) : Safe b.localWeight Measure.Set.univ :=
  productOver_safe _ (localFactor_safe ready)

theorem localRest_safe (ready : Ready b) :
    Safe (Phrase.bind (left := .sfin) (right := .sfin) (.score b.localWeight)
      ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit)) Measure.Set.univ :=
  Safe.bind (Safe.score (localWeight_safe ready))
    (Safe.rename _ _ (liftRet_safe
      (value := .var (context := result :: .nat :: Assignment n :: context) .head) (Safe.var _)))

theorem localScored_safe (ready : Ready b) : Safe b.localScored Measure.Set.univ :=
  Safe.bind (body'_safe ready) (localRest_safe ready)

theorem distinctMasses_safe : Safe distinctMasses Measure.Set.univ := by
  unfold distinctMasses
  safe

theorem collapsedWeight_safe
    {mass : Val (.nat :: Assignment n :: context) (.real .nonneg)}
    (massSafe : Safe mass Measure.Set.univ) :
    Safe (collapsedWeight (context := context) mass) Measure.Set.univ := by
  refine Safe.app
    (Safe.app
      (Safe.subst _ _ (fun boundVar => nomatch boundVar) distinctMasses_safe)
      (Safe.lam massSafe))
    (Fold.Laws.Fold.ofList_safe ?_)
  intro value member
  obtain ⟨item, _, same⟩ := List.mem_map.mp member
  subst same
  unfold itemKey
  safe

theorem collapsedBlock_safe
    {mass : Val (.nat :: Assignment n :: context) (.real .nonneg)}
    (massSafe : Safe mass Measure.Set.univ) :
    Safe (collapsedBlock (context := context) mass) Measure.Set.univ :=
  Safe.bind (Safe.score (collapsedWeight_safe massSafe))
    (Safe.rename _ _ (liftRet_safe
      (value := .var (context := Assignment n :: context) .head) (Safe.var _)))

theorem collapsed_safe
    {allocation : Code context .sfin (Assignment n)}
    (allocationSafe : Safe allocation Measure.Set.univ)
    {mass : Val (.nat :: Assignment n :: context) (.real .nonneg)}
    (massSafe : Safe mass Measure.Set.univ) :
    Safe (collapsed allocation mass) Measure.Set.univ :=
  Safe.bind allocationSafe (collapsedBlock_safe massSafe)

section Values

open Probability.Real

theorem finite_one {current : Ctx} (input : (environment current).Carrier) :
    ENNReal.finite (meaning (Phrase.rat (context := current) .nonneg ⟨1, by decide⟩)
        (Safe.literal (.real .nonneg) ⟨1, by decide⟩) input) = ENNReal.one :=
  (congrArg ENNReal.finite (Safe.Rules.literal_apply _ _ _ _)).trans ENNReal.ofRat_one

theorem itemKey_safe {current : Ctx} {assignment : Val current (Assignment n)} (item : Fin n)
    (safe : Safe assignment Measure.Set.univ) :
    Safe (itemKey assignment item) Measure.Set.univ :=
  Safe.tensorIndex safe (Safe.literal _ _)

theorem itemKey_apply {current : Ctx} (assignment : Val current (Assignment n)) (item : Fin n)
    (safe : Safe (itemKey assignment item) Measure.Set.univ)
    (assignmentSafe : Safe assignment Measure.Set.univ)
    (input : (environment current).Carrier) :
    meaning (itemKey assignment item) safe input =
      meaning assignment assignmentSafe input (item, ()) :=
  (Safe.Rules.tensorIndex_apply _ _ safe assignmentSafe (Safe.literal _ _) input).trans
    (congrArg (meaning assignment assignmentSafe input)
      ((meaning_apply _ _ _).trans (Safe.literalOn_apply _ _ _ _)))

theorem lift_everywhere {current : Ctx} {ty : Ty} (body : Code current .prob ty)
    (safe : Safe (Phrase.lift body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (input : (environment current).Carrier) :
    meaning (Phrase.lift body) safe input = SFinite.ofProbability (meaning body bodySafe input) :=
  (meaning_apply _ _ _).trans ((Safe.lift_apply _ _ _).trans (congrArg
    (fun law => SFinite.ofProbability law) (meaningOn_eq_meaning _ bodySafe _ _)))

theorem finite_productOver {current : Ctx} (items : List (Fin n))
    (factor : Fin n → Val current (.real .nonneg))
    (factorSafe : ∀ item, Safe (factor item) Measure.Set.univ)
    (safe : Safe (productOver items factor) Measure.Set.univ)
    (input : (environment current).Carrier) :
    ENNReal.finite (meaning (productOver items factor) safe input) =
      Measure.Pi.massProduct items fun item =>
        ENNReal.finite (meaning (factor item) (factorSafe item) input) := by
  induction items with
  | nil => exact finite_one input
  | cons item rest induction =>
      rw [Measure.Pi.massProduct_cons, ← induction (productOver_safe rest factorSafe)]
      exact (congrArg ENNReal.finite
          (Safe.Values.binary_apply (.mul rfl) (factor item) (productOver rest factor) safe
            (factorSafe item) (productOver_safe rest factorSafe) input)).trans
        (by
          change ENNReal.finite (Real.NNReal.mul _ _) = _
          exact (ENNReal.finite_mul_finite _ _).symm)

theorem finite_localWeight (ready : Ready b)
    (value : (space result).Carrier) (key : Nat)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (keys : Fin n → Nat)
    (keyed : ∀ item, assignment (item, ()) = keys item) :
    ENNReal.finite (meaning b.localWeight (localWeight_safe ready)
        (value, (key, (assignment, outer)))) =
      Measure.Pi.massProduct (List.finRange n) fun item =>
        if keys item = key then
          ENNReal.finite (meaning (b.score item) (ready.score item) (value, (assignment, outer)))
        else ENNReal.one := by
  refine (finite_productOver _ _ (localFactor_safe ready) _ _).trans
    (congrArg (Measure.Pi.massProduct _) (funext fun item => ?_))
  have scoreSafe := Safe.rename (b.score item) (Renaming.lift (Renaming.weaken .nat)) (ready.score item)
  refine (congrArg ENNReal.finite
      (Safe.Values.ite_apply _ _ _ (localFactor_safe ready item)
        (Safe.binary _ (itemKey_safe item (Safe.var _)) (Safe.var _))
        scoreSafe (Safe.literal (.real .nonneg) ⟨1, by decide⟩)
        (value, (key, (assignment, outer))))).trans ?_
  rw [Safe.Values.binary_apply _ _ _ _ (itemKey_safe item (Safe.var _)) (Safe.var _),
    itemKey_apply _ _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  show ENNReal.finite (cond (Nat.beq (assignment (item, ())) key) _ _) = _
  rw [keyed item]
  cases decided : Nat.beq (keys item) key
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false decided)]
    exact finite_one _
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true decided)]
    exact congrArg ENNReal.finite
      (rename_at (b.score item) (ready.score item) _ scoreSafe _ (value, (assignment, outer))
        fun boundVar => by cases boundVar <;> rfl)

section RuntimeMass

attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

theorem distinctMasses_apply
    (mass : (space (.arrow .nat (.real .nonneg))).Carrier) (keys : List Nat) :
    meaning distinctMasses distinctMasses_safe () mass (FirstOrder.List.encode keys) =
      (keys.foldr
        (fun key (held : Real.NNReal × List Nat) =>
          (cond (held.2.foldr (fun other found => cond (Nat.beq other key) true found) false) held.1
              (Real.NNReal.mul (mass key) held.1),
            key :: held.2))
        (Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, by decide⟩, [])).1 := by
  simp (disch := safe) only [distinctMasses, meaning_simps, FirstOrder.List.decode_encode]
  suffices same : _ = ((keys.foldr (fun key (held : Real.NNReal × List Nat) =>
      (cond (held.2.foldr (fun other found => cond (Nat.beq other key) true found) false)
        held.1 (Real.NNReal.mul (mass key) held.1), key :: held.2))
      (Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, by decide⟩, [])).1,
    FirstOrder.List.encode (element := .nat) ((keys.foldr (fun key (held : Real.NNReal × List Nat) =>
      (cond (held.2.foldr (fun other found => cond (Nat.beq other key) true found) false)
        held.1 (Real.NNReal.mul (mass key) held.1), key :: held.2))
      (Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, by decide⟩, [])).2))
    from congrArg Prod.fst same
  induction keys with
  | nil => rfl
  | cons key keys induction =>
      rw [List.foldr_cons, induction]
      simp only [FirstOrder.List.decode_encode]
      rfl

theorem finite_distinctMasses
    (mass : (space (.arrow .nat (.real .nonneg))).Carrier) (keys : List Nat) :
    ENNReal.finite (meaning distinctMasses distinctMasses_safe () mass (FirstOrder.List.encode keys)) =
      Measure.Pi.massProduct (Measure.Pi.distinct keys) fun key => ENNReal.finite (mass key) := by
  rw [distinctMasses_apply]
  let step := fun key (held : Real.NNReal × List Nat) =>
    (cond (held.2.foldr (fun other found => cond (Nat.beq other key) true found) false) held.1
        (Real.NNReal.mul (mass key) held.1),
      key :: held.2)
  let initial : Real.NNReal × List Nat :=
    (Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, by decide⟩, [])
  have memberRead (key : Nat) : ∀ keys : List Nat,
      keys.foldr (fun other found => cond (Nat.beq other key) true found) false =
        decide (key ∈ keys) := by
    intro keys
    induction keys with
    | nil => rfl
    | cons other rest induction =>
        rw [List.foldr_cons, induction]
        by_cases same : other = key
        · subst other; simp
        · simp [same, Ne.symm same]
  have accumulated : ∀ keys : List Nat,
      (keys.foldr step initial).2 = keys ∧
        ENNReal.finite (keys.foldr step initial).1 =
          Measure.Pi.massProduct (Measure.Pi.distinct keys) fun key =>
            ENNReal.finite (mass key) := by
    intro keys
    induction keys with
    | nil => exact ⟨rfl, ENNReal.ofRat_one⟩
    | cons key rest induction =>
        change (key :: (rest.foldr step initial).2) = key :: rest ∧ _
        refine ⟨congrArg (List.cons key) induction.1, ?_⟩
        change ENNReal.finite (cond _ _ _) = _
        rw [induction.1, memberRead, Bool.cond_decide]
        by_cases member : key ∈ rest
        · rw [ite_eq_left member,
            show Measure.Pi.distinct (key :: rest) = Measure.Pi.distinct rest from ite_eq_left member]
          exact induction.2
        · rw [ite_eq_right member,
            show Measure.Pi.distinct (key :: rest) = key :: Measure.Pi.distinct rest from ite_eq_right member,
            Measure.Pi.massProduct_cons]
          exact (ENNReal.finite_mul_finite _ _).symm.trans (congrArg (ENNReal.mul _) induction.2)
  exact (accumulated keys).2

theorem finite_collapsedWeight
    {mass : Val (.nat :: Assignment n :: context) (.real .nonneg)}
    (massSafe : Safe mass Measure.Set.univ)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (keys : Fin n → Nat)
    (keyed : ∀ item, assignment (item, ()) = keys item) :
    ENNReal.finite (meaning (collapsedWeight mass) (collapsedWeight_safe massSafe) (assignment, outer)) =
      Measure.Pi.massProduct (Measure.Pi.distinct ((List.finRange n).map keys)) fun key =>
        ENNReal.finite (meaning mass massSafe (key, (assignment, outer))) := by
  let keyValues := (List.finRange n).map (itemKey (.var (context := Assignment n :: context) .head))
  have keyValuesSafe : ∀ value ∈ keyValues, Safe value Measure.Set.univ := by
    intro value member
    obtain ⟨item, _, same⟩ := List.mem_map.mp member
    subst same
    unfold itemKey
    safe
  have closedSafe : Safe
      (distinctMasses.subst (Substitution.empty : Substitution [] (Assignment n :: context)))
      Measure.Set.univ :=
    Safe.subst _ _ (fun boundVar => nomatch boundVar) distinctMasses_safe
  have closedRead := subst_at distinctMasses distinctMasses_safe
    (Substitution.empty : Substitution [] (Assignment n :: context))
    (fun boundVar => nomatch boundVar) closedSafe (assignment, outer) ()
    (fun boundVar => nomatch boundVar)
  refine (congrArg ENNReal.finite
      ((Safe.Values.app_apply _ _ (collapsedWeight_safe massSafe)
          (Safe.app closedSafe (Safe.lam massSafe))
          (Fold.Laws.Fold.ofList_safe keyValuesSafe) _).trans
        (congrArg
          (fun reading => reading (meaning (FirstOrder.Fold.ofList keyValues)
            (Fold.Laws.Fold.ofList_safe keyValuesSafe) (assignment, outer)))
          (Safe.Values.app_apply _ _ (Safe.app closedSafe (Safe.lam massSafe)) closedSafe
            (Safe.lam massSafe) _)))).trans ?_
  rw [closedRead]
  have keysRead : meaning (FirstOrder.Fold.ofList keyValues)
        (Fold.Laws.Fold.ofList_safe keyValuesSafe) (assignment, outer) =
      FirstOrder.List.encode ((List.finRange n).map keys) := by
    refine (Fold.Laws.Fold.ofList_map_apply _ _ _ keyValuesSafe).trans ?_
    apply congrArg FirstOrder.List.encode
    refine Eq.trans ?_ (List.attach_map_val (l := List.finRange n) (f := keys))
    exact congrArg (fun read => List.map read _)
      (funext fun item =>
        (itemKey_apply _ _ _ (Safe.var _) _).trans
          ((congrArg (fun reading : (space (Assignment n)).Carrier => reading (item.1, ()))
              (Safe.Values.var_apply _ _ _)).trans (keyed item.1)))
  rw [keysRead, finite_distinctMasses]
  exact congrArg (Measure.Pi.massProduct _)
    (funext fun key => congrArg ENNReal.finite
      (Safe.Values.lam_apply mass (Safe.lam massSafe) massSafe (assignment, outer) key))

end RuntimeMass

end Values

section Block

open Probability.Real Probability.Measure Probability.Measure.Measure

theorem localScored_lawMeasure (ready : Ready b)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat) :
    FirstOrder.Values.lawMeasure .sfin ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning b.localScored (localScored_safe ready) (key, (assignment, outer)))) =
      (FirstOrder.Values.lawMeasure .prob ready.firstOrder
          (meaning b.body' (body'_safe ready) (key, (assignment, outer)))).withDensity
        (Pi.localScore (ι := Nat) (fun item => assignment (item, ()))
          (fun item value =>
            ENNReal.finite (meaning (b.score item) (ready.score item)
              (Space.Comparison.ofAtomic ready.firstOrder value, (assignment, outer))))
          key) := by
  refine (congrArg (FirstOrder.Values.lawMeasure .sfin ready.firstOrder)
      (bind_embed_everywhere (left := .prob) (right := .sfin) b.body' _
        (localScored_safe ready) (body'_safe ready) (localRest_safe ready)
        (key, (assignment, outer)))).trans ?_
  refine (lawMeasure_scored ready.firstOrder _ _
      (fun value => ENNReal.finite (meaning b.localWeight (localWeight_safe ready)
          (value, (key, (assignment, outer)))))
      fun value => ?_).trans ?_
  · change (meaning (Phrase.bind (left := .sfin) (right := .sfin) (.score b.localWeight)
      ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit)) (localRest_safe ready)
        (value, (key, (assignment, outer)))).val = _
    rw [Safe.Normalize.score_weaken_val b.localWeight (Phrase.lift (Phrase.ret (.var .head)))
        (localRest_safe ready) (localWeight_safe ready) (Safe.lift (Safe.ret (Safe.var _)))]
    exact congrArg (fun law : SFinite.Law (space result) => Measure.smul _ law.val)
      ((Safe.Rules.lift_ret_apply _ _ (Safe.var _) _).trans (congrArg
        (fun read => SFinite.unit (space result) read) (Safe.Values.var_apply _ _ _)))
  · exact congrArg (fun density => Measure.withDensity _ density)
      (funext fun value => finite_localWeight ready _ _ assignment outer _ fun _ => rfl)

@[trust_claim] theorem localScored_of_lawMeasure (ready : Ready b)
    {mass : Val (.nat :: Assignment n :: context) (.real .nonneg)}
    (massSafe : Safe mass Measure.Set.univ)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorSafe : Safe posterior Measure.Set.univ)
    (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat)
    (law :
      (FirstOrder.Values.lawMeasure .prob ready.firstOrder
            (meaning b.body' (body'_safe ready) (key, (assignment, outer)))).withDensity
          (Pi.localScore (ι := Nat) (fun item => assignment (item, ()))
            (fun item value =>
              ENNReal.finite (meaning (b.score item) (ready.score item)
                (Space.Comparison.ofAtomic ready.firstOrder value, (assignment, outer))))
            key) =
        Measure.smul
          (ENNReal.finite (meaning mass massSafe (key, (assignment, outer))))
          (FirstOrder.Values.lawMeasure .prob ready.firstOrder
            (meaning posterior posteriorSafe (key, (assignment, outer))))) :
    Laws.embed .sfin (space result)
        (meaning b.localScored (localScored_safe ready) (key, (assignment, outer))) =
      SFinite.scale (space result)
        (ENNReal.finite (meaning mass massSafe (key, (assignment, outer))),
          Laws.embed .prob (space result)
            (meaning posterior posteriorSafe (key, (assignment, outer)))) :=
  FirstOrder.Values.lawMeasure_injective .sfin ready.firstOrder
    (((localScored_lawMeasure ready assignment outer key).trans law).trans
      (FirstOrder.Values.lawMeasure_scale ready.firstOrder _ _).symm)

end Block

end MemoBlock

/-- Scaling a bind scales the law of each draw. -/
theorem scale_bind_kernel {left right : Space SFinite.realSource} (weight : Real.ENNReal)
    (law : SFinite.Law left) (kernel scaled : Hom left (SFinite.object right))
    (each : ∀ point, scaled point = SFinite.scale right (weight, kernel point)) :
    SFinite.scale right (weight, SFinite.bind law kernel) = SFinite.bind law scaled := by
  have scored : SFinite.scale right (weight, SFinite.bind law kernel) =
      SFinite.bind (SFinite.score weight)
        (Hom.constant _ (SFinite.object right) (SFinite.bind law kernel)) :=
    (SFinite.score_bind weight
      (Hom.constant (Space.terminal SFinite.realSource) (SFinite.object right)
        (SFinite.bind law kernel))).symm
  refine scored.trans (Laws.bind_exchange (SFinite.score weight) law
    (Hom.comp kernel (Space.second _ _))
    (Hom.constant (Space.terminal SFinite.realSource) (SFinite.object right)
      (SFinite.bind law kernel))
    scaled (fun _ => congrArg (SFinite.bind law) (Hom.ext fun _ => rfl)) fun point => ?_)
  refine (each point).trans ?_
  exact (SFinite.score_bind weight
      (Hom.constant (Space.terminal SFinite.realSource) (SFinite.object right)
        (kernel point))).symm.trans
    (congrArg (SFinite.bind (SFinite.score weight)) (Hom.ext fun _ => rfl))

export RePPL.Inference.Marginal (posteriorRequest factorizedAnswers)

@[trust_claim] noncomputable def scoredAnswers
    {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context n result}
    (ready : MemoBlock.Ready b)
    (massValue : Inference.Exact.Law.Continuous.Law.Scalar (.nat :: Assignment n :: context))
    {posteriorCode : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorSafe : Safe posteriorCode Measure.Set.univ)
    (scored : ∀ input,
      Laws.embed .sfin (space result) (meaning b.localScored (MemoBlock.localScored_safe ready) input) =
        SFinite.scale (space result)
          (Real.ENNReal.finite (massValue.eval input),
            Laws.embed .prob (space result) (meaning posteriorCode posteriorSafe input))) :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer (Hom.identity _) b.localScored
        (fun _ => Real.ENNReal.one) ×
      Inference.Core.Law.LawAnswer
        (posteriorRequest (.nat :: Assignment n :: context) result) b.localScored :=
  factorizedAnswers (MemoBlock.localScored_safe ready) massValue posteriorSafe scored

/-- Binding a law against weighted points of one weight scales the law. -/
theorem bind_weightedLane {space : Inference.Core.Law.QSpace} (law : SFinite.Law space)
    (weight : SFinite.finiteWeightSpace.Carrier) :
    SFinite.bind law
        (Hom.comp (SFinite.weightedLane space)
          (Space.pair (Hom.identity space) (Hom.constant space _ weight))) =
      SFinite.scale space (Real.ENNReal.finite weight, law) := by
  apply SFinite.Law.ext
  rw [SFinite.scale_val, SFinite.bind_val]
  apply Measure.Measure.ext
  intro set measurable
  rw [Measure.Measure.smul_apply_measurable _ _ @measurable,
    Measure.Measure.bind_apply _ _ @measurable]
  conv => rhs; rw [← SFinite.bind_unit law]
  rw [SFinite.bind_val, Measure.Measure.bind_apply _ _ @measurable,
    ← Measure.lintegral_smul _ _ ((SFinite.toKernel (SFinite.unit space)).measurable @measurable)]
  apply congrArg (Measure.lintegral law.val)
  funext point
  change (SFinite.weightedPoint space (Real.ENNReal.finite weight, point)).val set = _
  rw [SFinite.weightedPoint_val, Measure.Measure.smul_apply_measurable _ _ @measurable]
  rfl

end Examples.Studies.CollapsedFilter.Support
